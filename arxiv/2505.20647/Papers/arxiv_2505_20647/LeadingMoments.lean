module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ian Langmore, "Moment Expansions of the
   Energy Distance", arXiv:2505.20647 (v1), https://arxiv.org/abs/2505.20647. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Distributions.EnergyDistance.Fourier
public import PaperLib.Probability.Distributions.UniformSphere.PolynomialMoments
public import Papers.arxiv_2505_20647.CumulantTaylor
public import Papers.arxiv_2505_20647.MDependentAndCosine

import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Leading Moments of the Fourier Representation of Energy Distance

This module formalizes Section 3.1 (`Assumptions 3.1`, `Proposition 3.1`, `Corollary 3.2`) and
Section 3.4 (`Lemma 3.4`, the polar-coordinate Taylor expansion
`\eqref{align:taylor-expansion-in-proof}`, and the proof of `Proposition 3.1`) of Ian Langmore,
*"Moment Expansions of the Energy Distance"*, `arXiv:2505.20647v1`:

1. **Spherical polynomial integrals (`Lemma 3.4`, `\label{lemma:spherical-integrals}`)**:
   `skewMeanAlignment` ($\beta \cdot \mu = \sum_{i,j=1}^d \kappa_{iij}\mu_j$) and
   `lemma_spherical_integrals`, packaging the four unit-sphere integrals of
   $\langle\theta,\mu\rangle^2$, $\langle\theta,\mu\rangle^4$,
   $\langle\theta,\Delta\theta\rangle^2$, and
   $\langle\theta,\mu\rangle\sum_{i,j,k}\kappa_{ijk}\theta_i\theta_j\theta_k$.
2. **Polar-coordinate scaling and Taylor expansion (`\eqref{align:taylor-expansion-in-proof}`)**:
   `polar_scaled_integral_eq` (polar change of variables $\omega = (r/\lambda)\theta$ establishing
   both the $B$-envelope scaling in `Assumptions 3.1 (iii)` and the radial-spherical Taylor
   series terms) and `energyDistanceSq_polar_taylor_single`, proving the fourth-order expansion of
   $\mathcal{D}^2(\mu, \nu)$ with remainder bounded by $C \lambda^{-4} \int_{\mathbb{S}^{d-1}}
   \int_0^\infty H(r\theta) r^3 B(r/\lambda)\,dr\,d\Omega(\theta)$.
3. **Assumptions 3.1, Proposition 3.1, and Corollary 3.2**:
   - `LeadingMomentsAssumptions` (`Assumptions 3.1 (i)–(iii)`) and
     `IsSphericallySymmetricEnvelope` (`Assumptions 3.1 (iv)`).
   - `proposition_leading_moments` and `proposition_leading_moments_isBigO` (`Proposition 3.1`,
     general anisotropic envelope case).
   - `proposition_leading_moments_spherical` (`Proposition 3.1`, spherically symmetric case
     $H(\omega) = h(\|\omega\|)$).
   - `corollary_leading_moments_asymptotics` (`Corollary 3.2`, high-dimensional surface-area
     asymptotic $\mathrm{Vol}(\mathbb{S}^{d-1})/c_d \sim \sqrt{d/(2\pi)}$ and quantitative
     $O(1/d) + O(\lambda^{-(4-b)})$ error bound).

## Main declarations

- `Papers.«arxiv-2505.20647».skewMeanAlignment`
- `Papers.«arxiv-2505.20647».lemma_spherical_integrals`
- `Papers.«arxiv-2505.20647».polar_scaled_integral_eq`
- `Papers.«arxiv-2505.20647».energyDistanceSq_polar_taylor_single`
- `Papers.«arxiv-2505.20647».LeadingMomentsAssumptions`
- `Papers.«arxiv-2505.20647».IsSphericallySymmetricEnvelope`
- `Papers.«arxiv-2505.20647».leadingMomentsGeneralApprox`
- `Papers.«arxiv-2505.20647».proposition_leading_moments`
- `Papers.«arxiv-2505.20647».proposition_leading_moments_isBigO`
- `Papers.«arxiv-2505.20647».leadingMomentsSphericalApprox`
- `Papers.«arxiv-2505.20647».proposition_leading_moments_spherical`
- `Papers.«arxiv-2505.20647».leadingMomentsAsymptoticApprox`
- `Papers.«arxiv-2505.20647».corollary_leading_moments_asymptotics`

## Source correspondence

- Section 3.1 (`Assumptions 3.1`, `\label{assumptions:leading-moments}`):
  `LeadingMomentsAssumptions`, `IsSphericallySymmetricEnvelope`.
- Section 3.1 (`Proposition 3.1`, `\label{proposition:leading-moments}`):
  `leadingMomentsGeneralApprox`, `proposition_leading_moments`,
  `proposition_leading_moments_isBigO`, `leadingMomentsSphericalApprox`,
  `proposition_leading_moments_spherical`.
- Section 3.1 (`Corollary 3.2`, `\label{corollary:leading-moments-asymptotics}`):
  `leadingMomentsAsymptoticApprox`, `corollary_leading_moments_asymptotics`.
- Section 3.4 (`Lemma 3.4`, `\label{lemma:spherical-integrals}`, and
  `\eqref{align:taylor-expansion-in-proof}`): `skewMeanAlignment`, `lemma_spherical_integrals`,
  `polar_scaled_integral_eq`, `energyDistanceSq_polar_taylor_single`.
-/

@[expose] public section

open Filter MeasureTheory Metric Set ProbabilityTheory Asymptotics
open scoped ENNReal InnerProductSpace Nat RealInnerProductSpace Topology

namespace Papers.arxiv_2505_20647

/-! ### Lemma 3.4: Spherical Polynomial Integrals -/

section SphericalIntegrals

/-- Inner product $\beta \cdot \mu := \sum_{i,j=1}^d \kappa_{iij} \mu_j$ measuring alignment
between third-cumulant skewness $\kappa$ and mean difference $\mu$ (`Proposition 3.1`). -/
def skewMeanAlignment {d : ℕ} (κ : Fin d → Fin d → Fin d → ℝ)
    (μ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin d, ∑ j : Fin d, κ i i j * μ j

/-- Definitional expansion of `skewMeanAlignment`. -/
theorem skewMeanAlignment_def {d : ℕ} (κ : Fin d → Fin d → Fin d → ℝ)
    (μ : EuclideanSpace ℝ (Fin d)) :
    skewMeanAlignment κ μ = ∑ i : Fin d, ∑ j : Fin d, κ i i j * μ j := rfl

/-- **Lemma 3.4 (`\label{lemma:spherical-integrals}`)**: exact unit-sphere surface integrals of
quadratic and quartic polynomial contractions on $\mathbb{S}^{d-1} \subset \mathbb{R}^d$. -/
theorem lemma_spherical_integrals {d : ℕ} (μ : EuclideanSpace ℝ (Fin d))
    {Δ : Matrix (Fin d) (Fin d) ℝ} (hΔ : Δ.IsSymm)
    {κ : Fin d → Fin d → Fin d → ℝ}
    (hκ12 : ∀ i j k, κ j i k = κ i j k) (hκ23 : ∀ i j k, κ i k j = κ i j k) :
    let S := (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere
    let volS := (S Set.univ).toReal
    (∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, ⟪θ.val, μ⟫_ℝ ^ 2 ∂S =
      ‖μ‖ ^ 2 * (volS / (d : ℝ))) ∧
    (∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, ⟪θ.val, μ⟫_ℝ ^ 4 ∂S =
      3 * ‖μ‖ ^ 4 * (volS / ((d : ℝ) * ((d : ℝ) + 2)))) ∧
    (∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      ⟪θ.val, WithLp.toLp 2 (Δ.mulVec θ.val)⟫_ℝ ^ 2 ∂S =
      (2 * frobeniusNormSq Δ + (Matrix.trace Δ) ^ 2) *
        (volS / ((d : ℝ) * ((d : ℝ) + 2)))) ∧
    (∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      ⟪θ.val, μ⟫_ℝ * (∑ i, ∑ j, ∑ k, κ i j k * θ.val i * θ.val j * θ.val k) ∂S =
      (3 * skewMeanAlignment κ μ) * (volS / ((d : ℝ) * ((d : ℝ) + 2)))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using integral_inner_sq_toSphere_volume μ
  · simpa using integral_inner_pow_four_toSphere_volume μ
  · simpa [frobeniusNormSq_def] using integral_quadForm_sq_toSphere_volume_of_isSymm hΔ
  · simpa [skewMeanAlignment_def] using
      integral_inner_mul_trilinear_toSphere_volume κ hκ12 hκ23 μ

end SphericalIntegrals

/-! ### Polar-Coordinate Rescaling and Fourth-Order Taylor Expansion -/

section PolarTaylor

/-- Polar-coordinate rescaling identity on `EuclideanSpace ℝ (Fin d)` (`d ≥ 1`): for any
$\lambda > 0$ and integrable function $\omega \mapsto \frac{H(\lambda\omega)}{\|\omega\|^{d+1}}
\Phi(\omega)$, substituting $\xi = \lambda\omega = r\theta$ yields
$\lambda \int_{\mathbb{S}^{d-1}} \int_0^\infty \frac{H(r\theta)}{r^2} \Phi((r/\lambda)\theta)\,dr\,
d\Omega(\theta)$. -/
theorem polar_scaled_integral_eq {d : ℕ} (hd : 1 ≤ d) {lam : ℝ} (hlam : 0 < lam)
    (H Φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (hint : Integrable (fun ω : EuclideanSpace ℝ (Fin d) ↦
      (H (lam • ω) / ‖ω‖ ^ (d + 1)) * Φ ω) volume) :
    (∫ ω : EuclideanSpace ℝ (Fin d), (H (lam • ω) / ‖ω‖ ^ (d + 1)) * Φ ω) =
      lam * ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        (∫ r in Ioi (0 : ℝ),
          (H (r • (θ : EuclideanSpace ℝ (Fin d))) / r ^ 2) *
            Φ ((r / lam) • (θ : EuclideanSpace ℝ (Fin d))))
        ∂(volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere := by
  let E := EuclideanSpace ℝ (Fin d)
  have : NeZero d := ⟨by omega⟩
  have hdim : Module.finrank ℝ E = d := finrank_euclideanSpace_fin
  let f : E → ℝ := fun ω ↦ (H (lam • ω) / ‖ω‖ ^ (d + 1)) * Φ ω
  let g : E → ℝ := fun ξ ↦ f (lam⁻¹ • ξ)
  have hg_int : Integrable g volume := hint.comp_smul (inv_ne_zero hlam.ne')
  have hscale : (∫ ω : E, f ω) = lam ^ (-(d : ℝ)) * ∫ ξ : E, g ξ := by
    have hsmul := Measure.integral_comp_smul_of_nonneg (μ := volume) f lam⁻¹
      (hR := inv_nonneg.mpr hlam.le)
    rw [hdim, smul_eq_mul, inv_pow, inv_inv] at hsmul
    have h1 : (∫ ξ : E, g ξ) = lam ^ d * ∫ ω : E, f ω := hsmul
    rw [h1, ← mul_assoc, ← Real.rpow_natCast lam d, ← Real.rpow_add hlam]
    simp
  rw [hscale, TauCeti.integral_eq_integral_toSphere_integral_Ioi g hg_int]
  have hray : ∀ θ : Metric.sphere (0 : E) 1,
      (∫ r in Ioi (0 : ℝ), r ^ (Module.finrank ℝ E - 1) • g (r • (θ : E))) =
      lam ^ (d + 1) * ∫ r in Ioi (0 : ℝ),
        (H (r • (θ : E)) / r ^ 2) * Φ ((r / lam) • (θ : E)) := by
    intro θ
    have hcongr : ∀ r ∈ Ioi (0 : ℝ),
        r ^ (Module.finrank ℝ E - 1) • g (r • (θ : E)) =
        lam ^ (d + 1) * ((H (r • (θ : E)) / r ^ 2) * Φ ((r / lam) • (θ : E))) := by
      intro r hr
      have hr0 : 0 < r := mem_Ioi.mp hr
      have hθ : ‖(θ : E)‖ = 1 := mem_sphere_zero_iff_norm.mp θ.2
      have h1 : lam • (lam⁻¹ • (r • (θ : E))) = r • (θ : E) := by
        rw [smul_smul, mul_inv_cancel₀ hlam.ne', one_smul]
      have h2 : lam⁻¹ • (r • (θ : E)) = (r / lam) • (θ : E) := by
        rw [smul_smul, div_eq_inv_mul]
      have hnorm : ‖lam⁻¹ • (r • (θ : E))‖ = r / lam := by
        rw [h2, norm_smul, Real.norm_of_nonneg (div_nonneg hr0.le hlam.le), hθ, mul_one]
      have hpow : r ^ (d + 1) = r ^ (d - 1) * r ^ 2 := by
        rw [← pow_add]; congr 1; omega
      dsimp only [g, f]
      rw [hdim, smul_eq_mul, h1, hnorm, h2, div_pow, div_div_eq_mul_div, hpow]
      field_simp [hr0.ne', hlam.ne']
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul]
  simp_rw [hray]
  rw [integral_const_mul, ← mul_assoc, ← Real.rpow_natCast lam (d + 1), ← Real.rpow_add hlam]
  push_cast
  have hexp : -(d : ℝ) + ((d : ℝ) + 1) = 1 := by ring
  rw [hexp, Real.rpow_one]

/-- Specialization of `polar_scaled_integral_eq` to the $C^5$ envelope integral in
`Assumptions 3.1 (iii)` (`\eqref{assumptions:leading-moments}`):
$\int_{\mathbb{R}^d} \frac{H(\lambda\omega)}{\|\omega\|^{d+1}} \|\omega\|^5 B(\|\omega\|)\,d\omega =
\lambda^{-4} \int_{\mathbb{S}^{d-1}} \int_0^\infty H(r\theta) r^3 B(r/\lambda)\,dr\,
d\Omega(\theta)$. -/
theorem polar_envelope_integral_eq {d : ℕ} (hd : 1 ≤ d) {lam : ℝ} (hlam : 0 < lam)
    (H : EuclideanSpace ℝ (Fin d) → ℝ) (B : ℝ → ℝ)
    (hint : Integrable (fun ω : EuclideanSpace ℝ (Fin d) ↦
      (H (lam • ω) / ‖ω‖ ^ (d + 1)) * (‖ω‖ ^ 5 * B ‖ω‖)) volume) :
    (∫ ω : EuclideanSpace ℝ (Fin d),
      (H (lam • ω) / ‖ω‖ ^ (d + 1)) * (‖ω‖ ^ 5 * B ‖ω‖)) =
      (1 / lam ^ 4) * ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        (∫ r in Ioi (0 : ℝ),
          H (r • (θ : EuclideanSpace ℝ (Fin d))) * r ^ 3 * B (r / lam))
        ∂(volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere := by
  rw [polar_scaled_integral_eq hd hlam H (fun ω ↦ ‖ω‖ ^ 5 * B ‖ω‖) hint]
  have hθ_eq : ∀ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      (∫ r in Ioi (0 : ℝ), (H (r • (θ : EuclideanSpace ℝ (Fin d))) / r ^ 2) *
        (‖(r / lam) • (θ : EuclideanSpace ℝ (Fin d))‖ ^ 5 *
          B ‖(r / lam) • (θ : EuclideanSpace ℝ (Fin d))‖)) =
      (1 / lam ^ 5) * ∫ r in Ioi (0 : ℝ),
        H (r • (θ : EuclideanSpace ℝ (Fin d))) * r ^ 3 * B (r / lam) := by
    intro θ
    have hcongr : ∀ r ∈ Ioi (0 : ℝ),
        (H (r • (θ : EuclideanSpace ℝ (Fin d))) / r ^ 2) *
          (‖(r / lam) • (θ : EuclideanSpace ℝ (Fin d))‖ ^ 5 *
            B ‖(r / lam) • (θ : EuclideanSpace ℝ (Fin d))‖) =
        (1 / lam ^ 5) * (H (r • (θ : EuclideanSpace ℝ (Fin d))) * r ^ 3 * B (r / lam)) := by
      intro r hr
      have hr0 : 0 < r := mem_Ioi.mp hr
      have hθ : ‖(θ : EuclideanSpace ℝ (Fin d))‖ = 1 := mem_sphere_zero_iff_norm.mp θ.2
      have hnorm : ‖(r / lam) • (θ : EuclideanSpace ℝ (Fin d))‖ = r / lam := by
        rw [norm_smul, Real.norm_of_nonneg (div_nonneg hr0.le hlam.le), hθ, mul_one]
      rw [hnorm, div_pow]
      have hr5 : r ^ 5 = r ^ 2 * r ^ 3 := by ring
      rw [hr5]
      field_simp [hr0.ne', hlam.ne']
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul]
  simp_rw [hθ_eq]
  rw [integral_const_mul, ← mul_assoc]
  congr 1
  field_simp [hlam.ne']

/-- Pointwise bound on `H ω` by `1` whenever `‖Complex.exp ((U ω + V ω) / 2)‖ ^ 2 = H (lam • ω)`
and `exp ∘ U = charFun μ`, `exp ∘ V = charFun ν` for probability measures `μ, ν`. -/
private lemma envelope_le_one {d : ℕ} {lam : ℝ} (hlam : 0 < lam)
    {μ ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {U V : EuclideanSpace ℝ (Fin d) → ℂ}
    (hμU : ∀ ξ, charFun μ ξ = Complex.exp (U ξ))
    (hνV : ∀ ξ, charFun ν ξ = Complex.exp (V ξ))
    {H : EuclideanSpace ℝ (Fin d) → ℝ}
    (hH : ∀ ξ, ‖Complex.exp ((U ξ + V ξ) / 2)‖ ^ 2 = H (lam • ξ))
    (ω : EuclideanSpace ℝ (Fin d)) : H ω ≤ 1 := by
  let ξ := lam⁻¹ • ω
  have hω : lam • ξ = ω := by
    dsimp [ξ]; rw [smul_smul, mul_inv_cancel₀ hlam.ne', one_smul]
  rw [← hω, ← hH ξ]
  have hsq : ‖Complex.exp ((U ξ + V ξ) / 2)‖ ^ 2 =
      ‖Complex.exp (U ξ)‖ * ‖Complex.exp (V ξ)‖ := by
    rw [sq, ← norm_mul, ← Complex.exp_add]
    have hhalf : (U ξ + V ξ) / 2 + (U ξ + V ξ) / 2 = U ξ + V ξ := by ring
    rw [hhalf, Complex.exp_add, norm_mul]
  rw [hsq, ← hμU ξ, ← hνV ξ]
  have h1 : ‖charFun μ ξ‖ ≤ 1 := norm_charFun_le_one ξ
  have h2 : ‖charFun ν ξ‖ ≤ 1 := norm_charFun_le_one ξ
  nlinarith [norm_nonneg (charFun μ ξ), norm_nonneg (charFun ν ξ)]

private lemma integrable_polar_taylor_terms {d : ℕ}
    {H : EuclideanSpace ℝ (Fin d) → ℝ} (hH_nonneg : ∀ ω, 0 ≤ H ω)
    (hH_le_one : ∀ ω, H ω ≤ 1) (hH_meas : Measurable H)
    {B : ℝ → ℝ} (hB_ge_two : ∀ r, 0 ≤ r → 2 ≤ B r)
    {lam : ℝ} (hlam : 0 < lam)
    (hB_int : Integrable (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × Ioi (0 : ℝ) ↦
      H ((p.2 : ℝ) • (p.1 : EuclideanSpace ℝ (Fin d))) * (p.2 : ℝ) ^ 3 * B ((p.2 : ℝ) / lam))
      ((volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere.prod (Measure.volumeIoiPow 0))) :
    (Integrable (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × Ioi (0 : ℝ) ↦
      H ((p.2 : ℝ) • (p.1 : EuclideanSpace ℝ (Fin d))))
      ((volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere.prod (Measure.volumeIoiPow 0))) ∧
    (Integrable (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × Ioi (0 : ℝ) ↦
      H ((p.2 : ℝ) • (p.1 : EuclideanSpace ℝ (Fin d))) * (p.2 : ℝ) ^ 2)
      ((volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere.prod (Measure.volumeIoiPow 0))) := by
  let S := (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere
  let V₀ := Measure.volumeIoiPow 0
  let P := S.prod V₀
  have hS_fin : IsFiniteMeasure S :=
    ⟨by rw [TauCeti.toSphere_volume_apply_univ]; exact ENNReal.ofReal_lt_top⟩
  let I₁ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × Ioi (0 : ℝ)) :=
    Set.univ ×ˢ {r : Ioi (0 : ℝ) | (r : ℝ) ≤ 1}
  have hI₁_meas : MeasurableSet I₁ :=
    MeasurableSet.univ.prod (measurableSet_le measurable_subtype_coe measurable_const)
  have hI₁_fin : P I₁ < ⊤ := by
    rw [Measure.prod_apply hI₁_meas]
    have hvol1 : V₀ {r : Ioi (0 : ℝ) | (r : ℝ) ≤ 1} ≤ ENNReal.ofReal 1 := by
      have hV₀_eq : V₀ = (volume : Measure ℝ).comap Subtype.val := by
        simp [V₀, Measure.volumeIoiPow]
      rw [hV₀_eq, (MeasurableEmbedding.subtype_coe measurableSet_Ioi).comap_apply]
      have hsub : Subtype.val '' {r : Ioi (0 : ℝ) | (r : ℝ) ≤ 1} ⊆ Icc (0 : ℝ) 1 := by
        rintro x ⟨r, hr, rfl⟩; exact ⟨r.2.le, hr⟩
      calc volume (Subtype.val '' {r : Ioi (0 : ℝ) | (r : ℝ) ≤ 1})
          ≤ volume (Icc (0 : ℝ) 1) := measure_mono hsub
        _ = ENNReal.ofReal 1 := by simp [Real.volume_Icc]
    calc ∫⁻ θ, V₀ (Prod.mk θ ⁻¹' I₁) ∂S
        ≤ ∫⁻ _, ENNReal.ofReal 1 ∂S := lintegral_mono fun θ ↦ by
          have : Prod.mk θ ⁻¹' I₁ = {r : Ioi (0 : ℝ) | (r : ℝ) ≤ 1} := by ext r; simp [I₁]
          rw [this]; exact hvol1
      _ = ENNReal.ofReal 1 * S Set.univ := lintegral_const _
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top S Set.univ)
  have hdom_int : Integrable
      (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × Ioi (0 : ℝ) ↦
        I₁.indicator (fun _ ↦ (1 : ℝ)) p +
          H ((p.2 : ℝ) • (p.1 : EuclideanSpace ℝ (Fin d))) * (p.2 : ℝ) ^ 3 *
            B ((p.2 : ℝ) / lam)) P :=
    ((integrableOn_const hI₁_fin.ne).integrable_indicator hI₁_meas).add hB_int
  have hH_prod_meas : AEStronglyMeasurable
      (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × Ioi (0 : ℝ) ↦
        H ((p.2 : ℝ) • (p.1 : EuclideanSpace ℝ (Fin d)))) P :=
    (hH_meas.comp ((measurable_subtype_coe.comp measurable_snd).smul
      (measurable_subtype_coe.comp measurable_fst))).aestronglyMeasurable
  refine ⟨hdom_int.mono' hH_prod_meas (Filter.Eventually.of_forall fun p ↦ ?_),
    hdom_int.mono' (hH_prod_meas.mul
      ((measurable_subtype_coe.comp measurable_snd).pow_const 2).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun p ↦ ?_)⟩
  · have hr0 : 0 < (p.2 : ℝ) := p.2.2
    have hH0 : 0 ≤ H ((p.2 : ℝ) • (p.1 : EuclideanSpace ℝ (Fin d))) := hH_nonneg _
    rw [Real.norm_of_nonneg hH0]
    by_cases hr1 : (p.2 : ℝ) ≤ 1
    · have hpI : p ∈ I₁ := ⟨mem_univ _, hr1⟩
      rw [Set.indicator_of_mem hpI]
      have hB0 : 0 ≤ H ((p.2 : ℝ) • (p.1 : EuclideanSpace ℝ (Fin d))) * (p.2 : ℝ) ^ 3 *
          B ((p.2 : ℝ) / lam) := by
        have := hB_ge_two ((p.2 : ℝ) / lam) (div_nonneg hr0.le hlam.le)
        positivity
      linarith [hH_le_one ((p.2 : ℝ) • (p.1 : EuclideanSpace ℝ (Fin d)))]
    · push Not at hr1
      have hpI : p ∉ I₁ := fun h ↦ not_le.mpr hr1 h.2
      rw [Set.indicator_of_notMem hpI, zero_add]
      have hr3 : 1 ≤ (p.2 : ℝ) ^ 3 := one_le_pow₀ hr1.le
      have hB2 : 1 ≤ B ((p.2 : ℝ) / lam) := by
        linarith [hB_ge_two ((p.2 : ℝ) / lam) (div_nonneg hr0.le hlam.le)]
      calc H ((p.2 : ℝ) • (p.1 : EuclideanSpace ℝ (Fin d)))
          = H ((p.2 : ℝ) • (p.1 : EuclideanSpace ℝ (Fin d))) * 1 * 1 := by ring
        _ ≤ H ((p.2 : ℝ) • (p.1 : EuclideanSpace ℝ (Fin d))) * (p.2 : ℝ) ^ 3 *
              B ((p.2 : ℝ) / lam) := by gcongr
  · have hr0 : 0 < (p.2 : ℝ) := p.2.2
    have hH0 : 0 ≤ H ((p.2 : ℝ) • (p.1 : EuclideanSpace ℝ (Fin d))) := hH_nonneg _
    have hH0' : 0 ≤ H ((p.2 : ℝ) • (p.1 : EuclideanSpace ℝ (Fin d))) * (p.2 : ℝ) ^ 2 := by
      positivity
    rw [Real.norm_of_nonneg hH0']
    by_cases hr1 : (p.2 : ℝ) ≤ 1
    · have hpI : p ∈ I₁ := ⟨mem_univ _, hr1⟩
      rw [Set.indicator_of_mem hpI]
      have hr2 : (p.2 : ℝ) ^ 2 ≤ 1 := pow_le_one₀ hr0.le hr1
      have hB0 : 0 ≤ H ((p.2 : ℝ) • (p.1 : EuclideanSpace ℝ (Fin d))) * (p.2 : ℝ) ^ 3 *
          B ((p.2 : ℝ) / lam) := by
        have := hB_ge_two ((p.2 : ℝ) / lam) (div_nonneg hr0.le hlam.le)
        positivity
      nlinarith [hH_le_one ((p.2 : ℝ) • (p.1 : EuclideanSpace ℝ (Fin d)))]
    · push Not at hr1
      have hpI : p ∉ I₁ := fun h ↦ not_le.mpr hr1 h.2
      rw [Set.indicator_of_notMem hpI, zero_add]
      have hr23 : (p.2 : ℝ) ^ 2 ≤ (p.2 : ℝ) ^ 3 :=
        pow_le_pow_right₀ hr1.le (by norm_num)
      have hB2 : 1 ≤ B ((p.2 : ℝ) / lam) := by
        linarith [hB_ge_two ((p.2 : ℝ) / lam) (div_nonneg hr0.le hlam.le)]
      calc H ((p.2 : ℝ) • (p.1 : EuclideanSpace ℝ (Fin d))) * (p.2 : ℝ) ^ 2
          = H ((p.2 : ℝ) • (p.1 : EuclideanSpace ℝ (Fin d))) * (p.2 : ℝ) ^ 2 * 1 := by ring
        _ ≤ H ((p.2 : ℝ) • (p.1 : EuclideanSpace ℝ (Fin d))) * (p.2 : ℝ) ^ 3 *
              B ((p.2 : ℝ) / lam) := by gcongr

/-- General leading-order moment functional (first part of `Proposition 3.1`,
`\label{proposition:leading-moments}`):
$\frac{1}{\lambda c_d} \int_0^\infty \int_{\mathbb{S}^{d-1}} H(r\theta) \langle\theta,\mu\rangle^2
\,d\Omega(\theta)\,dr + \frac{1}{12\lambda^3 c_d} \int_0^\infty r^2 \int_{\mathbb{S}^{d-1}}
H(r\theta)[3\langle\theta,\Delta\theta\rangle^2 - \langle\theta,\mu\rangle^4 -
4\langle\theta,\mu\rangle\sum_{ijk}\kappa_{ijk}\theta_i\theta_j\theta_k]\,d\Omega(\theta)\,dr$. -/
noncomputable def leadingMomentsGeneralApprox {d : ℕ}
    (H : EuclideanSpace ℝ (Fin d) → ℝ)
    (μ : EuclideanSpace ℝ (Fin d)) (Δ : Matrix (Fin d) (Fin d) ℝ)
    (κ : Fin d → Fin d → Fin d → ℝ) (lam : ℝ) : ℝ :=
  let S := (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere
  let cd := TauCeti.roundSphereVolume d
  (1 / lam) * (1 / cd) *
    ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      (∫ r in Ioi (0 : ℝ), H (r • (θ : EuclideanSpace ℝ (Fin d)))) *
        ⟪θ.val, μ⟫_ℝ ^ 2 ∂S +
  (1 / lam ^ 3) * (1 / (12 * cd)) *
    ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      (∫ r in Ioi (0 : ℝ), H (r • (θ : EuclideanSpace ℝ (Fin d))) * r ^ 2) *
        (3 * ⟪θ.val, WithLp.toLp 2 (Δ.mulVec θ.val)⟫_ℝ ^ 2 -
          ⟪θ.val, μ⟫_ℝ ^ 4 -
          4 * ⟪θ.val, μ⟫_ℝ *
            (∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d,
              κ i j k * θ.val i * θ.val j * θ.val k)) ∂S

/-- Single-scale fourth-order polar Taylor bound (`\eqref{align:taylor-expansion-in-proof}` and
first part of `Proposition 3.1`): for any `d ≥ 1`, `M > 0`, and `λ > 0`, there exists `C > 0`
(depending only on `d` and `M`) such that for any probability measures `μ, ν` with finite third
moments, $C^5$ log-characteristic functions `U, V`, envelope `H`, and $C^5_r$ bound `B`,
`|\mathcal{D}^2(\mu, \nu) - \mathrm{leadingMomentsGeneralApprox}(H, \Delta\mu, \Delta\Sigma,
\Delta\kappa, \lambda)|` is bounded by `C * (1 / λ^4) * ∫_{\mathbb{S}^{d-1}} ∫_0^∞ H(rθ) r^3
B(r/λ) dr dΩ(θ)`. -/
theorem energyDistanceSq_polar_taylor_single (d : ℕ) (hd : 1 ≤ d) {M : ℝ} (hM : 0 < M) :
    ∃ C > 0, ∀ (lam : ℝ), 0 < lam →
      ∀ (μ ν : Measure (EuclideanSpace ℝ (Fin d)))
        [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
        Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 3) μ →
        Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ 3) ν →
        ∀ (U V : EuclideanSpace ℝ (Fin d) → ℂ)
          (H : EuclideanSpace ℝ (Fin d) → ℝ) (B : ℝ → ℝ),
          ContDiff ℝ 5 U → ContDiff ℝ 5 V → U 0 = 0 → V 0 = 0 →
          (∀ ξ, charFun μ ξ = Complex.exp (U ξ)) →
          (∀ ξ, charFun ν ξ = Complex.exp (V ξ)) →
          (∀ ω, 0 ≤ H ω) → Measurable H →
          (∀ ξ, ‖Complex.exp ((U ξ + V ξ) / 2)‖ ^ 2 = H (lam • ξ)) →
          c5BallNorm (Complex.exp ∘ (U - V)) 1 + c5BallNorm (Complex.exp ∘ (-(U - V))) 1 ≤ M →
          (∀ r, 0 ≤ r →
            c5BallNorm (Complex.exp ∘ (U - V)) r + c5BallNorm (Complex.exp ∘ (-(U - V))) r ≤ B r) →
          Integrable (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × Ioi (0 : ℝ) ↦
            H ((p.2 : ℝ) • (p.1 : EuclideanSpace ℝ (Fin d))) * (p.2 : ℝ) ^ 3 * B ((p.2 : ℝ) / lam))
            ((volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere.prod (Measure.volumeIoiPow 0)) →
          |energyDistanceSq μ ν -
            leadingMomentsGeneralApprox H (meanDiff μ ν) (covDiff μ ν) (skewDiff μ ν) lam| ≤
            C * ((1 / lam ^ 4) *
              ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
                (∫ r in Ioi (0 : ℝ),
                  H (r • (θ : EuclideanSpace ℝ (Fin d))) * r ^ 3 * B (r / lam))
                ∂(volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere) := by
  obtain ⟨C₀, hC₀_pos, hpt⟩ := abs_coshDiffSq_sub_taylor_le_logCharFun_diff d hM
  let cd := TauCeti.roundSphereVolume d
  have hcd_pos : 0 < cd := TauCeti.roundSphereVolume_pos d
  refine ⟨C₀ / cd, div_pos hC₀_pos hcd_pos, fun lam hlam μ ν _ _ hμ3 hν3 U V H B
    hU hV hU0 hV0 hμU hνV hH0 hHmeas hHscale hM1 hBbound hBint ↦ ?_⟩
  have hμ1 : Integrable id μ := integrable_id_of_integrable_norm_cube μ hμ3
  have hν1 : Integrable id ν := integrable_id_of_integrable_norm_cube ν hν3
  have hH_le_one : ∀ ω, H ω ≤ 1 := envelope_le_one hlam hμU hνV hHscale
  have hW_cd : ContDiff ℝ 5 (U - V) := hU.sub hV
  have hW0 : (U - V) 0 = 0 := by simp [hU0, hV0]
  have hB_ge_two : ∀ r, 0 ≤ r → 2 ≤ B r := fun r hr ↦
    le_trans (two_le_c5BallNorm_add_exp_neg hW_cd hW0 hr) (hBbound r hr)
  have hcum := energyDistanceSq_eq_cumulant_ratio d hd hμ1 hν1 hμU hνV
  have hratio_eq : (fun ξ : EuclideanSpace ℝ (Fin d) ↦
      ‖Complex.exp ((U ξ + V ξ) / 2)‖ ^ 2 / ‖ξ‖ ^ (d + 1) *
        ‖Complex.exp ((U ξ - V ξ) / 2) - Complex.exp (-(U ξ - V ξ) / 2)‖ ^ 2) =
      fun ξ ↦ (H (lam • ξ) / ‖ξ‖ ^ (d + 1)) * coshDiffSq (U - V) ξ := by
    ext ξ; rw [hHscale ξ]; rfl
  have hint_ratio : Integrable (fun ξ : EuclideanSpace ℝ (Fin d) ↦
      (H (lam • ξ) / ‖ξ‖ ^ (d + 1)) * coshDiffSq (U - V) ξ) volume := by
    rw [← hratio_eq]
    have hfour := integrable_norm_charFun_sub_sq_div_norm_rpow d hd hμ1 hν1
    refine hfour.congr (Filter.Eventually.of_forall fun ξ ↦ ?_)
    dsimp only; rw [norm_charFun_sub_sq_eq μ ν hμU hνV ξ, mul_div_right_comm]
  rw [hcum, hratio_eq, polar_scaled_integral_eq hd hlam H (coshDiffSq (U - V)) hint_ratio]
  have ⟨hH_int_prod, hHr2_int_prod⟩ :=
    integrable_polar_taylor_terms hH0 hH_le_one hHmeas hB_ge_two hlam hBint
  let S := (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere
  let V₀ := Measure.volumeIoiPow 0
  have hS_fin : IsFiniteMeasure S :=
    ⟨by rw [TauCeti.toSphere_volume_apply_univ]; exact ENNReal.ofReal_lt_top⟩
  have hU4 : ContDiffAt ℝ 4 U 0 := hU.contDiffAt.of_le (by norm_num)
  have hV4 : ContDiffAt ℝ 4 V 0 := hV.contDiffAt.of_le (by norm_num)
  have hμU_nhds : charFun μ =ᶠ[𝓝 0] Complex.exp ∘ U := Filter.Eventually.of_forall hμU
  have hνV_nhds : charFun ν =ᶠ[𝓝 0] Complex.exp ∘ V := Filter.Eventually.of_forall hνV
  have hpsi : ∀ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      psiCoeff (U - V) 2 θ.val = 2 * ⟪θ.val, meanDiff μ ν⟫_ℝ ^ 2 ∧
      psiCoeff (U - V) 4 θ.val =
        6 * ⟪θ.val, WithLp.toLp 2 ((covDiff μ ν).mulVec θ.val)⟫_ℝ ^ 2 -
          2 * ⟪θ.val, meanDiff μ ν⟫_ℝ ^ 4 -
          8 * ⟪θ.val, meanDiff μ ν⟫_ℝ *
            (∑ i, ∑ j, ∑ k, skewDiff μ ν i j k * θ.val i * θ.val j * θ.val k) := by
    intro θ
    have h := psiCoeff_logCharFun_diff μ ν hμ3 hν3 hU4 hV4 hU0 hV0 hμU_nhds hνV_nhds θ.val
    exact ⟨h.2.2.1, h.2.2.2.2⟩
  have hray_pt : ∀ (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (r : ℝ), 0 < r →
      |(H (r • θ.val) / r ^ 2) * coshDiffSq (U - V) ((r / lam) • θ.val) -
        ((1 / (2 * lam ^ 2)) * H (r • θ.val) * psiCoeff (U - V) 2 θ.val +
         (1 / (24 * lam ^ 4)) * (H (r • θ.val) * r ^ 2) * psiCoeff (U - V) 4 θ.val)| ≤
      (C₀ / lam ^ 5) * (H (r • θ.val) * r ^ 3 * B (r / lam)) := by
    intro θ r hr
    have hθ_norm : ‖θ.val‖ = 1 := mem_sphere_zero_iff_norm.mp θ.2
    have hrlam_nn : 0 ≤ r / lam := div_nonneg hr.le hlam.le
    have h1 := hpt μ ν hμ3 hν3 U V hU hV hU0 hV0 hμU_nhds hνV_nhds hM1 hrlam_nn hθ_norm
    have h2 : c5BallNorm (Complex.exp ∘ (U - V)) (r / lam) +
        c5BallNorm (Complex.exp ∘ (-(U - V))) (r / lam) ≤ B (r / lam) := hBbound (r / lam) hrlam_nn
    have hH_nn : 0 ≤ H (r • θ.val) / r ^ 2 := div_nonneg (hH0 _) (sq_nonneg r)
    have hdiff_eq : (H (r • θ.val) / r ^ 2) * coshDiffSq (U - V) ((r / lam) • θ.val) -
        ((1 / (2 * lam ^ 2)) * H (r • θ.val) * psiCoeff (U - V) 2 θ.val +
         (1 / (24 * lam ^ 4)) * (H (r • θ.val) * r ^ 2) * psiCoeff (U - V) 4 θ.val) =
        (H (r • θ.val) / r ^ 2) *
          (coshDiffSq (U - V) ((r / lam) • θ.val) -
            (((r / lam) ^ 2 / 2) * psiCoeff (U - V) 2 θ.val +
             ((r / lam) ^ 4 / 24) * psiCoeff (U - V) 4 θ.val)) := by
      field_simp [hr.ne', hlam.ne']
    rw [hdiff_eq, abs_mul, abs_of_nonneg hH_nn]
    calc
      (H (r • θ.val) / r ^ 2) *
          |coshDiffSq (U - V) ((r / lam) • θ.val) -
            (((r / lam) ^ 2 / 2) * psiCoeff (U - V) 2 θ.val +
             ((r / lam) ^ 4 / 24) * psiCoeff (U - V) 4 θ.val)|
        ≤ (H (r • θ.val) / r ^ 2) *
            (C₀ * (r / lam) ^ 5 * B (r / lam)) :=
          mul_le_mul_of_nonneg_left
            (h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))) hH_nn
      _ = (C₀ / lam ^ 5) * (H (r • θ.val) * r ^ 3 * B (r / lam)) := by
          have hr5 : r ^ 5 = r ^ 2 * r ^ 3 := by ring
          rw [div_pow, hr5]; field_simp [hr.ne', hlam.ne']
  have hmap_V0 : V₀.map (Subtype.val : Ioi (0 : ℝ) → ℝ) = volume.restrict (Ioi 0) := by
    refine Measure.ext fun s hs ↦ ?_
    rw [Measure.map_apply measurable_subtype_coe hs, Measure.restrict_apply hs]
    have h1 : V₀ (Subtype.val ⁻¹' s) =
        ∫⁻ r : Ioi (0 : ℝ), s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (r : ℝ) ∂V₀ := by
      have hind_eq : (fun r : Ioi (0 : ℝ) ↦ s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (r : ℝ)) =
          (Subtype.val ⁻¹' s).indicator (fun _ ↦ (1 : ℝ≥0∞)) := rfl
      rw [hind_eq, lintegral_indicator (measurable_subtype_coe hs), lintegral_one,
        Measure.restrict_apply_univ]
    rw [h1]
    dsimp only [V₀]
    rw [TauCeti.lintegral_volumeIoiPow 0 (fun r : ℝ ↦ s.indicator (fun _ ↦ (1 : ℝ≥0∞)) r)]
    simp [lintegral_indicator hs]
  have hIoi_of_pow0 : ∀ {f : ℝ → ℝ},
      Integrable (fun r : Ioi (0 : ℝ) ↦ f r) V₀ → IntegrableOn f (Ioi 0) volume := by
    intro f hf
    unfold IntegrableOn
    rw [← hmap_V0]
    exact (MeasurableEmbedding.subtype_coe measurableSet_Ioi).integrable_map_iff.mpr hf
  have hB_ray_int : ∀ᵐ θ ∂S, IntegrableOn
      (fun r : ℝ ↦ H (r • θ.val) * r ^ 3 * B (r / lam)) (Ioi 0) volume := by
    have hprod := (integrable_prod_iff hBint.aestronglyMeasurable).mp hBint
    filter_upwards [hprod.1] with θ hθ
    exact hIoi_of_pow0 hθ
  have hH_ray_int : ∀ᵐ θ ∂S, IntegrableOn (fun r : ℝ ↦ H (r • θ.val)) (Ioi 0) volume := by
    have hprod := (integrable_prod_iff hH_int_prod.aestronglyMeasurable).mp hH_int_prod
    filter_upwards [hprod.1] with θ hθ
    exact hIoi_of_pow0 hθ
  have hHr2_ray_int : ∀ᵐ θ ∂S, IntegrableOn (fun r : ℝ ↦ H (r • θ.val) * r ^ 2) (Ioi 0) volume := by
    have hprod := (integrable_prod_iff hHr2_int_prod.aestronglyMeasurable).mp hHr2_int_prod
    filter_upwards [hprod.1] with θ hθ
    exact hIoi_of_pow0 hθ
  have hcosh_ray_int : ∀ᵐ θ ∂S, IntegrableOn
      (fun r : ℝ ↦ (H (r • θ.val) / r ^ 2) * coshDiffSq (U - V) ((r / lam) • θ.val))
      (Ioi 0) volume := by
    filter_upwards [hB_ray_int, hH_ray_int, hHr2_ray_int] with θ hBθ hHθ hHr2θ
    have hlin : IntegrableOn (fun r : ℝ ↦
        (1 / (2 * lam ^ 2)) * H (r • θ.val) * psiCoeff (U - V) 2 θ.val +
        (1 / (24 * lam ^ 4)) * (H (r • θ.val) * r ^ 2) * psiCoeff (U - V) 4 θ.val +
        (C₀ / lam ^ 5) * (H (r • θ.val) * r ^ 3 * B (r / lam))) (Ioi 0) volume :=
      (((hHθ.const_mul _).mul_const _).add ((hHr2θ.const_mul _).mul_const _)).add
        (hBθ.const_mul _)
    have hmeas : AEStronglyMeasurable
        (fun r : ℝ ↦ (H (r • θ.val) / r ^ 2) * coshDiffSq (U - V) ((r / lam) • θ.val))
        (volume.restrict (Ioi 0)) := by
      have hc : Continuous (fun r : ℝ ↦ coshDiffSq (U - V) ((r / lam) • θ.val)) := by
        simp_rw [coshDiffSq_def]; fun_prop
      exact ((hHmeas.comp (measurable_id.smul measurable_const)).div
        (measurable_id.pow_const 2)).aestronglyMeasurable.mul hc.aestronglyMeasurable
    refine hlin.mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hnn : 0 ≤ (H (r • θ.val) / r ^ 2) * coshDiffSq (U - V) ((r / lam) • θ.val) :=
      mul_nonneg (div_nonneg (hH0 _) (sq_nonneg r)) (coshDiffSq_nonneg _ _)
    rw [Real.norm_of_nonneg hnn]
    have hpt_r := abs_sub_le_iff.mp (hray_pt θ r hr)
    linarith [hpt_r.1]
  have hray_int_bound : ∀ᵐ θ ∂S,
      |(∫ r in Ioi (0 : ℝ), (H (r • θ.val) / r ^ 2) * coshDiffSq (U - V) ((r / lam) • θ.val)) -
        ((1 / (2 * lam ^ 2)) * (∫ r in Ioi (0 : ℝ), H (r • θ.val)) * psiCoeff (U - V) 2 θ.val +
         (1 / (24 * lam ^ 4)) * (∫ r in Ioi (0 : ℝ), H (r • θ.val) * r ^ 2) *
           psiCoeff (U - V) 4 θ.val)| ≤
      (C₀ / lam ^ 5) * ∫ r in Ioi (0 : ℝ), H (r • θ.val) * r ^ 3 * B (r / lam) := by
    filter_upwards [hcosh_ray_int, hH_ray_int, hHr2_ray_int, hB_ray_int] with θ hcθ hHθ hHr2θ hBθ
    have hlin_eq :
        (1 / (2 * lam ^ 2)) * (∫ r in Ioi (0 : ℝ), H (r • θ.val)) * psiCoeff (U - V) 2 θ.val +
        (1 / (24 * lam ^ 4)) * (∫ r in Ioi (0 : ℝ), H (r • θ.val) * r ^ 2) *
          psiCoeff (U - V) 4 θ.val =
        ∫ r in Ioi (0 : ℝ),
          ((1 / (2 * lam ^ 2)) * H (r • θ.val) * psiCoeff (U - V) 2 θ.val +
           (1 / (24 * lam ^ 4)) * (H (r • θ.val) * r ^ 2) * psiCoeff (U - V) 4 θ.val) := by
      rw [integral_add ((hHθ.const_mul _).mul_const _) ((hHr2θ.const_mul _).mul_const _),
        integral_mul_const, integral_const_mul, integral_mul_const, integral_const_mul]
    have hsub_r :
        (∫ r in Ioi (0 : ℝ), (H (r • θ.val) / r ^ 2) * coshDiffSq (U - V) ((r / lam) • θ.val)) -
        (∫ r in Ioi (0 : ℝ),
          ((1 / (2 * lam ^ 2)) * H (r • θ.val) * psiCoeff (U - V) 2 θ.val +
           (1 / (24 * lam ^ 4)) * (H (r • θ.val) * r ^ 2) * psiCoeff (U - V) 4 θ.val)) =
        ∫ r in Ioi (0 : ℝ),
          ((H (r • θ.val) / r ^ 2) * coshDiffSq (U - V) ((r / lam) • θ.val) -
           ((1 / (2 * lam ^ 2)) * H (r • θ.val) * psiCoeff (U - V) 2 θ.val +
            (1 / (24 * lam ^ 4)) * (H (r • θ.val) * r ^ 2) * psiCoeff (U - V) 4 θ.val)) :=
      (integral_sub hcθ (((hHθ.const_mul _).mul_const _).add
        ((hHr2θ.const_mul _).mul_const _))).symm
    rw [hlin_eq, hsub_r, ← integral_const_mul]
    calc
      |∫ r in Ioi (0 : ℝ),
          ((H (r • θ.val) / r ^ 2) * coshDiffSq (U - V) ((r / lam) • θ.val) -
            ((1 / (2 * lam ^ 2)) * H (r • θ.val) * psiCoeff (U - V) 2 θ.val +
             (1 / (24 * lam ^ 4)) * (H (r • θ.val) * r ^ 2) * psiCoeff (U - V) 4 θ.val))|
        ≤ ∫ r in Ioi (0 : ℝ),
            |(H (r • θ.val) / r ^ 2) * coshDiffSq (U - V) ((r / lam) • θ.val) -
              ((1 / (2 * lam ^ 2)) * H (r • θ.val) * psiCoeff (U - V) 2 θ.val +
               (1 / (24 * lam ^ 4)) * (H (r • θ.val) * r ^ 2) * psiCoeff (U - V) 4 θ.val)| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ r in Ioi (0 : ℝ), (C₀ / lam ^ 5) * (H (r • θ.val) * r ^ 3 * B (r / lam)) := by
          have habs_int : IntegrableOn (fun r : ℝ ↦
              |(H (r • θ.val) / r ^ 2) * coshDiffSq (U - V) ((r / lam) • θ.val) -
                ((1 / (2 * lam ^ 2)) * H (r • θ.val) * psiCoeff (U - V) 2 θ.val +
                 (1 / (24 * lam ^ 4)) * (H (r • θ.val) * r ^ 2) * psiCoeff (U - V) 4 θ.val)|)
              (Ioi 0) volume :=
            (hcθ.sub (((hHθ.const_mul _).mul_const _).add
              ((hHr2θ.const_mul _).mul_const _))).abs
          exact setIntegral_mono_on habs_int (hBθ.const_mul _) measurableSet_Ioi
            fun r hr ↦ hray_pt θ r hr
  have hB_S_int : Integrable (fun θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
      ∫ r in Ioi (0 : ℝ), H (r • θ.val) * r ^ 3 * B (r / lam)) S := by
    have h1 := ((integrable_prod_iff hBint.aestronglyMeasurable).mp hBint).2
    refine h1.congr (Filter.Eventually.of_forall fun θ ↦ ?_)
    have hnn : ∀ r : Ioi (0 : ℝ),
        ‖H ((r : ℝ) • θ.val) * (r : ℝ) ^ 3 * B ((r : ℝ) / lam)‖ =
          H ((r : ℝ) • θ.val) * (r : ℝ) ^ 3 * B ((r : ℝ) / lam) := fun r ↦
      Real.norm_of_nonneg (mul_nonneg (mul_nonneg (hH0 _) (pow_nonneg r.2.le 3))
        (le_trans (by norm_num) (hB_ge_two _ (div_nonneg r.2.le hlam.le))))
    simp_rw [hnn]
    simpa using TauCeti.integral_volumeIoiPow 0
      (fun r : ℝ ↦ H (r • θ.val) * r ^ 3 * B (r / lam))
  have hH_S_int : Integrable (fun θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
      ∫ r in Ioi (0 : ℝ), H (r • θ.val)) S := by
    have h1 := ((integrable_prod_iff hH_int_prod.aestronglyMeasurable).mp hH_int_prod).2
    refine h1.congr (Filter.Eventually.of_forall fun θ ↦ ?_)
    have hnn : ∀ r : Ioi (0 : ℝ), ‖H ((r : ℝ) • θ.val)‖ = H ((r : ℝ) • θ.val) := fun r ↦
      Real.norm_of_nonneg (hH0 _)
    simp_rw [hnn]
    simpa using TauCeti.integral_volumeIoiPow 0 (fun r : ℝ ↦ H (r • θ.val))
  have hHr2_S_int : Integrable (fun θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
      ∫ r in Ioi (0 : ℝ), H (r • θ.val) * r ^ 2) S := by
    have h1 := ((integrable_prod_iff hHr2_int_prod.aestronglyMeasurable).mp hHr2_int_prod).2
    refine h1.congr (Filter.Eventually.of_forall fun θ ↦ ?_)
    have hnn : ∀ r : Ioi (0 : ℝ),
        ‖H ((r : ℝ) • θ.val) * (r : ℝ) ^ 2‖ = H ((r : ℝ) • θ.val) * (r : ℝ) ^ 2 := fun r ↦
      Real.norm_of_nonneg (mul_nonneg (hH0 _) (sq_nonneg _))
    simp_rw [hnn]
    simpa using TauCeti.integral_volumeIoiPow 0 (fun r : ℝ ↦ H (r • θ.val) * r ^ 2)
  have hpsi2_cont : Continuous (fun θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
      psiCoeff (U - V) 2 θ.val) := by
    have : (fun θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦ psiCoeff (U - V) 2 θ.val) =
        fun θ ↦ 2 * ⟪θ.val, meanDiff μ ν⟫_ℝ ^ 2 := funext fun θ ↦ (hpsi θ).1
    rw [this]; fun_prop
  have hpsi4_cont : Continuous (fun θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
      psiCoeff (U - V) 4 θ.val) := by
    have : (fun θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦ psiCoeff (U - V) 4 θ.val) =
        fun θ ↦ 6 * ⟪θ.val, WithLp.toLp 2 ((covDiff μ ν).mulVec θ.val)⟫_ℝ ^ 2 -
          2 * ⟪θ.val, meanDiff μ ν⟫_ℝ ^ 4 -
          8 * ⟪θ.val, meanDiff μ ν⟫_ℝ *
            (∑ i, ∑ j, ∑ k, skewDiff μ ν i j k * θ.val i * θ.val j * θ.val k) :=
      funext fun θ ↦ (hpsi θ).2
    rw [this]; fun_prop
  have hterm2_S_int : Integrable (fun θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
      (1 / (2 * lam ^ 2)) * (∫ r in Ioi (0 : ℝ), H (r • θ.val)) * psiCoeff (U - V) 2 θ.val) S := by
    obtain ⟨C2, hC2⟩ := isCompact_univ.exists_bound_of_continuousOn hpsi2_cont.continuousOn
    have hmul : Integrable (fun θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
        psiCoeff (U - V) 2 θ.val *
          ((1 / (2 * lam ^ 2)) * ∫ r in Ioi (0 : ℝ), H (r • θ.val))) S :=
      (hH_S_int.const_mul _).bdd_mul hpsi2_cont.aestronglyMeasurable
        (Filter.Eventually.of_forall fun θ ↦ hC2 θ (Set.mem_univ _))
    exact hmul.congr (Filter.Eventually.of_forall fun θ ↦ mul_comm _ _)
  have hterm4_S_int : Integrable (fun θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
      (1 / (24 * lam ^ 4)) * (∫ r in Ioi (0 : ℝ), H (r • θ.val) * r ^ 2) *
        psiCoeff (U - V) 4 θ.val) S := by
    obtain ⟨C4, hC4⟩ := isCompact_univ.exists_bound_of_continuousOn hpsi4_cont.continuousOn
    have hmul : Integrable (fun θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
        psiCoeff (U - V) 4 θ.val *
          ((1 / (24 * lam ^ 4)) * ∫ r in Ioi (0 : ℝ), H (r • θ.val) * r ^ 2)) S :=
      (hHr2_S_int.const_mul _).bdd_mul hpsi4_cont.aestronglyMeasurable
        (Filter.Eventually.of_forall fun θ ↦ hC4 θ (Set.mem_univ _))
    exact hmul.congr (Filter.Eventually.of_forall fun θ ↦ mul_comm _ _)
  have hcosh_S_int : Integrable (fun θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
      ∫ r in Ioi (0 : ℝ), (H (r • θ.val) / r ^ 2) * coshDiffSq (U - V) ((r / lam) • θ.val)) S := by
    have hdom_S : Integrable (fun θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
        ((1 / (2 * lam ^ 2)) * (∫ r in Ioi (0 : ℝ), H (r • θ.val)) * psiCoeff (U - V) 2 θ.val +
         (1 / (24 * lam ^ 4)) * (∫ r in Ioi (0 : ℝ), H (r • θ.val) * r ^ 2) *
           psiCoeff (U - V) 4 θ.val) +
        (C₀ / lam ^ 5) * ∫ r in Ioi (0 : ℝ), H (r • θ.val) * r ^ 3 * B (r / lam)) S :=
      (hterm2_S_int.add hterm4_S_int).add (hB_S_int.const_mul _)
    have hmeas_S : AEStronglyMeasurable
        (fun θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
          ∫ r in Ioi (0 : ℝ), (H (r • θ.val) / r ^ 2) * coshDiffSq (U - V) ((r / lam) • θ.val))
        S := by
      have hc : Continuous
          (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × Ioi (0 : ℝ) ↦
            coshDiffSq (U - V) (((p.2 : ℝ) / lam) • p.1.val)) := by
        simp_rw [coshDiffSq_def]; fun_prop
      have hm : Measurable
          (Function.uncurry
            (fun (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (r : Ioi (0 : ℝ)) ↦
              (H ((r : ℝ) • θ.val) / (r : ℝ) ^ 2) *
                coshDiffSq (U - V) (((r : ℝ) / lam) • θ.val))) :=
        ((hHmeas.comp ((measurable_subtype_coe.comp measurable_snd).smul
          (measurable_subtype_coe.comp measurable_fst))).div
          ((measurable_subtype_coe.comp measurable_snd).pow_const 2)).mul hc.measurable
      have hsm := hm.stronglyMeasurable.integral_prod_right (ν := V₀)
      refine hsm.aestronglyMeasurable.congr (Filter.Eventually.of_forall fun θ ↦ ?_)
      simpa [V₀] using TauCeti.integral_volumeIoiPow 0
        (fun r : ℝ ↦ (H (r • θ.val) / r ^ 2) * coshDiffSq (U - V) ((r / lam) • θ.val))
    refine hdom_S.mono' hmeas_S ?_
    filter_upwards [hray_int_bound] with θ hbd
    have hnn : 0 ≤ ∫ r in Ioi (0 : ℝ),
        (H (r • θ.val) / r ^ 2) * coshDiffSq (U - V) ((r / lam) • θ.val) :=
      setIntegral_nonneg measurableSet_Ioi fun r _ ↦
        mul_nonneg (div_nonneg (hH0 _) (sq_nonneg r)) (coshDiffSq_nonneg _ _)
    rw [Real.norm_of_nonneg hnn]
    linarith [(abs_sub_le_iff.mp hbd).1]
  have hS_bound :
      |(∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
          (∫ r in Ioi (0 : ℝ), (H (r • θ.val) / r ^ 2) * coshDiffSq (U - V) ((r / lam) • θ.val))
          ∂S) -
        ((1 / (2 * lam ^ 2)) * ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
          (∫ r in Ioi (0 : ℝ), H (r • θ.val)) * psiCoeff (U - V) 2 θ.val ∂S +
         (1 / (24 * lam ^ 4)) * ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
          (∫ r in Ioi (0 : ℝ), H (r • θ.val) * r ^ 2) * psiCoeff (U - V) 4 θ.val ∂S)| ≤
      (C₀ / lam ^ 5) * ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        (∫ r in Ioi (0 : ℝ), H (r • θ.val) * r ^ 3 * B (r / lam)) ∂S := by
    have hlin_S :
        (1 / (2 * lam ^ 2)) * ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
          (∫ r in Ioi (0 : ℝ), H (r • θ.val)) * psiCoeff (U - V) 2 θ.val ∂S +
        (1 / (24 * lam ^ 4)) * ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
          (∫ r in Ioi (0 : ℝ), H (r • θ.val) * r ^ 2) * psiCoeff (U - V) 4 θ.val ∂S =
        ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
          ((1 / (2 * lam ^ 2)) * (∫ r in Ioi (0 : ℝ), H (r • θ.val)) * psiCoeff (U - V) 2 θ.val +
           (1 / (24 * lam ^ 4)) * (∫ r in Ioi (0 : ℝ), H (r • θ.val) * r ^ 2) *
             psiCoeff (U - V) 4 θ.val) ∂S := by
      have hadd_S :
          (∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
            ((1 / (2 * lam ^ 2)) * (∫ r in Ioi (0 : ℝ), H (r • θ.val)) * psiCoeff (U - V) 2 θ.val +
             (1 / (24 * lam ^ 4)) * (∫ r in Ioi (0 : ℝ), H (r • θ.val) * r ^ 2) *
               psiCoeff (U - V) 4 θ.val) ∂S) =
          (∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
            (1 / (2 * lam ^ 2)) * (∫ r in Ioi (0 : ℝ), H (r • θ.val)) *
              psiCoeff (U - V) 2 θ.val ∂S) +
          ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
            (1 / (24 * lam ^ 4)) * (∫ r in Ioi (0 : ℝ), H (r • θ.val) * r ^ 2) *
              psiCoeff (U - V) 4 θ.val ∂S :=
        integral_add hterm2_S_int hterm4_S_int
      rw [hadd_S]
      simp_rw [mul_assoc]
      rw [integral_const_mul, integral_const_mul]
    have hsub_S :
        (∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
          (∫ r in Ioi (0 : ℝ), (H (r • θ.val) / r ^ 2) * coshDiffSq (U - V) ((r / lam) • θ.val))
          ∂S) -
        ((1 / (2 * lam ^ 2)) * ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
          (∫ r in Ioi (0 : ℝ), H (r • θ.val)) * psiCoeff (U - V) 2 θ.val ∂S +
         (1 / (24 * lam ^ 4)) * ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
          (∫ r in Ioi (0 : ℝ), H (r • θ.val) * r ^ 2) * psiCoeff (U - V) 4 θ.val ∂S) =
        ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
          ((∫ r in Ioi (0 : ℝ), (H (r • θ.val) / r ^ 2) * coshDiffSq (U - V) ((r / lam) • θ.val)) -
           ((1 / (2 * lam ^ 2)) * (∫ r in Ioi (0 : ℝ), H (r • θ.val)) * psiCoeff (U - V) 2 θ.val +
            (1 / (24 * lam ^ 4)) * (∫ r in Ioi (0 : ℝ), H (r • θ.val) * r ^ 2) *
              psiCoeff (U - V) 4 θ.val)) ∂S := by
      rw [hlin_S]
      exact (integral_sub hcosh_S_int (hterm2_S_int.add hterm4_S_int)).symm
    rw [hsub_S, ← integral_const_mul]
    calc
      |∫ θ, ((∫ r in Ioi (0 : ℝ),
            (H (r • θ.val) / r ^ 2) * coshDiffSq (U - V) ((r / lam) • θ.val)) -
          ((1 / (2 * lam ^ 2)) * (∫ r in Ioi (0 : ℝ), H (r • θ.val)) * psiCoeff (U - V) 2 θ.val +
           (1 / (24 * lam ^ 4)) * (∫ r in Ioi (0 : ℝ), H (r • θ.val) * r ^ 2) *
             psiCoeff (U - V) 4 θ.val)) ∂S|
        ≤ ∫ θ, |(∫ r in Ioi (0 : ℝ),
            (H (r • θ.val) / r ^ 2) * coshDiffSq (U - V) ((r / lam) • θ.val)) -
          ((1 / (2 * lam ^ 2)) * (∫ r in Ioi (0 : ℝ), H (r • θ.val)) * psiCoeff (U - V) 2 θ.val +
           (1 / (24 * lam ^ 4)) * (∫ r in Ioi (0 : ℝ), H (r • θ.val) * r ^ 2) *
             psiCoeff (U - V) 4 θ.val)| ∂S := abs_integral_le_integral_abs
      _ ≤ ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
            (C₀ / lam ^ 5) * (∫ r in Ioi (0 : ℝ), H (r • θ.val) * r ^ 3 * B (r / lam)) ∂S :=
          integral_mono_ae (hcosh_S_int.sub (hterm2_S_int.add hterm4_S_int)).abs
            (hB_S_int.const_mul _) hray_int_bound
  have happrox_eq :
      leadingMomentsGeneralApprox H (meanDiff μ ν) (covDiff μ ν) (skewDiff μ ν) lam =
      cd⁻¹ * (lam * ((1 / (2 * lam ^ 2)) *
          ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
            (∫ r in Ioi (0 : ℝ), H (r • θ.val)) * psiCoeff (U - V) 2 θ.val ∂S +
        (1 / (24 * lam ^ 4)) *
          ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
            (∫ r in Ioi (0 : ℝ), H (r • θ.val) * r ^ 2) * psiCoeff (U - V) 4 θ.val ∂S)) := by
    have h2 : (∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
          (∫ r in Ioi (0 : ℝ), H (r • θ.val)) * psiCoeff (U - V) 2 θ.val ∂S) =
        2 * ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
          (∫ r in Ioi (0 : ℝ), H (r • θ.val)) * ⟪θ.val, meanDiff μ ν⟫_ℝ ^ 2 ∂S := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun θ ↦ ?_)
      dsimp only; rw [(hpsi θ).1]; ring
    have h4 : (∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
          (∫ r in Ioi (0 : ℝ), H (r • θ.val) * r ^ 2) * psiCoeff (U - V) 4 θ.val ∂S) =
        2 * ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
          (∫ r in Ioi (0 : ℝ), H (r • θ.val) * r ^ 2) *
            (3 * ⟪θ.val, WithLp.toLp 2 ((covDiff μ ν).mulVec θ.val)⟫_ℝ ^ 2 -
              ⟪θ.val, meanDiff μ ν⟫_ℝ ^ 4 -
              4 * ⟪θ.val, meanDiff μ ν⟫_ℝ *
                (∑ i, ∑ j, ∑ k, skewDiff μ ν i j k * θ.val i * θ.val j * θ.val k)) ∂S := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun θ ↦ ?_)
      dsimp only; rw [(hpsi θ).2]; ring
    rw [leadingMomentsGeneralApprox, h2, h4]
    dsimp only [cd, S]
    field_simp [hlam.ne', hcd_pos.ne']
    ring
  rw [happrox_eq, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hcd_pos),
    ← mul_sub, abs_mul, abs_of_pos hlam]
  calc
    cd⁻¹ * (lam *
        |(∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
            (∫ r in Ioi (0 : ℝ), (H (r • θ.val) / r ^ 2) * coshDiffSq (U - V) ((r / lam) • θ.val))
            ∂S) -
          ((1 / (2 * lam ^ 2)) * ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
            (∫ r in Ioi (0 : ℝ), H (r • θ.val)) * psiCoeff (U - V) 2 θ.val ∂S +
           (1 / (24 * lam ^ 4)) * ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
            (∫ r in Ioi (0 : ℝ), H (r • θ.val) * r ^ 2) * psiCoeff (U - V) 4 θ.val ∂S)|)
      ≤ cd⁻¹ * (lam * ((C₀ / lam ^ 5) *
          ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
            (∫ r in Ioi (0 : ℝ), H (r • θ.val) * r ^ 3 * B (r / lam)) ∂S)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hS_bound hlam.le) (inv_nonneg.mpr hcd_pos.le)
    _ = (C₀ / cd) * ((1 / lam ^ 4) *
          ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
            (∫ r in Ioi (0 : ℝ), H (r • θ.val) * r ^ 3 * B (r / lam)) ∂S) := by
        field_simp [hlam.ne', hcd_pos.ne']

end PolarTaylor

/-! ### Assumptions 3.1, Proposition 3.1, and Corollary 3.2 -/

section PropositionAndCorollary

/-- **Assumptions 3.1 (i)–(iii) (`\label{assumptions:leading-moments}`)** for a family of
probability distributions $(\mu_\lambda, \nu_\lambda)_{\lambda \ge \lambda_0}$ on
$\mathbb{R}^d$ ($d > 1$) with log-characteristic functions $U_\lambda, V_\lambda$, rapid decay
envelope $H$, and $C^5_r$ growth bound $B_\lambda$. -/
structure LeadingMomentsAssumptions (d : ℕ) where
  hd : 1 < d
  /-- Characteristic-function geometric-mean envelope $H : \mathbb{R}^d \to [0, \infty)$. -/
  H : EuclideanSpace ℝ (Fin d) → ℝ
  hH_nonneg : ∀ ω, 0 ≤ H ω
  hH_meas : Measurable H
  /-- Threshold scale parameter $\lambda_0 > 0$. -/
  lam₀ : ℝ
  hlam₀ : 0 < lam₀
  /-- Uniform $C^5$ bound on the unit ball for $e^{\pm W_\lambda}$ (`Assumptions 3.1 (iii)`). -/
  M_ball : ℝ
  hM_ball : 0 < M_ball
  /-- Sub-quartic radial growth exponent $b \in (0, 1)$ (`Assumptions 3.1 (iii)`). -/
  b : ℝ
  hb_pos : 0 < b
  hb_lt : b < 1
  /-- Radial envelope decay constant $C > 0$ (`Assumptions 3.1 (iii)`). -/
  C_decay : ℝ
  hC_decay : 0 < C_decay
  /-- First family of probability distributions $\mu_\lambda$ on $\mathbb{R}^d$. -/
  μ : ℝ → Measure (EuclideanSpace ℝ (Fin d))
  /-- Second family of probability distributions $\nu_\lambda$ on $\mathbb{R}^d$. -/
  ν : ℝ → Measure (EuclideanSpace ℝ (Fin d))
  /-- Log-characteristic function $U_\lambda$ of $\mu_\lambda$. -/
  U : ℝ → EuclideanSpace ℝ (Fin d) → ℂ
  /-- Log-characteristic function $V_\lambda$ of $\nu_\lambda$. -/
  V : ℝ → EuclideanSpace ℝ (Fin d) → ℂ
  /-- Radial $C^5_r$ growth envelope $B_\lambda(r)$ (`Assumptions 3.1 (iii)`). -/
  B : ℝ → ℝ → ℝ
  hμ_prob : ∀ lam, lam₀ ≤ lam → IsProbabilityMeasure (μ lam)
  hν_prob : ∀ lam, lam₀ ≤ lam → IsProbabilityMeasure (ν lam)
  hμ_mom3 : ∀ lam, lam₀ ≤ lam → Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 3) (μ lam)
  hν_mom3 : ∀ lam, lam₀ ≤ lam → Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ 3) (ν lam)
  hU_cd : ∀ lam, lam₀ ≤ lam → ContDiff ℝ 5 (U lam)
  hV_cd : ∀ lam, lam₀ ≤ lam → ContDiff ℝ 5 (V lam)
  hU_zero : ∀ lam, lam₀ ≤ lam → U lam 0 = 0
  hV_zero : ∀ lam, lam₀ ≤ lam → V lam 0 = 0
  hμ_char : ∀ lam, lam₀ ≤ lam → ∀ ξ, charFun (μ lam) ξ = Complex.exp (U lam ξ)
  hν_char : ∀ lam, lam₀ ≤ lam → ∀ ξ, charFun (ν lam) ξ = Complex.exp (V lam ξ)
  hH_scale : ∀ lam, lam₀ ≤ lam → ∀ ξ, ‖Complex.exp ((U lam ξ + V lam ξ) / 2)‖ ^ 2 = H (lam • ξ)
  hW_ball : ∀ lam, lam₀ ≤ lam →
    c5BallNorm (Complex.exp ∘ (U lam - V lam)) 1 +
      c5BallNorm (Complex.exp ∘ (-(U lam - V lam))) 1 ≤ M_ball
  hW_bound : ∀ lam, lam₀ ≤ lam → ∀ r, 0 ≤ r →
    c5BallNorm (Complex.exp ∘ (U lam - V lam)) r +
      c5BallNorm (Complex.exp ∘ (-(U lam - V lam))) r ≤ B lam r
  hB_int : ∀ lam, lam₀ ≤ lam →
    Integrable (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × Ioi (0 : ℝ) ↦
      H ((p.2 : ℝ) • (p.1 : EuclideanSpace ℝ (Fin d))) * (p.2 : ℝ) ^ 3 * B lam ((p.2 : ℝ) / lam))
      ((volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere.prod (Measure.volumeIoiPow 0))
  hB_decay : ∀ lam, lam₀ ≤ lam →
    (1 / lam ^ 4) *
      ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        (∫ r in Ioi (0 : ℝ),
          H (r • (θ : EuclideanSpace ℝ (Fin d))) * r ^ 3 * B lam (r / lam))
        ∂(volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere ≤
      C_decay / lam ^ (4 - b)

/-- **Assumptions 3.1 (iv) (Spherical symmetry)**: $H(\omega) = h(\|\omega\|)$ for a nonnegative
measurable radial profile $h : \mathbb{R} \to \mathbb{R}$. -/
def IsSphericallySymmetricEnvelope {d : ℕ} (H : EuclideanSpace ℝ (Fin d) → ℝ)
    (h : ℝ → ℝ) : Prop :=
  (∀ r, 0 ≤ r → 0 ≤ h r) ∧ Measurable h ∧ ∀ ω, H ω = h ‖ω‖

/-- **Proposition 3.1 (`\label{proposition:leading-moments}`, general anisotropic envelope)**:
under `Assumptions 3.1 (i)–(iii)`, there exists a constant `C > 0` independent of `λ` such that
for all `λ ≥ λ₀`, the remainder between `energyDistanceSq (A.μ lam) (A.ν lam)` and
`leadingMomentsGeneralApprox` is bounded by `C / lam ^ (4 - A.b)`. -/
theorem proposition_leading_moments {d : ℕ} (A : LeadingMomentsAssumptions d) :
    ∃ C > 0, ∀ lam, A.lam₀ ≤ lam →
      |energyDistanceSq (A.μ lam) (A.ν lam) -
        leadingMomentsGeneralApprox A.H
          (meanDiff (A.μ lam) (A.ν lam))
          (covDiff (A.μ lam) (A.ν lam))
          (skewDiff (A.μ lam) (A.ν lam)) lam| ≤
        C / lam ^ (4 - A.b) := by
  obtain ⟨C₀, hC₀_pos, hsingle⟩ :=
    energyDistanceSq_polar_taylor_single d (by have := A.hd; omega) A.hM_ball
  refine ⟨C₀ * A.C_decay, mul_pos hC₀_pos A.hC_decay, fun lam hlam ↦ ?_⟩
  have hlam_pos : 0 < lam := lt_of_lt_of_le A.hlam₀ hlam
  have := A.hμ_prob lam hlam
  have := A.hν_prob lam hlam
  have h1 := hsingle lam hlam_pos (A.μ lam) (A.ν lam) (A.hμ_mom3 lam hlam) (A.hν_mom3 lam hlam)
    (A.U lam) (A.V lam) A.H (A.B lam) (A.hU_cd lam hlam) (A.hV_cd lam hlam)
    (A.hU_zero lam hlam) (A.hV_zero lam hlam) (A.hμ_char lam hlam) (A.hν_char lam hlam)
    A.hH_nonneg A.hH_meas (A.hH_scale lam hlam)
    (A.hW_ball lam hlam) (A.hW_bound lam hlam) (A.hB_int lam hlam)
  calc
    |energyDistanceSq (A.μ lam) (A.ν lam) -
        leadingMomentsGeneralApprox A.H
          (meanDiff (A.μ lam) (A.ν lam))
          (covDiff (A.μ lam) (A.ν lam))
          (skewDiff (A.μ lam) (A.ν lam)) lam|
      ≤ C₀ * ((1 / lam ^ 4) *
          ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
            (∫ r in Ioi (0 : ℝ),
              A.H (r • (θ : EuclideanSpace ℝ (Fin d))) * r ^ 3 * A.B lam (r / lam))
            ∂(volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere) := h1
    _ ≤ C₀ * (A.C_decay / lam ^ (4 - A.b)) :=
        mul_le_mul_of_nonneg_left (A.hB_decay lam hlam) hC₀_pos.le
    _ = (C₀ * A.C_decay) / lam ^ (4 - A.b) := by ring

/-- Asymptotic $O(\lambda^{-(4 - b)})$ form of `proposition_leading_moments` as `λ → ∞`. -/
theorem proposition_leading_moments_isBigO {d : ℕ} (A : LeadingMomentsAssumptions d) :
    (fun lam : ℝ ↦ energyDistanceSq (A.μ lam) (A.ν lam) -
      leadingMomentsGeneralApprox A.H
        (meanDiff (A.μ lam) (A.ν lam))
        (covDiff (A.μ lam) (A.ν lam))
        (skewDiff (A.μ lam) (A.ν lam)) lam) =O[atTop]
      fun lam : ℝ ↦ (1 : ℝ) / lam ^ (4 - A.b) := by
  obtain ⟨C, hC_pos, hbd⟩ := proposition_leading_moments A
  refine IsBigO.of_bound C ?_
  filter_upwards [eventually_ge_atTop A.lam₀] with lam hlam
  have hlam_pos : 0 < lam := lt_of_lt_of_le A.hlam₀ hlam
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
  simpa only [mul_one_div] using hbd lam hlam

/-- Spherically symmetric leading-order moment expansion (`Proposition 3.1`, second display):
$\frac{1}{\lambda} \frac{\mathrm{Vol}(\mathbb{S}^{d-1})}{c_d d} \|\mu\|^2 \int_0^\infty h(r)\,dr +
\frac{1}{\lambda^3} \frac{\mathrm{Vol}(\mathbb{S}^{d-1})}{4 c_d d(d+2)}
[2\|\Delta\|_F^2 + \mathrm{Trace}(\Delta)^2 - \|\mu\|^4 - 4\beta\cdot\mu]
\int_0^\infty h(r)r^2\,dr$. -/
noncomputable def leadingMomentsSphericalApprox (d : ℕ) (h : ℝ → ℝ)
    (μ : EuclideanSpace ℝ (Fin d)) (Δ : Matrix (Fin d) (Fin d) ℝ)
    (κ : Fin d → Fin d → Fin d → ℝ) (lam : ℝ) : ℝ :=
  let volS := ((volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere Set.univ).toReal
  let cd := TauCeti.roundSphereVolume d
  (1 / lam) * (volS / (cd * (d : ℝ))) * ‖μ‖ ^ 2 * (∫ r in Ioi (0 : ℝ), h r) +
  (1 / lam ^ 3) * (volS / (4 * cd * (d : ℝ) * ((d : ℝ) + 2))) *
    (2 * frobeniusNormSq Δ + (Matrix.trace Δ) ^ 2 - ‖μ‖ ^ 4 - 4 * skewMeanAlignment κ μ) *
    (∫ r in Ioi (0 : ℝ), h r * r ^ 2)

/-- Exact equality between `leadingMomentsGeneralApprox` and `leadingMomentsSphericalApprox`
under spherical symmetry `H ω = h ‖ω‖` (`Assumptions 3.1 (iv)`). -/
theorem leadingMomentsGeneralApprox_eq_spherical {d : ℕ}
    {H : EuclideanSpace ℝ (Fin d) → ℝ} {h : ℝ → ℝ} (hSymm : IsSphericallySymmetricEnvelope H h)
    (μ : EuclideanSpace ℝ (Fin d)) {Δ : Matrix (Fin d) (Fin d) ℝ} (hΔ : Δ.IsSymm)
    {κ : Fin d → Fin d → Fin d → ℝ}
    (hκ12 : ∀ i j k, κ j i k = κ i j k) (hκ23 : ∀ i j k, κ i k j = κ i j k)
    (lam : ℝ) :
    leadingMomentsGeneralApprox H μ Δ κ lam = leadingMomentsSphericalApprox d h μ Δ κ lam := by
  have hH_ray : ∀ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      (∫ r in Ioi (0 : ℝ), H (r • (θ : EuclideanSpace ℝ (Fin d)))) =
      ∫ r in Ioi (0 : ℝ), h r := by
    intro θ
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
    have hr0 : 0 < r := mem_Ioi.mp hr
    have hθ : ‖(θ : EuclideanSpace ℝ (Fin d))‖ = 1 := mem_sphere_zero_iff_norm.mp θ.2
    rw [hSymm.2.2, norm_smul, Real.norm_of_nonneg hr0.le, hθ, mul_one]
  have hHr2_ray : ∀ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      (∫ r in Ioi (0 : ℝ), H (r • (θ : EuclideanSpace ℝ (Fin d))) * r ^ 2) =
      ∫ r in Ioi (0 : ℝ), h r * r ^ 2 := by
    intro θ
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
    have hr0 : 0 < r := mem_Ioi.mp hr
    have hθ : ‖(θ : EuclideanSpace ℝ (Fin d))‖ = 1 := mem_sphere_zero_iff_norm.mp θ.2
    rw [hSymm.2.2, norm_smul, Real.norm_of_nonneg hr0.le, hθ, mul_one]
  have hsph := lemma_spherical_integrals μ hΔ hκ12 hκ23
  let S := (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere
  let volS := (S Set.univ).toReal
  let cd := TauCeti.roundSphereVolume d
  rw [leadingMomentsGeneralApprox, leadingMomentsSphericalApprox]
  simp_rw [hH_ray, hHr2_ray]
  rw [integral_const_mul, integral_const_mul, hsph.1]
  have hint4 :
      (∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        (3 * ⟪θ.val, WithLp.toLp 2 (Δ.mulVec θ.val)⟫_ℝ ^ 2 -
          ⟪θ.val, μ⟫_ℝ ^ 4 -
          4 * ⟪θ.val, μ⟫_ℝ *
            (∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d,
              κ i j k * θ.val i * θ.val j * θ.val k)) ∂S) =
      3 * ((2 * frobeniusNormSq Δ + (Matrix.trace Δ) ^ 2) *
          (volS / ((d : ℝ) * ((d : ℝ) + 2)))) -
        3 * ‖μ‖ ^ 4 * (volS / ((d : ℝ) * ((d : ℝ) + 2))) -
        4 * ((3 * skewMeanAlignment κ μ) * (volS / ((d : ℝ) * ((d : ℝ) + 2)))) := by
    have hi1 : Integrable (fun θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
        3 * ⟪θ.val, WithLp.toLp 2 (Δ.mulVec θ.val)⟫_ℝ ^ 2) S :=
      (by fun_prop : Continuous fun θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
        3 * ⟪θ.val, WithLp.toLp 2 (Δ.mulVec θ.val)⟫_ℝ ^ 2).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hi2 : Integrable (fun θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
        ⟪θ.val, μ⟫_ℝ ^ 4) S :=
      (by fun_prop : Continuous fun θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
        ⟪θ.val, μ⟫_ℝ ^ 4).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hi3 : Integrable (fun θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
        4 * ⟪θ.val, μ⟫_ℝ *
          (∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d,
            κ i j k * θ.val i * θ.val j * θ.val k)) S :=
      (by fun_prop : Continuous fun θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
        4 * ⟪θ.val, μ⟫_ℝ *
          (∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d,
            κ i j k * θ.val i * θ.val j * θ.val k)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have h4term : (∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        4 * ⟪θ.val, μ⟫_ℝ *
          (∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d,
            κ i j k * θ.val i * θ.val j * θ.val k) ∂S) =
        4 * ((3 * skewMeanAlignment κ μ) * (volS / ((d : ℝ) * ((d : ℝ) + 2)))) := by
      have : (fun θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
          4 * ⟪θ.val, μ⟫_ℝ *
            (∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d,
              κ i j k * θ.val i * θ.val j * θ.val k)) =
          fun θ ↦ 4 * (⟪θ.val, μ⟫_ℝ *
            (∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d,
              κ i j k * θ.val i * θ.val j * θ.val k)) := funext fun _ ↦ by ring
      rw [this, integral_const_mul, hsph.2.2.2]
    have h123 := integral_sub (hi1.sub hi2) hi3
    have h12 :
        (∫ a : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
          (((fun θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
              3 * ⟪θ.val, WithLp.toLp 2 (Δ.mulVec θ.val)⟫_ℝ ^ 2) -
            fun θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦ ⟪θ.val, μ⟫_ℝ ^ 4) :
            Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ) a ∂S) =
        (∫ a : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
          3 * ⟪a.val, WithLp.toLp 2 (Δ.mulVec a.val)⟫_ℝ ^ 2 ∂S) -
        ∫ a : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, ⟪a.val, μ⟫_ℝ ^ 4 ∂S :=
      integral_sub hi1 hi2
    have h1c := integral_const_mul (3 : ℝ)
      (fun θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
        ⟪θ.val, WithLp.toLp 2 (Δ.mulVec θ.val)⟫_ℝ ^ 2) (μ := S)
    exact h123.trans (by rw [h12, h1c, hsph.2.2.1, hsph.2.1, h4term])
  rw [hint4]
  by_cases hd0 : d = 0
  · subst hd0
    have hvol0 : volS = 0 := by
      simp [volS, S]
    simp [hvol0]
  · dsimp only [volS, cd]
    have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd0
    have hd2_ne : (d : ℝ) + 2 ≠ 0 := by positivity
    have hcd_ne : TauCeti.roundSphereVolume d ≠ 0 := (TauCeti.roundSphereVolume_pos d).ne'
    field_simp [hd_ne, hd2_ne, hcd_ne]
    ring

/-- **Proposition 3.1 (`\label{proposition:leading-moments}`, spherically symmetric case)**:
under `Assumptions 3.1 (i)–(iv)`, the remainder between `energyDistanceSq (A.μ lam) (A.ν lam)` and
`leadingMomentsSphericalApprox` is bounded by `C / lam ^ (4 - A.b)`. -/
theorem proposition_leading_moments_spherical {d : ℕ} (A : LeadingMomentsAssumptions d)
    {h : ℝ → ℝ} (hSymm : IsSphericallySymmetricEnvelope A.H h) :
    ∃ C > 0, ∀ lam, A.lam₀ ≤ lam →
      |energyDistanceSq (A.μ lam) (A.ν lam) -
        leadingMomentsSphericalApprox d h
          (meanDiff (A.μ lam) (A.ν lam))
          (covDiff (A.μ lam) (A.ν lam))
          (skewDiff (A.μ lam) (A.ν lam)) lam| ≤
        C / lam ^ (4 - A.b) := by
  obtain ⟨C, hC_pos, hbd⟩ := proposition_leading_moments A
  refine ⟨C, hC_pos, fun lam hlam ↦ ?_⟩
  rw [← leadingMomentsGeneralApprox_eq_spherical hSymm (meanDiff (A.μ lam) (A.ν lam))
    (covDiff_isSymm (A.μ lam) (A.ν lam))
    (fun i j k ↦ (skewDiff_swap_left (A.μ lam) (A.ν lam) i j k).symm)
    (fun i j k ↦ (skewDiff_swap_right (A.μ lam) (A.ν lam) i j k).symm) lam]
  exact hbd lam hlam

/-- High-dimensional asymptotic leading-order energy distance functional (`Corollary 3.2`,
`\label{corollary:leading-moments-asymptotics}`):
$\frac{1}{\lambda} \frac{1}{\sqrt{2\pi d}} \|\mu\|^2 \int_0^\infty h(r)\,dr +
\frac{1}{\lambda^3} \frac{1}{4d\sqrt{2\pi d}}
[2\|\Delta\|_F^2 + \mathrm{Trace}(\Delta)^2 - \|\mu\|^4 - 4\beta\cdot\mu]
\int_0^\infty h(r)r^2\,dr$. -/
noncomputable def leadingMomentsAsymptoticApprox (d : ℕ) (h : ℝ → ℝ)
    (μ : EuclideanSpace ℝ (Fin d)) (Δ : Matrix (Fin d) (Fin d) ℝ)
    (κ : Fin d → Fin d → Fin d → ℝ) (lam : ℝ) : ℝ :=
  (1 / lam) * (1 / Real.sqrt ((d : ℝ) * (2 * Real.pi))) * ‖μ‖ ^ 2 *
    (∫ r in Ioi (0 : ℝ), h r) +
  (1 / lam ^ 3) * (1 / (4 * (d : ℝ))) * (1 / Real.sqrt ((d : ℝ) * (2 * Real.pi))) *
    (2 * frobeniusNormSq Δ + (Matrix.trace Δ) ^ 2 - ‖μ‖ ^ 4 - 4 * skewMeanAlignment κ μ) *
    (∫ r in Ioi (0 : ℝ), h r * r ^ 2)

/-- Definitional expansion of `leadingMomentsAsymptoticApprox`. -/
theorem leadingMomentsAsymptoticApprox_def (d : ℕ) (h : ℝ → ℝ)
    (μ : EuclideanSpace ℝ (Fin d)) (Δ : Matrix (Fin d) (Fin d) ℝ)
    (κ : Fin d → Fin d → Fin d → ℝ) (lam : ℝ) :
    leadingMomentsAsymptoticApprox d h μ Δ κ lam =
      (1 / lam) * (1 / Real.sqrt ((d : ℝ) * (2 * Real.pi))) * ‖μ‖ ^ 2 *
        (∫ r in Ioi (0 : ℝ), h r) +
      (1 / lam ^ 3) * (1 / (4 * (d : ℝ))) * (1 / Real.sqrt ((d : ℝ) * (2 * Real.pi))) *
        (2 * frobeniusNormSq Δ + (Matrix.trace Δ) ^ 2 - ‖μ‖ ^ 4 - 4 * skewMeanAlignment κ μ) *
        (∫ r in Ioi (0 : ℝ), h r * r ^ 2) := rfl

/-- **Corollary 3.2 (`\label{corollary:leading-moments-asymptotics}`)**:
(1) The first-order and third-order spherical prefactors in `leadingMomentsSphericalApprox` are
asymptotically equivalent (`~[atTop]`) as `d → ∞` to the prefactors in
`leadingMomentsAsymptoticApprox`;
(2) Under `Assumptions 3.1 (i)–(iv)`, for all `d ≥ 2` and `λ ≥ λ₀`, the discrepancy between
$\mathcal{D}^2(\mu_\lambda, \nu_\lambda)$ and `leadingMomentsAsymptoticApprox` decomposes into
the $O(\lambda^{-(4-b)})$ Taylor remainder plus an explicit $O(1/d)$ dimensional prefactor
difference. -/
theorem corollary_leading_moments_asymptotics :
    ((fun d : ℕ ↦
        ((volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere Set.univ).toReal /
          (TauCeti.roundSphereVolume d * (d : ℝ))) ~[atTop]
      fun d : ℕ ↦ 1 / Real.sqrt ((d : ℝ) * (2 * Real.pi))) ∧
    ((fun d : ℕ ↦
        ((volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere Set.univ).toReal /
          (4 * TauCeti.roundSphereVolume d * (d : ℝ) * ((d : ℝ) + 2))) ~[atTop]
      fun d : ℕ ↦ 1 / (4 * (d : ℝ)) * (1 / Real.sqrt ((d : ℝ) * (2 * Real.pi)))) ∧
    (∀ {d : ℕ} (A : LeadingMomentsAssumptions d) {h : ℝ → ℝ},
      IsSphericallySymmetricEnvelope A.H h →
      ∃ C > 0, ∀ lam, A.lam₀ ≤ lam →
        let μ := meanDiff (A.μ lam) (A.ν lam)
        let Δ := covDiff (A.μ lam) (A.ν lam)
        let κ := skewDiff (A.μ lam) (A.ν lam)
        let Q := 2 * frobeniusNormSq Δ + (Matrix.trace Δ) ^ 2 - ‖μ‖ ^ 4 -
          4 * skewMeanAlignment κ μ
        |energyDistanceSq (A.μ lam) (A.ν lam) -
          leadingMomentsAsymptoticApprox d h μ Δ κ lam| ≤
          C / lam ^ (4 - A.b) +
          (1 / (d : ℝ)) * ((1 / lam) * (1 / Real.sqrt ((d : ℝ) * (2 * Real.pi))) *
            ‖μ‖ ^ 2 * ∫ r in Ioi (0 : ℝ), h r) +
          (3 / (d : ℝ)) * ((1 / lam ^ 3) * (1 / (4 * (d : ℝ))) *
            (1 / Real.sqrt ((d : ℝ) * (2 * Real.pi))) * |Q| *
            ∫ r in Ioi (0 : ℝ), h r * r ^ 2)) := by
  refine ⟨?_, ?_, ?_⟩
  · refine isEquivalent_of_tendsto_one ?_
    refine tendsto_toSphere_volume_div_roundSphereVolume.congr'
      ((eventually_ge_atTop 1).mono fun d hd ↦ ?_)
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
    have hpi_pos : 0 < 2 * Real.pi := by positivity
    dsimp only [Pi.div_apply]
    rw [Real.sqrt_div hd_pos.le, Real.sqrt_mul hd_pos.le]
    have hs1 : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr hpi_pos).ne'
    have hs2 : Real.sqrt (d : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hd_pos).ne'
    have hvol_ne : TauCeti.roundSphereVolume d ≠ 0 := (TauCeti.roundSphereVolume_pos d).ne'
    have hsq : Real.sqrt (d : ℝ) ^ 2 = (d : ℝ) := Real.sq_sqrt hd_pos.le
    field_simp [hd_pos.ne', hs1, hs2, hvol_ne]
    rw [hsq]
  · refine isEquivalent_of_tendsto_one ?_
    have hlim1 := tendsto_toSphere_volume_div_roundSphereVolume
    have hlim2 : Tendsto (fun d : ℕ ↦ (d : ℝ) / ((d : ℝ) + 2)) atTop (𝓝 1) := by
      refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero'
        (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
        (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop :
          Tendsto (fun d : ℕ ↦ (2 : ℝ) / (d : ℝ)) atTop (𝓝 0)))
      filter_upwards [eventually_ge_atTop 1] with d hd
      have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
      rw [Real.norm_eq_abs, show (d : ℝ) / ((d : ℝ) + 2) - 1 = -2 / ((d : ℝ) + 2) by
        field_simp [(by positivity : (d : ℝ) + 2 ≠ 0)]; ring, abs_div,
        abs_of_neg (by norm_num : (-2 : ℝ) < 0), neg_neg, abs_of_pos (by positivity)]
      exact div_le_div_of_nonneg_left (by norm_num) hd_pos (by linarith)
    have hlim12 : Tendsto
        (fun d : ℕ ↦
          (((volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere Set.univ).toReal /
            TauCeti.roundSphereVolume d / Real.sqrt ((d : ℝ) / (2 * Real.pi))) *
          ((d : ℝ) / ((d : ℝ) + 2))) atTop (𝓝 (1 * 1)) := hlim1.mul hlim2
    rw [mul_one] at hlim12
    refine hlim12.congr' ((eventually_ge_atTop 1).mono fun d hd ↦ ?_)
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
    have hpi_pos : 0 < 2 * Real.pi := by positivity
    dsimp only [Pi.div_apply]
    rw [Real.sqrt_div hd_pos.le, Real.sqrt_mul hd_pos.le]
    have hs1 : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr hpi_pos).ne'
    have hs2 : Real.sqrt (d : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hd_pos).ne'
    have hvol_ne : TauCeti.roundSphereVolume d ≠ 0 := (TauCeti.roundSphereVolume_pos d).ne'
    have hsq : Real.sqrt (d : ℝ) ^ 2 = (d : ℝ) := Real.sq_sqrt hd_pos.le
    field_simp [hd_pos.ne', hs1, hs2, hvol_ne]
    rw [hsq]
  · intro d A h hSymm
    obtain ⟨C, hC_pos, hbd⟩ := proposition_leading_moments_spherical A hSymm
    refine ⟨C, hC_pos, fun lam hlam ↦ ?_⟩
    have hd1 : 1 ≤ d := by have := A.hd; omega
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd1
    have hlam_pos : 0 < lam := lt_of_lt_of_le A.hlam₀ hlam
    have hlo := sqrt_sub_one_div_two_pi_le_toSphere_div_roundSphereVolume hd1
    have hhi := toSphere_div_roundSphereVolume_le_sqrt_div_two_pi hd1
    let ρ := ((volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere Set.univ).toReal /
      TauCeti.roundSphereVolume d
    let s := 1 / Real.sqrt ((d : ℝ) * (2 * Real.pi))
    have hs_pos : 0 < s := by positivity
    have h2pi_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
    have hs_d : Real.sqrt (d : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hd_pos).ne'
    have hsq_d : Real.sqrt (d : ℝ) ^ 2 = (d : ℝ) := Real.sq_sqrt hd_pos.le
    have hdiff1 : |ρ / (d : ℝ) - s| ≤ (1 / (d : ℝ)) * s := by
      have hsq_diff : Real.sqrt (d : ℝ) - Real.sqrt ((d : ℝ) - 1) ≤
          1 / (2 * Real.sqrt ((d : ℝ) - 1)) := by
        have hd2 : (1 : ℝ) ≤ (d : ℝ) - 1 := by
          have : (2 : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr A.hd
          linarith
        have hpos_m1 : 0 < Real.sqrt ((d : ℝ) - 1) := Real.sqrt_pos.mpr (by linarith)
        have h1 : (Real.sqrt (d : ℝ) - Real.sqrt ((d : ℝ) - 1)) *
            (Real.sqrt (d : ℝ) + Real.sqrt ((d : ℝ) - 1)) = 1 := by
          nlinarith [Real.sq_sqrt hd_pos.le, Real.sq_sqrt (by linarith : (0 : ℝ) ≤ (d : ℝ) - 1)]
        rw [le_div_iff₀ (by positivity)]
        nlinarith
      have hρ_lo : s - (1 / (d : ℝ)) * s ≤ ρ / (d : ℝ) := by
        have hd2_ge : (2 : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr A.hd
        have hm1_ge : (d : ℝ) / 2 ≤ (d : ℝ) - 1 := by linarith
        have hsq_m1 : Real.sqrt (d : ℝ) / Real.sqrt 2 ≤ Real.sqrt ((d : ℝ) - 1) := by
          rw [← Real.sqrt_div hd_pos.le]
          exact Real.sqrt_le_sqrt hm1_ge
        have hsqrt2_le : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
        have hsq_m1' : Real.sqrt (d : ℝ) / 2 ≤ Real.sqrt ((d : ℝ) - 1) :=
          (div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by positivity) hsqrt2_le).trans hsq_m1
        have hpos_m1 : 0 < Real.sqrt ((d : ℝ) - 1) := by
          have : 0 < Real.sqrt (d : ℝ) / 2 := by positivity
          linarith
        have hgap2 : 1 / (2 * Real.sqrt ((d : ℝ) - 1)) ≤ 1 / Real.sqrt (d : ℝ) := by
          rw [div_le_div_iff₀ (by positivity) (Real.sqrt_pos.mpr hd_pos)]
          nlinarith
        have hlow_num :
            Real.sqrt (d : ℝ) - 1 / Real.sqrt (d : ℝ) ≤ ρ * Real.sqrt (2 * Real.pi) := by
          have hlo' : Real.sqrt ((d : ℝ) - 1) / Real.sqrt (2 * Real.pi) ≤ ρ := by
            rw [← Real.sqrt_div (by linarith)]; exact hlo
          rw [div_le_iff₀ h2pi_pos] at hlo'
          linarith
        dsimp [s]
        rw [Real.sqrt_mul hd_pos.le, sub_le_iff_le_add]
        have hmul :
            (1 / (Real.sqrt (d : ℝ) * Real.sqrt (2 * Real.pi))) * (d : ℝ) ≤
              (ρ / (d : ℝ) + 1 / (d : ℝ) *
                (1 / (Real.sqrt (d : ℝ) * Real.sqrt (2 * Real.pi)))) * (d : ℝ) := by
          calc
            (1 / (Real.sqrt (d : ℝ) * Real.sqrt (2 * Real.pi))) * (d : ℝ)
              = (Real.sqrt (d : ℝ) - 1 / Real.sqrt (d : ℝ)) / Real.sqrt (2 * Real.pi) +
                  (1 / (d : ℝ) * (1 / (Real.sqrt (d : ℝ) * Real.sqrt (2 * Real.pi)))) *
                    (d : ℝ) := by
                field_simp [hd_pos.ne', hs_d, h2pi_pos.ne']
                rw [hsq_d]
                ring
            _ ≤ ρ + (1 / (d : ℝ) * (1 / (Real.sqrt (d : ℝ) * Real.sqrt (2 * Real.pi)))) *
                  (d : ℝ) := by
                gcongr
                exact (div_le_iff₀ h2pi_pos).mpr hlow_num
            _ = (ρ / (d : ℝ) + 1 / (d : ℝ) *
                  (1 / (Real.sqrt (d : ℝ) * Real.sqrt (2 * Real.pi)))) * (d : ℝ) := by
                field_simp [hd_pos.ne']
        exact le_of_mul_le_mul_right hmul hd_pos
      have hρ_hi : ρ / (d : ℝ) ≤ s + (1 / (d : ℝ)) * s := by
        have hhi' : ρ ≤ Real.sqrt (d : ℝ) / Real.sqrt (2 * Real.pi) := by
          rw [← Real.sqrt_div hd_pos.le]; exact hhi
        dsimp [s]
        rw [Real.sqrt_mul hd_pos.le, div_le_iff₀ hd_pos]
        calc
          ρ ≤ Real.sqrt (d : ℝ) / Real.sqrt (2 * Real.pi) := hhi'
          _ ≤ (1 / (Real.sqrt (d : ℝ) * Real.sqrt (2 * Real.pi)) +
                1 / (d : ℝ) * (1 / (Real.sqrt (d : ℝ) * Real.sqrt (2 * Real.pi)))) *
                  (d : ℝ) := by
              field_simp [hd_pos.ne', hs_d, h2pi_pos.ne']
              rw [hsq_d]
              linarith
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hdiff2 : |ρ / (4 * (d : ℝ) * ((d : ℝ) + 2)) - (1 / (4 * (d : ℝ))) * s| ≤
        (3 / (d : ℝ)) * ((1 / (4 * (d : ℝ))) * s) := by
      have hd2_pos : 0 < (d : ℝ) + 2 := by positivity
      have halg : ∀ x y : ℝ,
          x / (4 * (d : ℝ) * ((d : ℝ) + 2)) - (1 / (4 * (d : ℝ))) * y =
            (1 / (4 * ((d : ℝ) + 2))) * (x / (d : ℝ) - y) -
            (2 / ((d : ℝ) + 2)) * ((1 / (4 * (d : ℝ))) * y) := by
        intro x y
        field_simp [hd_pos.ne', hd2_pos.ne']
        ring
      have hd_ratio : 1 / (4 * ((d : ℝ) + 2)) ≤ 1 / (4 * (d : ℝ)) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
      have hd2_ratio : 2 / ((d : ℝ) + 2) ≤ 2 / (d : ℝ) :=
        div_le_div_of_nonneg_left (by norm_num) hd_pos (by linarith)
      rw [halg ρ s]
      calc
        |(1 / (4 * ((d : ℝ) + 2))) * (ρ / (d : ℝ) - s) -
            (2 / ((d : ℝ) + 2)) * ((1 / (4 * (d : ℝ))) * s)|
          ≤ |(1 / (4 * ((d : ℝ) + 2))) * (ρ / (d : ℝ) - s)| +
              |(2 / ((d : ℝ) + 2)) * ((1 / (4 * (d : ℝ))) * s)| := abs_sub _ _
        _ = (1 / (4 * ((d : ℝ) + 2))) * |ρ / (d : ℝ) - s| +
              (2 / ((d : ℝ) + 2)) * ((1 / (4 * (d : ℝ))) * s) := by
            rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / (4 * ((d : ℝ) + 2))),
              abs_mul, abs_of_pos (by positivity : 0 < 2 / ((d : ℝ) + 2)),
              abs_of_pos (by positivity : 0 < (1 / (4 * (d : ℝ))) * s)]
        _ ≤ (1 / (4 * (d : ℝ))) * ((1 / (d : ℝ)) * s) +
              (2 / (d : ℝ)) * ((1 / (4 * (d : ℝ))) * s) := by gcongr
        _ = (3 / (d : ℝ)) * ((1 / (4 * (d : ℝ))) * s) := by
            field_simp [hd_pos.ne']; ring
    intro μ Δ κ Q
    have htri := abs_sub_le
      (energyDistanceSq (A.μ lam) (A.ν lam))
      (leadingMomentsSphericalApprox d h μ Δ κ lam)
      (leadingMomentsAsymptoticApprox d h μ Δ κ lam)
    have hI0_nn : 0 ≤ ∫ r in Ioi (0 : ℝ), h r :=
      setIntegral_nonneg measurableSet_Ioi fun r hr ↦ hSymm.1 r hr.le
    have hI2_nn : 0 ≤ ∫ r in Ioi (0 : ℝ), h r * r ^ 2 :=
      setIntegral_nonneg measurableSet_Ioi fun r hr ↦ mul_nonneg (hSymm.1 r hr.le) (sq_nonneg r)
    have hsph_diff :
        |leadingMomentsSphericalApprox d h μ Δ κ lam -
          leadingMomentsAsymptoticApprox d h μ Δ κ lam| ≤
        (1 / (d : ℝ)) * ((1 / lam) * s * ‖μ‖ ^ 2 * ∫ r in Ioi (0 : ℝ), h r) +
        (3 / (d : ℝ)) * ((1 / lam ^ 3) * (1 / (4 * (d : ℝ))) * s * |Q| *
          ∫ r in Ioi (0 : ℝ), h r * r ^ 2) := by
      have hcd_ne : TauCeti.roundSphereVolume d ≠ 0 := (TauCeti.roundSphereVolume_pos d).ne'
      have hd2_ne : (d : ℝ) + 2 ≠ 0 := by positivity
      have heq : leadingMomentsSphericalApprox d h μ Δ κ lam -
          leadingMomentsAsymptoticApprox d h μ Δ κ lam =
          (ρ / (d : ℝ) - s) * ((1 / lam) * ‖μ‖ ^ 2 * ∫ r in Ioi (0 : ℝ), h r) +
          (ρ / (4 * (d : ℝ) * ((d : ℝ) + 2)) - (1 / (4 * (d : ℝ))) * s) *
            ((1 / lam ^ 3) * Q * ∫ r in Ioi (0 : ℝ), h r * r ^ 2) := by
        rw [leadingMomentsSphericalApprox, leadingMomentsAsymptoticApprox]
        dsimp only [ρ, s, Q]
        field_simp [hd_pos.ne', hd2_ne, hcd_ne, hlam_pos.ne']
        ring
      have hfac1_nn : 0 ≤ (1 / lam) * ‖μ‖ ^ 2 * ∫ r in Ioi (0 : ℝ), h r := by positivity
      have hfac2_nn : 0 ≤ (1 / lam ^ 3) * ∫ r in Ioi (0 : ℝ), h r * r ^ 2 := by positivity
      rw [heq]
      calc
        |(ρ / (d : ℝ) - s) * ((1 / lam) * ‖μ‖ ^ 2 * ∫ r in Ioi (0 : ℝ), h r) +
            (ρ / (4 * (d : ℝ) * ((d : ℝ) + 2)) - (1 / (4 * (d : ℝ))) * s) *
              ((1 / lam ^ 3) * Q * ∫ r in Ioi (0 : ℝ), h r * r ^ 2)|
          ≤ |(ρ / (d : ℝ) - s) * ((1 / lam) * ‖μ‖ ^ 2 * ∫ r in Ioi (0 : ℝ), h r)| +
              |(ρ / (4 * (d : ℝ) * ((d : ℝ) + 2)) - (1 / (4 * (d : ℝ))) * s) *
                ((1 / lam ^ 3) * Q * ∫ r in Ioi (0 : ℝ), h r * r ^ 2)| := abs_add_le _ _
        _ = |ρ / (d : ℝ) - s| * ((1 / lam) * ‖μ‖ ^ 2 * ∫ r in Ioi (0 : ℝ), h r) +
              |ρ / (4 * (d : ℝ) * ((d : ℝ) + 2)) - (1 / (4 * (d : ℝ))) * s| *
                ((1 / lam ^ 3) * |Q| * ∫ r in Ioi (0 : ℝ), h r * r ^ 2) := by
            rw [abs_mul, abs_of_nonneg hfac1_nn,
              show (1 / lam ^ 3) * Q * ∫ r in Ioi (0 : ℝ), h r * r ^ 2 =
                Q * ((1 / lam ^ 3) * ∫ r in Ioi (0 : ℝ), h r * r ^ 2) by ring,
              abs_mul, abs_mul, abs_of_nonneg hfac2_nn]
            ring
        _ ≤ ((1 / (d : ℝ)) * s) * ((1 / lam) * ‖μ‖ ^ 2 * ∫ r in Ioi (0 : ℝ), h r) +
              ((3 / (d : ℝ)) * ((1 / (4 * (d : ℝ))) * s)) *
                ((1 / lam ^ 3) * |Q| * ∫ r in Ioi (0 : ℝ), h r * r ^ 2) := by gcongr
        _ = (1 / (d : ℝ)) * ((1 / lam) * s * ‖μ‖ ^ 2 * ∫ r in Ioi (0 : ℝ), h r) +
              (3 / (d : ℝ)) * ((1 / lam ^ 3) * (1 / (4 * (d : ℝ))) * s * |Q| *
                ∫ r in Ioi (0 : ℝ), h r * r ^ 2) := by ring
    linarith [hbd lam hlam]

end PropositionAndCorollary

end Papers.arxiv_2505_20647
