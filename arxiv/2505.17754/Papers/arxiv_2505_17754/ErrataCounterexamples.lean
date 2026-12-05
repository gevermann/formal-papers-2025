module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Netzer Moriya, "Surface-Encoded Partial
   Coherence Transformation: Modeling Source Coherence Effects in Wave Optics", arXiv:2505.17754
   (v1), https://arxiv.org/abs/2505.17754. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_17754.Defs
public import Papers.arxiv_2505_17754.OperatorProperties

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Source Discrepancy Counterexamples and Joint Intended-Domain Benchmark

This module formalizes genuine-carrier counterexamples on `Plane2D` and
`Lp ℂ 2 (volume : Measure Plane2D)` documenting the five compiled-source discrepancies in
`arXiv:2505.17754v1` (`PCT_12.tex`) under all standing optical assumptions, together with a
single joint intended-domain non-vacuity benchmark:

1. **Circular Source Bessel Scaling** (`PCT_12.tex`, Section 2.2, lines 317--323, 350--357): for
   all `I₀, θ, λ, z > 0`, both normalized circular-source Fourier transforms equal the `2π`-scaled
   Airy pattern and differ from the printed `π`-scaled formula at distinct points `r₁ ≠ r₂`.
2. **Gaussian Source Exponent Factor of Four** (`PCT_12.tex`, Section 2.2, lines 362--367,
   382--388): for all `I₀, σ_θ, λ, z > 0` and `r₁ ≠ r₂`, both normalized Gaussian-source Fourier
   transforms equal `exp(-2π² σ_θ² ‖r₁ - r₂‖² / λ²) < exp(-π² σ_θ² ‖r₁ - r₂‖² / (2 λ²))`.
3. **Deterministic Flat-Surface Rank-One Product vs Stationary Kernel** (`PCT_12.tex`,
   Section 2.4, `\label{eq:GammaSFlat}`, lines 557--573, and Section 2.7, lines 710--718): for all
   `ρ_c > 0`, `A₀ ≠ 0`, `R₀ ≠ 0`, and `φ₀ : ℝ`, `U_s = C_S(R(A₀))` is spatially constant, refuting
   `∀ r₁ r₂, coherentMutualCoherence U_s r₁ r₂ = ‖R₀‖² ‖A₀‖² K_S(r₁, r₂)` unconditionally.
4. **Combined Field Operator Non-Unitarity and Normalization Tension** (`PCT_12.tex`,
   Sections 4.2--4.3, `\label{prop:energy}`, `\label{lem:properties}`, lines 1123--1156):
   `MeasureTheory.unitGaussian2D ρ_c` (`ρ_c > 0`) causes strict `L²` field-energy loss on
   `MeasureTheory.gaussian2DLp`, whereas `u ↦ gaussianCoherenceKernel 1 u 0` yields uniform-field
   disk average intensity `4π² ≠ 1` and strictly amplifies `‖MeasureTheory.gaussian2DLp‖`.
5. **Additive Mean-Field plus Unit-Diagonal Fluctuation Variance Obstruction** (`PCT_12.tex`,
   Appendix A.2, lines 1466--1474): for `R₀ ≠ 0`, `A₀ ≠ 0`, and `ρ_c > 0`,
   `γ_S = gaussianCoherenceKernel ρ_c` is admissible with `γ_S(r, r) = 1`, so
   `‖B₀‖² (γ_S(r, r) - 1) = 0` forces `ΔU_s = 0` almost everywhere and rules out any random
   fluctuation field `ΔU_s` realizing covariance `‖B₀‖² (γ_S(r₁, r₂) - 1)`.
6. **Joint Intended-Domain Benchmark**: at `λ = 1 / 2`, `z = 10`, `L_surface = L_detector = 1`,
   `ε = 1 / 5`, `θ = σ_θ = 1 / 10`, `ρ_c = 5 / π`, and `U = MeasureTheory.gaussian2D`, all
   standing SECT hypotheses hold simultaneously.

## Main declarations

* `unitXPlane2D`, `angularCircularSourceFT`, `linearCircularSourceFT`,
  `circularSourceFT_eq_airy_two_pi`, `circularSource_bessel_scaling_counterexample`
* `angularGaussianSourceFT`, `linearGaussianSourceFT`, `gaussianSourceFT_eq_and_re_lt_printed`,
  `gaussianSource_exponent_counterexample`
* `surfaceCoherenceOp_gaussian_flat_const`, `coherentMutualCoherence_gaussian_flat_const`,
  `flatSurface_rankOne_neq_stationaryKernel_unitIntegral`,
  `flatSurface_rankOne_universal_counterexample`
* `stationaryTotalCLM_unitGaussian2D_energy_strict_loss`,
  `admissibleDiagGaussian_averageIntensity_unitDisk_eq`,
  `admissibleDiagGaussian_norm_amplification`
* `appendixA_additive_fluctuation_obstruction`, `intendedDomain_sect_benchmark`

## Source correspondence

Documents the genuine-carrier statement discrepancies recorded in
`README.md#formalization-notes` for `arXiv:2505.17754v1` (`PCT_12.tex`, Sections 2.2, 2.4,
2.7, 4.2, 4.3, and Appendix A.2) and verifies joint intended-domain non-vacuity under standard
Lean axioms.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Real Set
open scoped Convolution ENNReal FourierTransform InnerProductSpace Topology

namespace Papers.arxiv_2505_17754

/-! ### Canonical Transverse Basis Vector on `Plane2D` -/

/-- Unit first-axis displacement vector `(1, 0)` in `Plane2D`. -/
def unitXPlane2D : Plane2D := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)

/-- Unfolding identity for `unitXPlane2D`. -/
theorem unitXPlane2D_def : unitXPlane2D = EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
  unfold unitXPlane2D; rfl

/-- The transverse displacement vector `unitXPlane2D` has unit Euclidean norm. -/
@[simp]
theorem norm_unitXPlane2D : ‖unitXPlane2D‖ = 1 := by
  rw [unitXPlane2D_def, PiLp.norm_single, norm_one]

/-- The transverse displacement vector `unitXPlane2D` is nonzero. -/
theorem unitXPlane2D_ne_zero : unitXPlane2D ≠ 0 := fun h ↦ by
  have hnorm : ‖unitXPlane2D‖ = 0 := by rw [h, norm_zero]
  rw [norm_unitXPlane2D] at hnorm; exact one_ne_zero hnorm

/-! ### Discrepancy 1: Circular Source Bessel Scaling (`PCT_12.tex` Section 2.2) -/

/-- Normalized spatial Fourier transform of a uniform circular source `uniformDisk2D I₀ θ` in
angular source coordinates `ξ = Δr / λ`. -/
def angularCircularSourceFT (I₀ θ lam : ℝ) (Δr : Plane2D) : ℂ :=
  (𝓕 (MeasureTheory.uniformDisk2D I₀ θ) ((1 / lam) • Δr)) /
    (𝓕 (MeasureTheory.uniformDisk2D I₀ θ) 0)

/-- Unfolding identity for `angularCircularSourceFT`. -/
theorem angularCircularSourceFT_def (I₀ θ lam : ℝ) :
    angularCircularSourceFT I₀ θ lam = fun Δr ↦
      (𝓕 (MeasureTheory.uniformDisk2D I₀ θ) ((1 / lam) • Δr)) /
        (𝓕 (MeasureTheory.uniformDisk2D I₀ θ) 0) := by
  unfold angularCircularSourceFT; rfl

@[simp, grind =]
theorem angularCircularSourceFT_apply (I₀ θ lam : ℝ) (Δr : Plane2D) :
    angularCircularSourceFT I₀ θ lam Δr =
      (𝓕 (MeasureTheory.uniformDisk2D I₀ θ) ((1 / lam) • Δr)) /
        (𝓕 (MeasureTheory.uniformDisk2D I₀ θ) 0) := by
  unfold angularCircularSourceFT; rfl

/-- Normalized spatial Fourier transform of a uniform circular source of physical radius `z θ` at
source-aperture distance `z`, evaluated at Van Cittert--Zernike spatial frequency
`ξ = Δr / (λ z)`. -/
def linearCircularSourceFT (I₀ θ lam z : ℝ) (Δr : Plane2D) : ℂ :=
  (𝓕 (MeasureTheory.uniformDisk2D I₀ (z * θ)) ((1 / (lam * z)) • Δr)) /
    (𝓕 (MeasureTheory.uniformDisk2D I₀ (z * θ)) 0)

/-- Unfolding identity for `linearCircularSourceFT`. -/
theorem linearCircularSourceFT_def (I₀ θ lam z : ℝ) :
    linearCircularSourceFT I₀ θ lam z = fun Δr ↦
      (𝓕 (MeasureTheory.uniformDisk2D I₀ (z * θ)) ((1 / (lam * z)) • Δr)) /
        (𝓕 (MeasureTheory.uniformDisk2D I₀ (z * θ)) 0) := by
  unfold linearCircularSourceFT; rfl

@[simp, grind =]
theorem linearCircularSourceFT_apply (I₀ θ lam z : ℝ) (Δr : Plane2D) :
    linearCircularSourceFT I₀ θ lam z Δr =
      (𝓕 (MeasureTheory.uniformDisk2D I₀ (z * θ)) ((1 / (lam * z)) • Δr)) /
        (𝓕 (MeasureTheory.uniformDisk2D I₀ (z * θ)) 0) := by
  unfold linearCircularSourceFT; rfl

/-- Exact Airy evaluation of both normalized circular-source Fourier transforms: for `I₀ > 0`,
`θ > 0`, `λ > 0`, `z > 0`, and `Δr ≠ 0`, both `angularCircularSourceFT` and
`linearCircularSourceFT` equal `2 J₁(2π θ ‖Δr‖ / λ) / (2π θ ‖Δr‖ / λ)`. -/
theorem circularSourceFT_eq_airy_two_pi {I₀ θ lam z : ℝ}
    (hI₀ : 0 < I₀) (hθ : 0 < θ) (hlam : 0 < lam) (hz : 0 < z) {Δr : Plane2D} (hΔr : Δr ≠ 0) :
    angularCircularSourceFT I₀ θ lam Δr =
        ((2 * Real.besselJ 1 (2 * Real.pi * θ * ‖Δr‖ / lam) /
            (2 * Real.pi * θ * ‖Δr‖ / lam) : ℝ) : ℂ) ∧
      linearCircularSourceFT I₀ θ lam z Δr =
        ((2 * Real.besselJ 1 (2 * Real.pi * θ * ‖Δr‖ / lam) /
            (2 * Real.pi * θ * ‖Δr‖ / lam) : ℝ) : ℂ) := by
  have h_ang : angularCircularSourceFT I₀ θ lam Δr =
      ((2 * Real.besselJ 1 (2 * Real.pi * θ * ‖Δr‖ / lam) /
          (2 * Real.pi * θ * ‖Δr‖ / lam) : ℝ) : ℂ) := by
    have hξ : ((1 / lam) • Δr : Plane2D) ≠ 0 :=
      smul_ne_zero (one_div_ne_zero hlam.ne') hΔr
    have hnorm : 2 * Real.pi * θ * ‖(1 / lam) • Δr‖ = 2 * Real.pi * θ * ‖Δr‖ / lam := by
      rw [norm_smul, Real.norm_of_nonneg (one_div_nonneg.mpr hlam.le)]; ring
    have hden : (I₀ * Real.pi * θ ^ 2 : ℝ) ≠ 0 := by positivity
    rw [angularCircularSourceFT_apply, MeasureTheory.fourier_uniformDisk2D_ne_zero I₀ hθ.le hξ,
      MeasureTheory.fourier_uniformDisk2D_zero I₀ hθ.le, hnorm, ← Complex.ofReal_div]
    congr 1; rw [mul_div_cancel_left₀ _ hden]
  refine ⟨h_ang, ?_⟩
  have hzθ : 0 < z * θ := mul_pos hz hθ
  have hcz : 0 < lam * z := mul_pos hlam hz
  have hξ : ((1 / (lam * z)) • Δr : Plane2D) ≠ 0 :=
    smul_ne_zero (one_div_ne_zero hcz.ne') hΔr
  have hnorm : 2 * Real.pi * (z * θ) * ‖(1 / (lam * z)) • Δr‖ =
      2 * Real.pi * θ * ‖Δr‖ / lam := by
    rw [norm_smul, Real.norm_of_nonneg (one_div_nonneg.mpr hcz.le)]
    field_simp [hlam.ne', hz.ne']
  have hden : (I₀ * Real.pi * (z * θ) ^ 2 : ℝ) ≠ 0 := by positivity
  rw [linearCircularSourceFT_apply, MeasureTheory.fourier_uniformDisk2D_ne_zero I₀ hzθ.le hξ,
    MeasureTheory.fourier_uniformDisk2D_zero I₀ hzθ.le, hnorm, ← Complex.ofReal_div]
  congr 1; rw [mul_div_cancel_left₀ _ hden]

private lemma ae_compl_singleton_plane2D (x₀ : Plane2D) {P : Plane2D → Prop}
    (h : ∀ x : Plane2D, x ≠ x₀ → P x) : ∀ᵐ x : Plane2D, P x := by
  rw [ae_iff]
  refine measure_mono_null (fun x hx ↦ ?_) (measure_singleton x₀)
  by_contra hne
  exact hx (h x hne)

/-- **Circular Source Bessel Scaling Counterexample**: for every `I₀ > 0`, `θ > 0`, `λ > 0`, and
`z > 0`, there exist distinct transverse observation points `r₁ ≠ r₂` in `Plane2D` at which both
`angularCircularSourceFT I₀ θ lam (r₁ - r₂)` and `linearCircularSourceFT I₀ θ lam z (r₁ - r₂)`
strictly differ from the halved-argument Airy formula
`2 J₁(π θ ‖r₁ - r₂‖ / λ) / (π θ ‖r₁ - r₂‖ / λ)`. -/
theorem circularSource_bessel_scaling_counterexample {I₀ θ lam z : ℝ}
    (hI₀ : 0 < I₀) (hθ : 0 < θ) (hlam : 0 < lam) (hz : 0 < z) :
    ∃ r₁ r₂ : Plane2D, r₁ ≠ r₂ ∧
      angularCircularSourceFT I₀ θ lam (r₁ - r₂) ≠
        ((2 * Real.besselJ 1 (Real.pi * θ * ‖r₁ - r₂‖ / lam) /
            (Real.pi * θ * ‖r₁ - r₂‖ / lam) : ℝ) : ℂ) ∧
      linearCircularSourceFT I₀ θ lam z (r₁ - r₂) ≠
        ((2 * Real.besselJ 1 (Real.pi * θ * ‖r₁ - r₂‖ / lam) /
            (Real.pi * θ * ‖r₁ - r₂‖ / lam) : ℝ) : ℂ) := by
  by_contra! hall
  let c₁ : ℝ := 1 / (Real.pi * θ ^ 2)
  let c₂ : ℝ := 1 / (Real.pi * (θ / 2) ^ 2)
  let f₁ : Plane2D → ℂ := MeasureTheory.uniformDisk2D c₁ θ
  let f₂ : Plane2D → ℂ := MeasureTheory.uniformDisk2D c₂ (θ / 2)
  have hc₁ : c₁ * Real.pi * θ ^ 2 = 1 := by dsimp only [c₁]; field_simp [Real.pi_ne_zero, hθ.ne']
  have hc₂ : c₂ * Real.pi * (θ / 2) ^ 2 = 1 := by
    dsimp only [c₂]; field_simp [Real.pi_ne_zero, hθ.ne']
  have hθ2 : 0 < θ / 2 := half_pos hθ
  have hf_fourier : ∀ ξ : Plane2D, ξ ≠ 0 → 𝓕 f₁ ξ = 𝓕 f₂ ξ := by
    intro ξ hξ
    let r₁ : Plane2D := lam • ξ
    have hr₁_ne : r₁ ≠ 0 := smul_ne_zero hlam.ne' hξ
    have hnorm_r₁ : ‖r₁ - 0‖ / lam = ‖ξ‖ := by
      dsimp only [r₁]
      rw [sub_zero, norm_smul, Real.norm_of_nonneg hlam.le, mul_div_cancel_left₀ _ hlam.ne']
    have h_eq_airy :
        ((2 * Real.besselJ 1 (2 * Real.pi * θ * ‖ξ‖) /
            (2 * Real.pi * θ * ‖ξ‖) : ℝ) : ℂ) =
          ((2 * Real.besselJ 1 (Real.pi * θ * ‖ξ‖) /
              (Real.pi * θ * ‖ξ‖) : ℝ) : ℂ) := by
      by_contra hne_airy
      have hspec := hall r₁ 0 hr₁_ne
      have hpair := circularSourceFT_eq_airy_two_pi hI₀ hθ hlam hz (sub_ne_zero.mpr hr₁_ne)
      have harg2 : 2 * Real.pi * θ * ‖r₁ - 0‖ / lam = 2 * Real.pi * θ * ‖ξ‖ := by
        rw [mul_div_assoc, hnorm_r₁]
      have harg1 : Real.pi * θ * ‖r₁ - 0‖ / lam = Real.pi * θ * ‖ξ‖ := by
        rw [mul_div_assoc, hnorm_r₁]
      rw [harg2] at hpair; rw [harg1] at hspec
      have hang_eq : angularCircularSourceFT I₀ θ lam (r₁ - 0) =
          ((2 * Real.besselJ 1 (Real.pi * θ * ‖ξ‖) / (Real.pi * θ * ‖ξ‖) : ℝ) : ℂ) := by
        by_contra hnot
        have hlin := hspec hnot
        rw [hpair.2] at hlin; rw [hpair.1] at hnot; exact hnot hlin
      rw [hpair.1] at hang_eq; exact hne_airy hang_eq
    dsimp only [f₁, f₂]
    rw [MeasureTheory.fourier_uniformDisk2D_ne_zero c₁ hθ.le hξ,
      MeasureTheory.fourier_uniformDisk2D_ne_zero c₂ hθ2.le hξ, hc₁, hc₂]
    have hhalf : 2 * Real.pi * (θ / 2) * ‖ξ‖ = Real.pi * θ * ‖ξ‖ := by ring
    rw [one_mul, one_mul, hhalf, h_eq_airy]
  have hf₁_int : Integrable f₁ := MeasureTheory.integrable_uniformDisk2D c₁ θ
  have hf₂_int : Integrable f₂ := MeasureTheory.integrable_uniformDisk2D c₂ (θ / 2)
  have hf₁_l2 : MemLp f₁ 2 := MeasureTheory.memLp_uniformDisk2D_two c₁ θ
  have hf₂_l2 : MemLp f₂ 2 := MeasureTheory.memLp_uniformDisk2D_two c₂ (θ / 2)
  have hLp_eq : hf₁_l2.toLp f₁ = hf₂_l2.toLp f₂ := by
    apply (MeasureTheory.Lp.fourierTransformₗᵢ Plane2D ℂ).injective
    apply Lp.ext
    filter_upwards [hf₁_int.coeFn_fourier_toLp hf₁_l2, hf₂_int.coeFn_fourier_toLp hf₂_l2,
      ae_compl_singleton_plane2D 0 hf_fourier] with ξ h1 h2 h12
    change ⇑(𝓕 (hf₁_l2.toLp f₁) : Lp ℂ 2 (volume : Measure Plane2D)) ξ =
      ⇑(𝓕 (hf₂_l2.toLp f₂) : Lp ℂ 2 (volume : Measure Plane2D)) ξ
    rw [h1, h2, h12]
  have hae_eq : f₁ =ᵐ[volume] f₂ :=
    hf₁_l2.coeFn_toLp.symm.trans (by rw [hLp_eq]; exact hf₂_l2.coeFn_toLp)
  let U : Set Plane2D := Metric.ball (0 : Plane2D) θ ∩ (Metric.closedBall (0 : Plane2D) (θ / 2))ᶜ
  have hU_open : IsOpen U := Metric.isOpen_ball.inter Metric.isClosed_closedBall.isOpen_compl
  let p₀ : Plane2D := ((3 * θ) / 4) • unitXPlane2D
  have hp₀_norm : ‖p₀‖ = (3 * θ) / 4 := by
    dsimp only [p₀]
    rw [norm_smul, norm_unitXPlane2D, mul_one, Real.norm_of_nonneg (by positivity)]
  have hU_pos : 0 < volume U := by
    refine hU_open.measure_pos volume ⟨p₀, ?_, ?_⟩
    · rw [Metric.mem_ball, dist_zero_right, hp₀_norm]; linarith
    · rw [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, hp₀_norm]; linarith
  have hU_sub : U ⊆ {x : Plane2D | f₁ x ≠ f₂ x} := by
    intro x ⟨hball, hcompl⟩
    rw [Metric.mem_ball, dist_zero_right] at hball
    rw [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hcompl
    change f₁ x ≠ f₂ x; dsimp only [f₁, f₂]
    rw [MeasureTheory.uniformDisk2D_apply, MeasureTheory.uniformDisk2D_apply,
      ite_eq_left_iff.mpr fun h ↦ absurd hball.le h,
      ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hcompl)]
    have hc₁_pos : 0 < c₁ := by dsimp only [c₁]; positivity
    exact Complex.ofReal_ne_zero.mpr hc₁_pos.ne'
  exact hU_pos.ne' (measure_mono_null hU_sub (ae_iff.mp hae_eq))

/-! ### Discrepancy 2: Gaussian Source Exponent Factor of Four (`PCT_12.tex` Section 2.2) -/

/-- Normalized spatial Fourier transform of an angular Gaussian incoherent source
`scaledGaussian2D I₀ σ_θ` evaluated at `ξ = Δr / λ`. -/
def angularGaussianSourceFT (I₀ σ_θ lam : ℝ) (Δr : Plane2D) : ℂ :=
  (𝓕 (MeasureTheory.scaledGaussian2D I₀ σ_θ) ((1 / lam) • Δr)) /
    (𝓕 (MeasureTheory.scaledGaussian2D I₀ σ_θ) 0)

/-- Unfolding identity for `angularGaussianSourceFT`. -/
theorem angularGaussianSourceFT_def (I₀ σ_θ lam : ℝ) :
    angularGaussianSourceFT I₀ σ_θ lam = fun Δr ↦
      (𝓕 (MeasureTheory.scaledGaussian2D I₀ σ_θ) ((1 / lam) • Δr)) /
        (𝓕 (MeasureTheory.scaledGaussian2D I₀ σ_θ) 0) := by
  unfold angularGaussianSourceFT; rfl

@[simp, grind =]
theorem angularGaussianSourceFT_apply (I₀ σ_θ lam : ℝ) (Δr : Plane2D) :
    angularGaussianSourceFT I₀ σ_θ lam Δr =
      (𝓕 (MeasureTheory.scaledGaussian2D I₀ σ_θ) ((1 / lam) • Δr)) /
        (𝓕 (MeasureTheory.scaledGaussian2D I₀ σ_θ) 0) := by
  unfold angularGaussianSourceFT; rfl

/-- Normalized spatial Fourier transform of a physical Gaussian incoherent source of RMS width
`z σ_θ` at source-aperture distance `z`, evaluated at `ξ = Δr / (λ z)`. -/
def linearGaussianSourceFT (I₀ σ_θ lam z : ℝ) (Δr : Plane2D) : ℂ :=
  (𝓕 (MeasureTheory.scaledGaussian2D I₀ (z * σ_θ)) ((1 / (lam * z)) • Δr)) /
    (𝓕 (MeasureTheory.scaledGaussian2D I₀ (z * σ_θ)) 0)

/-- Unfolding identity for `linearGaussianSourceFT`. -/
theorem linearGaussianSourceFT_def (I₀ σ_θ lam z : ℝ) :
    linearGaussianSourceFT I₀ σ_θ lam z = fun Δr ↦
      (𝓕 (MeasureTheory.scaledGaussian2D I₀ (z * σ_θ)) ((1 / (lam * z)) • Δr)) /
        (𝓕 (MeasureTheory.scaledGaussian2D I₀ (z * σ_θ)) 0) := by
  unfold linearGaussianSourceFT; rfl

@[simp, grind =]
theorem linearGaussianSourceFT_apply (I₀ σ_θ lam z : ℝ) (Δr : Plane2D) :
    linearGaussianSourceFT I₀ σ_θ lam z Δr =
      (𝓕 (MeasureTheory.scaledGaussian2D I₀ (z * σ_θ)) ((1 / (lam * z)) • Δr)) /
        (𝓕 (MeasureTheory.scaledGaussian2D I₀ (z * σ_θ)) 0) := by
  unfold linearGaussianSourceFT; rfl

/-- **Gaussian Source Exponent Factor of Four**: for every `I₀ > 0`, `σ_θ > 0`, `λ > 0`, `z > 0`,
and every pair of distinct points `r₁ ≠ r₂` in `Plane2D`, both `angularGaussianSourceFT` and
`linearGaussianSourceFT` at `r₁ - r₂` equal `exp(-2π² σ_θ² ‖r₁ - r₂‖² / λ²)`, whose real value is
strictly smaller than the printed value `exp(-π² σ_θ² ‖r₁ - r₂‖² / (2 λ²))`. -/
theorem gaussianSourceFT_eq_and_re_lt_printed {I₀ σ_θ lam z : ℝ}
    (hI₀ : 0 < I₀) (hσ : 0 < σ_θ) (hlam : 0 < lam) (hz : 0 < z)
    {r₁ r₂ : Plane2D} (hne : r₁ ≠ r₂) :
    angularGaussianSourceFT I₀ σ_θ lam (r₁ - r₂) =
        ((Real.exp (-2 * Real.pi ^ 2 * σ_θ ^ 2 * ‖r₁ - r₂‖ ^ 2 / lam ^ 2) : ℝ) : ℂ) ∧
      linearGaussianSourceFT I₀ σ_θ lam z (r₁ - r₂) =
        ((Real.exp (-2 * Real.pi ^ 2 * σ_θ ^ 2 * ‖r₁ - r₂‖ ^ 2 / lam ^ 2) : ℝ) : ℂ) ∧
      (angularGaussianSourceFT I₀ σ_θ lam (r₁ - r₂)).re <
        Real.exp (-Real.pi ^ 2 * σ_θ ^ 2 * ‖r₁ - r₂‖ ^ 2 / (2 * lam ^ 2)) := by
  have h_ang : angularGaussianSourceFT I₀ σ_θ lam (r₁ - r₂) =
      ((Real.exp (-2 * Real.pi ^ 2 * σ_θ ^ 2 * ‖r₁ - r₂‖ ^ 2 / lam ^ 2) : ℝ) : ℂ) := by
    have hden : (I₀ * (2 * Real.pi * σ_θ ^ 2) : ℝ) ≠ 0 := by positivity
    rw [angularGaussianSourceFT_apply, MeasureTheory.fourier_scaledGaussian2D I₀ hσ.ne',
      MeasureTheory.fourier_scaledGaussian2D I₀ hσ.ne']
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      Real.exp_zero, mul_one, ← Complex.ofReal_div]
    congr 1; rw [mul_div_cancel_left₀ _ hden]; congr 1
    rw [norm_smul, Real.norm_of_nonneg (one_div_nonneg.mpr hlam.le)]; field_simp [hlam.ne']
  have h_lin : linearGaussianSourceFT I₀ σ_θ lam z (r₁ - r₂) =
      ((Real.exp (-2 * Real.pi ^ 2 * σ_θ ^ 2 * ‖r₁ - r₂‖ ^ 2 / lam ^ 2) : ℝ) : ℂ) := by
    have hzσ : z * σ_θ ≠ 0 := (mul_pos hz hσ).ne'
    have hcz : 0 < lam * z := mul_pos hlam hz
    have hden : (I₀ * (2 * Real.pi * (z * σ_θ) ^ 2) : ℝ) ≠ 0 := by positivity
    rw [linearGaussianSourceFT_apply, MeasureTheory.fourier_scaledGaussian2D I₀ hzσ,
      MeasureTheory.fourier_scaledGaussian2D I₀ hzσ]
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      Real.exp_zero, mul_one, ← Complex.ofReal_div]
    congr 1; rw [mul_div_cancel_left₀ _ hden]; congr 1
    rw [norm_smul, Real.norm_of_nonneg (one_div_nonneg.mpr hcz.le)]; field_simp [hlam.ne', hz.ne']
  refine ⟨h_ang, h_lin, ?_⟩
  rw [h_ang, Complex.ofReal_re, Real.exp_lt_exp]
  have hd_pos : 0 < ‖r₁ - r₂‖ ^ 2 := sq_pos_of_pos (norm_sub_pos_iff.mpr hne)
  have hfac_pos : 0 < Real.pi ^ 2 * σ_θ ^ 2 * ‖r₁ - r₂‖ ^ 2 / lam ^ 2 := by positivity
  have hl : -2 * Real.pi ^ 2 * σ_θ ^ 2 * ‖r₁ - r₂‖ ^ 2 / lam ^ 2 =
      -2 * (Real.pi ^ 2 * σ_θ ^ 2 * ‖r₁ - r₂‖ ^ 2 / lam ^ 2) := by ring
  have hr : -Real.pi ^ 2 * σ_θ ^ 2 * ‖r₁ - r₂‖ ^ 2 / (2 * lam ^ 2) =
      -(1 / 2) * (Real.pi ^ 2 * σ_θ ^ 2 * ‖r₁ - r₂‖ ^ 2 / lam ^ 2) := by ring
  linarith

/-- Explicit instantiation of the Gaussian source exponent discrepancy at `r₁ = unitXPlane2D` and
`r₂ = 0` for arbitrary `I₀ > 0`, `σ_θ > 0`, `λ > 0`, and `z > 0`. -/
theorem gaussianSource_exponent_counterexample {I₀ σ_θ lam z : ℝ}
    (hI₀ : 0 < I₀) (hσ : 0 < σ_θ) (hlam : 0 < lam) (hz : 0 < z) :
    (angularGaussianSourceFT I₀ σ_θ lam (unitXPlane2D - 0)).re <
        Real.exp (-Real.pi ^ 2 * σ_θ ^ 2 * ‖unitXPlane2D - 0‖ ^ 2 / (2 * lam ^ 2)) ∧
      angularGaussianSourceFT I₀ σ_θ lam (unitXPlane2D - 0) ≠
        ((Real.exp
            (-Real.pi ^ 2 * σ_θ ^ 2 * ‖unitXPlane2D - 0‖ ^ 2 / (2 * lam ^ 2)) : ℝ) : ℂ) ∧
      linearGaussianSourceFT I₀ σ_θ lam z (unitXPlane2D - 0) ≠
        ((Real.exp
            (-Real.pi ^ 2 * σ_θ ^ 2 * ‖unitXPlane2D - 0‖ ^ 2 / (2 * lam ^ 2)) : ℝ) : ℂ) := by
  have h := gaussianSourceFT_eq_and_re_lt_printed hI₀ hσ hlam hz unitXPlane2D_ne_zero
  refine ⟨h.2.2, fun heq ↦ ?_, fun heq ↦ ?_⟩
  · exact h.2.2.ne (by simpa only [Complex.ofReal_re] using congrArg Complex.re heq)
  · exact h.2.2.ne (by
      simpa only [Complex.ofReal_re] using congrArg Complex.re (h.1.trans (h.2.1.symm.trans heq)))

/-! ### Discrepancy 3: Deterministic Flat-Surface Rank-One Product vs Stationary Kernel -/

private lemma integral_gaussianCoherenceKernel_origin {ρ_c : ℝ} (hρ : 0 < ρ_c) :
    (∫ u : Plane2D, gaussianCoherenceKernel ρ_c u 0) =
      ((2 * Real.pi * ρ_c ^ 2 : ℝ) : ℂ) := by
  have hfun : (fun u : Plane2D ↦ gaussianCoherenceKernel ρ_c u 0) =
      MeasureTheory.scaledGaussian2D 1 ρ_c := by
    ext u
    rw [gaussianCoherenceKernel_apply, sub_zero, MeasureTheory.scaledGaussian2D_apply,
      Complex.ofReal_one, one_mul]
  rw [hfun, MeasureTheory.integral_scaledGaussian2D 1 hρ.ne', one_mul]

/-- Exact evaluation of the deterministic surface field `C_S(R(A₀))` for the admissible Gaussian
kernel `gaussianCoherenceKernel ρ_c` (`ρ_c > 0`) on a flat surface (`R(r) = R₀`, `φ_s(r) = φ₀`,
`U_i(r) = A₀`): the resulting field is spatially constant across `Plane2D` and equals
`(2π ρ_c²) * (R₀ exp(i φ₀) A₀)`. -/
theorem surfaceCoherenceOp_gaussian_flat_const {ρ_c : ℝ} (hρ : 0 < ρ_c)
    (R₀ A₀ : ℂ) (φ₀ : ℝ) (r : Plane2D) :
    surfaceCoherenceOp (gaussianCoherenceKernel ρ_c)
        (reflectionOp (fun _ ↦ R₀) (fun _ ↦ φ₀) (fun _ ↦ A₀)) r =
      ((2 * Real.pi * ρ_c ^ 2 : ℝ) : ℂ) *
        (R₀ * Complex.exp (Complex.I * (φ₀ : ℂ)) * A₀) := by
  have hstat : gaussianCoherenceKernel ρ_c =
      fun x y : Plane2D ↦ gaussianCoherenceKernel ρ_c (x - y) 0 := by
    ext x y; rw [gaussianCoherenceKernel_apply, gaussianCoherenceKernel_apply, sub_zero]
  have hrefl : reflectionOp (fun _ : Plane2D ↦ R₀) (fun _ ↦ φ₀) (fun _ ↦ A₀) =
      fun _ ↦ R₀ * Complex.exp (Complex.I * (φ₀ : ℂ)) * A₀ := by
    ext x; rw [reflectionOp_apply]
  rw [hstat,
    ← stationarySurfaceOp_eq_surfaceCoherenceOp (fun u ↦ gaussianCoherenceKernel ρ_c u 0),
    hrefl, stationarySurfaceOp_const, integral_gaussianCoherenceKernel_origin hρ]

/-- Exact evaluation of the deterministic rank-one product `coherentMutualCoherence U_s r₁ r₂` for
`U_s = surfaceCoherenceOp (gaussianCoherenceKernel ρ_c) (reflectionOp R₀ φ₀ A₀)`: it is constant
with value `‖R₀‖² * ‖A₀‖² * (2π ρ_c²)²` for all `(r₁, r₂) ∈ Plane2D × Plane2D`, completely losing
spatial dependence on `r₁ - r₂`. -/
theorem coherentMutualCoherence_gaussian_flat_const {ρ_c : ℝ} (hρ : 0 < ρ_c)
    (R₀ A₀ : ℂ) (φ₀ : ℝ) (r₁ r₂ : Plane2D) :
    coherentMutualCoherence
        (surfaceCoherenceOp (gaussianCoherenceKernel ρ_c)
          (reflectionOp (fun _ ↦ R₀) (fun _ ↦ φ₀) (fun _ ↦ A₀)))
        r₁ r₂ =
      ((‖R₀‖ ^ 2 * ‖A₀‖ ^ 2 * (2 * Real.pi * ρ_c ^ 2) ^ 2 : ℝ) : ℂ) := by
  rw [coherentMutualCoherence_apply, surfaceCoherenceOp_gaussian_flat_const hρ R₀ A₀ φ₀ r₁,
    surfaceCoherenceOp_gaussian_flat_const hρ R₀ A₀ φ₀ r₂]
  set c : ℝ := 2 * Real.pi * ρ_c ^ 2
  set w : ℂ := R₀ * Complex.exp (Complex.I * (φ₀ : ℂ)) * A₀
  have hw_norm : ‖w‖ = ‖R₀‖ * ‖A₀‖ := by
    dsimp only [w]
    rw [norm_mul, norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
  calc starRingEnd ℂ ((c : ℂ) * w) * ((c : ℂ) * w)
      = ((c : ℂ) * starRingEnd ℂ (c : ℂ)) * (w * starRingEnd ℂ w) := by rw [map_mul]; ring
    _ = ((c ^ 2 : ℝ) : ℂ) * ((‖w‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.conj_ofReal, Complex.mul_conj', ← Complex.ofReal_mul, ← sq,
            ← Complex.ofReal_pow]
    _ = ((‖R₀‖ ^ 2 * ‖A₀‖ ^ 2 * c ^ 2 : ℝ) : ℂ) := by
          rw [← Complex.ofReal_mul, hw_norm]; congr 1; ring

/-- Even at the special coherence length `ρ_c = 1 / √(2π)` where `2π ρ_c² = 1` (so the diagonal
values at `r₁ = r₂` accidentally coincide), the deterministic rank-one product disagrees with
`‖R₀‖² ‖A₀‖² K_S(r₁, r₂)` at every off-diagonal pair `r₁ ≠ r₂` (e.g. `unitXPlane2D` and `0`). -/
theorem flatSurface_rankOne_neq_stationaryKernel_unitIntegral
    {R₀ A₀ : ℂ} (hR₀ : R₀ ≠ 0) (hA₀ : A₀ ≠ 0) (φ₀ : ℝ)
    {r₁ r₂ : Plane2D} (hne : r₁ ≠ r₂) :
    let ρ_c : ℝ := 1 / Real.sqrt (2 * Real.pi)
    IsAdmissibleCoherenceKernel (gaussianCoherenceKernel ρ_c) ρ_c ∧
      coherentMutualCoherence
          (surfaceCoherenceOp (gaussianCoherenceKernel ρ_c)
            (reflectionOp (fun _ ↦ R₀) (fun _ ↦ φ₀) (fun _ ↦ A₀)))
          r₁ r₂ ≠
        ((‖R₀‖ ^ 2 * ‖A₀‖ ^ 2 : ℝ) : ℂ) * gaussianCoherenceKernel ρ_c r₁ r₂ := by
  intro ρ_c
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have hρ_pos : 0 < ρ_c := div_pos zero_lt_one (Real.sqrt_pos.mpr h2pi_pos)
  refine ⟨isAdmissibleCoherenceKernel_gaussianCoherenceKernel hρ_pos, ?_⟩
  have h2pi_ρ : 2 * Real.pi * ρ_c ^ 2 = 1 := by
    dsimp only [ρ_c]
    rw [div_pow, one_pow, Real.sq_sqrt h2pi_pos.le, mul_div_cancel₀ _ h2pi_pos.ne']
  rw [coherentMutualCoherence_gaussian_flat_const hρ_pos R₀ A₀ φ₀ r₁ r₂, h2pi_ρ, one_pow, mul_one]
  intro heq
  have hre := congrArg Complex.re heq
  rw [gaussianCoherenceKernel_apply, ← Complex.ofReal_neg, ← Complex.ofReal_exp,
    ← Complex.ofReal_mul, Complex.ofReal_re, Complex.ofReal_re] at hre
  have hamp_pos : 0 < ‖R₀‖ ^ 2 * ‖A₀‖ ^ 2 :=
    mul_pos (sq_pos_of_pos (norm_pos_iff.mpr hR₀)) (sq_pos_of_pos (norm_pos_iff.mpr hA₀))
  have hexp_lt : Real.exp (-(‖r₁ - r₂‖ ^ 2 / (2 * ρ_c ^ 2))) < 1 := by
    rw [Real.exp_lt_one_iff, neg_lt_zero]
    exact div_pos (sq_pos_of_pos (norm_sub_pos_iff.mpr hne)) (by positivity)
  nlinarith

/-- **Unconditional Flat-Surface Rank-One Discrepancy**: for EVERY `ρ_c > 0`, `R₀ ≠ 0`, `A₀ ≠ 0`,
and `φ₀ : ℝ`, `gaussianCoherenceKernel ρ_c` satisfies `IsAdmissibleCoherenceKernel`, yet the
deterministic rank-one identity
`∀ r₁ r₂, coherentMutualCoherence U_s r₁ r₂ = ‖R₀‖² ‖A₀‖² K_S(r₁, r₂)` fails. -/
theorem flatSurface_rankOne_universal_counterexample {ρ_c : ℝ} (hρ : 0 < ρ_c)
    {R₀ A₀ : ℂ} (hR₀ : R₀ ≠ 0) (hA₀ : A₀ ≠ 0) (φ₀ : ℝ) :
    IsAdmissibleCoherenceKernel (gaussianCoherenceKernel ρ_c) ρ_c ∧
      ¬ (∀ r₁ r₂ : Plane2D,
        coherentMutualCoherence
            (surfaceCoherenceOp (gaussianCoherenceKernel ρ_c)
              (reflectionOp (fun _ ↦ R₀) (fun _ ↦ φ₀) (fun _ ↦ A₀)))
            r₁ r₂ =
          ((‖R₀‖ ^ 2 * ‖A₀‖ ^ 2 : ℝ) : ℂ) * gaussianCoherenceKernel ρ_c r₁ r₂) := by
  refine ⟨isAdmissibleCoherenceKernel_gaussianCoherenceKernel hρ, fun hall ↦ ?_⟩
  have hamp_pos : 0 < ‖R₀‖ ^ 2 * ‖A₀‖ ^ 2 :=
    mul_pos (sq_pos_of_pos (norm_pos_iff.mpr hR₀)) (sq_pos_of_pos (norm_pos_iff.mpr hA₀))
  have h00 := hall 0 0
  have hk00 : gaussianCoherenceKernel ρ_c 0 0 = 1 := by simp [gaussianCoherenceKernel_apply]
  rw [coherentMutualCoherence_gaussian_flat_const hρ R₀ A₀ φ₀ 0 0, hk00, mul_one] at h00
  have h00_re : ‖R₀‖ ^ 2 * ‖A₀‖ ^ 2 * (2 * Real.pi * ρ_c ^ 2) ^ 2 = ‖R₀‖ ^ 2 * ‖A₀‖ ^ 2 := by
    simpa only [Complex.ofReal_re] using congrArg Complex.re h00
  have hsq_one : (2 * Real.pi * ρ_c ^ 2) ^ 2 = 1 := by nlinarith
  have h10 := hall unitXPlane2D 0
  rw [coherentMutualCoherence_gaussian_flat_const hρ R₀ A₀ φ₀ unitXPlane2D 0, hsq_one, mul_one,
    gaussianCoherenceKernel_apply, sub_zero, norm_unitXPlane2D, one_pow,
    ← Complex.ofReal_neg, ← Complex.ofReal_exp, ← Complex.ofReal_mul] at h10
  have h10_re : ‖R₀‖ ^ 2 * ‖A₀‖ ^ 2 =
      ‖R₀‖ ^ 2 * ‖A₀‖ ^ 2 * Real.exp (-(1 / (2 * ρ_c ^ 2))) := by
    simpa only [Complex.ofReal_re] using congrArg Complex.re h10
  have hexp_lt : Real.exp (-(1 / (2 * ρ_c ^ 2))) < 1 := by
    rw [Real.exp_lt_one_iff, neg_lt_zero]; positivity
  nlinarith

/-! ### Discrepancy 4: Combined Field Operator Non-Unitarity and Normalization Tension -/

private lemma fourier_gaussian2D_eq (ξ : Plane2D) :
    𝓕 MeasureTheory.gaussian2D ξ =
      ((Real.pi * Real.exp (-Real.pi ^ 2 * ‖ξ‖ ^ 2) : ℝ) : ℂ) := by
  have hscaled : MeasureTheory.gaussian2D =
      MeasureTheory.scaledGaussian2D 1 (1 / Real.sqrt 2) := by
    ext x
    rw [MeasureTheory.gaussian2D_apply, MeasureTheory.scaledGaussian2D_apply,
      Complex.ofReal_one, one_mul, div_pow, one_pow, Real.sq_sqrt zero_le_two,
      ← Complex.ofReal_neg, ← Complex.ofReal_exp, ← Complex.ofReal_neg, ← Complex.ofReal_exp]
    exact congrArg Complex.ofReal (congrArg Real.exp (by ring))
  have hσ : (1 / Real.sqrt 2 : ℝ) ≠ 0 := by positivity
  rw [hscaled, MeasureTheory.fourier_scaledGaussian2D 1 hσ ξ]
  congr 1
  have h1 : 1 * (2 * Real.pi * (1 / Real.sqrt 2) ^ 2) = Real.pi := by
    rw [div_pow, one_pow, Real.sq_sqrt zero_le_two]; ring
  have h2 : -2 * Real.pi ^ 2 * (1 / Real.sqrt 2) ^ 2 * ‖ξ‖ ^ 2 = -Real.pi ^ 2 * ‖ξ‖ ^ 2 := by
    rw [div_pow, one_pow, Real.sq_sqrt zero_le_two]; ring
  rw [h1, h2]

private lemma norm_sq_convMultiplierCLM_gaussian2DLp {k_S : Plane2D → ℂ} (hk_S : Integrable k_S) :
    ‖MeasureTheory.convMultiplierCLM k_S hk_S MeasureTheory.gaussian2DLp‖ ^ 2 =
      ∫ ξ : Plane2D, ‖𝓕 k_S ξ‖ ^ 2 *
        (Real.pi ^ 2 * Real.exp (-2 * Real.pi ^ 2 * ‖ξ‖ ^ 2)) := by
  let v := MeasureTheory.convMultiplierCLM k_S hk_S MeasureTheory.gaussian2DLp
  have hplanch : ‖v‖ ^ 2 = ‖(𝓕 v : Lp ℂ 2 (volume : Measure Plane2D))‖ ^ 2 := by
    rw [MeasureTheory.Lp.norm_fourier_eq]
  rw [hplanch, ← Lp.integral_norm_sq_eq_norm_sq]
  have hfv : (𝓕 v : Lp ℂ 2 (volume : Measure Plane2D)) =
      ((MeasureTheory.memLp_top_fourier k_S hk_S).toLp (𝓕 k_S) •
        (𝓕 MeasureTheory.gaussian2DLp : Lp ℂ 2 (volume : Measure Plane2D))) := by
    dsimp only [v]
    rw [MeasureTheory.convMultiplierCLM_def, MeasureTheory.Lp.fourier_fourierMultiplierCLM]
  rw [hfv]
  have hg_def : MeasureTheory.gaussian2DLp =
      MeasureTheory.memLp_gaussian2D_two.toLp MeasureTheory.gaussian2D := rfl
  refine integral_congr_ae ?_
  filter_upwards [MeasureTheory.Lp.coeFn_lpSMul (r := 2)
      ((MeasureTheory.memLp_top_fourier k_S hk_S).toLp (𝓕 k_S))
      (𝓕 MeasureTheory.gaussian2DLp : Lp ℂ 2 (volume : Measure Plane2D)),
    (MeasureTheory.memLp_top_fourier k_S hk_S).coeFn_toLp,
    hg_def ▸ MeasureTheory.integrable_gaussian2D.coeFn_fourier_toLp
      MeasureTheory.memLp_gaussian2D_two] with ξ h1 h2 h3
  rw [h1, Pi.smul_apply', smul_eq_mul, h2, h3, norm_mul, mul_pow, fourier_gaussian2D_eq,
    Complex.norm_real, Real.norm_of_nonneg (mul_nonneg Real.pi_pos.le (Real.exp_pos _).le),
    mul_pow, ← Real.exp_nat_mul]
  exact congrArg (‖𝓕 k_S ξ‖ ^ 2 * ·)
    (congrArg (Real.pi ^ 2 * ·) (congrArg Real.exp (by rw [Nat.cast_ofNat]; ring)))

private lemma gaussian2DLp_ne_zero : MeasureTheory.gaussian2DLp ≠ 0 := by
  intro h0; have hnsq := MeasureTheory.norm_sq_gaussian2DLp
  rw [h0, norm_zero, sq, mul_zero] at hnsq; linarith [Real.pi_pos]

/-- **Combined Field Operator Strict `L²` Energy Loss**: for every `ρ_c > 0` and any propagation
parameters `z, lam : ℝ`, the unit-integral Gaussian surface kernel
`k_S = MeasureTheory.unitGaussian2D ρ_c` satisfies `∫ k_S = 1` and `∫ ‖k_S‖ = 1`, yet the combined
operator `stationaryTotalCLM z lam k_S hk_S` strictly attenuates the `L²` optical energy of the
nonzero Gaussian beam `MeasureTheory.gaussian2DLp`. -/
theorem stationaryTotalCLM_unitGaussian2D_energy_strict_loss {ρ_c : ℝ} (hρ : 0 < ρ_c)
    (z lam : ℝ) :
    let k_S : Plane2D → ℂ := MeasureTheory.unitGaussian2D ρ_c
    let hk_S : Integrable k_S := MeasureTheory.integrable_unitGaussian2D ρ_c
    (∫ u, k_S u = 1) ∧ (∫ u, ‖k_S u‖ = 1) ∧ MeasureTheory.gaussian2DLp ≠ 0 ∧
      (∫ r, ‖(stationaryTotalCLM z lam k_S hk_S
          MeasureTheory.gaussian2DLp : Plane2D → ℂ) r‖ ^ 2) =
        (Real.pi / 2) / (1 + 2 * ρ_c ^ 2) ∧
      (∫ r, ‖(stationaryTotalCLM z lam k_S hk_S
          MeasureTheory.gaussian2DLp : Plane2D → ℂ) r‖ ^ 2) <
        ∫ r, ‖(MeasureTheory.gaussian2DLp : Plane2D → ℂ) r‖ ^ 2 := by
  intro k_S hk_S
  have hk_int1 : ∫ u, k_S u = 1 := MeasureTheory.integral_unitGaussian2D hρ.ne'
  have hk_norm1 : ∫ u, ‖k_S u‖ = 1 := by
    have hpt : (fun u : Plane2D ↦ ((‖k_S u‖ : ℝ) : ℂ)) = k_S := by
      ext u; dsimp only [k_S]
      rw [MeasureTheory.unitGaussian2D_apply, ← Complex.ofReal_neg, ← Complex.ofReal_exp,
        ← Complex.ofReal_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hc : ((∫ u, ‖k_S u‖ : ℝ) : ℂ) = 1 := by rw [← integral_complex_ofReal, hpt, hk_int1]
    exact Complex.ofReal_injective hc
  have hlhs_eval :
      (∫ r, ‖(stationaryTotalCLM z lam k_S hk_S
          MeasureTheory.gaussian2DLp : Plane2D → ℂ) r‖ ^ 2) =
        (Real.pi / 2) / (1 + 2 * ρ_c ^ 2) := by
    rw [Lp.integral_norm_sq_eq_norm_sq, stationaryTotalCLM_apply, norm_paraxialPropCLM_apply,
      stationarySurfaceCLM_def, norm_sq_convMultiplierCLM_gaussian2DLp hk_S]
    have hpt : (fun ξ : Plane2D ↦ ‖𝓕 k_S ξ‖ ^ 2 *
        (Real.pi ^ 2 * Real.exp (-2 * Real.pi ^ 2 * ‖ξ‖ ^ 2))) =
        fun ξ : Plane2D ↦ Real.pi ^ 2 *
          Real.exp (-(2 * Real.pi ^ 2 * (1 + 2 * ρ_c ^ 2)) * ‖ξ‖ ^ 2) := by
      ext ξ; dsimp only [k_S]
      rw [MeasureTheory.fourier_unitGaussian2D hρ.ne' ξ]
      have hcast : (-2 * (Real.pi : ℂ) ^ 2 * (ρ_c : ℂ) ^ 2 * (‖ξ‖ : ℂ) ^ 2) =
          ((-2 * Real.pi ^ 2 * ρ_c ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast, ← Complex.ofReal_exp, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_nat_mul]
      calc Real.exp ((2 : ℕ) * (-2 * Real.pi ^ 2 * ρ_c ^ 2 * ‖ξ‖ ^ 2)) *
            (Real.pi ^ 2 * Real.exp (-2 * Real.pi ^ 2 * ‖ξ‖ ^ 2))
          = Real.pi ^ 2 * (Real.exp ((2 : ℕ) * (-2 * Real.pi ^ 2 * ρ_c ^ 2 * ‖ξ‖ ^ 2)) *
              Real.exp (-2 * Real.pi ^ 2 * ‖ξ‖ ^ 2)) := by ring
        _ = Real.pi ^ 2 *
              Real.exp (-(2 * Real.pi ^ 2 * (1 + 2 * ρ_c ^ 2)) * ‖ξ‖ ^ 2) := by
            rw [← Real.exp_add]; congr 2; rw [Nat.cast_ofNat]; ring
    have hb_pos : 0 < 2 * Real.pi ^ 2 * (1 + 2 * ρ_c ^ 2) := by positivity
    rw [hpt, integral_const_mul, GaussianFourier.integral_rexp_neg_mul_sq_norm hb_pos,
      finrank_euclideanSpace_fin]
    have hdiv : (((2 : ℕ) : ℝ) / 2 : ℝ) = 1 := by norm_num
    rw [hdiv, Real.rpow_one]
    field_simp [Real.pi_ne_zero, (by positivity : (1 + 2 * ρ_c ^ 2) ≠ 0)]
  have hrhs_eval : ∫ r, ‖(MeasureTheory.gaussian2DLp : Plane2D → ℂ) r‖ ^ 2 = Real.pi / 2 := by
    rw [Lp.integral_norm_sq_eq_norm_sq, MeasureTheory.norm_sq_gaussian2DLp]
  refine ⟨hk_int1, hk_norm1, gaussian2DLp_ne_zero, hlhs_eval, ?_⟩
  rw [hlhs_eval, hrhs_eval]
  exact div_lt_self (div_pos Real.pi_pos zero_lt_two) (lt_add_of_pos_right 1 (by positivity))

/-- **Uniform-Field Regional Average Intensity Amplification under Unit-Diagonal Normalization**:
for the unit-diagonal admissible Gaussian kernel `k_adm u = gaussianCoherenceKernel 1 u 0`
(`K_S(r, r) = 1`, `∫ u, k_adm u = 2π`) on `A = Metric.closedBall 0 1` and uniform field `U₀ = 1`,
the regional average intensity equals `4π²`, strictly exceeding `1`. -/
theorem admissibleDiagGaussian_averageIntensity_unitDisk_eq :
    let k_adm : Plane2D → ℂ := fun u ↦ gaussianCoherenceKernel 1 u 0
    let A : Set Plane2D := Metric.closedBall (0 : Plane2D) 1
    IsAdmissibleCoherenceKernel (gaussianCoherenceKernel 1) 1 ∧
      (1 / volume.real A) * (∫ r in A, ‖stationarySurfaceOp k_adm (fun _ ↦ (1 : ℂ)) r‖ ^ 2) =
        4 * Real.pi ^ 2 ∧
      (1 / volume.real A) * (∫ r in A, ‖stationarySurfaceOp k_adm (fun _ ↦ (1 : ℂ)) r‖ ^ 2) ≠
        (1 / volume.real A) * (∫ _r in A, ‖(1 : ℂ)‖ ^ 2) := by
  intro k_adm A
  have hvol : volume.real A = Real.pi := by
    dsimp only [A]
    rw [volume_real_closedBall_eq_coherenceCellArea zero_le_one 0, coherenceCellArea_apply,
      one_pow, mul_one]
  have hint_k : ∫ u, k_adm u = ((2 * Real.pi : ℝ) : ℂ) := by
    simpa only [one_pow, mul_one] using integral_gaussianCoherenceKernel_origin zero_lt_one
  have hlhs : (1 / volume.real A) *
      (∫ r in A, ‖stationarySurfaceOp k_adm (fun _ ↦ (1 : ℂ)) r‖ ^ 2) = 4 * Real.pi ^ 2 := by
    have hpt : ∀ r : Plane2D,
        ‖stationarySurfaceOp k_adm (fun _ ↦ (1 : ℂ)) r‖ ^ 2 = 4 * Real.pi ^ 2 := fun r ↦ by
      rw [stationarySurfaceOp_const, mul_one, hint_k, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]; ring
    simp_rw [hpt]; rw [setIntegral_const, smul_eq_mul, hvol]; field_simp [Real.pi_ne_zero]
  have hrhs : (1 / volume.real A) * (∫ _r in A, ‖(1 : ℂ)‖ ^ 2) = 1 := by
    simp only [norm_one, one_pow, setIntegral_const, smul_eq_mul, mul_one, hvol]
    field_simp [Real.pi_ne_zero]
  refine ⟨isAdmissibleCoherenceKernel_gaussianCoherenceKernel zero_lt_one, hlhs, ?_⟩
  rw [hlhs, hrhs]; nlinarith [Real.pi_gt_three]

/-- Integrability of the unit-diagonal admissible Gaussian kernel
`u ↦ gaussianCoherenceKernel 1 u 0`. -/
theorem integrable_admissibleDiagGaussian :
    Integrable (fun u : Plane2D ↦ gaussianCoherenceKernel 1 u 0) := by
  have hfun : (fun u : Plane2D ↦ gaussianCoherenceKernel 1 u 0) =
      MeasureTheory.scaledGaussian2D 1 1 := by
    ext u
    rw [gaussianCoherenceKernel_apply, sub_zero, MeasureTheory.scaledGaussian2D_apply,
      Complex.ofReal_one, one_mul]
  rw [hfun]; exact MeasureTheory.integrable_scaledGaussian2D 1 one_ne_zero

/-- **`L²` Norm and Spectral Amplification under Unit-Diagonal Normalization**: for the
unit-diagonal admissible Gaussian kernel `k_adm u = gaussianCoherenceKernel 1 u 0`, the `L²`
norm of `stationarySurfaceCLM k_adm hk_adm MeasureTheory.gaussian2DLp` strictly exceeds
`‖MeasureTheory.gaussian2DLp‖` (`‖C_S(gaussian2DLp)‖² = (2π³) / 3 > π / 2`), showing that spectral
localization in `[0, 1]` requires `L¹` Schur normalization rather than `K(r, r) = 1`. -/
theorem admissibleDiagGaussian_norm_amplification :
    ‖stationarySurfaceCLM (fun u ↦ gaussianCoherenceKernel 1 u 0)
        integrable_admissibleDiagGaussian MeasureTheory.gaussian2DLp‖ ^ 2 =
      (2 * Real.pi ^ 3) / 3 ∧
      ‖MeasureTheory.gaussian2DLp‖ <
        ‖stationarySurfaceCLM (fun u ↦ gaussianCoherenceKernel 1 u 0)
            integrable_admissibleDiagGaussian MeasureTheory.gaussian2DLp‖ := by
  let k_adm : Plane2D → ℂ := fun u ↦ gaussianCoherenceKernel 1 u 0
  have hfun : k_adm = MeasureTheory.scaledGaussian2D 1 1 := by
    ext u; dsimp only [k_adm]
    rw [gaussianCoherenceKernel_apply, sub_zero, MeasureTheory.scaledGaussian2D_apply,
      Complex.ofReal_one, one_mul]
  have hsq : ‖stationarySurfaceCLM k_adm integrable_admissibleDiagGaussian
      MeasureTheory.gaussian2DLp‖ ^ 2 = (2 * Real.pi ^ 3) / 3 := by
    rw [stationarySurfaceCLM_def,
      norm_sq_convMultiplierCLM_gaussian2DLp integrable_admissibleDiagGaussian]
    have hpt : (fun ξ : Plane2D ↦ ‖𝓕 k_adm ξ‖ ^ 2 *
        (Real.pi ^ 2 * Real.exp (-2 * Real.pi ^ 2 * ‖ξ‖ ^ 2))) =
        fun ξ : Plane2D ↦ (4 * Real.pi ^ 4) *
          Real.exp (-(6 * Real.pi ^ 2) * ‖ξ‖ ^ 2) := by
      ext ξ
      rw [hfun, MeasureTheory.fourier_scaledGaussian2D 1 one_ne_zero ξ]
      have hexp1 : -2 * Real.pi ^ 2 * 1 ^ 2 * ‖ξ‖ ^ 2 = -2 * Real.pi ^ 2 * ‖ξ‖ ^ 2 := by ring
      have hpre1 : 1 * (2 * Real.pi * 1 ^ 2) = 2 * Real.pi := by ring
      rw [hexp1, hpre1, Complex.norm_real,
        Real.norm_of_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le),
        mul_pow, ← Real.exp_nat_mul]
      calc ((2 * Real.pi) ^ 2 * Real.exp ((2 : ℕ) * (-2 * Real.pi ^ 2 * ‖ξ‖ ^ 2))) *
            (Real.pi ^ 2 * Real.exp (-2 * Real.pi ^ 2 * ‖ξ‖ ^ 2))
          = (4 * Real.pi ^ 4) * (Real.exp ((2 : ℕ) * (-2 * Real.pi ^ 2 * ‖ξ‖ ^ 2)) *
              Real.exp (-2 * Real.pi ^ 2 * ‖ξ‖ ^ 2)) := by ring
        _ = (4 * Real.pi ^ 4) * Real.exp (-(6 * Real.pi ^ 2) * ‖ξ‖ ^ 2) := by
            rw [← Real.exp_add]; congr 2; rw [Nat.cast_ofNat]; ring
    have hb_pos : 0 < 6 * Real.pi ^ 2 := by positivity
    rw [hpt, integral_const_mul, GaussianFourier.integral_rexp_neg_mul_sq_norm hb_pos,
      finrank_euclideanSpace_fin]
    have hdiv : (((2 : ℕ) : ℝ) / 2 : ℝ) = 1 := by norm_num
    rw [hdiv, Real.rpow_one]; field_simp [Real.pi_ne_zero]; ring
  refine ⟨hsq, ?_⟩
  have hlt_sq : ‖MeasureTheory.gaussian2DLp‖ ^ 2 <
      ‖stationarySurfaceCLM k_adm integrable_admissibleDiagGaussian
        MeasureTheory.gaussian2DLp‖ ^ 2 := by
    rw [MeasureTheory.norm_sq_gaussian2DLp, hsq]
    nlinarith [Real.pi_gt_three, Real.pi_pos, sq_nonneg (Real.pi - 3)]
  nlinarith [norm_nonneg MeasureTheory.gaussian2DLp,
    norm_nonneg (stationarySurfaceCLM k_adm integrable_admissibleDiagGaussian
      MeasureTheory.gaussian2DLp)]

/-! ### Discrepancy 5: Additive Fluctuation Variance Obstruction (`PCT_12.tex` App. A.2) -/

/-- **Additive Fluctuation Variance Obstruction on Unit-Diagonal Coherence Kernels**: for any
nonzero uniform reflection coefficient `R₀ ≠ 0`, nonzero plane-wave amplitude `A₀ ≠ 0`, phase
`φ_R : ℝ`, and positive coherence radius `ρ_c > 0`, `γ_S = gaussianCoherenceKernel ρ_c` is an
admissible coherence kernel (`γ_S(r, r) = 1`), yet no measurable space `(Ω, μ)` and fluctuation
field `ΔU_s : Ω → Plane2D → ℂ` can have integrable second moments satisfying
`∫ ω, conj(ΔU_s ω r₁) * ΔU_s ω r₂ dμ = ‖R₀ exp(i φ_R) A₀‖² * (γ_S(r₁, r₂) - 1)` for all
`r₁, r₂ ∈ ℝ²`. -/
theorem appendixA_additive_fluctuation_obstruction
    {R₀ A₀ : ℂ} (hR₀ : R₀ ≠ 0) (hA₀ : A₀ ≠ 0) (φ_R : ℝ) {ρ_c : ℝ} (hρ : 0 < ρ_c) :
    IsAdmissibleCoherenceKernel (gaussianCoherenceKernel ρ_c) ρ_c ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (ΔU_s : Ω → Plane2D → ℂ),
        (∀ r₁ r₂, Integrable (fun ω ↦ starRingEnd ℂ (ΔU_s ω r₁) * ΔU_s ω r₂) μ) →
        ¬ (∀ r₁ r₂,
            (∫ ω, starRingEnd ℂ (ΔU_s ω r₁) * ΔU_s ω r₂ ∂μ) =
              ((‖reflectionOp (fun _ ↦ R₀) (fun _ ↦ φ_R) (fun _ ↦ A₀) 0‖ ^ 2 : ℝ) : ℂ) *
                (gaussianCoherenceKernel ρ_c r₁ r₂ - 1)) := by
  refine ⟨isAdmissibleCoherenceKernel_gaussianCoherenceKernel hρ, ?_⟩
  intro Ω _ μ ΔU_s h_int h_corr
  have hdiag_ae : ∀ r : Plane2D, ∀ᵐ ω ∂μ, ΔU_s ω r = 0 := fun r ↦ by
    have hdiag_c := h_corr r r
    simp only [gaussianCoherenceKernel_apply, sub_self, norm_zero, zero_pow two_ne_zero,
      zero_div, Complex.ofReal_zero, neg_zero, Complex.exp_zero, mul_zero] at hdiag_c
    have hre_pt : ∀ ω : Ω,
        (starRingEnd ℂ (ΔU_s ω r) * ΔU_s ω r).re = ‖ΔU_s ω r‖ ^ 2 := fun ω ↦ by
      rw [mul_comm, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
    have hsq_int : Integrable (fun ω ↦ ‖ΔU_s ω r‖ ^ 2) μ :=
      (h_int r r).re.congr (.of_forall fun ω ↦ hre_pt ω)
    have hsq_zero : (∫ ω, ‖ΔU_s ω r‖ ^ 2 ∂μ) = 0 := by
      have hcomm := Complex.reCLM.integral_comp_comm (h_int r r)
      have h0 : (∫ ω, starRingEnd ℂ (ΔU_s ω r) * ΔU_s ω r ∂μ).re = 0 := by
        rw [hdiag_c, Complex.zero_re]
      calc (∫ ω, ‖ΔU_s ω r‖ ^ 2 ∂μ)
          = ∫ ω, (starRingEnd ℂ (ΔU_s ω r) * ΔU_s ω r).re ∂μ :=
            integral_congr_ae (.of_forall fun ω ↦ (hre_pt ω).symm)
        _ = (∫ ω, starRingEnd ℂ (ΔU_s ω r) * ΔU_s ω r ∂μ).re := hcomm
        _ = 0 := h0
    have hae_sq : (fun ω ↦ ‖ΔU_s ω r‖ ^ 2) =ᵐ[μ] 0 :=
      (MeasureTheory.integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hsq_int).1 hsq_zero
    filter_upwards [hae_sq] with ω hω
    exact norm_eq_zero.1 (sq_eq_zero_iff.1 hω)
  have hcross_zero : (∫ ω, starRingEnd ℂ (ΔU_s ω unitXPlane2D) * ΔU_s ω 0 ∂μ) = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hdiag_ae unitXPlane2D] with ω hω
    simp [hω]
  have hcross_eq := h_corr unitXPlane2D 0
  rw [hcross_zero] at hcross_eq
  have hB_ne : ((‖reflectionOp (fun _ ↦ R₀) (fun _ ↦ φ_R) (fun _ ↦ A₀) 0‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
    rw [norm_reflectionOp]
    exact Complex.ofReal_ne_zero.2 (pow_ne_zero 2 (mul_ne_zero (norm_ne_zero_iff.2 hR₀)
      (norm_ne_zero_iff.2 hA₀)))
  have hK_ne : gaussianCoherenceKernel ρ_c unitXPlane2D 0 - 1 ≠ 0 := by
    intro hK
    have hre := congr_arg Complex.re hK
    rw [gaussianCoherenceKernel_apply, sub_zero, norm_unitXPlane2D, one_pow,
      ← Complex.ofReal_neg, ← Complex.ofReal_exp, Complex.sub_re, Complex.ofReal_re,
      Complex.one_re, Complex.zero_re] at hre
    have hexp_lt : Real.exp (-(1 / (2 * ρ_c ^ 2))) < 1 :=
      Real.exp_lt_one_iff.2 (neg_lt_zero.2 (by positivity))
    linarith
  exact mul_ne_zero hB_ne hK_ne hcross_eq.symm

/-! ### Joint Intended-Domain Non-Vacuity Benchmark -/

/-- **Joint Intended-Domain Non-Vacuity Benchmark**: at concrete paraxial optical parameters
`λ = 1 / 2`, `z = 10`, `L_surface = 1`, `L_detector = 1`, `ε = 1 / 5`, `θ = 1 / 10`,
`σ_θ = 1 / 10`, `ρ_c = 1 / (2π * (1 / 10))`, and optical field `U = MeasureTheory.gaussian2D`,
all standing SECT geometric, admissibility, integrability, square-integrability, non-vanishing,
and unitary propagation hypotheses hold simultaneously on `Plane2D`. -/
theorem intendedDomain_sect_benchmark :
    let lam : ℝ := 1 / 2; let z : ℝ := 10
    let L_surface : ℝ := 1; let L_detector : ℝ := 1; let ε : ℝ := 1 / 5
    let θ : ℝ := 1 / 10; let σ_θ : ℝ := 1 / 10; let ρ_c : ℝ := 1 / (2 * Real.pi * (1 / 10))
    0 < lam ∧ 0 < z ∧ 0 < θ ∧ 0 < σ_θ ∧ 0 < ρ_c ∧
      IsParaxialRegime L_surface L_detector z ε ∧
      (∀ Δr : Plane2D, ‖Δr‖ ≤ 1 →
        0 ≤ paraxialAxialDistance z Δr - exactAxialDistance z Δr ∧
          paraxialAxialDistance z Δr - exactAxialDistance z Δr ≤ lam / 20) ∧
      IsAdmissibleCoherenceKernel (gaussianCoherenceKernel ρ_c) ρ_c ∧
      Integrable MeasureTheory.gaussian2D ∧ MemLp MeasureTheory.gaussian2D 2 ∧
      MeasureTheory.gaussian2DLp ≠ 0 ∧
      ‖paraxialPropCLM z lam MeasureTheory.gaussian2DLp‖ ^ 2 = Real.pi / 2 := by
  intro lam z L_surface L_detector ε θ σ_θ ρ_c
  have hlam : 0 < lam := by norm_num [lam]
  have hz : 0 < z := by norm_num [z]
  have hθ : 0 < θ := by norm_num [θ]
  have hσ : 0 < σ_θ := by norm_num [σ_θ]
  have hρ : 0 < ρ_c := by dsimp only [ρ_c]; positivity
  have hparax : IsParaxialRegime L_surface L_detector z ε := by
    rw [isParaxialRegime_iff]; norm_num [L_surface, L_detector, z, ε]
  have hpath : ∀ Δr : Plane2D, ‖Δr‖ ≤ 1 →
      0 ≤ paraxialAxialDistance z Δr - exactAxialDistance z Δr ∧
        paraxialAxialDistance z Δr - exactAxialDistance z Δr ≤ lam / 20 := by
    intro Δr hΔr
    have hb := paraxialAxialDistance_sub_exactAxialDistance_bounds hz Δr
    have hpow : ‖Δr‖ ^ 4 ≤ 1 := by
      simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg Δr) hΔr 4
    exact ⟨hb.1, hb.2.trans (by dsimp only [z, lam]; linarith)⟩
  refine ⟨hlam, hz, hθ, hσ, hρ, hparax, hpath,
    isAdmissibleCoherenceKernel_gaussianCoherenceKernel hρ,
    MeasureTheory.integrable_gaussian2D, MeasureTheory.memLp_gaussian2D_two,
    gaussian2DLp_ne_zero, ?_⟩
  rw [norm_paraxialPropCLM_apply, MeasureTheory.norm_sq_gaussian2DLp]

end Papers.arxiv_2505_17754
