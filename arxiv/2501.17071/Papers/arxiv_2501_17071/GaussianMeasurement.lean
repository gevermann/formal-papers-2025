module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Beatriz Dias, Robert Koenig, "On the
   sampling complexity of coherent superpositions", arXiv:2501.17071,
   https://arxiv.org/abs/2501.17071. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_17071.HeterodynePOVM
public import Papers.arxiv_2501_17071.RejectionSampling
public import TauCeti.Analysis.InnerProductSpace.MoorePenrose

import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Gaussian Measurements (Appendix B) and Heterodyne Sampling of Gaussian Superpositions (Corollary
1)

This module formalizes Appendix B (`sec:gauss_measurement`, `main.tex:362-380`) and **Corollary 1**
(`cor:gaussiansuperpositionsampling`, `main.tex:170-180`):

1. **General Gaussian measurement density (Appendix B, Eq. 369 repaired)**: proves that the
   normalized PDF of a Gaussian measurement with squeezing matrix `S` is
   `exp(-(m - d)ᵀ (Γ + S Sᵀ)⁻¹ (m - d)) / ((2π)^N √(det((Γ + S Sᵀ)/2)))`, matching
   `TauCeti.Probability.multivariateGaussianPDFReal d ((Γ + S Sᵀ) / 2) m` and integrating to `1`,
   while the denominator written in `main.tex:369` (missing `2^N`) integrates to `2^N`.
2. **Homodyne squeezing limit (Appendix B, Eq. 374)**: proves unconditionally for every `N : ℕ`
   and every symmetric positive definite `Γ > 0` that
   `lim_{z → 0⁺} (Γ + S(z) S(z)ᵀ)⁻¹ = (X Γ X)^{MP}`, where `X = diag(1, …, 1, 0, …, 0)` in `(q, p)`
   block form and `MP` is the canonical Moore-Penrose pseudoinverse from
   `TauCeti.Analysis.InnerProductSpace.MoorePenrose`.
3. **Homodyne density (Appendix B, Eq. 379 repaired)**: proves `det((X Γ X) / 2) = 0` for `N ≥ 1`
   and formalizes the normalized `N`-dimensional homodyne outcome PDF `𝒩(d_q, Γ_q / 2)`.
4. **Corollary 1 (`cor:gaussiansuperpositionsampling`, `main.tex:170-180`)**: specializes Theorem 1
   to `heterodynePOVM N` on a normalized superposition `|Ψ⟩ = ∑_j c_j |ψ_{Γ_j, d_j}⟩` of `χ`
   `N`-mode pure Gaussian states, achieving success probability `≥ 1 - δ`, exact distribution
   `μ^{het}_Ψ` conditioned on acceptance, and `O(N^3 χ^3 ‖c‖₂^2 log(1/δ))` arithmetic complexity.

## Main definitions

* `Papers.arxiv_2501_17071.squeezingMatrix`: diagonal squeezing matrix `S(z)` in `(q, p)` blocks.
* `Papers.arxiv_2501_17071.homodyneProj`: `q`-quadrature projection `X = [[I, 0], [0, 0]]`.
* `Papers.arxiv_2501_17071.gaussianMeasurementPDF`: normalized PDF of `𝒩(d, (Γ + S Sᵀ) / 2)`.
* `Papers.arxiv_2501_17071.homodyneMeasurementPDF`: normalized `N`-dimensional homodyne PDF
  `𝒩(d_q, Γ₁₁ / 2)`.
* `Papers.arxiv_2501_17071.gaussianSuperpositionTrials`: trial count
  `n = ⌈χ ‖c‖₂^2 log(1/δ)⌉`.

## Main results

* `Papers.arxiv_2501_17071.eq369_integral_eq_two_pow`: discrepancy witness showing the
  unnormalized Eq. (369) expression integrates to `2^N`.
* `Papers.arxiv_2501_17071.homodyne_moorePenrose_eq`: exact identification of `(X Γ X)^{MP}`.
* `Papers.arxiv_2501_17071.homodyne_squeezing_limit_eq_moorePenrose`: Appendix B Eq. (374) limit.
* `Papers.arxiv_2501_17071.eq379_det_eq_zero`: singularity witness `det((X Γ X)/2) = 0` (`N ≥ 1`).
* `Papers.arxiv_2501_17071.corollary_1_gaussian_superposition_sampling`: Corollary 1.
-/

public section

namespace Papers.arxiv_2501_17071

open MeasureTheory ProbabilityTheory Matrix Filter
open scoped InnerProductSpace ENNReal Topology

section AppendixBGaussianMeasurements

variable {N : ℕ}

/-- Symplectic squeezing matrix `S(z) = [[diag(z), 0], [0, diag(z⁻¹)]]` in `(q, p)` block form
(`main.tex:365`). -/
noncomputable def squeezingMatrix (z : Fin N → ℝ) :
    Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ :=
  Matrix.fromBlocks (Matrix.diagonal z) 0 0 (Matrix.diagonal fun i ↦ (z i)⁻¹)

/-- Position-quadrature projection matrix `X = [[I, 0], [0, 0]]` in `(q, p)` block form
(`main.tex:375`). -/
def homodyneProj (N : ℕ) : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ :=
  Matrix.fromBlocks 1 0 0 0

lemma squeezingMatrix_mul_transpose (z : Fin N → ℝ) :
    squeezingMatrix z * (squeezingMatrix z)ᵀ =
      Matrix.fromBlocks (Matrix.diagonal fun i ↦ z i ^ 2) 0 0
        (Matrix.diagonal fun i ↦ (z i ^ 2)⁻¹) := by
  simp only [squeezingMatrix, Matrix.fromBlocks_transpose, Matrix.transpose_zero,
    Matrix.diagonal_transpose, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
    add_zero, zero_add, Matrix.diagonal_mul_diagonal]
  congr 1
  · ext i j; by_cases hij : i = j <;> simp [Matrix.diagonal, hij, sq]
  · ext i j; by_cases hij : i = j <;> simp [Matrix.diagonal, hij, sq]

/-- Normalized Gaussian measurement outcome PDF (`main.tex:369`, repaired with factor `2^N`):
`f(m) = exp(-(m - d)ᵀ (Γ + S Sᵀ)⁻¹ (m - d)) / ((2π)^N √(det((1/2)(Γ + S Sᵀ))))`. -/
noncomputable def gaussianMeasurementPDF (Γ S : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ)
    (d m : PhaseSpace N) : ℝ :=
  Real.exp (-⟪m - d, (Γ + S * Sᵀ)⁻¹.toEuclideanLin (m - d)⟫_ℝ) /
    ((2 * Real.pi) ^ N * Real.sqrt (((1 / 2 : ℝ) • (Γ + S * Sᵀ)).det))

/-- Literal Eq. (369) expression from `main.tex:369` (denominator `π^N √(det((1/2)(Γ + S Sᵀ)))`,
missing a factor `2^N`). -/
noncomputable def eq369UnnormalizedPDF (Γ S : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ)
    (d m : PhaseSpace N) : ℝ :=
  Real.exp (-⟪m - d, (Γ + S * Sᵀ)⁻¹.toEuclideanLin (m - d)⟫_ℝ) /
    (Real.pi ^ N * Real.sqrt (((1 / 2 : ℝ) • (Γ + S * Sᵀ)).det))

lemma gaussianMeasurementPDF_eq_multivariateGaussianPDFReal
    {Γ S : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ} (hpos : (Γ + S * Sᵀ).PosDef)
    (d m : PhaseSpace N) :
    gaussianMeasurementPDF Γ S d m =
      TauCeti.Probability.multivariateGaussianPDFReal d ((1 / 2 : ℝ) • (Γ + S * Sᵀ)) m := by
  have hhalf_pos : ((1 / 2 : ℝ) • (Γ + S * Sᵀ)).PosDef := hpos.smul (by norm_num)
  have hinv : ((1 / 2 : ℝ) • (Γ + S * Sᵀ))⁻¹ = (2 : ℝ) • (Γ + S * Sᵀ)⁻¹ := by
    refine Matrix.inv_eq_left_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    norm_num
    exact Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hpos.det_pos.ne')
  rw [gaussianMeasurementPDF, TauCeti.Probability.multivariateGaussianPDFReal_def]
  dsimp only
  have h2pi_pos : 0 < 2 * Real.pi := mul_pos two_pos Real.pi_pos
  have hdet_pos : 0 < ((1 / 2 : ℝ) • (Γ + S * Sᵀ)).det := hhalf_pos.det_pos
  have hcard : (Fintype.card (Fin N ⊕ Fin N) : ℝ) = 2 * (N : ℝ) := by simp [two_mul]
  have hp1 : (2 * Real.pi) ^ (-(Fintype.card (Fin N ⊕ Fin N) : ℝ) / 2) =
      ((2 * Real.pi) ^ N)⁻¹ := by
    rw [hcard, show -(2 * (N : ℝ)) / 2 = -(N : ℝ) by ring, Real.rpow_neg h2pi_pos.le,
      Real.rpow_natCast]
  have hp2 : ((1 / 2 : ℝ) • (Γ + S * Sᵀ)).det ^ (-(1 : ℝ) / 2) =
      (Real.sqrt (((1 / 2 : ℝ) • (Γ + S * Sᵀ)).det))⁻¹ := by
    rw [show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) by ring, Real.rpow_neg hdet_pos.le,
      ← Real.sqrt_eq_rpow]
  have hexp : -⟪m - d, ((1 / 2 : ℝ) • (Γ + S * Sᵀ))⁻¹.toEuclideanLin (m - d)⟫_ℝ / 2 =
      -⟪m - d, (Γ + S * Sᵀ)⁻¹.toEuclideanLin (m - d)⟫_ℝ := by
    rw [hinv, map_smul, LinearMap.smul_apply, inner_smul_right]
    ring
  rw [hp1, hp2, hexp, div_eq_mul_inv, mul_inv]
  ring

/-- The repaired normalized Gaussian measurement density integrates to `1` over `ℝ^{2N}`. -/
theorem integral_gaussianMeasurementPDF_eq_one
    {Γ S : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ} (hpos : (Γ + S * Sᵀ).PosDef)
    (d : PhaseSpace N) :
    ∫ m : PhaseSpace N, gaussianMeasurementPDF Γ S d m = 1 := by
  have hhalf_pos : ((1 / 2 : ℝ) • (Γ + S * Sᵀ)).PosDef := hpos.smul (by norm_num)
  have hfun : (fun m : PhaseSpace N ↦ gaussianMeasurementPDF Γ S d m) =
      TauCeti.Probability.multivariateGaussianPDFReal d ((1 / 2 : ℝ) • (Γ + S * Sᵀ)) := by
    ext m; exact gaussianMeasurementPDF_eq_multivariateGaussianPDFReal hpos d m
  rw [hfun]
  have hlint : ∫⁻ m : PhaseSpace N,
      ENNReal.ofReal (TauCeti.Probability.multivariateGaussianPDFReal d
        ((1 / 2 : ℝ) • (Γ + S * Sᵀ)) m) = 1 := by
    have hwd := TauCeti.Probability.multivariateGaussian_eq_withDensity hhalf_pos d
    have h1 : (multivariateGaussian d ((1 / 2 : ℝ) • (Γ + S * Sᵀ))) Set.univ = 1 := measure_univ
    rw [hwd, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      TauCeti.Probability.multivariateGaussianPDF_def] at h1
    exact h1
  have hint : Integrable
      (TauCeti.Probability.multivariateGaussianPDFReal d ((1 / 2 : ℝ) • (Γ + S * Sᵀ))) volume := by
    refine ⟨(TauCeti.Probability.measurable_multivariateGaussianPDFReal d _).aestronglyMeasurable,
      ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun m ↦
      TauCeti.Probability.multivariateGaussianPDFReal_nonneg d _ m), hlint]
    exact ENNReal.one_lt_top
  have hof : ENNReal.ofReal
      (∫ m : PhaseSpace N,
        TauCeti.Probability.multivariateGaussianPDFReal d ((1 / 2 : ℝ) • (Γ + S * Sᵀ)) m) =
      ENNReal.ofReal 1 := by
    rw [ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun m ↦ TauCeti.Probability.multivariateGaussianPDFReal_nonneg d _ m),
      hlint, ENNReal.ofReal_one]
  exact (ENNReal.ofReal_eq_ofReal_iff
    (integral_nonneg fun m ↦ TauCeti.Probability.multivariateGaussianPDFReal_nonneg d _ m)
    zero_le_one).mp hof

/-- **Appendix B Eq. (369) normalization discrepancy (`main.tex:369`)**:
the literal denominator `π^N √(det((Γ + S Sᵀ)/2))` written in Eq. (369) misses a factor `2^N`,
so integrating Eq. (369) over `ℝ^{2N}` gives `2^N` (not `1` whenever `N ≥ 1`). -/
theorem eq369_integral_eq_two_pow
    {Γ S : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ} (hpos : (Γ + S * Sᵀ).PosDef)
    (d : PhaseSpace N) :
    ∫ m : PhaseSpace N, eq369UnnormalizedPDF Γ S d m = (2 : ℝ) ^ N := by
  have hrel : (fun m : PhaseSpace N ↦ eq369UnnormalizedPDF Γ S d m) =
      fun m ↦ (2 : ℝ) ^ N * gaussianMeasurementPDF Γ S d m := by
    ext m
    simp only [eq369UnnormalizedPDF, gaussianMeasurementPDF, mul_pow]
    have h2 : (2 : ℝ) ^ N ≠ 0 := (pow_pos two_pos N).ne'
    field_simp [h2]
  rw [hrel, integral_const_mul, integral_gaussianMeasurementPDF_eq_one hpos d, mul_one]

/-- Exact Moore-Penrose pseudoinverse of `X Γ X` for any `Γ > 0` (`main.tex:374`):
`(X Γ X)^{MP} = [[Γ₁₁⁻¹, 0], [0, 0]]`, verified against
`TauCeti.Analysis.InnerProductSpace.MoorePenrose`. -/
theorem homodyne_moorePenrose_eq {Γ : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ} (hΓ : Γ.PosDef) :
    LinearMap.IsMoorePenroseInverse
      (homodyneProj N * Γ * homodyneProj N).toEuclideanLin
      (Matrix.fromBlocks Γ.toBlocks₁₁⁻¹ 0 0 0).toEuclideanLin ∧
    (homodyneProj N * Γ * homodyneProj N).toEuclideanLin.moorePenroseInverse =
      (Matrix.fromBlocks Γ.toBlocks₁₁⁻¹ 0 0 0).toEuclideanLin := by
  have h11_pos : Γ.toBlocks₁₁.PosDef := by
    have : Γ.toBlocks₁₁ = Γ.submatrix Sum.inl Sum.inl := rfl
    rw [this]; exact hΓ.submatrix Sum.inl_injective
  have h11_unit : IsUnit Γ.toBlocks₁₁.det := isUnit_iff_ne_zero.mpr h11_pos.det_pos.ne'
  have hXΓX : homodyneProj N * Γ * homodyneProj N = Matrix.fromBlocks Γ.toBlocks₁₁ 0 0 0 := by
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks Γ]
    simp [homodyneProj, Matrix.fromBlocks_multiply]
  set C : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ := Matrix.fromBlocks Γ.toBlocks₁₁ 0 0 0
  set D : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ := Matrix.fromBlocks Γ.toBlocks₁₁⁻¹ 0 0 0
  have hCD : C * D = Matrix.fromBlocks 1 0 0 0 := by
    simp [C, D, Matrix.fromBlocks_multiply, Matrix.mul_nonsing_inv _ h11_unit]
  have hDC : D * C = Matrix.fromBlocks 1 0 0 0 := by
    simp [C, D, Matrix.fromBlocks_multiply, Matrix.nonsing_inv_mul _ h11_unit]
  have h1 : C * D * C = C := by simp [hCD, C, Matrix.fromBlocks_multiply]
  have h2 : D * C * D = D := by simp [hDC, D, Matrix.fromBlocks_multiply]
  have h3 : (C * D).IsHermitian := by
    rw [hCD]
    change (Matrix.fromBlocks (1 : Matrix (Fin N) (Fin N) ℝ) 0 0 0)ᴴ = _
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    simp [Matrix.fromBlocks_transpose]
  have h4 : (D * C).IsHermitian := by rw [hDC, ← hCD]; exact h3
  have hmp : LinearMap.IsMoorePenroseInverse C.toEuclideanLin D.toEuclideanLin :=
    Matrix.isMoorePenroseInverse_toEuclideanLin_of_penrose h1 h2 h3 h4
  rw [hXΓX]
  exact ⟨hmp, ((LinearMap.isMoorePenroseInverse_iff_eq_moorePenroseInverse C.toEuclideanLin).mp
    hmp).symm⟩

private lemma matrix_continuousAt_inv {n : ℕ} {A₀ : Matrix (Fin n) (Fin n) ℝ} (hA₀ : A₀.det ≠ 0) :
    ContinuousAt (Inv.inv : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) A₀ := by
  have hdet : Continuous (Matrix.det : Matrix (Fin n) (Fin n) ℝ → ℝ) :=
    continuous_id.matrix_det
  have hadj : Continuous (Matrix.adjugate : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) :=
    continuous_pi fun i ↦ continuous_pi fun j ↦ by
      simp only [Matrix.adjugate_apply]
      refine Continuous.matrix_det (continuous_pi fun r ↦ continuous_pi fun c ↦ ?_)
      by_cases hr : r = j
      · subst hr; simp only [Matrix.updateRow_self]; exact continuous_const
      · simp only [Matrix.updateRow_ne hr]
        exact (continuous_apply c).comp (continuous_apply r)
  have hfn : (Inv.inv : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) =
      fun A ↦ A.det⁻¹ • A.adjugate := by
    ext A i j
    simp [Matrix.inv_def, Ring.inverse_eq_inv']
  rw [hfn]
  exact (hdet.continuousAt.inv₀ hA₀).smul hadj.continuousAt

/-- **Appendix B Eq. (374) (`main.tex:374`)**:
for every `N : ℕ` and every symmetric positive definite `Γ > 0`, as `z → 0⁺` in `(0, ∞)^N`,
`(Γ + S(z) S(z)ᵀ)⁻¹ → (X Γ X)^{MP} = [[Γ₁₁⁻¹, 0], [0, 0]]`. -/
theorem homodyne_squeezing_limit_eq_moorePenrose {Γ : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ}
    (hΓ : Γ.PosDef) :
    Tendsto (fun z : Fin N → ℝ ↦ (Γ + squeezingMatrix z * (squeezingMatrix z)ᵀ)⁻¹)
      (𝓝[Set.pi Set.univ fun _ : Fin N ↦ Set.Ioi (0 : ℝ)] 0)
      (𝓝 (Matrix.fromBlocks Γ.toBlocks₁₁⁻¹ 0 0 0)) := by
  set F := 𝓝[Set.pi Set.univ fun _ : Fin N ↦ Set.Ioi (0 : ℝ)] (0 : Fin N → ℝ)
  set A₀ := Γ.toBlocks₁₁
  set B₀ := Γ.toBlocks₁₂
  set C₀ := Γ.toBlocks₂₁
  set D₀ := Γ.toBlocks₂₂
  have hA₀_pos : A₀.PosDef := by
    have : A₀ = Γ.submatrix Sum.inl Sum.inl := rfl
    rw [this]; exact hΓ.submatrix Sum.inl_injective
  have hD₀_pos : D₀.PosDef := by
    have : D₀ = Γ.submatrix Sum.inr Sum.inr := rfl
    rw [this]; exact hΓ.submatrix Sum.inr_injective
  -- Let `E z = diag(z_i^2)` so `E z → 0` as `z → 0⁺`.
  let E : (Fin N → ℝ) → Matrix (Fin N) (Fin N) ℝ := fun z ↦ Matrix.diagonal fun i ↦ z i ^ 2
  have hE_lim : Tendsto E F (𝓝 0) :=
    tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ by
      by_cases hij : i = j
      · subst hij
        have hcoord : Tendsto (fun z : Fin N → ℝ ↦ z i) F (𝓝 0) :=
          (continuous_apply i).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        simpa [E, Matrix.diagonal] using hcoord.pow 2
      · simp [E, Matrix.diagonal, hij]
  -- Define `M z = (1 + E z * D₀)⁻¹ * E z` (which equals `(D₀ + diag(z⁻²))⁻¹` for `z > 0`!).
  let M : (Fin N → ℝ) → Matrix (Fin N) (Fin N) ℝ := fun z ↦ (1 + E z * D₀)⁻¹ * E z
  have h1ED_lim : Tendsto (fun z ↦ 1 + E z * D₀) F (𝓝 1) := by
    have := (tendsto_const_nhds (x := (1 : Matrix (Fin N) (Fin N) ℝ))).add
      (hE_lim.mul (tendsto_const_nhds (x := D₀)))
    simpa using this
  have hinv_cont_1 : ContinuousAt (Inv.inv : Matrix (Fin N) (Fin N) ℝ → _) 1 :=
    matrix_continuousAt_inv (by simp)
  have hM_lim : Tendsto M F (𝓝 0) := by
    have h1 : Tendsto (fun z ↦ (1 + E z * D₀)⁻¹) F (𝓝 1) := by
      have h1inv : (1 : Matrix (Fin N) (Fin N) ℝ)⁻¹ = 1 :=
        Matrix.inv_eq_left_inv (Matrix.one_mul 1)
      simpa only [Function.comp_def, h1inv] using hinv_cont_1.tendsto.comp h1ED_lim
    have h2 := h1.mul hE_lim
    simpa [M] using h2
  -- Define Schur complement `S z = (A₀ + E z) - B₀ * M z * C₀`, converging to `A₀`!
  let S : (Fin N → ℝ) → Matrix (Fin N) (Fin N) ℝ := fun z ↦ (A₀ + E z) - B₀ * M z * C₀
  have hS_lim : Tendsto S F (𝓝 A₀) := by
    have h1 : Tendsto (fun z ↦ A₀ + E z) F (𝓝 A₀) := by
      simpa using (tendsto_const_nhds (x := A₀)).add hE_lim
    have h2 : Tendsto (fun z ↦ B₀ * M z * C₀) F (𝓝 0) := by
      simpa using ((tendsto_const_nhds (x := B₀)).mul hM_lim).mul
        (tendsto_const_nhds (x := C₀))
    simpa [S] using h1.sub h2
  have hinv_cont_A₀ : ContinuousAt (Inv.inv : Matrix (Fin N) (Fin N) ℝ → _) A₀ :=
    matrix_continuousAt_inv hA₀_pos.det_pos.ne'
  have hSinv_lim : Tendsto (fun z ↦ (S z)⁻¹) F (𝓝 A₀⁻¹) :=
    hinv_cont_A₀.tendsto.comp hS_lim
  -- Build the explicit Schur inverse block matrix `InvBlock z` and show its limit is
  -- `[[A₀⁻¹,0],[0,0]]`!
  let InvBlock : (Fin N → ℝ) → Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ := fun z ↦
    Matrix.fromBlocks (S z)⁻¹ (-(S z)⁻¹ * B₀ * M z) (-M z * C₀ * (S z)⁻¹)
      (M z + M z * C₀ * (S z)⁻¹ * B₀ * M z)
  have hInvBlock_lim : Tendsto InvBlock F (𝓝 (Matrix.fromBlocks A₀⁻¹ 0 0 0)) := by
    have h12 : Tendsto (fun z ↦ -(S z)⁻¹ * B₀ * M z) F (𝓝 0) := by
      simpa using ((hSinv_lim.neg).mul tendsto_const_nhds).mul hM_lim
    have h21 : Tendsto (fun z ↦ -M z * C₀ * (S z)⁻¹) F (𝓝 0) := by
      simpa using ((hM_lim.neg).mul tendsto_const_nhds).mul hSinv_lim
    have h22 : Tendsto (fun z ↦ M z + M z * C₀ * (S z)⁻¹ * B₀ * M z) F (𝓝 0) := by
      have hterm : Tendsto (fun z ↦ M z * C₀ * (S z)⁻¹ * B₀ * M z) F (𝓝 0) := by
        simpa using
          (((hM_lim.mul (tendsto_const_nhds (x := C₀))).mul hSinv_lim).mul
            (tendsto_const_nhds (x := B₀))).mul hM_lim
      simpa using hM_lim.add hterm
    refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
    cases i with
    | inl i =>
      cases j with
      | inl j =>
        simpa [InvBlock, Matrix.fromBlocks] using
          (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hSinv_lim i) j)
      | inr j =>
        simpa [InvBlock, Matrix.fromBlocks] using (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp h12 i) j)
    | inr i =>
      cases j with
      | inl j =>
        simpa [InvBlock, Matrix.fromBlocks] using (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp h21 i) j)
      | inr j =>
        simpa [InvBlock, Matrix.fromBlocks] using (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp h22 i) j)
  -- Finally show `(Γ + S(z) S(z)ᵀ)⁻¹ = InvBlock z` eventually on `F` (in fact for ALL `z > 0`)!
  have hev_eq : ∀ᶠ z in F, (Γ + squeezingMatrix z * (squeezingMatrix z)ᵀ)⁻¹ = InvBlock z := by
    -- `z > 0` holds everywhere on the within-set, and `1 + E z * D₀` & `S z` are invertible near
    -- `0`!
    have hmem : ∀ᶠ z in F, z ∈ Set.pi Set.univ fun _ : Fin N ↦ Set.Ioi (0 : ℝ) :=
      self_mem_nhdsWithin
    have hS_unit : ∀ᶠ z in F, IsUnit (S z).det := by
      have hdet_lim : Tendsto (fun z ↦ (S z).det) F (𝓝 A₀.det) :=
        ((continuous_id : Continuous (fun X : Matrix (Fin N) (Fin N) ℝ ↦ X)).matrix_det
          ).continuousAt.tendsto.comp hS_lim
      exact (hdet_lim.eventually (isOpen_ne.mem_nhds hA₀_pos.det_pos.ne')).mono
        fun _ h ↦ isUnit_iff_ne_zero.mpr h
    filter_upwards [hmem, hS_unit] with z hz hSu
    have hz_pos : ∀ i, 0 < z i := fun i ↦ hz i (Set.mem_univ i)
    -- Show `D z := D₀ + diag(z⁻²)` is invertible with inverse `M z`!
    set Einv : Matrix (Fin N) (Fin N) ℝ := Matrix.diagonal fun i ↦ (z i ^ 2)⁻¹
    have hE_Einv : E z * Einv = 1 := by
      ext i j; by_cases hij : i = j
      · subst hij; simp [E, Einv, mul_inv_cancel₀ (sq_pos_of_pos (hz_pos i)).ne']
      · simp [E, Einv, hij]
    have hEinv_E : Einv * E z = 1 := by
      ext i j; by_cases hij : i = j
      · subst hij; simp [E, Einv, inv_mul_cancel₀ (sq_pos_of_pos (hz_pos i)).ne']
      · simp [E, Einv, hij]
    have hDz_pos : (D₀ + Einv).PosDef := by
      refine hD₀_pos.add ?_
      rw [Matrix.posDef_diagonal_iff]
      intro i; exact inv_pos.mpr (sq_pos_of_pos (hz_pos i))
    have h1ED_eq : 1 + E z * D₀ = E z * (D₀ + Einv) := by
      rw [Matrix.mul_add, hE_Einv, add_comm]
    have h1ED_unit : IsUnit (1 + E z * D₀).det := by
      rw [h1ED_eq, Matrix.det_mul]
      have hE_det : IsUnit (E z).det := by
        rw [Matrix.det_diagonal, isUnit_iff_ne_zero]
        exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ (sq_pos_of_pos (hz_pos i)).ne'
      exact hE_det.mul (isUnit_iff_ne_zero.mpr hDz_pos.det_pos.ne')
    have hM_mul_D : M z * (D₀ + Einv) = 1 := by
      have h1 : (1 + E z * D₀)⁻¹ * (1 + E z * D₀) = 1 := Matrix.nonsing_inv_mul _ h1ED_unit
      calc M z * (D₀ + Einv)
          = (1 + E z * D₀)⁻¹ * (E z * (D₀ + Einv)) := by simp [M, Matrix.mul_assoc]
        _ = (1 + E z * D₀)⁻¹ * (1 + E z * D₀) := by rw [← h1ED_eq]
        _ = 1 := h1
    -- Verify directly that `InvBlock z * (Γ + S(z) S(z)ᵀ) = 1`!
    have hblock : Γ + squeezingMatrix z * (squeezingMatrix z)ᵀ =
        Matrix.fromBlocks (A₀ + E z) B₀ C₀ (D₀ + Einv) := by
      conv_lhs => rw [← Matrix.fromBlocks_toBlocks Γ, squeezingMatrix_mul_transpose]
      rw [Matrix.fromBlocks_add]
      simp [A₀, B₀, C₀, D₀, E, Einv]
    have hSinv_S : (S z)⁻¹ * S z = 1 := Matrix.nonsing_inv_mul _ hSu
    have hprod : InvBlock z * (Γ + squeezingMatrix z * (squeezingMatrix z)ᵀ) = 1 := by
      rw [hblock]
      simp only [InvBlock, Matrix.fromBlocks_multiply]
      have h1 : (1 : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ) = Matrix.fromBlocks 1 0 0 1 := by
        simp
      rw [h1]
      congr 1
      · calc (S z)⁻¹ * (A₀ + E z) + -(S z)⁻¹ * B₀ * M z * C₀
            = (S z)⁻¹ * ((A₀ + E z) - B₀ * M z * C₀) := by
                simp only [sub_eq_add_neg, Matrix.mul_add, Matrix.mul_neg, Matrix.neg_mul,
                  Matrix.mul_assoc]
          _ = 1 := hSinv_S
      · calc (S z)⁻¹ * B₀ + -(S z)⁻¹ * B₀ * M z * (D₀ + Einv)
            = (S z)⁻¹ * B₀ - (S z)⁻¹ * B₀ * (M z * (D₀ + Einv)) := by
                simp [Matrix.mul_assoc, sub_eq_add_neg]
          _ = 0 := by rw [hM_mul_D, Matrix.mul_one, sub_self]
      · calc -M z * C₀ * (S z)⁻¹ * (A₀ + E z) + (M z + M z * C₀ * (S z)⁻¹ * B₀ * M z) * C₀
            = M z * C₀ - M z * C₀ * ((S z)⁻¹ * ((A₀ + E z) - B₀ * M z * C₀)) := by
                simp only [sub_eq_add_neg, Matrix.mul_add, Matrix.add_mul, Matrix.neg_mul,
                  Matrix.mul_neg, Matrix.mul_assoc, neg_add, neg_neg]
                abel
          _ = 0 := by rw [hSinv_S, Matrix.mul_one, sub_self]
      · calc -M z * C₀ * (S z)⁻¹ * B₀ + (M z + M z * C₀ * (S z)⁻¹ * B₀ * M z) * (D₀ + Einv)
            = -(M z * C₀ * (S z)⁻¹ * B₀) + M z * (D₀ + Einv) +
                M z * C₀ * (S z)⁻¹ * B₀ * (M z * (D₀ + Einv)) := by
                simp only [Matrix.add_mul, Matrix.neg_mul, Matrix.mul_assoc]
                abel
          _ = 1 := by rw [hM_mul_D, Matrix.mul_one]; abel
    exact Matrix.inv_eq_left_inv hprod
  exact hInvBlock_lim.congr' (hev_eq.mono fun _ h ↦ h.symm)

/-- **Appendix B Eq. (379) singularity witness (`main.tex:379`)**:
for `N ≥ 1`, `X Γ X` has rank at most `N < 2N`, so `det((1 / 2) • (X Γ X)) = 0`. -/
theorem eq379_det_eq_zero {N : ℕ} (hN : 0 < N) (Γ : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ) :
    ((1 / 2 : ℝ) • (homodyneProj N * Γ * homodyneProj N)).det = 0 := by
  have hXΓX : homodyneProj N * Γ * homodyneProj N = Matrix.fromBlocks Γ.toBlocks₁₁ 0 0 0 := by
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks Γ]
    simp [homodyneProj, Matrix.fromBlocks_multiply]
  have hsmul :
      (1 / 2 : ℝ) • (Matrix.fromBlocks Γ.toBlocks₁₁ 0 0 0 :
        Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ) =
      Matrix.fromBlocks ((1 / 2 : ℝ) • Γ.toBlocks₁₁) 0 0 0 := by
    ext (i | i) (j | j) <;> simp [Matrix.fromBlocks]
  rw [hXΓX, hsmul, Matrix.det_fromBlocks_zero₁₂]
  have h0 : (0 : Matrix (Fin N) (Fin N) ℝ).det = 0 :=
    @Matrix.det_zero (Fin N) _ _ ℝ _ ⟨⟨0, hN⟩⟩
  rw [h0, mul_zero]

/-- Repaired normalized `N`-dimensional homodyne outcome PDF on `q ∈ ℝ^N` (`main.tex:379`):
`f_hom(x) = exp(-(x - d_q)ᵀ Γ₁₁⁻¹ (x - d_q)) / (π^{N/2} √(det Γ₁₁)) = 𝒩(d_q, (1/2) Γ₁₁)`. -/
noncomputable def homodyneMeasurementPDF (Γ : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ)
    (d : PhaseSpace N) (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  let d_q : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 fun i ↦ d.ofLp (Sum.inl i)
  Real.exp (-⟪x - d_q, Γ.toBlocks₁₁⁻¹.toEuclideanLin (x - d_q)⟫_ℝ) /
    (Real.pi ^ ((N : ℝ) / 2) * Real.sqrt Γ.toBlocks₁₁.det)

theorem homodyneMeasurementPDF_eq_multivariateGaussianPDFReal
    {Γ : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ} (hΓ : Γ.PosDef)
    (d : PhaseSpace N) (x : EuclideanSpace ℝ (Fin N)) :
    let d_q : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 fun i ↦ d.ofLp (Sum.inl i)
    homodyneMeasurementPDF Γ d x =
      TauCeti.Probability.multivariateGaussianPDFReal d_q ((1 / 2 : ℝ) • Γ.toBlocks₁₁) x := by
  intro d_q
  have h11_pos : Γ.toBlocks₁₁.PosDef := by
    have : Γ.toBlocks₁₁ = Γ.submatrix Sum.inl Sum.inl := rfl
    rw [this]; exact hΓ.submatrix Sum.inl_injective
  have hinv : ((1 / 2 : ℝ) • Γ.toBlocks₁₁)⁻¹ = (2 : ℝ) • Γ.toBlocks₁₁⁻¹ := by
    refine Matrix.inv_eq_left_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    norm_num
    exact Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h11_pos.det_pos.ne')
  have hdet : ((1 / 2 : ℝ) • Γ.toBlocks₁₁).det = (2 : ℝ) ^ (-(N : ℤ)) * Γ.toBlocks₁₁.det := by
    rw [Matrix.det_smul, Fintype.card_fin]
    simp [one_div, inv_pow, _root_.zpow_neg, zpow_natCast]
  rw [homodyneMeasurementPDF, TauCeti.Probability.multivariateGaussianPDFReal_def]
  dsimp only
  have h2pow_pos : 0 < (2 : ℝ) ^ (-(N : ℤ)) := zpow_pos two_pos _
  have hdet11_pos : 0 < Γ.toBlocks₁₁.det := h11_pos.det_pos
  have hexp : -⟪x - d_q, ((1 / 2 : ℝ) • Γ.toBlocks₁₁)⁻¹.toEuclideanLin (x - d_q)⟫_ℝ / 2 =
      -⟪x - d_q, Γ.toBlocks₁₁⁻¹.toEuclideanLin (x - d_q)⟫_ℝ := by
    rw [hinv, map_smul, LinearMap.smul_apply, inner_smul_right]; ring
  rw [hexp, hdet, Fintype.card_fin]
  have hpref : (2 * Real.pi) ^ (-(N : ℝ) / 2) *
      ((2 : ℝ) ^ (-(N : ℤ)) * Γ.toBlocks₁₁.det) ^ (-(1 : ℝ) / 2) =
      (Real.pi ^ ((N : ℝ) / 2) * Real.sqrt Γ.toBlocks₁₁.det)⁻¹ := by
    rw [Real.mul_rpow two_pos.le Real.pi_pos.le, Real.mul_rpow h2pow_pos.le hdet11_pos.le]
    have h2cancel : (2 : ℝ) ^ (-(N : ℝ) / 2) * ((2 : ℝ) ^ (-(N : ℤ))) ^ (-(1 : ℝ) / 2) = 1 := by
      rw [← Real.rpow_intCast, ← Real.rpow_mul two_pos.le, ← Real.rpow_add two_pos]
      push_cast
      ring_nf
      simp
    have hp1 : Real.pi ^ (-(N : ℝ) / 2) = (Real.pi ^ ((N : ℝ) / 2))⁻¹ := by
      rw [show -(N : ℝ) / 2 = -((N : ℝ) / 2) by ring, Real.rpow_neg Real.pi_pos.le]
    have hp2 : Γ.toBlocks₁₁.det ^ (-(1 : ℝ) / 2) = (Real.sqrt Γ.toBlocks₁₁.det)⁻¹ := by
      rw [show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) by ring, Real.rpow_neg hdet11_pos.le,
        ← Real.sqrt_eq_rpow]
    calc (2 : ℝ) ^ (-(N : ℝ) / 2) * Real.pi ^ (-(N : ℝ) / 2) *
          (((2 : ℝ) ^ (-(N : ℤ))) ^ (-(1 : ℝ) / 2) * Γ.toBlocks₁₁.det ^ (-(1 : ℝ) / 2))
        = ((2 : ℝ) ^ (-(N : ℝ) / 2) * ((2 : ℝ) ^ (-(N : ℤ))) ^ (-(1 : ℝ) / 2)) *
            (Real.pi ^ (-(N : ℝ) / 2) * Γ.toBlocks₁₁.det ^ (-(1 : ℝ) / 2)) := by ring
      _ = (Real.pi ^ ((N : ℝ) / 2))⁻¹ * (Real.sqrt Γ.toBlocks₁₁.det)⁻¹ := by
            rw [h2cancel, one_mul, hp1, hp2]
      _ = (Real.pi ^ ((N : ℝ) / 2) * Real.sqrt Γ.toBlocks₁₁.det)⁻¹ := (mul_inv _ _).symm
  rw [hpref, div_eq_mul_inv, mul_comm]

theorem integral_homodyneMeasurementPDF_eq_one
    {Γ : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ} (hΓ : Γ.PosDef) (d : PhaseSpace N) :
    ∫ x : EuclideanSpace ℝ (Fin N), homodyneMeasurementPDF Γ d x = 1 := by
  set d_q : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 fun i ↦ d.ofLp (Sum.inl i)
  have h11_pos : Γ.toBlocks₁₁.PosDef := by
    have : Γ.toBlocks₁₁ = Γ.submatrix Sum.inl Sum.inl := rfl
    rw [this]; exact hΓ.submatrix Sum.inl_injective
  have hhalf_pos : ((1 / 2 : ℝ) • Γ.toBlocks₁₁).PosDef := h11_pos.smul (by norm_num)
  have hfun : (fun x ↦ homodyneMeasurementPDF Γ d x) =
      TauCeti.Probability.multivariateGaussianPDFReal d_q ((1 / 2 : ℝ) • Γ.toBlocks₁₁) := by
    ext x; exact homodyneMeasurementPDF_eq_multivariateGaussianPDFReal hΓ d x
  rw [hfun]
  have hlint : ∫⁻ x : EuclideanSpace ℝ (Fin N),
      ENNReal.ofReal (TauCeti.Probability.multivariateGaussianPDFReal d_q
        ((1 / 2 : ℝ) • Γ.toBlocks₁₁) x) = 1 := by
    have hwd := TauCeti.Probability.multivariateGaussian_eq_withDensity hhalf_pos d_q
    have h1 : (multivariateGaussian d_q ((1 / 2 : ℝ) • Γ.toBlocks₁₁)) Set.univ = 1 := measure_univ
    rw [hwd, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      TauCeti.Probability.multivariateGaussianPDF_def] at h1
    exact h1
  have hint : Integrable
      (TauCeti.Probability.multivariateGaussianPDFReal d_q ((1 / 2 : ℝ) • Γ.toBlocks₁₁)) volume :=
    by
    refine ⟨(TauCeti.Probability.measurable_multivariateGaussianPDFReal d_q _).aestronglyMeasurable,
      ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x ↦
      TauCeti.Probability.multivariateGaussianPDFReal_nonneg d_q _ x), hlint]
    exact ENNReal.one_lt_top
  have hof : ENNReal.ofReal
      (∫ x : EuclideanSpace ℝ (Fin N),
        TauCeti.Probability.multivariateGaussianPDFReal d_q ((1 / 2 : ℝ) • Γ.toBlocks₁₁) x) =
      ENNReal.ofReal 1 := by
    rw [ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun x ↦ TauCeti.Probability.multivariateGaussianPDFReal_nonneg d_q _ x),
      hlint, ENNReal.ofReal_one]
  exact (ENNReal.ofReal_eq_ofReal_iff
    (integral_nonneg fun x ↦ TauCeti.Probability.multivariateGaussianPDFReal_nonneg d_q _ x)
    zero_le_one).mp hof

end AppendixBGaussianMeasurements

section Corollary1

/-- Number of i.i.d. rejection trials `n = ⌈χ ‖c‖₂^2 log(1/δ)⌉` used in Corollary 1
(`cor:gaussiansuperpositionsampling`, `main.tex:170-180`). -/
noncomputable def gaussianSuperpositionTrials (χ : ℕ) (c : Fin χ → ℂ) (δ : ℝ) : ℕ :=
  Nat.ceil ((χ : ℝ) * coeffNormSq c * Real.log (1 / δ))

lemma gaussianSuperpositionTrials_pos {χ : ℕ} {c : Fin χ → ℂ} {δ : ℝ}
    (hc : c ≠ 0) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    0 < gaussianSuperpositionTrials χ c δ := by
  have hχ_pos : 0 < χ := by
    by_contra h0
    have hχ0 : χ = 0 := Nat.eq_zero_of_not_pos h0
    subst hχ0
    exact hc (Subsingleton.elim _ _)
  have hc_pos : 0 < coeffNormSq c := coeffNormSq_pos_of_ne_zero hc
  have hlog : 0 < Real.log (1 / δ) := Real.log_pos ((one_lt_div hδ0).mpr hδ1)
  have hprod : 0 < (χ : ℝ) * coeffNormSq c * Real.log (1 / δ) := by positivity
  exact Nat.ceil_pos.mpr hprod

lemma exp_neg_gaussianSuperpositionTrials_le {χ : ℕ} {c : Fin χ → ℂ} {δ : ℝ}
    (hc : c ≠ 0) (hδ0 : 0 < δ) :
    Real.exp (-(gaussianSuperpositionTrials χ c δ : ℝ) / ((χ : ℝ) * coeffNormSq c)) ≤ δ := by
  have hχ_pos : 0 < χ := by
    by_contra h0
    have hχ0 : χ = 0 := Nat.eq_zero_of_not_pos h0
    subst hχ0
    exact hc (Subsingleton.elim _ _)
  have hK_pos : 0 < (χ : ℝ) * coeffNormSq c :=
    mul_pos (Nat.cast_pos.mpr hχ_pos) (coeffNormSq_pos_of_ne_zero hc)
  have hceil : (χ : ℝ) * coeffNormSq c * Real.log (1 / δ) ≤
      (gaussianSuperpositionTrials χ c δ : ℝ) := Nat.le_ceil _
  have hdiv : Real.log (1 / δ) ≤
      (gaussianSuperpositionTrials χ c δ : ℝ) / ((χ : ℝ) * coeffNormSq c) :=
    (le_div_iff₀ hK_pos).mpr (by linarith)
  have hneg : -(gaussianSuperpositionTrials χ c δ : ℝ) / ((χ : ℝ) * coeffNormSq c) ≤
      Real.log δ := by
    have hlog_inv : Real.log (1 / δ) = -Real.log δ := by simp [Real.log_inv]
    rw [hlog_inv] at hdiv
    rw [neg_div]
    linarith
  calc Real.exp (-(gaussianSuperpositionTrials χ c δ : ℝ) / ((χ : ℝ) * coeffNormSq c))
      ≤ Real.exp (Real.log δ) := Real.exp_le_exp.mpr hneg
    _ = δ := Real.exp_log hδ0

/-- Asymptotic upper bound `n * (N^3 χ^2) ≤ (1 + 1 / log 2) * N^3 * χ^3 * ‖c‖₂^2 * log(1/δ)` for
all `0 < δ ≤ 1/2` whenever `1 ≤ χ ‖c‖₂^2`. -/
lemma gaussianSuperpositionTrials_runtime_le {N χ : ℕ} {c : Fin χ → ℂ} {δ : ℝ}
    (hK1 : 1 ≤ (χ : ℝ) * coeffNormSq c) (hδ0 : 0 < δ) (hδ_half : δ ≤ 1 / 2) :
    ((gaussianSuperpositionTrials χ c δ * (N ^ 3 * χ ^ 2) : ℕ) : ℝ) ≤
      (1 + 1 / Real.log 2) * (N : ℝ) ^ 3 * (χ : ℝ) ^ 3 * coeffNormSq c * Real.log (1 / δ) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog_ge : Real.log 2 ≤ Real.log (1 / δ) := by
    refine Real.log_le_log two_pos ?_
    rw [le_div_iff₀ hδ0]
    linarith
  set A : ℝ := (χ : ℝ) * coeffNormSq c * Real.log (1 / δ)
  have hA_ge : Real.log 2 ≤ A := by
    calc Real.log 2 = 1 * Real.log 2 := (one_mul _).symm
      _ ≤ ((χ : ℝ) * coeffNormSq c) * Real.log (1 / δ) :=
          mul_le_mul hK1 hlog_ge hlog2_pos.le (le_trans zero_le_one hK1)
  have hA_nn : 0 ≤ A := le_trans hlog2_pos.le hA_ge
  have hceil_lt : (gaussianSuperpositionTrials χ c δ : ℝ) ≤ A + 1 :=
    (Nat.ceil_lt_add_one hA_nn).le
  have h1_le : (1 : ℝ) ≤ (1 / Real.log 2) * A := by
    rw [one_div, inv_mul_eq_div, one_le_div hlog2_pos]
    exact hA_ge
  have hn_le : (gaussianSuperpositionTrials χ c δ : ℝ) ≤ (1 + 1 / Real.log 2) * A := by
    linarith
  push_cast
  have hNχ_nn : 0 ≤ (N : ℝ) ^ 3 * (χ : ℝ) ^ 2 := by positivity
  calc (gaussianSuperpositionTrials χ c δ : ℝ) * ((N : ℝ) ^ 3 * (χ : ℝ) ^ 2)
      ≤ ((1 + 1 / Real.log 2) * A) * ((N : ℝ) ^ 3 * (χ : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_right hn_le hNχ_nn
    _ = (1 + 1 / Real.log 2) * (N : ℝ) ^ 3 * (χ : ℝ) ^ 3 * coeffNormSq c * Real.log (1 / δ) := by
        simp only [A]; ring

/-- **Corollary 1** (`cor:gaussiansuperpositionsampling`, `main.tex:170-180`):
For a normalized superposition `|Ψ⟩ = ∑_{j=0}^{χ-1} c_j |ψ_{Γ_j, d_j}⟩ ∈ L²(ℝ^N)` of `χ` pure
`N`-mode Gaussian states and failure tolerance `δ ∈ (0, 1)`, running the rejection-sampling
algorithm of Theorem 1 on the heterodyne POVM `M^{het}` for `n = ⌈χ ‖c‖₂^2 log(1/δ)⌉` trials:
1. uses component Gaussian distributions `μ^{het}_{ψ_j} = 𝒩(d_j, (Γ_j + I)/2)`,
2. fails (`none`) with probability at most `δ` (succeeds with probability at least `1 - δ`),
3. conditioned on succeeding (`isSome`), produces a sample distributed **exactly** according to
   `μ^{het}_Ψ`, and
4. for `0 < δ ≤ 1/2`, has total arithmetic runtime `O(N^3 χ^3 ‖c‖₂^2 log(1/δ))` with explicit
   constant `1 + 1 / log 2`. -/
theorem corollary_1_gaussian_superposition_sampling {N χ : ℕ}
    (c : Fin χ → ℂ) (Γ : Fin χ → PureGaussianCovariance N) (d : Fin χ → PhaseSpace N)
    (hΨ : ‖∑ j : Fin χ, c j • gaussianPureState (Γ j) (d j)‖ = 1)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let ψ : Fin χ → BosonicSpace N := fun j ↦ gaussianPureState (Γ j) (d j)
    let Ψ : BosonicSpace N := ∑ j : Fin χ, c j • ψ j
    let n : ℕ := gaussianSuperpositionTrials χ c δ
    let hψ : ∀ j, ‖ψ j‖ = 1 := fun j ↦ norm_gaussianPureState (Γ j) (d j)
    let P := superpositionAlgorithmMeasure (heterodynePOVM N) hψ hΨ n
    (∀ j : Fin χ, (heterodynePOVM N).toPOVM.outcomeMeasure (ψ j) =
        multivariateGaussian (d j) ((1 / 2 : ℝ) • ((Γ j).mat + 1))) ∧
      P {ω | superpositionAlgorithmOutput ω = none} ≤ ENNReal.ofReal δ ∧
      (∀ A : Set (PhaseSpace N), MeasurableSet A →
        P[{ω | ∃ x ∈ A, superpositionAlgorithmOutput ω = some x} |
          {ω | (superpositionAlgorithmOutput ω).isSome}] =
        (heterodynePOVM N).toPOVM.outcomeMeasure Ψ A) ∧
      (δ ≤ 1 / 2 →
        ((n * (N ^ 3 * χ ^ 2) : ℕ) : ℝ) ≤
          (1 + 1 / Real.log 2) * (N : ℝ) ^ 3 * (χ : ℝ) ^ 3 * coeffNormSq c * Real.log (1 / δ)) := by
  intro ψ Ψ n hψ P
  have hc : c ≠ 0 := coeff_ne_zero_of_norm_superposition_eq_one hΨ
  have hn_pos : 0 < n := gaussianSuperpositionTrials_pos hc hδ0 hδ1
  obtain ⟨hfail, hcond, _⟩ := theorem_1_superposition_sampling (heterodynePOVM N) hψ hΨ n
  refine ⟨fun j ↦ heterodynePOVM_outcomeMeasure_gaussianPureState (Γ j) (d j), ?_, ?_, ?_⟩
  · exact hfail.trans (ENNReal.ofReal_le_ofReal (exp_neg_gaussianSuperpositionTrials_le hc hδ0))
  · exact hcond hn_pos
  · intro hδ_half
    exact gaussianSuperpositionTrials_runtime_le (one_le_chi_mul_coeffNormSq hψ hΨ) hδ0 hδ_half

end Corollary1

end Papers.arxiv_2501_17071
