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

public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2505_17754.Defs

import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.Probability.Density

/-!
# Convergence, Energy Conservation, and Operational Properties of SECT Operators

This module formalizes Section 4 (`\label{sec:mathematical_properties}`) of `arXiv:2505.17754v1`
(`PCT_12.tex`):

1. **Coherence cells & ensemble convergence** (`PCT_12.tex`, Section 4.1, Theorem 4.1,
   `\label{thm:convergence}`): `1 / e` coherence cells (`coherenceCell`), disk geometry and area
   `π ρ_c²` (`coherenceCellArea`), cell count `A / (π ρ_c²)` (`coherenceCellCount`), single-sample
   and ensemble propagated detector intensities (`propagatedRealizationIntensity`,
   `ensembleDetectorIntensity`, `empiricalPropagatedIntensity`), constructive Gaussian
   coherence-cell random incident-field ensemble (`ensembleSpectralMeasure`,
   `gaussianCellIncidentField`), exact finite-`ρ_c` identity between ensemble detector
   expectation and SECT propagated mutual coherence
   (`ensembleDetectorIntensity_gaussianCellIncidentField_eq_sect`), `ρ_c → 0⁺` and `N_c → ∞`
   convergence of both SECT and stochastic ensemble intensities to `incoherentEnsembleIntensity`
   (`tendsto_propagatedMutualCoherence_cellCount_atTop`,
   `tendsto_ensembleDetectorIntensity_cellCount_atTop`), `L²`/`L¹` operator convergence, and
   `N_realizations → ∞` mean-square Law of Large Numbers for propagated optical realizations
   (`tendsto_empiricalPropagatedIntensity_mse_zero`, instantiated without callbacks on
   `iidEnsembleMeasure` and `iidGaussianCellEnsemble` via
   `tendsto_iidGaussianCellEnsemble_mse_zero`).
2. **Energy conservation & contraction** (`PCT_12.tex`, Section 4.2, Proposition 4.2,
   `\label{prop:energy}`): `L²` energy conservation for `paraxialPropCLM` and `paraxialPropOp`,
   total-energy conservation across coherent Fourier modes (`modulatedMode`) and surface diagonal
   mutual coherence (`∫ ξ, g ξ = 1`), and field-level `L²` contraction under `∫ ‖k_S‖ ≤ 1`.
3. **Operational properties** (`PCT_12.tex`, Section 4.3, Lemma 4.3, `\label{lem:properties}`):
   integral and `L²` `ℂ`-linearity, uniform-field regional average intensity conservation under
   `‖∫ k_S‖ = 1`, real surface eigenvalues `μ ∈ [0, 1]`, contraction bounds `‖C_tot‖ ≤ 1` and
   `‖μ‖ ≤ 1`, and `C_tot† ∘ C_tot = C_S† ∘ C_S` with real eigenvalues in `[0, 1]`.

## Main declarations

* `coherenceCell`, `coherenceCellArea`, `coherenceCellCount`, `incoherentEnsembleIntensity`,
  `propagatedRealizationIntensity`, `ensembleDetectorIntensity`, `empiricalPropagatedIntensity`,
  `ensembleSpectralMeasure`, `gaussianCellIncidentField`,
  `spatialMutualCoherence_reflectionOp_gaussianCellIncidentField`,
  `ensembleDetectorIntensity_gaussianCellIncidentField_eq_sect`,
  `tendsto_propagatedMutualCoherence_unitGaussian2D`,
  `tendsto_propagatedMutualCoherence_cellCount_atTop`,
  `tendsto_ensembleDetectorIntensity_cellCount_atTop`,
  `tendsto_paraxialPropCLM_unitGaussian2D_L2`,
  `tendsto_paraxialPropCLM_unitGaussian2D_intensity_L1`,
  `empiricalPropagatedIntensity_mean_eq`, `empiricalPropagatedIntensity_mse_le`,
  `tendsto_empiricalPropagatedIntensity_mse_zero`, `iidEnsembleMeasure`,
  `iidGaussianCellEnsemble`, `tendsto_iidGaussianCellEnsemble_mse_zero`.
* `integral_norm_sq_paraxialPropCLM`, `integral_norm_sq_paraxialPropOp`, `modulatedMode`,
  `integral_mode_energy_paraxialPropCLM`, `integral_re_surfaceMutualCoherence_diag`,
  `integral_norm_sq_stationaryTotalCLM_le`, `surfaceCoherenceOp_linear`, `paraxialPropOp_linear`,
  `totalCoherenceOp_linear`, `stationarySurfaceOp_const`,
  `averageIntensity_stationarySurfaceOp_const`, `eigenvalue_bounds_stationarySurfaceCLM`,
  `opNorm_stationaryTotalCLM_le_one`, `eigenvalue_norm_stationaryTotalCLM_le_one`,
  `adjoint_comp_stationaryTotalCLM`, `eigenvalue_bounds_adjoint_comp_stationaryTotalCLM`.

## Source correspondence

Corresponds to `arXiv:2505.17754v1` (`PCT_12.tex`), Section 4
(`\label{sec:mathematical_properties}`): Section 4.1 (`\label{thm:convergence}`), Section 4.2
(Proposition 4.2, `\label{prop:energy}`), and Section 4.3 (Lemma 4.3, `\label{lem:properties}`).
All results are proved under standard Lean axioms.

Proposition 4.2 holds with equality at the mutual-coherence and coherent-mode levels under
`K_S(r, r) = 1` (`∫ ξ, g ξ = 1`), and as `L²` contraction under `∫ ‖k_S‖ ≤ 1` at the field level.
Lemma 4.3(2) requires `‖∫ k_S‖ = 1`, and Lemma 4.3(3) requires Hermitian PSD Schur hypotheses
`∫ ‖k_S‖ ≤ 1` for real surface eigenvalues in `[0, 1]` (while `C_tot` satisfies `‖μ‖ ≤ 1` and
`C_tot† ∘ C_tot = C_S† ∘ C_S` has eigenvalues in `[0, 1]`). See `README.md#formalization-notes`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Real Set
open scoped Convolution ENNReal FourierTransform InnerProductSpace Topology

namespace Papers.arxiv_2505_17754

/-! ### Section 4.1: Coherence Cells and Convergence to the Ensemble Average -/

/-- Spatial `1 / e` coherence cell `Ω_{r₀} = {r ∈ ℝ² | e⁻¹ ≤ ‖γ(r₀, r)‖}` centered at `r₀` for a
two-point spatial coherence function `γ`. -/
def coherenceCell (γ : Plane2D → Plane2D → ℂ) (r₀ : Plane2D) : Set Plane2D :=
  {r | Real.exp (-1) ≤ ‖γ r₀ r‖}

/-- Unfolding identity for `coherenceCell`. -/
theorem coherenceCell_def (γ : Plane2D → Plane2D → ℂ) (r₀ : Plane2D) :
    coherenceCell γ r₀ = {r | Real.exp (-1) ≤ ‖γ r₀ r‖} := by unfold coherenceCell; rfl

@[simp, grind =]
theorem mem_coherenceCell_iff (γ : Plane2D → Plane2D → ℂ) (r₀ r : Plane2D) :
    r ∈ coherenceCell γ r₀ ↔ Real.exp (-1) ≤ ‖γ r₀ r‖ := by unfold coherenceCell; rfl

/-- Euclidean disk area `π ρ_c²` associated with transverse coherence radius `ρ_c`. -/
def coherenceCellArea (ρ_c : ℝ) : ℝ := Real.pi * ρ_c ^ 2

/-- Unfolding identity for `coherenceCellArea`. -/
theorem coherenceCellArea_def : coherenceCellArea = fun ρ_c ↦ Real.pi * ρ_c ^ 2 := by
  unfold coherenceCellArea; rfl

@[simp, grind =]
theorem coherenceCellArea_apply (ρ_c : ℝ) : coherenceCellArea ρ_c = Real.pi * ρ_c ^ 2 := by
  unfold coherenceCellArea; rfl

/-- Effective number of spatial coherence cells `N_c = A / (π ρ_c²)` across an aperture of area
`A` with transverse coherence radius `ρ_c`. -/
def coherenceCellCount (A ρ_c : ℝ) : ℝ := A / (Real.pi * ρ_c ^ 2)

/-- Unfolding identity for `coherenceCellCount`. -/
theorem coherenceCellCount_def : coherenceCellCount = fun A ρ_c ↦ A / (Real.pi * ρ_c ^ 2) := by
  unfold coherenceCellCount; rfl

@[simp, grind =]
theorem coherenceCellCount_apply (A ρ_c : ℝ) :
    coherenceCellCount A ρ_c = A / (Real.pi * ρ_c ^ 2) := by unfold coherenceCellCount; rfl

/-- Ratio representation `coherenceCellCount A ρ_c = A / coherenceCellArea ρ_c`. -/
theorem coherenceCellCount_eq_div_area (A ρ_c : ℝ) :
    coherenceCellCount A ρ_c = A / coherenceCellArea ρ_c := by
  rw [coherenceCellCount_apply, coherenceCellArea_apply]

/-- For the `1 / e`-scaled Gaussian coherence function `exp(-‖r₁ - r₂‖² / ρ_c²)` (`ρ_c > 0`), the
coherence cell centered at `r₀` is the closed Euclidean disk `Metric.closedBall r₀ ρ_c`. -/
theorem coherenceCell_exp_sq_eq_closedBall {ρ_c : ℝ} (hρ : 0 < ρ_c) (r₀ : Plane2D) :
    coherenceCell (fun r₁ r₂ ↦ Complex.exp (-((‖r₁ - r₂‖ ^ 2 / ρ_c ^ 2 : ℝ) : ℂ))) r₀ =
      Metric.closedBall r₀ ρ_c := by
  ext r
  rw [mem_coherenceCell_iff, Metric.mem_closedBall, dist_eq_norm, ← Complex.ofReal_neg,
    ← Complex.ofReal_exp, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
    Real.exp_le_exp, neg_le_neg_iff, norm_sub_rev r₀ r, div_le_one (sq_pos_of_pos hρ),
    sq_le_sq₀ (norm_nonneg _) hρ.le]

/-- Exact Lebesgue area `volume.real (Metric.closedBall r₀ ρ_c) = π ρ_c²` in `Plane2D` for
`ρ_c ≥ 0`. -/
theorem volume_real_closedBall_eq_coherenceCellArea {ρ_c : ℝ} (hρ : 0 ≤ ρ_c) (r₀ : Plane2D) :
    volume.real (Metric.closedBall r₀ ρ_c) = coherenceCellArea ρ_c := by
  rw [Measure.real, EuclideanSpace.volume_closedBall_fin_two, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal hρ, ENNReal.toReal_ofReal Real.pi_pos.le,
    coherenceCellArea_apply]; ring

/-- The Lebesgue area of the `1 / e` Gaussian coherence cell equals `coherenceCellArea ρ_c` for
`ρ_c > 0`. -/
theorem volume_real_coherenceCell_exp_sq {ρ_c : ℝ} (hρ : 0 < ρ_c) (r₀ : Plane2D) :
    volume.real
        (coherenceCell (fun r₁ r₂ ↦ Complex.exp (-((‖r₁ - r₂‖ ^ 2 / ρ_c ^ 2 : ℝ) : ℂ))) r₀) =
      coherenceCellArea ρ_c := by
  rw [coherenceCell_exp_sq_eq_closedBall hρ r₀,
    volume_real_closedBall_eq_coherenceCellArea hρ.le r₀]

/-- For `gaussianCoherenceKernel ρ_c` (`exp(-‖r₁ - r₂‖² / (2 ρ_c²))`, `ρ_c > 0`), the `1 / e`
coherence cell centered at `r₀` is the closed Euclidean disk of radius `√2 ρ_c`. -/
theorem coherenceCell_gaussianCoherenceKernel_eq_closedBall {ρ_c : ℝ} (hρ : 0 < ρ_c)
    (r₀ : Plane2D) :
    coherenceCell (gaussianCoherenceKernel ρ_c) r₀ =
      Metric.closedBall r₀ (Real.sqrt 2 * ρ_c) := by
  have hsqrt : 0 < Real.sqrt 2 * ρ_c := mul_pos (Real.sqrt_pos.2 zero_lt_two) hρ
  have hker : gaussianCoherenceKernel ρ_c =
      fun r₁ r₂ ↦ Complex.exp (-((‖r₁ - r₂‖ ^ 2 / (Real.sqrt 2 * ρ_c) ^ 2 : ℝ) : ℂ)) := by
    ext r₁ r₂; rw [gaussianCoherenceKernel_apply, mul_pow, Real.sq_sqrt zero_le_two]
  rw [hker, coherenceCell_exp_sq_eq_closedBall hsqrt r₀]

/-- Inverse parameterization `ρ_c(N_c) = √(A / (π N_c))` recovers `coherenceCellCount A ρ_c = N_c`
for `A > 0` and `N_c > 0`. -/
theorem coherenceCellCount_sqrt {A N_c : ℝ} (hA : 0 < A) (hN : 0 < N_c) :
    coherenceCellCount A (Real.sqrt (A / (Real.pi * N_c))) = N_c := by
  rw [coherenceCellCount_apply, Real.sq_sqrt (div_nonneg hA.le (mul_pos Real.pi_pos hN).le)]
  field_simp [hA.ne', hN.ne', Real.pi_ne_zero]

/-- As the transverse coherence radius shrinks `ρ_c → 0⁺` on an aperture of positive area `A > 0`,
the coherence cell count `coherenceCellCount A ρ_c` diverges to `+∞`. -/
theorem tendsto_coherenceCellCount_atTop {A : ℝ} (hA : 0 < A) :
    Tendsto (fun ρ_c ↦ coherenceCellCount A ρ_c) (𝓝[>] 0) atTop := by
  have hsq0 : Tendsto (fun ρ_c : ℝ ↦ Real.pi * ρ_c ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have hcont : Continuous (fun ρ_c : ℝ ↦ Real.pi * ρ_c ^ 2) :=
      continuous_const.mul (continuous_pow 2)
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  have hsq_pos : ∀ᶠ ρ_c : ℝ in 𝓝[>] 0, 0 < Real.pi * ρ_c ^ 2 := by
    filter_upwards [self_mem_nhdsWithin] with ρ_c hρ
    exact mul_pos Real.pi_pos (sq_pos_of_pos hρ)
  have hinv : Tendsto (fun ρ_c : ℝ ↦ (Real.pi * ρ_c ^ 2)⁻¹) (𝓝[>] 0) atTop :=
    tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨hsq0, hsq_pos⟩)
  exact (Tendsto.const_mul_atTop hA hinv).congr fun ρ_c ↦
    (div_eq_mul_inv A (Real.pi * ρ_c ^ 2)).symm

/-- Finite-power spatially incoherent ensemble detector intensity
`I_ens(r) = ∫ r', ‖h(r, r') U_refl(r')‖²` produced by delta-correlated surface fluctuations. -/
def incoherentEnsembleIntensity (h : Plane2D → Plane2D → ℂ) (U_refl : Plane2D → ℂ)
    (r : Plane2D) : ℝ := ∫ r', ‖h r r' * U_refl r'‖ ^ 2

/-- Unfolding identity for `incoherentEnsembleIntensity`. -/
theorem incoherentEnsembleIntensity_def (h : Plane2D → Plane2D → ℂ) (U_refl : Plane2D → ℂ) :
    incoherentEnsembleIntensity h U_refl = fun r ↦ ∫ r', ‖h r r' * U_refl r'‖ ^ 2 := by
  unfold incoherentEnsembleIntensity; rfl

@[simp, grind =]
theorem incoherentEnsembleIntensity_apply (h : Plane2D → Plane2D → ℂ) (U_refl : Plane2D → ℂ)
    (r : Plane2D) :
    incoherentEnsembleIntensity h U_refl r = ∫ r', ‖h r r' * U_refl r'‖ ^ 2 := by
  unfold incoherentEnsembleIntensity; rfl

/-- Hilbert-space inner-product representation of the SECT propagated detector intensity under the
unit-integral Gaussian surface kernel `MeasureTheory.unitGaussian2D ρ_c` (`ρ_c ≠ 0`): for
`w_r(r') = h(r, r') U_refl(r') ∈ L²(ℝ²; ℂ)`, the four-point propagated mutual-coherence diagonal
equals `⟪w_r, unitGaussian2DMultiplier ρ_c w_r⟫_{L²}`. -/
theorem propagatedMutualCoherence_unitGaussian2D_eq_inner
    (h : Plane2D → Plane2D → ℂ) (U_refl : Plane2D → ℂ) (r : Plane2D)
    (hw₂ : MemLp (fun r' ↦ h r r' * U_refl r') 2) {ρ_c : ℝ} (hρ : ρ_c ≠ 0) :
    propagatedMutualCoherence h
        (surfaceMutualCoherence (fun r₁' r₂' ↦ MeasureTheory.unitGaussian2D ρ_c (r₁' - r₂'))
          (coherentMutualCoherence U_refl)) r r =
      inner ℂ (hw₂.toLp (fun r' ↦ h r r' * U_refl r'))
        (MeasureTheory.unitGaussian2DMultiplier ρ_c
          (hw₂.toLp (fun r' ↦ h r r' * U_refl r'))) := by
  let w : Plane2D → ℂ := fun r' ↦ h r r' * U_refl r'
  let u : Lp ℂ 2 (volume : Measure Plane2D) := hw₂.toLp w
  have hu_ae : (u : Plane2D → ℂ) =ᵐ[volume] w := hw₂.coeFn_toLp
  have hconv_pt : ∀ r₁' : Plane2D,
      (∫ r₂', MeasureTheory.unitGaussian2D ρ_c (r₁' - r₂') * (u : Plane2D → ℂ) r₂') =
        ∫ r₂', MeasureTheory.unitGaussian2D ρ_c (r₁' - r₂') * w r₂' := fun r₁' ↦ by
    refine integral_congr_ae ?_; filter_upwards [hu_ae] with r₂' hr₂'; rw [hr₂']
  have h1 : inner ℂ u (MeasureTheory.unitGaussian2DMultiplier ρ_c u) =
      ∫ r₁', (∫ r₂', MeasureTheory.unitGaussian2D ρ_c (r₁' - r₂') * w r₂') *
        starRingEnd ℂ (w r₁') := by
    rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [hu_ae, MeasureTheory.coeFn_unitGaussian2DMultiplier hρ u] with r₁' hr₁ hmult
    rw [hr₁, hmult, hconv_pt r₁', RCLike.inner_apply]
  have h2 : (∫ r₁', (∫ r₂', MeasureTheory.unitGaussian2D ρ_c (r₁' - r₂') * w r₂') *
      starRingEnd ℂ (w r₁')) =
      propagatedMutualCoherence h
        (surfaceMutualCoherence (fun r₁' r₂' ↦ MeasureTheory.unitGaussian2D ρ_c (r₁' - r₂'))
          (coherentMutualCoherence U_refl)) r r := by
    rw [propagatedMutualCoherence_apply]
    refine integral_congr_ae (Eventually.of_forall fun r₁' ↦ ?_)
    dsimp only [w]; rw [mul_comm _ (starRingEnd ℂ (h r r₁' * U_refl r₁')), ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun r₂' ↦ ?_)
    dsimp only; rw [surfaceMutualCoherence_apply, coherentMutualCoherence_apply, map_mul]; ring
  exact (h1.trans h2).symm

/-- **Convergence to Ensemble Average (Incoherent / `ρ_c → 0⁺` Limit)**: for any propagation
kernel `h` and reflected field `U_refl` with finite propagated aperture power
`MemLp (fun r' ↦ h r r' * U_refl r') 2`, the SECT mutual-coherence detector intensity under
`MeasureTheory.unitGaussian2D ρ_c` converges as `ρ_c → 0⁺` to
`incoherentEnsembleIntensity h U_refl r`. -/
theorem tendsto_propagatedMutualCoherence_unitGaussian2D
    (h : Plane2D → Plane2D → ℂ) (U_refl : Plane2D → ℂ) (r : Plane2D)
    (hw₂ : MemLp (fun r' ↦ h r r' * U_refl r') 2) :
    Tendsto
      (fun ρ_c : ℝ ↦
        propagatedMutualCoherence h
          (surfaceMutualCoherence (fun r₁' r₂' ↦ MeasureTheory.unitGaussian2D ρ_c (r₁' - r₂'))
            (coherentMutualCoherence U_refl)) r r)
      (𝓝[>] 0) (𝓝 ((incoherentEnsembleIntensity h U_refl r : ℝ) : ℂ)) := by
  let w : Plane2D → ℂ := fun r' ↦ h r r' * U_refl r'
  let u : Lp ℂ 2 (volume : Measure Plane2D) := hw₂.toLp w
  have hu_lim : Tendsto (fun ρ_c : ℝ ↦ MeasureTheory.unitGaussian2DMultiplier ρ_c u)
      (𝓝[>] 0) (𝓝 u) :=
    tendsto_sub_nhds_zero_iff.1
      (tendsto_zero_iff_norm_tendsto_zero.2 (MeasureTheory.tendsto_unitGaussian2D_conv_L2 u))
  have hinner_lim :
      Tendsto (fun ρ_c : ℝ ↦ inner ℂ u (MeasureTheory.unitGaussian2DMultiplier ρ_c u))
        (𝓝[>] 0) (𝓝 (inner ℂ u u)) :=
    ((innerSL ℂ u).continuous.tendsto u).comp hu_lim
  have hsq : ‖u‖ ^ 2 = incoherentEnsembleIntensity h U_refl r := by
    rw [← Lp.integral_norm_sq_eq_norm_sq, incoherentEnsembleIntensity_apply]
    refine integral_congr_ae ?_; filter_upwards [hw₂.coeFn_toLp] with r' hr'; rw [hr']
  have hself : inner ℂ u u = ((incoherentEnsembleIntensity h U_refl r : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K, ← hsq]; push_cast; rfl
  rw [hself] at hinner_lim
  refine hinner_lim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ρ_c hρ
  exact (propagatedMutualCoherence_unitGaussian2D_eq_inner h U_refl r hw₂ hρ.ne').symm

/-- **Convergence to Ensemble Average (`N_c → ∞` Coherence-Cell Limit)**: along the cell-count
parameterization `ρ_c(N_c) = √(A / (π N_c))` on an aperture of area `A > 0`, as `N_c → +∞` the
SECT detector intensity converges to `incoherentEnsembleIntensity h U_refl r`. -/
theorem tendsto_propagatedMutualCoherence_cellCount_atTop
    {A : ℝ} (hA : 0 < A) (h : Plane2D → Plane2D → ℂ) (U_refl : Plane2D → ℂ) (r : Plane2D)
    (hw₂ : MemLp (fun r' ↦ h r r' * U_refl r') 2) :
    Tendsto
      (fun N_c : ℝ ↦
        propagatedMutualCoherence h
          (surfaceMutualCoherence
            (fun r₁' r₂' ↦
              MeasureTheory.unitGaussian2D (Real.sqrt (A / (Real.pi * N_c))) (r₁' - r₂'))
            (coherentMutualCoherence U_refl)) r r)
      atTop (𝓝 ((incoherentEnsembleIntensity h U_refl r : ℝ) : ℂ)) := by
  have hρ_zero : Tendsto (fun N_c : ℝ ↦ Real.sqrt (A / (Real.pi * N_c))) atTop (𝓝 0) := by
    have hpiN : Tendsto (fun N_c : ℝ ↦ Real.pi * N_c) atTop atTop :=
      Tendsto.const_mul_atTop Real.pi_pos tendsto_id
    have hdiv : Tendsto (fun N_c : ℝ ↦ A / (Real.pi * N_c)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv, mul_zero] using
        tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hpiN)
    simpa [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hdiv
  have hρ_pos : ∀ᶠ N_c : ℝ in atTop, 0 < Real.sqrt (A / (Real.pi * N_c)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with N_c hN
    exact Real.sqrt_pos.2 (div_pos hA (mul_pos Real.pi_pos hN))
  exact (tendsto_propagatedMutualCoherence_unitGaussian2D h U_refl r hw₂).comp
    (tendsto_nhdsWithin_iff.2 ⟨hρ_zero, hρ_pos⟩)

/-- Strong `L²(ℝ²; ℂ)` field convergence of the combined Gaussian-encoded paraxial operator
`paraxialPropCLM z lam (unitGaussian2DMultiplier ρ_c u) → paraxialPropCLM z lam u` as
`ρ_c → 0⁺`. -/
theorem tendsto_paraxialPropCLM_unitGaussian2D_L2 (z lam : ℝ)
    (u : Lp ℂ 2 (volume : Measure Plane2D)) :
    Tendsto
      (fun ρ_c : ℝ ↦ paraxialPropCLM z lam (MeasureTheory.unitGaussian2DMultiplier ρ_c u))
      (𝓝[>] 0) (𝓝 (paraxialPropCLM z lam u)) :=
  ((paraxialPropCLM z lam).continuous.tendsto u).comp
    (tendsto_sub_nhds_zero_iff.1
      (tendsto_zero_iff_norm_tendsto_zero.2 (MeasureTheory.tendsto_unitGaussian2D_conv_L2 u)))

/-- Global `L¹(ℝ²)` detector-intensity convergence of the combined Gaussian-encoded paraxial
operator as `ρ_c → 0⁺`. -/
theorem tendsto_paraxialPropCLM_unitGaussian2D_intensity_L1 (z lam : ℝ)
    (u : Lp ℂ 2 (volume : Measure Plane2D)) :
    Tendsto
      (fun ρ_c : ℝ ↦
        ∫ r, |‖(paraxialPropCLM z lam
            (MeasureTheory.unitGaussian2DMultiplier ρ_c u) : Plane2D → ℂ) r‖ ^ 2 -
          ‖(paraxialPropCLM z lam u : Plane2D → ℂ) r‖ ^ 2|)
      (𝓝[>] 0) (𝓝 0) := by
  let v := paraxialPropCLM z lam u
  let v_ρ : ℝ → Lp ℂ 2 (volume : Measure Plane2D) :=
    fun ρ_c ↦ paraxialPropCLM z lam (MeasureTheory.unitGaussian2DMultiplier ρ_c u)
  have hdiff_lim : Tendsto (fun ρ_c : ℝ ↦ ‖v_ρ ρ_c - v‖) (𝓝[>] 0) (𝓝 0) := by
    have hnorm_eq : ∀ ρ_c : ℝ,
        ‖v_ρ ρ_c - v‖ = ‖MeasureTheory.unitGaussian2DMultiplier ρ_c u - u‖ := fun ρ_c ↦ by
      dsimp only [v_ρ, v]; rw [← map_sub, norm_paraxialPropCLM_apply]
    simpa only [hnorm_eq] using MeasureTheory.tendsto_unitGaussian2D_conv_L2 u
  have hbound : ∀ (ρ_c t : ℝ), 0 < t →
      (∫ r, |‖(v_ρ ρ_c : Plane2D → ℂ) r‖ ^ 2 - ‖(v : Plane2D → ℂ) r‖ ^ 2|) ≤
        (1 / (2 * t)) * ‖v_ρ ρ_c - v‖ ^ 2 + 2 * t * ‖u‖ ^ 2 := by
    intro ρ_c t ht
    have h_int_d : Integrable (fun r ↦ ‖((v_ρ ρ_c - v : Lp ℂ 2 _) : Plane2D → ℂ) r‖ ^ 2) :=
      (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).1 (Lp.memLp _)
    have h_int_1 : Integrable (fun r ↦ ‖(v_ρ ρ_c : Plane2D → ℂ) r‖ ^ 2) :=
      (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).1 (Lp.memLp _)
    have h_int_2 : Integrable (fun r ↦ ‖(v : Plane2D → ℂ) r‖ ^ 2) :=
      (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).1 (Lp.memLp _)
    have h_maj_1 : Integrable
        (fun r ↦ (1 / (2 * t)) * ‖((v_ρ ρ_c - v : Lp ℂ 2 _) : Plane2D → ℂ) r‖ ^ 2) :=
      h_int_d.const_mul _
    have h_maj_2 : Integrable
        (fun r ↦ t * (‖(v_ρ ρ_c : Plane2D → ℂ) r‖ ^ 2 + ‖(v : Plane2D → ℂ) r‖ ^ 2)) :=
      (Integrable.add h_int_1 h_int_2).const_mul _
    have h_pt : ∀ᵐ r : Plane2D,
        |‖(v_ρ ρ_c : Plane2D → ℂ) r‖ ^ 2 - ‖(v : Plane2D → ℂ) r‖ ^ 2| ≤
          (1 / (2 * t)) * ‖((v_ρ ρ_c - v : Lp ℂ 2 _) : Plane2D → ℂ) r‖ ^ 2 +
            t * (‖(v_ρ ρ_c : Plane2D → ℂ) r‖ ^ 2 + ‖(v : Plane2D → ℂ) r‖ ^ 2) := by
      filter_upwards [Lp.coeFn_sub (v_ρ ρ_c) v] with r hsub
      set a := ‖(v_ρ ρ_c : Plane2D → ℂ) r‖
      set b := ‖(v : Plane2D → ℂ) r‖
      set d := ‖((v_ρ ρ_c - v : Lp ℂ 2 _) : Plane2D → ℂ) r‖
      have hab_le : |a - b| ≤ d := by
        simpa only [a, b, d, hsub, Pi.sub_apply] using abs_norm_sub_norm_le _ _
      have ha : 0 ≤ a := norm_nonneg _
      have hb : 0 ≤ b := norm_nonneg _
      have hfactor : |a ^ 2 - b ^ 2| = |a - b| * (a + b) := by
        rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg ha hb), mul_comm]
      have h1 : |a - b| * (a + b) ≤ d * (a + b) :=
        mul_le_mul_of_nonneg_right hab_le (add_nonneg ha hb)
      have h4 : 2 * t * |a ^ 2 - b ^ 2| ≤ d ^ 2 + 2 * t ^ 2 * (a ^ 2 + b ^ 2) := by
        rw [hfactor]; nlinarith [sq_nonneg (d - t * (a + b)), sq_nonneg (a - b), sq_nonneg t]
      calc |a ^ 2 - b ^ 2|
          = (1 / (2 * t)) * (2 * t * |a ^ 2 - b ^ 2|) := by field_simp [ht.ne']
        _ ≤ (1 / (2 * t)) * (d ^ 2 + 2 * t ^ 2 * (a ^ 2 + b ^ 2)) :=
            mul_le_mul_of_nonneg_left h4 (by positivity)
        _ = (1 / (2 * t)) * d ^ 2 + t * (a ^ 2 + b ^ 2) := by field_simp [ht.ne']
    have hint_le := integral_mono_of_nonneg
      (g := fun r ↦ (1 / (2 * t)) * ‖((v_ρ ρ_c - v : Lp ℂ 2 _) : Plane2D → ℂ) r‖ ^ 2 +
        t * (‖(v_ρ ρ_c : Plane2D → ℂ) r‖ ^ 2 + ‖(v : Plane2D → ℂ) r‖ ^ 2))
      (Eventually.of_forall fun _ ↦ abs_nonneg _) (h_maj_1.add h_maj_2) h_pt
    rw [integral_add h_maj_1 h_maj_2, integral_const_mul, integral_const_mul,
      integral_add h_int_1 h_int_2, Lp.integral_norm_sq_eq_norm_sq,
      Lp.integral_norm_sq_eq_norm_sq, Lp.integral_norm_sq_eq_norm_sq] at hint_le
    have hv_ρ_le : ‖v_ρ ρ_c‖ ^ 2 ≤ ‖u‖ ^ 2 := by
      dsimp only [v_ρ]; rw [norm_paraxialPropCLM_apply]
      exact pow_le_pow_left₀ (norm_nonneg _)
        (MeasureTheory.norm_unitGaussian2DMultiplier_apply_le ρ_c u) 2
    have hv_eq : ‖v‖ ^ 2 = ‖u‖ ^ 2 := by dsimp only [v]; rw [norm_paraxialPropCLM_apply]
    nlinarith
  rw [Metric.tendsto_nhds]; intro ε hε
  let t : ℝ := ε / (4 * (‖u‖ ^ 2 + 1))
  have ht_pos : 0 < t := div_pos hε (by positivity)
  have ht_term : 2 * t * ‖u‖ ^ 2 < ε / 2 := by
    dsimp only [t]
    have hden : 0 < 4 * (‖u‖ ^ 2 + 1) := by positivity
    calc 2 * (ε / (4 * (‖u‖ ^ 2 + 1))) * ‖u‖ ^ 2
        = ε * ((2 * ‖u‖ ^ 2) / (4 * (‖u‖ ^ 2 + 1))) := by ring
      _ < ε * ((2 * (‖u‖ ^ 2 + 1)) / (4 * (‖u‖ ^ 2 + 1))) :=
          mul_lt_mul_of_pos_left (div_lt_div_of_pos_right (by linarith) hden) hε
      _ = ε / 2 := by field_simp [hden.ne']; ring
  have hsq_lim : Tendsto (fun ρ_c : ℝ ↦ (1 / (2 * t)) * ‖v_ρ ρ_c - v‖ ^ 2) (𝓝[>] 0) (𝓝 0) := by
    simpa using (hdiff_lim.pow 2).const_mul (1 / (2 * t))
  filter_upwards [(Metric.tendsto_nhds.1 hsq_lim) (ε / 2) (half_pos hε)] with ρ_c hρ
  rw [Real.dist_eq, sub_zero] at hρ ⊢
  rw [abs_of_nonneg (by positivity)] at hρ
  rw [abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)]
  linarith [hbound ρ_c t ht_pos]

/-- Single-realization propagated detector intensity
`I_d(r) = ‖∫ r', h(r, r') (R_{φ_s} U_inc)(r')‖²` produced by reflecting an incident optical field
`U_inc` at the surface and propagating through kernel `h`. -/
def propagatedRealizationIntensity (h : Plane2D → Plane2D → ℂ) (R : Plane2D → ℂ)
    (φ_s : Plane2D → ℝ) (U_inc : Plane2D → ℂ) (r : Plane2D) : ℝ :=
  ‖∫ r', h r r' * reflectionOp R φ_s U_inc r'‖ ^ 2

/-- Unfolding identity for `propagatedRealizationIntensity`. -/
theorem propagatedRealizationIntensity_def (h : Plane2D → Plane2D → ℂ) (R : Plane2D → ℂ)
    (φ_s : Plane2D → ℝ) (U_inc : Plane2D → ℂ) :
    propagatedRealizationIntensity h R φ_s U_inc =
      fun r ↦ ‖∫ r', h r r' * reflectionOp R φ_s U_inc r'‖ ^ 2 := by
  unfold propagatedRealizationIntensity; rfl

@[simp, grind =]
theorem propagatedRealizationIntensity_apply (h : Plane2D → Plane2D → ℂ) (R : Plane2D → ℂ)
    (φ_s : Plane2D → ℝ) (U_inc : Plane2D → ℂ) (r : Plane2D) :
    propagatedRealizationIntensity h R φ_s U_inc r =
      ‖∫ r', h r r' * reflectionOp R φ_s U_inc r'‖ ^ 2 := by
  unfold propagatedRealizationIntensity; rfl

/-- Stochastic ensemble-averaged detector intensity
`⟨|U_d(r)|²⟩_ensemble = ∫ ω, ‖∫ r', h(r, r') (R_{φ_s} U_ens(ω))(r')‖² dP(ω)` over a random
incident-field ensemble `(Ω, P)`. -/
def ensembleDetectorIntensity {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (h : Plane2D → Plane2D → ℂ) (R : Plane2D → ℂ) (φ_s : Plane2D → ℝ)
    (U_ens : Ω → Plane2D → ℂ) (r : Plane2D) : ℝ :=
  ∫ ω, propagatedRealizationIntensity h R φ_s (U_ens ω) r ∂P

/-- Unfolding identity for `ensembleDetectorIntensity`. -/
theorem ensembleDetectorIntensity_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (h : Plane2D → Plane2D → ℂ) (R : Plane2D → ℂ) (φ_s : Plane2D → ℝ)
    (U_ens : Ω → Plane2D → ℂ) :
    ensembleDetectorIntensity P h R φ_s U_ens =
      fun r ↦ ∫ ω, propagatedRealizationIntensity h R φ_s (U_ens ω) r ∂P := by
  unfold ensembleDetectorIntensity; rfl

@[simp, grind =]
theorem ensembleDetectorIntensity_apply {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (h : Plane2D → Plane2D → ℂ) (R : Plane2D → ℂ) (φ_s : Plane2D → ℝ)
    (U_ens : Ω → Plane2D → ℂ) (r : Plane2D) :
    ensembleDetectorIntensity P h R φ_s U_ens r =
      ∫ ω, propagatedRealizationIntensity h R φ_s (U_ens ω) r ∂P := by
  unfold ensembleDetectorIntensity; rfl

/-- Empirical `N`-realization sample average
`(1 / N) ∑_{j < N} ‖∫ r', h(r, r') (R_{φ_s} U_real(j, ω))(r')‖²` of propagated detector
intensities across a sequence of random incident optical fields `U_real`. -/
def empiricalPropagatedIntensity {Ω : Type*} (h : Plane2D → Plane2D → ℂ)
    (R : Plane2D → ℂ) (φ_s : Plane2D → ℝ) (U_real : ℕ → Ω → Plane2D → ℂ)
    (N : ℕ) (ω : Ω) (r : Plane2D) : ℝ :=
  (1 / (N : ℝ)) * ∑ j ∈ Finset.range N, propagatedRealizationIntensity h R φ_s (U_real j ω) r

/-- Unfolding identity for `empiricalPropagatedIntensity`. -/
theorem empiricalPropagatedIntensity_def {Ω : Type*} (h : Plane2D → Plane2D → ℂ)
    (R : Plane2D → ℂ) (φ_s : Plane2D → ℝ) (U_real : ℕ → Ω → Plane2D → ℂ) (N : ℕ) :
    empiricalPropagatedIntensity h R φ_s U_real N = fun ω r ↦
      (1 / (N : ℝ)) *
        ∑ j ∈ Finset.range N, propagatedRealizationIntensity h R φ_s (U_real j ω) r := by
  unfold empiricalPropagatedIntensity; rfl

@[simp, grind =]
theorem empiricalPropagatedIntensity_apply {Ω : Type*} (h : Plane2D → Plane2D → ℂ)
    (R : Plane2D → ℂ) (φ_s : Plane2D → ℝ) (U_real : ℕ → Ω → Plane2D → ℂ)
    (N : ℕ) (ω : Ω) (r : Plane2D) :
    empiricalPropagatedIntensity h R φ_s U_real N ω r =
      (1 / (N : ℝ)) *
        ∑ j ∈ Finset.range N, propagatedRealizationIntensity h R φ_s (U_real j ω) r := by
  unfold empiricalPropagatedIntensity; rfl

/-- Gaussian spatial-frequency probability measure on `Plane2D` with spectral width
`1 / (2π ρ_c)` generating finite-power coherence-cell incident field realizations at coherence
length `ρ_c`. -/
def ensembleSpectralMeasure (ρ_c : ℝ) : Measure Plane2D :=
  volume.withDensity
    (fun ξ ↦ ENNReal.ofReal ((MeasureTheory.unitGaussian2D (1 / (2 * Real.pi * ρ_c)) ξ).re))

/-- Unfolding identity for `ensembleSpectralMeasure`. -/
theorem ensembleSpectralMeasure_def (ρ_c : ℝ) :
    ensembleSpectralMeasure ρ_c =
      volume.withDensity (fun ξ ↦
        ENNReal.ofReal ((MeasureTheory.unitGaussian2D (1 / (2 * Real.pi * ρ_c)) ξ).re)) := by
  unfold ensembleSpectralMeasure; rfl

private def cellDensity (ρ_c : ℝ) (ξ : Plane2D) : ℝ :=
  (MeasureTheory.unitGaussian2D (1 / (2 * Real.pi * ρ_c)) ξ).re

private lemma integrable_cellDensity (ρ_c : ℝ) : Integrable (cellDensity ρ_c) :=
  (MeasureTheory.integrable_unitGaussian2D (1 / (2 * Real.pi * ρ_c))).re

private lemma cellDensity_nonneg (ρ_c : ℝ) (ξ : Plane2D) : 0 ≤ cellDensity ρ_c ξ := by
  rw [cellDensity, MeasureTheory.unitGaussian2D_apply, ← Complex.ofReal_neg,
    ← Complex.ofReal_exp, ← Complex.ofReal_mul, Complex.ofReal_re]
  positivity

private lemma integral_cellDensity {ρ_c : ℝ} (hρ : 0 < ρ_c) : ∫ ξ, cellDensity ρ_c ξ = 1 := by
  have hε : (1 / (2 * Real.pi * ρ_c) : ℝ) ≠ 0 := by positivity
  have hcomm := Complex.reCLM.integral_comp_comm
    (MeasureTheory.integrable_unitGaussian2D (1 / (2 * Real.pi * ρ_c)))
  have h1 := congr_arg Complex.re (MeasureTheory.integral_unitGaussian2D hε)
  rw [Complex.one_re] at h1
  exact hcomm.trans h1

/-- For every positive coherence length `ρ_c > 0`, `ensembleSpectralMeasure ρ_c` is a probability
measure on `Plane2D`. -/
theorem isProbabilityMeasure_ensembleSpectralMeasure {ρ_c : ℝ} (hρ : 0 < ρ_c) :
    IsProbabilityMeasure (ensembleSpectralMeasure ρ_c) := by
  rw [isProbabilityMeasure_iff, ensembleSpectralMeasure_def]
  change (volume.withDensity (fun ξ ↦ ENNReal.ofReal (cellDensity ρ_c ξ))) univ = 1
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_cellDensity ρ_c)
      (.of_forall (cellDensity_nonneg ρ_c)),
    integral_cellDensity hρ, ENNReal.ofReal_one]

/-- Finite-power coherence-cell random incident-field realization
`U_i^{(ξ)}(r') = (1 / (√(2π) ρ_c)) * exp(2π i ⟪ξ, r'⟫) * U_i(r')` modulated by spatial frequency
`ξ ∈ ℝ²`. -/
def gaussianCellIncidentField (ρ_c : ℝ) (U_i : Plane2D → ℂ) (ξ r' : Plane2D) : ℂ :=
  ((1 / (Real.sqrt (2 * Real.pi) * ρ_c) : ℝ) : ℂ) * (Real.fourierChar ⟪ξ, r'⟫_ℝ : ℂ) * U_i r'

/-- Unfolding identity for `gaussianCellIncidentField`. -/
theorem gaussianCellIncidentField_def (ρ_c : ℝ) (U_i : Plane2D → ℂ) :
    gaussianCellIncidentField ρ_c U_i = fun ξ r' ↦
      ((1 / (Real.sqrt (2 * Real.pi) * ρ_c) : ℝ) : ℂ) * (Real.fourierChar ⟪ξ, r'⟫_ℝ : ℂ) *
        U_i r' := by
  unfold gaussianCellIncidentField; rfl

@[simp, grind =]
theorem gaussianCellIncidentField_apply (ρ_c : ℝ) (U_i : Plane2D → ℂ) (ξ r' : Plane2D) :
    gaussianCellIncidentField ρ_c U_i ξ r' =
      ((1 / (Real.sqrt (2 * Real.pi) * ρ_c) : ℝ) : ℂ) * (Real.fourierChar ⟪ξ, r'⟫_ℝ : ℂ) *
        U_i r' := by
  unfold gaussianCellIncidentField; rfl

private lemma unitGaussian2D_eq_sq_mul_fourierSpectrumKernel {ρ_c : ℝ} (hρ : 0 < ρ_c)
    (x y : Plane2D) :
    MeasureTheory.unitGaussian2D ρ_c (x - y) =
      (((1 / (Real.sqrt (2 * Real.pi) * ρ_c)) ^ 2 : ℝ) : ℂ) *
        MeasureTheory.fourierSpectrumKernel (cellDensity ρ_c) x y := by
  have hsq : (1 / (Real.sqrt (2 * Real.pi) * ρ_c)) ^ 2 = 1 / (2 * Real.pi * ρ_c ^ 2) := by
    rw [div_pow, one_pow, mul_pow, Real.sq_sqrt (by positivity)]
  unfold cellDensity
  rw [hsq, ← gaussianCoherenceKernel_eq_fourierSpectrumKernel hρ x y,
    MeasureTheory.unitGaussian2D_apply, gaussianCoherenceKernel_apply]

private def cellFourierPhase (t : ℝ) : ℂ := (Real.fourierChar t : ℂ)

private lemma cellFourierPhase_add (s t : ℝ) :
    cellFourierPhase (s + t) = cellFourierPhase s * cellFourierPhase t := by
  simp only [cellFourierPhase, AddChar.map_add_eq_mul, Circle.coe_mul]

private lemma conj_cellFourierPhase (t : ℝ) :
    starRingEnd ℂ (cellFourierPhase t) = cellFourierPhase (-t) := by
  simp only [cellFourierPhase, ← Circle.coe_inv_eq_conj, ← AddChar.map_neg_eq_inv]

/-- Surface mutual-coherence realization: reflecting `gaussianCellIncidentField ρ_c U_i` over the
probability space `ensembleSpectralMeasure ρ_c` (`ρ_c > 0`) reproduces the unit-integral Gaussian
SECT surface mutual coherence `encodedSurfaceMutualCoherence (unitGaussian2D ρ_c)`. -/
theorem spatialMutualCoherence_reflectionOp_gaussianCellIncidentField {ρ_c : ℝ} (hρ : 0 < ρ_c)
    (R : Plane2D → ℂ) (φ_s : Plane2D → ℝ) (U_i : Plane2D → ℂ) (r₁' r₂' : Plane2D) :
    spatialMutualCoherence (ensembleSpectralMeasure ρ_c)
        (fun ξ ↦ reflectionOp R φ_s (gaussianCellIncidentField ρ_c U_i ξ)) r₁' r₂' =
      encodedSurfaceMutualCoherence
        (fun x y ↦ MeasureTheory.unitGaussian2D ρ_c (x - y)) R φ_s U_i r₁' r₂' := by
  let c : ℝ := 1 / (Real.sqrt (2 * Real.pi) * ρ_c)
  rw [spatialMutualCoherence_apply, ensembleSpectralMeasure_def]
  change (∫ ξ, starRingEnd ℂ (reflectionOp R φ_s (gaussianCellIncidentField ρ_c U_i ξ) r₁') *
      reflectionOp R φ_s (gaussianCellIncidentField ρ_c U_i ξ) r₂'
    ∂(volume.withDensity (fun ξ ↦ ENNReal.ofReal (cellDensity ρ_c ξ)))) = _
  rw [TauCeti.Probability.integral_withDensity_ofReal (integrable_cellDensity ρ_c).aemeasurable
    (.of_forall (cellDensity_nonneg ρ_c))]
  have hpt : (fun ξ : Plane2D ↦
      cellDensity ρ_c ξ •
        (starRingEnd ℂ (reflectionOp R φ_s (gaussianCellIncidentField ρ_c U_i ξ) r₁') *
          reflectionOp R φ_s (gaussianCellIncidentField ρ_c U_i ξ) r₂')) =
      fun ξ ↦ (((c ^ 2 : ℝ) : ℂ) *
          (starRingEnd ℂ (reflectionOp R φ_s U_i r₁') * reflectionOp R φ_s U_i r₂')) *
        (Real.fourierChar (-⟪ξ, r₁' - r₂'⟫_ℝ) • (cellDensity ρ_c ξ : ℂ)) := by
    ext ξ
    have h1 : reflectionOp R φ_s (gaussianCellIncidentField ρ_c U_i ξ) r₁' =
        (c : ℂ) * cellFourierPhase ⟪ξ, r₁'⟫_ℝ * reflectionOp R φ_s U_i r₁' := by
      rw [reflectionOp_apply, gaussianCellIncidentField_apply, reflectionOp_apply]
      unfold cellFourierPhase; dsimp only [c]; ring
    have h2 : reflectionOp R φ_s (gaussianCellIncidentField ρ_c U_i ξ) r₂' =
        (c : ℂ) * cellFourierPhase ⟪ξ, r₂'⟫_ℝ * reflectionOp R φ_s U_i r₂' := by
      rw [reflectionOp_apply, gaussianCellIncidentField_apply, reflectionOp_apply]
      unfold cellFourierPhase; dsimp only [c]; ring
    have hchar : starRingEnd ℂ (cellFourierPhase ⟪ξ, r₁'⟫_ℝ) * cellFourierPhase ⟪ξ, r₂'⟫_ℝ =
        cellFourierPhase (-⟪ξ, r₁' - r₂'⟫_ℝ) := by
      rw [conj_cellFourierPhase, ← cellFourierPhase_add, inner_sub_right]; ring_nf
    have hsm : Real.fourierChar (-⟪ξ, r₁' - r₂'⟫_ℝ) • (cellDensity ρ_c ξ : ℂ) =
        cellFourierPhase (-⟪ξ, r₁' - r₂'⟫_ℝ) * (cellDensity ρ_c ξ : ℂ) := Circle.smul_def _ _
    rw [Complex.real_smul, h1, h2, hsm, map_mul, map_mul, Complex.conj_ofReal]
    calc (cellDensity ρ_c ξ : ℂ) *
          (((c : ℂ) * starRingEnd ℂ (cellFourierPhase ⟪ξ, r₁'⟫_ℝ) *
            starRingEnd ℂ (reflectionOp R φ_s U_i r₁')) *
          ((c : ℂ) * cellFourierPhase ⟪ξ, r₂'⟫_ℝ * reflectionOp R φ_s U_i r₂'))
        = ((c : ℂ) * (c : ℂ)) *
            (starRingEnd ℂ (reflectionOp R φ_s U_i r₁') * reflectionOp R φ_s U_i r₂') *
            ((starRingEnd ℂ (cellFourierPhase ⟪ξ, r₁'⟫_ℝ) * cellFourierPhase ⟪ξ, r₂'⟫_ℝ) *
              (cellDensity ρ_c ξ : ℂ)) := by ring
      _ = (((c ^ 2 : ℝ) : ℂ) *
            (starRingEnd ℂ (reflectionOp R φ_s U_i r₁') * reflectionOp R φ_s U_i r₂')) *
            (cellFourierPhase (-⟪ξ, r₁' - r₂'⟫_ℝ) * (cellDensity ρ_c ξ : ℂ)) := by
          rw [hchar]; push_cast; ring
  rw [hpt, integral_const_mul, ← Real.fourier_eq, ← MeasureTheory.fourierSpectrumKernel_apply,
    encodedSurfaceMutualCoherence_apply, unitGaussian2D_eq_sq_mul_fourierSpectrumKernel hρ]
  dsimp only [c]; ring

private lemma propagatedRealizationIntensity_gaussianCellIncidentField (ρ_c : ℝ)
    (h : Plane2D → Plane2D → ℂ) (R : Plane2D → ℂ) (φ_s : Plane2D → ℝ)
    (U_i : Plane2D → ℂ) (r ξ : Plane2D) :
    propagatedRealizationIntensity h R φ_s (gaussianCellIncidentField ρ_c U_i ξ) r =
      (1 / (Real.sqrt (2 * Real.pi) * ρ_c)) ^ 2 *
        ‖𝓕 (fun r' ↦ h r r' * reflectionOp R φ_s U_i r') (-ξ)‖ ^ 2 := by
  let c : ℝ := 1 / (Real.sqrt (2 * Real.pi) * ρ_c)
  let w : Plane2D → ℂ := fun r' ↦ h r r' * reflectionOp R φ_s U_i r'
  have hint_eq : (∫ r', h r r' * reflectionOp R φ_s (gaussianCellIncidentField ρ_c U_i ξ) r') =
      (c : ℂ) * 𝓕 w (-ξ) := by
    have hpt : (fun r' : Plane2D ↦
        h r r' * reflectionOp R φ_s (gaussianCellIncidentField ρ_c U_i ξ) r') =
        fun r' ↦ (c : ℂ) * (Real.fourierChar (-⟪r', -ξ⟫_ℝ) • w r') := by
      ext r'
      rw [reflectionOp_apply, gaussianCellIncidentField_apply, Circle.smul_def,
        inner_neg_right, neg_neg, real_inner_comm]
      dsimp only [c, w]
      rw [reflectionOp_apply]; ring
    rw [hpt, integral_const_mul, ← Real.fourier_eq]
  rw [propagatedRealizationIntensity_apply, hint_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    mul_pow, sq_abs]

/-- **Exact Stochastic-to-SECT Detector Intensity Identity**: for every `ρ_c > 0` and integrable
aperture-weighted reflected field `r' ↦ h(r, r') (R_{φ_s} U_i)(r')`, the ensemble-averaged
propagated detector intensity of `gaussianCellIncidentField ρ_c U_i` over the probability space
`ensembleSpectralMeasure ρ_c` equals the real SECT propagated mutual-coherence intensity under
`MeasureTheory.unitGaussian2D ρ_c`. -/
theorem ensembleDetectorIntensity_gaussianCellIncidentField_eq_sect {ρ_c : ℝ} (hρ : 0 < ρ_c)
    (h : Plane2D → Plane2D → ℂ) (R : Plane2D → ℂ) (φ_s : Plane2D → ℝ)
    (U_i : Plane2D → ℂ) (r : Plane2D)
    (hw₁ : Integrable (fun r' ↦ h r r' * reflectionOp R φ_s U_i r')) :
    ensembleDetectorIntensity (ensembleSpectralMeasure ρ_c) h R φ_s
        (gaussianCellIncidentField ρ_c U_i) r =
      (propagatedMutualCoherence h
        (encodedSurfaceMutualCoherence
          (fun x y ↦ MeasureTheory.unitGaussian2D ρ_c (x - y)) R φ_s U_i) r r).re := by
  let c : ℝ := 1 / (Real.sqrt (2 * Real.pi) * ρ_c)
  let w : Plane2D → ℂ := fun r' ↦ h r r' * reflectionOp R φ_s U_i r'
  have hlhs : ensembleDetectorIntensity (ensembleSpectralMeasure ρ_c) h R φ_s
      (gaussianCellIncidentField ρ_c U_i) r =
      c ^ 2 * ∫ ξ, cellDensity ρ_c ξ * ‖𝓕 w (-ξ)‖ ^ 2 := by
    rw [ensembleDetectorIntensity_apply, ensembleSpectralMeasure_def]
    change (∫ ξ, propagatedRealizationIntensity h R φ_s (gaussianCellIncidentField ρ_c U_i ξ) r
      ∂(volume.withDensity (fun ξ ↦ ENNReal.ofReal (cellDensity ρ_c ξ)))) = _
    rw [TauCeti.Probability.integral_withDensity_ofReal (integrable_cellDensity ρ_c).aemeasurable
      (.of_forall (cellDensity_nonneg ρ_c))]
    have hpt : (fun ξ : Plane2D ↦
        cellDensity ρ_c ξ •
          propagatedRealizationIntensity h R φ_s (gaussianCellIncidentField ρ_c U_i ξ) r) =
        fun ξ ↦ c ^ 2 * (cellDensity ρ_c ξ * ‖𝓕 w (-ξ)‖ ^ 2) := by
      ext ξ
      rw [smul_eq_mul, propagatedRealizationIntensity_gaussianCellIncidentField]
      dsimp only [c, w]; ring
    rw [hpt, integral_const_mul]
  have hrhs : propagatedMutualCoherence h
      (encodedSurfaceMutualCoherence
        (fun x y ↦ MeasureTheory.unitGaussian2D ρ_c (x - y)) R φ_s U_i) r r =
      ((c ^ 2 * ∫ ξ, cellDensity ρ_c ξ * ‖𝓕 w (-ξ)‖ ^ 2 : ℝ) : ℂ) := by
    rw [propagatedMutualCoherence_apply]
    have houter : (fun r₁' : Plane2D ↦
        ∫ r₂', starRingEnd ℂ (h r r₁') * h r r₂' *
          encodedSurfaceMutualCoherence
            (fun x y ↦ MeasureTheory.unitGaussian2D ρ_c (x - y)) R φ_s U_i r₁' r₂') =
        fun r₁' ↦ ((c ^ 2 : ℝ) : ℂ) *
          ∫ r₂', starRingEnd ℂ (w r₁') *
            MeasureTheory.fourierSpectrumKernel (cellDensity ρ_c) r₁' r₂' * w r₂' := by
      ext r₁'
      rw [← integral_const_mul]
      refine integral_congr_ae (.of_forall fun r₂' ↦ ?_)
      dsimp only [c, w]
      rw [encodedSurfaceMutualCoherence_apply,
        unitGaussian2D_eq_sq_mul_fourierSpectrumKernel hρ, map_mul]
      ring
    rw [houter, integral_const_mul,
      MeasureTheory.integral_conj_mul_fourierSpectrumKernel (integrable_cellDensity ρ_c) hw₁]
    push_cast; rfl
  rw [hlhs, hrhs, Complex.ofReal_re]

/-- **Stochastic Ensemble `N_c → ∞` Convergence**: along the coherence-cell parameterization
`ρ_c(N_c) = √(A / (π N_c))` (`A > 0`), for `r' ↦ h(r, r') (R_{φ_s} U_i)(r') ∈ L¹(ℝ²) ∩ L²(ℝ²)`,
both the SECT detector intensity and the genuine random-field ensemble expectation
`ensembleDetectorIntensity` agree for all `N_c > 0` and converge as `N_c → +∞` to
`incoherentEnsembleIntensity h (reflectionOp R φ_s U_i) r`. -/
theorem tendsto_ensembleDetectorIntensity_cellCount_atTop
    {A : ℝ} (hA : 0 < A) (h : Plane2D → Plane2D → ℂ) (R : Plane2D → ℂ) (φ_s : Plane2D → ℝ)
    (U_i : Plane2D → ℂ) (r : Plane2D)
    (hw₁ : Integrable (fun r' ↦ h r r' * reflectionOp R φ_s U_i r'))
    (hw₂ : MemLp (fun r' ↦ h r r' * reflectionOp R φ_s U_i r') 2) :
    (∀ N_c : ℝ, 0 < N_c →
      ensembleDetectorIntensity (ensembleSpectralMeasure (Real.sqrt (A / (Real.pi * N_c))))
          h R φ_s (gaussianCellIncidentField (Real.sqrt (A / (Real.pi * N_c))) U_i) r =
        (propagatedMutualCoherence h
          (encodedSurfaceMutualCoherence
            (fun r₁' r₂' ↦
              MeasureTheory.unitGaussian2D (Real.sqrt (A / (Real.pi * N_c))) (r₁' - r₂'))
            R φ_s U_i) r r).re) ∧
      Tendsto
        (fun N_c : ℝ ↦
          ensembleDetectorIntensity (ensembleSpectralMeasure (Real.sqrt (A / (Real.pi * N_c))))
            h R φ_s (gaussianCellIncidentField (Real.sqrt (A / (Real.pi * N_c))) U_i) r)
        atTop (𝓝 (incoherentEnsembleIntensity h (reflectionOp R φ_s U_i) r)) := by
  have heq : ∀ N_c : ℝ, 0 < N_c →
      ensembleDetectorIntensity (ensembleSpectralMeasure (Real.sqrt (A / (Real.pi * N_c))))
          h R φ_s (gaussianCellIncidentField (Real.sqrt (A / (Real.pi * N_c))) U_i) r =
        (propagatedMutualCoherence h
          (encodedSurfaceMutualCoherence
            (fun r₁' r₂' ↦
              MeasureTheory.unitGaussian2D (Real.sqrt (A / (Real.pi * N_c))) (r₁' - r₂'))
            R φ_s U_i) r r).re := fun N_c hN ↦
    ensembleDetectorIntensity_gaussianCellIncidentField_eq_sect
      (Real.sqrt_pos.2 (div_pos hA (mul_pos Real.pi_pos hN))) h R φ_s U_i r hw₁
  refine ⟨heq, ?_⟩
  have hsect_re : Tendsto
      (fun N_c : ℝ ↦
        (propagatedMutualCoherence h
          (encodedSurfaceMutualCoherence
            (fun r₁' r₂' ↦
              MeasureTheory.unitGaussian2D (Real.sqrt (A / (Real.pi * N_c))) (r₁' - r₂'))
            R φ_s U_i) r r).re)
      atTop (𝓝 (incoherentEnsembleIntensity h (reflectionOp R φ_s U_i) r)) := by
    have hlim := tendsto_propagatedMutualCoherence_cellCount_atTop hA h (reflectionOp R φ_s U_i) r
      hw₂
    simpa only [Function.comp_def, encodedSurfaceMutualCoherence_def, Complex.ofReal_re] using
      (Complex.continuous_re.tendsto _).comp hlim
  refine hsect_re.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with N_c hN
  exact (heq N_c hN).symm

private lemma empiricalIntensity_mean_eq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {I_real : ℕ → Ω → ℝ} {I_ens : ℝ}
    (hI_int : ∀ j, Integrable (I_real j) P) (hmean : ∀ j, ∫ ω, I_real j ω ∂P = I_ens)
    {N : ℕ} (hN : 1 ≤ N) :
    (∫ ω, (1 / (N : ℝ)) * ∑ j ∈ Finset.range N, I_real j ω ∂P) = I_ens := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.one_le_iff_ne_zero.1 hN)
  rw [integral_const_mul, integral_finsetSum _ fun j _ ↦ hI_int j]
  simp only [hmean, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  field_simp [hN_ne]

private lemma empiricalIntensity_mse_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {I_real : ℕ → Ω → ℝ} {I_ens V : ℝ}
    (hI_mem : ∀ j, MemLp (I_real j) 2 P)
    (hcov : ∀ i j, i ≠ j → ∫ ω, (I_real i ω - I_ens) * (I_real j ω - I_ens) ∂P = 0)
    (hvar : ∀ j, ∫ ω, (I_real j ω - I_ens) ^ 2 ∂P ≤ V) {N : ℕ} (hN : 1 ≤ N) :
    (∫ ω, ((1 / (N : ℝ)) * ∑ j ∈ Finset.range N, I_real j ω - I_ens) ^ 2 ∂P) ≤ V / (N : ℝ) := by
  have hN_ne : (N : ℝ) ≠ 0 := (Nat.cast_pos.2 (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)).ne'
  let Y : ℕ → Ω → ℝ := fun j ω ↦ I_real j ω - I_ens
  have hY_mem : ∀ j, MemLp (Y j) 2 P := fun j ↦ (hI_mem j).sub (memLp_const I_ens)
  have hY_prod_int : ∀ i j, Integrable (fun ω ↦ Y i ω * Y j ω) P := fun i j ↦
    (hY_mem i).integrable_mul (hY_mem j)
  have hpt : (fun ω ↦ ((1 / (N : ℝ)) * ∑ j ∈ Finset.range N, I_real j ω - I_ens) ^ 2) =
      fun ω ↦ (1 / (N : ℝ) ^ 2) *
        ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, Y i ω * Y j ω := by
    ext ω
    have hdiff : (1 / (N : ℝ)) * ∑ j ∈ Finset.range N, I_real j ω - I_ens =
        (1 / (N : ℝ)) * ∑ j ∈ Finset.range N, Y j ω := by
      dsimp only [Y]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      field_simp [hN_ne]
    rw [hdiff, mul_pow, div_pow, one_pow, sq (∑ j ∈ Finset.range N, Y j ω), Finset.sum_mul]
    simp_rw [Finset.mul_sum]
  rw [hpt, integral_const_mul, integral_finsetSum _ fun i _ ↦
    integrable_finsetSum _ fun j _ ↦ hY_prod_int i j]
  have hinner_sum : ∀ i ∈ Finset.range N,
      (∫ ω, ∑ j ∈ Finset.range N, Y i ω * Y j ω ∂P) ≤ V := by
    intro i hi
    rw [integral_finsetSum _ fun j _ ↦ hY_prod_int i j, ← Finset.add_sum_erase _ _ hi]
    have hzero : (∑ j ∈ (Finset.range N).erase i, ∫ ω, Y i ω * Y j ω ∂P) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ hcov i j (Finset.ne_of_mem_erase hj).symm
    rw [hzero, add_zero]; simpa only [Y, sq] using hvar i
  have hsum_le :
      (∑ i ∈ Finset.range N, ∫ ω, ∑ j ∈ Finset.range N, Y i ω * Y j ω ∂P) ≤ (N : ℝ) * V :=
    (Finset.sum_le_sum hinner_sum).trans_eq (by simp [nsmul_eq_mul])
  calc (1 / (N : ℝ) ^ 2) * ∑ i ∈ Finset.range N, ∫ ω, ∑ j ∈ Finset.range N, Y i ω * Y j ω ∂P
      ≤ (1 / (N : ℝ) ^ 2) * ((N : ℝ) * V) := mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = V / (N : ℝ) := by field_simp [hN_ne]

private lemma tendsto_empiricalIntensity_mse_zero {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {I_real : ℕ → Ω → ℝ} {I_ens V : ℝ}
    (hI_mem : ∀ j, MemLp (I_real j) 2 P)
    (hcov : ∀ i j, i ≠ j → ∫ ω, (I_real i ω - I_ens) * (I_real j ω - I_ens) ∂P = 0)
    (hvar : ∀ j, ∫ ω, (I_real j ω - I_ens) ^ 2 ∂P ≤ V) :
    Tendsto
      (fun N : ℕ ↦ ∫ ω, ((1 / (N : ℝ)) * ∑ j ∈ Finset.range N, I_real j ω - I_ens) ^ 2 ∂P)
      atTop (𝓝 0) := by
  have hupper : Tendsto (fun N : ℕ ↦ V / (N : ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, div_eq_mul_inv, mul_zero] using
      tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (Eventually.of_forall fun N ↦ integral_nonneg fun _ ↦ sq_nonneg _) ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  exact empiricalIntensity_mse_le P hI_mem hcov hvar hN

/-- Unbiasedness of the `N`-sample empirical optical detector intensity
`empiricalPropagatedIntensity h R φ_s U_real N` (`N ≥ 1`) when each incident field realization
`U_real j` has ensemble detector expectation `ensembleDetectorIntensity P h R φ_s (U_real 0) r`. -/
theorem empiricalPropagatedIntensity_mean_eq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (h : Plane2D → Plane2D → ℂ) (R : Plane2D → ℂ) (φ_s : Plane2D → ℝ)
    {U_real : ℕ → Ω → Plane2D → ℂ} (r : Plane2D)
    (h_int : ∀ j, Integrable (fun ω ↦ propagatedRealizationIntensity h R φ_s (U_real j ω) r) P)
    (h_mean : ∀ j, ensembleDetectorIntensity P h R φ_s (U_real j) r =
      ensembleDetectorIntensity P h R φ_s (U_real 0) r)
    {N : ℕ} (hN : 1 ≤ N) :
    (∫ ω, empiricalPropagatedIntensity h R φ_s U_real N ω r ∂P) =
      ensembleDetectorIntensity P h R φ_s (U_real 0) r := by
  simpa only [empiricalPropagatedIntensity_apply, ensembleDetectorIntensity_apply] using
    empiricalIntensity_mean_eq P h_int
      (fun j ↦ by simpa only [ensembleDetectorIntensity_apply] using h_mean j) hN

/-- **Empirical Propagated Optical Intensity Mean-Square Bound**: for square-integrable propagated
optical field intensities `ω ↦ propagatedRealizationIntensity h R φ_s (U_real j ω) r` on `(Ω, P)`
with common ensemble detector intensity `I_ens = ensembleDetectorIntensity P h R φ_s (U_real 0) r`,
pairwise zero covariance, and uniform variance bound `V`, the `N`-realization sample average
(`N ≥ 1`) satisfies MSE `≤ V / N`. -/
theorem empiricalPropagatedIntensity_mse_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (h : Plane2D → Plane2D → ℂ) (R : Plane2D → ℂ) (φ_s : Plane2D → ℝ)
    {U_real : ℕ → Ω → Plane2D → ℂ} (r : Plane2D) {V : ℝ}
    (h_mem : ∀ j, MemLp (fun ω ↦ propagatedRealizationIntensity h R φ_s (U_real j ω) r) 2 P)
    (h_cov : ∀ i j, i ≠ j →
      ∫ ω, (propagatedRealizationIntensity h R φ_s (U_real i ω) r -
          ensembleDetectorIntensity P h R φ_s (U_real 0) r) *
        (propagatedRealizationIntensity h R φ_s (U_real j ω) r -
          ensembleDetectorIntensity P h R φ_s (U_real 0) r) ∂P = 0)
    (h_var : ∀ j,
      ∫ ω, (propagatedRealizationIntensity h R φ_s (U_real j ω) r -
          ensembleDetectorIntensity P h R φ_s (U_real 0) r) ^ 2 ∂P ≤ V)
    {N : ℕ} (hN : 1 ≤ N) :
    (∫ ω, (empiricalPropagatedIntensity h R φ_s U_real N ω r -
        ensembleDetectorIntensity P h R φ_s (U_real 0) r) ^ 2 ∂P) ≤ V / (N : ℝ) := by
  simpa only [empiricalPropagatedIntensity_apply] using
    empiricalIntensity_mse_le P h_mem h_cov h_var hN

/-- **Empirical Propagated Optical Intensity Law of Large Numbers (`N_realizations → ∞`)**: under
square-integrability, pairwise zero covariance, and uniform variance bound `V`, the `N`-realization
empirical propagated detector intensity converges in mean-square to
`ensembleDetectorIntensity P h R φ_s (U_real 0) r` as `N → ∞`. -/
theorem tendsto_empiricalPropagatedIntensity_mse_zero {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (h : Plane2D → Plane2D → ℂ)
    (R : Plane2D → ℂ) (φ_s : Plane2D → ℝ) {U_real : ℕ → Ω → Plane2D → ℂ} (r : Plane2D) {V : ℝ}
    (h_mem : ∀ j, MemLp (fun ω ↦ propagatedRealizationIntensity h R φ_s (U_real j ω) r) 2 P)
    (h_cov : ∀ i j, i ≠ j →
      ∫ ω, (propagatedRealizationIntensity h R φ_s (U_real i ω) r -
          ensembleDetectorIntensity P h R φ_s (U_real 0) r) *
        (propagatedRealizationIntensity h R φ_s (U_real j ω) r -
          ensembleDetectorIntensity P h R φ_s (U_real 0) r) ∂P = 0)
    (h_var : ∀ j,
      ∫ ω, (propagatedRealizationIntensity h R φ_s (U_real j ω) r -
          ensembleDetectorIntensity P h R φ_s (U_real 0) r) ^ 2 ∂P ≤ V) :
    Tendsto
      (fun N : ℕ ↦
        ∫ ω, (empiricalPropagatedIntensity h R φ_s U_real N ω r -
            ensembleDetectorIntensity P h R φ_s (U_real 0) r) ^ 2 ∂P)
      atTop (𝓝 0) := by
  simpa only [empiricalPropagatedIntensity_apply] using
    tendsto_empiricalIntensity_mse_zero P h_mem h_cov h_var

/-- Infinite product probability measure
`Measure.infinitePi (fun _ : ℕ ↦ ensembleSpectralMeasure ρ_c)` governing independent identically
distributed Gaussian coherence-cell optical field realizations. -/
def iidEnsembleMeasure (ρ_c : ℝ) : Measure (ℕ → Plane2D) :=
  Measure.infinitePi (fun _ : ℕ ↦ ensembleSpectralMeasure ρ_c)

/-- Unfolding identity for `iidEnsembleMeasure`. -/
theorem iidEnsembleMeasure_def (ρ_c : ℝ) :
    iidEnsembleMeasure ρ_c = Measure.infinitePi (fun _ : ℕ ↦ ensembleSpectralMeasure ρ_c) := by
  unfold iidEnsembleMeasure; rfl

/-- Sequence of independent identically distributed Gaussian coherence-cell incident optical fields
`U_real(j, ω, r') = gaussianCellIncidentField ρ_c U_i (ω j) r'` on `ℕ → Plane2D`. -/
def iidGaussianCellEnsemble (ρ_c : ℝ) (U_i : Plane2D → ℂ) (j : ℕ)
    (ω : ℕ → Plane2D) (r' : Plane2D) : ℂ :=
  gaussianCellIncidentField ρ_c U_i (ω j) r'

/-- Unfolding identity for `iidGaussianCellEnsemble`. -/
theorem iidGaussianCellEnsemble_def (ρ_c : ℝ) (U_i : Plane2D → ℂ) :
    iidGaussianCellEnsemble ρ_c U_i = fun j ω r' ↦ gaussianCellIncidentField ρ_c U_i (ω j) r' := by
  unfold iidGaussianCellEnsemble; rfl

@[simp, grind =]
theorem iidGaussianCellEnsemble_apply (ρ_c : ℝ) (U_i : Plane2D → ℂ) (j : ℕ)
    (ω : ℕ → Plane2D) (r' : Plane2D) :
    iidGaussianCellEnsemble ρ_c U_i j ω r' = gaussianCellIncidentField ρ_c U_i (ω j) r' := by
  unfold iidGaussianCellEnsemble; rfl

private lemma iidGaussianCellEnsemble_eval (ρ_c : ℝ) (U_i : Plane2D → ℂ) (j : ℕ)
    (ω : ℕ → Plane2D) :
    iidGaussianCellEnsemble ρ_c U_i j ω = gaussianCellIncidentField ρ_c U_i (ω j) := by
  ext r'; exact iidGaussianCellEnsemble_apply ρ_c U_i j ω r'

/-- **Constructive i.i.d. Optical Realization Law of Large Numbers**: for any `ρ_c > 0` and
integrable aperture-weighted reflected field `r' ↦ h(r, r') (R_{φ_s} U_i)(r')`, `iidEnsembleMeasure`
is a probability measure on `ℕ → Plane2D` under which the `N`-realization empirical optical
detector intensity of `iidGaussianCellEnsemble ρ_c U_i` converges in mean-square as `N → ∞` both
to `ensembleDetectorIntensity` and to the SECT detector intensity under `unitGaussian2D ρ_c`. -/
theorem tendsto_iidGaussianCellEnsemble_mse_zero {ρ_c : ℝ} (hρ : 0 < ρ_c)
    (h : Plane2D → Plane2D → ℂ) (R : Plane2D → ℂ) (φ_s : Plane2D → ℝ)
    (U_i : Plane2D → ℂ) (r : Plane2D)
    (hw₁ : Integrable (fun r' ↦ h r r' * reflectionOp R φ_s U_i r')) :
    IsProbabilityMeasure (iidEnsembleMeasure ρ_c) ∧
      Tendsto
        (fun N : ℕ ↦
          ∫ ω, (empiricalPropagatedIntensity h R φ_s (iidGaussianCellEnsemble ρ_c U_i) N ω r -
              ensembleDetectorIntensity (ensembleSpectralMeasure ρ_c) h R φ_s
                (gaussianCellIncidentField ρ_c U_i) r) ^ 2 ∂(iidEnsembleMeasure ρ_c))
        atTop (𝓝 0) ∧
      Tendsto
        (fun N : ℕ ↦
          ∫ ω, (empiricalPropagatedIntensity h R φ_s (iidGaussianCellEnsemble ρ_c U_i) N ω r -
              (propagatedMutualCoherence h
                (encodedSurfaceMutualCoherence
                  (fun x y ↦ MeasureTheory.unitGaussian2D ρ_c (x - y)) R φ_s U_i) r r).re) ^ 2
            ∂(iidEnsembleMeasure ρ_c))
        atTop (𝓝 0) := by
  have := isProbabilityMeasure_ensembleSpectralMeasure hρ
  have hprob : IsProbabilityMeasure (iidEnsembleMeasure ρ_c) := by
    rw [iidEnsembleMeasure_def]; infer_instance
  let μ₁ : Measure Plane2D := ensembleSpectralMeasure ρ_c
  let P : Measure (ℕ → Plane2D) := iidEnsembleMeasure ρ_c
  let c : ℝ := 1 / (Real.sqrt (2 * Real.pi) * ρ_c)
  let w : Plane2D → ℂ := fun r' ↦ h r r' * reflectionOp R φ_s U_i r'
  let f : Plane2D → ℝ := fun ξ ↦
    propagatedRealizationIntensity h R φ_s (gaussianCellIncidentField ρ_c U_i ξ) r
  let m : ℝ := ∫ ξ, f ξ ∂μ₁
  let B : ℝ := c ^ 2 * (∫ r', ‖w r'‖) ^ 2
  have hf_eq : f = fun ξ ↦ c ^ 2 * ‖𝓕 w (-ξ)‖ ^ 2 := by
    ext ξ; exact propagatedRealizationIntensity_gaussianCellIncidentField ρ_c h R φ_s U_i r ξ
  have hf_cont : Continuous f := by
    rw [hf_eq]
    exact continuous_const.mul
      ((continuous_norm.comp (hw₁.continuous_fourier.comp continuous_neg)).pow 2)
  have hf_bound : ∀ ξ, ‖f ξ‖ ≤ B := fun ξ ↦ by
    have hnn : 0 ≤ f ξ := by dsimp only [f]; rw [propagatedRealizationIntensity_apply]; positivity
    rw [Real.norm_of_nonneg hnn]
    have hfn : f ξ = c ^ 2 * ‖𝓕 w (-ξ)‖ ^ 2 := congr_fun hf_eq ξ
    rw [hfn]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (Real.norm_fourier_le_integral_norm w (-ξ)) 2)
      (sq_nonneg c)
  have hf_int_μ₁ : Integrable f μ₁ :=
    Integrable.of_bound hf_cont.aestronglyMeasurable B (.of_forall hf_bound)
  have h_mem : ∀ j : ℕ, MemLp (fun ω : ℕ → Plane2D ↦ f (ω j)) 2 P := fun j ↦
    MemLp.of_bound (hf_cont.comp (continuous_apply j)).aestronglyMeasurable B
      (.of_forall fun ω ↦ hf_bound (ω j))
  have hm_eq : ensembleDetectorIntensity P h R φ_s (iidGaussianCellEnsemble ρ_c U_i 0) r = m := by
    rw [ensembleDetectorIntensity_apply]
    simp_rw [iidGaussianCellEnsemble_eval]
    have hmap : P.map (fun ω : ℕ → Plane2D ↦ ω 0) = μ₁ := by
      dsimp only [P, μ₁]; rw [iidEnsembleMeasure_def]
      exact Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ ensembleSpectralMeasure ρ_c) 0
    have hint_map := integral_map (μ := P) (measurable_pi_apply 0).aemeasurable
      hf_cont.aestronglyMeasurable
    rw [hmap] at hint_map
    exact hint_map.symm
  let g : Plane2D → ℝ := fun ξ ↦ f ξ - m
  have hg_cont : Continuous g := hf_cont.sub continuous_const
  have hg_zero : ∫ ξ, g ξ ∂μ₁ = 0 := by
    dsimp only [g]
    rw [integral_sub hf_int_μ₁ (integrable_const m), integral_const, probReal_univ, one_smul]
    exact sub_self m
  have h_cov : ∀ i j : ℕ, i ≠ j → ∫ ω, g (ω i) * g (ω j) ∂P = 0 := fun i j hij ↦ by
    have hmap : P.map (fun ω : ℕ → Plane2D ↦ (ω i, ω j)) = μ₁.prod μ₁ := by
      dsimp only [P, μ₁]; rw [iidEnsembleMeasure_def]
      exact Measure.infinitePi_map_eval_prod hij
    have hmeas_pair : Measurable (fun ω : ℕ → Plane2D ↦ (ω i, ω j)) :=
      (measurable_pi_apply i).prodMk (measurable_pi_apply j)
    have hcont_prod : Continuous (fun p : Plane2D × Plane2D ↦ g p.1 * g p.2) :=
      (hg_cont.comp continuous_fst).mul (hg_cont.comp continuous_snd)
    have hint := integral_map (μ := P) hmeas_pair.aemeasurable hcont_prod.aestronglyMeasurable
    rw [hmap] at hint
    calc (∫ ω, g (ω i) * g (ω j) ∂P)
        = ∫ p : Plane2D × Plane2D, g p.1 * g p.2 ∂(μ₁.prod μ₁) := hint.symm
      _ = (∫ ξ, g ξ ∂μ₁) * (∫ ξ, g ξ ∂μ₁) := MeasureTheory.integral_prod_mul g g
      _ = 0 := by rw [hg_zero, mul_zero]
  let V : ℝ := (B + |m|) ^ 2
  have h_var : ∀ j : ℕ, ∫ ω, (g (ω j)) ^ 2 ∂P ≤ V := fun j ↦ by
    have hpt : ∀ ω : ℕ → Plane2D, (g (ω j)) ^ 2 ≤ V := fun ω ↦ by
      have habs : |g (ω j)| ≤ B + |m| := by
        dsimp only [g]
        calc |f (ω j) - m| ≤ |f (ω j)| + |m| := abs_sub _ _
          _ = ‖f (ω j)‖ + |m| := by rw [Real.norm_eq_abs]
          _ ≤ B + |m| := add_le_add (hf_bound (ω j)) le_rfl
      calc (g (ω j)) ^ 2 = |g (ω j)| ^ 2 := (sq_abs _).symm
        _ ≤ (B + |m|) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) habs 2
    calc (∫ ω, (g (ω j)) ^ 2 ∂P)
        ≤ ∫ _ : ℕ → Plane2D, V ∂P :=
          integral_mono_of_nonneg (.of_forall fun _ ↦ sq_nonneg _) (integrable_const V)
            (.of_forall hpt)
      _ = V := by rw [integral_const, probReal_univ, one_smul]
  have hmse1 : Tendsto
      (fun N : ℕ ↦
        ∫ ω, (empiricalPropagatedIntensity h R φ_s (iidGaussianCellEnsemble ρ_c U_i) N ω r -
            m) ^ 2 ∂P)
      atTop (𝓝 0) := by
    have h0 := tendsto_empiricalPropagatedIntensity_mse_zero P h R φ_s
      (U_real := iidGaussianCellEnsemble ρ_c U_i) r (V := V)
      (fun j ↦ by dsimp only [f] at h_mem; simpa only [iidGaussianCellEnsemble_eval] using h_mem j)
      (fun i j hij ↦ by
        dsimp only [g, f] at h_cov
        simpa only [iidGaussianCellEnsemble_eval, hm_eq] using h_cov i j hij)
      (fun j ↦ by
        dsimp only [g, f] at h_var
        simpa only [iidGaussianCellEnsemble_eval, hm_eq] using h_var j)
    simpa only [hm_eq] using h0
  have hm_sect : m = (propagatedMutualCoherence h
      (encodedSurfaceMutualCoherence
        (fun x y ↦ MeasureTheory.unitGaussian2D ρ_c (x - y)) R φ_s U_i) r r).re :=
    ensembleDetectorIntensity_gaussianCellIncidentField_eq_sect hρ h R φ_s U_i r hw₁
  refine ⟨hprob, hmse1, ?_⟩
  simpa only [← hm_sect] using hmse1

/-! ### Section 4.2: Energy Conservation and Contraction -/

/-- Exact `L²(ℝ²)` optical energy conservation for `paraxialPropCLM z lam`:
`∫ r, ‖(paraxialPropCLM z lam u)(r)‖² = ∫ r, ‖u(r)‖²`. -/
theorem integral_norm_sq_paraxialPropCLM (z lam : ℝ)
    (u : Lp ℂ 2 (volume : Measure Plane2D)) :
    ∫ r, ‖(paraxialPropCLM z lam u : Plane2D → ℂ) r‖ ^ 2 =
      ∫ r, ‖(u : Plane2D → ℂ) r‖ ^ 2 := by
  rw [Lp.integral_norm_sq_eq_norm_sq, Lp.integral_norm_sq_eq_norm_sq, norm_paraxialPropCLM_apply]

/-- Pointwise Fresnel integral `L²` energy conservation: for `z > 0`, `λ > 0`, and
`U ∈ L¹(ℝ²; ℂ) ∩ L²(ℝ²; ℂ)`, `∫ r, ‖paraxialPropOp z lam U r‖² = ∫ r, ‖U r‖²`. -/
theorem integral_norm_sq_paraxialPropOp {z lam : ℝ} (hz : 0 < z) (hlam : 0 < lam)
    {U : Plane2D → ℂ} (hU₁ : Integrable U) (hU₂ : MemLp U 2) :
    ∫ r, ‖paraxialPropOp z lam U r‖ ^ 2 = ∫ r, ‖U r‖ ^ 2 := by
  have h_lhs : ∫ r, ‖paraxialPropOp z lam U r‖ ^ 2 =
      ∫ r, ‖(paraxialPropCLM z lam (hU₂.toLp U) : Plane2D → ℂ) r‖ ^ 2 := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_paraxialPropCLM_toLp hz hlam hU₁ hU₂] with r hr; rw [hr]
  have h_rhs : ∫ r, ‖(hU₂.toLp U : Plane2D → ℂ) r‖ ^ 2 = ∫ r, ‖U r‖ ^ 2 := by
    refine integral_congr_ae ?_; filter_upwards [hU₂.coeFn_toLp] with r hr; rw [hr]
  rw [h_lhs, integral_norm_sq_paraxialPropCLM, h_rhs]

/-- Pointwise multiplication of `u ∈ L²(ℝ²; ℂ)` by the continuous unit-modulus spatial character
`r ↦ Real.fourierChar (-⟪ξ, r⟫_ℝ)` remains in `L²(ℝ²; ℂ)`. -/
theorem memLp_fourierPhase_mul_two (ξ : Plane2D)
    (u : Lp ℂ 2 (volume : Measure Plane2D)) :
    MemLp (fun r : Plane2D ↦ (Real.fourierChar (-⟪ξ, r⟫_ℝ) : ℂ) * (u : Plane2D → ℂ) r)
      2 (volume : Measure Plane2D) := by
  have hcont : Continuous (fun r : Plane2D ↦ (Real.fourierChar (-⟪ξ, r⟫_ℝ) : ℂ)) :=
    (continuous_subtype_val.comp Real.continuous_fourierChar).comp
      (continuous_const.inner continuous_id).neg
  have hmeas : AEStronglyMeasurable
      (fun r : Plane2D ↦ (Real.fourierChar (-⟪ξ, r⟫_ℝ) : ℂ) * (u : Plane2D → ℂ) r) volume :=
    hcont.aestronglyMeasurable.mul (Lp.aestronglyMeasurable u)
  refine (memLp_two_iff_integrable_sq_norm hmeas).2 ?_
  refine ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable u)).1 (Lp.memLp u)).congr
    (Eventually.of_forall fun r ↦ ?_)
  dsimp only
  rw [norm_mul, Circle.norm_coe, one_mul]

/-- Fourier-modulated `L²(ℝ²; ℂ)` coherent mode `r ↦ exp(-2π i ⟪ξ, r⟫) u(r)` at spatial frequency
`ξ ∈ ℝ²`. -/
def modulatedMode (ξ : Plane2D) (u : Lp ℂ 2 (volume : Measure Plane2D)) :
    Lp ℂ 2 (volume : Measure Plane2D) :=
  (memLp_fourierPhase_mul_two ξ u).toLp
    (fun r : Plane2D ↦ (Real.fourierChar (-⟪ξ, r⟫_ℝ) : ℂ) * (u : Plane2D → ℂ) r)

/-- Unfolding identity for `modulatedMode`. -/
theorem modulatedMode_def (ξ : Plane2D) (u : Lp ℂ 2 (volume : Measure Plane2D)) :
    modulatedMode ξ u =
      (memLp_fourierPhase_mul_two ξ u).toLp
        (fun r : Plane2D ↦ (Real.fourierChar (-⟪ξ, r⟫_ℝ) : ℂ) * (u : Plane2D → ℂ) r) := by
  unfold modulatedMode; rfl

/-- Almost-everywhere evaluation of `modulatedMode ξ u`. -/
theorem coeFn_modulatedMode (ξ : Plane2D) (u : Lp ℂ 2 (volume : Measure Plane2D)) :
    (modulatedMode ξ u : Plane2D → ℂ) =ᵐ[volume]
      fun r : Plane2D ↦ (Real.fourierChar (-⟪ξ, r⟫_ℝ) : ℂ) * (u : Plane2D → ℂ) r := by
  rw [modulatedMode_def]; exact (memLp_fourierPhase_mul_two ξ u).coeFn_toLp

/-- Unit-modulus spatial phase modulation preserves the `L²(ℝ²; ℂ)` norm:
`‖modulatedMode ξ u‖ = ‖u‖`. -/
theorem norm_modulatedMode (ξ : Plane2D) (u : Lp ℂ 2 (volume : Measure Plane2D)) :
    ‖modulatedMode ξ u‖ = ‖u‖ := by
  rw [Lp.norm_def, Lp.norm_def]; congr 1
  refine eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) ?_
  filter_upwards [coeFn_modulatedMode ξ u] with r hr; rw [hr, norm_mul, Circle.norm_coe, one_mul]

/-- Every Fourier-modulated coherent mode `modulatedMode ξ u` preserves exact `L²` optical energy
under paraxial Fresnel propagation: `‖paraxialPropCLM z lam (modulatedMode ξ u)‖² = ‖u‖²`. -/
theorem norm_sq_paraxialPropCLM_modulatedMode (z lam : ℝ) (ξ : Plane2D)
    (u : Lp ℂ 2 (volume : Measure Plane2D)) :
    ‖paraxialPropCLM z lam (modulatedMode ξ u)‖ ^ 2 = ‖u‖ ^ 2 := by
  rw [norm_paraxialPropCLM_apply, norm_modulatedMode]

/-- **Mutual-Coherence Coherent-Mode Energy Conservation**: for any normalized spectral density
`g : ℝ² → ℝ` (`g ∈ L¹`, `g ≥ 0`, `∫ ξ, g ξ = 1`, whose Bochner--Fourier surface kernel
`K_g = fourierSpectrumKernel g` has unit diagonal `K_g(r, r) = 1`), the `g`-weighted ensemble of
propagated coherent modes is integrable, pointwise nonnegative, and conserves total `L²` energy:
`∫ ξ, g ξ * (∫ r, ‖paraxialPropCLM z lam (modulatedMode ξ u) r‖²) = ∫ r, ‖u r‖²`. -/
theorem integral_mode_energy_paraxialPropCLM {g : Plane2D → ℝ}
    (hg : Integrable g) (hg_nonneg : ∀ ξ, 0 ≤ g ξ) (hg_one : ∫ ξ, g ξ = 1)
    (z lam : ℝ) (u : Lp ℂ 2 (volume : Measure Plane2D)) :
    Integrable
        (fun ξ ↦ g ξ * ∫ r, ‖(paraxialPropCLM z lam (modulatedMode ξ u) : Plane2D → ℂ) r‖ ^ 2) ∧
      (∀ ξ, 0 ≤ g ξ * ∫ r, ‖(paraxialPropCLM z lam (modulatedMode ξ u) : Plane2D → ℂ) r‖ ^ 2) ∧
      (∫ ξ, g ξ * ∫ r, ‖(paraxialPropCLM z lam (modulatedMode ξ u) : Plane2D → ℂ) r‖ ^ 2) =
        ∫ r, ‖(u : Plane2D → ℂ) r‖ ^ 2 := by
  have hmode_eq : ∀ ξ : Plane2D,
      (∫ r, ‖(paraxialPropCLM z lam (modulatedMode ξ u) : Plane2D → ℂ) r‖ ^ 2) =
        ∫ r, ‖(u : Plane2D → ℂ) r‖ ^ 2 := fun ξ ↦ by
    rw [Lp.integral_norm_sq_eq_norm_sq, norm_sq_paraxialPropCLM_modulatedMode,
      ← Lp.integral_norm_sq_eq_norm_sq]
  simp_rw [hmode_eq]
  refine ⟨hg.mul_const _, fun ξ ↦ mul_nonneg (hg_nonneg ξ) (integral_nonneg fun _ ↦ sq_nonneg _),
    ?_⟩
  rw [integral_mul_const, hg_one, one_mul]

/-- Surface total-intensity conservation for any unit-diagonal surface coherence kernel
`K_S` (`∀ r, K_S r r = 1`): `∫ r, Re(surfaceMutualCoherence K_S (coherentMutualCoherence U) r r)`
equals `∫ r, ‖U r‖²`. -/
theorem integral_re_surfaceMutualCoherence_diag {K_S : Plane2D → Plane2D → ℂ}
    (hdiag : ∀ r, K_S r r = 1) (U : Plane2D → ℂ) :
    (∫ r, (surfaceMutualCoherence K_S (coherentMutualCoherence U) r r).re) =
      ∫ r, ‖U r‖ ^ 2 := by
  refine integral_congr_ae (Eventually.of_forall fun r ↦ ?_)
  dsimp only
  rw [surfaceMutualCoherence_apply, hdiag r, one_mul, coherentMutualCoherence_diag,
    Complex.ofReal_re]

/-- Specialization of surface total-intensity conservation to
`MeasureTheory.fourierSpectrumKernel g` when `∫ ξ, g ξ = 1`. -/
theorem integral_re_surfaceMutualCoherence_fourierSpectrumKernel {g : Plane2D → ℝ}
    (hg_one : ∫ ξ, g ξ = 1) (U : Plane2D → ℂ) :
    (∫ r, (surfaceMutualCoherence (MeasureTheory.fourierSpectrumKernel g)
        (coherentMutualCoherence U) r r).re) =
      ∫ r, ‖U r‖ ^ 2 :=
  integral_re_surfaceMutualCoherence_diag
    (fun r ↦ by rw [MeasureTheory.fourierSpectrumKernel_diag, hg_one]; simp) U

/-- **Field-Operator `L²` Energy Contraction**: for any stationary surface kernel
`k_S ∈ L¹(ℝ²; ℂ)` satisfying the Schur normalization `∫ y, ‖k_S y‖ ≤ 1`, the combined operator
`stationaryTotalCLM` never amplifies total `L²` field energy:
`∫ r, ‖(stationaryTotalCLM z lam k_S hk_S u)(r)‖² ≤ ∫ r, ‖u(r)‖²`. -/
theorem integral_norm_sq_stationaryTotalCLM_le (z lam : ℝ) {k_S : Plane2D → ℂ}
    (hk_S : Integrable k_S) (hSchur : ∫ y, ‖k_S y‖ ≤ 1)
    (u : Lp ℂ 2 (volume : Measure Plane2D)) :
    ∫ r, ‖(stationaryTotalCLM z lam k_S hk_S u : Plane2D → ℂ) r‖ ^ 2 ≤
      ∫ r, ‖(u : Plane2D → ℂ) r‖ ^ 2 := by
  rw [Lp.integral_norm_sq_eq_norm_sq, Lp.integral_norm_sq_eq_norm_sq,
    stationaryTotalCLM_apply, norm_paraxialPropCLM_apply, stationarySurfaceCLM_def]
  exact pow_le_pow_left₀ (norm_nonneg _)
    ((MeasureTheory.norm_kernelConvOp_L2_le k_S hk_S u).trans
      (mul_le_of_le_one_left (norm_nonneg u) hSchur)) 2

/-! ### Section 4.3: Operational Properties (Linearity, Uniform Intensity, Spectral Bounds) -/

/-- Pointwise `ℂ`-linearity of the integral surface coherence operator `surfaceCoherenceOp`. -/
theorem surfaceCoherenceOp_linear (K_S : Plane2D → Plane2D → ℂ) (a b : ℂ)
    {U₁ U₂ : Plane2D → ℂ} {r : Plane2D}
    (h₁ : Integrable (fun r' ↦ K_S r r' * U₁ r'))
    (h₂ : Integrable (fun r' ↦ K_S r r' * U₂ r')) :
    surfaceCoherenceOp K_S (a • U₁ + b • U₂) r =
      a * surfaceCoherenceOp K_S U₁ r + b * surfaceCoherenceOp K_S U₂ r := by
  rw [surfaceCoherenceOp_apply, surfaceCoherenceOp_apply, surfaceCoherenceOp_apply]
  have hpt : (fun r' ↦ K_S r r' * (a • U₁ + b • U₂) r') =
      fun r' ↦ a * (K_S r r' * U₁ r') + b * (K_S r r' * U₂ r') := by
    ext r'; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [hpt, integral_add (h₁.const_mul a) (h₂.const_mul b), integral_const_mul, integral_const_mul]

/-- Pointwise `ℂ`-linearity of the paraxial Fresnel integral operator `paraxialPropOp` under
kernel-field product integrability. -/
theorem paraxialPropOp_linear (z lam : ℝ) (a b : ℂ)
    {U₁ U₂ : Plane2D → ℂ} {r : Plane2D}
    (h₁ : Integrable (fun r' ↦ paraxialFresnelKernel z lam r r' * U₁ r'))
    (h₂ : Integrable (fun r' ↦ paraxialFresnelKernel z lam r r' * U₂ r')) :
    paraxialPropOp z lam (a • U₁ + b • U₂) r =
      a * paraxialPropOp z lam U₁ r + b * paraxialPropOp z lam U₂ r := by
  rw [paraxialPropOp_apply, paraxialPropOp_apply, paraxialPropOp_apply]
  have hpt : (fun r' ↦ paraxialFresnelKernel z lam r r' * (a • U₁ + b • U₂) r') =
      fun r' ↦ a * (paraxialFresnelKernel z lam r r' * U₁ r') +
        b * (paraxialFresnelKernel z lam r r' * U₂ r') := by
    ext r'; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [hpt, integral_add (h₁.const_mul a) (h₂.const_mul b), integral_const_mul, integral_const_mul]

/-- Pointwise `ℂ`-linearity of the combined integral coherence operator `totalCoherenceOp`. -/
theorem totalCoherenceOp_linear (h K_S : Plane2D → Plane2D → ℂ) (a b : ℂ)
    {U₁ U₂ : Plane2D → ℂ} {r : Plane2D}
    (h₁ : Integrable (fun r' ↦ totalCoherenceKernel h K_S r r' * U₁ r'))
    (h₂ : Integrable (fun r' ↦ totalCoherenceKernel h K_S r r' * U₂ r')) :
    totalCoherenceOp h K_S (a • U₁ + b • U₂) r =
      a * totalCoherenceOp h K_S U₁ r + b * totalCoherenceOp h K_S U₂ r := by
  rw [totalCoherenceOp_apply, totalCoherenceOp_apply, totalCoherenceOp_apply]
  have hpt : (fun r' ↦ totalCoherenceKernel h K_S r r' * (a • U₁ + b • U₂) r') =
      fun r' ↦ a * (totalCoherenceKernel h K_S r r' * U₁ r') +
        b * (totalCoherenceKernel h K_S r r' * U₂ r') := by
    ext r'; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [hpt, integral_add (h₁.const_mul a) (h₂.const_mul b), integral_const_mul, integral_const_mul]

/-- Continuous `ℂ`-linearity of `stationarySurfaceCLM` on `L²(ℝ²; ℂ)`. -/
theorem stationarySurfaceCLM_linear {k_S : Plane2D → ℂ} (hk_S : Integrable k_S)
    (a b : ℂ) (u₁ u₂ : Lp ℂ 2 (volume : Measure Plane2D)) :
    stationarySurfaceCLM k_S hk_S (a • u₁ + b • u₂) =
      a • stationarySurfaceCLM k_S hk_S u₁ + b • stationarySurfaceCLM k_S hk_S u₂ := by
  rw [map_add, map_smul, map_smul]

/-- Continuous `ℂ`-linearity of `paraxialPropCLM` on `L²(ℝ²; ℂ)`. -/
theorem paraxialPropCLM_linear (z lam : ℝ) (a b : ℂ) (u₁ u₂ : Lp ℂ 2 (volume : Measure Plane2D)) :
    paraxialPropCLM z lam (a • u₁ + b • u₂) =
      a • paraxialPropCLM z lam u₁ + b • paraxialPropCLM z lam u₂ := by
  rw [map_add, map_smul, map_smul]

/-- Continuous `ℂ`-linearity of `stationaryTotalCLM` on `L²(ℝ²; ℂ)`. -/
theorem stationaryTotalCLM_linear (z lam : ℝ) {k_S : Plane2D → ℂ} (hk_S : Integrable k_S)
    (a b : ℂ) (u₁ u₂ : Lp ℂ 2 (volume : Measure Plane2D)) :
    stationaryTotalCLM z lam k_S hk_S (a • u₁ + b • u₂) =
      a • stationaryTotalCLM z lam k_S hk_S u₁ + b • stationaryTotalCLM z lam k_S hk_S u₂ := by
  rw [map_add, map_smul, map_smul]

/-- Action of `stationarySurfaceOp k_S` on a spatially uniform field `fun _ ↦ U₀`: by Lebesgue
translation invariance, `(k_S * U₀)(r) = (∫ u, k_S u) * U₀` at every transverse point `r`. -/
theorem stationarySurfaceOp_const (k_S : Plane2D → ℂ) (U₀ : ℂ) (r : Plane2D) :
    stationarySurfaceOp k_S (fun _ ↦ U₀) r = (∫ u, k_S u) * U₀ := by
  rw [stationarySurfaceOp_apply, integral_mul_const, integral_sub_left_eq_self k_S volume r]

/-- **Conservation of Regional Average Intensity for Spatially Uniform Fields**: whenever
`‖∫ u, k_S u‖ = 1` (e.g. `unitGaussian2D ρ_c` for `ρ_c ≠ 0`), `stationarySurfaceOp k_S` preserves
average intensity on every region `A ⊆ ℝ²`. -/
theorem averageIntensity_stationarySurfaceOp_const {k_S : Plane2D → ℂ}
    (hnorm : ‖∫ u, k_S u‖ = 1) (U₀ : ℂ) (A : Set Plane2D) :
    (1 / volume.real A) * (∫ r in A, ‖stationarySurfaceOp k_S (fun _ ↦ U₀) r‖ ^ 2) =
      (1 / volume.real A) * (∫ _r in A, ‖U₀‖ ^ 2) := by
  congr 1; refine integral_congr_ae (Eventually.of_forall fun r ↦ ?_)
  dsimp only; rw [stationarySurfaceOp_const, norm_mul, hnorm, one_mul]

/-- Explicit evaluation of the conserved regional average intensity on any region `A ⊆ ℝ²` of
finite positive area `0 < volume.real A`. -/
theorem averageIntensity_stationarySurfaceOp_const_eq_norm_sq {k_S : Plane2D → ℂ}
    (hnorm : ‖∫ u, k_S u‖ = 1) (U₀ : ℂ) {A : Set Plane2D} (hA : 0 < volume.real A) :
    (1 / volume.real A) * (∫ r in A, ‖stationarySurfaceOp k_S (fun _ ↦ U₀) r‖ ^ 2) =
      ‖U₀‖ ^ 2 := by
  rw [averageIntensity_stationarySurfaceOp_const hnorm U₀ A, setIntegral_const, smul_eq_mul]
  have hne : volume.real A ≠ 0 := hA.ne'; field_simp [hne]

/-- **Spectral Bounds for `stationarySurfaceCLM`**: if `k_S ∈ L¹(ℝ²; ℂ)` is Hermitian-symmetric
(`conj(k_S(-u)) = k_S(u)`), has nonnegative real Fourier spectrum (`0 ≤ Re(𝓕 k_S ξ)`), and
satisfies the Schur bound `∫ y, ‖k_S y‖ ≤ 1`, then every `L²` eigenvalue `μ` of
`stationarySurfaceCLM k_S hk_S` is real and satisfies `0 ≤ μ.re ≤ 1`. -/
theorem eigenvalue_bounds_stationarySurfaceCLM {k_S : Plane2D → ℂ} (hk_S : Integrable k_S)
    (hHerm : ∀ u, starRingEnd ℂ (k_S (-u)) = k_S u)
    (hPSD : ∀ ξ, 0 ≤ (𝓕 k_S ξ).re) (hSchur : ∫ y, ‖k_S y‖ ≤ 1)
    {u : Lp ℂ 2 (volume : Measure Plane2D)} (hu : u ≠ 0) {μ : ℂ}
    (heig : stationarySurfaceCLM k_S hk_S u = μ • u) :
    μ.im = 0 ∧ 0 ≤ μ.re ∧ μ.re ≤ 1 := by
  rw [stationarySurfaceCLM_def] at heig
  exact MeasureTheory.eigenvalue_bounds_of_posSemidef_schur hk_S hHerm hPSD hSchur hu heig

/-- Operator-norm contraction `‖stationaryTotalCLM z lam k_S hk_S‖ ≤ 1` whenever
`∫ y, ‖k_S y‖ ≤ 1`. -/
theorem opNorm_stationaryTotalCLM_le_one (z lam : ℝ) {k_S : Plane2D → ℂ}
    (hk_S : Integrable k_S) (hSchur : ∫ y, ‖k_S y‖ ≤ 1) :
    ‖stationaryTotalCLM z lam k_S hk_S‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ ?_
  rw [stationaryTotalCLM_apply, norm_paraxialPropCLM_apply, stationarySurfaceCLM_def, one_mul]
  exact (MeasureTheory.norm_kernelConvOp_L2_le k_S hk_S u).trans
    (mul_le_of_le_one_left (norm_nonneg u) hSchur)

/-- Every `L²` eigenvalue `μ` of the combined operator `stationaryTotalCLM z lam k_S hk_S`
satisfies `‖μ‖ ≤ 1` whenever `∫ y, ‖k_S y‖ ≤ 1`. -/
theorem eigenvalue_norm_stationaryTotalCLM_le_one (z lam : ℝ) {k_S : Plane2D → ℂ}
    (hk_S : Integrable k_S) (hSchur : ∫ y, ‖k_S y‖ ≤ 1)
    {u : Lp ℂ 2 (volume : Measure Plane2D)} (hu : u ≠ 0) {μ : ℂ}
    (heig : stationaryTotalCLM z lam k_S hk_S u = μ • u) :
    ‖μ‖ ≤ 1 := by
  have hnorm := congrArg norm heig; rw [norm_smul] at hnorm
  have hle : ‖μ‖ * ‖u‖ ≤ 1 * ‖u‖ := by
    rw [← hnorm, one_mul]
    exact ((stationaryTotalCLM z lam k_S hk_S).le_opNorm u).trans
      (mul_le_of_le_one_left (norm_nonneg u) (opNorm_stationaryTotalCLM_le_one z lam hk_S hSchur))
  exact le_of_mul_le_mul_right hle (norm_pos_iff.mpr hu)

private lemma adjoint_comp_eq_of_isometry
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (P S : H →L[ℂ] H) (hP : ∀ x y, inner ℂ (P x) (P y) = inner ℂ x y) :
    (P.comp S).adjoint.comp (P.comp S) = S.adjoint.comp S := by
  apply ContinuousLinearMap.ext; intro v
  refine ext_inner_left ℂ fun u ↦ ?_
  have h1 : inner ℂ u (((P.comp S).adjoint.comp (P.comp S)) v) = inner ℂ (S u) (S v) := by
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hP]
  have h2 : inner ℂ u ((S.adjoint.comp S) v) = inner ℂ (S u) (S v) := by
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]
  exact h1.trans h2.symm

private lemma eigenvalue_bounds_adjoint_comp_of_opNorm_le_one
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {T : H →L[ℂ] H} (hT : ‖T‖ ≤ 1) {u : H} (hu : u ≠ 0) {μ : ℂ}
    (heig : (T.adjoint.comp T) u = μ • u) :
    μ.im = 0 ∧ 0 ≤ μ.re ∧ μ.re ≤ 1 := by
  have h_lhs : inner ℂ u ((T.adjoint.comp T) u) = μ * ((‖u‖ ^ 2 : ℝ) : ℂ) := by
    rw [heig, inner_smul_right, inner_self_eq_norm_sq_to_K]; push_cast; rfl
  have h_rhs : inner ℂ u ((T.adjoint.comp T) u) = ((‖T u‖ ^ 2 : ℝ) : ℂ) := by
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
      inner_self_eq_norm_sq_to_K]; push_cast; rfl
  have h_eq : μ * ((‖u‖ ^ 2 : ℝ) : ℂ) = ((‖T u‖ ^ 2 : ℝ) : ℂ) := h_lhs.symm.trans h_rhs
  have hu_pos : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu)
  have him : μ.im = 0 := by
    have h0 := congrArg Complex.im h_eq
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add] at h0
    exact (mul_eq_zero.mp h0).resolve_right hu_pos.ne'
  have hre : μ.re * ‖u‖ ^ 2 = ‖T u‖ ^ 2 := by
    have h0 := congrArg Complex.re h_eq
    simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] using h0
  have hTu_le : ‖T u‖ ^ 2 ≤ ‖u‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _)
      ((T.le_opNorm u).trans (mul_le_of_le_one_left (norm_nonneg u) hT)) 2
  exact ⟨him, by nlinarith [sq_nonneg ‖T u‖], by nlinarith⟩

/-- Normal-modulus identity `C_tot† ∘ C_tot = C_S† ∘ C_S` on `L²(ℝ²; ℂ)`: unitary paraxial Fresnel
propagation cancels out of the self-adjoint squared-modulus operator. -/
theorem adjoint_comp_stationaryTotalCLM (z lam : ℝ) {k_S : Plane2D → ℂ}
    (hk_S : Integrable k_S) :
    (stationaryTotalCLM z lam k_S hk_S).adjoint.comp (stationaryTotalCLM z lam k_S hk_S) =
      (stationarySurfaceCLM k_S hk_S).adjoint.comp (stationarySurfaceCLM k_S hk_S) := by
  rw [stationaryTotalCLM_def]
  exact adjoint_comp_eq_of_isometry (paraxialPropCLM z lam) (stationarySurfaceCLM k_S hk_S)
    (inner_paraxialPropCLM_apply z lam)

/-- Every `L²` eigenvalue `μ` of the self-adjoint squared-modulus operator
`(stationaryTotalCLM z lam k_S hk_S)† ∘ (stationaryTotalCLM z lam k_S hk_S)` is real and satisfies
`0 ≤ μ.re ≤ 1` whenever `∫ y, ‖k_S y‖ ≤ 1`. -/
theorem eigenvalue_bounds_adjoint_comp_stationaryTotalCLM (z lam : ℝ) {k_S : Plane2D → ℂ}
    (hk_S : Integrable k_S) (hSchur : ∫ y, ‖k_S y‖ ≤ 1)
    {u : Lp ℂ 2 (volume : Measure Plane2D)} (hu : u ≠ 0) {μ : ℂ}
    (heig : ((stationaryTotalCLM z lam k_S hk_S).adjoint.comp
        (stationaryTotalCLM z lam k_S hk_S)) u = μ • u) :
    μ.im = 0 ∧ 0 ≤ μ.re ∧ μ.re ≤ 1 :=
  eigenvalue_bounds_adjoint_comp_of_opNorm_le_one
    (opNorm_stationaryTotalCLM_le_one z lam hk_S hSchur) hu heig

end Papers.arxiv_2505_17754

end
