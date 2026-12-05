module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianhong Zhao, "A finite dimensional trace
   formula", arXiv:2505.14947 (v1), https://arxiv.org/abs/2505.14947. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Module.Submodule.EqLocus
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Complex.Poisson
public import Mathlib.Analysis.Distribution.TemperedDistribution
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.Dynamics.BirkhoffSum.Average
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Papers.arxiv_2505_14947.Defs
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.Fourier.PoissonSummation
import Mathlib.Analysis.InnerProductSpace.MeanErgodic
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.MeasureTheory.Integral.CircleAverage
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Complex.Poisson.Integral

/-!
# Poisson Summation and Von Neumann's Ergodic Theorem for Unitary Matrices

This module proves the one-dimensional analytic and distributional foundations for Tianhong Zhao,
*A finite dimensional trace formula* (`arXiv:2505.14947v1`):

* the complex Abel–Poisson kernel identity on `S¹` (`∑_{m ∈ ℤ} t^{|m|} z^m = (1 - t²) / |t - z|²`)
  for `|t| < 1` and `‖z‖ = 1`;
* the Abel–Poisson circle Dirac delta limit on `S¹` via `TauCeti.tendsto_planarPoissonIntegral`
  and the Fourier-summable circle Poisson summation theorem;
* the line Poisson summation formula and `δ(e^{2π i t} - 1)` pullback identity in `𝓢(ℝ, ℂ)` and
  `𝓢'(ℝ, ℂ)`;
* Von Neumann's mean ergodic theorem for finite-dimensional unitary matrices (symmetric averages
  `(2N)⁻¹ ∑_{m=-N}^N U^m` and `(2N + 1)⁻¹ ∑_{m=-N}^N U^m` converging to `fixedProjMatrix U`)
  bridged to `ContinuousLinearMap.tendsto_birkhoffAverage_orthogonalProjection`, together with
  characterizations of `fixedProjMatrix U = 0` via the absence of eigenvalue `1`,
  `det(U - I) ≠ 0`, and `charpoly`.

## Main declarations

* `Papers.«arxiv-2505.14947».summable_real_pow_abs_mul_zpow`
* `Papers.«arxiv-2505.14947».poissonKernel_zero_ofReal_eq`
* `Papers.«arxiv-2505.14947».tsum_real_pow_abs_mul_zpow_eq`
* `Papers.«arxiv-2505.14947».tsum_real_pow_abs_mul_zpow_eq_poissonKernel`
* `Papers.«arxiv-2505.14947».tendsto_tsum_pow_abs_mul_of_summable`
* `Papers.«arxiv-2505.14947».tendsto_poissonKernel_circleIntegral_of_continuousOn`
* `Papers.«arxiv-2505.14947».tendsto_integral_poissonKernel_mul_circle`
* `Papers.«arxiv-2505.14947».tendsto_integral_poissonKernel_mul_periodic`
* `Papers.«arxiv-2505.14947».theorem_2_1_circle_fourier`
* `Papers.«arxiv-2505.14947».summable_schwartz_int`
* `Papers.«arxiv-2505.14947».summable_integral_cexp_two_pi_mul_schwartz`
* `Papers.«arxiv-2505.14947».poissonSummation_line_schwartz`
* `Papers.«arxiv-2505.14947».poissonPullback_line_schwartz`
* `Papers.«arxiv-2505.14947».poissonSummation_line_temperedDist`
* `Papers.«arxiv-2505.14947».poissonPullback_line_temperedDist`
* `Papers.«arxiv-2505.14947».eqLocus_toEuclideanCLM_one_eq_fixedSubspace`
* `Papers.«arxiv-2505.14947».orthogonalProjectionOnto_fixedSubspace_eq_fixedSpaceProj`
* `Papers.«arxiv-2505.14947».fixedSubspace_conjTranspose_eq_of_mem_unitaryGroup`
* `Papers.«arxiv-2505.14947».tendsto_birkhoffAverage_unitary_toEuclideanCLM`
* `Papers.«arxiv-2505.14947».tendsto_symmetricAverage_unitary_toEuclideanCLM`
* `Papers.«arxiv-2505.14947».tendsto_symmetricAverage_two_mul_unitary_toEuclideanCLM`
* `Papers.«arxiv-2505.14947».tendsto_symmetricAverage_unitary_matrix`
* `Papers.«arxiv-2505.14947».tendsto_symmetricAverage_two_mul_add_one_unitary_matrix`
* `Papers.«arxiv-2505.14947».tendsto_trace_symmetricAverage_unitary`
* `Papers.«arxiv-2505.14947».fixedProjMatrix_eq_zero_iff_not_hasEigenvalue_one`
* `Papers.«arxiv-2505.14947».fixedProjMatrix_eq_zero_iff_det_sub_one_ne_zero`
* `Papers.«arxiv-2505.14947».fixedProjMatrix_eq_zero_iff_not_isRoot_charpoly_one`
* `Papers.«arxiv-2505.14947».fixedProjMatrix_eq_zero_iff_not_mem_spectrum_one`

## Source correspondence

* `document.tex` (`arXiv:2505.14947v1`):
  Section 2, Theorem 2.1 and line Poisson summation (lines 111–124), and Von Neumann's mean
  ergodic theorem for unitary matrices (lines 131–139).

## Formalization notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory SchwartzMap
open scoped FourierTransform Matrix InnerProductSpace Topology

namespace Papers.arxiv_2505_14947

section CirclePoissonKernel

private lemma hasSum_int_of_hasSum_nat_and_negSucc {G : Type*} [AddCommGroup G]
    [TopologicalSpace G] [IsTopologicalAddGroup G] {f : ℤ → G} {s₁ s₂ : G}
    (h₁ : HasSum (fun k : ℕ ↦ f k) s₁) (h₂ : HasSum (fun k : ℕ ↦ f (Int.negSucc k)) s₂) :
    HasSum f (s₁ + s₂) := by
  classical
  let f₁ : ℤ → G := fun m ↦ if 0 ≤ m then f m else 0
  let f₂ : ℤ → G := fun m ↦ if m < 0 then f m else 0
  have hf₁_comp : f₁ ∘ Int.ofNat = fun k : ℕ ↦ f k := by
    ext k
    simp [f₁]
  have hf₂_comp : f₂ ∘ Int.negSucc = fun k : ℕ ↦ f (Int.negSucc k) := by
    ext k
    simp [f₂, Int.negSucc_lt_zero]
  have hf₁ : HasSum f₁ s₁ := by
    rw [← Function.Injective.hasSum_iff Int.ofNat_injective (fun m hm ↦ by
      simp only [f₁]
      rw [ite_eq_right]
      intro hm0
      exact (hm ⟨m.toNat, Int.toNat_of_nonneg hm0⟩).elim)]
    rw [hf₁_comp]
    exact h₁
  have hf₂ : HasSum f₂ s₂ := by
    rw [← Function.Injective.hasSum_iff (fun a b h ↦ Int.negSucc.inj h) (fun m hm ↦ by
      simp only [f₂]
      rw [ite_eq_right]
      intro hm0
      exact (hm ⟨(-m).toNat - 1, by omega⟩).elim)]
    rw [hf₂_comp]
    exact h₂
  have hsum := hf₁.add hf₂
  convert hsum using 1
  ext m
  by_cases hm : 0 ≤ m
  · have hnot : ¬ m < 0 := not_lt.mpr hm
    simp [f₁, f₂, hm, hnot]
  · have hlt : m < 0 := lt_of_not_ge hm
    simp [f₁, f₂, hm, hlt]

private lemma norm_ofReal_mul_lt_one {t : ℝ} (ht : |t| < 1) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖(t : ℂ) * z‖ < 1 := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hz, mul_one]
  exact ht

private lemma hasSum_real_pow_abs_mul_zpow {t : ℝ} (ht : |t| < 1) {z : ℂ} (hz : ‖z‖ = 1) :
    HasSum (fun m : ℤ ↦ (t ^ m.natAbs : ℂ) * z ^ m)
      ((1 - (t : ℂ) * z)⁻¹ + ((t : ℂ) * z⁻¹) * (1 - (t : ℂ) * z⁻¹)⁻¹) := by
  have hzinv : ‖z⁻¹‖ = 1 := by simp [hz]
  have h1 : HasSum (fun k : ℕ ↦ ((t : ℂ) * z) ^ k) (1 - (t : ℂ) * z)⁻¹ :=
    hasSum_geometric_of_norm_lt_one (norm_ofReal_mul_lt_one ht hz)
  have h2_base : HasSum (fun k : ℕ ↦ ((t : ℂ) * z⁻¹) ^ k) (1 - (t : ℂ) * z⁻¹)⁻¹ :=
    hasSum_geometric_of_norm_lt_one (norm_ofReal_mul_lt_one ht hzinv)
  have h2 : HasSum (fun k : ℕ ↦ ((t : ℂ) * z⁻¹) * ((t : ℂ) * z⁻¹) ^ k)
      (((t : ℂ) * z⁻¹) * (1 - (t : ℂ) * z⁻¹)⁻¹) := h2_base.mul_left _
  have h1' : HasSum (fun k : ℕ ↦ (t ^ (k : ℤ).natAbs : ℂ) * z ^ (k : ℤ))
      (1 - (t : ℂ) * z)⁻¹ := by
    convert h1 using 1
    ext k
    simp [mul_pow]
  have h2' : HasSum (fun k : ℕ ↦ (t ^ (Int.negSucc k).natAbs : ℂ) * z ^ (Int.negSucc k))
      (((t : ℂ) * z⁻¹) * (1 - (t : ℂ) * z⁻¹)⁻¹) := by
    convert h2 using 1
    ext k
    simp [Int.natAbs_negSucc, zpow_negSucc, inv_pow, mul_pow, pow_succ']
    ring
  exact hasSum_int_of_hasSum_nat_and_negSucc h1' h2'

/-- For `|t| < 1` and `‖z‖ = 1`, the doubly-infinite series `∑ m : ℤ, t^{|m|} z^m` is
summable. -/
theorem summable_real_pow_abs_mul_zpow {t : ℝ} (ht : |t| < 1) {z : ℂ} (hz : ‖z‖ = 1) :
    Summable fun m : ℤ ↦ (t ^ m.natAbs : ℂ) * z ^ m :=
  (hasSum_real_pow_abs_mul_zpow ht hz).summable

/-- On the unit circle `‖z‖ = 1`, the planar Poisson kernel centered at `0` at real `t` equals
`(1 - t^2) / ‖(t : ℂ) - z‖^2`. -/
theorem poissonKernel_zero_ofReal_eq (t : ℝ) {z : ℂ} (hz : ‖z‖ = 1) :
    poissonKernel 0 (t : ℂ) z = (1 - t ^ 2) / ‖(t : ℂ) - z‖ ^ 2 := by
  rw [poissonKernel_def]
  simp only [sub_zero, hz, one_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, norm_sub_rev]

/-- For `|t| < 1` and `‖z‖ = 1`, `∑' m : ℤ, t^{|m|} z^m = (1 - t^2) / ‖(t : ℂ) - z‖^2`. -/
theorem tsum_real_pow_abs_mul_zpow_eq {t : ℝ} (ht : |t| < 1) {z : ℂ} (hz : ‖z‖ = 1) :
    ∑' m : ℤ, (t ^ m.natAbs : ℂ) * z ^ m = (((1 - t ^ 2) / ‖(t : ℂ) - z‖ ^ 2 : ℝ) : ℂ) := by
  rw [(hasSum_real_pow_abs_mul_zpow ht hz).tsum_eq]
  have hzne : z ≠ 0 := norm_ne_zero_iff.mp (by simp [hz])
  have hzinv : ‖z⁻¹‖ = 1 := by simp [hz]
  have h1ne : 1 - (t : ℂ) * z ≠ 0 := by
    intro h0
    have hnorm : ‖(t : ℂ) * z‖ = 1 := by
      have : (t : ℂ) * z = 1 := (sub_eq_zero.mp h0).symm
      rw [this, norm_one]
    exact (norm_ofReal_mul_lt_one ht hz).ne hnorm
  have h2ne : 1 - (t : ℂ) * z⁻¹ ≠ 0 := by
    intro h0
    have hnorm : ‖(t : ℂ) * z⁻¹‖ = 1 := by
      have : (t : ℂ) * z⁻¹ = 1 := (sub_eq_zero.mp h0).symm
      rw [this, norm_one]
    exact (norm_ofReal_mul_lt_one ht hzinv).ne hnorm
  have hstar : star z = z⁻¹ := by
    apply eq_inv_of_mul_eq_one_right
    have hmul := Complex.mul_conj' z
    simpa [hz, Complex.star_def] using hmul
  have hsq : ((‖(t : ℂ) - z‖ ^ 2 : ℝ) : ℂ) = (1 - (t : ℂ) * z) * (1 - (t : ℂ) * z⁻¹) := by
    calc
      ((‖(t : ℂ) - z‖ ^ 2 : ℝ) : ℂ) = (‖(t : ℂ) - z‖ : ℂ) ^ 2 := by rw [Complex.ofReal_pow]
      _ = ((t : ℂ) - z) * starRingEnd ℂ ((t : ℂ) - z) := (Complex.mul_conj' ((t : ℂ) - z)).symm
      _ = ((t : ℂ) - z) * ((t : ℂ) - z⁻¹) := by
        simp only [map_sub, Complex.conj_ofReal, ← Complex.star_def, hstar]
      _ = (t : ℂ) ^ 2 - (t : ℂ) * z⁻¹ - (t : ℂ) * z + z * z⁻¹ := by ring
      _ = (t : ℂ) ^ 2 * (z * z⁻¹) - (t : ℂ) * z⁻¹ - (t : ℂ) * z + 1 := by
        rw [mul_inv_cancel₀ hzne, mul_one]
      _ = (1 - (t : ℂ) * z) * (1 - (t : ℂ) * z⁻¹) := by ring
  rw [Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_pow, hsq]
  rw [eq_div_iff (mul_ne_zero h1ne h2ne)]
  calc
    ((1 - (t : ℂ) * z)⁻¹ + (t : ℂ) * z⁻¹ * (1 - (t : ℂ) * z⁻¹)⁻¹) *
        ((1 - (t : ℂ) * z) * (1 - (t : ℂ) * z⁻¹))
      = (1 - (t : ℂ) * z)⁻¹ * (1 - (t : ℂ) * z) * (1 - (t : ℂ) * z⁻¹) +
          (1 - (t : ℂ) * z) * ((t : ℂ) * z⁻¹ * ((1 - (t : ℂ) * z⁻¹)⁻¹ * (1 - (t : ℂ) * z⁻¹))) := by
        ring
    _ = 1 * (1 - (t : ℂ) * z⁻¹) + (1 - (t : ℂ) * z) * ((t : ℂ) * z⁻¹ * 1) := by
        rw [inv_mul_cancel₀ h1ne, inv_mul_cancel₀ h2ne]
    _ = 1 - (t : ℂ) ^ 2 * (z * z⁻¹) := by ring
    _ = 1 - (t : ℂ) ^ 2 := by rw [mul_inv_cancel₀ hzne, mul_one]

/-- Complex Abel–Poisson kernel identity on `S¹`: for `|t| < 1` and `‖z‖ = 1`,
`(1 / (2π)) ∑' m : ℤ, t^{|m|} z^m = (1 / (2π)) (1 - t^2) / ‖(t : ℂ) - z‖^2`. -/
theorem tsum_real_pow_abs_mul_zpow_eq_poissonKernel {t : ℝ} (ht : |t| < 1) {z : ℂ}
    (hz : ‖z‖ = 1) :
    (1 / (2 * Real.pi : ℂ)) * (∑' m : ℤ, (t ^ m.natAbs : ℂ) * z ^ m) =
      (((1 / (2 * Real.pi)) * ((1 - t ^ 2) / ‖(t : ℂ) - z‖ ^ 2) : ℝ) : ℂ) := by
  rw [tsum_real_pow_abs_mul_zpow_eq ht hz]
  push_cast
  ring

/-- Radial Abel limit for any unconditionally summable `ℤ`-indexed series: as `t → 1⁻`,
`∑' m : ℤ, t^{|m|} c m → ∑' m : ℤ, c m`. -/
theorem tendsto_tsum_pow_abs_mul_of_summable {c : ℤ → ℂ} (hc : Summable c) :
    Tendsto (fun t : ℝ ↦ ∑' m : ℤ, (t ^ m.natAbs : ℂ) * c m) (𝓝[<] 1) (𝓝 (∑' m : ℤ, c m)) := by
  refine tendsto_tsum_of_dominated_convergence hc.norm (fun m ↦ ?_) ?_
  · have hpow : Continuous (fun t : ℝ ↦ ((t ^ m.natAbs : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp (continuous_pow m.natAbs)
    have htend : Tendsto (fun t : ℝ ↦ ((t ^ m.natAbs : ℝ) : ℂ) * c m) (𝓝 (1 : ℝ))
        (𝓝 ((((1 : ℝ) ^ m.natAbs : ℝ) : ℂ) * c m)) :=
      (hpow.continuousAt.tendsto (x := (1 : ℝ))).mul (tendsto_const_nhds (x := c m))
    simpa only [one_pow, Complex.ofReal_one, one_mul, Complex.ofReal_pow] using
      htend.mono_left nhdsWithin_le_nhds
  · have hmem : Set.Ioo (-1 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) :=
      inter_mem (nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num : (-1 : ℝ) < 1)))
        self_mem_nhdsWithin
    filter_upwards [hmem] with t ht m
    have htabs : |t| ≤ 1 := abs_le.mpr ⟨ht.1.le, ht.2.le⟩
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    calc
      |t| ^ m.natAbs * ‖c m‖ ≤ (1 : ℝ) ^ m.natAbs * ‖c m‖ := by gcongr
      _ = ‖c m‖ := by simp

private lemma circleMap_zero_one (θ : ℝ) :
    circleMap 0 1 θ = Complex.exp (Complex.I * (θ : ℂ)) := by
  rw [circleMap_zero, Complex.ofReal_one, one_mul, mul_comm]

private lemma norm_cexp_I_mul (θ : ℝ) :
    ‖Complex.exp (Complex.I * (θ : ℂ))‖ = 1 := by
  simp

private lemma tendsto_ofReal_nhdsWithin_Iio_ball :
    Tendsto (Complex.ofReal : ℝ → ℂ) (𝓝[<] (1 : ℝ))
      (𝓝[Metric.ball (0 : ℂ) |(1 : ℝ)|] (1 : ℂ)) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
  have hmem : Set.Ioo (-1 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) :=
    inter_mem (nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num : (-1 : ℝ) < 1)))
      self_mem_nhdsWithin
  filter_upwards [hmem] with t ht
  simp only [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_one]
  exact abs_lt.mpr ht

private lemma planarPoissonIntegral_re_im_eq_complex {f : ℂ → ℂ}
    (hf : ContinuousOn f (Metric.sphere 0 1)) {t : ℝ} (ht : |t| < 1) :
    ((TauCeti.planarPoissonIntegral (fun z ↦ (f z).re) 0 1 (t : ℂ) : ℂ) +
        Complex.I * (TauCeti.planarPoissonIntegral (fun z ↦ (f z).im) 0 1 (t : ℂ) : ℂ)) =
      (1 / (2 * Real.pi : ℂ)) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (poissonKernel 0 (t : ℂ) (Complex.exp (Complex.I * (θ : ℂ))) : ℂ) *
          f (Complex.exp (Complex.I * (θ : ℂ))) := by
  have htw : (t : ℂ) ∉ Metric.sphere (0 : ℂ) |(1 : ℝ)| := by
    simp only [Metric.mem_sphere, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_one]
    exact ht.ne
  have hcont_k : Continuous (fun θ : ℝ ↦ poissonKernel 0 (t : ℂ) (circleMap 0 1 θ)) :=
    (TauCeti.continuousOn_poissonKernel (c := 0) (w := (t : ℂ)) htw).comp_continuous
      (continuous_circleMap 0 1) (fun θ ↦ by simp [abs_one])
  have hcont_f : Continuous (fun θ : ℝ ↦ f (circleMap 0 1 θ)) :=
    hf.comp_continuous (continuous_circleMap 0 1) (fun θ ↦ by simp)
  have hint_re : IntervalIntegrable
      (fun θ : ℝ ↦ poissonKernel 0 (t : ℂ) (circleMap 0 1 θ) * (f (circleMap 0 1 θ)).re)
      volume 0 (2 * Real.pi) :=
    (hcont_k.mul (Complex.continuous_re.comp hcont_f)).intervalIntegrable _ _
  have hint_im : IntervalIntegrable
      (fun θ : ℝ ↦ poissonKernel 0 (t : ℂ) (circleMap 0 1 θ) * (f (circleMap 0 1 θ)).im)
      volume 0 (2 * Real.pi) :=
    (hcont_k.mul (Complex.continuous_im.comp hcont_f)).intervalIntegrable _ _
  have hint_reC : IntervalIntegrable
      (fun θ : ℝ ↦
        ((poissonKernel 0 (t : ℂ) (circleMap 0 1 θ) * (f (circleMap 0 1 θ)).re : ℝ) : ℂ))
      volume 0 (2 * Real.pi) :=
    (Complex.continuous_ofReal.comp
      (hcont_k.mul (Complex.continuous_re.comp hcont_f))).intervalIntegrable _ _
  have hint_imC : IntervalIntegrable
      (fun θ : ℝ ↦
        Complex.I *
          ((poissonKernel 0 (t : ℂ) (circleMap 0 1 θ) * (f (circleMap 0 1 θ)).im : ℝ) : ℂ))
      volume 0 (2 * Real.pi) :=
    (continuous_const.mul (Complex.continuous_ofReal.comp
      (hcont_k.mul (Complex.continuous_im.comp hcont_f)))).intervalIntegrable _ _
  rw [TauCeti.planarPoissonIntegral_def, TauCeti.planarPoissonIntegral_def,
    Real.circleAverage_def, Real.circleAverage_def]
  simp only [smul_eq_mul, Pi.mul_apply, Complex.ofReal_mul, Complex.ofReal_inv]
  have hlift_re : ((∫ θ in (0 : ℝ)..(2 * Real.pi),
      poissonKernel 0 (t : ℂ) (circleMap 0 1 θ) * (f (circleMap 0 1 θ)).re : ℝ) : ℂ) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ((poissonKernel 0 (t : ℂ) (circleMap 0 1 θ) * (f (circleMap 0 1 θ)).re : ℝ) : ℂ) :=
    (Complex.ofRealCLM.intervalIntegral_comp_comm hint_re).symm
  have hlift_im : ((∫ θ in (0 : ℝ)..(2 * Real.pi),
      poissonKernel 0 (t : ℂ) (circleMap 0 1 θ) * (f (circleMap 0 1 θ)).im : ℝ) : ℂ) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ((poissonKernel 0 (t : ℂ) (circleMap 0 1 θ) * (f (circleMap 0 1 θ)).im : ℝ) : ℂ) :=
    (Complex.ofRealCLM.intervalIntegral_comp_comm hint_im).symm
  rw [hlift_re, hlift_im]
  have hcomb :
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
        ((poissonKernel 0 (t : ℂ) (circleMap 0 1 θ) * (f (circleMap 0 1 θ)).re : ℝ) : ℂ)) +
      Complex.I * (∫ θ in (0 : ℝ)..(2 * Real.pi),
        ((poissonKernel 0 (t : ℂ) (circleMap 0 1 θ) * (f (circleMap 0 1 θ)).im : ℝ) : ℂ)) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (poissonKernel 0 (t : ℂ) (Complex.exp (Complex.I * (θ : ℂ))) : ℂ) *
          f (Complex.exp (Complex.I * (θ : ℂ))) := by
    rw [← intervalIntegral.integral_const_mul Complex.I,
      ← intervalIntegral.integral_add hint_reC hint_imC]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [circleMap_zero_one, Complex.ofReal_mul, Complex.ofReal_mul]
    have hreim := Complex.re_add_im (f (Complex.exp (Complex.I * (θ : ℂ))))
    calc
      (poissonKernel 0 (t : ℂ) (Complex.exp (Complex.I * (θ : ℂ))) : ℂ) *
            ((f (Complex.exp (Complex.I * (θ : ℂ)))).re : ℂ) +
          Complex.I *
            ((poissonKernel 0 (t : ℂ) (Complex.exp (Complex.I * (θ : ℂ))) : ℂ) *
              ((f (Complex.exp (Complex.I * (θ : ℂ)))).im : ℂ))
        = (poissonKernel 0 (t : ℂ) (Complex.exp (Complex.I * (θ : ℂ))) : ℂ) *
            (((f (Complex.exp (Complex.I * (θ : ℂ)))).re : ℂ) +
              ((f (Complex.exp (Complex.I * (θ : ℂ)))).im : ℂ) * Complex.I) := by ring
      _ = (poissonKernel 0 (t : ℂ) (Complex.exp (Complex.I * (θ : ℂ))) : ℂ) *
            f (Complex.exp (Complex.I * (θ : ℂ))) := by rw [hreim]
  calc
    (2 * (Real.pi : ℂ))⁻¹ *
        (∫ θ in (0 : ℝ)..(2 * Real.pi),
          ((poissonKernel 0 (t : ℂ) (circleMap 0 1 θ) * (f (circleMap 0 1 θ)).re : ℝ) : ℂ)) +
      Complex.I *
        ((2 * (Real.pi : ℂ))⁻¹ *
          (∫ θ in (0 : ℝ)..(2 * Real.pi),
            ((poissonKernel 0 (t : ℂ) (circleMap 0 1 θ) * (f (circleMap 0 1 θ)).im : ℝ) : ℂ)))
      = (2 * (Real.pi : ℂ))⁻¹ *
          ((∫ θ in (0 : ℝ)..(2 * Real.pi),
            ((poissonKernel 0 (t : ℂ) (circleMap 0 1 θ) * (f (circleMap 0 1 θ)).re : ℝ) : ℂ)) +
          Complex.I * (∫ θ in (0 : ℝ)..(2 * Real.pi),
            ((poissonKernel 0 (t : ℂ) (circleMap 0 1 θ) *
              (f (circleMap 0 1 θ)).im : ℝ) : ℂ))) := by ring
    _ = (1 / (2 * Real.pi : ℂ)) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          (poissonKernel 0 (t : ℂ) (Complex.exp (Complex.I * (θ : ℂ))) : ℂ) *
            f (Complex.exp (Complex.I * (θ : ℂ))) := by
        rw [hcomb, one_div]

/-- Abel–Poisson circle Dirac delta theorem via `TauCeti.tendsto_planarPoissonIntegral`:
for `f` continuous on the unit circle, the Poisson integral of `f` converges to `f 1` as
`t → 1⁻`. -/
theorem tendsto_poissonKernel_circleIntegral_of_continuousOn {f : ℂ → ℂ}
    (hf : ContinuousOn f (Metric.sphere 0 1)) :
    Tendsto (fun t : ℝ ↦
      (1 / (2 * Real.pi : ℂ)) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (poissonKernel 0 (t : ℂ) (Complex.exp (Complex.I * (θ : ℂ))) : ℂ) *
          f (Complex.exp (Complex.I * (θ : ℂ))))
      (𝓝[<] 1) (𝓝 (f 1)) := by
  have hf_abs : ContinuousOn f (Metric.sphere 0 |(1 : ℝ)|) := by simpa [abs_one] using hf
  have hg1 : ContinuousOn (fun z ↦ (f z).re) (Metric.sphere 0 |(1 : ℝ)|) :=
    Complex.continuous_re.comp_continuousOn hf_abs
  have hg2 : ContinuousOn (fun z ↦ (f z).im) (Metric.sphere 0 |(1 : ℝ)|) :=
    Complex.continuous_im.comp_continuousOn hf_abs
  have h1_ball : (1 : ℂ) ∈ Metric.sphere (0 : ℂ) |(1 : ℝ)| := by simp
  have ht1 : Tendsto (fun t : ℝ ↦ TauCeti.planarPoissonIntegral (fun z ↦ (f z).re) 0 1 (t : ℂ))
      (𝓝[<] 1) (𝓝 ((f 1).re)) :=
    (TauCeti.tendsto_planarPoissonIntegral hg1 h1_ball).comp tendsto_ofReal_nhdsWithin_Iio_ball
  have ht2 : Tendsto (fun t : ℝ ↦ TauCeti.planarPoissonIntegral (fun z ↦ (f z).im) 0 1 (t : ℂ))
      (𝓝[<] 1) (𝓝 ((f 1).im)) :=
    (TauCeti.tendsto_planarPoissonIntegral hg2 h1_ball).comp tendsto_ofReal_nhdsWithin_Iio_ball
  have hcomb : Tendsto (fun t : ℝ ↦
      (TauCeti.planarPoissonIntegral (fun z ↦ (f z).re) 0 1 (t : ℂ) : ℂ) +
        Complex.I * (TauCeti.planarPoissonIntegral (fun z ↦ (f z).im) 0 1 (t : ℂ) : ℂ))
      (𝓝[<] 1) (𝓝 (((f 1).re : ℂ) + Complex.I * ((f 1).im : ℂ))) :=
    (Complex.continuous_ofReal.continuousAt.tendsto.comp ht1).add
      (tendsto_const_nhds.mul (Complex.continuous_ofReal.continuousAt.tendsto.comp ht2))
  have hreim : (((f 1).re : ℂ) + Complex.I * ((f 1).im : ℂ)) = f 1 := by
    rw [mul_comm, Complex.re_add_im]
  rw [hreim] at hcomb
  refine hcomb.congr' ?_
  have hmem : Set.Ioo (-1 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) :=
    inter_mem (nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num : (-1 : ℝ) < 1)))
      self_mem_nhdsWithin
  filter_upwards [hmem] with t ht
  exact planarPoissonIntegral_re_im_eq_complex hf (abs_lt.mpr ht)

/-- Abel–Poisson circle Dirac delta theorem: for `f` continuous on `Metric.sphere 0 1`,
`(1 / (2π)) ∫_0^{2π} (∑' m : ℤ, t^{|m|} e^{imθ}) f(e^{iθ}) dθ → f 1` as `t → 1⁻`. -/
theorem tendsto_integral_poissonKernel_mul_circle {f : ℂ → ℂ}
    (hf : ContinuousOn f (Metric.sphere 0 1)) :
    Tendsto (fun t : ℝ ↦
      (1 / (2 * Real.pi : ℂ)) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (∑' m : ℤ, (t ^ m.natAbs : ℂ) * (Complex.exp (Complex.I * (θ : ℂ))) ^ m) *
          f (Complex.exp (Complex.I * (θ : ℂ))))
      (𝓝[<] 1) (𝓝 (f 1)) := by
  refine (tendsto_poissonKernel_circleIntegral_of_continuousOn hf).congr' ?_
  have hmem : Set.Ioo (-1 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) :=
    inter_mem (nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num : (-1 : ℝ) < 1)))
      self_mem_nhdsWithin
  filter_upwards [hmem] with t ht
  have htabs : |t| < 1 := abs_lt.mpr ht
  congr 1
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  rw [poissonKernel_zero_ofReal_eq t (norm_cexp_I_mul θ),
    tsum_real_pow_abs_mul_zpow_eq htabs (norm_cexp_I_mul θ)]

private lemma mem_unitSphere_of_mem_sphere {z : ℂ} (hz : z ∈ Metric.sphere (0 : ℂ) 1) :
    z ∈ Submonoid.unitSphere ℂ := by
  rw [← SetLike.mem_coe, Submonoid.coe_unitSphere]
  exact hz

private noncomputable def liftPeriodicToComplex {F : ℝ → ℂ}
    (hFp : Function.Periodic F (2 * Real.pi)) (z : ℂ) : ℂ := by
  classical
  exact if hz : z ∈ Metric.sphere (0 : ℂ) 1 then
    hFp.lift (AddCircle.homeomorphCircle'.symm ⟨z, mem_unitSphere_of_mem_sphere hz⟩)
  else 0

private lemma continuousOn_liftPeriodicToComplex {F : ℝ → ℂ} (hFc : Continuous F)
    (hFp : Function.Periodic F (2 * Real.pi)) :
    ContinuousOn (liftPeriodicToComplex hFp) (Metric.sphere 0 1) := by
  have hlift : Continuous hFp.lift := continuous_coinduced_dom.mpr hFc
  have hcircle : Continuous fun z : Circle ↦ hFp.lift (AddCircle.homeomorphCircle'.symm z) :=
    hlift.comp AddCircle.homeomorphCircle'.symm.continuous
  have hcont_sub : Continuous (fun z : Metric.sphere (0 : ℂ) 1 ↦
      liftPeriodicToComplex hFp z) := by
    classical
    have heq : (fun z : Metric.sphere (0 : ℂ) 1 ↦ liftPeriodicToComplex hFp z) =
        fun z : Metric.sphere (0 : ℂ) 1 ↦
          hFp.lift (AddCircle.homeomorphCircle'.symm ⟨z.1, mem_unitSphere_of_mem_sphere z.2⟩) := by
      ext z
      simp [liftPeriodicToComplex]
    rw [heq]
    have hmap : Continuous fun z : Metric.sphere (0 : ℂ) 1 ↦
        (⟨z.1, mem_unitSphere_of_mem_sphere z.2⟩ : Circle) :=
      Continuous.subtype_mk continuous_subtype_val _
    exact hcircle.comp hmap
  exact continuousOn_iff_continuous_domRestrict.mpr hcont_sub

private lemma liftPeriodicToComplex_cexp {F : ℝ → ℂ} (hFp : Function.Periodic F (2 * Real.pi))
    (θ : ℝ) : liftPeriodicToComplex hFp (Complex.exp (Complex.I * (θ : ℂ))) = F θ := by
  classical
  have hz : Complex.exp (Complex.I * (θ : ℂ)) ∈ Metric.sphere (0 : ℂ) 1 := by
    simp
  simp only [liftPeriodicToComplex, hz, ↓reduceDIte]
  have hc : (⟨Complex.exp (Complex.I * (θ : ℂ)), mem_unitSphere_of_mem_sphere hz⟩ : Circle) =
      Circle.exp θ := by
    ext
    simp [Circle.coe_exp, mul_comm]
  rw [hc, ← AddCircle.homeomorphCircle'_apply_mk θ, AddCircle.homeomorphCircle'.symm_apply_apply]
  rfl

/-- Abel–Poisson circle Dirac delta theorem for continuous `2π`-periodic functions `F : ℝ → ℂ`. -/
theorem tendsto_integral_poissonKernel_mul_periodic {F : ℝ → ℂ} (hFc : Continuous F)
    (hFp : Function.Periodic F (2 * Real.pi)) :
    Tendsto (fun t : ℝ ↦
      (1 / (2 * Real.pi : ℂ)) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (∑' m : ℤ, (t ^ m.natAbs : ℂ) * (Complex.exp (Complex.I * (θ : ℂ))) ^ m) * F θ)
      (𝓝[<] 1) (𝓝 (F 0)) := by
  have ht := tendsto_integral_poissonKernel_mul_circle (continuousOn_liftPeriodicToComplex hFc hFp)
  have h1 : liftPeriodicToComplex hFp 1 = F 0 := by
    have h0 := liftPeriodicToComplex_cexp hFp 0
    simpa using h0
  rw [h1] at ht
  refine ht.congr fun t ↦ ?_
  congr 1
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  rw [liftPeriodicToComplex_cexp hFp θ]

/-- **Circle Poisson Summation**: if `f` is continuous on the unit circle and its Fourier series
`c m = (1 / (2π)) ∫_0^{2π} e^{imθ} f(e^{iθ}) dθ` is summable, then `∑' m : ℤ, c m = f 1`. -/
theorem theorem_2_1_circle_fourier {f : ℂ → ℂ} (hf : ContinuousOn f (Metric.sphere 0 1))
    (hsum : Summable fun m : ℤ ↦
      (1 / (2 * Real.pi : ℂ)) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (Complex.exp (Complex.I * (θ : ℂ))) ^ m * f (Complex.exp (Complex.I * (θ : ℂ)))) :
    ∑' m : ℤ,
      (1 / (2 * Real.pi : ℂ)) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (Complex.exp (Complex.I * (θ : ℂ))) ^ m * f (Complex.exp (Complex.I * (θ : ℂ))) = f 1 := by
  let c : ℤ → ℂ := fun m ↦
    (1 / (2 * Real.pi : ℂ)) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
      (Complex.exp (Complex.I * (θ : ℂ))) ^ m * f (Complex.exp (Complex.I * (θ : ℂ)))
  have hc_tend : Tendsto (fun t : ℝ ↦ ∑' m : ℤ, (t ^ m.natAbs : ℂ) * c m)
      (𝓝[<] 1) (𝓝 (∑' m : ℤ, c m)) :=
    tendsto_tsum_pow_abs_mul_of_summable hsum
  have hf_cont : Continuous (fun θ : ℝ ↦ f (Complex.exp (Complex.I * (θ : ℂ)))) :=
    hf.comp_continuous
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
      fun θ ↦ by simp
  obtain ⟨M, hM⟩ := isCompact_uIcc.exists_bound_of_continuousOn
    (f := fun θ : ℝ ↦ f (Complex.exp (Complex.I * (θ : ℂ))))
    (s := Set.uIcc (0 : ℝ) (2 * Real.pi)) hf_cont.continuousOn
  have hid : ∀ t ∈ Set.Ioo (-1 : ℝ) 1,
      (1 / (2 * Real.pi : ℂ)) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (∑' m : ℤ, (t ^ m.natAbs : ℂ) * (Complex.exp (Complex.I * (θ : ℂ))) ^ m) *
          f (Complex.exp (Complex.I * (θ : ℂ))) =
      ∑' m : ℤ, (t ^ m.natAbs : ℂ) * c m := by
    intro t ht
    have htabs : |t| < 1 := abs_lt.mpr ht
    let F : ℤ → C(ℝ, ℂ) := fun m ↦
      ⟨fun θ ↦ (t ^ m.natAbs : ℂ) * (Complex.exp (Complex.I * (θ : ℂ))) ^ m *
          f (Complex.exp (Complex.I * (θ : ℂ))),
        ((continuous_const.mul
          ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).zpow₀ m
            (fun θ ↦ Or.inl (Complex.exp_ne_zero _)))).mul hf_cont)⟩
    let K : TopologicalSpace.Compacts ℝ := ⟨Set.uIcc 0 (2 * Real.pi), isCompact_uIcc⟩
    have hF_sum : Summable fun m : ℤ ↦ ‖(F m).restrict K‖ := by
      have hbound : Summable fun m : ℤ ↦ |t| ^ m.natAbs * max M 0 := by
        have h1 : Summable (fun m : ℤ ↦ |t| ^ m.natAbs) := by
          have h := summable_real_pow_abs_mul_zpow htabs (z := (1 : ℂ)) (by simp)
          simpa only [one_zpow, mul_one, norm_pow, Complex.norm_real, Real.norm_eq_abs] using h.norm
        exact h1.mul_right (max M 0)
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) hbound
      rw [ContinuousMap.norm_le _ (mul_nonneg (pow_nonneg (abs_nonneg t) _) (le_max_right M 0))]
      rintro ⟨θ, hθ⟩
      simp only [ContinuousMap.restrict_apply, ContinuousMap.coe_mk, F]
      rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
        norm_zpow, norm_cexp_I_mul, one_zpow, mul_one]
      exact mul_le_mul_of_nonneg_left ((hM θ hθ).trans (le_max_left M 0))
        (pow_nonneg (abs_nonneg t) _)
    have hswap := intervalIntegral.tsum_intervalIntegral_eq_of_summable_norm hF_sum
    have hpoint : ∀ θ : ℝ,
        (∑' m : ℤ, (t ^ m.natAbs : ℂ) * (Complex.exp (Complex.I * (θ : ℂ))) ^ m) *
          f (Complex.exp (Complex.I * (θ : ℂ))) =
        ∑' m : ℤ, F m θ := by
      intro θ
      rw [← tsum_mul_right]
      refine tsum_congr fun m ↦ ?_
      simp [F]
    simp_rw [hpoint]
    rw [← hswap, ← tsum_mul_left]
    refine tsum_congr fun m ↦ ?_
    have hm : (fun θ : ℝ ↦ F m θ) =
        fun θ : ℝ ↦ (t ^ m.natAbs : ℂ) *
          ((Complex.exp (Complex.I * (θ : ℂ))) ^ m * f (Complex.exp (Complex.I * (θ : ℂ)))) := by
      ext θ
      simp [F, mul_assoc]
    rw [hm, intervalIntegral.integral_const_mul]
    simp only [c]
    ring
  have hmem : Set.Ioo (-1 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) :=
    inter_mem (nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num : (-1 : ℝ) < 1)))
      self_mem_nhdsWithin
  have ht_lhs : Tendsto (fun t : ℝ ↦ ∑' m : ℤ, (t ^ m.natAbs : ℂ) * c m)
      (𝓝[<] 1) (𝓝 (f 1)) :=
    (tendsto_integral_poissonKernel_mul_circle hf).congr'
      (Eventually.mono hmem fun t ht ↦ hid t ht)
  exact tendsto_nhds_unique hc_tend ht_lhs

end CirclePoissonKernel

section LinePoissonSummation

private lemma fourierInv_schwartz_eq (g : 𝓢(ℝ, ℂ)) (m : ℤ) :
    (𝓕⁻ g) (m : ℝ) =
      ∫ k : ℝ, Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (k : ℂ)) * g k := by
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq']
  refine integral_congr_ae (Filter.Eventually.of_forall fun k ↦ ?_)
  simp only [RCLike.inner_apply, conj_trivial, smul_eq_mul]
  congr 2
  push_cast
  ring

/-- For every Schwartz function `g : 𝓢(ℝ, ℂ)`, `m ↦ g m` is summable over `ℤ`. -/
theorem summable_schwartz_int (g : 𝓢(ℝ, ℂ)) :
    Summable fun m : ℤ ↦ g (m : ℝ) := by
  refine summable_of_isBigO (Real.summable_abs_int_rpow one_lt_two) ?_
  simpa only [Function.comp_def, Real.norm_eq_abs] using
    (g.isBigO_cocompact_rpow (-2)).comp_tendsto Int.tendsto_coe_cofinite

/-- For every Schwartz function `g : 𝓢(ℝ, ℂ)`, the Fourier coefficients
`m ↦ ∫ k, exp(2π i m k) g(k) dk` are summable over `ℤ`. -/
theorem summable_integral_cexp_two_pi_mul_schwartz (g : 𝓢(ℝ, ℂ)) :
    Summable fun m : ℤ ↦
      ∫ k : ℝ, Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (k : ℂ)) * g k := by
  simpa only [← fourierInv_schwartz_eq g] using summable_schwartz_int (𝓕⁻ g)

/-- **Line Poisson Summation Formula** on Schwartz space `𝓢(ℝ, ℂ)`:
`∑' m : ℤ, ∫ k, exp(2π i m k) g(k) dk = ∑' m : ℤ, g(m)`. -/
theorem poissonSummation_line_schwartz (g : 𝓢(ℝ, ℂ)) :
    ∑' m : ℤ, ∫ k : ℝ, Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (k : ℂ)) * g k =
      ∑' m : ℤ, g (m : ℝ) := by
  have h := SchwartzMap.tsum_eq_tsum_fourier (𝓕⁻ g) (0 : ℝ)
  simp only [zero_add, QuotientAddGroup.mk_zero, fourier_eval_zero, mul_one] at h
  rw [FourierInvPair.fourier_fourierInv_eq] at h
  simpa only [fourierInv_schwartz_eq g] using h

/-- Change-of-variable `δ(e^{2π i t} - 1)` pullback identity on `𝓢(ℝ, ℂ)`:
`(1 / (2π)) ∑' m : ℤ, ∫ t, exp(2π i m t) g(t) dt = (1 / (2π)) ∑' m : ℤ, g(m)`. -/
theorem poissonPullback_line_schwartz (g : 𝓢(ℝ, ℂ)) :
    (1 / (2 * Real.pi : ℂ)) *
        ∑' m : ℤ, ∫ t : ℝ, Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (t : ℂ)) * g t =
      (1 / (2 * Real.pi : ℂ)) * ∑' m : ℤ, g (m : ℝ) := by
  rw [poissonSummation_line_schwartz g]

private lemma aestronglyMeasurable_cexp_two_pi (m : ℤ) :
    AEStronglyMeasurable
      (fun k : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (k : ℂ))) volume :=
  (Complex.continuous_exp.comp
    (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable

private lemma bound_cexp_two_pi (m : ℤ) :
    ∃ M : ℝ, ∀ k : ℝ,
      ‖Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (k : ℂ))‖ ≤ M := by
  refine ⟨1, fun k ↦ ?_⟩
  have harg : 2 * Real.pi * Complex.I * (m : ℂ) * (k : ℂ) =
      ((2 * Real.pi * (m : ℝ) * k : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

/-- **Line Poisson Summation Formula in `𝓢'(ℝ, ℂ)`**: the oscillatory tempered distributions
`k ↦ exp(2π i m k)` and the Dirac comb `m ↦ δ_m` converge unconditionally to the same tempered
distribution `S ∈ 𝓢'(ℝ, ℂ)`. -/
theorem poissonSummation_line_temperedDist :
    ∃ S : 𝓢'(ℝ, ℂ),
      HasSum (fun m : ℤ ↦
        boundedFunToTemperedDist
          (fun k : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (k : ℂ)))) S ∧
      HasSum (fun m : ℤ ↦ TemperedDistribution.delta (m : ℝ)) S ∧
      ∀ g : 𝓢(ℝ, ℂ), S g = ∑' m : ℤ, TemperedDistribution.delta (m : ℝ) g := by
  let T : ℤ → 𝓢'(ℝ, ℂ) := fun m ↦
    boundedFunToTemperedDist
      (fun k : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (k : ℂ)))
  have hT_apply : ∀ (m : ℤ) (g : 𝓢(ℝ, ℂ)),
      T m g = ∫ k : ℝ, Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (k : ℂ)) * g k :=
    fun m g ↦ boundedFunToTemperedDist_apply (aestronglyMeasurable_cexp_two_pi m)
      (bound_cexp_two_pi m) g
  have hT_sum : ∀ g : 𝓢(ℝ, ℂ), Summable (fun m : ℤ ↦ T m g) := by
    intro g
    simp_rw [hT_apply]
    exact summable_integral_cexp_two_pi_mul_schwartz g
  obtain ⟨S, hS_sum, hS_apply⟩ := exists_hasSum_temperedDistribution_of_forall_summable T hT_sum
  have hD_sum : ∀ g : 𝓢(ℝ, ℂ), Summable (fun m : ℤ ↦ TemperedDistribution.delta (m : ℝ) g) := by
    intro g
    simpa [TemperedDistribution.delta_apply] using summable_schwartz_int g
  obtain ⟨S', hS'_sum, hS'_apply⟩ :=
    exists_hasSum_temperedDistribution_of_forall_summable
      (fun m : ℤ ↦ TemperedDistribution.delta (m : ℝ)) hD_sum
  have hSS' : S = S' := by
    ext g
    rw [hS_apply g, hS'_apply g]
    simp_rw [hT_apply, TemperedDistribution.delta_apply]
    exact poissonSummation_line_schwartz g
  rw [← hSS'] at hS'_sum hS'_apply
  exact ⟨S, hS_sum, hS'_sum, hS'_apply⟩

/-- **Distributional `δ(e^{2π i t} - 1)` pullback in `𝓢'(ℝ, ℂ)`**:
`(1 / (2π)) ∑_{m ∈ ℤ} exp(2π i m t) = (1 / (2π)) ∑_{m ∈ ℤ} δ(t - m)` in `𝓢'(ℝ, ℂ)`. -/
theorem poissonPullback_line_temperedDist :
    ∃ S : 𝓢'(ℝ, ℂ),
      HasSum (fun m : ℤ ↦
        (1 / (2 * Real.pi : ℂ)) • boundedFunToTemperedDist
          (fun k : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (k : ℂ)))) S ∧
      HasSum (fun m : ℤ ↦ (1 / (2 * Real.pi : ℂ)) • TemperedDistribution.delta (m : ℝ)) S ∧
      ∀ g : 𝓢(ℝ, ℂ),
        S g = (1 / (2 * Real.pi : ℂ)) * ∑' m : ℤ, TemperedDistribution.delta (m : ℝ) g := by
  obtain ⟨S₀, hT, hD, happly⟩ := poissonSummation_line_temperedDist
  refine ⟨(1 / (2 * Real.pi : ℂ)) • S₀, hT.const_smul _, hD.const_smul _, fun g ↦ ?_⟩
  change (1 / (2 * Real.pi : ℂ)) * S₀ g = _
  rw [happly g]

end LinePoissonSummation

section MeanErgodicUnitary

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma opNorm_toEuclideanCLM_le_one {U : Matrix n n ℂ}
    (hU : U ∈ Matrix.unitaryGroup n ℂ) :
    ‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) U‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  have hinner := (Matrix.mem_unitaryGroup_iff_inner_toEuclideanCLM (M := U)).mp hU x x
  have hre : RCLike.re ⟪Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) U x,
      Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) U x⟫_ℂ = RCLike.re ⟪x, x⟫_ℂ :=
    congrArg (RCLike.re : ℂ → ℝ) hinner
  rw [inner_self_eq_norm_sq, inner_self_eq_norm_sq] at hre
  rw [one_mul]
  nlinarith [norm_nonneg (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) U x), norm_nonneg x]

/-- The `1`-eigenspace `eqLocus 1` of `Matrix.toEuclideanCLM M` equals `fixedSubspace M`. -/
theorem eqLocus_toEuclideanCLM_one_eq_fixedSubspace (M : Matrix n n ℂ) :
    (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) M).eqLocus
        (1 : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) = fixedSubspace M := by
  ext v
  simp [LinearMap.mem_eqLocus, mem_fixedSubspace_iff, Matrix.toEuclideanCLM_apply]

/-- The orthogonal projection `(fixedSubspace M).orthogonalProjectionOnto` agrees with
`fixedSpaceProj M`. -/
theorem orthogonalProjectionOnto_fixedSubspace_eq_fixedSpaceProj (M : Matrix n n ℂ)
    (x : EuclideanSpace ℂ n) :
    ((fixedSubspace M).orthogonalProjectionOnto x : EuclideanSpace ℂ n) = fixedSpaceProj M x := by
  rw [fixedSpaceProj_def]
  rfl

/-- For a unitary matrix `U`, `Uᴴ` and `U` share the same `1`-eigenspace `fixedSubspace`. -/
theorem fixedSubspace_conjTranspose_eq_of_mem_unitaryGroup {U : Matrix n n ℂ}
    (hU : U ∈ Matrix.unitaryGroup n ℂ) :
    fixedSubspace Uᴴ = fixedSubspace U := by
  ext v
  rw [mem_fixedSubspace_iff, mem_fixedSubspace_iff]
  have hstar_mul : Uᴴ * U = 1 := Unitary.star_mul_self_of_mem hU
  have hmul_star : U * Uᴴ = 1 := Unitary.mul_star_self_of_mem hU
  constructor <;> intro hv
  · calc
      U.toEuclideanLin v = U.toEuclideanLin (Uᴴ.toEuclideanLin v) := by rw [hv]
      _ = (U * Uᴴ).toEuclideanLin v := by
          rw [← Matrix.toEuclideanCLM_apply, ← Matrix.toEuclideanCLM_apply,
            ← Matrix.toEuclideanCLM_apply, map_mul]
          rfl
      _ = v := by rw [hmul_star]; simp
  · calc
      Uᴴ.toEuclideanLin v = Uᴴ.toEuclideanLin (U.toEuclideanLin v) := by rw [hv]
      _ = (Uᴴ * U).toEuclideanLin v := by
          rw [← Matrix.toEuclideanCLM_apply, ← Matrix.toEuclideanCLM_apply,
            ← Matrix.toEuclideanCLM_apply, map_mul]
          rfl
      _ = v := by rw [hstar_mul]; simp

omit [DecidableEq n] in
private lemma coe_orthogonalProjectionOnto_eq_of_eq
    {K₁ K₂ : Submodule ℂ (EuclideanSpace ℂ n)}
    [K₁.HasOrthogonalProjection] [K₂.HasOrthogonalProjection]
    (hK : K₁ = K₂) (x : EuclideanSpace ℂ n) :
    (K₁.orthogonalProjectionOnto x : EuclideanSpace ℂ n) =
      (K₂.orthogonalProjectionOnto x : EuclideanSpace ℂ n) := by
  let y : EuclideanSpace ℂ n := K₁.orthogonalProjectionOnto x
  let z : EuclideanSpace ℂ n := K₂.orthogonalProjectionOnto x
  have hyK : y ∈ K₂ := hK ▸ (K₁.orthogonalProjectionOnto x).2
  have hzK : z ∈ K₂ := (K₂.orthogonalProjectionOnto x).2
  have hyzK : y - z ∈ K₂ := K₂.sub_mem hyK hzK
  have hyO : x - y ∈ K₂ᗮ := by
    have h1 : x - K₁.starProjection x ∈ K₁ᗮ := Submodule.sub_starProjection_mem_orthogonal x
    have hstar : K₁.starProjection x = y := rfl
    rw [hstar, hK] at h1
    exact h1
  have hzO : x - z ∈ K₂ᗮ := Submodule.sub_starProjection_mem_orthogonal x
  have hyzO : y - z ∈ K₂ᗮ := by
    have heq : y - z = (x - z) - (x - y) := by abel
    rw [heq]
    exact K₂ᗮ.sub_mem hzO hyO
  have hinner : ⟪y - z, y - z⟫_ℂ = 0 := (K₂.mem_orthogonal (y - z)).mp hyzO (y - z) hyzK
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hinner)

/-- Von Neumann's mean ergodic theorem for the one-sided Birkhoff averages of a unitary matrix
`U ∈ U(n)`, via `ContinuousLinearMap.tendsto_birkhoffAverage_orthogonalProjection`. -/
theorem tendsto_birkhoffAverage_unitary_toEuclideanCLM {U : Matrix n n ℂ}
    (hU : U ∈ Matrix.unitaryGroup n ℂ) (x : EuclideanSpace ℂ n) :
    Tendsto (fun N : ℕ ↦
      birkhoffAverage ℂ (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) U) _root_.id N x)
      atTop (𝓝 (fixedSpaceProj U x)) := by
  have h := (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) U).tendsto_birkhoffAverage_orthogonalProjection
    (opNorm_toEuclideanCLM_le_one hU) x
  have heq : (((Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) U).eqLocus
      (1 : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n)).orthogonalProjectionOnto x :
        EuclideanSpace ℂ n) = fixedSpaceProj U x := by
    rw [coe_orthogonalProjectionOnto_eq_of_eq (eqLocus_toEuclideanCLM_one_eq_fixedSubspace U) x,
      orthogonalProjectionOnto_fixedSubspace_eq_fixedSpaceProj]
  simpa only [heq] using h

private lemma toEuclideanCLM_zpow (U : Matrix n n ℂ) (hU : U ∈ Matrix.unitaryGroup n ℂ) :
    ∀ k : ℕ,
      (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (U ^ (k : ℤ))) =
        (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) U) ^ k ∧
      (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (U ^ (-(k : ℤ)))) =
        (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) Uᴴ) ^ k := by
  have hinv : U⁻¹ = Uᴴ := Matrix.inv_eq_right_inv (Unitary.mul_star_self_of_mem hU)
  intro k
  constructor
  · rw [zpow_natCast, map_pow]
  · rw [Matrix.zpow_neg_natCast, ← Matrix.inv_pow', hinv, map_pow]

omit [Fintype n] [DecidableEq n] in
private lemma clm_pow_apply_eq_iterate (T : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n)
    (k : ℕ) (x : EuclideanSpace ℂ n) : (T ^ k) x = (⇑T)^[k] x := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [pow_succ']
    change T ((T ^ k) x) = (⇑T)^[k + 1] x
    rw [ih]
    exact (Function.iterate_succ_apply' (⇑T) k x).symm

private lemma sum_Icc_unitary_toEuclideanCLM_apply {U : Matrix n n ℂ}
    (hU : U ∈ Matrix.unitaryGroup n ℂ) (N : ℕ) (x : EuclideanSpace ℂ n) :
    (∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (U ^ m)) x =
      birkhoffSum (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) U) _root_.id (N + 1) x +
        birkhoffSum (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) Uᴴ) _root_.id (N + 1) x - x := by
  let T := Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) U
  let T' := Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) Uᴴ
  have hsplit : Finset.Icc (-(N : ℤ)) (N : ℤ) =
      (Finset.range (N + 1)).image (fun k : ℕ ↦ (k : ℤ)) ∪
        (Finset.Ico 1 (N + 1)).image (fun k : ℕ ↦ -(k : ℤ)) := by
    ext m
    simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_image, Finset.mem_range,
      Finset.mem_Ico]
    constructor
    · rintro ⟨hm1, hm2⟩
      rcases le_or_gt 0 m with hm0 | hm0
      · left
        refine ⟨m.toNat, ?_, Int.toNat_of_nonneg hm0⟩
        omega
      · right
        refine ⟨(-m).toNat, ⟨?_, ?_⟩, ?_⟩ <;> omega
    · rintro (⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩) <;> omega
  have hdisj : Disjoint
      ((Finset.range (N + 1)).image (fun k : ℕ ↦ (k : ℤ)))
      ((Finset.Ico 1 (N + 1)).image (fun k : ℕ ↦ -(k : ℤ))) := by
    rw [Finset.disjoint_left]
    intro m hm1 hm2
    simp only [Finset.mem_image, Finset.mem_range, Finset.mem_Ico] at hm1 hm2
    rcases hm1 with ⟨k₁, _, rfl⟩
    rcases hm2 with ⟨k₂, hk₂, hk⟩
    omega
  rw [FunLike.coe_sum, Finset.sum_apply, hsplit, Finset.sum_union hdisj,
    Finset.sum_image (by intro a _ b _ h; exact Int.ofNat.inj h),
    Finset.sum_image (by intro a _ b _ h; exact Int.ofNat.inj (neg_inj.mp h))]
  have hpos :
      ∑ k ∈ Finset.range (N + 1), (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (U ^ (k : ℤ))) x =
      birkhoffSum T _root_.id (N + 1) x := by
    rw [birkhoffSum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [(toEuclideanCLM_zpow U hU k).1]
    exact clm_pow_apply_eq_iterate T k x
  have hneg : ∑ k ∈ Finset.Ico 1 (N + 1),
      (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (U ^ (-(k : ℤ)))) x =
      birkhoffSum T' _root_.id (N + 1) x - x := by
    have hfull : ∑ k ∈ Finset.range (N + 1), (T' ^ k) x =
        birkhoffSum T' _root_.id (N + 1) x := by
      rw [birkhoffSum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      exact clm_pow_apply_eq_iterate T' k x
    have hcongr : ∑ k ∈ Finset.Ico 1 (N + 1),
        (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (U ^ (-(k : ℤ)))) x =
        ∑ k ∈ Finset.Ico 1 (N + 1), (T' ^ k) x := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [(toEuclideanCLM_zpow U hU k).2]
    have hico : ∑ k ∈ Finset.range (N + 1), (T' ^ k) x =
        (T' ^ 0) x + ∑ k ∈ Finset.Ico 1 (N + 1), (T' ^ k) x := by
      rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.zero_lt_succ N), zero_add]
    have h0 : (T' ^ 0) x = x := by simp
    rw [hcongr, ← hfull, hico, h0]
    abel
  rw [hpos, hneg]
  abel

/-- Symmetric `(2N + 1)⁻¹ ∑_{m=-N}^N U^m` mean ergodic theorem on `EuclideanSpace ℂ n →L[ℂ] ...`
for unitary matrices `U ∈ U(n)`. -/
theorem tendsto_symmetricAverage_unitary_toEuclideanCLM {U : Matrix n n ℂ}
    (hU : U ∈ Matrix.unitaryGroup n ℂ) :
    Tendsto (fun N : ℕ ↦
      ((2 * (N : ℂ) + 1)⁻¹ •
        ∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (U ^ m)))
      atTop (𝓝 (fixedSpaceProj U)) := by
  have hpt : ∀ x : EuclideanSpace ℂ n,
      Tendsto (fun N : ℕ ↦
        ((2 * (N : ℂ) + 1)⁻¹ •
          ∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
            Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (U ^ m)) x)
        atTop (𝓝 (fixedSpaceProj U x)) := by
    intro x
    have hUstar : Uᴴ ∈ Matrix.unitaryGroup n ℂ := Unitary.star_mem hU
    have hT1 := tendsto_birkhoffAverage_unitary_toEuclideanCLM hU x
    have hT2 := tendsto_birkhoffAverage_unitary_toEuclideanCLM hUstar x
    have hPstar : fixedSpaceProj Uᴴ = fixedSpaceProj U := by
      rw [fixedSpaceProj_def, fixedSpaceProj_def,
        fixedSubspace_conjTranspose_eq_of_mem_unitaryGroup hU]
    rw [hPstar] at hT2
    have hcoeff : Tendsto (fun N : ℕ ↦ ((N : ℂ) + 1) / (2 * (N : ℂ) + 1)) atTop
        (𝓝 ((1 / 2 : ℂ))) := by
      have hre : Tendsto (fun N : ℕ ↦ ((N : ℝ) + 1) / (2 * (N : ℝ) + 1)) atTop
          (𝓝 (1 / 2 : ℝ)) := by
        have heq : (fun N : ℕ ↦ ((N : ℝ) + 1) / (2 * (N : ℝ) + 1)) =ᶠ[atTop]
            fun N : ℕ ↦ (1 + (N : ℝ)⁻¹) / (2 + (N : ℝ)⁻¹) := by
          filter_upwards [eventually_ge_atTop 1] with N hN
          have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          field_simp [hN0]
        refine Tendsto.congr' heq.symm ?_
        have hinv := tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
        simpa only [Pi.div_def, Function.comp_def, add_zero, one_div] using
          ((tendsto_const_nhds (x := (1 : ℝ))).add hinv).div
            ((tendsto_const_nhds (x := (2 : ℝ))).add hinv) (by norm_num)
      have hc := Complex.continuous_ofReal.continuousAt.tendsto.comp hre
      simpa [Function.comp_def] using hc
    have hzero : Tendsto (fun N : ℕ ↦ (2 * (N : ℂ) + 1)⁻¹ • x) atTop (𝓝 0) := by
      have hsc : Tendsto (fun N : ℕ ↦ (2 * (N : ℂ) + 1)⁻¹) atTop (𝓝 0) := by
        have hre : Tendsto (fun N : ℕ ↦ (2 * (N : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
          refine Tendsto.inv_tendsto_atTop ?_
          exact tendsto_atTop_add_const_right _ 1
            ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop zero_lt_two)
        simpa [Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp hre
      simpa using hsc.smul (tendsto_const_nhds (x := x))
    have hlim : Tendsto (fun N : ℕ ↦
        (((N : ℂ) + 1) / (2 * (N : ℂ) + 1)) •
          birkhoffAverage ℂ (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) U) _root_.id (N + 1) x +
        (((N : ℂ) + 1) / (2 * (N : ℂ) + 1)) •
          birkhoffAverage ℂ (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) Uᴴ) _root_.id (N + 1) x -
        (2 * (N : ℂ) + 1)⁻¹ • x)
        atTop (𝓝 ((1 / 2 : ℂ) • fixedSpaceProj U x + (1 / 2 : ℂ) • fixedSpaceProj U x - 0)) := by
      refine ((hcoeff.smul (hT1.comp (tendsto_add_atTop_nat 1))).add
        (hcoeff.smul (hT2.comp (tendsto_add_atTop_nat 1)))).sub hzero
    have htarget : (1 / 2 : ℂ) • fixedSpaceProj U x + (1 / 2 : ℂ) • fixedSpaceProj U x - 0 =
        fixedSpaceProj U x := by
      rw [sub_zero, ← add_smul]
      norm_num
    rw [htarget] at hlim
    refine hlim.congr fun N ↦ ?_
    simp only [smul_apply, sum_Icc_unitary_toEuclideanCLM_apply hU N x,
      birkhoffAverage, Nat.cast_add, Nat.cast_one, smul_add, smul_sub, smul_smul]
    have h2N1 : 2 * (N : ℂ) + 1 ≠ 0 := by
      have : 0 < 2 * (N : ℝ) + 1 := by positivity
      exact_mod_cast this.ne'
    have hN1 : (N : ℂ) + 1 ≠ 0 := by
      have : 0 < (N : ℝ) + 1 := by positivity
      exact_mod_cast this.ne'
    have hmul : ((N : ℂ) + 1) / (2 * (N : ℂ) + 1) * ((N : ℂ) + 1)⁻¹ = (2 * (N : ℂ) + 1)⁻¹ := by
      field_simp [h2N1, hN1]
    rw [hmul]
  let A : ℕ → EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n := fun N ↦
    (2 * (N : ℂ) + 1)⁻¹ •
      ∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (U ^ m)
  have hmat : Tendsto (fun N ↦ (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)).symm (A N))
      atTop (𝓝 ((Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)).symm (fixedSpaceProj U))) := by
    change Tendsto (fun N i j ↦ (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)).symm (A N) i j)
      atTop (𝓝 fun i j ↦ (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)).symm (fixedSpaceProj U) i j)
    rw [tendsto_pi_nhds]
    intro i
    rw [tendsto_pi_nhds]
    intro j
    have heval := (PiLp.continuous_apply 2 (fun _ : n ↦ ℂ) i).continuousAt.tendsto.comp
      (hpt (EuclideanSpace.single j 1))
    have hAij : ∀ N : ℕ, (A N (EuclideanSpace.single j 1)) i =
        (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)).symm (A N) i j := by
      intro N
      have h1 : A N = Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)
          ((Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)).symm (A N)) :=
        (StarAlgEquiv.apply_symm_apply _ (A N)).symm
      conv_lhs => rw [h1]
      rw [Matrix.toEuclideanCLM_apply_apply]
      simp
    have hPij : (fixedSpaceProj U (EuclideanSpace.single j 1)) i =
        (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)).symm (fixedSpaceProj U) i j := by
      have h1 : fixedSpaceProj U = Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)
          ((Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)).symm (fixedSpaceProj U)) :=
        (StarAlgEquiv.apply_symm_apply _ (fixedSpaceProj U)).symm
      conv_lhs => rw [h1]
      rw [Matrix.toEuclideanCLM_apply_apply]
      simp
    rw [hPij] at heval
    exact heval.congr fun N ↦ hAij N
  have hback := Matrix.continuous_toEuclideanCLM.continuousAt.tendsto.comp hmat
  simpa only [Function.comp_def, StarAlgEquiv.apply_symm_apply] using hback

/-- Symmetric `(2N)⁻¹ ∑_{m=-N}^N U^m` mean ergodic theorem on `EuclideanSpace ℂ n →L[ℂ] ...`
for unitary matrices `U ∈ U(n)`. -/
theorem tendsto_symmetricAverage_two_mul_unitary_toEuclideanCLM {U : Matrix n n ℂ}
    (hU : U ∈ Matrix.unitaryGroup n ℂ) :
    Tendsto (fun N : ℕ ↦
      ((2 * (N : ℂ))⁻¹ •
        ∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (U ^ m)))
      atTop (𝓝 (fixedSpaceProj U)) := by
  have hratio : Tendsto (fun N : ℕ ↦ (2 * (N : ℂ) + 1) / (2 * (N : ℂ))) atTop (𝓝 1) := by
    have hre : Tendsto (fun N : ℕ ↦ (2 * (N : ℝ) + 1) / (2 * (N : ℝ))) atTop (𝓝 1) := by
      have heq : (fun N : ℕ ↦ (2 * (N : ℝ) + 1) / (2 * (N : ℝ))) =ᶠ[atTop]
          fun N : ℕ ↦ 1 + (2 * (N : ℝ))⁻¹ := by
        filter_upwards [eventually_ge_atTop 1] with N hN
        have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [hN0]
      refine Tendsto.congr' heq.symm ?_
      have hinv : Tendsto (fun N : ℕ ↦ (2 * (N : ℝ))⁻¹) atTop (𝓝 0) :=
        Tendsto.inv_tendsto_atTop
          ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop zero_lt_two)
      simpa using tendsto_const_nhds.add hinv
    simpa [Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp hre
  have hprod := hratio.smul (tendsto_symmetricAverage_unitary_toEuclideanCLM hU)
  rw [one_smul] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have h2N : 2 * (N : ℂ) ≠ 0 := by
    have : 0 < 2 * (N : ℝ) := by positivity
    exact_mod_cast this.ne'
  have h2N1 : 2 * (N : ℂ) + 1 ≠ 0 := by
    have : 0 < 2 * (N : ℝ) + 1 := by positivity
    exact_mod_cast this.ne'
  rw [smul_smul]
  congr 1
  field_simp [h2N, h2N1]

/-- **Von Neumann's Mean Ergodic Theorem for Unitary Matrices**:
`lim_{N → ∞} (2N)⁻¹ ∑_{m=-N}^N U^m = fixedProjMatrix U`. -/
theorem tendsto_symmetricAverage_unitary_matrix {U : Matrix n n ℂ}
    (hU : U ∈ Matrix.unitaryGroup n ℂ) :
    Tendsto (fun N : ℕ ↦
      ((2 * (N : ℂ))⁻¹ • ∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), U ^ m))
      atTop (𝓝 (fixedProjMatrix U)) := by
  have h := Matrix.continuous_toEuclideanCLM_symm.continuousAt.tendsto.comp
    (tendsto_symmetricAverage_two_mul_unitary_toEuclideanCLM hU)
  simpa only [Function.comp_def, map_smul, map_sum, StarAlgEquiv.symm_apply_apply,
    fixedProjMatrix_def] using h

/-- Symmetric `(2N + 1)⁻¹ ∑_{m=-N}^N U^m` mean ergodic theorem on `Matrix n n ℂ`
for unitary matrices `U ∈ U(n)`. -/
theorem tendsto_symmetricAverage_two_mul_add_one_unitary_matrix {U : Matrix n n ℂ}
    (hU : U ∈ Matrix.unitaryGroup n ℂ) :
    Tendsto (fun N : ℕ ↦
      ((2 * (N : ℂ) + 1)⁻¹ • ∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), U ^ m))
      atTop (𝓝 (fixedProjMatrix U)) := by
  have h := Matrix.continuous_toEuclideanCLM_symm.continuousAt.tendsto.comp
    (tendsto_symmetricAverage_unitary_toEuclideanCLM hU)
  simpa only [Function.comp_def, map_smul, map_sum, StarAlgEquiv.symm_apply_apply,
    fixedProjMatrix_def] using h

private lemma continuous_sum_complex {α ι : Type*} [TopologicalSpace α] (s : Finset ι)
    (f : ι → α → ℂ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Trace of the ergodic average: for `U ∈ U(n)`,
`lim_{N → ∞} (2N)⁻¹ ∑_{m=-N}^N tr(U^m) = dim_ℂ(fixedSubspace U)`. -/
theorem tendsto_trace_symmetricAverage_unitary {U : Matrix n n ℂ}
    (hU : U ∈ Matrix.unitaryGroup n ℂ) :
    Tendsto (fun N : ℕ ↦
      ((2 * (N : ℂ))⁻¹ * ∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (U ^ m).trace))
      atTop (𝓝 (Module.finrank ℂ (fixedSubspace U) : ℂ)) := by
  have hcont : Continuous (Matrix.trace : Matrix n n ℂ → ℂ) :=
    continuous_sum_complex Finset.univ (fun (i : n) (M : Matrix n n ℂ) ↦ M i i)
      fun i _ ↦ (continuous_apply i).comp (continuous_apply i)
  have h := hcont.continuousAt.tendsto.comp (tendsto_symmetricAverage_unitary_matrix hU)
  rw [trace_fixedProjMatrix_eq_finrank] at h
  simpa only [Function.comp_def, Matrix.trace_smul, smul_eq_mul, Matrix.trace_sum] using h

private lemma fixedSubspace_eq_bot_iff_det_sub_one_ne_zero (M : Matrix n n ℂ) :
    fixedSubspace M = ⊥ ↔ (M - 1).det ≠ 0 := by
  have hker : fixedSubspace M = ⊥ ↔ ¬ ∃ v : n → ℂ, v ≠ 0 ∧ (M - 1) *ᵥ v = 0 := by
    rw [Submodule.eq_bot_iff]
    constructor
    · rintro h ⟨v, hv0, hmul⟩
      have hv_mem : WithLp.toLp 2 v ∈ fixedSubspace M := by
        rw [fixedSubspace_def, LinearMap.mem_ker]
        ext i
        exact congrFun hmul i
      have h0 := h _ hv_mem
      apply hv0
      ext i
      exact congrArg (fun x : EuclideanSpace ℂ n ↦ x i) h0
    · intro h v hv
      by_contra hv0
      apply h
      refine ⟨v.ofLp, ?_, ?_⟩
      · intro h0
        apply hv0
        ext i
        exact congrFun h0 i
      · rw [fixedSubspace_def, LinearMap.mem_ker] at hv
        ext i
        exact congrArg (fun x : EuclideanSpace ℂ n ↦ x i) hv
  rw [hker, not_iff_not]
  exact Matrix.exists_mulVec_eq_zero_iff (M := M - 1)

/-- `fixedProjMatrix M = 0` if and only if `det(M - I) ≠ 0`. -/
theorem fixedProjMatrix_eq_zero_iff_det_sub_one_ne_zero (M : Matrix n n ℂ) :
    fixedProjMatrix M = 0 ↔ (M - 1).det ≠ 0 := by
  have hproj : fixedProjMatrix M = 0 ↔ fixedSpaceProj M = 0 := by
    constructor <;> intro h
    · rw [← toEuclideanCLM_fixedProjMatrix, h, map_zero]
    · rw [fixedProjMatrix_def, h, map_zero]
  rw [hproj, fixedSpaceProj_eq_zero_iff, fixedSubspace_eq_bot_iff_det_sub_one_ne_zero]

/-- `fixedProjMatrix M = 0` if and only if `1` is not an eigenvalue of `M`. -/
theorem fixedProjMatrix_eq_zero_iff_not_hasEigenvalue_one (M : Matrix n n ℂ) :
    fixedProjMatrix M = 0 ↔ ¬ Module.End.HasEigenvalue M.toLin' (1 : ℂ) := by
  rw [fixedProjMatrix_eq_zero_iff_det_sub_one_ne_zero, Module.End.hasEigenvalue_iff,
    not_not, Submodule.eq_bot_iff]
  have hiff : (∀ x : n → ℂ, x ∈ Module.End.eigenspace M.toLin' (1 : ℂ) → x = 0) ↔
      ¬ ∃ v : n → ℂ, v ≠ 0 ∧ (M - 1) *ᵥ v = 0 := by
    simp only [Module.End.mem_eigenspace_iff, one_smul, Matrix.toLin'_apply,
      Matrix.sub_mulVec, Matrix.one_mulVec, not_exists, not_and]
    constructor
    · intro h v hv hmul
      exact hv (h v (sub_eq_zero.mp hmul))
    · intro h v hv
      by_contra hv0
      exact h v hv0 (sub_eq_zero.mpr hv)
  rw [hiff, not_iff_not]
  exact (Matrix.exists_mulVec_eq_zero_iff (M := M - 1)).symm

/-- `fixedProjMatrix M = 0` if and only if `1` is not a root of `M.charpoly`. -/
theorem fixedProjMatrix_eq_zero_iff_not_isRoot_charpoly_one (M : Matrix n n ℂ) :
    fixedProjMatrix M = 0 ↔ ¬ M.charpoly.IsRoot (1 : ℂ) := by
  rw [fixedProjMatrix_eq_zero_iff_det_sub_one_ne_zero, Polynomial.IsRoot.def, Matrix.eval_charpoly]
  have hscalar : Matrix.scalar n (1 : ℂ) = 1 := rfl
  rw [hscalar]
  have hneg : (1 : Matrix n n ℂ) - M = -(M - 1) := by abel
  rw [hneg, Matrix.det_neg]
  simp

/-- `fixedProjMatrix M = 0` if and only if `1 ∉ spectrum ℂ M`. -/
theorem fixedProjMatrix_eq_zero_iff_not_mem_spectrum_one (M : Matrix n n ℂ) :
    fixedProjMatrix M = 0 ↔ (1 : ℂ) ∉ spectrum ℂ M := by
  rw [fixedProjMatrix_eq_zero_iff_det_sub_one_ne_zero, spectrum.mem_iff, not_not,
    Algebra.algebraMap_eq_smul_one, one_smul, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  have hneg : (1 : Matrix n n ℂ) - M = -(M - 1) := by abel
  rw [hneg, Matrix.det_neg]
  simp

end MeanErgodicUnitary

end Papers.arxiv_2505_14947

end

end
