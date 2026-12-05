module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dang Duc Trong, Bui Thanh Duy, Nguyen Dang
   Minh, "A Source Identification Problem for the Bi-Parabolic Equation Containing a
   Poly-harmonic Operator", arXiv:2509.24470 (arXiv:2509.24470v1),
   https://arxiv.org/abs/2509.24470, DOI: https://doi.org/10.1016/j.bulsci.2025.103736.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_24470.IllPosedness
public import Papers.arxiv_2509_24470.QualitativeConvergence
public import Papers.arxiv_2509_24470.ConvergenceRate
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Measure.Haar.EuclideanSpace

/-!
# Gaussian Analytical Benchmark, Quadrature Errors, and Zero-Crossing Non-Vacuity

This module formalizes the one-dimensional Gaussian benchmark problem and discrete quadrature error
formulas of the numerical section, together with an explicit sign-changing kernel `H_ψ` whose
frequency zero set `𝒵_ψ` is nonempty while jointly instantiating uniqueness, Hadamard instability,
qualitative `H^s(ℝ)` convergence, and quantitative polynomial convergence rates under standard Lean
axioms for `arXiv:2509.24470v1`.

## Main declarations

* `benchmarkSourceFun`, `benchmarkSource`, `benchmarkFinalDataFun`, `benchmarkFinalData`,
  `forwardOp_benchmarkSource`: exact spatial Gaussian source `e^{-x²}`, integral final data
  `∫₀¹ (s / √(4s + 1)) e^{-x² / (4s + 1)} ds`, regularity in `Lᵖ(ℝ) ∩ H^γ(ℝ)` for all `p > 0` and
  `γ ∈ ℝ`, and exact forward identity `𝐊_1 benchmarkSource = benchmarkFinalData`.
* `benchmarkTrajectoryFun`, `coeFn_duhamelCurve_benchmarkSource`, `isBiParabolicSolution_benchmark`:
  pointwise space-time Duhamel integral, vanishing initial value and velocity at `t = 0`, agreement
  at `t = 1` with `benchmarkFinalDataFun`, and strong `L²`-valued bi-parabolic PDE satisfaction.
* `gridStep`, `uniformGridPoint`, `noisyGridSample`, `discreteAbsL2Error`, `discreteRelL2Error`,
  `discreteRelL2Error_eq_sqrt_div_sqrt`: uniform spatial grid, additive noise model, and discrete
  quadrature absolute/relative `L²` errors with `√dx` cancellation.
* `signChangingPsi`, `biParabolicKernel_signChangingPsi_zero`,
  `tendsto_sq_mul_biParabolicKernel_signChangingPsi`, `nonempty_freqZeroSet_signChangingPsi`,
  `joint_signChanging_benchmark_convergence`: sign-changing temporal profile with `𝒵_ψ ≠ ∅` and
  joint instantiation of uniqueness, Hadamard instability, qualitative convergence, and polynomial
  convergence rate on `(signChangingPsi, benchmarkSource)`.

## Source correspondence

Formalizes Section 6 and intended-domain sign-changing kernel non-vacuity from `arXiv:2509.24470v1`
(`DDT-source_bulletin-Duy-04-09-20h30.tex`):
* Analytical 1D bi-parabolic Gaussian benchmark (`T = σ = 1`, `ψ = 1`): Section 6, lines 965–968.
* Uniform spatial grid, noisy samples, and discrete `L²` errors: Section 6, lines 969–971 and
  1008–1021.
* Sign-changing `ψ` with nonempty frequency zero set `𝒵_ψ ≠ ∅`: Section 1, lines 135–138, wired
  jointly to Sections 2, 4, and 5.
-/

public section
noncomputable section
namespace Papers.arxiv_2509_24470

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

local notation "E1" => EuclideanSpace ℝ (Fin 1)
local notation "L2_1" => Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 1)))

/-! ### 1. One-dimensional Euclidean-real bridge and Gaussian Fourier helpers -/

private lemma norm_sq_eq_coord_sq (x : E1) : ‖x‖ ^ 2 = (x 0) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs]
private lemma inner_eq_coord_mul (x z : E1) : inner ℝ x z = x 0 * z 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_one, RCLike.inner_apply, conj_trivial, mul_comm]
private lemma integral_coord_eq {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (g : ℝ → G) : (∫ x : E1, g (EuclideanSpace.proj (0 : Fin 1) x)) = ∫ t : ℝ, g t :=
  (TauCeti.volume_preserving_euclideanSpace_proj (0 : Fin 1)).integral_comp
    (TauCeti.measurableEmbedding_euclideanSpace_proj (0 : Fin 1)) g
private lemma integrable_coord_iff {G : Type*} [NormedAddCommGroup G] {g : ℝ → G} :
    Integrable (fun x : E1 ↦ g (EuclideanSpace.proj (0 : Fin 1) x)) volume ↔ Integrable g volume :=
  (TauCeti.volume_preserving_euclideanSpace_proj (0 : Fin 1)).integrable_comp_emb
    (TauCeti.measurableEmbedding_euclideanSpace_proj (0 : Fin 1))
private lemma integrable_gaussian_coord {a : ℝ} (ha : 0 < a) :
    Integrable (fun x : E1 ↦ Real.exp (-a * (x 0) ^ 2)) volume :=
  integrable_coord_iff.mpr (integrable_exp_neg_mul_sq ha)
private lemma memLp_of_le_gaussian {f : E1 → ℂ} (hf_m : AEStronglyMeasurable f volume)
    {C a : ℝ} (hC : 0 ≤ C) (ha : 0 < a) (hb : ∀ x : E1, ‖f x‖ ≤ C * Real.exp (-a * (x 0) ^ 2))
    {p : ℝ} (hp : 0 < p) : MemLp f (ENNReal.ofReal p) volume := by
  rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top
    (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top hf_m, ENNReal.toReal_ofReal hp.le]
  have hint := (integrable_gaussian_coord (mul_pos ha hp)).const_mul (C ^ p)
  refine lt_of_le_of_lt (lintegral_mono fun x ↦ ?_) hint.hasFiniteIntegral
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le,
    show ‖C ^ p * Real.exp (-(a * p) * (x 0) ^ 2)‖ₑ =
      ENNReal.ofReal (C ^ p * Real.exp (-(a * p) * (x 0) ^ 2)) by
        rw [← ofReal_norm, Real.norm_of_nonneg (by positivity)]]
  refine ENNReal.ofReal_le_ofReal ((Real.rpow_le_rpow (norm_nonneg _) (hb x) hp.le).trans_eq ?_)
  rw [Real.mul_rpow hC (Real.exp_pos _).le, ← Real.exp_mul]; congr 2; ring
private lemma fourier_gaussian_1d {a : ℝ} (ha : 0 < a) (ξ : ℝ) :
    (∫ t : ℝ, Complex.exp (-Complex.I * ((t * ξ : ℝ) : ℂ)) * (Real.exp (-a * t ^ 2) : ℂ)) =
      ((Real.sqrt (Real.pi / a) * Real.exp (-ξ ^ 2 / (4 * a)) : ℝ) : ℂ) := by
  have hb : 0 < ((a : ℂ)).re := by simpa using ha
  have hlhs : (fun t : ℝ ↦
      Complex.exp (-Complex.I * ((t * ξ : ℝ) : ℂ)) * (Real.exp (-a * t ^ 2) : ℂ)) =
      fun t : ℝ ↦ Complex.exp (Complex.I * -(ξ : ℂ) * (t : ℂ)) *
        Complex.exp (-(a : ℂ) * (t : ℂ) ^ 2) := by
    ext t; rw [Complex.ofReal_exp]; congr 2 <;> · push_cast; ring
  have hpow : (((Real.pi : ℂ) / (a : ℂ)) ^ (1 / 2 : ℂ)) = ((Real.sqrt (Real.pi / a) : ℝ) : ℂ) := by
    rw [show (Real.pi : ℂ) / (a : ℂ) = ((Real.pi / a : ℝ) : ℂ) by push_cast; rfl,
      show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cpow (by positivity : 0 ≤ Real.pi / a), Real.sqrt_eq_rpow]
  have hexp : Complex.exp (-(-(ξ : ℂ)) ^ 2 / (4 * (a : ℂ))) =
      ((Real.exp (-ξ ^ 2 / (4 * a)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]; congr 1; push_cast; ring
  rw [hlhs, fourierIntegral_gaussian hb (-(ξ : ℂ)), hpow, hexp, Complex.ofReal_mul]

/-! ### 2. Analytical 1D Gaussian benchmark (`d = 1`, `T = 1`, `σ = 1`, `ψ = 1`) -/

/-- Exact spatial Gaussian source function `f(x) = exp(-‖x‖²)` on `ℝ¹`. -/
def benchmarkSourceFun (x : E1) : ℂ := Complex.exp (-((‖x‖ : ℂ) ^ 2))

/-- Definitional unfolding of `benchmarkSourceFun`. -/
theorem benchmarkSourceFun_def (x : E1) :
    benchmarkSourceFun x = Complex.exp (-((‖x‖ : ℂ) ^ 2)) := by rw [benchmarkSourceFun]

/-- Real-exponential representation `benchmarkSourceFun x = (Real.exp (-‖x‖²) : ℂ)`. -/
theorem benchmarkSourceFun_eq_ofReal_exp (x : E1) :
    benchmarkSourceFun x = ((Real.exp (-‖x‖ ^ 2) : ℝ) : ℂ) := by
  rw [benchmarkSourceFun_def, Complex.ofReal_exp]; congr 1; push_cast; ring

/-- Integrability of `benchmarkSourceFun` on `ℝ¹`. -/
theorem integrable_benchmarkSourceFun : Integrable benchmarkSourceFun volume := by
  rw [show benchmarkSourceFun = fun x : E1 ↦ ((Real.exp (-1 * (x 0) ^ 2) : ℝ) : ℂ) by
    ext x; rw [benchmarkSourceFun_eq_ofReal_exp, norm_sq_eq_coord_sq, neg_one_mul]]
  exact Integrable.ofReal (integrable_gaussian_coord zero_lt_one)

/-- Membership of `benchmarkSourceFun` in `Lᵖ(ℝ¹; ℂ)` for every real `p > 0`. -/
theorem memLp_benchmarkSourceFun_ofReal {p : ℝ} (hp : 0 < p) :
    MemLp benchmarkSourceFun (ENNReal.ofReal p) volume :=
  memLp_of_le_gaussian integrable_benchmarkSourceFun.aestronglyMeasurable zero_le_one zero_lt_one
    (fun x ↦ by rw [benchmarkSourceFun_eq_ofReal_exp, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le, norm_sq_eq_coord_sq, one_mul, neg_one_mul]) hp

/-- Square-integrability of `benchmarkSourceFun` on `ℝ¹`. -/
theorem memLp_benchmarkSourceFun_two : MemLp benchmarkSourceFun 2 volume := by
  simpa using memLp_benchmarkSourceFun_ofReal zero_lt_two

/-- Bundled `L²(ℝ¹; ℂ)` Gaussian source `benchmarkSource`. -/
def benchmarkSource : L2_1 := memLp_benchmarkSourceFun_two.toLp benchmarkSourceFun

/-- Definitional unfolding of `benchmarkSource`. -/
theorem benchmarkSource_def :
    benchmarkSource = memLp_benchmarkSourceFun_two.toLp benchmarkSourceFun := by
  rw [benchmarkSource]

/-- The Gaussian benchmark source `benchmarkSource` is nonzero in `L²(ℝ¹; ℂ)`. -/
theorem benchmarkSource_ne_zero : benchmarkSource ≠ 0 := by
  have hsq : ‖benchmarkSource‖ ^ 2 = Real.sqrt (Real.pi / 2) := by
    rw [benchmarkSource_def, memLp_benchmarkSourceFun_two.norm_toLp_sq,
      show (fun x : E1 ↦ ‖benchmarkSourceFun x‖ ^ 2) = fun x : E1 ↦
        (fun t : ℝ ↦ Real.exp (-2 * t ^ 2)) (EuclideanSpace.proj (0 : Fin 1) x) by
          ext x
          rw [benchmarkSourceFun_eq_ofReal_exp, Complex.norm_real, Real.norm_eq_abs, sq_abs,
            ← Real.exp_nat_mul, norm_sq_eq_coord_sq]
          dsimp; congr 1; ring,
      integral_coord_eq (fun t : ℝ ↦ Real.exp (-2 * t ^ 2)), integral_gaussian 2]
  have hpos : 0 < ‖benchmarkSource‖ ^ 2 := hsq ▸ Real.sqrt_pos.mpr (by positivity)
  exact fun h0 ↦ (by simp [h0] : ¬ (0 < ‖benchmarkSource‖ ^ 2)) hpos

/-- Membership of `benchmarkSource` in `Lᵖ(ℝ¹; ℂ)` for every real `p > 0`
(including `1 < p < 2`). -/
theorem memLp_benchmarkSource_ofReal {p : ℝ} (hp : 0 < p) :
    MemLp benchmarkSource (ENNReal.ofReal p) volume :=
  (memLp_benchmarkSourceFun_ofReal hp).ae_eq memLp_benchmarkSourceFun_two.coeFn_toLp.symm

/-- Explicit unitary Fourier transform of `benchmarkSource`:
`ℱ(benchmarkSource)(z) = (√2)⁻¹ exp(-‖z‖² / 4)` almost everywhere on `ℝ¹`. -/
theorem unitaryFourier_benchmarkSource :
    ⇑(unitaryFourier 1 benchmarkSource) =ᵐ[volume]
      fun z : E1 ↦ (((Real.sqrt 2)⁻¹ * Real.exp (-‖z‖ ^ 2 / 4) : ℝ) : ℂ) := by
  filter_upwards [coeFn_unitaryFourier_of_integrable integrable_benchmarkSourceFun
    memLp_benchmarkSourceFun_two] with z hz
  rw [benchmarkSource_def] at *; rw [hz, pow_one, Complex.real_smul]
  have hint : (∫ x : E1, Complex.exp (-Complex.I * (inner ℝ x z : ℝ)) • benchmarkSourceFun x) =
      ((Real.sqrt (Real.pi / 1) * Real.exp (-(z 0) ^ 2 / (4 * 1)) : ℝ) : ℂ) := by
    rw [show (fun x : E1 ↦ Complex.exp (-Complex.I * (inner ℝ x z : ℝ)) • benchmarkSourceFun x) =
        fun x : E1 ↦ (fun t : ℝ ↦ Complex.exp (-Complex.I * ((t * z 0 : ℝ) : ℂ)) *
          (Real.exp (-1 * t ^ 2) : ℂ)) (EuclideanSpace.proj (0 : Fin 1) x) by
      ext x; rw [smul_eq_mul, inner_eq_coord_mul, benchmarkSourceFun_eq_ofReal_exp,
        norm_sq_eq_coord_sq]; dsimp; rw [neg_one_mul],
      integral_coord_eq (fun t : ℝ ↦ Complex.exp (-Complex.I * ((t * z 0 : ℝ) : ℂ)) *
        (Real.exp (-1 * t ^ 2) : ℂ)), fourier_gaussian_1d zero_lt_one (z 0)]
  rw [hint, ← Complex.ofReal_mul]; congr 1
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  rw [div_one, mul_one, ← norm_sq_eq_coord_sq, Real.sqrt_mul zero_le_two Real.pi, mul_inv]
  field_simp [hpi]

/-- Smoothness of `benchmarkSource` in every fractional Sobolev space `H^γ(ℝ¹)` (`γ ∈ ℝ`). -/
theorem memSobolevHs_benchmarkSource (γ : ℝ) : MemSobolevHs 1 γ benchmarkSource := by
  rcases le_or_gt γ 0 with hγ | hγ
  · exact (memSobolevHs_zero 1 benchmarkSource).mono hγ
  · refine memSobolevHs_of_integrable ?_
    let M : ℝ := max 1 (4 * γ)
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left 1 (4 * γ))
    have hw_c : Continuous fun z : E1 ↦ (1 + ‖z‖ ^ 2) ^ γ :=
      (by fun_prop : Continuous fun z : E1 ↦ 1 + ‖z‖ ^ 2).rpow_const
        fun _ ↦ Or.inl (by positivity : (0 : ℝ) < _).ne'
    refine ((integrable_gaussian_coord (by norm_num : (0 : ℝ) < 1 / 4)).const_mul
      (M ^ γ / 2)).mono' (hw_c.aestronglyMeasurable.mul
        ((Lp.aestronglyMeasurable _).norm.pow 2)) ?_
    filter_upwards [unitaryFourier_benchmarkSource] with z hz
    rw [Real.norm_of_nonneg (by positivity), hz, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      mul_pow, inv_pow, Real.sq_sqrt zero_le_two, ← Real.exp_nat_mul, norm_sq_eq_coord_sq]
    let u : ℝ := (z 0) ^ 2; have hu : 0 ≤ u := sq_nonneg (z 0)
    have h1_le : 1 ≤ M / (4 * γ) := (one_le_div (by positivity)).mpr (le_max_right 1 (4 * γ))
    have hlin : 1 + u ≤ M * Real.exp (u / (4 * γ)) := by
      have hexp := Real.add_one_le_exp (u / (4 * γ))
      have hmul : 1 * u ≤ (M / (4 * γ)) * u := mul_le_mul_of_nonneg_right h1_le hu
      have h1 : 1 + u ≤ M * (1 + u / (4 * γ)) := by
        have heq : M * (1 + u / (4 * γ)) = M + (M / (4 * γ)) * u := by ring
        linarith [le_max_left 1 (4 * γ)]
      exact h1.trans (mul_le_mul_of_nonneg_left (by linarith) hM_pos.le)
    have hrpow : (1 + u) ^ γ ≤ M ^ γ * Real.exp (u / 4) := by
      refine (Real.rpow_le_rpow (by positivity) hlin hγ.le).trans_eq ?_
      rw [Real.mul_rpow hM_pos.le (Real.exp_pos _).le, ← Real.exp_mul]
      congr 2; field_simp [hγ.ne']
    calc (1 + (z 0) ^ 2) ^ γ * (2⁻¹ * Real.exp ((2 : ℕ) * (-(z 0) ^ 2 / 4)))
        ≤ (M ^ γ * Real.exp (u / 4)) * (2⁻¹ * Real.exp ((2 : ℕ) * (-u / 4))) :=
          mul_le_mul_of_nonneg_right hrpow (by positivity)
      _ = M ^ γ / 2 * Real.exp (-(1 / 4) * (z 0) ^ 2) := by
          rw [show (M ^ γ * Real.exp (u / 4)) * (2⁻¹ * Real.exp ((2 : ℕ) * (-u / 4))) =
            M ^ γ / 2 * (Real.exp (u / 4) * Real.exp ((2 : ℕ) * (-u / 4))) by ring,
            ← Real.exp_add]; congr 2; dsimp [u]; ring

/-- Pointwise space-time Duhamel trajectory
`u(x, t) = ∫₀ᵗ (s / √(4s + 1)) exp(-x² / (4s + 1)) ds` of the 1D Gaussian benchmark. -/
def benchmarkTrajectoryFun (x t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, (s / Real.sqrt (4 * s + 1)) * Real.exp (-(x ^ 2) / (4 * s + 1))

/-- Definitional unfolding of `benchmarkTrajectoryFun`. -/
theorem benchmarkTrajectoryFun_def (x t : ℝ) : benchmarkTrajectoryFun x t =
    ∫ s in (0 : ℝ)..t, (s / Real.sqrt (4 * s + 1)) * Real.exp (-(x ^ 2) / (4 * s + 1)) := by
  rw [benchmarkTrajectoryFun]

/-- Initial value condition `u(x, 0) = 0` for `benchmarkTrajectoryFun`. -/
@[simp] theorem benchmarkTrajectoryFun_zero (x : ℝ) : benchmarkTrajectoryFun x 0 = 0 := by
  simp [benchmarkTrajectoryFun_def]

/-- Time derivative of `benchmarkTrajectoryFun x` for `t > -1 / 4`. -/
theorem hasStrictDerivAt_benchmarkTrajectoryFun {x t : ℝ} (ht : -1 / 4 < t) :
    HasStrictDerivAt (benchmarkTrajectoryFun x)
      ((t / Real.sqrt (4 * t + 1)) * Real.exp (-(x ^ 2) / (4 * t + 1))) t := by
  let g : ℝ → ℝ := fun s ↦ (s / Real.sqrt (4 * s + 1)) * Real.exp (-(x ^ 2) / (4 * s + 1))
  have hg_m : Measurable g := (measurable_id.div (Real.continuous_sqrt.measurable.comp
    ((measurable_const.mul measurable_id).add measurable_const))).mul
    (Real.continuous_exp.measurable.comp (measurable_const.div
      ((measurable_const.mul measurable_id).add measurable_const)))
  have hg_c : ∀ s, -1 / 4 < s → ContinuousAt g s := fun s hs ↦ by
    have hpos : 0 < 4 * s + 1 := by linarith
    have hlin : ContinuousAt (fun r : ℝ ↦ 4 * r + 1) s := Continuous.continuousAt (by fun_prop)
    exact (continuousAt_id.div (Real.continuous_sqrt.continuousAt.comp hlin)
      (Real.sqrt_pos.mpr hpos).ne').mul
      (Real.continuous_exp.continuousAt.comp (continuousAt_const.div hlin hpos.ne'))
  have hg_int : IntervalIntegrable g volume 0 t := ContinuousOn.intervalIntegrable fun s hs ↦
    (hg_c s (by rcases Set.mem_uIcc.mp hs with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith)).continuousWithinAt
  exact (intervalIntegral.integral_hasStrictDerivAt_right hg_int
    hg_m.stronglyMeasurable.stronglyMeasurableAtFilter (hg_c t ht)).congr_of_eventuallyEq
    (Eventually.of_forall fun u ↦ (benchmarkTrajectoryFun_def x u).symm)

/-- Initial velocity condition `∂_t u(x, 0) = 0` for `benchmarkTrajectoryFun`. -/
@[simp] theorem deriv_benchmarkTrajectoryFun_zero (x : ℝ) :
    deriv (benchmarkTrajectoryFun x) 0 = 0 := by
  simpa using (hasStrictDerivAt_benchmarkTrajectoryFun (x := x)
    (by norm_num : -1 / 4 < (0 : ℝ))).hasDerivAt.deriv

/-- Final-time spatial data function
`h(x) = ∫_{(0, 1)} (s / √(4s + 1)) exp(-‖x‖² / (4s + 1)) ds` on `ℝ¹`. -/
def benchmarkFinalDataFun (x : E1) : ℂ := ((∫ s in Set.Ioo (0 : ℝ) 1,
  (s / Real.sqrt (4 * s + 1)) * Real.exp (-(‖x‖ ^ 2) / (4 * s + 1)) : ℝ) : ℂ)

/-- Definitional unfolding of `benchmarkFinalDataFun`. -/
theorem benchmarkFinalDataFun_def (x : E1) : benchmarkFinalDataFun x = ((∫ s in Set.Ioo (0 : ℝ) 1,
    (s / Real.sqrt (4 * s + 1)) * Real.exp (-(‖x‖ ^ 2) / (4 * s + 1)) : ℝ) : ℂ) := by
  rw [benchmarkFinalDataFun]

/-- Evaluation of `benchmarkTrajectoryFun` at `t = 1` recovers `benchmarkFinalDataFun`. -/
theorem benchmarkTrajectoryFun_one (x : E1) :
    ((benchmarkTrajectoryFun (x 0) 1 : ℝ) : ℂ) = benchmarkFinalDataFun x := by
  rw [benchmarkTrajectoryFun_def, benchmarkFinalDataFun_def, norm_sq_eq_coord_sq,
    intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]

private lemma trajectory_integrand_bound {t s y : ℝ} (ht : 0 < t) (hs : s ∈ Set.Ioo 0 t) :
    0 ≤ (s / Real.sqrt (4 * s + 1)) * Real.exp (-(y ^ 2) / (4 * s + 1)) ∧
      (s / Real.sqrt (4 * s + 1)) * Real.exp (-(y ^ 2) / (4 * s + 1)) ≤
        t * Real.exp (-(1 / (4 * t + 1)) * y ^ 2) := by
  have hs1 : (1 : ℝ) ≤ 4 * s + 1 := by linarith [hs.1]
  have hsqrt1 : 1 ≤ Real.sqrt (4 * s + 1) := by simpa using Real.sqrt_le_sqrt hs1
  have hdiv_le : s / Real.sqrt (4 * s + 1) ≤ t := (div_le_self hs.1.le hsqrt1).trans hs.2.le
  have hexp_le : Real.exp (-(y ^ 2) / (4 * s + 1)) ≤ Real.exp (-(1 / (4 * t + 1)) * y ^ 2) := by
    refine Real.exp_le_exp.mpr ?_
    have h4s : 0 < 4 * s + 1 := by linarith [hs.1]
    have h4st : 4 * s + 1 ≤ 4 * t + 1 := by linarith [hs.2]
    have hq : y ^ 2 / (4 * t + 1) ≤ y ^ 2 / (4 * s + 1) :=
      div_le_div_of_nonneg_left (sq_nonneg y) h4s h4st
    linarith [show -(1 / (4 * t + 1)) * y ^ 2 = -(y ^ 2 / (4 * t + 1)) by ring,
      show -(y ^ 2) / (4 * s + 1) = -(y ^ 2 / (4 * s + 1)) by ring]
  exact ⟨mul_nonneg (div_nonneg hs.1.le (Real.sqrt_nonneg _)) (Real.exp_pos _).le,
    mul_le_mul hdiv_le hexp_le (Real.exp_pos _).le ht.le⟩
private lemma continuous_benchmarkTrajectory_coord {t : ℝ} (ht : 0 ≤ t) :
    Continuous fun x : E1 ↦ ((benchmarkTrajectoryFun (x 0) t : ℝ) : ℂ) := by
  let g : E1 → ℝ → ℝ := fun x s ↦
    (s / Real.sqrt (4 * max 0 s + 1)) * Real.exp (-((x 0) ^ 2) / (4 * max 0 s + 1))
  have hden : Continuous fun p : E1 × ℝ ↦ 4 * max (0 : ℝ) p.2 + 1 :=
    (continuous_const.mul (continuous_const.max continuous_snd)).add continuous_const
  have hx0 : Continuous fun p : E1 × ℝ ↦ -((p.1 0) ^ 2) :=
    ((PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).comp continuous_fst).pow 2 |>.neg
  have hg_cont : Continuous (Function.uncurry g) := (continuous_snd.div
    (Real.continuous_sqrt.comp hden) fun p ↦ (Real.sqrt_pos.mpr
      (by linarith [le_max_left (0 : ℝ) p.2])).ne').mul (Real.continuous_exp.comp
    (hx0.div hden fun p ↦ by linarith [le_max_left (0 : ℝ) p.2]))
  have heq : (fun x : E1 ↦ benchmarkTrajectoryFun (x 0) t) =
      fun x : E1 ↦ ∫ s in (0 : ℝ)..t, g x s := by
    ext x; rw [benchmarkTrajectoryFun_def]
    exact intervalIntegral.integral_congr fun s hs ↦ by
      rw [Set.uIcc_of_le ht] at hs; simp only [g, max_eq_right hs.1]
  rw [show (fun x : E1 ↦ ((benchmarkTrajectoryFun (x 0) t : ℝ) : ℂ)) =
    Complex.ofReal ∘ fun x : E1 ↦ benchmarkTrajectoryFun (x 0) t from rfl, heq]
  exact Complex.continuous_ofReal.comp
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hg_cont 0 t)
private lemma norm_benchmarkTrajectory_coord_le {t : ℝ} (ht : 0 ≤ t) (x : E1) :
    ‖((benchmarkTrajectoryFun (x 0) t : ℝ) : ℂ)‖ ≤
      t ^ 2 * Real.exp (-(1 / (4 * t + 1)) * (x 0) ^ 2) := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp
  · rw [benchmarkTrajectoryFun_def, intervalIntegral.integral_of_le ht,
      integral_Ioc_eq_integral_Ioo, Complex.norm_real, Real.norm_eq_abs]
    let B : ℝ := t * Real.exp (-(1 / (4 * t + 1)) * (x 0) ^ 2)
    have hnn : 0 ≤ ∫ s in Set.Ioo 0 t,
        (s / Real.sqrt (4 * s + 1)) * Real.exp (-((x 0) ^ 2) / (4 * s + 1)) :=
      setIntegral_nonneg measurableSet_Ioo fun s hs ↦ (trajectory_integrand_bound ht_pos hs).1
    have hint_lhs : IntegrableOn (fun s ↦
        (s / Real.sqrt (4 * s + 1)) * Real.exp (-((x 0) ^ 2) / (4 * s + 1))) (Set.Ioo 0 t) volume :=
      (integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := B)).mono'
        (((measurable_id.div (Real.continuous_sqrt.measurable.comp ((measurable_const.mul
          measurable_id).add measurable_const))).mul (Real.continuous_exp.measurable.comp
          (measurable_const.div ((measurable_const.mul measurable_id).add measurable_const))))
          ).aestronglyMeasurable (by
            filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
            rw [Real.norm_of_nonneg (trajectory_integrand_bound ht_pos hs).1]
            exact (trajectory_integrand_bound ht_pos hs).2)
    rw [abs_of_nonneg hnn]
    refine (setIntegral_mono_on hint_lhs (integrableOn_const (hs := measure_Ioo_lt_top.ne))
      measurableSet_Ioo fun s hs ↦ (trajectory_integrand_bound ht_pos hs).2).trans_eq ?_
    rw [setIntegral_const, Measure.real, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal ht,
      smul_eq_mul]; dsimp [B]; ring
private lemma integrable_benchmarkTrajectory_coord {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun x : E1 ↦ ((benchmarkTrajectoryFun (x 0) t : ℝ) : ℂ)) volume :=
  ((integrable_gaussian_coord (by positivity : 0 < 1 / (4 * t + 1))).const_mul (t ^ 2)).mono'
    (continuous_benchmarkTrajectory_coord ht).aestronglyMeasurable
    (ae_of_all _ (norm_benchmarkTrajectory_coord_le ht))
private lemma memLp_benchmarkTrajectory_coord_two {t : ℝ} (ht : 0 ≤ t) :
    MemLp (fun x : E1 ↦ ((benchmarkTrajectoryFun (x 0) t : ℝ) : ℂ)) 2 volume := by
  simpa using memLp_of_le_gaussian (continuous_benchmarkTrajectory_coord ht).aestronglyMeasurable
    (sq_nonneg t) (by positivity : 0 < 1 / (4 * t + 1)) (norm_benchmarkTrajectory_coord_le ht)
    zero_lt_two

/-- Integrability of `benchmarkFinalDataFun` on `ℝ¹`. -/
theorem integrable_benchmarkFinalDataFun : Integrable benchmarkFinalDataFun volume := by
  simpa only [benchmarkTrajectoryFun_one] using integrable_benchmarkTrajectory_coord zero_le_one

/-- Square-integrability of `benchmarkFinalDataFun` on `ℝ¹`. -/
theorem memLp_benchmarkFinalDataFun_two : MemLp benchmarkFinalDataFun 2 volume := by
  simpa only [benchmarkTrajectoryFun_one] using memLp_benchmarkTrajectory_coord_two zero_le_one

/-- Bundled `L²(ℝ¹; ℂ)` final data `benchmarkFinalData` of the 1D Gaussian benchmark. -/
def benchmarkFinalData : L2_1 := memLp_benchmarkFinalDataFun_two.toLp benchmarkFinalDataFun

/-- Definitional unfolding of `benchmarkFinalData`. -/
theorem benchmarkFinalData_def :
    benchmarkFinalData = memLp_benchmarkFinalDataFun_two.toLp benchmarkFinalDataFun := by
  rw [benchmarkFinalData]

private lemma biParabolicKernel_const_one {t : ℝ} (ht : 0 ≤ t) (ν : ℝ) :
    biParabolicKernel t (fun _ ↦ 1) ν = ∫ s in Set.Ioo 0 t, s * Real.exp (-s * ν) := by
  rw [biParabolicKernel_eq_intervalIntegral ht]
  have hcomp := intervalIntegral.integral_comp_sub_left
    (fun s ↦ Real.exp (-s * ν) * s * 1) t (a := 0) (b := t)
  simp only [sub_self, sub_zero] at hcomp
  rw [show (∫ x in (0 : ℝ)..t, Real.exp (-(t - x) * ν) * (t - x) * 1) =
    ∫ s in (0 : ℝ)..t, s * Real.exp (-s * ν) by
      rw [hcomp]; exact intervalIntegral.integral_congr fun _ _ ↦ by ring,
    intervalIntegral.integral_of_le ht, integral_Ioc_eq_integral_Ioo]
private lemma fourier_benchmarkTrajectory_1d {t : ℝ} (ht : 0 < t) (ξ : ℝ) :
    (((Real.sqrt (2 * Real.pi))⁻¹ : ℝ) : ℂ) *
        (∫ y : ℝ, Complex.exp (-Complex.I * ((y * ξ : ℝ) : ℂ)) *
          ((benchmarkTrajectoryFun y t : ℝ) : ℂ)) =
      ((biParabolicKernel t (fun _ ↦ 1) (ξ ^ 2) : ℝ) : ℂ) *
        (((Real.sqrt 2)⁻¹ * Real.exp (-ξ ^ 2 / 4) : ℝ) : ℂ) := by
  let μs : Measure ℝ := volume.restrict (Set.Ioo 0 t)
  let K : ℝ → ℝ → ℂ := fun y s ↦ Complex.exp (-Complex.I * ((y * ξ : ℝ) : ℂ)) *
    (((s / Real.sqrt (4 * s + 1)) * Real.exp (-(y ^ 2) / (4 * s + 1)) : ℝ) : ℂ)
  have hden : Continuous fun p : ℝ × ℝ ↦ 4 * max (0 : ℝ) p.2 + 1 :=
    (continuous_const.mul (continuous_const.max continuous_snd)).add continuous_const
  have hK_ext : Continuous fun p : ℝ × ℝ ↦ Complex.exp (-Complex.I * ((p.1 * ξ : ℝ) : ℂ)) *
      (((p.2 / Real.sqrt (4 * max 0 p.2 + 1)) *
        Real.exp (-(p.1 ^ 2) / (4 * max 0 p.2 + 1)) : ℝ) : ℂ) :=
    (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_fst.mul continuous_const)))).mul (Complex.continuous_ofReal.comp
      ((continuous_snd.div (Real.continuous_sqrt.comp hden) fun p ↦
        (Real.sqrt_pos.mpr (by linarith [le_max_left (0 : ℝ) p.2])).ne').mul
      (Real.continuous_exp.comp ((continuous_fst.pow 2).neg.div hden fun p ↦
        by linarith [le_max_left (0 : ℝ) p.2]))))
  have hK_asm : AEStronglyMeasurable (Function.uncurry K) (volume.prod μs) := by
    refine hK_ext.aestronglyMeasurable.congr ?_
    filter_upwards [Measure.quasiMeasurePreserving_snd.tendsto_ae
      (ae_restrict_mem measurableSet_Ioo)] with ⟨y, s⟩ hs
    simp only [Function.uncurry, K, max_eq_right hs.1.le]
  have hK_int : Integrable (Function.uncurry K) (volume.prod μs) := by
    refine ((integrable_exp_neg_mul_sq (by positivity : 0 < 1 / (4 * t + 1))).mul_prod
      (integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := t))).mono' hK_asm ?_
    filter_upwards [Measure.quasiMeasurePreserving_snd.tendsto_ae
      (ae_restrict_mem measurableSet_Ioo)] with ⟨y, s⟩ hs
    have hnorm_e : ‖Complex.exp (-Complex.I * ((y * ξ : ℝ) : ℂ))‖ = 1 := by
      rw [show -Complex.I * ((y * ξ : ℝ) : ℂ) = ((-(y * ξ) : ℝ) : ℂ) * Complex.I by
        push_cast; ring]; exact Complex.norm_exp_ofReal_mul_I _
    have hbd := trajectory_integrand_bound (y := y) ht hs
    simp only [Function.uncurry, K, norm_mul, hnorm_e, one_mul, Complex.norm_real,
      Real.norm_of_nonneg hbd.1]
    exact hbd.2.trans_eq (mul_comm t _)
  have hstep1 : (∫ y : ℝ, Complex.exp (-Complex.I * ((y * ξ : ℝ) : ℂ)) *
      ((benchmarkTrajectoryFun y t : ℝ) : ℂ)) = ∫ y : ℝ, ∫ s in Set.Ioo 0 t, K y s := by
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only; rw [benchmarkTrajectoryFun_def, intervalIntegral.integral_of_le ht.le,
      integral_Ioc_eq_integral_Ioo, show ((∫ s in Set.Ioo 0 t,
        (s / Real.sqrt (4 * s + 1)) * Real.exp (-(y ^ 2) / (4 * s + 1)) : ℝ) : ℂ) =
        ∫ s in Set.Ioo 0 t, (((s / Real.sqrt (4 * s + 1)) *
          Real.exp (-(y ^ 2) / (4 * s + 1)) : ℝ) : ℂ) from integral_ofReal.symm,
      ← integral_const_mul]
  rw [hstep1, show (∫ y : ℝ, ∫ s in Set.Ioo 0 t, K y s) = ∫ s in Set.Ioo 0 t, ∫ y : ℝ, K y s from
    integral_integral_swap hK_int]
  have hinner : (∫ s in Set.Ioo 0 t, ∫ y : ℝ, K y s) =
      ∫ s in Set.Ioo 0 t, (((Real.sqrt Real.pi * Real.exp (-ξ ^ 2 / 4)) *
        (s * Real.exp (-s * ξ ^ 2)) : ℝ) : ℂ) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    have hs_pos : 0 < 4 * s + 1 := by linarith [hs.1]
    have hK_rw : (fun y : ℝ ↦ K y s) = fun y : ℝ ↦ ((s / Real.sqrt (4 * s + 1) : ℝ) : ℂ) *
        (Complex.exp (-Complex.I * ((y * ξ : ℝ) : ℂ)) *
          (Real.exp (-(1 / (4 * s + 1)) * y ^ 2) : ℂ)) := by
      ext y; simp only [K, Complex.ofReal_mul]
      rw [show -(y ^ 2) / (4 * s + 1) = -(1 / (4 * s + 1)) * y ^ 2 by ring]; ring
    rw [hK_rw, integral_const_mul, fourier_gaussian_1d (one_div_pos.mpr hs_pos) ξ,
      ← Complex.ofReal_mul]; congr 1
    have hsqrt_ne : Real.sqrt (4 * s + 1) ≠ 0 := (Real.sqrt_pos.mpr hs_pos).ne'
    have hexp_eq : -ξ ^ 2 / (4 * (1 / (4 * s + 1))) = -ξ ^ 2 / 4 + (-s * ξ ^ 2) := by
      field_simp [hs_pos.ne']; ring
    rw [div_div_eq_mul_div, div_one, Real.sqrt_mul Real.pi_pos.le, hexp_eq, Real.exp_add]
    have hsqrt_comm : Real.sqrt (s * 4 + 1) = Real.sqrt (4 * s + 1) := by ring_nf
    field_simp [hsqrt_ne]; rw [hsqrt_comm, mul_div_cancel_right₀ _ hsqrt_ne]
  rw [hinner, show (∫ s in Set.Ioo 0 t, (((Real.sqrt Real.pi * Real.exp (-ξ ^ 2 / 4)) *
      (s * Real.exp (-s * ξ ^ 2)) : ℝ) : ℂ)) = ((∫ s in Set.Ioo 0 t, (Real.sqrt Real.pi *
        Real.exp (-ξ ^ 2 / 4)) * (s * Real.exp (-s * ξ ^ 2)) : ℝ) : ℂ) from integral_ofReal,
    integral_const_mul, ← biParabolicKernel_const_one ht.le, Complex.ofReal_mul, ← mul_assoc,
    ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul]; congr 1
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  rw [Real.sqrt_mul zero_le_two Real.pi, mul_inv]; field_simp [hpi]

/-- At every time `t ≥ 0`, the `L²`-valued Duhamel trajectory
`duhamelCurve 1 1 (fun _ ↦ 1) benchmarkSource t` agrees almost everywhere on `ℝ¹` with
`x ↦ benchmarkTrajectoryFun (x 0) t`. -/
theorem coeFn_duhamelCurve_benchmarkSource {t : ℝ} (ht : 0 ≤ t) :
    ⇑(duhamelCurve 1 1 (fun _ ↦ 1) benchmarkSource t) =ᵐ[volume]
      fun x : E1 ↦ ((benchmarkTrajectoryFun (x 0) t : ℝ) : ℂ) := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · rw [duhamelCurve_zero]
    filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure E1)] with x hx
    rw [hx, Pi.zero_apply, benchmarkTrajectoryFun_zero, Complex.ofReal_zero]
  · let w : L2_1 := (memLp_benchmarkTrajectory_coord_two ht).toLp _
    have heq : duhamelCurve 1 1 (fun _ ↦ 1) benchmarkSource t = w := by
      refine (unitaryFourier 1).injective (Lp.ext ?_)
      filter_upwards [unitaryFourier_duhamelCurve 1 1 (fun _ ↦ 1) benchmarkSource t,
        unitaryFourier_benchmarkSource,
        coeFn_unitaryFourier_of_integrable (integrable_benchmarkTrajectory_coord ht)
          (memLp_benchmarkTrajectory_coord_two ht)] with z h1 h2 h3
      rw [h1, h2, show w = (memLp_benchmarkTrajectory_coord_two ht).toLp _ from rfl, h3, pow_one,
        Complex.real_smul, show ‖z‖ ^ (2 * (1 : ℝ)) = (z 0) ^ 2 by
          rw [mul_one, Real.rpow_two, norm_sq_eq_coord_sq]]
      have hint : (∫ x : E1, Complex.exp (-Complex.I * (inner ℝ x z : ℝ)) •
          ((benchmarkTrajectoryFun (x 0) t : ℝ) : ℂ)) =
          ∫ y : ℝ, Complex.exp (-Complex.I * ((y * z 0 : ℝ) : ℂ)) *
            ((benchmarkTrajectoryFun y t : ℝ) : ℂ) := by
        rw [show (fun x : E1 ↦ Complex.exp (-Complex.I * (inner ℝ x z : ℝ)) •
            ((benchmarkTrajectoryFun (x 0) t : ℝ) : ℂ)) = fun x : E1 ↦
            (fun y : ℝ ↦ Complex.exp (-Complex.I * ((y * z 0 : ℝ) : ℂ)) *
              ((benchmarkTrajectoryFun y t : ℝ) : ℂ)) (EuclideanSpace.proj (0 : Fin 1) x) by
          ext x; rw [smul_eq_mul, inner_eq_coord_mul]; rfl,
          integral_coord_eq (fun y : ℝ ↦ Complex.exp (-Complex.I * ((y * z 0 : ℝ) : ℂ)) *
            ((benchmarkTrajectoryFun y t : ℝ) : ℂ))]
      rw [hint, fourier_benchmarkTrajectory_1d ht_pos (z 0), norm_sq_eq_coord_sq]
    rw [heq]; exact (memLp_benchmarkTrajectory_coord_two ht).coeFn_toLp

/-- Exact forward-operator identity for the 1D Gaussian benchmark (`T = σ = 1`, `ψ = 1`):
`forwardOp 1 1 1 (fun _ ↦ 1) benchmarkSource = benchmarkFinalData`. -/
theorem forwardOp_benchmarkSource :
    forwardOp 1 1 1 (fun _ ↦ 1) benchmarkSource = benchmarkFinalData := by
  rw [← duhamelCurve_at_final, benchmarkFinalData_def]; refine Lp.ext ?_
  filter_upwards [coeFn_duhamelCurve_benchmarkSource zero_le_one,
    memLp_benchmarkFinalDataFun_two.coeFn_toLp] with x hx1 hx2
  rw [hx1, hx2, benchmarkTrajectoryFun_one]

/-- Unitary Fourier transform of `benchmarkFinalData`:
`ℱ(benchmarkFinalData)(z) = H_1(‖z‖²) * ((√2)⁻¹ exp(-‖z‖² / 4))` almost everywhere on `ℝ¹`. -/
theorem unitaryFourier_benchmarkFinalData :
    ⇑(unitaryFourier 1 benchmarkFinalData) =ᵐ[volume]
      fun z : E1 ↦ ((biParabolicKernel 1 (fun _ ↦ 1) (‖z‖ ^ 2) : ℝ) : ℂ) *
        (((Real.sqrt 2)⁻¹ * Real.exp (-‖z‖ ^ 2 / 4) : ℝ) : ℂ) := by
  rw [← forwardOp_benchmarkSource]
  filter_upwards [unitaryFourier_forwardOp 1 1 1 (fun _ ↦ 1) benchmarkSource,
    unitaryFourier_benchmarkSource] with z h1 h2
  rw [h1, h2, mul_one, Real.rpow_two]

/-- Strong `L²`-valued bi-parabolic PDE satisfaction for the 1D Gaussian benchmark on `[0, 1]`. -/
theorem isBiParabolicSolution_benchmark :
    IsBiParabolicSolution 1 1 1 (fun _ ↦ 1) benchmarkSource benchmarkFinalData
      (duhamelCurve 1 1 (fun _ ↦ 1) benchmarkSource) :=
  forwardOp_benchmarkSource ▸ isBiParabolicSolution_duhamelCurve zero_lt_one zero_le_one
    continuousOn_const (memSobolevHs_benchmarkSource (4 * 1))

/-! ### 3. Uniform spatial grid, additive noise model, and discrete quadrature `L²` errors -/

/-- Uniform grid mesh step `dx = (B - A) / (L - 1)` on `[A, B]` with `L` nodes. -/
def gridStep (A B : ℝ) (L : ℕ) : ℝ := (B - A) / ((L : ℝ) - 1)

/-- Definitional unfolding of `gridStep`. -/
theorem gridStep_def (A B : ℝ) (L : ℕ) : gridStep A B L = (B - A) / ((L : ℝ) - 1) := by
  rw [gridStep]

/-- Positivity of `gridStep A B L` when `A < B` and `2 ≤ L`. -/
theorem gridStep_pos {A B : ℝ} {L : ℕ} (hAB : A < B) (hL : 2 ≤ L) : 0 < gridStep A B L := by
  have h2 : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  rw [gridStep_def]; exact div_pos (sub_pos.mpr hAB) (by linarith)

/-- `0`-indexed uniform grid nodes `x_j = A + j * dx` (`j : Fin L`) partitioning `[A, B]`. -/
def uniformGridPoint (A B : ℝ) (L : ℕ) (j : Fin L) : ℝ := A + (j : ℝ) * gridStep A B L

/-- Definitional unfolding of `uniformGridPoint`. -/
theorem uniformGridPoint_def (A B : ℝ) (L : ℕ) (j : Fin L) :
    uniformGridPoint A B L j = A + (j : ℝ) * gridStep A B L := by rw [uniformGridPoint]

/-- Left endpoint of `uniformGridPoint` at index `0`. -/
@[simp] theorem uniformGridPoint_zero (A B : ℝ) {L : ℕ} (hL : 1 ≤ L) :
    uniformGridPoint A B L ⟨0, hL⟩ = A := by simp [uniformGridPoint_def]

/-- Right endpoint of `uniformGridPoint` at index `L - 1` when `2 ≤ L`. -/
theorem uniformGridPoint_last (A B : ℝ) {L : ℕ} (hL : 2 ≤ L) :
    uniformGridPoint A B L ⟨L - 1, by omega⟩ = B := by
  have h2 : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  rw [uniformGridPoint_def, gridStep_def, show ((⟨L - 1, by omega⟩ : Fin L) : ℝ) = (L : ℝ) - 1 by
    simp [Nat.cast_sub (by omega : 1 ≤ L)]]
  field_simp [(by linarith : (L : ℝ) - 1 ≠ 0)]; ring

/-- Every `uniformGridPoint A B L j` lies in `[A, B]` when `A ≤ B` and `2 ≤ L`. -/
theorem uniformGridPoint_mem_Icc {A B : ℝ} {L : ℕ} (hAB : A ≤ B) (hL : 2 ≤ L) (j : Fin L) :
    uniformGridPoint A B L j ∈ Set.Icc A B := by
  have h2 : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hstep : 0 ≤ gridStep A B L := by
    rw [gridStep_def]; exact div_nonneg (sub_nonneg.mpr hAB) (by linarith)
  have hj_le : (j : ℝ) ≤ (L : ℝ) - 1 := by
    have hj_cast : ((j : ℕ) : ℝ) + 1 ≤ (L : ℝ) := by exact_mod_cast j.isLt
    linarith
  refine ⟨by rw [uniformGridPoint_def]; nlinarith [(Nat.cast_nonneg (j : ℕ) : (0 : ℝ) ≤ j)], ?_⟩
  calc uniformGridPoint A B L j
      ≤ A + ((L : ℝ) - 1) * gridStep A B L := by
        rw [uniformGridPoint_def]; exact add_le_add_right (mul_le_mul_of_nonneg_right hj_le hstep) A
    _ = B := by rw [gridStep_def]; field_simp [(by linarith : (L : ℝ) - 1 ≠ 0)]; ring

/-- Discrete additive noise sample `h_ε(x_j) = h(x_j) + ε * Y_j` on `uniformGridPoint`. -/
def noisyGridSample (A B : ℝ) (L : ℕ) (h : ℝ → ℝ) (ε : ℝ) (Y : Fin L → ℝ) (j : Fin L) : ℝ :=
  h (uniformGridPoint A B L j) + ε * Y j

/-- Definitional unfolding of `noisyGridSample`. -/
theorem noisyGridSample_def (A B : ℝ) (L : ℕ) (h : ℝ → ℝ) (ε : ℝ) (Y : Fin L → ℝ) (j : Fin L) :
    noisyGridSample A B L h ε Y j = h (uniformGridPoint A B L j) + ε * Y j := by
  rw [noisyGridSample]

/-- Pointwise perturbation bound `|h_ε(x_j) - h(x_j)| ≤ ε` for bounded noise `Y_j ∈ [-1, 1]`. -/
theorem abs_noisyGridSample_sub_le (A B : ℝ) (L : ℕ) (h : ℝ → ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    {Y : Fin L → ℝ} (hY : ∀ j, Y j ∈ Set.Icc (-1 : ℝ) 1) (j : Fin L) :
    |noisyGridSample A B L h ε Y j - h (uniformGridPoint A B L j)| ≤ ε := by
  rw [noisyGridSample_def, add_sub_cancel_left, abs_mul, abs_of_nonneg hε]
  exact mul_le_of_le_one_right hε (abs_le.mpr (hY j))

/-- Discrete quadrature `L²` absolute error `E_abs = √(dx * ∑_j (fExact(x_j) - fApprox(x_j))²)`. -/
def discreteAbsL2Error (A B : ℝ) (L : ℕ) (fExact fApprox : ℝ → ℝ) : ℝ := Real.sqrt (gridStep A B L *
  ∑ j : Fin L, (fExact (uniformGridPoint A B L j) - fApprox (uniformGridPoint A B L j)) ^ 2)

/-- Definitional unfolding of `discreteAbsL2Error`. -/
theorem discreteAbsL2Error_def (A B : ℝ) (L : ℕ) (fExact fApprox : ℝ → ℝ) :
    discreteAbsL2Error A B L fExact fApprox = Real.sqrt (gridStep A B L * ∑ j : Fin L,
      (fExact (uniformGridPoint A B L j) - fApprox (uniformGridPoint A B L j)) ^ 2) := by
  rw [discreteAbsL2Error]

/-- Nonnegativity of `discreteAbsL2Error`. -/
theorem discreteAbsL2Error_nonneg (A B : ℝ) (L : ℕ) (fExact fApprox : ℝ → ℝ) :
    0 ≤ discreteAbsL2Error A B L fExact fApprox := by
  rw [discreteAbsL2Error_def]; exact Real.sqrt_nonneg _

/-- Vanishing of `discreteAbsL2Error` when `fExact = fApprox`. -/
@[simp] theorem discreteAbsL2Error_self (A B : ℝ) (L : ℕ) (f : ℝ → ℝ) :
    discreteAbsL2Error A B L f f = 0 := by simp [discreteAbsL2Error_def]

/-- Discrete quadrature `L²` relative error
`E_rel = E_abs / √(dx * ∑_j fExact(x_j)²)` across the `L` uniform grid nodes. -/
def discreteRelL2Error (A B : ℝ) (L : ℕ) (fExact fApprox : ℝ → ℝ) : ℝ :=
  discreteAbsL2Error A B L fExact fApprox /
    Real.sqrt (gridStep A B L * ∑ j : Fin L, (fExact (uniformGridPoint A B L j)) ^ 2)

/-- Definitional unfolding of `discreteRelL2Error`. -/
theorem discreteRelL2Error_def (A B : ℝ) (L : ℕ) (fExact fApprox : ℝ → ℝ) :
    discreteRelL2Error A B L fExact fApprox = discreteAbsL2Error A B L fExact fApprox /
      Real.sqrt (gridStep A B L * ∑ j : Fin L, (fExact (uniformGridPoint A B L j)) ^ 2) := by
  rw [discreteRelL2Error]

/-- Step-size cancellation in `discreteRelL2Error` when `A < B` and `2 ≤ L`: the factor `√dx`
cancels between numerator and denominator. -/
theorem discreteRelL2Error_eq_sqrt_div_sqrt {A B : ℝ} {L : ℕ} (hAB : A < B) (hL : 2 ≤ L)
    (fExact fApprox : ℝ → ℝ) :
    discreteRelL2Error A B L fExact fApprox =
      Real.sqrt (∑ j : Fin L,
        (fExact (uniformGridPoint A B L j) - fApprox (uniformGridPoint A B L j)) ^ 2) /
      Real.sqrt (∑ j : Fin L, (fExact (uniformGridPoint A B L j)) ^ 2) := by
  have hdx := gridStep_pos hAB hL
  rw [discreteRelL2Error_def, discreteAbsL2Error_def, Real.sqrt_mul hdx.le, Real.sqrt_mul hdx.le,
    mul_div_mul_left _ _ (Real.sqrt_pos.mpr hdx).ne']

/-! ### 4. Sign-changing zero-crossing kernel (`𝒵_ψ ≠ ∅`) and joint non-vacuity -/

/-- Sign-changing temporal profile `ψ(s) = -1` for `s < 1 / 2` and `ψ(s) = 1` for `s ≥ 1 / 2`. -/
def signChangingPsi (s : ℝ) : ℝ := if s < 1 / 2 then -1 else 1

/-- Definitional unfolding of `signChangingPsi`. -/
theorem signChangingPsi_def (s : ℝ) : signChangingPsi s = if s < 1 / 2 then -1 else 1 := by
  rw [signChangingPsi]

/-- Unit modulus `|signChangingPsi s| = 1` for every `s : ℝ`. -/
@[simp] theorem abs_signChangingPsi (s : ℝ) : |signChangingPsi s| = 1 := by
  rw [signChangingPsi_def]; split_ifs <;> norm_num

/-- Integrability of `signChangingPsi` on `(0, 1)`. -/
theorem integrableOn_signChangingPsi : IntegrableOn signChangingPsi (Set.Ioo 0 1) volume := by
  have hmeas : Measurable signChangingPsi := by
    rw [show signChangingPsi = fun s : ℝ ↦ 1 + (Set.Iio (1 / 2 : ℝ)).indicator (fun _ ↦ (-2 : ℝ)) s
      by ext s; rw [signChangingPsi_def]; split_ifs with hs
         · rw [Set.indicator_of_mem hs]; norm_num
         · rw [Set.indicator_of_notMem hs]; norm_num]
    exact measurable_const.add (measurable_const.indicator measurableSet_Iio)
  exact (integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := (1 : ℝ))).mono'
    hmeas.aestronglyMeasurable (ae_of_all _ fun s ↦ by rw [Real.norm_eq_abs, abs_signChangingPsi])

/-- Positive Lebesgue measure of `supportTimeSet 1 signChangingPsi = (0, 1)`. -/
theorem measure_supportTimeSet_signChangingPsi_pos :
    0 < volume (supportTimeSet 1 signChangingPsi) := by
  have hset : supportTimeSet 1 signChangingPsi = Set.Ioo 0 1 := by
    ext s; simp only [mem_supportTimeSet_iff, Set.mem_Ioo]
    exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2, fun h0 ↦ by
      have habs := abs_signChangingPsi s; simp [h0] at habs⟩⟩
  rw [hset, Real.volume_Ioo, sub_zero]; exact ENNReal.ofReal_pos.mpr zero_lt_one

/-- Negative value at zero frequency: `biParabolicKernel 1 signChangingPsi 0 = -1 / 4`. -/
theorem biParabolicKernel_signChangingPsi_zero :
    biParabolicKernel 1 signChangingPsi 0 = -1 / 4 := by
  let g : ℝ → ℝ := fun s ↦ (1 - s) * signChangingPsi s
  have hg_int1 : IntervalIntegrable g volume 0 (1 / 2) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).mpr <|
      (IntegrableOn.mul_sub_of_Ioo integrableOn_signChangingPsi).mono_set
        (Set.Ioo_subset_Ioo le_rfl (by norm_num))
  have hg_int2 : IntervalIntegrable g volume (1 / 2) 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).mpr <|
      (IntegrableOn.mul_sub_of_Ioo integrableOn_signChangingPsi).mono_set
        (Set.Ioo_subset_Ioo (by norm_num) le_rfl)
  rw [biParabolicKernel_eq_intervalIntegral zero_le_one,
    show (fun s : ℝ ↦ Real.exp (-(1 - s) * 0) * (1 - s) * signChangingPsi s) = g by
      ext s; simp [g], ← intervalIntegral.integral_add_adjacent_intervals hg_int1 hg_int2]
  have h1 : ∫ s in (0 : ℝ)..(1 / 2), g s = -3 / 8 := by
    rw [intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo]
    have hcongr : ∫ s in Set.Ioo (0 : ℝ) (1 / 2), g s =
        ∫ s in Set.Ioo (0 : ℝ) (1 / 2), -(1 - s) :=
      setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by
        dsimp only [g]; rw [signChangingPsi_def]; split_ifs with h
        · ring
        · exact (h hs.2).elim
    rw [hcongr, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num)]
    have hd : ∀ s ∈ Set.uIcc (0 : ℝ) (1 / 2), HasDerivAt (fun t : ℝ ↦ (1 - t) ^ 2 / 2) (-(1 - s))
        s := fun s _ ↦ ((((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).pow 2).div_const
      (2 : ℝ)).congr_deriv (by simp; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (Continuous.continuousOn (by fun_prop)).intervalIntegrable]; norm_num
  have h2 : ∫ s in (1 / 2 : ℝ)..1, g s = 1 / 8 := by
    rw [intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo]
    have hcongr : ∫ s in Set.Ioo (1 / 2 : ℝ) 1, g s = ∫ s in Set.Ioo (1 / 2 : ℝ) 1, (1 - s) :=
      setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by
        dsimp only [g]; rw [signChangingPsi_def]; split_ifs with h
        · linarith [hs.1]
        · ring
    rw [hcongr, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num)]
    have hd : ∀ s ∈ Set.uIcc (1 / 2 : ℝ) 1, HasDerivAt (fun t : ℝ ↦ -((1 - t) ^ 2 / 2)) (1 - s) s :=
      fun s _ ↦ (((((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).pow 2).div_const
        (2 : ℝ)).neg).congr_deriv (by simp; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (Continuous.continuousOn (by fun_prop)).intervalIntegrable]; norm_num
  linarith

private lemma tendsto_signChangingPsi_endpoint :
    Tendsto (fun τ : ℝ ↦ τ ^ (0 : ℝ) * signChangingPsi (1 - τ)) (𝓝[>] 0) (𝓝 1) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with τ hτ
  rw [Real.rpow_zero, one_mul, signChangingPsi_def]; split_ifs with h
  · linarith [hτ.2]
  · rfl

/-- High-frequency positive asymptotics `ν² * biParabolicKernel 1 signChangingPsi ν → 1` as
`ν → ∞`. -/
theorem tendsto_sq_mul_biParabolicKernel_signChangingPsi :
    Tendsto (fun ν : ℝ ↦ ν ^ 2 * biParabolicKernel 1 signChangingPsi ν) atTop (𝓝 1) := by
  simpa [Real.Gamma_two] using tendsto_rpow_mul_biParabolicKernel_atTop (T := 1) (P := 1) (θ := 0)
    (p_T := 1) zero_lt_one zero_lt_one (by norm_num)
    integrableOn_signChangingPsi.aestronglyMeasurable tendsto_signChangingPsi_endpoint
    (fun τ _ ↦ by simp)

/-- Genuine zero crossing: the frequency zero set `freqZeroSet 1 1 1 signChangingPsi` (`𝒵_ψ`) is
nonempty while having Lebesgue measure zero. -/
theorem nonempty_freqZeroSet_signChangingPsi :
    (freqZeroSet 1 1 1 signChangingPsi).Nonempty ∧
      volume (freqZeroSet 1 1 1 signChangingPsi) = 0 := by
  refine ⟨?_, volume_freqZeroSet_eq_zero le_rfl zero_lt_one zero_lt_one
    integrableOn_signChangingPsi measure_supportTimeSet_signChangingPsi_pos⟩
  obtain ⟨ν₁, hν₁_ge, hν₁_pos⟩ := (eventually_ge_atTop (1 : ℝ)).and
    (tendsto_sq_mul_biParabolicKernel_signChangingPsi.eventually
      (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))) |>.exists
  have hK₁_pos : 0 < biParabolicKernel 1 signChangingPsi ν₁ := by
    nlinarith [sq_pos_of_pos (zero_lt_one.trans_le hν₁_ge)]
  have hcont : ContinuousOn (biParabolicKernel 1 signChangingPsi) (Set.Icc 0 ν₁) :=
    (continuous_biParabolicKernel zero_lt_one
      (IntegrableOn.mul_sub_of_Ioo integrableOn_signChangingPsi)).continuousOn
  have h0_mem : (0 : ℝ) ∈ Set.Icc (biParabolicKernel 1 signChangingPsi 0)
      (biParabolicKernel 1 signChangingPsi ν₁) :=
    ⟨by rw [biParabolicKernel_signChangingPsi_zero]; norm_num, hK₁_pos.le⟩
  obtain ⟨ν₀, hν₀_mem, hν₀_zero⟩ := intermediate_value_Icc (zero_le_one.trans hν₁_ge) hcont h0_mem
  let z₀ : E1 := EuclideanSpace.single 0 (Real.sqrt ν₀)
  exact ⟨z₀, by rw [mem_freqZeroSet_iff, mul_one, Real.rpow_two, show ‖z₀‖ = Real.sqrt ν₀ by
    rw [PiLp.norm_single, Real.norm_of_nonneg (Real.sqrt_nonneg _)], Real.sq_sqrt hν₀_mem.1,
    hν₀_zero]⟩

/-- Intended-domain joint instantiation of uniqueness, Hadamard instability, qualitative `H¹(ℝ)`
convergence, and sharp quantitative polynomial `H¹(ℝ)` convergence rate on the sign-changing
zero-crossing profile `signChangingPsi` (`𝒵_ψ ≠ ∅`) and nonzero smooth Gaussian source
`benchmarkSource`. -/
theorem joint_signChanging_benchmark_convergence :
    let h := forwardOp 1 1 1 signChangingPsi benchmarkSource
    ∃ (ψTilde : ℝ → ℝ → ℝ) (hTilde : ℝ → L2_1),
      (freqZeroSet 1 1 1 signChangingPsi).Nonempty ∧
      volume (freqZeroSet 1 1 1 signChangingPsi) = 0 ∧
      Function.Injective (forwardOp 1 1 1 signChangingPsi) ∧
      IsHadamardUnstable 1 1 1 signChangingPsi ∧
      (∀ ε : ℝ, 0 < ε → IntegrableOn (ψTilde ε) (Set.Ioo 0 1) volume ∧
        l1DistOnIoo 1 signChangingPsi (ψTilde ε) + ‖h - hTilde ε‖ = ε) ∧
      Tendsto (fun ε : ℝ ↦ sobolevNorm 1 1
        (benchmarkSource - truncRegOp 1 1 1 (ε ^ (1 / 3 : ℝ)) (ψTilde ε) (hTilde ε)))
        (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
      ∃ β > 0, ∃ C > 0, ∃ ε₀ > 0, ∀ ε ∈ Set.Ioo 0 ε₀,
        let b := rateExponent β 3 2 1 1 0
        (sobolevNorm 1 1 (benchmarkSource -
          truncRegOp 1 1 1 (rateAlpha 1 1 0 b ε) (ψTilde ε) (hTilde ε))) ^ 2 ≤
          C * ε ^ (2 * b / (1 + 1 / (2 * 1 * (2 - 0)) + b)) := by
  intro h
  have hf_pos : 0 < ‖benchmarkSource‖ := norm_pos_iff.mpr benchmarkSource_ne_zero
  let ψTilde : ℝ → ℝ → ℝ := fun ε t ↦ signChangingPsi t - ε / 2
  let hTilde : ℝ → L2_1 := fun ε ↦ h - (((ε / (2 * ‖benchmarkSource‖)) : ℝ) : ℂ) • benchmarkSource
  have hnoisy (ε : ℝ) (hε : 0 < ε) : IntegrableOn (ψTilde ε) (Set.Ioo 0 1) volume ∧
      l1DistOnIoo 1 signChangingPsi (ψTilde ε) + ‖h - hTilde ε‖ = ε := by
    refine ⟨integrableOn_signChangingPsi.sub (integrableOn_const (hs := measure_Ioo_lt_top.ne)), ?_⟩
    have hh_diff : ‖h - hTilde ε‖ = ε / 2 := by
      rw [show h - hTilde ε = (((ε / (2 * ‖benchmarkSource‖)) : ℝ) : ℂ) • benchmarkSource from
        sub_sub_cancel _ _, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      field_simp [hf_pos.ne']
    have hψ_diff : l1DistOnIoo 1 signChangingPsi (ψTilde ε) = ε / 2 := by
      rw [l1DistOnIoo_def, show (fun t ↦ |signChangingPsi t - ψTilde ε t|) = fun _ ↦ ε / 2 by
        ext t; simp only [ψTilde, sub_sub_cancel]; exact abs_of_pos (half_pos hε),
        setIntegral_const, Measure.real, Real.volume_Ioo, sub_zero,
        ENNReal.toReal_ofReal zero_le_one, smul_eq_mul, one_mul]
    linarith
  have hdata_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), IntegrableOn (ψTilde ε) (Set.Ioo 0 1) volume ∧
      l1DistOnIoo 1 signChangingPsi (ψTilde ε) + ‖h - hTilde ε‖ ≤ ε :=
    eventually_nhdsWithin_of_forall fun ε hε ↦
      ⟨(hnoisy ε (Set.mem_Ioi.mp hε)).1, (hnoisy ε (Set.mem_Ioi.mp hε)).2.le⟩
  obtain ⟨hα_pos', hα_lim, hα_rate⟩ :=
    tendsto_rpow_regParam (by norm_num : (0 : ℝ) < 2 * 1) zero_le_one
  have hexp_13 : (1 / (2 * (1 + (1 : ℝ) / (2 * 1))) : ℝ) = 1 / 3 := by norm_num
  rw [hexp_13] at hα_pos' hα_lim hα_rate
  have hqual := tendsto_sobolevNorm_sub_truncRegOp_zero (d := 1) le_rfl zero_lt_one zero_lt_one
    zero_le_one integrableOn_signChangingPsi measure_supportTimeSet_signChangingPsi_pos
    (memSobolevHs_benchmarkSource 1) (rfl : forwardOp 1 1 1 signChangingPsi benchmarkSource = h)
    (eventually_nhdsWithin_of_forall fun ε hε ↦ hα_pos' ε (Set.mem_Ioi.mp hε)) hα_lim hα_rate
    (hdata_ev.mono fun _ h1 ↦ h1.1) (hdata_ev.mono fun _ h1 ↦ by linarith [h1.2])
  obtain ⟨β, hβ, _, hrate_all⟩ := exists_rate_under_endpoint_asymptotics (d := 1) (σ := 1) (T := 1)
    (P := 1) (θ := 0) (p_T := 1) (p := 3 / 2) (γ := 2) le_rfl zero_lt_one zero_lt_one zero_lt_one
    (by norm_num) one_ne_zero (by constructor <;> norm_num) zero_lt_two integrableOn_signChangingPsi
    tendsto_signChangingPsi_endpoint (fun τ _ ↦ by simp) hdata_ev
    (memLp_benchmarkSource_ofReal (by norm_num)) (memSobolevHs_benchmarkSource 2) rfl
  obtain ⟨C, hC, ε₀, hε₀, hrate⟩ := hrate_all 1 (by constructor <;> norm_num)
  rw [show (3 / 2 : ℝ) / (3 / 2 - 1) = 3 by norm_num] at hrate
  obtain ⟨hinj, _, hunst⟩ := injective_and_isHadamardUnstable_forwardOp (d := 1) le_rfl zero_lt_one
    zero_lt_one integrableOn_signChangingPsi measure_supportTimeSet_signChangingPsi_pos
  exact ⟨ψTilde, hTilde, nonempty_freqZeroSet_signChangingPsi.1,
    nonempty_freqZeroSet_signChangingPsi.2, hinj, hunst, hnoisy, hqual,
    β, hβ, C, hC, ε₀, hε₀, fun ε hε ↦ (hrate ε hε).2⟩

end Papers.arxiv_2509_24470
end
