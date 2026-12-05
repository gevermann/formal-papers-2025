module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josselin Garnier, Laure Giovangigli,
   Quentin Goepfert, Pierre Millien, "Probing the speckle to estimate the effective speed of
   sound, a first step towards quantitative ultrasound imaging", arXiv:2505.07566,
   https://arxiv.org/abs/2505.07566. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.HelmholtzGreen
public import PaperLib.Probability.Moments.SpatialMixing
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Measure.Basic
public import Mathlib.Topology.MetricSpace.Basic
public import Papers.arxiv_2505_07566.Defs
public import Papers.arxiv_2505_07566.SpatialAveraging

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.OpenPos
import Papers.arxiv_2505_07566.FocalSpots
import Papers.arxiv_2505_07566.LocalStationarity
import Papers.arxiv_2505_07566.ParaxialPSF
import Papers.arxiv_2505_07566.ParaxialPSFExpansions
import Papers.arxiv_2505_07566.PoissonMedium
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Integral

/-!
# Standing-Hypothesis Non-Vacuity, `cor:DLF` Counterexamples, and `prop:amplitude` Refutation

Formalizes joint standing-hypothesis non-vacuity (including a non-constant-medium outgoing weak
Helmholtz scattering witness), counterexamples for literal un-repaired `cor:DLF`
(`eq:PSFDelta`, `PSFbroadband`), and the exact refutation of unnormalized `confocalTrace3D`
maximization (`prop:amplitude`, together with its $(c / c^\star)^2$-normalized repair
`normalizedConfocalTrace3D`) for `arXiv:2505.07566` under standard Lean axioms.

## Main declarations

* `nonvacuity_standing_hypotheses`: unconditional joint witness inhabiting the domain,
  stationary spatially $\alpha$-mixing Poisson--Boolean medium, focal/dual focal spots, and
  non-constant-medium outgoing weak Helmholtz scattering solution.
* `not_cor_dlf_unrepaired`, `not_cor_dlf_narrowband_unrepaired`: standard-Lean-axiom
  counterexamples showing literal `eq:PSFDelta` (missing cross-term phase) and literal
  `PSFbroadband` (missing $2 B_0$ prefactor) incur $\Theta(\eta^{-1}) \to \infty$ errors.
* `not_prop_amplitude_exact`, `normalizedConfocalTrace3D`, `normalizedConfocalTrace3D_def`,
  `normalizedConfocalTrace3D_apply`, `norm_normalizedConfocalTrace3D_lt_self`: exact refutation of
  unnormalized `confocalTrace3D` maximization (`prop:amplitude`) for all sufficiently small $\eta$
  in the §2.5 regime, and small-$\eta$ strict global maximality at $c^\star$ after
  $(c / c^\star)^2$ normalization.
-/

public section
noncomputable section

namespace Papers.arxiv_2505_07566

open Filter InnerProductSpace Laplacian MeasureTheory Metric ProbabilityTheory Set
open scoped ComplexConjugate ENNReal Gradient RealInnerProductSpace Topology

local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "cexp" => Complex.exp
local notation "cI" => Complex.I
local notation "hg3" => HelmholtzPDE.helmholtzGreen3D
local notation "psf3" => pointSpreadFunction3D

/-! ### Private Geometric, Analytic, and Integral Helpers -/

private lemma norm_probeEmbed_le {ℓ : ℝ} (hℓ : 0 ≤ ℓ) {u : E2} (hu : u ∈ probeCube 2 ℓ) :
    ‖probeEmbed u‖ ≤ 2 * ℓ := by
  have h0 : |u 0| ≤ ℓ := abs_le.mpr (mem_probeCube_iff.mp hu 0)
  have h1 : |u 1| ≤ ℓ := abs_le.mpr (mem_probeCube_iff.mp hu 1)
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [probeEmbed_apply, norm_sq_fromTransverseAxial, zero_pow two_ne_zero, add_zero,
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, ← sq_abs (u 0), ← sq_abs (u 1)]
  have h0sq : |u 0| ^ 2 ≤ ℓ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h0 2
  have h1sq : |u 1| ^ 2 ≤ ℓ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
  nlinarith

private lemma volume_real_probeCube_pos {ℓ : ℝ} (hℓ : 0 < ℓ) : 0 < volume.real (probeCube 2 ℓ) := by
  have heq : probeCube 2 ℓ = (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm ⁻¹'
      Icc (fun _ : Fin 2 ↦ -ℓ) (fun _ : Fin 2 ↦ ℓ) := by
    ext u; simp only [mem_probeCube_iff, mem_preimage, mem_Icc, Pi.le_def]; exact forall_and
  rw [Measure.real, heq,
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).measure_preimage
      isClosed_Icc.nullMeasurableSet, Real.volume_Icc_pi]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, sub_neg_eq_add,
    ← two_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * ℓ)]
  positivity

private lemma integrableOn_Icc_sq (a b : ℝ) : IntegrableOn (fun w : ℝ ↦ w ^ 2) (Icc a b) :=
  (continuous_pow 2).continuousOn.integrableOn_Icc

private lemma setIntegral_Icc_sq_pos {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    0 < ∫ w in Icc a b, w ^ 2 := by
  have hle : a ^ 2 * volume.real (Icc a b) ≤ ∫ w in Icc a b, w ^ 2 := by
    rw [mul_comm, ← smul_eq_mul, ← setIntegral_const]
    refine setIntegral_mono_on
      (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top.ne))
      (integrableOn_Icc_sq a b) measurableSet_Icc fun w hw ↦ ?_
    exact pow_le_pow_left₀ ha.le hw.1 2
  have hvol : 0 < volume.real (Icc a b) := by
    rw [Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
    linarith
  linarith [mul_pos (sq_pos_of_pos ha) hvol]

private lemma measurableSet_probeCube2 (ℓ : ℝ) : MeasurableSet (probeCube 2 ℓ) :=
  (show probeCube 2 ℓ = ⋂ i : Fin 2, (fun u : E2 ↦ u i) ⁻¹' Icc (-ℓ) ℓ by ext u; simp) ▸
    (isClosed_iInter fun i ↦ isClosed_Icc.preimage (PiLp.continuous_apply 2 _ i)).measurableSet

private lemma measure_probeCube2_lt_top (ℓ : ℝ) : volume (probeCube 2 ℓ) < ⊤ :=
  (isBounded_piIcc (d := 2) (a := -ℓ) (b := ℓ)
    fun _ h i ↦ (mem_probeCube_iff.mp h) i).measure_lt_top

private lemma complex_integral_ofReal {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (f : α → ℝ) : ∫ x, ((f x : ℝ) : ℂ) ∂μ = ((∫ x, f x ∂μ : ℝ) : ℂ) := by
  simpa only [← Complex.coe_algebraMap] using integral_ofReal

/-! ### 1. Joint Standing-Hypothesis Non-Vacuity -/

private lemma continuous_laplacian_real {f : E3 → ℝ} (hf : ContDiff ℝ 2 f) :
    Continuous (Δ f) := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis f (EuclideanSpace.basisFun (Fin 3) ℝ)]
  have h1 : ∀ i : Fin 3, Continuous (fun x : E3 ↦ iteratedFDeriv ℝ 2 f x
      ![EuclideanSpace.basisFun (Fin 3) ℝ i, EuclideanSpace.basisFun (Fin 3) ℝ i]) := fun i ↦
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ E3) ℝ
      ![EuclideanSpace.basisFun (Fin 3) ℝ i,
        EuclideanSpace.basisFun (Fin 3) ℝ i]).continuous.comp
      (hf.continuous_iteratedFDeriv (by norm_num))
  fun_prop

private lemma laplacian_eq_zero_of_notMem_tsupport {v : E3 → ℝ} {x : E3}
    (hx : x ∉ tsupport v) : Δ v x = 0 := by
  have hmem : x ∈ (tsupport v)ᶜ := hx
  have hzero : v =ᶠ[𝓝 x] (0 : E3 → ℝ) :=
    Filter.Eventually.mono ((isClosed_tsupport v).isOpen_compl.mem_nhds hmem)
      fun y hy ↦ image_eq_zero_of_notMem_tsupport hy
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis v (EuclideanSpace.basisFun (Fin 3) ℝ)]
  have hiter : iteratedFDeriv ℝ 2 v x = 0 := by
    rw [(Filter.EventuallyEq.iteratedFDeriv ℝ hzero 2).eq_of_nhds]; simp
  simp [hiter]

private lemma hasCompactSupport_laplacian_real {v : E3 → ℝ} (hvc : HasCompactSupport v) :
    HasCompactSupport (Δ v) :=
  HasCompactSupport.of_support_subset_isCompact hvc fun x hx ↦ by
    by_contra hnot
    exact hx (laplacian_eq_zero_of_notMem_tsupport hnot)

private lemma integral_mul_laplacian_real {u v : E3 → ℝ} (hu : ContDiff ℝ 2 u)
    (hv : ContDiff ℝ 2 v) (hvc : HasCompactSupport v) :
    ∫ x : E3, u x * Δ v x = ∫ x : E3, Δ u x * v x := by
  have huv_c2 : ContDiff ℝ 2 (fun x ↦ u x * v x) := hu.mul hv
  have huv_supp : HasCompactSupport (fun x ↦ u x * v x) := hvc.mul_left
  have hzero : ∫ x : E3, Δ (fun y ↦ u y * v y) x = 0 :=
    TauCeti.integral_laplacian_eq_zero_of_hasCompactSupport huv_c2 huv_supp
  have hpoint : (fun x : E3 ↦ Δ (fun y ↦ u y * v y) x) =
      fun x ↦ u x * Δ v x + 2 * ⟪∇ u x, ∇ v x⟫_ℝ + v x * Δ u x :=
    funext fun x ↦ hu.contDiffAt.laplacian_fun_mul hv.contDiffAt
  have hint1 : Integrable (fun x : E3 ↦ u x * Δ v x) volume :=
    (hu.continuous.mul (continuous_laplacian_real hv)).integrable_of_hasCompactSupport
      (hasCompactSupport_laplacian_real hvc).mul_left
  have hint2 : Integrable (fun x : E3 ↦ 2 * ⟪∇ u x, ∇ v x⟫_ℝ) volume := by
    have hcont : Continuous (fun x : E3 ↦ 2 * ⟪∇ u x, ∇ v x⟫_ℝ) :=
      continuous_const.mul
        ((InnerProductSpace.toDual ℝ E3).symm.continuous.comp
          (hu.continuous_fderiv (by norm_num)) |>.inner
          ((InnerProductSpace.toDual ℝ E3).symm.continuous.comp
            (hv.continuous_fderiv (by norm_num))))
    refine hcont.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hvc fun x hx ↦ ?_)
    by_contra hnot
    have hmem : x ∈ (tsupport v)ᶜ := hnot
    have hzero_nhds : v =ᶠ[𝓝 x] (0 : E3 → ℝ) :=
      Filter.Eventually.mono ((isClosed_tsupport v).isOpen_compl.mem_nhds hmem)
        fun y hy ↦ image_eq_zero_of_notMem_tsupport hy
    have hgrad : ∇ v x = 0 := by
      simp [gradient, Filter.EventuallyEq.fderiv_eq hzero_nhds]
    exact hx (by simp [hgrad])
  have hint3 : Integrable (fun x : E3 ↦ v x * Δ u x) volume :=
    (hv.continuous.mul (continuous_laplacian_real hu)).integrable_of_hasCompactSupport hvc.mul_right
  have hibp : ∫ x : E3, ⟪∇ u x, ∇ v x⟫_ℝ = -∫ x : E3, v x * Δ u x :=
    TauCeti.integral_inner_gradient_eq_neg_integral_mul_laplacian hu (hv.of_le (by norm_num)) hvc
  have h12 : Integrable (fun x : E3 ↦ u x * Δ v x + 2 * ⟪∇ u x, ∇ v x⟫_ℝ) volume := hint1.add hint2
  rw [hpoint, integral_add h12 hint3, integral_add hint1 hint2,
    integral_const_mul, hibp] at hzero
  have hcomm : ∫ x : E3, Δ u x * v x = ∫ x : E3, v x * Δ u x := by
    congr 1; ext x; ring
  linarith

private lemma laplacian_re_eq {ψ : E3 → ℂ} (hψ : ContDiff ℝ 2 ψ) (x : E3) :
    Δ (fun y ↦ (ψ y).re) x = (Δ ψ x).re := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis (fun y ↦ (ψ y).re)
      (EuclideanSpace.basisFun (Fin 3) ℝ),
    laplacian_eq_iteratedFDeriv_orthonormalBasis ψ (EuclideanSpace.basisFun (Fin 3) ℝ)]
  dsimp only
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change iteratedFDeriv ℝ 2 (Complex.reCLM ∘ ψ) x _ =
    Complex.reCLM (iteratedFDeriv ℝ 2 ψ x _)
  rw [ContinuousLinearMap.iteratedFDeriv_comp_left Complex.reCLM (hψ.contDiffAt) le_rfl]
  rfl

private lemma laplacian_im_eq {ψ : E3 → ℂ} (hψ : ContDiff ℝ 2 ψ) (x : E3) :
    Δ (fun y ↦ (ψ y).im) x = (Δ ψ x).im := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis (fun y ↦ (ψ y).im)
      (EuclideanSpace.basisFun (Fin 3) ℝ),
    laplacian_eq_iteratedFDeriv_orthonormalBasis ψ (EuclideanSpace.basisFun (Fin 3) ℝ)]
  dsimp only
  rw [Complex.im_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change iteratedFDeriv ℝ 2 (Complex.imCLM ∘ ψ) x _ =
    Complex.imCLM (iteratedFDeriv ℝ 2 ψ x _)
  rw [ContinuousLinearMap.iteratedFDeriv_comp_left Complex.imCLM (hψ.contDiffAt) le_rfl]
  rfl

private lemma contDiff_bump3 : ContDiff ℝ 2 (fun t : ℝ ↦ if 0 < t then t ^ 3 else 0) := by
  let b : ℝ → ℝ := fun t ↦ if 0 < t then t ^ 3 else 0
  let b1 : ℝ → ℝ := fun t ↦ if 0 < t then 3 * t ^ 2 else 0
  let b2 : ℝ → ℝ := fun t ↦ if 0 < t then 6 * t else 0
  have hb2_cont : Continuous b2 := by
    have heq : b2 = fun t : ℝ ↦ 6 * max 0 t := by
      ext t; dsimp only [b2]; split_ifs with h
      · rw [max_eq_right h.le]
      · rw [max_eq_left (not_lt.mp h), mul_zero]
    rw [heq]; fun_prop
  have hb1_deriv : ∀ t : ℝ, HasDerivAt b1 (b2 t) t := fun t ↦ by
    rcases lt_trichotomy 0 t with ht | rfl | ht
    · simp only [b2, ht, ↓reduceIte]
      have hfd : HasDerivAt (fun s : ℝ ↦ 3 * s ^ 2) (6 * t) t := by
        simpa [mul_assoc] using ((hasDerivAt_pow 2 t).const_mul 3).congr_deriv (by ring)
      refine hfd.congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds ht] with s hs
      have hs0 : 0 < s := mem_Ioi.mp hs
      simp [b1, hs0]
    · simp only [b2, lt_irrefl, ↓reduceIte]
      rw [hasDerivAt_iff_tendsto_slope_zero]
      have hlim : Tendsto (fun h : ℝ ↦ 3 * |h|) (𝓝[≠] 0) (𝓝 0) := by
        have hc : Continuous (fun h : ℝ ↦ 3 * |h|) := by fun_prop
        simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
      refine squeeze_zero_norm' (Filter.eventually_of_mem self_mem_nhdsWithin fun h _ ↦ ?_) hlim
      rw [smul_eq_mul, zero_add]
      by_cases hh : 0 < h
      · simp only [b1, hh, ↓reduceIte, lt_irrefl, sub_zero, Real.norm_eq_abs, abs_mul, abs_inv]
        rw [abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_of_pos (pow_pos hh 2), abs_of_pos hh]
        exact le_of_eq (by field_simp [hh.ne'])
      · simp [b1, hh]
    · simp only [b2, not_lt.mpr ht.le, ↓reduceIte]
      refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds ht] with s hs
      simp [b1, not_lt.mpr (le_of_lt hs)]
  have hb_deriv : ∀ t : ℝ, HasDerivAt b (b1 t) t := fun t ↦ by
    rcases lt_trichotomy 0 t with ht | rfl | ht
    · simp only [b1, ht, ↓reduceIte]
      have hfd : HasDerivAt (fun s : ℝ ↦ s ^ 3) (3 * t ^ 2) t := by
        simpa using hasDerivAt_pow 3 t
      refine hfd.congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds ht] with s hs
      have hs0 : 0 < s := mem_Ioi.mp hs
      simp [b, hs0]
    · simp only [b1, lt_irrefl, ↓reduceIte]
      rw [hasDerivAt_iff_tendsto_slope_zero]
      have hlim : Tendsto (fun h : ℝ ↦ h ^ 2) (𝓝[≠] 0) (𝓝 0) := by
        have hc : Continuous (fun h : ℝ ↦ h ^ 2) := by fun_prop
        simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
      refine squeeze_zero_norm' (Filter.eventually_of_mem self_mem_nhdsWithin fun h _ ↦ ?_) hlim
      rw [smul_eq_mul, zero_add]
      by_cases hh : 0 < h
      · simp only [b, hh, ↓reduceIte, lt_irrefl, sub_zero, Real.norm_eq_abs, abs_mul, abs_inv]
        rw [abs_of_pos (pow_pos hh 3), abs_of_pos hh]
        exact le_of_eq (by field_simp [hh.ne'])
      · simp only [b, hh, ↓reduceIte, lt_irrefl, sub_zero, mul_zero, norm_zero]
        positivity
    · simp only [b1, not_lt.mpr ht.le, ↓reduceIte]
      refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds ht] with s hs
      simp [b, not_lt.mpr (le_of_lt hs)]
  have hb1_c1 : ContDiff ℝ 1 b1 := contDiff_one_iff_deriv.mpr
    ⟨fun t ↦ (hb1_deriv t).differentiableAt,
      by rwa [show deriv b1 = b2 from funext fun t ↦ (hb1_deriv t).deriv]⟩
  exact (contDiff_succ_iff_deriv (n := (1 : ℕ))).mpr
    ⟨fun t ↦ (hb_deriv t).differentiableAt, by simp,
      by rwa [show deriv b = b1 from funext fun t ↦ (hb_deriv t).deriv]⟩

private lemma isHelmholtzScatteringSolution3D_nonconst :
    let y0 : E3 := fromTransverseAxial (0 : E2) 1
    let D : Set E3 := Metric.ball y0 (1 / 4)
    ∃ (n_sc : E3 → ℝ) (ui u : E3 → ℂ),
      (∀ x ∉ D, n_sc x = 1) ∧ n_sc y0 ≠ 1 ∧ ui ≠ 0 ∧ u ≠ ui ∧
      Measurable n_sc ∧ (∃ cMin cMax : ℝ, 0 < cMin ∧ ∀ x, n_sc x ∈ Icc cMin cMax) ∧
      ContDiff ℝ 2 u ∧ ContDiff ℝ 2 (u - ui) ∧
      IsHelmholtzScatteringSolution3D 1 1 n_sc ui u := by
  classical
  intro y0 D
  let L : E3 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) (Fin.last 2)
  let bump3 : ℝ → ℝ := fun t ↦ if 0 < t then t ^ 3 else 0
  let q : E3 → ℝ := fun x ↦ 1 / 16 - ‖x - y0‖ ^ 2
  let q2 : E3 → ℝ := fun w ↦ q w * q w
  let φ : E3 → ℝ := fun x ↦ bump3 (q x)
  let u_r : E3 → ℝ := fun x ↦ (1 + φ x) * Real.cos (L x)
  let ui : E3 → ℂ := fun x ↦ (Real.cos (L x) : ℂ)
  let u : E3 → ℂ := fun x ↦ (u_r x : ℂ)
  let n_sc : E3 → ℝ := fun x ↦ if x ∈ D then -(Δ u_r x) / u_r x else 1
  have hy0_norm : ‖y0‖ = 1 :=
    (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simp [y0, norm_sq_fromTransverseAxial])
  have hq_c2 : ContDiff ℝ 2 q :=
    contDiff_const.sub ((contDiff_id.sub contDiff_const).norm_sq ℝ)
  have hφ_c2 : ContDiff ℝ 2 φ := contDiff_bump3.comp hq_c2
  have hcos_c2 : ContDiff ℝ 2 (fun x : E3 ↦ Real.cos (L x)) := Real.contDiff_cos.comp L.contDiff
  have hur_c2 : ContDiff ℝ 2 u_r := (contDiff_const.add hφ_c2).mul hcos_c2
  have hur_c2_complex : ContDiff ℝ 2 u := Complex.ofRealCLM.contDiff.comp hur_c2
  have hui_c2 : ContDiff ℝ 2 ui := Complex.ofRealCLM.contDiff.comp hcos_c2
  have hu_sub_c2 : ContDiff ℝ 2 (u - ui) := hur_c2_complex.sub hui_c2
  have hL_dist : ∀ x ∈ D, |L x - 1| < 1 / 4 := fun x hx ↦ by
    have hLx : L x = axialCoord x := by simp [L, axialCoord_apply]
    have h1 : |L x - 1| ≤ ‖x - y0‖ := by
      rw [hLx]
      simpa [y0, axialCoord_sub, axialCoord_fromTransverseAxial] using
        abs_axialCoord_le_norm (x - y0)
    exact h1.trans_lt (mem_ball_iff_norm.mp hx)
  have hcos_pos : ∀ x ∈ D, 0 < Real.cos (L x) := fun x hx ↦ by
    have hlt := abs_lt.mp (hL_dist x hx)
    have hlo : -(Real.pi / 2) < L x := by linarith [hlt.1, Real.pi_gt_three]
    have hhi : L x < Real.pi / 2 := by linarith [hlt.2, Real.pi_gt_three]
    exact Real.cos_pos_of_mem_Ioo ⟨hlo, hhi⟩
  have hcos_lb : ∀ x ∈ D, 7 / 32 ≤ Real.cos (L x) := fun x hx ↦ by
    have hlt := abs_lt.mp (hL_dist x hx)
    have hsq : (L x) ^ 2 ≤ (5 / 4 : ℝ) ^ 2 := by nlinarith
    linarith [Real.one_sub_sq_div_two_le_cos (x := L x)]
  have hφ_nn : ∀ x, 0 ≤ φ x := fun x ↦ by
    dsimp only [φ, bump3]; split_ifs with h
    · positivity
    · exact le_rfl
  have hur_pos : ∀ x ∈ D, 0 < u_r x := fun x hx ↦
    mul_pos (by linarith [hφ_nn x]) (hcos_pos x hx)
  have hn_meas : Measurable n_sc :=
    Measurable.ite measurableSet_ball
      ((continuous_laplacian_real hur_c2).measurable.neg.div hur_c2.continuous.measurable)
      measurable_const
  have hlap_cos : ∀ x : E3, Δ (fun y ↦ Real.cos (L y)) x = -Real.cos (L x) := fun x ↦ by
    let T : ℝ →L[ℝ] (E3 →L[ℝ] ℝ) := ContinuousLinearMap.smulRightL ℝ E3 ℝ L
    have hdf1 : ∀ y : E3, fderiv ℝ (fun z ↦ Real.cos (L z)) y = T (-Real.sin (L y)) := fun y ↦ by
      have hfd : HasFDerivAt (fun z ↦ Real.cos (L z)) (T (-Real.sin (L y))) y := by
        refine ((Real.hasDerivAt_cos (L y)).hasFDerivAt.comp y L.hasFDerivAt).congr_fderiv ?_
        ext v; simp [T, L]
      exact hfd.fderiv
    have hdf2 : fderiv ℝ (fderiv ℝ (fun z ↦ Real.cos (L z))) x =
        T.comp (T (-Real.cos (L x))) := by
      have hsin : HasFDerivAt (fun y ↦ -Real.sin (L y)) (L.smulRight (-Real.cos (L x))) x := by
        refine (((Real.hasDerivAt_sin (L x)).neg).hasFDerivAt.comp x L.hasFDerivAt).congr_fderiv ?_
        ext v; simp [L]
      have hfd2 := T.hasFDerivAt.comp x hsin
      rw [show fderiv ℝ (fun z ↦ Real.cos (L z)) = fun y ↦ T (-Real.sin (L y)) from funext hdf1]
      exact hfd2.fderiv
    rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ (EuclideanSpace.basisFun (Fin 3) ℝ)]
    simp only [← bilinearIteratedFDerivTwo_eq_iteratedFDeriv, bilinearIteratedFDerivTwo,
      ContinuousLinearMap.toLinearMap₁₂_apply, hdf2, Fin.sum_univ_three]
    change (L (EuclideanSpace.basisFun (Fin 3) ℝ 0)) •
        ((L (EuclideanSpace.basisFun (Fin 3) ℝ 0)) • (-Real.cos (L x))) +
      (L (EuclideanSpace.basisFun (Fin 3) ℝ 1)) •
        ((L (EuclideanSpace.basisFun (Fin 3) ℝ 1)) • (-Real.cos (L x))) +
      (L (EuclideanSpace.basisFun (Fin 3) ℝ 2)) •
        ((L (EuclideanSpace.basisFun (Fin 3) ℝ 2)) • (-Real.cos (L x))) = -Real.cos (L x)
    simp [L]
  have hcos_grad : ∀ z : E3, ∇ (fun w ↦ Real.cos (L w)) z = (-Real.sin (L z)) • y0 := fun z ↦ by
    have hL_inner : ∀ v : E3, ⟪y0, v⟫_ℝ = L v := fun v ↦ by
      have h : y0 = fromTransverseAxial (0 : E2) 1 := rfl
      conv_lhs => rw [← fromTransverseAxial_eta v, h]
      rw [inner_fromTransverseAxial, inner_zero_left, zero_add, one_mul, axialCoord_apply]
      rfl
    have hfd : HasFDerivAt (fun w ↦ Real.cos (L w))
        ((InnerProductSpace.toDual ℝ E3) ((-Real.sin (L z)) • y0)) z := by
      refine ((Real.hasDerivAt_cos (L z)).hasFDerivAt.comp z L.hasFDerivAt).congr_fderiv ?_
      ext v
      simp [InnerProductSpace.toDual_apply_apply, hL_inner v, mul_comm]
    exact (hasGradientAt_iff_hasFDerivAt.mpr hfd).gradient
  have hpde_real : ∀ x : E3, Δ u_r x + n_sc x * u_r x = 0 := fun x ↦ by
    by_cases hx : x ∈ D
    · simp only [n_sc, hx, ↓reduceIte]
      have hne : u_r x ≠ 0 := (hur_pos x hx).ne'
      field_simp [hne]; ring
    · simp only [n_sc, hx, ↓reduceIte, one_mul]
      have hcont : Continuous (fun y : E3 ↦ Δ u_r y + u_r y) :=
        (continuous_laplacian_real hur_c2).add hur_c2.continuous
      have hx_ge : (1 / 4 : ℝ) ≤ ‖x - y0‖ := by
        simpa [D, mem_ball, dist_eq_norm] using hx
      have hx_ne : x - y0 ≠ 0 := fun h ↦ by rw [h, norm_zero] at hx_ge; linarith
      let seq : ℕ → E3 := fun k ↦ x + (((k + 1 : ℕ) : ℝ)⁻¹ • (x - y0))
      have hseq_tend : Tendsto seq atTop (𝓝 x) := by
        have hinv : Tendsto (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
        simpa [seq] using (tendsto_const_nhds (x := x)).add
          (hinv.smul (tendsto_const_nhds (x := x - y0)))
      have hseq_zero : ∀ k : ℕ, Δ u_r (seq k) + u_r (seq k) = 0 := fun k ↦ by
        have hgt : (1 / 4 : ℝ) < ‖seq k - y0‖ := by
          have hsub : seq k - y0 = (1 + ((k + 1 : ℕ) : ℝ)⁻¹) • (x - y0) := by
            dsimp only [seq]; rw [add_sub_right_comm, add_smul, one_smul]
          rw [hsub, norm_smul, Real.norm_of_nonneg (by positivity)]
          have hpos : 0 < ((k + 1 : ℕ) : ℝ)⁻¹ := by positivity
          nlinarith [norm_pos_iff.mpr hx_ne]
        have hopen : IsOpen {z : E3 | (1 / 4 : ℝ) < ‖z - y0‖} :=
          isOpen_lt continuous_const (continuous_id.sub continuous_const).norm
        have heq : u_r =ᶠ[𝓝 (seq k)] fun z ↦ Real.cos (L z) := by
          filter_upwards [hopen.mem_nhds hgt] with z hz
          have hq_le : q z ≤ 0 := by
            dsimp only [q]
            have : (1 / 4 : ℝ) ^ 2 ≤ ‖z - y0‖ ^ 2 := pow_le_pow_left₀ (by norm_num) hz.le 2
            linarith
          simp [u_r, φ, bump3, not_lt.mpr hq_le]
        have hlap_eq : Δ u_r (seq k) = Δ (fun z ↦ Real.cos (L z)) (seq k) := by
          rw [laplacian_eq_iteratedFDeriv_orthonormalBasis u_r (EuclideanSpace.basisFun (Fin 3) ℝ),
            laplacian_eq_iteratedFDeriv_orthonormalBasis _ (EuclideanSpace.basisFun (Fin 3) ℝ)]
          dsimp only
          rw [(Filter.EventuallyEq.iteratedFDeriv ℝ heq 2).eq_of_nhds]
        rw [hlap_eq, hlap_cos, Filter.EventuallyEq.eq_of_nhds heq]; ring
      exact tendsto_nhds_unique (hcont.continuousAt.tendsto.comp hseq_tend)
        ((tendsto_const_nhds (x := (0 : ℝ))).congr fun k ↦ (hseq_zero k).symm)
  have hq_fd : ∀ z : E3, HasFDerivAt q (-(2 : ℝ) • innerSL ℝ (z - y0)) z := fun z ↦ by
    have hnsq := ((hasFDerivAt_id z).sub (hasFDerivAt_const y0 z)).norm_sq
    refine ((hasFDerivAt_const (1 / 16 : ℝ) z).sub hnsq).congr_fderiv ?_
    ext v; simp [real_inner_comm]
  have hq_grad : ∀ z : E3, ∇ q z = -(2 : ℝ) • (z - y0) := fun z ↦ by
    refine (hasGradientAt_iff_hasFDerivAt.mpr ((hq_fd z).congr_fderiv ?_)).gradient
    ext v; simp [InnerProductSpace.toDual_apply_apply]
  have hq_lap : ∀ z : E3, Δ q z = -6 := fun z ↦ by
    have hfd1 : fderiv ℝ q = fun w ↦ -(2 : ℝ) • innerSL ℝ (w - y0) :=
      funext fun w ↦ (hq_fd w).fderiv
    have hfd2 : fderiv ℝ (fderiv ℝ q) z =
        -(2 : ℝ) • (innerSL ℝ : E3 →L[ℝ] E3 →L[ℝ] ℝ) := by
      rw [hfd1]
      have h := ((innerSL ℝ : E3 →L[ℝ] E3 →L[ℝ] ℝ).hasFDerivAt.comp z
        ((hasFDerivAt_id z).sub (hasFDerivAt_const y0 z))).const_smul (-(2 : ℝ))
      have h' : HasFDerivAt (fun w ↦ -(2 : ℝ) • innerSL ℝ (w - y0))
          (-(2 : ℝ) • (innerSL ℝ : E3 →L[ℝ] E3 →L[ℝ] ℝ)) z := by
        refine h.congr_fderiv ?_
        ext u' v'; simp
      exact h'.fderiv
    rw [laplacian_eq_iteratedFDeriv_orthonormalBasis q (EuclideanSpace.basisFun (Fin 3) ℝ)]
    simp only [← bilinearIteratedFDerivTwo_eq_iteratedFDeriv, bilinearIteratedFDerivTwo,
      ContinuousLinearMap.toLinearMap₁₂_apply, hfd2, Fin.sum_univ_three,
      LinearMap.comp_apply, ContinuousLinearMap.coeLMₛₗ_apply, ContinuousLinearMap.coe_coe,
      smul_apply, smul_eq_mul]
    change -2 * ⟪(EuclideanSpace.basisFun (Fin 3) ℝ) 0, (EuclideanSpace.basisFun (Fin 3) ℝ) 0⟫_ℝ +
      -2 * ⟪(EuclideanSpace.basisFun (Fin 3) ℝ) 1, (EuclideanSpace.basisFun (Fin 3) ℝ) 1⟫_ℝ +
      -2 * ⟪(EuclideanSpace.basisFun (Fin 3) ℝ) 2, (EuclideanSpace.basisFun (Fin 3) ℝ) 2⟫_ℝ = -6
    simp
    norm_num
  have hq2_fd : ∀ z : E3, HasFDerivAt q2 ((-(4 : ℝ) * q z) • innerSL ℝ (z - y0)) z := fun z ↦ by
    refine ((hq_fd z).fun_mul (hq_fd z)).congr_fderiv ?_
    ext v; simp; ring
  have hq2_grad : ∀ z : E3, ∇ q2 z = (-(4 : ℝ) * q z) • (z - y0) := fun z ↦ by
    refine (hasGradientAt_iff_hasFDerivAt.mpr ((hq2_fd z).congr_fderiv ?_)).gradient
    ext v; simp [InnerProductSpace.toDual_apply_apply]
  have hq2_lap : ∀ z : E3, Δ q2 z = -12 * q z + 8 * ‖z - y0‖ ^ 2 := fun z ↦ by
    rw [show q2 = fun w ↦ q w * q w from rfl, hq_c2.contDiffAt.laplacian_fun_mul hq_c2.contDiffAt,
      hq_grad, hq_lap, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
    ring
  have hφ_ev : ∀ z ∈ D, φ =ᶠ[𝓝 z] fun w ↦ q w * q2 w := fun z hz ↦ by
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    have hqw : 0 < q w := by
      dsimp only [q]
      have hlt : ‖w - y0‖ < 1 / 4 := mem_ball_iff_norm.mp hw
      have hsq : ‖w - y0‖ ^ 2 < (1 / 4 : ℝ) ^ 2 := by nlinarith [norm_nonneg (w - y0)]
      linarith
    simp only [φ, bump3, q2, hqw, ↓reduceIte]; ring
  have hφ_grad : ∀ z ∈ D, ∇ φ z = (-(6 : ℝ) * q z ^ 2) • (z - y0) := fun z hz ↦ by
    have hfd : HasFDerivAt (fun w ↦ q w * q2 w)
        ((-(6 : ℝ) * q z ^ 2) • innerSL ℝ (z - y0)) z := by
      refine ((hq_fd z).fun_mul (hq2_fd z)).congr_fderiv ?_
      ext v; simp [q2]; ring
    have hgrad_q3 : ∇ (fun w ↦ q w * q2 w) z = (-(6 : ℝ) * q z ^ 2) • (z - y0) := by
      refine (hasGradientAt_iff_hasFDerivAt.mpr (hfd.congr_fderiv ?_)).gradient
      ext v; simp [InnerProductSpace.toDual_apply_apply]
    simpa [gradient, Filter.EventuallyEq.fderiv_eq (hφ_ev z hz)] using hgrad_q3
  have hφ_lap : ∀ z ∈ D, Δ φ z = -18 * q z ^ 2 + 24 * q z * ‖z - y0‖ ^ 2 := fun z hz ↦ by
    have hlap_eq : Δ φ z = Δ (fun w ↦ q w * q2 w) z := by
      rw [laplacian_eq_iteratedFDeriv_orthonormalBasis φ (EuclideanSpace.basisFun (Fin 3) ℝ),
        laplacian_eq_iteratedFDeriv_orthonormalBasis _ (EuclideanSpace.basisFun (Fin 3) ℝ)]
      dsimp only
      rw [(Filter.EventuallyEq.iteratedFDeriv ℝ (hφ_ev z hz) 2).eq_of_nhds]
    rw [hlap_eq, hq_c2.contDiffAt.laplacian_fun_mul (hq_c2.mul hq_c2).contDiffAt, hq_grad,
      hq2_grad, hq_lap, hq2_lap, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq]
    ring
  have h1φ_grad : ∀ z : E3, ∇ (fun w ↦ 1 + φ w) z = ∇ φ z := fun z ↦ by
    have hfd : fderiv ℝ (fun w ↦ 1 + φ w) z = fderiv ℝ φ z := by
      have h1 := (hasFDerivAt_const (1 : ℝ) z).fun_add
        (hφ_c2.differentiable (by norm_num) z).hasFDerivAt
      rw [h1.fderiv, zero_add]
    simp [gradient, hfd]
  have h1φ_lap : ∀ z : E3, Δ (fun w ↦ 1 + φ w) z = Δ φ z := fun z ↦ by
    have hlap_add : Δ (fun w ↦ (1 : ℝ) + φ w) z = Δ (fun _ : E3 ↦ (1 : ℝ)) z + Δ φ z := by
      rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ (EuclideanSpace.basisFun (Fin 3) ℝ),
        laplacian_eq_iteratedFDeriv_orthonormalBasis _ (EuclideanSpace.basisFun (Fin 3) ℝ),
        laplacian_eq_iteratedFDeriv_orthonormalBasis _ (EuclideanSpace.basisFun (Fin 3) ℝ),
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change iteratedFDeriv ℝ 2 ((fun _ : E3 ↦ (1 : ℝ)) + φ) z _ = _
      rw [iteratedFDeriv_add_apply (contDiff_const.contDiffAt) hφ_c2.contDiffAt]
      rfl
    have hzero : Δ (fun _ : E3 ↦ (1 : ℝ)) z = 0 := by
      rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ (EuclideanSpace.basisFun (Fin 3) ℝ)]
      simp [iteratedFDeriv_const_of_ne]
    rw [hlap_add, hzero, zero_add]
  have hur_lap : ∀ z ∈ D, Δ u_r z =
      -u_r z + 2 * ⟪∇ φ z, ∇ (fun w ↦ Real.cos (L w)) z⟫_ℝ + Δ φ z * Real.cos (L z) :=
    fun z _ ↦ by
      rw [show u_r = fun w ↦ (1 + φ w) * Real.cos (L w) from rfl,
        (contDiff_const.add hφ_c2).contDiffAt.laplacian_fun_mul hcos_c2.contDiffAt,
        h1φ_grad z, hlap_cos z, h1φ_lap z]
      ring
  have hn_ne : n_sc y0 ≠ 1 := by
    have hy0_mem : y0 ∈ D := Metric.mem_ball_self (by norm_num)
    have hq_y0 : q y0 = 1 / 16 := by
      dsimp only [q]; rw [sub_self, norm_zero, zero_pow two_ne_zero, sub_zero]
    have hφ_grad0 : ∇ φ y0 = 0 := by simp [hφ_grad y0 hy0_mem]
    have hφ_lap0 : Δ φ y0 = -(18 / 256 : ℝ) := by
      rw [hφ_lap y0 hy0_mem, hq_y0, sub_self, norm_zero]; norm_num
    have hur_lap0 : Δ u_r y0 = -u_r y0 - (18 / 256 : ℝ) * Real.cos (L y0) := by
      rw [hur_lap y0 hy0_mem, hφ_grad0, hφ_lap0, inner_zero_left, mul_zero, add_zero]
      ring
    simp only [n_sc, hy0_mem, ↓reduceIte, hur_lap0]
    have hur0_pos : 0 < u_r y0 := hur_pos y0 hy0_mem
    have hcos0_pos : 0 < Real.cos (L y0) := hcos_pos y0 hy0_mem
    have hgt : 1 < -(-u_r y0 - (18 / 256 : ℝ) * Real.cos (L y0)) / u_r y0 := by
      rw [lt_div_iff₀ hur0_pos]; linarith
    exact hgt.ne'
  have hn_bounds : ∀ x : E3, n_sc x ∈ Icc (1 / 2 : ℝ) (3 / 2) := fun x ↦ by
    by_cases hx : x ∈ D
    · have hx_lt : ‖x - y0‖ < 1 / 4 := mem_ball_iff_norm.mp hx
      have hx_sq : ‖x - y0‖ ^ 2 < 1 / 16 := by nlinarith [norm_nonneg (x - y0)]
      have hq_pos : 0 < q x := by dsimp only [q]; linarith
      have hq_le : q x ≤ 1 / 16 := by dsimp only [q]; linarith [sq_nonneg ‖x - y0‖]
      have hφ_grad_norm : ‖∇ φ x‖ ≤ 6 / 1024 := by
        rw [hφ_grad x hx, norm_smul, Real.norm_eq_abs,
          abs_of_nonpos (by nlinarith [sq_nonneg (q x)])]
        have hq_sq : q x ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := by nlinarith
        nlinarith [norm_nonneg (x - y0)]
      have hφ_lap_abs : |Δ φ x| ≤ 3 / 32 := by
        rw [hφ_lap x hx]
        have hq_sq : q x ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := by nlinarith
        have hmul : q x * ‖x - y0‖ ^ 2 ≤ (1 / 16 : ℝ) * (1 / 16 : ℝ) :=
          mul_le_mul hq_le hx_sq.le (sq_nonneg _) (by norm_num)
        refine abs_le.mpr ⟨?_, ?_⟩ <;> nlinarith [sq_nonneg (q x), sq_nonneg ‖x - y0‖]
      have hcos_grad_norm : ‖∇ (fun w ↦ Real.cos (L w)) x‖ ≤ 1 := by
        rw [hcos_grad x, norm_smul, Real.norm_eq_abs, abs_neg, hy0_norm, mul_one]
        exact Real.abs_sin_le_one _
      have hur_lb : 7 / 32 ≤ u_r x := by
        dsimp only [u_r]
        nlinarith [hφ_nn x, hcos_lb x hx]
      have hnum_abs : |2 * ⟪∇ φ x, ∇ (fun w ↦ Real.cos (L w)) x⟫_ℝ +
          Δ φ x * Real.cos (L x)| ≤ 27 / 256 := by
        have h1 : |⟪∇ φ x, ∇ (fun w ↦ Real.cos (L w)) x⟫_ℝ| ≤ 6 / 1024 :=
          (abs_real_inner_le_norm _ _).trans (by
            have := mul_le_mul hφ_grad_norm hcos_grad_norm (norm_nonneg _) (by norm_num)
            linarith)
        have h2 : |Δ φ x * Real.cos (L x)| ≤ 3 / 32 := by
          rw [abs_mul]
          exact (mul_le_mul hφ_lap_abs (Real.abs_cos_le_one _) (abs_nonneg _) (by norm_num)).trans
            (by norm_num)
        have h3 := abs_add_le (2 * ⟪∇ φ x, ∇ (fun w ↦ Real.cos (L w)) x⟫_ℝ)
          (Δ φ x * Real.cos (L x))
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h3
        linarith
      have hdiff_eq : n_sc x - 1 = -(2 * ⟪∇ φ x, ∇ (fun w ↦ Real.cos (L w)) x⟫_ℝ +
          Δ φ x * Real.cos (L x)) / u_r x := by
        simp only [n_sc, hx, ↓reduceIte, hur_lap x hx]
        have hne : u_r x ≠ 0 := (hur_pos x hx).ne'
        field_simp [hne]; ring
      have hdiff_abs : |n_sc x - 1| ≤ 27 / 56 := by
        rw [hdiff_eq, abs_div, abs_neg, abs_of_pos (hur_pos x hx)]
        have hdiv : |2 * ⟪∇ φ x, ∇ (fun w ↦ Real.cos (L w)) x⟫_ℝ +
            Δ φ x * Real.cos (L x)| / u_r x ≤ (27 / 256) / (7 / 32) :=
          div_le_div₀ (by norm_num) hnum_abs (by norm_num) hur_lb
        linarith
      have hpair := abs_le.mp hdiff_abs
      exact ⟨by linarith, by linarith⟩
    · simp only [n_sc, hx, ↓reduceIte]
      exact ⟨by norm_num, by norm_num⟩
  have hui_ne : ui ≠ 0 := fun h ↦ by
    have h0 := congrFun h 0; simp [ui, L] at h0
  have hu_ne : u ≠ ui := fun h ↦ by
    have hy0 := congrArg Complex.re (congrFun h y0)
    simp only [u, ui, Complex.ofReal_re, u_r, φ, bump3, q, sub_self, norm_zero,
      zero_pow two_ne_zero, sub_zero] at hy0
    have hcos0_pos : 0 < Real.cos (L y0) := hcos_pos y0 (Metric.mem_ball_self (by norm_num))
    have hgt : (0 : ℝ) < 1 / 16 := by norm_num
    simp only [hgt, ↓reduceIte] at hy0
    nlinarith
  have hweak : ∀ ψ : E3 → ℂ, ContDiff ℝ 2 ψ → HasCompactSupport ψ →
      Integrable (fun x : E3 ↦ u x * (Δ ψ x + ((1 ^ 2 * n_sc x : ℝ) : ℂ) * ψ x)) volume ∧
      ∫ x : E3, u x * (Δ ψ x + ((1 ^ 2 * n_sc x : ℝ) : ℂ) * ψ x) = 0 := fun ψ hψ hψc ↦ by
    have hre_c2 : ContDiff ℝ 2 (fun x ↦ (ψ x).re) := Complex.reCLM.contDiff.comp hψ
    have him_c2 : ContDiff ℝ 2 (fun x ↦ (ψ x).im) := Complex.imCLM.contDiff.comp hψ
    have hre_supp : HasCompactSupport (fun x ↦ (ψ x).re) :=
      hψc.comp_left Complex.zero_re
    have him_supp : HasCompactSupport (fun x ↦ (ψ x).im) :=
      hψc.comp_left Complex.zero_im
    have hmul_eq : ∀ (x : E3) (r : ℝ), u_r x * (n_sc x * r) = -(Δ u_r x * r) := fun x r ↦ by
      have hp : n_sc x * u_r x = -Δ u_r x := eq_neg_of_add_eq_zero_right (hpde_real x)
      calc u_r x * (n_sc x * r) = (n_sc x * u_r x) * r := by ring
        _ = (-Δ u_r x) * r := by rw [hp]
        _ = -(Δ u_r x * r) := by ring
    have hreal_int : ∀ v : E3 → ℝ, ContDiff ℝ 2 v → HasCompactSupport v →
        Integrable (fun x : E3 ↦ u_r x * (Δ v x + n_sc x * v x)) volume := fun v hv hvc ↦ by
      have heq : (fun x : E3 ↦ u_r x * (Δ v x + n_sc x * v x)) =
          fun x ↦ u_r x * Δ v x - Δ u_r x * v x := by
        ext x; rw [mul_add, hmul_eq x (v x), sub_eq_add_neg]
      rw [heq]
      exact ((hur_c2.continuous.mul (continuous_laplacian_real hv)).integrable_of_hasCompactSupport
        (hasCompactSupport_laplacian_real hvc).mul_left).sub
        (((continuous_laplacian_real hur_c2).mul hv.continuous).integrable_of_hasCompactSupport
          hvc.mul_left)
    have hreal_zero : ∀ v : E3 → ℝ, ContDiff ℝ 2 v → HasCompactSupport v →
        ∫ x : E3, u_r x * (Δ v x + n_sc x * v x) = 0 := fun v hv hvc ↦ by
      have h1 : Integrable (fun x : E3 ↦ u_r x * Δ v x) volume :=
        (hur_c2.continuous.mul (continuous_laplacian_real hv)).integrable_of_hasCompactSupport
          (hasCompactSupport_laplacian_real hvc).mul_left
      have h2 : Integrable (fun x : E3 ↦ u_r x * (n_sc x * v x)) volume := by
        have heq : (fun x : E3 ↦ u_r x * (n_sc x * v x)) = fun x ↦ -(Δ u_r x * v x) :=
          funext fun x ↦ hmul_eq x (v x)
        rw [heq]
        exact (((continuous_laplacian_real hur_c2).mul
          hv.continuous).neg).integrable_of_hasCompactSupport hvc.mul_left.neg
      have hsplit : (fun x : E3 ↦ u_r x * (Δ v x + n_sc x * v x)) =
          fun x ↦ u_r x * Δ v x + u_r x * (n_sc x * v x) := funext fun x ↦ by ring
      rw [hsplit, integral_add h1 h2, integral_mul_laplacian_real hur_c2 hv hvc]
      have hneg : (fun x : E3 ↦ u_r x * (n_sc x * v x)) = fun x ↦ -(Δ u_r x * v x) :=
        funext fun x ↦ hmul_eq x (v x)
      rw [hneg, integral_neg, add_neg_cancel]
    have hsplit_c : (fun x : E3 ↦ u x * (Δ ψ x + ((1 ^ 2 * n_sc x : ℝ) : ℂ) * ψ x)) =
        fun x ↦ ((u_r x * (Δ (fun y ↦ (ψ y).re) x + n_sc x * (ψ x).re) : ℝ) : ℂ) +
          cI * ((u_r x * (Δ (fun y ↦ (ψ y).im) x + n_sc x * (ψ x).im) : ℝ) : ℂ) := by
      ext x
      apply Complex.ext
      · simp [u, laplacian_re_eq hψ]
      · simp [u, laplacian_im_eq hψ]
    have hint_re : Integrable (fun x : E3 ↦
        ((u_r x * (Δ (fun y ↦ (ψ y).re) x + n_sc x * (ψ x).re) : ℝ) : ℂ)) volume :=
      Complex.ofRealCLM.integrable_comp (hreal_int _ hre_c2 hre_supp)
    have hint_im : Integrable (fun x : E3 ↦
        cI * ((u_r x * (Δ (fun y ↦ (ψ y).im) x + n_sc x * (ψ x).im) : ℝ) : ℂ)) volume :=
      (Complex.ofRealCLM.integrable_comp (hreal_int _ him_c2 him_supp)).const_mul cI
    refine ⟨by rw [hsplit_c]; exact hint_re.add hint_im, ?_⟩
    rw [hsplit_c, integral_add hint_re hint_im, integral_const_mul, complex_integral_ofReal,
      complex_integral_ofReal, hreal_zero _ hre_c2 hre_supp, hreal_zero _ him_c2 him_supp]
    simp
  have hnu_loc : LocallyIntegrable (fun x ↦ (n_sc x : ℂ) * u x) volume := by
    have hmeas : AEStronglyMeasurable (fun x ↦ (n_sc x : ℂ) * u x) volume :=
      ((Complex.continuous_ofReal.measurable.comp hn_meas).aestronglyMeasurable).mul
        hur_c2_complex.continuous.aestronglyMeasurable
    have hmaj : LocallyIntegrable (fun x ↦ (3 / 2 : ℝ) * ‖u x‖) volume :=
      (continuous_const.mul hur_c2_complex.continuous.norm).locallyIntegrable
    refine hmaj.mono hmeas (ae_of_all _ fun x ↦ ?_)
    have hnx := hn_bounds x
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_of_nonneg (mul_nonneg (by norm_num) (norm_nonneg _)),
      abs_of_nonneg (by linarith [hnx.1])]
    exact mul_le_mul_of_nonneg_right hnx.2 (norm_nonneg _)
  have hdiff : ∀ᶠ x in cocompact E3, DifferentiableAt ℝ (u - ui) x :=
    Filter.Eventually.of_forall (hu_sub_c2.differentiable (by norm_num))
  have hout : HelmholtzPDE.IsSommerfeldOutgoing3D 1 (u - ui) := by
    rw [HelmholtzPDE.isSommerfeldOutgoing3D_def]
    have hzero_out : ∀ x : E3, 2 ≤ ‖x‖ → (u - ui) x = 0 := fun x hx ↦ by
      have hgt : (1 / 4 : ℝ) < ‖x - y0‖ := by
        have h := norm_sub_norm_le x y0; linarith
      have hq_le : q x ≤ 0 := by
        dsimp only [q]; nlinarith
      simp [u, ui, u_r, φ, bump3, not_lt.mpr hq_le]
    refine ⟨⟨0, 2, fun x hx ↦ by rw [hzero_out x hx, norm_zero, mul_zero]⟩, ?_⟩
    refine tendsto_const_nhds.congr' ?_
    have hmem : {x : E3 | 3 < ‖x‖} ∈ cocompact E3 :=
      Filter.mem_cocompact.mpr ⟨Metric.closedBall 0 3, isCompact_closedBall 0 3, fun x hx ↦ by
        simpa [mem_compl_iff, mem_closedBall, dist_zero_right] using hx⟩
    filter_upwards [hmem] with x hx
    have hopen : IsOpen {z : E3 | 2 < ‖z‖} := isOpen_lt continuous_const continuous_norm
    have heq0 : (u - ui) =ᶠ[𝓝 x] 0 :=
      Filter.Eventually.mono (hopen.mem_nhds (by linarith : (2 : ℝ) < ‖x‖)) fun z hz ↦
        hzero_out z hz.le
    rw [Filter.EventuallyEq.fderiv_eq heq0, Filter.EventuallyEq.eq_of_nhds heq0]; simp
  refine ⟨n_sc, ui, u, fun x hx ↦ by simp [n_sc, hx], hn_ne, hui_ne, hu_ne,
    hn_meas, ⟨1 / 2, 3 / 2, by norm_num, hn_bounds⟩, hur_c2_complex, hu_sub_c2, ?_⟩
  exact isHelmholtzScatteringSolution3D_iff.mpr
    ⟨contDiff_two_memComplexWkpLoc hur_c2_complex, hn_meas.aestronglyMeasurable,
      ⟨1 / 2, 3 / 2, by norm_num, ae_of_all _ hn_bounds⟩,
      hur_c2_complex.continuous.locallyIntegrable, hnu_loc, hweak, hdiff, hout⟩

/-- Unconditional joint non-vacuity of the standing geometric, random-medium, focal-spot,
dual-focal-spot, and non-constant-medium weak Helmholtz scattering hypotheses. -/
theorem nonvacuity_standing_hypotheses :
    let D : Set E3 := Metric.ball (fromTransverseAxial 0 1) (1 / 4)
    let y0 : E3 := fromTransverseAxial 0 1
    let Bset : Set ℝ := Icc 1 2
    D.Nonempty ∧ IsOpen D ∧ MeasurableSet D ∧ Bornology.IsBounded D ∧
      (∀ y ∈ D, (1 / 2 : ℝ) ≤ axialCoord y) ∧
      (∀ y ∈ D, ∀ x ∈ probeEmbed '' probeCube 2 1, (1 / 2 : ℝ) ≤ dist y x) ∧
      (∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : AddAction E3 Ω)
        (P : Measure Ω) (_ : IsProbabilityMeasure P) (n : E3 → Ω → ℝ)
        (nMin nMax : ℝ) (Φ φ : ℝ → ℝ),
        0 < nMin ∧ nMin < 1 ∧ 1 < nMax ∧
        (∀ x ϖ, n x ϖ ∈ Icc nMin nMax) ∧
        (∀ x, ∫ ϖ, n x ϖ ∂P = 1) ∧
        Measurable (fun p : E3 × Ω ↦ p.1 +ᵥ p.2) ∧
        IsStationaryField P n ∧
        (∀ y : E3, MeasurePreserving (y +ᵥ ·) P P) ∧
        (∀ r, 0 ≤ φ r) ∧ Antitone φ ∧
        IsSpatialAlphaMixing (fun x ϖ ↦ n x ϖ - 1) P φ ∧
        Integrable (fun x : E3 ↦ Real.sqrt (φ (‖x‖ / 2))) volume ∧
        (∀ r ≥ 0, 0 ≤ Φ r) ∧ AntitoneOn Φ (Set.Ici 0) ∧
        (∀ x, ‖fieldCovariance P n x‖ ≤ Φ ‖x‖) ∧
        (∀ p : ℝ, 0 ≤ p → Integrable (fun x : E3 ↦ Φ ‖x‖ * ‖x‖ ^ p) volume) ∧
        0 < ∫ x, fieldCovariance P n x) ∧
      (∃ R_spot ∈ Ioo (0 : ℝ) (1 / 4),
        IsFocalSpot3D D 1 Bset 1 1 (1 / 2) y0 (D ∩ Metric.ball y0 R_spot) ∧
        IsDualFocalSpot3D D 1 Bset 1 1 (1 / 2) y0 (D ∩ Metric.ball y0 R_spot)) ∧
      (∃ (n_sc : E3 → ℝ) (ui u : E3 → ℂ),
        (∀ x ∉ D, n_sc x = 1) ∧ n_sc y0 ≠ 1 ∧ ui ≠ 0 ∧ u ≠ ui ∧
        Measurable n_sc ∧ (∃ cMin cMax : ℝ, 0 < cMin ∧ ∀ x, n_sc x ∈ Icc cMin cMax) ∧
        ContDiff ℝ 2 u ∧ ContDiff ℝ 2 (u - ui) ∧
        IsHelmholtzScatteringSolution3D 1 1 n_sc ui u) := by
  intro D y0 Bset
  have hy0_mem : y0 ∈ D := Metric.mem_ball_self (by norm_num)
  have hD_ne : D.Nonempty := ⟨y0, hy0_mem⟩
  have hD_open : IsOpen D := Metric.isOpen_ball
  have hD_meas : MeasurableSet D := measurableSet_ball
  have hD_bdd : Bornology.IsBounded D := Metric.isBounded_ball
  have hD_ax : ∀ y ∈ D, (1 / 2 : ℝ) ≤ axialCoord y := fun y hy ↦ by
    have h1 : |axialCoord y - 1| ≤ ‖y - y0‖ := by
      simpa [y0, axialCoord_sub, axialCoord_fromTransverseAxial] using abs_axialCoord_le_norm (y -
        y0)
    have h2 : ‖y - y0‖ < 1 / 4 := mem_ball_iff_norm.mp hy
    linarith [(abs_le.mp (h1.trans h2.le)).1]
  have hD_sep : ∀ y ∈ D, ∀ x ∈ probeEmbed '' probeCube 2 1, (1 / 2 : ℝ) ≤ dist y x := by
    rintro y hy _ ⟨u, _, rfl⟩
    have h1 : (1 / 2 : ℝ) ≤ axialCoord (y - probeEmbed u) := by
      rw [axialCoord_sub, probeEmbed_apply, axialCoord_fromTransverseAxial, sub_zero]
      exact hD_ax y hy
    exact h1.trans
      ((le_abs_self _).trans ((abs_axialCoord_le_norm _).trans_eq (dist_eq_norm _ _).symm))
  have hPM : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : AddAction E3 Ω)
      (P : Measure Ω) (_ : IsProbabilityMeasure P) (n : E3 → Ω → ℝ)
      (nMin nMax : ℝ) (Φ φ : ℝ → ℝ),
      0 < nMin ∧ nMin < 1 ∧ 1 < nMax ∧
      (∀ x ϖ, n x ϖ ∈ Icc nMin nMax) ∧
      (∀ x, ∫ ϖ, n x ϖ ∂P = 1) ∧
      Measurable (fun p : E3 × Ω ↦ p.1 +ᵥ p.2) ∧
      IsStationaryField P n ∧
      (∀ y : E3, MeasurePreserving (y +ᵥ ·) P P) ∧
      (∀ r, 0 ≤ φ r) ∧ Antitone φ ∧
      IsSpatialAlphaMixing (fun x ϖ ↦ n x ϖ - 1) P φ ∧
      Integrable (fun x : E3 ↦ Real.sqrt (φ (‖x‖ / 2))) volume ∧
      (∀ r ≥ 0, 0 ≤ Φ r) ∧ AntitoneOn Φ (Set.Ici 0) ∧
      (∀ x, ‖fieldCovariance P n x‖ ≤ Φ ‖x‖) ∧
      (∀ p : ℝ, 0 ≤ p → Integrable (fun x : E3 ↦ Φ ‖x‖ * ‖x‖ ^ p) volume) ∧
      0 < ∫ x, fieldCovariance P n x := by
    obtain ⟨Ω, instM, instAct, P, hProb, n, nMin, nMax, Φ, φ, hnMin, hnMin1, hnMax1, hrange,
      hmean, hact_meas, hstat, hmp, hφ_nn, hφ_anti, hmix, hφ_memLp, hΦ_nn, hΦ_anti, hC_le, hΦ_mom,
      _, _, _, _, _, hcov⟩ := exists_stationary_mixing_medium 3 (by norm_num) 1 zero_lt_one
    have hφ_int : Integrable (fun x : E3 ↦ Real.sqrt (φ (‖x‖ / 2))) volume :=
      memLp_one_iff_integrable.mp (by simpa using hφ_memLp 1 le_rfl)
    exact ⟨Ω, instM, instAct, P, hProb, n, nMin, nMax, Φ, φ,
      hnMin, hnMin1, hnMax1, hrange, hmean, hact_meas, hstat, hmp, hφ_nn, hφ_anti, hmix, hφ_int,
      hΦ_nn, hΦ_anti, hC_le, hΦ_mom, hcov⟩
  have hspot_ex : ∃ R_spot ∈ Ioo (0 : ℝ) (1 / 4),
      IsFocalSpot3D D 1 Bset 1 1 (1 / 2) y0 (D ∩ Metric.ball y0 R_spot) ∧
      IsDualFocalSpot3D D 1 Bset 1 1 (1 / 2) y0 (D ∩ Metric.ball y0 R_spot) := by
    have hy0_sep : ∀ x ∈ probeEmbed '' probeCube 2 1, (1 / 2 : ℝ) ≤ dist y0 x := hD_sep y0 hy0_mem
    have hint_norm : IntegrableOn (fun z ↦ ‖psf3 1 Bset 1 1 z y0‖) D volume :=
      integrableOn_pointSpreadFunction3D_of_bounded 1 1 1 (wMin := 1) (wMax := 2) Subset.rfl
        hD_bdd hD_meas (by norm_num) hD_sep hy0_sep
    have hpsf_y0_pos : 0 < ‖psf3 1 Bset 1 1 y0 y0‖ := by
      let c0 : ℝ := (volume.real (probeCube 2 1) * (12 * Real.pi)⁻¹ ^ 2) ^ 2
      have hc0_pos : 0 < c0 := by
        have hv := volume_real_probeCube_pos (ℓ := 1) zero_lt_one
        positivity
      have hre_ge : c0 ≤ (psf3 1 Bset 1 1 y0 y0).re := by
        have hre_int : (psf3 1 Bset 1 1 y0 y0).re =
            ∫ w in Bset, w ^ 2 * (∫ xr in probeCube 2 1,
              (16 * Real.pi ^ 2 * ‖y0 - probeEmbed xr‖ ^ 2)⁻¹) ^ 2 := by
          rw [pointSpreadFunction3D_apply]
          have hin : ∀ w : ℝ, (∫ xr in probeCube 2 1,
              hg3 (w / 1) y0 (probeEmbed xr) * starRingEnd ℂ (hg3 (w / 1) y0 (probeEmbed xr))) =
              ((∫ xr in probeCube 2 1,
                (16 * Real.pi ^ 2 * ‖y0 - probeEmbed xr‖ ^ 2)⁻¹ : ℝ) : ℂ) := fun w ↦ by
            have heq : (fun xr : E2 ↦ hg3 (w / 1) y0 (probeEmbed xr) *
                starRingEnd ℂ (hg3 (w / 1) y0 (probeEmbed xr))) =
                fun xr ↦ (((16 * Real.pi ^ 2 * ‖y0 - probeEmbed xr‖ ^ 2)⁻¹ : ℝ) : ℂ) := by
              ext xr
              rw [div_one, Complex.mul_conj, Complex.normSq_eq_norm_sq,
                HelmholtzPDE.norm_helmholtzGreen3D]
              push_cast; ring
            rw [heq, complex_integral_ofReal]
          simp_rw [hin]
          have heq2 : (fun w : ℝ ↦ ((w ^ 2 : ℝ) : ℂ) * ((∫ xr in probeCube 2 1,
              (16 * Real.pi ^ 2 * ‖y0 - probeEmbed xr‖ ^ 2)⁻¹ : ℝ) : ℂ) ^ 2) =
              fun w ↦ ((w ^ 2 * (∫ xr in probeCube 2 1,
                (16 * Real.pi ^ 2 * ‖y0 - probeEmbed xr‖ ^ 2)⁻¹) ^ 2 : ℝ) : ℂ) := by
            ext w; push_cast; ring
          rw [heq2, complex_integral_ofReal, Complex.ofReal_re]
        rw [hre_int]
        have hJ_ge : volume.real (probeCube 2 1) * (12 * Real.pi)⁻¹ ^ 2 ≤
            ∫ xr in probeCube 2 1, (16 * Real.pi ^ 2 * ‖y0 - probeEmbed xr‖ ^ 2)⁻¹ := by
          rw [← smul_eq_mul, ← setIntegral_const]
          refine setIntegral_mono_on (integrableOn_const (measure_probeCube2_lt_top 1).ne)
            ?_ (measurableSet_probeCube2 1) fun xr hxr ↦ ?_
          · refine IntegrableOn.of_bound (measure_probeCube2_lt_top 1)
              (Continuous.aestronglyMeasurable ?_) ((16 * Real.pi ^ 2 * (1 / 2) ^ 2)⁻¹)
              (ae_of_all _ fun xr ↦ ?_)
            · refine Continuous.inv₀ (continuous_const.mul
                ((continuous_const.sub (isometry_probeEmbed 2).continuous).norm.pow 2))
                fun xr ↦ ?_
              have hax : (1 / 2 : ℝ) ≤ ‖y0 - probeEmbed xr‖ := by
                have h1 : (1 / 2 : ℝ) ≤ axialCoord (y0 - probeEmbed xr) := by
                  simp [y0, axialCoord_sub, probeEmbed_apply, axialCoord_fromTransverseAxial]
                  norm_num
                exact h1.trans ((le_abs_self _).trans (abs_axialCoord_le_norm _))
              positivity
            have hax : (1 / 2 : ℝ) ≤ ‖y0 - probeEmbed xr‖ := by
              have h1 : (1 / 2 : ℝ) ≤ axialCoord (y0 - probeEmbed xr) := by
                simp [y0, axialCoord_sub, probeEmbed_apply, axialCoord_fromTransverseAxial]
                norm_num
              exact h1.trans ((le_abs_self _).trans (abs_axialCoord_le_norm _))
            have hsq : (1 / 2 : ℝ) ^ 2 ≤ ‖y0 - probeEmbed xr‖ ^ 2 :=
              pow_le_pow_left₀ (by norm_num) hax 2
            rw [Real.norm_of_nonneg (by positivity)]
            exact inv_anti₀ (by positivity) (by nlinarith [sq_nonneg Real.pi])
          · have hnorm_le : ‖y0 - probeEmbed xr‖ ≤ 3 := by
              have hy0_norm : ‖y0‖ = 1 := by
                have h1 : ‖y0‖ ^ 2 = 1 := by simp [y0, norm_sq_fromTransverseAxial]
                nlinarith [norm_nonneg y0]
              have hpr_le : ‖probeEmbed xr‖ ≤ 2 := by
                simpa using norm_probeEmbed_le (ℓ := 1) zero_le_one hxr
              calc ‖y0 - probeEmbed xr‖ ≤ ‖y0‖ + ‖probeEmbed xr‖ := norm_sub_le _ _
                _ ≤ 1 + 2 := by linarith
                _ = 3 := by norm_num
            have hden_le : 16 * Real.pi ^ 2 * ‖y0 - probeEmbed xr‖ ^ 2 ≤ (12 * Real.pi) ^ 2 := by
              have hsq : ‖y0 - probeEmbed xr‖ ^ 2 ≤ 9 := by
                nlinarith [norm_nonneg (y0 - probeEmbed xr)]
              nlinarith [sq_nonneg Real.pi]
            have hden_pos : 0 < 16 * Real.pi ^ 2 * ‖y0 - probeEmbed xr‖ ^ 2 := by
              have hax : (1 / 2 : ℝ) ≤ ‖y0 - probeEmbed xr‖ := by
                have h1 : (1 / 2 : ℝ) ≤ axialCoord (y0 - probeEmbed xr) := by
                  simp [y0, axialCoord_sub, probeEmbed_apply, axialCoord_fromTransverseAxial]
                  norm_num
                exact h1.trans ((le_abs_self _).trans (abs_axialCoord_le_norm _))
              positivity
            have hinv := inv_anti₀ hden_pos hden_le
            have heq_inv : ((12 * Real.pi) ^ 2)⁻¹ = (12 * Real.pi)⁻¹ ^ 2 := (inv_pow _ 2).symm
            linarith
        have hJ_sq : c0 ≤ (∫ xr in probeCube 2 1,
            (16 * Real.pi ^ 2 * ‖y0 - probeEmbed xr‖ ^ 2)⁻¹) ^ 2 := by
          dsimp only [c0]
          exact pow_le_pow_left₀ (by positivity) hJ_ge 2
        have hint_w : IntegrableOn (fun w : ℝ ↦ w ^ 2 * (∫ xr in probeCube 2 1,
            (16 * Real.pi ^ 2 * ‖y0 - probeEmbed xr‖ ^ 2)⁻¹) ^ 2) Bset :=
          (integrableOn_Icc_sq 1 2).mul_const _
        have hBvol : volume.real Bset = 1 := by
          rw [Measure.real, show Bset = Icc 1 2 from rfl, Real.volume_Icc,
            ENNReal.toReal_ofReal (by norm_num)]
          norm_num
        calc c0 = c0 * volume.real Bset := by rw [hBvol, mul_one]
          _ = ∫ _ in Bset, c0 := by rw [setIntegral_const, smul_eq_mul, mul_comm]
          _ ≤ ∫ w in Bset, w ^ 2 * (∫ xr in probeCube 2 1,
              (16 * Real.pi ^ 2 * ‖y0 - probeEmbed xr‖ ^ 2)⁻¹) ^ 2 := by
            refine setIntegral_mono_on (integrableOn_const (by
              rw [show Bset = Icc 1 2 from rfl, Real.volume_Icc]; exact ENNReal.ofReal_lt_top.ne))
              hint_w measurableSet_Icc fun w hw ↦ ?_
            have hw1 : (1 : ℝ) ≤ w ^ 2 := by nlinarith [hw.1]
            nlinarith
      exact hc0_pos.trans_le (hre_ge.trans (Complex.re_le_norm _))
    have hint_pos : 0 < ∫ z in D, ‖psf3 1 Bset 1 1 z y0‖ := by
      have hcont : ContinuousOn (fun z : E3 ↦ ‖psf3 1 Bset 1 1 z y0‖) D :=
        ((continuousOn_pointSpreadFunction3D 1 1 1 (wMin := 1) (wMax := 2) Subset.rfl
          (by norm_num) hD_sep (fun _ (hy : _ ∈ ({y0} : Set E3)) ↦ hy ▸ hy0_sep)).comp
          (continuous_id.prodMk continuous_const).continuousOn fun _ hz ↦ ⟨hz, rfl⟩).norm
      have hnhds : ∀ᶠ z in 𝓝[D] y0, ‖psf3 1 Bset 1 1 y0 y0‖ / 2 < ‖psf3 1 Bset 1 1 z y0‖ :=
        (hcont y0 hy0_mem).eventually (lt_mem_nhds (half_lt_self hpsf_y0_pos))
      rw [nhdsWithin_eq_nhds.mpr (hD_open.mem_nhds hy0_mem)] at hnhds
      obtain ⟨r, hr_pos, hr_ball⟩ := Metric.eventually_nhds_iff_ball.mp hnhds
      let r' := min r (1 / 4)
      have hr'_pos : 0 < r' := lt_min hr_pos (by norm_num)
      have hball_sub : Metric.ball y0 r' ⊆ D := fun z hz ↦
        Metric.mem_ball.mpr ((Metric.mem_ball.mp hz).trans_le (min_le_right _ _))
      have hball_pos : 0 < volume.real (Metric.ball y0 r') := by
        rw [Measure.real]
        exact ENNReal.toReal_pos (isOpen_ball.measure_pos _ (nonempty_ball.mpr hr'_pos)).ne'
          isBounded_ball.measure_lt_top.ne
      have hmono1 : (‖psf3 1 Bset 1 1 y0 y0‖ / 2) * volume.real (Metric.ball y0 r') ≤
          ∫ z in Metric.ball y0 r', ‖psf3 1 Bset 1 1 z y0‖ := by
        rw [mul_comm, ← smul_eq_mul, ← setIntegral_const]
        refine setIntegral_mono_on (integrableOn_const isBounded_ball.measure_lt_top.ne)
          (hint_norm.mono_set hball_sub) measurableSet_ball fun z hz ↦ ?_
        exact (hr_ball z
          (Metric.mem_ball.mpr ((Metric.mem_ball.mp hz).trans_le (min_le_left _ _)))).le
      have hmono2 : ∫ z in Metric.ball y0 r', ‖psf3 1 Bset 1 1 z y0‖ ≤
          ∫ z in D, ‖psf3 1 Bset 1 1 z y0‖ :=
        setIntegral_mono_set hint_norm (ae_of_all _ fun _ ↦ norm_nonneg _)
          (Eventually.of_forall hball_sub)
      linarith [mul_pos (half_pos hpsf_y0_pos) hball_pos]
    let g : E3 → ℝ := fun z ↦ ‖psf3 1 Bset 1 1 z y0‖
    have hg_nn : ∀ z, 0 ≤ g z := fun _ ↦ norm_nonneg _
    have htend_ind : Tendsto
        (fun R : ℝ ↦ ∫ z in D, (Metric.ball y0 R)ᶜ.indicator g z ∂volume)
        (𝓝[<] (1 / 4 : ℝ)) (𝓝 0) := by
      rw [← show (∫ _ in D, (0 : ℝ)) = 0 by simp]
      refine tendsto_integral_filter_of_dominated_convergence
        (F := fun R ↦ (Metric.ball y0 R)ᶜ.indicator g) (f := 0) (bound := g)
        (Eventually.of_forall fun _ ↦
          hint_norm.aestronglyMeasurable.indicator isOpen_ball.measurableSet.compl)
        (Eventually.of_forall fun _ ↦ ae_of_all _ fun z ↦
          (norm_indicator_le_norm_self _ _).trans_eq (Real.norm_of_nonneg (hg_nn z)))
        hint_norm ?_
      filter_upwards [ae_restrict_mem hD_meas] with z hz
      have hmem_nhds : ∀ᶠ R in 𝓝[<] (1 / 4 : ℝ), dist z y0 < R :=
        nhdsWithin_le_nhds (Ioi_mem_nhds (mem_ball.mp hz))
      refine tendsto_const_nhds.congr' (hmem_nhds.mono fun R hR ↦ ?_)
      exact (indicator_of_notMem (not_not.mpr (mem_ball.mpr hR)) g).symm
    have htend_tail : Tendsto
        (fun R : ℝ ↦ ∫ z in D \ closure (D ∩ Metric.ball y0 R), g z)
        (𝓝[<] (1 / 4 : ℝ)) (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_ind
        (Eventually.of_forall fun _ ↦ setIntegral_nonneg_of_ae (ae_of_all _ hg_nn))
        (Eventually.of_forall fun R ↦ ?_)
      rw [setIntegral_indicator isOpen_ball.measurableSet.compl]
      exact setIntegral_mono_set (hint_norm.mono_set inter_subset_left) (ae_of_all _ hg_nn)
        (Eventually.of_forall fun _ ⟨hzD, hznot⟩ ↦ ⟨hzD, fun hb ↦ hznot (subset_closure ⟨hzD, hb⟩)⟩)
    obtain ⟨R_spot, hlt, hR_mem⟩ :=
      ((htend_tail.eventually (gt_mem_nhds (mul_pos (by norm_num : (0 : ℝ) < 1 / 2) hint_pos))).and
        (Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1 / 4))).exists
    have hspot : IsFocalSpot3D D 1 Bset 1 1 (1 / 2) y0 (D ∩ Metric.ball y0 R_spot) :=
      isFocalSpot3D_iff.mpr ⟨inter_subset_left, hlt⟩
    exact ⟨R_spot, hR_mem, hspot, isFocalSpot3D_iff_isDualFocalSpot3D_self.mp hspot⟩
  exact ⟨hD_ne, hD_open, hD_meas, hD_bdd, hD_ax, hD_sep, hPM, hspot_ex,
    isHelmholtzScatteringSolution3D_nonconst⟩

/-! ### 2. Exact Refutation of `prop:amplitude` and Repaired Normalized Confocal Trace -/

/-- Speed-normalized 3D confocal trace
$\widetilde{\mathcal{F}}_{y_0}(c) = (c / c^\star)^2 \mathcal{F}_{y_0}(c)$ canceling the
geometric $(c^\star / c)^2$ amplitude bias in `confocalTrace3D`. -/
def normalizedConfocalTrace3D (ℓ : ℝ) (Bset : Set ℝ) (cStar : ℝ)
    (y0 : EuclideanSpace ℝ (Fin 3)) (c : ℝ) : ℂ :=
  ((c / cStar) ^ 2 : ℂ) * confocalTrace3D ℓ Bset cStar y0 c

/-- Unfolding identity for `normalizedConfocalTrace3D`. -/
theorem normalizedConfocalTrace3D_def (ℓ : ℝ) (Bset : Set ℝ) (cStar : ℝ)
    (y0 : EuclideanSpace ℝ (Fin 3)) :
    normalizedConfocalTrace3D ℓ Bset cStar y0 =
      fun c : ℝ ↦ ((c / cStar) ^ 2 : ℂ) * confocalTrace3D ℓ Bset cStar y0 c := by
  ext c; rw [normalizedConfocalTrace3D]

/-- Pointwise unfolding identity for `normalizedConfocalTrace3D`. -/
@[simp, grind =] theorem normalizedConfocalTrace3D_apply (ℓ : ℝ) (Bset : Set ℝ) (cStar : ℝ)
    (y0 : EuclideanSpace ℝ (Fin 3)) (c : ℝ) :
    normalizedConfocalTrace3D ℓ Bset cStar y0 c =
      ((c / cStar) ^ 2 : ℂ) * confocalTrace3D ℓ Bset cStar y0 c := by
  rw [normalizedConfocalTrace3D]

private lemma axial_probe_dist_ge {y : E3} {ℓ m : ℝ} (hy : m ≤ axialCoord y)
    {x : E3} (hx : x ∈ probeEmbed '' probeCube 2 ℓ) : m ≤ dist y x := by
  rcases hx with ⟨u, _, rfl⟩
  have h1 : m ≤ axialCoord (y - probeEmbed u) := by
    rw [axialCoord_sub, probeEmbed_apply, axialCoord_fromTransverseAxial, sub_zero]; exact hy
  exact h1.trans
    ((le_abs_self _).trans ((abs_axialCoord_le_norm _).trans_eq (dist_eq_norm _ _).symm))

private lemma paraxialConfocalTrace3D_onAxis_eq {η ℓ0 cStar c y0Par : ℝ}
    (hcStar : cStar ≠ 0) (hc : c ≠ 0) (B0set : Set ℝ) :
    let y0 : E3 := fromTransverseAxial (0 : E2) y0Par
    paraxialConfocalTrace3D η ℓ0 B0set cStar y0 c =
      ((η⁻¹ : ℝ) : ℂ) * paraxialConfocalTrace3D 1 ℓ0 B0set cStar y0 c := by
  intro y0
  rw [paraxialConfocalTrace3D_apply, paraxialConfocalTrace3D_apply, paraxialPSF3D_apply,
    paraxialPSF3D_apply, paraxialMapInv_paraxialMap hc hcStar]
  simp only [sub_self, mul_zero, Complex.ofReal_zero, Complex.exp_zero, mul_one, inv_one, one_mul,
    rescaledTransverse_apply, y0, transverseProj_fromTransverseAxial, smul_zero, norm_zero,
    zero_pow two_ne_zero, zero_div]
  rw [← mul_assoc]; congr 1; push_cast; ring

private lemma confocalTrace3D_sub_paraxial_le {c cStar ℓ0 wMin wMax y0Par : ℝ}
    {B0set : Set ℝ} (hc : 0 < c) (hcStar : 0 < cStar) (hℓ0 : 0 < ℓ0)
    (hwMin : 0 < wMin) (hw : wMin ≤ wMax) (hB0 : B0set ⊆ Icc wMin wMax) (hy0Par : 0 < y0Par) :
    let y0 : E3 := fromTransverseAxial (0 : E2) y0Par
    ∃ C η0 : ℝ, 0 ≤ C ∧ 0 < η0 ∧ ∀ η ∈ Ioo 0 η0,
      ‖confocalTrace3D (Real.sqrt η * ℓ0) ((fun w ↦ w / η) '' B0set) cStar y0 c -
        paraxialConfocalTrace3D η ℓ0 B0set cStar y0 c‖ ≤ C := by
  intro y0
  obtain ⟨C, η0, hC, hη0, hbd⟩ := lem_psf_paraxial (yMin := y0Par) (yMax := y0Par)
    (zMin := (c / cStar) * y0Par) (zMax := (c / cStar) * y0Par) (R := 0)
    hc hcStar hℓ0 hwMin hw hB0 hy0Par (by positivity) le_rfl
  refine ⟨C, η0, hC, hη0, fun η hη ↦ ?_⟩
  have hy_eq : paraxialPt η 0 y0Par = y0 := by simp [paraxialPt_apply, y0]
  have hz_eq : paraxialPt η 0 ((c / cStar) * y0Par) = paraxialMap c cStar y0 := by
    simp [paraxialPt_apply, y0]
  rw [confocalTrace3D_apply, paraxialConfocalTrace3D_apply, ← hz_eq, ← hy_eq]
  exact hbd η hη 0 0 y0Par ((c / cStar) * y0Par) (by simp) (by simp) ⟨le_rfl, le_rfl⟩
    ⟨le_rfl, le_rfl⟩

private lemma inv_mul_add_lt_inv_mul_sub {A B C η : ℝ} (hη : 0 < η) (hC : 0 ≤ C)
    (hη_lt : η < (B - A) / (2 * C + 1)) : η⁻¹ * A + C < η⁻¹ * B - C := by
  have h1 : η * (2 * C + 1) < B - A := (lt_div_iff₀ (by linarith)).mp hη_lt
  have h2 : 2 * C < (B - A) / η := (lt_div_iff₀ hη).mpr (by nlinarith)
  rw [div_eq_inv_mul] at h2; linarith

/-- For an on-axis point $y_0 = (0, y_0^\parallel)$ and any $c > 0$ with $c \ne c^\star$, the
speed-normalized 3D confocal trace `normalizedConfocalTrace3D` attains a strict global maximum at
$c = c^\star$ for all sufficiently small $\eta > 0$. -/
theorem norm_normalizedConfocalTrace3D_lt_self {cStar c ℓ0 wMin wMax y0Par : ℝ}
    {B0set : Set ℝ} (hcStar : 0 < cStar) (hc : 0 < c) (hne : c ≠ cStar) (hℓ0 : 0 < ℓ0)
    (hwMin : 0 < wMin) (hw : wMin ≤ wMax) (hB0 : B0set ⊆ Icc wMin wMax)
    (hB0_pos : 0 < ∫ w in B0set, w ^ 2) (hy0Par : 0 < y0Par) :
    let y0 : EuclideanSpace ℝ (Fin 3) := fromTransverseAxial (0 : EuclideanSpace ℝ (Fin 2)) y0Par
    ∃ η0 > 0, ∀ η ∈ Ioo 0 η0,
      ‖normalizedConfocalTrace3D (Real.sqrt η * ℓ0) ((fun w ↦ w / η) '' B0set) cStar y0 c‖ <
        ‖normalizedConfocalTrace3D (Real.sqrt η * ℓ0) ((fun w ↦ w / η) '' B0set) cStar y0
          cStar‖ := by
  intro y0
  have hy0_ne : y0 ≠ 0 := fun h ↦ by
    have h1 := congrArg axialCoord h; simp only [y0, axialCoord_fromTransverseAxial,
      axialCoord_zero] at h1; linarith
  have hpar_lt := norm_normalizedParaxialTrace_lt_self (η := 1) one_pos hℓ0 hcStar hc hne hy0_ne
    (fun _ hw' ↦ lt_of_lt_of_le hwMin (hB0 hw').1) hB0_pos
  set Ac := ‖normalizedParaxialTrace 1 ℓ0 B0set cStar y0 c‖
  set Astar := ‖normalizedParaxialTrace 1 ℓ0 B0set cStar y0 cStar‖
  obtain ⟨C1, η1, _, hη1, hb1⟩ := confocalTrace3D_sub_paraxial_le hc hcStar hℓ0 hwMin hw hB0 hy0Par
  obtain ⟨C2, η2, hC2, hη2, hb2⟩ :=
    confocalTrace3D_sub_paraxial_le hcStar hcStar hℓ0 hwMin hw hB0 hy0Par
  let C : ℝ := max ((c / cStar) ^ 2 * C1) C2
  have hC_nn : 0 ≤ C := le_max_of_le_right hC2
  let η0 : ℝ := min (min η1 η2) ((Astar - Ac) / (2 * C + 1))
  refine ⟨η0, lt_min (lt_min hη1 hη2) (div_pos (sub_pos.mpr hpar_lt) (by linarith)), fun η hη ↦ ?_⟩
  have hη_lt1 : η < η1 := hη.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hη_lt2 : η < η2 := hη.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hη_lt3 : η < (Astar - Ac) / (2 * C + 1) := hη.2.trans_le (min_le_right _ _)
  have hpar_eq : ∀ {c' : ℝ}, c' ≠ 0 → ‖normalizedParaxialTrace η ℓ0 B0set cStar y0 c'‖ =
      η⁻¹ * ‖normalizedParaxialTrace 1 ℓ0 B0set cStar y0 c'‖ := fun {c'} hc' ↦ by
    rw [normalizedParaxialTrace_apply, paraxialConfocalTrace3D_onAxis_eq hcStar.ne' hc' B0set,
      mul_left_comm, ← normalizedParaxialTrace_apply, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr hη.1.le)]
  have hnorm_c : ‖normalizedConfocalTrace3D (Real.sqrt η * ℓ0)
      ((fun w ↦ w / η) '' B0set) cStar y0 c‖ ≤ η⁻¹ * Ac + C := by
    have hdiff : ‖normalizedConfocalTrace3D (Real.sqrt η * ℓ0) ((fun w ↦ w / η) '' B0set)
        cStar y0 c - normalizedParaxialTrace η ℓ0 B0set cStar y0 c‖ ≤ C := by
      rw [normalizedConfocalTrace3D_apply, normalizedParaxialTrace_apply, ← mul_sub, norm_mul,
        norm_pow, norm_div, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg hc.le, Real.norm_of_nonneg hcStar.le]
      exact (mul_le_mul_of_nonneg_left (hb1 η ⟨hη.1, hη_lt1⟩) (sq_nonneg _)).trans
        (le_max_left _ _)
    calc _ = ‖normalizedParaxialTrace η ℓ0 B0set cStar y0 c +
            (normalizedConfocalTrace3D (Real.sqrt η * ℓ0) ((fun w ↦ w / η) '' B0set) cStar y0 c -
              normalizedParaxialTrace η ℓ0 B0set cStar y0 c)‖ := by abel_nf
      _ ≤ _ := (norm_add_le _ _).trans (by rw [hpar_eq hc.ne']; linarith)
  have hnorm_star : η⁻¹ * Astar - C ≤ ‖normalizedConfocalTrace3D (Real.sqrt η * ℓ0)
      ((fun w ↦ w / η) '' B0set) cStar y0 cStar‖ := by
    have hdiff : ‖normalizedParaxialTrace η ℓ0 B0set cStar y0 cStar -
        normalizedConfocalTrace3D (Real.sqrt η * ℓ0) ((fun w ↦ w / η) '' B0set)
          cStar y0 cStar‖ ≤ C := by
      rw [norm_sub_rev, normalizedConfocalTrace3D_apply, normalizedParaxialTrace_apply,
        div_self (Complex.ofReal_ne_zero.mpr hcStar.ne'), one_pow, one_mul, one_mul]
      exact (hb2 η ⟨hη.1, hη_lt2⟩).trans (le_max_right _ _)
    have htri := norm_sub_norm_le (normalizedParaxialTrace η ℓ0 B0set cStar y0 cStar)
      (normalizedConfocalTrace3D (Real.sqrt η * ℓ0) ((fun w ↦ w / η) '' B0set) cStar y0 cStar)
    rw [hpar_eq hcStar.ne'] at htri; linarith
  linarith [inv_mul_add_lt_inv_mul_sub hη.1 hC_nn hη_lt3]

/-- Exact refutation of the literal unnormalized `prop:amplitude` claim
(`article_amsart.tex:806--810`) for the true 3D `confocalTrace3D`, holding for all sufficiently
small $\eta \in (0, \eta_0)$ in the §2.5 asymptotic regime $c^\star / \omega_{\min} < \ell <
\mathrm{diam}(D)$ and under all standing geometric hypotheses on $D$ and $y_0$. -/
theorem not_prop_amplitude_exact {cStar ℓ0 wMin wMax y0Par : ℝ} {B0set : Set ℝ}
    (hcStar : 0 < cStar) (hℓ0 : 0 < ℓ0) (hwMin : 0 < wMin) (hw : wMin ≤ wMax)
    (hB0 : B0set ⊆ Icc wMin wMax) (hB0_pos : 0 < ∫ w in B0set, w ^ 2) (hy0Par : 0 < y0Par) :
    let y0 : EuclideanSpace ℝ (Fin 3) := fromTransverseAxial (0 : EuclideanSpace ℝ (Fin 2)) y0Par
    let D : Set (EuclideanSpace ℝ (Fin 3)) := Metric.ball y0 (y0Par / 4)
    ∃ c ∈ Ioo 0 cStar, ∃ η0 > 0, ∀ η ∈ Ioo 0 η0,
      η < 1 ∧
      cStar / (wMin / η) < Real.sqrt η * ℓ0 ∧
      Real.sqrt η * ℓ0 < Metric.diam D ∧
      y0 ∈ D ∧ D.Nonempty ∧ IsOpen D ∧ MeasurableSet D ∧ Bornology.IsBounded D ∧
      (∀ y ∈ D, y0Par / 2 ≤ axialCoord y) ∧
      (∀ y ∈ D, ∀ x ∈ probeEmbed '' probeCube 2 (Real.sqrt η * ℓ0), y0Par / 2 ≤ dist y x) ∧
      ‖confocalTrace3D (Real.sqrt η * ℓ0) ((fun w ↦ w / η) '' B0set) cStar y0 cStar‖ <
        ‖confocalTrace3D (Real.sqrt η * ℓ0) ((fun w ↦ w / η) '' B0set) cStar y0 c‖ := by
  intro y0 D
  have hy0_ne : y0 ≠ 0 := fun h ↦ by
    have h1 := congrArg axialCoord h; simp only [y0, axialCoord_fromTransverseAxial,
      axialCoord_zero] at h1; linarith
  obtain ⟨c, hc_mem, hpar_lt⟩ := exists_lt_norm_paraxialConfocalTrace3D (η := 1) one_pos hℓ0
    hcStar hy0_ne hwMin hw hB0 hB0_pos
  set Astar := ‖paraxialConfocalTrace3D 1 ℓ0 B0set cStar y0 cStar‖
  set Ac := ‖paraxialConfocalTrace3D 1 ℓ0 B0set cStar y0 c‖
  obtain ⟨C1, η1, hC1, hη1, hb1⟩ :=
    confocalTrace3D_sub_paraxial_le hcStar hcStar hℓ0 hwMin hw hB0 hy0Par
  obtain ⟨C2, η2, _, hη2, hb2⟩ :=
    confocalTrace3D_sub_paraxial_le hc_mem.1 hcStar hℓ0 hwMin hw hB0 hy0Par
  let C : ℝ := max C1 C2; have hC_nn : 0 ≤ C := le_max_of_le_left hC1
  let B := min (min η1 η2) ((Ac - Astar) / (2 * C + 1))
  have hB_pos : 0 < B := lt_min (lt_min hη1 hη2) (div_pos (sub_pos.mpr hpar_lt) (by linarith))
  let η0 : ℝ := min B (min 1 (min ((ℓ0 * wMin / cStar) ^ 2) ((y0Par / (4 * ℓ0)) ^ 2)))
  have hη0_pos : 0 < η0 := lt_min hB_pos (lt_min one_pos (lt_min (by positivity) (by positivity)))
  have hy0_mem : y0 ∈ D := Metric.mem_ball_self (by positivity)
  have hdiam_ge : y0Par / 4 ≤ Metric.diam D := by
    let v : E3 := fromTransverseAxial (0 : E2) (y0Par / 8)
    have hv_norm : ‖v‖ = y0Par / 8 :=
      (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp (by simp [v, norm_sq_fromTransverseAxial])
    have hp1 : y0 + v ∈ D := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, hv_norm]; linarith
    have hp2 : y0 - v ∈ D := by
      rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, hv_norm]; linarith
    have hdist : dist (y0 + v) (y0 - v) = y0Par / 4 := by
      rw [dist_eq_norm, show y0 + v - (y0 - v) = (2 : ℝ) • v by module, norm_smul,
        Real.norm_of_nonneg (by norm_num), hv_norm]; ring
    exact hdist ▸ Metric.dist_le_diam_of_mem isBounded_ball hp1 hp2
  have hD_ax : ∀ y ∈ D, y0Par / 2 ≤ axialCoord y := fun y hy ↦ by
    have h1 : |axialCoord y - y0Par| ≤ ‖y - y0‖ := by
      simpa [y0, axialCoord_sub, axialCoord_fromTransverseAxial] using abs_axialCoord_le_norm (y -
        y0)
    linarith [(abs_le.mp (h1.trans (mem_ball_iff_norm.mp hy).le)).1]
  refine ⟨c, hc_mem, η0, hη0_pos, fun η hη ↦ ?_⟩
  have hη_pos : 0 < η := hη.1
  have hη_ltB : η < B := hη.2.trans_le (min_le_left _ _)
  have hη_lt1 : η < η1 := hη_ltB.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hη_lt2 : η < η2 := hη_ltB.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hη_lt3 : η < (Ac - Astar) / (2 * C + 1) := hη_ltB.trans_le (min_le_right _ _)
  have hη_one : η < 1 :=
    hη.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hη_wl : η < (ℓ0 * wMin / cStar) ^ 2 :=
    hη.2.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hη_dm : η < (y0Par / (4 * ℓ0)) ^ 2 :=
    hη.2.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hwl_lt : cStar / (wMin / η) < Real.sqrt η * ℓ0 := by
    have hsq : Real.sqrt η < ℓ0 * wMin / cStar := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ ℓ0 * wMin / cStar)]
      exact Real.sqrt_lt_sqrt hη_pos.le hη_wl
    have h1 : Real.sqrt η * cStar < ℓ0 * wMin := (lt_div_iff₀ hcStar).mp hsq
    have h2 : η * cStar < Real.sqrt η * ℓ0 * wMin := by
      have hsq_eq : Real.sqrt η * Real.sqrt η = η := Real.mul_self_sqrt hη_pos.le
      nlinarith [Real.sqrt_pos.mpr hη_pos]
    rw [div_div_eq_mul_div, div_lt_iff₀ hwMin]; linarith
  have hdm_lt : Real.sqrt η * ℓ0 < Metric.diam D := by
    have hsq : Real.sqrt η < y0Par / (4 * ℓ0) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ y0Par / (4 * ℓ0))]
      exact Real.sqrt_lt_sqrt hη_pos.le hη_dm
    have h1 : Real.sqrt η * ℓ0 < y0Par / 4 := by
      have := (lt_div_iff₀ (by positivity : 0 < 4 * ℓ0)).mp hsq; linarith
    exact h1.trans_le hdiam_ge
  have hpar_eq : ∀ {c' : ℝ}, c' ≠ 0 → ‖paraxialConfocalTrace3D η ℓ0 B0set cStar y0 c'‖ =
      η⁻¹ * ‖paraxialConfocalTrace3D 1 ℓ0 B0set cStar y0 c'‖ := fun {c'} hc' ↦ by
    rw [paraxialConfocalTrace3D_onAxis_eq hcStar.ne' hc' B0set, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr hη_pos.le)]
  have hnorm_star : ‖confocalTrace3D (Real.sqrt η * ℓ0)
      ((fun w ↦ w / η) '' B0set) cStar y0 cStar‖ ≤ η⁻¹ * Astar + C :=
    (show ‖confocalTrace3D (Real.sqrt η * ℓ0) ((fun w ↦ w / η) '' B0set) cStar y0 cStar‖ =
        ‖paraxialConfocalTrace3D η ℓ0 B0set cStar y0 cStar +
          (confocalTrace3D (Real.sqrt η * ℓ0) ((fun w ↦ w / η) '' B0set) cStar y0 cStar -
            paraxialConfocalTrace3D η ℓ0 B0set cStar y0 cStar)‖ by abel_nf) ▸
      (norm_add_le _ _).trans (by
        rw [hpar_eq hcStar.ne']; linarith [hb1 η ⟨hη_pos, hη_lt1⟩, le_max_left C1 C2])
  have hnorm_c : η⁻¹ * Ac - C ≤ ‖confocalTrace3D (Real.sqrt η * ℓ0)
      ((fun w ↦ w / η) '' B0set) cStar y0 c‖ := by
    have hdiff : ‖paraxialConfocalTrace3D η ℓ0 B0set cStar y0 c -
        confocalTrace3D (Real.sqrt η * ℓ0) ((fun w ↦ w / η) '' B0set) cStar y0 c‖ ≤ C := by
      rw [norm_sub_rev]; exact (hb2 η ⟨hη_pos, hη_lt2⟩).trans (le_max_right _ _)
    have htri := norm_sub_norm_le (paraxialConfocalTrace3D η ℓ0 B0set cStar y0 c)
      (confocalTrace3D (Real.sqrt η * ℓ0) ((fun w ↦ w / η) '' B0set) cStar y0 c)
    rw [hpar_eq hc_mem.1.ne'] at htri; linarith
  refine ⟨hη_one, hwl_lt, hdm_lt, hy0_mem, ⟨y0, hy0_mem⟩, Metric.isOpen_ball, measurableSet_ball,
    Metric.isBounded_ball, hD_ax, fun y hy _ hx ↦ axial_probe_dist_ge (hD_ax y hy) hx, ?_⟩
  linarith [inv_mul_add_lt_inv_mul_sub hη_pos hC_nn hη_lt3]

/-! ### 3. Counterexamples for Literal Un-repaired `cor:DLF` -/

private lemma fresnelAperture_zero_zero : fresnelAperture (0 : E2) 0 = 4 := by
  rw [fresnelAperture_apply]
  have heq : (fun u : E2 ↦ cexp (-cI * ((⟪u, (0 : E2)⟫_ℝ : ℝ) : ℂ) +
      cI * ((‖u‖ ^ 2 / 2 * (0 : ℝ) : ℝ) : ℂ))) = fun _ ↦ (1 : ℂ) := by
    ext u; simp
  rw [heq, setIntegral_const, Complex.real_smul, mul_one]
  have hvol : volume.real (unitCubeTransverse 2) = 4 := by
    have h : unitCubeTransverse 2 = (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm ⁻¹'
        Icc (fun _ : Fin 2 ↦ (-1 : ℝ)) (fun _ : Fin 2 ↦ (1 : ℝ)) := by
      ext u
      simp only [unitCubeTransverse_def, mem_preimage, mem_Icc, Pi.le_def]
      exact forall_and
    rw [Measure.real, h,
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).measure_preimage
        isClosed_Icc.nullMeasurableSet, Real.volume_Icc_pi]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    norm_num
  rw [hvol]; norm_num

/-- Counterexample showing that omitting the linear transverse cross-term phase
$\exp(i \frac{2\omega}{y_0^\parallel c^\star}\langle y_0^\perp, \Delta z^\perp \rangle)$ in
literal `eq:PSFDelta` (`article_amsart.tex:662`) causes the approximation error to diverge as
$\Theta(\eta^{-1}) \to \infty$ when $\langle y_0^\perp, \Delta z^\perp \rangle \ne 0$. -/
theorem not_cor_dlf_unrepaired :
    let y0Perp : E2 := WithLp.toLp 2 ![64, 0]
    let ΔzPerp : E2 := WithLp.toLp 2 ![1 / 64, 0]
    let B0set : Set ℝ := Icc (Real.pi / 2 - 1 / 8) (Real.pi / 2 + 1 / 8)
    ⟪y0Perp, ΔzPerp⟫_ℝ = 1 ∧
      ∀ M : ℝ, ∃ η0 > 0, ∀ η ∈ Ioo 0 η0,
        let y := paraxialPt η y0Perp 1
        let z := paraxialMap 1 1 y + focalShift η ΔzPerp 0
        M < ‖pointSpreadFunction3D (Real.sqrt η * 1) ((fun w ↦ w / η) '' B0set) 1 1 z y -
          (((η⁻¹ * (1 / 1) ^ 2 * 1 ^ 4 / (16 * Real.pi ^ 2 * 1 ^ 2) ^ 2 : ℝ)) : ℂ) *
            ∫ w in B0set, ((w ^ 2 : ℝ) : ℂ) *
              cexp (cI * ((w / (1 * 1) * ((1 / 1) ^ 2 - 1) * ‖y0Perp‖ ^ 2 : ℝ) : ℂ)) *
              cexp (cI * ((2 * w / 1 * 0 : ℝ) : ℂ)) *
              cexp (cI * ((w / (1 * 1) * (1 / 1) ^ 2 * ‖ΔzPerp‖ ^ 2 : ℝ) : ℂ)) *
              fresnelAperture
                ((w * 1 / (1 * 1) * (1 / 1) ^ 2) • ΔzPerp)
                (w * 1 ^ 2 / (1 * 1) * ((1 / 1) ^ 2 - 1)) ^ 2‖ := by
  intro y0Perp ΔzPerp B0set
  have hinner : ⟪y0Perp, ΔzPerp⟫_ℝ = 1 := by
    simp [y0Perp, ΔzPerp, EuclideanSpace.inner_eq_star_dotProduct]
  have hΔz_sq : ‖ΔzPerp‖ ^ 2 = 1 / 4096 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp [ΔzPerp]; norm_num
  have hΔz_norm : ‖ΔzPerp‖ = 1 / 64 :=
    (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp (by rw [hΔz_sq]; norm_num)
  have hB0_sub : B0set ⊆ Icc (1 : ℝ) 2 := fun w hw ↦ by
    have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hpi4 : Real.pi < 3.15 := Real.pi_lt_d2
    exact ⟨by linarith [hw.1], by linarith [hw.2]⟩
  obtain ⟨C, η1, hC, hη1, hsharp⟩ := cor_dlf_sharp (c := 1) (cStar := 1) (ℓ0 := 1) (wMin := 1)
    (wMax := 2) (y0Par := 1) (ΔzPar := 0) (y0Perp := y0Perp) (ΔzPerp := ΔzPerp)
    one_pos one_pos one_pos one_pos (by norm_num) hB0_sub one_pos
  let fSharp : ℝ → ℂ := fun w ↦ ((w ^ 2 : ℝ) : ℂ) *
    cexp (cI * ((w * (1 / 4096) : ℝ) : ℂ)) * cexp (cI * ((2 * w : ℝ) : ℂ)) *
    fresnelAperture (w • ΔzPerp) 0 ^ 2
  let fLit : ℝ → ℂ := fun w ↦ ((w ^ 2 : ℝ) : ℂ) *
    cexp (cI * ((w * (1 / 4096) : ℝ) : ℂ)) * fresnelAperture (w • ΔzPerp) 0 ^ 2
  have hcont_fres : Continuous (fun w : ℝ ↦ fresnelAperture (w • ΔzPerp) 0) := by
    refine Metric.continuous_iff.mpr fun w ε hε ↦ ⟨ε / (8 * ‖ΔzPerp‖ + 1), by positivity, ?_⟩
    intro w' hw'
    rw [dist_eq_norm] at hw' ⊢
    have hbd := norm_fresnelAperture_sub_le (w' • ΔzPerp) (w • ΔzPerp) 0 0
    rw [sub_self, abs_zero, add_zero, ← sub_smul, norm_smul, Real.norm_eq_abs] at hbd
    have h1 : |w' - w| * (8 * ‖ΔzPerp‖ + 1) < ε :=
      (lt_div_iff₀ (by positivity : 0 < 8 * ‖ΔzPerp‖ + 1)).mp hw'
    nlinarith [norm_nonneg ΔzPerp, abs_nonneg (w' - w)]
  have hint_sharp : IntegrableOn fSharp B0set volume :=
    (Continuous.integrableOn_Icc (by fun_prop))
  have hint_lit : IntegrableOn fLit B0set volume :=
    (Continuous.integrableOn_Icc (by fun_prop))
  let diffInt : ℂ := ∫ w in B0set, (fSharp w - fLit w)
  have hdiff_ne : 0 < ‖diffInt‖ := by
    have hre_neg : diffInt.re ≤ -(1 : ℝ) * volume.real B0set := by
      have hsub_int : IntegrableOn (fun w ↦ fSharp w - fLit w) B0set volume :=
        hint_sharp.sub hint_lit
      dsimp only [diffInt]
      rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hsub_int]
      have hconst : -(1 : ℝ) * volume.real B0set = ∫ _ in B0set, -(1 : ℝ) := by
        rw [setIntegral_const, smul_eq_mul, mul_comm]
      have hre_le : ∀ w ∈ B0set, (fSharp w - fLit w).re ≤ -(1 : ℝ) := fun w hw ↦ by
        have hw_mem := hB0_sub hw
        let G : ℂ := fresnelAperture (w • ΔzPerp) 0
        have hG_diff : ‖G - 4‖ ≤ 1 / 4 := by
          have h := norm_fresnelAperture_sub_le (w • ΔzPerp) 0 0 0
          rw [fresnelAperture_zero_zero, sub_zero, sub_self, abs_zero, add_zero, norm_smul,
            Real.norm_of_nonneg (by linarith [hw_mem.1]), hΔz_norm] at h
          linarith [hw_mem.2]
        have hG_norm : ‖G‖ ≤ 17 / 4 := by
          have h1 := norm_add_le (G - 4) (4 : ℂ)
          rw [sub_add_cancel, show ‖(4 : ℂ)‖ = 4 by norm_num] at h1; linarith
        have hGsq_diff : ‖G ^ 2 - 16‖ ≤ 3 := by
          have hfac : G ^ 2 - 16 = (G - 4) * (G + 4) := by ring
          rw [hfac, norm_mul]
          have hsum : ‖G + 4‖ ≤ 33 / 4 := by
            exact (norm_add_le G 4).trans (by rw [show ‖(4 : ℂ)‖ = 4 by norm_num]; linarith)
          exact (mul_le_mul hG_diff hsum (norm_nonneg _) (by norm_num)).trans (by norm_num)
        let E : ℂ := cexp (cI * ((w * (1 / 4096) : ℝ) : ℂ)) *
          (cexp (cI * ((2 * w : ℝ) : ℂ)) - 1)
        have hE_norm : ‖E‖ ≤ 2 := by
          dsimp only [E]
          rw [norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul]
          exact (norm_sub_le _ _).trans (by rw [Complex.norm_exp_I_mul_ofReal, norm_one]; norm_num)
        have hE_re : E.re ≤ -(1 / 2 : ℝ) := by
          have h1 : cexp (cI * ((w * (1 / 4096) : ℝ) : ℂ)) * cexp (cI * ((2 * w : ℝ) : ℂ)) =
              cexp (((8193 * w / 4096 : ℝ) : ℂ) * cI) := by
            rw [← Complex.exp_add]; congr 1; push_cast; ring
          have h2 : cexp (cI * ((w * (1 / 4096) : ℝ) : ℂ)) =
              cexp (((w / 4096 : ℝ) : ℂ) * cI) := by congr 1; push_cast; ring
          have heval : E.re = Real.cos (8193 * w / 4096) - Real.cos (w / 4096) := by
            dsimp only [E]; rw [mul_sub, mul_one, h1, h2, Complex.sub_re,
              Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_re]
          rw [heval]
          have hcos1 : (1 / 2 : ℝ) ≤ Real.cos (w / 4096) := by
            have hlt : |w / 4096| ≤ 1 / 4 := abs_le.mpr ⟨by linarith [hw_mem.1],
              by linarith [hw_mem.2]⟩
            have h := Real.one_sub_sq_div_two_le_cos (x := w / 4096)
            have hsq : (w / 4096) ^ 2 ≤ (1 / 4) ^ 2 := by
              rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hlt 2
            linarith
          have hcos2 : Real.cos (8193 * w / 4096) ≤ 0 := by
            have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
            have hpi4 : Real.pi < 3.15 := Real.pi_lt_d2
            exact Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith [hw.1]) (by linarith [hw.2])
          linarith
        have hdecomp : fSharp w - fLit w =
            ((w ^ 2 : ℝ) : ℂ) * (16 * E + E * (G ^ 2 - 16)) := by
          dsimp only [fSharp, fLit, E, G]; ring
        have hre_split : (fSharp w - fLit w).re =
            w ^ 2 * (16 * E.re + (E * (G ^ 2 - 16)).re) := by
          rw [hdecomp, Complex.re_ofReal_mul, Complex.add_re,
            show (16 : ℂ) = ((16 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul]
        have herr : (E * (G ^ 2 - 16)).re ≤ 6 :=
          (Complex.re_le_norm _).trans (by
            rw [norm_mul]; exact (mul_le_mul hE_norm hGsq_diff (norm_nonneg _) (by norm_num)).trans
              (by norm_num))
        have hw2 : (1 : ℝ) ≤ w ^ 2 := by nlinarith [hw_mem.1]
        rw [hre_split]; nlinarith
      have hvol_ne : volume B0set ≠ ⊤ := by
        rw [show B0set = Icc _ _ from rfl, Real.volume_Icc]; exact ENNReal.ofReal_lt_top.ne
      exact (setIntegral_mono_on (Complex.reCLM.integrable_comp hsub_int)
        (integrableOn_const hvol_ne) measurableSet_Icc hre_le).trans_eq hconst.symm
    have hvol : (0 : ℝ) < volume.real B0set := by
      rw [Measure.real, show B0set = Icc _ _ from rfl, Real.volume_Icc,
        ENNReal.toReal_ofReal (by linarith)]; linarith
    have hneg : diffInt.re < 0 := by nlinarith
    exact lt_of_lt_of_le (neg_pos.mpr hneg) (by
      have h := Complex.abs_re_le_norm diffInt
      rw [abs_of_neg hneg] at h; exact h)
  let K : ℝ := (1 / (16 * Real.pi ^ 2) ^ 2) * ‖diffInt‖
  have hK_pos : 0 < K := by positivity
  refine ⟨hinner, fun M ↦ ?_⟩
  let η0 : ℝ := min η1 (K / (max M 0 + C + 1))
  refine ⟨η0, lt_min hη1 (div_pos hK_pos (by positivity)), fun η hη ↦ ?_⟩
  have hη_pos : 0 < η := hη.1
  have hη_lt1 : η < η1 := hη.2.trans_le (min_le_left _ _)
  have hη_lt2 : η < K / (max M 0 + C + 1) := hη.2.trans_le (min_le_right _ _)
  have hbd := hsharp η ⟨hη_pos, hη_lt1⟩
  have hsharp_eq : (∫ w in B0set, ((w ^ 2 : ℝ) : ℂ) *
      cexp (cI * ((w / (1 * 1) * ((1 / 1) ^ 2 - 1) * ‖y0Perp‖ ^ 2 : ℝ) : ℂ)) *
      cexp (cI * ((2 * w / 1 * 0 : ℝ) : ℂ)) *
      cexp (cI * ((w / (1 * 1) * (1 / 1) ^ 2 * ‖ΔzPerp‖ ^ 2 : ℝ) : ℂ)) *
      cexp (cI * ((2 * w / (1 * 1) * ⟪y0Perp, ΔzPerp⟫_ℝ : ℝ) : ℂ)) *
      fresnelAperture ((w * 1 / (1 * 1) * (1 / 1) ^ 2) • ΔzPerp)
        (w * 1 ^ 2 / (1 * 1) * ((1 / 1) ^ 2 - 1)) ^ 2) = ∫ w in B0set, fSharp w := by
    refine setIntegral_congr_fun measurableSet_Icc fun w _ ↦ ?_
    simp [fSharp, hinner, hΔz_sq]
  have hlit_eq : (∫ w in B0set, ((w ^ 2 : ℝ) : ℂ) *
      cexp (cI * ((w / (1 * 1) * ((1 / 1) ^ 2 - 1) * ‖y0Perp‖ ^ 2 : ℝ) : ℂ)) *
      cexp (cI * ((2 * w / 1 * 0 : ℝ) : ℂ)) *
      cexp (cI * ((w / (1 * 1) * (1 / 1) ^ 2 * ‖ΔzPerp‖ ^ 2 : ℝ) : ℂ)) *
      fresnelAperture ((w * 1 / (1 * 1) * (1 / 1) ^ 2) • ΔzPerp)
        (w * 1 ^ 2 / (1 * 1) * ((1 / 1) ^ 2 - 1)) ^ 2) = ∫ w in B0set, fLit w := by
    refine setIntegral_congr_fun measurableSet_Icc fun w _ ↦ ?_
    simp [fLit, hΔz_sq]
  rw [hsharp_eq] at hbd
  rw [hlit_eq]
  let a : ℂ := ((η⁻¹ * (1 / 1) ^ 2 * 1 ^ 4 / (16 * Real.pi ^ 2 * 1 ^ 2) ^ 2 : ℝ) : ℂ)
  have hdiff_norm : ‖a * (∫ w in B0set, fSharp w) - a * (∫ w in B0set, fLit w)‖ = η⁻¹ * K := by
    rw [← mul_sub, ← integral_sub hint_sharp hint_lit, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    dsimp only [a, K, diffInt]; ring
  set P := pointSpreadFunction3D (Real.sqrt η * 1) ((fun w ↦ w / η) '' B0set) 1 1
    (paraxialMap 1 1 (paraxialPt η y0Perp 1) + focalShift η ΔzPerp 0) (paraxialPt η y0Perp 1)
  have hbd' : ‖P - a * (∫ w in B0set, fSharp w)‖ ≤ C := hbd
  have htri : ‖a * (∫ w in B0set, fSharp w) - a * (∫ w in B0set, fLit w)‖ ≤
      ‖P - a * (∫ w in B0set, fLit w)‖ + ‖P - a * (∫ w in B0set, fSharp w)‖ := by
    have heq : a * (∫ w in B0set, fSharp w) - a * (∫ w in B0set, fLit w) =
        (P - a * (∫ w in B0set, fLit w)) - (P - a * (∫ w in B0set, fSharp w)) := by ring
    rw [heq]; exact norm_sub_le _ _
  rw [hdiff_norm] at htri
  have hK_gt : max M 0 + C + 1 < η⁻¹ * K := by
    have h1 := (lt_div_iff₀ (by positivity : 0 < max M 0 + C + 1)).mp hη_lt2
    have h2 : max M 0 + C + 1 < K / η := (lt_div_iff₀ hη_pos).mpr (by linarith)
    rwa [div_eq_inv_mul] at h2
  have hM_le : M ≤ max M 0 := le_max_left M 0
  change M < ‖P - a * (∫ w in B0set, fLit w)‖
  linarith

/-- Counterexample showing that omitting the $2 B_0$ bandwidth prefactor in literal `PSFbroadband`
(`article_amsart.tex:669`) causes the approximation error to diverge as $\Theta(\eta^{-1})$
even at the on-axis focus $y_0^\perp = 0, \Delta z = 0, c = c^\star$. -/
theorem not_cor_dlf_narrowband_unrepaired :
    ∃ B0 ∈ Ioo (0 : ℝ) 2, ∀ M : ℝ, ∃ η0 > 0, ∀ η ∈ Ioo 0 η0,
      let y := paraxialPt η (0 : E2) 1
      let z := paraxialMap 1 1 y + focalShift η (0 : E2) 0
      M < ‖pointSpreadFunction3D (Real.sqrt η * 1)
          ((fun w ↦ w / η) '' bandwidthInterval 2 B0) 1 1 z y -
        (((η⁻¹ * (1 / 1) ^ 2 * 1 ^ 4 / (16 * Real.pi ^ 2 * 1 ^ 2) ^ 2 : ℝ)) : ℂ) *
          (((Real.sinc 0 : ℝ) : ℂ) * ((2 ^ 2 : ℝ) : ℂ) *
            cexp (cI * ((0 : ℝ) : ℂ)) * fresnelAperture (0 : E2) 0 ^ 2)‖ := by
  obtain ⟨C1, C2, η1, hC1, hC2, hη1, hnb⟩ := cor_dlf_narrowband_sharp (c := 1) (cStar := 1)
    (ℓ0 := 1) (ω0 := 2) (y0Par := 1) (ΔzPar := 0) (y0Perp := 0) (ΔzPerp := 0)
    one_pos one_pos one_pos two_pos one_pos
  let c0 : ℝ := 64 / (16 * Real.pi ^ 2) ^ 2
  have hc0_pos : 0 < c0 := by positivity
  let B0 : ℝ := min (1 / 4) (c0 / (4 * (C1 + 1)))
  have hB0_pos : 0 < B0 := lt_min (by norm_num) (by positivity)
  have hB0_lt2 : B0 < 2 := (min_le_left _ _).trans_lt (by norm_num)
  have hB0_le14 : B0 ≤ 1 / 4 := min_le_left _ _
  have hB0_small : C1 * B0 ^ 2 ≤ c0 / 4 := by
    have h1 : B0 ≤ c0 / (4 * (C1 + 1)) := min_le_right _ _
    have h2 : B0 ^ 2 ≤ B0 := by nlinarith
    have h3 : C1 * B0 ≤ c0 / 4 := by
      have h4 : (C1 + 1) * B0 ≤ c0 / 4 := by
        have := (le_div_iff₀ (by positivity : 0 < 4 * (C1 + 1))).mp h1; linarith
      nlinarith
    nlinarith
  refine ⟨B0, ⟨hB0_pos, hB0_lt2⟩, fun M ↦ ?_⟩
  let η0 : ℝ := min η1 ((c0 / 4) / (max M 0 + C2 + 1))
  refine ⟨η0, lt_min hη1 (div_pos (by positivity) (by positivity)), fun η hη ↦ ?_⟩
  have hη_lt1 : η < η1 := hη.2.trans_le (min_le_left _ _)
  have hη_lt2 : η < (c0 / 4) / (max M 0 + C2 + 1) := hη.2.trans_le (min_le_right _ _)
  have hbd := hnb B0 ⟨hB0_pos, hB0_lt2⟩ η ⟨hη.1, hη_lt1⟩
  set P := pointSpreadFunction3D (Real.sqrt η * 1)
    ((fun w ↦ w / η) '' bandwidthInterval 2 B0) 1 1
    (paraxialMap 1 1 (paraxialPt η (0 : E2) 1) + focalShift η (0 : E2) 0)
    (paraxialPt η (0 : E2) 1)
  have hsharp_simp : ‖P - (((η⁻¹ * c0 * (2 * B0) : ℝ) : ℂ))‖ ≤ C1 * η⁻¹ * B0 ^ 2 + C2 := by
    have hbd' : ‖P - (((η⁻¹ * (1 / 1) ^ 2 * 1 ^ 4 / (16 * Real.pi ^ 2 * 1 ^ 2) ^ 2 : ℝ)) : ℂ) *
        (((2 * B0 * Real.sinc (B0 * 0) : ℝ) : ℂ) * ((2 ^ 2 : ℝ) : ℂ) *
          cexp (cI * ((2 * 0 : ℝ) : ℂ)) * fresnelAperture (0 : E2) 0 ^ 2)‖ ≤
        C1 * η⁻¹ * B0 ^ 2 + C2 := by
      simpa only [P, mul_zero, inner_zero_right, norm_zero, zero_pow two_ne_zero, add_zero,
        div_self one_ne_zero, one_pow, sub_self, smul_zero] using hbd
    have heq : (((η⁻¹ * (1 / 1) ^ 2 * 1 ^ 4 / (16 * Real.pi ^ 2 * 1 ^ 2) ^ 2 : ℝ)) : ℂ) *
        (((2 * B0 * Real.sinc (B0 * 0) : ℝ) : ℂ) * ((2 ^ 2 : ℝ) : ℂ) *
          cexp (cI * ((2 * 0 : ℝ) : ℂ)) * fresnelAperture (0 : E2) 0 ^ 2) =
        (((η⁻¹ * c0 * (2 * B0) : ℝ) : ℂ)) := by
      rw [fresnelAperture_zero_zero]; simp only [mul_zero, Real.sinc_zero, mul_one,
        Complex.ofReal_zero, Complex.exp_zero, c0]
      push_cast; ring
    rwa [heq] at hbd'
  have hlit_simp : (((η⁻¹ * (1 / 1) ^ 2 * 1 ^ 4 / (16 * Real.pi ^ 2 * 1 ^ 2) ^ 2 : ℝ)) : ℂ) *
      (((Real.sinc 0 : ℝ) : ℂ) * ((2 ^ 2 : ℝ) : ℂ) *
        cexp (cI * ((0 : ℝ) : ℂ)) * fresnelAperture (0 : E2) 0 ^ 2) =
      (((η⁻¹ * c0 : ℝ) : ℂ)) := by
    rw [fresnelAperture_zero_zero]; simp only [Real.sinc_zero, Complex.ofReal_one, one_mul,
      Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, c0]
    push_cast; ring
  change M < ‖P - _‖
  rw [hlit_simp]
  have hdiff_norm : ‖(((η⁻¹ * c0 : ℝ) : ℂ)) - (((η⁻¹ * c0 * (2 * B0) : ℝ) : ℂ))‖ =
      η⁻¹ * c0 * (1 - 2 * B0) := by
    rw [← Complex.ofReal_sub, Complex.norm_real,
      show η⁻¹ * c0 - η⁻¹ * c0 * (2 * B0) = η⁻¹ * c0 * (1 - 2 * B0) by ring,
      Real.norm_of_nonneg (mul_nonneg (mul_nonneg (inv_nonneg.mpr hη.1.le) hc0_pos.le)
        (by linarith))]
  have htri' : ‖(((η⁻¹ * c0 : ℝ) : ℂ)) - (((η⁻¹ * c0 * (2 * B0) : ℝ) : ℂ))‖ ≤
      ‖P - (((η⁻¹ * c0 : ℝ) : ℂ))‖ + ‖P - (((η⁻¹ * c0 * (2 * B0) : ℝ) : ℂ))‖ := by
    have heq : (((η⁻¹ * c0 : ℝ) : ℂ)) - (((η⁻¹ * c0 * (2 * B0) : ℝ) : ℂ)) =
        -(P - (((η⁻¹ * c0 : ℝ) : ℂ))) + (P - (((η⁻¹ * c0 * (2 * B0) : ℝ) : ℂ))) := by ring
    rw [heq]; exact (norm_add_le _ _).trans (by rw [norm_neg])
  rw [hdiff_norm] at htri'
  have h1 : η⁻¹ * (c0 / 2) ≤ η⁻¹ * c0 * (1 - 2 * B0) := by
    have : c0 / 2 ≤ c0 * (1 - 2 * B0) := by nlinarith
    have := mul_le_mul_of_nonneg_left this (inv_nonneg.mpr hη.1.le); linarith
  have h2 : C1 * η⁻¹ * B0 ^ 2 ≤ η⁻¹ * (c0 / 4) := by
    have := mul_le_mul_of_nonneg_left hB0_small (inv_nonneg.mpr hη.1.le); linarith
  have h3 : max M 0 + C2 + 1 < η⁻¹ * (c0 / 4) := by
    have h4 := (lt_div_iff₀ (by positivity : 0 < max M 0 + C2 + 1)).mp hη_lt2
    have h5 : max M 0 + C2 + 1 < (c0 / 4) / η := (lt_div_iff₀ hη.1).mpr (by linarith)
    rwa [div_eq_inv_mul] at h5
  have hM_le : M ≤ max M 0 := le_max_left M 0
  linarith

end Papers.arxiv_2505_07566

end
