module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mary Chriselda Antony Oliver, Emmanuel
   Hartman, Tom Needham, "Conic Formulations of Transport Metrics for Unbalanced Measure
   Networks and Hypernetworks", arXiv:2508.10888 (v2), https://arxiv.org/abs/2508.10888. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2508_10888/README.md.
-/

public import Papers.arxiv_2508_10888.MetricProperties

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-!
# Scaling Properties and Kernel Polynomial Bounds for Conic Gromov–Wasserstein

Formalizes Section 4.1 and the kernel bounds in Section 4.2 of `CGW_arXiv_revised.tex`
(`arXiv:2508.10888v2`) under standard Lean axioms.

## Source correspondence

- `CGW_arXiv_revised.tex` (`arXiv:2508.10888v2`):
  - Section 4.1, Lemma 5:
    `genConeDist_mul_mul_sq`, `genConeDist_same_mul_sq`, `genConeDist_same_point_sq`.
  - Section 4.1, Proposition 2, Proposition 3, Corollary 1, Proposition 4:
    `cgwDist_scaleMeasure_le`,
    `cgwDist_scaleMeasure_both`, `cgwDist_scaleMeasure_triangle_le`,
    `cgwLoss_scaleMeasure_smul_both`, `cgwDist_scaleMeasure_sq`.
  - Section 4.2: `HasQuadraticLowerBound`,
    `HasQuarticUpperBound`, `hasQuadraticLowerBound_truncCosKernel`,
    `hasQuarticUpperBound_truncCosKernel`, `hasQuarticUpperBound_truncCosKernel_pi_div_two`,
    `hasQuarticUpperBound_truncCosKernel_global`, `hasQuadraticLowerBound_gaussianConeKernel`,
    `hasQuarticUpperBound_gaussianConeKernel`.
-/

public section
noncomputable section
namespace Papers.arxiv_2508_10888

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

universe u v

/-! ### 1. Section 4.1: Scaling Properties -/

section Scaling

/-- **Lemma 5**: Radial-dilation identity on `GenMetricCone`. -/
theorem genConeDist_mul_mul_sq {X : Type*} [PseudoMetricSpace X] {δ : ℝ} (_hδ : 0 < δ)
    {Ω : ℝ → ℝ} (hΩ : IsConeKernel Ω) (x y : X) {t t' s s' : ℝ}
    (ht : 0 ≤ t) (ht' : 0 ≤ t') (hs : 0 ≤ s) (hs' : 0 ≤ s') :
    genConeDist δ Ω (.mkPoint x (t * t')) (.mkPoint y (s * s')) ^ 2 =
      t' * s' * genConeDist δ Ω (.mkPoint x t) (.mkPoint y s) ^ 2 +
        4 * δ ^ 2 * ((t' ^ 2 - t' * s') * t ^ 2 + (s' ^ 2 - t' * s') * s ^ 2) :=
  genConeDist_smul_sq hΩ δ x y ht ht' hs hs'

/-- **Eq. `\label{eq:scaling2}`**: Homogeneous radial scaling of squared cone distance. -/
theorem genConeDist_same_mul_sq {X : Type*} [PseudoMetricSpace X] {δ : ℝ} (hδ : 0 < δ)
    {Ω : ℝ → ℝ} (hΩ : IsConeKernel Ω) (x y : X) {t s r : ℝ}
    (ht : 0 ≤ t) (hs : 0 ≤ s) (hr : 0 ≤ r) :
    genConeDist δ Ω (.mkPoint x (t * r)) (.mkPoint y (s * r)) ^ 2 =
      r ^ 2 * genConeDist δ Ω (.mkPoint x t) (.mkPoint y s) ^ 2 := by
  rw [genConeDist_mul_mul_sq hδ hΩ x y ht hr hs hr]; ring

/-- **Eq. `\label{eq:scaling1}`**: Same-fiber squared cone distance. -/
theorem genConeDist_same_point_sq {X : Type*} [PseudoMetricSpace X] {δ : ℝ} (hδ : 0 < δ)
    {Ω : ℝ → ℝ} (hΩ : IsConeKernel Ω) (x : X) {t' s' : ℝ} (ht' : 0 ≤ t') (hs' : 0 ≤ s') :
    genConeDist δ Ω (.mkPoint x t') (.mkPoint x s') ^ 2 = 4 * δ ^ 2 * (t' - s') ^ 2 := by
  rw [genConeDist_same_fiber hΩ hδ.le x ht' hs', mul_pow, sq_abs]; ring

private lemma withDensity_const_eq_smul {Z : Type*} [MeasurableSpace Z] (γ : Measure Z)
    (c : ℝ≥0∞) : γ.withDensity (fun _ ↦ c) = c • γ := by
  ext s hs; rw [withDensity_apply _ hs, setLIntegral_const, smul_apply, smul_eq_mul, mul_comm]

private lemma smul_eq_withDensity_rnDeriv_self {Z : Type*} [MeasurableSpace Z]
    {μ σ : Measure Z} [IsFiniteMeasure μ] [IsFiniteMeasure σ] (hμσ : μ ≪ σ) (c : ℝ≥0∞) :
    c • μ = σ.withDensity (fun z ↦ c * μ.rnDeriv σ z) := by
  ext s hs
  rw [smul_apply, smul_eq_mul, withDensity_apply _ hs,
    lintegral_const_mul c (Measure.measurable_rnDeriv μ σ), ← withDensity_apply _ hs,
    Measure.withDensity_rnDeriv_eq μ σ hμσ]

private lemma cgwLoss_scaleMeasure_eq (δ : ℝ) (Ω : ℝ → ℝ) (NX : MeasureNetwork.{u})
    (NY : MeasureNetwork.{v}) (r s : ℝ≥0) (γ₀ γ₁ : Measure (NX.Carrier × NY.Carrier)) :
    cgwLoss δ Ω (NX.scaleMeasure r) (NY.scaleMeasure s) γ₀ γ₁ = cgwLoss δ Ω NX NY γ₀ γ₁ := by
  let γ₀' : Measure ((NX.scaleMeasure r).Carrier × (NY.scaleMeasure s).Carrier) := γ₀
  let γ₁' : Measure ((NX.scaleMeasure r).Carrier × (NY.scaleMeasure s).Carrier) := γ₁
  change cgwLoss δ Ω (NX.scaleMeasure r) (NY.scaleMeasure s) γ₀' γ₁' = cgwLoss δ Ω NX NY γ₀ γ₁
  rw [cgwLoss_def, cgwLossWith_def, cgwLoss_def, cgwLossWith_def]
  simp only [cgwConePointX_def, cgwConePointY_def, MeasureNetwork.scaleMeasure_ω]
  rfl

private lemma prodHellingerPairing_smul {A : Type*} [MeasurableSpace A]
    {Φ : A × A → ℝ} (hΦ_m : Measurable Φ) (hΦ_nn : ∀ q, 0 ≤ Φ q)
    (r s : ℝ≥0) (γ₀ γ₁ : Measure A) [IsFiniteMeasure γ₀] [IsFiniteMeasure γ₁] :
    prodHellingerPairing Φ ((r : ℝ≥0∞) • γ₀) ((s : ℝ≥0∞) • γ₁)
        ((r : ℝ≥0∞) • γ₀) ((s : ℝ≥0∞) • γ₁) =
      (r : ℝ) * s * prodHellingerPairing Φ γ₀ γ₁ γ₀ γ₁ := by
  set cr : ℝ≥0∞ := (r : ℝ≥0∞)
  set cs : ℝ≥0∞ := (s : ℝ≥0∞)
  set σ : Measure A := γ₀ + γ₁
  have hγ₀ : γ₀ ≪ σ := (Measure.le_add_right le_rfl).absolutelyContinuous
  have hγ₁ : γ₁ ≪ σ := (Measure.le_add_left le_rfl).absolutelyContinuous
  have hc0 := smul_eq_withDensity_rnDeriv_self hγ₀ cr
  have hc1 := smul_eq_withDensity_rnDeriv_self hγ₁ cs
  have hσ0 : cr • γ₀ ≪ σ := hc0 ▸ withDensity_absolutelyContinuous σ _
  have hσ1 : cs • γ₁ ≪ σ := hc1 ▸ withDensity_absolutelyContinuous σ _
  have : IsFiniteMeasure (cr • γ₀) := ⟨by
    rw [smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top (measure_lt_top γ₀ _)⟩
  have : IsFiniteMeasure (cs • γ₁) := ⟨by
    rw [smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top (measure_lt_top γ₁ _)⟩
  have hr0 : (cr • γ₀).rnDeriv σ =ᵐ[σ] fun z ↦ cr * γ₀.rnDeriv σ z :=
    hc0 ▸ Measure.rnDeriv_withDensity σ (measurable_const.mul (Measure.measurable_rnDeriv _ _))
  have hr1 : (cs • γ₁).rnDeriv σ =ᵐ[σ] fun z ↦ cs * γ₁.rnDeriv σ z :=
    hc1 ▸ Measure.rnDeriv_withDensity σ (measurable_const.mul (Measure.measurable_rnDeriv _ _))
  rw [prodHellingerPairing_eq_of_ac hΦ_m hΦ_nn hσ0 hσ1 hσ0 hσ1,
    prodHellingerPairing_eq_of_ac hΦ_m hΦ_nn hγ₀ hγ₁ hγ₀ hγ₁, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hr0,
    Measure.quasiMeasurePreserving_snd.ae hr0,
    Measure.quasiMeasurePreserving_fst.ae hr1,
    Measure.quasiMeasurePreserving_snd.ae hr1] with q h01 h02 h11 h12
  rw [h01, h02, h11, h12, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal,
    Real.sqrt_mul r.coe_nonneg, Real.sqrt_mul r.coe_nonneg,
    Real.sqrt_mul s.coe_nonneg, Real.sqrt_mul s.coe_nonneg]
  have hsqr : Real.sqrt (r : ℝ) * Real.sqrt (r : ℝ) = (r : ℝ) := Real.mul_self_sqrt r.coe_nonneg
  have hsqs : Real.sqrt (s : ℝ) * Real.sqrt (s : ℝ) = (s : ℝ) := Real.mul_self_sqrt s.coe_nonneg
  calc Φ q *
        (Real.sqrt (r : ℝ) * Real.sqrt (γ₀.rnDeriv σ q.1).toReal *
          (Real.sqrt (r : ℝ) * Real.sqrt (γ₀.rnDeriv σ q.2).toReal)) *
        (Real.sqrt (s : ℝ) * Real.sqrt (γ₁.rnDeriv σ q.1).toReal *
          (Real.sqrt (s : ℝ) * Real.sqrt (γ₁.rnDeriv σ q.2).toReal))
      = (Real.sqrt (r : ℝ) * Real.sqrt (r : ℝ)) * (Real.sqrt (s : ℝ) * Real.sqrt (s : ℝ)) *
          (Φ q *
            (Real.sqrt (γ₀.rnDeriv σ q.1).toReal * Real.sqrt (γ₀.rnDeriv σ q.2).toReal) *
            (Real.sqrt (γ₁.rnDeriv σ q.1).toReal * Real.sqrt (γ₁.rnDeriv σ q.2).toReal)) := by
          ring
    _ = (r : ℝ) * s * _ := by rw [hsqr, hsqs]

/-- Exact `cgwLoss` of the diagonal semi-coupling between two rescalings of the same network. -/
theorem cgwLoss_scaleMeasure_diag (δ : ℝ) {Ω : ℝ → ℝ} (hΩ : IsConeKernel Ω)
    (NX : MeasureNetwork.{u}) (r s : ℝ≥0) :
    let γ : Measure (NX.Carrier × NX.Carrier) := NX.μ.map (fun x ↦ (x, x))
    IsHeteroSemiCoupling ((s : ℝ≥0∞) • γ) ((r : ℝ≥0∞) • γ)
        (NX.scaleMeasure s).μ (NX.scaleMeasure r).μ ∧
      cgwLoss δ Ω (NX.scaleMeasure s) (NX.scaleMeasure r) ((s : ℝ≥0∞) • γ) ((r : ℝ≥0∞) • γ) =
        4 * δ ^ 2 * ((r : ℝ) - s) ^ 2 * NX.μ.real Set.univ ^ 2 := by
  intro γ
  have hΔ : Measurable (fun x : NX.Carrier ↦ (x, x)) := measurable_id.prodMk measurable_id
  have hγ_fin : IsFiniteMeasure γ := Measure.isFiniteMeasure_map NX.μ _
  have hfst : γ.map Prod.fst = NX.μ :=
    (Measure.map_map measurable_fst hΔ).trans Measure.map_id
  have hsnd : γ.map Prod.snd = NX.μ :=
    (Measure.map_map measurable_snd hΔ).trans Measure.map_id
  have hsemi : IsHeteroSemiCoupling ((s : ℝ≥0∞) • γ) ((r : ℝ≥0∞) • γ)
      (NX.scaleMeasure s).μ (NX.scaleMeasure r).μ :=
    ⟨by rw [Measure.map_smul _ measurable_fst.aemeasurable, hfst]; rfl,
     by rw [Measure.map_smul _ measurable_snd.aemeasurable, hsnd]; rfl⟩
  refine ⟨hsemi, ?_⟩
  have hfin_s : IsFiniteMeasure ((s : ℝ≥0∞) • γ) := ⟨by
    rw [smul_apply, smul_eq_mul]; exact ENNReal.mul_lt_top ENNReal.coe_lt_top (measure_lt_top γ _)⟩
  have hfin_r : IsFiniteMeasure ((r : ℝ≥0∞) • γ) := ⟨by
    rw [smul_apply, smul_eq_mul]; exact ENNReal.mul_lt_top ENNReal.coe_lt_top (measure_lt_top γ _)⟩
  have hwd (c : ℝ≥0) : (c : ℝ≥0∞) • γ = γ.withDensity (fun _ ↦ (c : ℝ≥0∞)) :=
    (withDensity_const_eq_smul γ (c : ℝ≥0∞)).symm
  have hac (c : ℝ≥0) : (c : ℝ≥0∞) • γ ≪ γ := hwd c ▸ withDensity_absolutelyContinuous γ _
  have hrn (c : ℝ≥0) : ((c : ℝ≥0∞) • γ).rnDeriv γ =ᵐ[γ] fun _ ↦ (c : ℝ≥0∞) :=
    hwd c ▸ Measure.rnDeriv_withDensity γ measurable_const
  have hdiag_ae : (fun z : NX.Carrier × NX.Carrier ↦ z.1) =ᵐ[γ] fun z ↦ z.2 := by
    rw [Filter.EventuallyEq, ae_iff]
    change γ {z : NX.Carrier × NX.Carrier | z.1 ≠ z.2} = 0
    rw [show {z : NX.Carrier × NX.Carrier | z.1 ≠ z.2} = {z | z.1 = z.2}ᶜ from rfl,
      Measure.map_apply hΔ (measurableSet_eq_fun measurable_fst measurable_snd).compl]
    simp
  have hae_int : (fun q : (NX.Carrier × NX.Carrier) × (NX.Carrier × NX.Carrier) ↦
      cgwDistortionKernel δ Ω NX NX q *
        (Real.sqrt (((s : ℝ≥0∞) • γ).rnDeriv γ q.1).toReal *
          Real.sqrt (((s : ℝ≥0∞) • γ).rnDeriv γ q.2).toReal) *
        (Real.sqrt (((r : ℝ≥0∞) • γ).rnDeriv γ q.1).toReal *
          Real.sqrt (((r : ℝ≥0∞) • γ).rnDeriv γ q.2).toReal)) =ᵐ[γ.prod γ]
      fun _ ↦ (s : ℝ) * r := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (hrn s),
      Measure.quasiMeasurePreserving_snd.ae (hrn s),
      Measure.quasiMeasurePreserving_fst.ae (hrn r),
      Measure.quasiMeasurePreserving_snd.ae (hrn r),
      Measure.quasiMeasurePreserving_fst.ae hdiag_ae,
      Measure.quasiMeasurePreserving_snd.ae hdiag_ae] with q hs1 hs2 hr1 hr2 hd1 hd2
    rw [cgwDistortionKernel_apply, hd1, hd2, sub_self, abs_zero, zero_div, hΩ.apply_zero, one_mul,
      hs1, hs2, hr1, hr2, ENNReal.coe_toReal, ENNReal.coe_toReal,
      Real.mul_self_sqrt s.coe_nonneg, Real.mul_self_sqrt r.coe_nonneg]
  have hm (c : ℝ≥0) : ((c : ℝ≥0∞) • γ).real univ = (c : ℝ) * NX.μ.real univ := by
    have hu : γ univ = NX.μ univ := by rw [← hfst, Measure.map_apply measurable_fst .univ]; rfl
    change ((c : ℝ≥0∞) * γ univ).toReal = _
    rw [hu, ENNReal.toReal_mul, ENNReal.coe_toReal]; rfl
  have hγ_real : (γ.prod γ).real univ = NX.μ.real univ ^ 2 := by
    have hu : γ univ = NX.μ univ := by rw [← hfst, Measure.map_apply measurable_fst .univ]; rfl
    rw [Measure.real_def, ← univ_prod_univ, Measure.prod_prod, hu, ENNReal.toReal_mul, sq]; rfl
  rw [cgwLoss_scaleMeasure_eq, cgwLoss_eq_prodHellingerPairing_of_isFiniteMeasure δ hΩ NX NX,
    prodHellingerPairing_eq_of_ac (measurable_cgwDistortionKernel δ NX NX hΩ)
      (fun q ↦ by rw [cgwDistortionKernel_apply]; exact hΩ.nonneg _)
      (hac s) (hac r) (hac s) (hac r),
    integral_congr_ae hae_int, integral_const, smul_eq_mul, hm s, hm r, hγ_real]
  ring

/-- **Proposition 2**: Total-mass sensitivity of `cgwDist` on a single
network. -/
theorem cgwDist_scaleMeasure_le {δ : ℝ} (hδ : 0 < δ) {Ω : ℝ → ℝ} (hΩ : IsConeKernel Ω)
    (NX : MeasureNetwork.{u}) (r s : ℝ≥0) :
    cgwDist δ Ω (NX.scaleMeasure s) (NX.scaleMeasure r) ≤
      2 * δ * |(r : ℝ) - s| * NX.μ.real Set.univ := by
  obtain ⟨hsemi, hloss⟩ := cgwLoss_scaleMeasure_diag δ hΩ NX r s
  refine (cgwDist_le_sqrt_cgwLoss δ Ω hsemi).trans_eq ?_
  rw [hloss, show 4 * δ ^ 2 * ((r : ℝ) - s) ^ 2 * NX.μ.real univ ^ 2 =
      (2 * δ * |(r : ℝ) - s| * NX.μ.real univ) ^ 2 by rw [mul_pow, mul_pow, sq_abs]; ring,
    Real.sqrt_sq (by positivity)]

/-- Homogeneous scaling of `cgwLoss` under simultaneous rescaling by `r : ℝ≥0`. -/
theorem cgwLoss_scaleMeasure_smul (δ : ℝ) {Ω : ℝ → ℝ} (hΩ : IsConeKernel Ω)
    (NX : MeasureNetwork.{u}) (NY : MeasureNetwork.{v}) (r : ℝ≥0)
    (γ₀ γ₁ : Measure (NX.Carrier × NY.Carrier)) [IsFiniteMeasure γ₀] [IsFiniteMeasure γ₁] :
    cgwLoss δ Ω (NX.scaleMeasure r) (NY.scaleMeasure r) ((r : ℝ≥0∞) • γ₀) ((r : ℝ≥0∞) • γ₁) =
      (r : ℝ) ^ 2 * cgwLoss δ Ω NX NY γ₀ γ₁ := by
  have : IsFiniteMeasure ((r : ℝ≥0∞) • γ₀) := ⟨by
    rw [smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top (measure_lt_top γ₀ _)⟩
  have : IsFiniteMeasure ((r : ℝ≥0∞) • γ₁) := ⟨by
    rw [smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top (measure_lt_top γ₁ _)⟩
  have hm (μ : Measure (NX.Carrier × NY.Carrier)) :
      ((r : ℝ≥0∞) • μ).real univ = (r : ℝ) * μ.real univ := by
    change ((r : ℝ≥0∞) * μ univ).toReal = _; rw [ENNReal.toReal_mul, ENNReal.coe_toReal]; rfl
  rw [cgwLoss_scaleMeasure_eq, cgwLoss_eq_prodHellingerPairing_of_isFiniteMeasure δ hΩ NX NY,
    cgwLoss_eq_prodHellingerPairing_of_isFiniteMeasure δ hΩ NX NY, hm γ₀, hm γ₁,
    prodHellingerPairing_smul (measurable_cgwDistortionKernel δ NX NY hΩ)
      (fun q ↦ by rw [cgwDistortionKernel_apply]; exact hΩ.nonneg _) r r γ₀ γ₁]
  ring

/-- Exact scaling identity for `cgwLoss` under independent rescaling of the two marginals by
`r, s : ℝ≥0`. -/
theorem cgwLoss_scaleMeasure_smul_both (δ : ℝ) {Ω : ℝ → ℝ} (hΩ : IsConeKernel Ω)
    (NX : MeasureNetwork.{u}) (NY : MeasureNetwork.{v}) (r s : ℝ≥0)
    {γ₀ γ₁ : Measure (NX.Carrier × NY.Carrier)}
    (hγ : IsHeteroSemiCoupling γ₀ γ₁ NX.μ NY.μ) :
    cgwLoss δ Ω (NX.scaleMeasure r) (NY.scaleMeasure s)
        ((r : ℝ≥0∞) • γ₀) ((s : ℝ≥0∞) • γ₁) =
      (r : ℝ) * s * cgwLoss δ Ω NX NY γ₀ γ₁ +
        4 * δ ^ 2 * (((r : ℝ) ^ 2 - r * s) * NX.μ.real Set.univ ^ 2 +
          ((s : ℝ) ^ 2 - r * s) * NY.μ.real Set.univ ^ 2) := by
  have := hγ.isFiniteMeasure_fst
  have := hγ.isFiniteMeasure_snd
  have : IsFiniteMeasure ((r : ℝ≥0∞) • γ₀) := ⟨by
    rw [smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top (measure_lt_top γ₀ _)⟩
  have : IsFiniteMeasure ((s : ℝ≥0∞) • γ₁) := ⟨by
    rw [smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top (measure_lt_top γ₁ _)⟩
  have hm (c : ℝ≥0) (μ : Measure (NX.Carrier × NY.Carrier)) :
      ((c : ℝ≥0∞) • μ).real univ = (c : ℝ) * μ.real univ := by
    change ((c : ℝ≥0∞) * μ univ).toReal = _; rw [ENNReal.toReal_mul, ENNReal.coe_toReal]; rfl
  rw [cgwLoss_scaleMeasure_eq, cgwLoss_eq_prodHellingerPairing_of_isFiniteMeasure δ hΩ NX NY,
    cgwLoss_eq_prodHellingerPairing δ hΩ hγ, hm r γ₀, hm s γ₁, hγ.real_univ_left,
    hγ.real_univ_right, prodHellingerPairing_smul (measurable_cgwDistortionKernel δ NX NY hΩ)
      (fun q ↦ by rw [cgwDistortionKernel_apply]; exact hΩ.nonneg _) r s γ₀ γ₁]
  ring

private lemma cgwDist_scaleMeasure_sq_le {δ : ℝ} {Ω : ℝ → ℝ} (hΩ : IsConeKernel Ω)
    (NX : MeasureNetwork.{u}) (NY : MeasureNetwork.{v})
    [Nonempty NX.Carrier] [Nonempty NY.Carrier]
    {r s : ℝ≥0} (hr : 0 < r) (hs : 0 < s) :
    cgwDist δ Ω (NX.scaleMeasure r) (NY.scaleMeasure s) ^ 2 ≤
      (r : ℝ) * s * cgwDist δ Ω NX NY ^ 2 +
        4 * δ ^ 2 * (((r : ℝ) ^ 2 - r * s) * NX.μ.real Set.univ ^ 2 +
          ((s : ℝ) ^ 2 - r * s) * NY.μ.real Set.univ ^ 2) := by
  have hrs : (0 : ℝ) < (r : ℝ) * s := mul_pos (NNReal.coe_pos.2 hr) (NNReal.coe_pos.2 hs)
  set C : ℝ := 4 * δ ^ 2 * (((r : ℝ) ^ 2 - r * s) * NX.μ.real Set.univ ^ 2 +
    ((s : ℝ) ^ 2 - r * s) * NY.μ.real Set.univ ^ 2)
  have hdiv : (cgwDist δ Ω (NX.scaleMeasure r) (NY.scaleMeasure s) ^ 2 - C) / ((r : ℝ) * s) ≤
      cgwDist δ Ω NX NY ^ 2 := by
    refine le_cgwDist_sq_of_forall δ Ω NX NY fun γ₀ γ₁ hγ ↦ ?_
    refine (div_le_iff₀' hrs).2 ?_
    have hsemi : IsHeteroSemiCoupling ((r : ℝ≥0∞) • γ₀) ((s : ℝ≥0∞) • γ₁)
        (NX.scaleMeasure r).μ (NY.scaleMeasure s).μ :=
      ⟨by rw [Measure.map_smul _ measurable_fst.aemeasurable, hγ.fst_eq]; rfl,
       by rw [Measure.map_smul _ measurable_snd.aemeasurable, hγ.snd_eq]; rfl⟩
    have hle := cgwDist_sq_le_cgwLoss δ Ω (NX := NX.scaleMeasure r) (NY := NY.scaleMeasure s) hsemi
    have hloss := cgwLoss_scaleMeasure_smul_both δ hΩ NX NY r s hγ
    linarith
  have hmul := (div_le_iff₀' hrs).1 hdiv
  linarith

/-- **Proposition 4 (`\label{prop:CGWscale3}`, Eq. `\label{eqn:scaling_rX_and_sY}`)**: Exact
scaling identity for squared `cgwDist` under independent rescalings `r, s : ℝ≥0`. -/
theorem cgwDist_scaleMeasure_sq {δ : ℝ} (hδ : 0 < δ) {Ω : ℝ → ℝ} (hΩ : IsConeKernel Ω)
    (NX : MeasureNetwork.{u}) (NY : MeasureNetwork.{v}) (r s : ℝ≥0) :
    cgwDist δ Ω (NX.scaleMeasure r) (NY.scaleMeasure s) ^ 2 =
      (r : ℝ) * s * cgwDist δ Ω NX NY ^ 2 +
        4 * δ ^ 2 * (((r : ℝ) ^ 2 - r * s) * NX.μ.real Set.univ ^ 2 +
          ((s : ℝ) ^ 2 - r * s) * NY.μ.real Set.univ ^ 2) := by
  rcases eq_zero_or_pos r with rfl | hr
  · have hμ0 : (NX.scaleMeasure 0).μ = 0 := by
      rw [MeasureNetwork.scaleMeasure_μ, ENNReal.coe_zero, zero_smul]
      rfl
    rw [cgwDist_eq_of_mu_eq_zero_left δ hΩ hμ0, MeasureNetwork.scaleMeasure_real_univ,
      abs_of_pos hδ]
    simp; ring
  rcases eq_zero_or_pos s with rfl | hs
  · have hμ0 : (NY.scaleMeasure 0).μ = 0 := by
      rw [MeasureNetwork.scaleMeasure_μ, ENNReal.coe_zero, zero_smul]
      rfl
    rw [cgwDist_eq_of_mu_eq_zero_right δ hΩ hμ0, MeasureNetwork.scaleMeasure_real_univ,
      abs_of_pos hδ]
    simp; ring
  rcases isEmpty_or_nonempty NX.Carrier with hX | hX
  · have : IsEmpty (NX.scaleMeasure r).Carrier := hX
    have hμ0 : NX.μ = 0 := Subsingleton.elim NX.μ 0
    rw [cgwDist_eq_of_isEmpty_left δ hΩ, cgwDist_eq_of_isEmpty_left δ hΩ,
      MeasureNetwork.scaleMeasure_real_univ, abs_of_pos hδ, hμ0]
    simp [Measure.real]; ring
  rcases isEmpty_or_nonempty NY.Carrier with hY | hY
  · have : IsEmpty (NY.scaleMeasure s).Carrier := hY
    have hμ0 : NY.μ = 0 := Subsingleton.elim NY.μ 0
    rw [cgwDist_eq_of_isEmpty_right δ hΩ, cgwDist_eq_of_isEmpty_right δ hΩ,
      MeasureNetwork.scaleMeasure_real_univ, abs_of_pos hδ, hμ0]
    simp [Measure.real]; ring
  have : Nonempty (NX.scaleMeasure r).Carrier := hX
  have : Nonempty (NY.scaleMeasure s).Carrier := hY
  refine le_antisymm (cgwDist_scaleMeasure_sq_le hΩ NX NY hr hs) ?_
  refine le_cgwDist_sq_of_forall δ Ω (NX.scaleMeasure r) (NY.scaleMeasure s) fun π₀ π₁ hπ ↦ ?_
  let π₀' : Measure (NX.Carrier × NY.Carrier) := π₀
  let π₁' : Measure (NX.Carrier × NY.Carrier) := π₁
  have hcr : (r : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 hr.ne'
  have hcs : (s : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 hs.ne'
  have hcr_mul : (r : ℝ≥0∞) * (r : ℝ≥0∞)⁻¹ = 1 := ENNReal.mul_inv_cancel hcr ENNReal.coe_ne_top
  have hcs_mul : (s : ℝ≥0∞) * (s : ℝ≥0∞)⁻¹ = 1 := ENNReal.mul_inv_cancel hcs ENNReal.coe_ne_top
  have hcr_inv : (r : ℝ≥0∞)⁻¹ * (r : ℝ≥0∞) = 1 := by rw [mul_comm, hcr_mul]
  have hcs_inv : (s : ℝ≥0∞)⁻¹ * (s : ℝ≥0∞) = 1 := by rw [mul_comm, hcs_mul]
  have hπfst : π₀'.map Prod.fst = (r : ℝ≥0∞) • NX.μ := hπ.fst_eq
  have hπsnd : π₁'.map Prod.snd = (s : ℝ≥0∞) • NY.μ := hπ.snd_eq
  have hγ : IsHeteroSemiCoupling ((r : ℝ≥0∞)⁻¹ • π₀') ((s : ℝ≥0∞)⁻¹ • π₁') NX.μ NY.μ :=
    ⟨by rw [Measure.map_smul _ measurable_fst.aemeasurable, hπfst, smul_smul, hcr_inv, one_smul],
     by rw [Measure.map_smul _ measurable_snd.aemeasurable, hπsnd, smul_smul, hcs_inv, one_smul]⟩
  have hloss := cgwLoss_scaleMeasure_smul_both δ hΩ NX NY r s hγ
  rw [smul_smul, hcr_mul, one_smul, smul_smul, hcs_mul, one_smul] at hloss
  change (r : ℝ) * s * cgwDist δ Ω NX NY ^ 2 +
      4 * δ ^ 2 * (((r : ℝ) ^ 2 - r * s) * NX.μ.real Set.univ ^ 2 +
        ((s : ℝ) ^ 2 - r * s) * NY.μ.real Set.univ ^ 2) ≤
    cgwLoss δ Ω (NX.scaleMeasure r) (NY.scaleMeasure s) π₀' π₁'
  rw [hloss]
  have hle := mul_le_mul_of_nonneg_left (cgwDist_sq_le_cgwLoss δ Ω hγ)
    (mul_nonneg r.coe_nonneg s.coe_nonneg)
  linarith

/-- **Proposition 3 (`\label{prop:CGWscale2}`, Eq. `\label{eqn:scaling_X_and_Y}`)**: Joint positive
homogeneity of `cgwDist` under rescaling both networks by `r : ℝ≥0`. -/
theorem cgwDist_scaleMeasure_both {δ : ℝ} (hδ : 0 < δ) {Ω : ℝ → ℝ} (hΩ : IsConeKernel Ω)
    (NX : MeasureNetwork.{u}) (NY : MeasureNetwork.{v}) (r : ℝ≥0) :
    cgwDist δ Ω (NX.scaleMeasure r) (NY.scaleMeasure r) = (r : ℝ) * cgwDist δ Ω NX NY := by
  have hsq : cgwDist δ Ω (NX.scaleMeasure r) (NY.scaleMeasure r) ^ 2 =
      ((r : ℝ) * cgwDist δ Ω NX NY) ^ 2 := by
    rw [cgwDist_scaleMeasure_sq hδ hΩ NX NY r r]; ring
  have heq := congrArg Real.sqrt hsq
  rwa [Real.sqrt_sq (cgwDist_nonneg δ Ω _ _),
    Real.sqrt_sq (mul_nonneg r.coe_nonneg (cgwDist_nonneg δ Ω _ _))] at heq

/-- **Corollary 1**: Combined scaling bound from `cgwDist_triangle`
and `cgwDist_scaleMeasure_le`. -/
theorem cgwDist_scaleMeasure_triangle_le {δ : ℝ} {Ω : ℝ → ℝ} (hΩ : IsMetricConeKernel δ Ω)
    (NX : MeasureNetwork.{u}) (NY : MeasureNetwork.{v}) (r s : ℝ≥0) :
    cgwDist δ Ω (NX.scaleMeasure r) (NY.scaleMeasure s) ≤
      cgwDist δ Ω NX NY + 2 * δ * |1 - (r : ℝ)| * NX.μ.real Set.univ +
        2 * δ * |1 - (s : ℝ)| * NY.μ.real Set.univ := by
  have h1 : cgwDist δ Ω (NX.scaleMeasure r) NX ≤ 2 * δ * |1 - (r : ℝ)| * NX.μ.real univ := by
    simpa only [MeasureNetwork.scaleMeasure_one, NNReal.coe_one] using
      cgwDist_scaleMeasure_le hΩ.delta_pos hΩ.isConeKernel NX 1 r
  have h2 : cgwDist δ Ω NY (NY.scaleMeasure s) ≤ 2 * δ * |1 - (s : ℝ)| * NY.μ.real univ := by
    rw [cgwDist_comm δ hΩ.isConeKernel]
    simpa only [MeasureNetwork.scaleMeasure_one, NNReal.coe_one] using
      cgwDist_scaleMeasure_le hΩ.delta_pos hΩ.isConeKernel NY 1 s
  linarith [cgwDist_triangle hΩ (NX.scaleMeasure r) NX (NY.scaleMeasure s),
    cgwDist_triangle hΩ NX NY (NY.scaleMeasure s)]

end Scaling

/-! ### 2. Section 4.2: Kernel Polynomial Bounds -/

section KernelBounds

/-- Global quadratic lower bound `1 - C * z ^ 2 ≤ Ω z` for all `0 ≤ z`, with `0 ≤ C`
(Eq. `\label{eqn:Omega_global_lower}`). -/
def HasQuadraticLowerBound (Ω : ℝ → ℝ) (C : ℝ) : Prop :=
  0 ≤ C ∧ ∀ z, 0 ≤ z → 1 - C * z ^ 2 ≤ Ω z

theorem hasQuadraticLowerBound_def (Ω : ℝ → ℝ) (C : ℝ) :
    HasQuadraticLowerBound Ω C ↔ 0 ≤ C ∧ ∀ z, 0 ≤ z → 1 - C * z ^ 2 ≤ Ω z := by rfl

@[simp]
theorem hasQuadraticLowerBound_iff {Ω : ℝ → ℝ} {C : ℝ} :
    HasQuadraticLowerBound Ω C ↔ 0 ≤ C ∧ ∀ z, 0 ≤ z → 1 - C * z ^ 2 ≤ Ω z := by rfl

/-- Any cone kernel satisfying `HasQuadraticLowerBound Ω C` has strictly positive `C`. -/
theorem HasQuadraticLowerBound.pos_of_isConeKernel {Ω : ℝ → ℝ} {C : ℝ}
    (hlo : HasQuadraticLowerBound Ω C) (hΩ : IsConeKernel Ω) : 0 < C := by
  have hlt := hΩ.lt_one_of_pos zero_lt_one; have hle := hlo.2 1 zero_le_one; linarith

/-- Local quartic upper bound `Ω z ≤ 1 - C * z ^ 2 + C' * z ^ 4` on `[0, R]` with
`0 ≤ C`, `0 ≤ C'`, `0 < R` (Eq. `\label{eqn:Omega_local_bounds}`). -/
def HasQuarticUpperBound (Ω : ℝ → ℝ) (C C' R : ℝ) : Prop :=
  0 ≤ C ∧ 0 ≤ C' ∧ 0 < R ∧ ∀ z, 0 ≤ z → z ≤ R → Ω z ≤ 1 - C * z ^ 2 + C' * z ^ 4

theorem hasQuarticUpperBound_def (Ω : ℝ → ℝ) (C C' R : ℝ) :
    HasQuarticUpperBound Ω C C' R ↔
      0 ≤ C ∧ 0 ≤ C' ∧ 0 < R ∧ ∀ z, 0 ≤ z → z ≤ R → Ω z ≤ 1 - C * z ^ 2 + C' * z ^ 4 := by rfl

@[simp]
theorem hasQuarticUpperBound_iff {Ω : ℝ → ℝ} {C C' R : ℝ} :
    HasQuarticUpperBound Ω C C' R ↔
      0 ≤ C ∧ 0 ≤ C' ∧ 0 < R ∧ ∀ z, 0 ≤ z → z ≤ R → Ω z ≤ 1 - C * z ^ 2 + C' * z ^ 4 := by rfl

/-- `truncCosKernel` satisfies `HasQuadraticLowerBound` with `C = 1 / 2`
(Eq. `\label{eq:ineq_cos}`). -/
theorem hasQuadraticLowerBound_truncCosKernel :
    HasQuadraticLowerBound truncCosKernel (1 / 2) :=
  ⟨by norm_num, fun z hz ↦ by
    simpa [div_eq_inv_mul, mul_comm] using one_sub_sq_div_two_le_truncCosKernel hz⟩

/-- `truncCosKernel` satisfies `HasQuarticUpperBound` with `C = 1 / 2` and `C' = 1 / 24` on
any `[0, R]` with `0 < R ≤ π / 2` (Eq. `\label{eq:ineq_cos}`). -/
theorem hasQuarticUpperBound_truncCosKernel {R : ℝ} (hR0 : 0 < R) (hR : R ≤ Real.pi / 2) :
    HasQuarticUpperBound truncCosKernel (1 / 2) (1 / 24) R :=
  ⟨by norm_num, by norm_num, hR0, fun z hz0 hzR ↦ by
    simpa only [show (1 / 2 : ℝ) * z ^ 2 = z ^ 2 / 2 by ring,
      show (1 / 24 : ℝ) * z ^ 4 = z ^ 4 / 24 by ring] using
      truncCosKernel_le_one_sub_sq_add_quartic hz0 (hzR.trans hR)⟩

/-- `truncCosKernel` satisfies `HasQuarticUpperBound` with `C = 1 / 2`, `C' = 1 / 24`,
and `R = π / 2`. -/
theorem hasQuarticUpperBound_truncCosKernel_pi_div_two :
    HasQuarticUpperBound truncCosKernel (1 / 2) (1 / 24) (Real.pi / 2) :=
  hasQuarticUpperBound_truncCosKernel Real.pi_div_two_pos le_rfl

/-- Globally on `[0, R]` for any `0 < R`, `truncCosKernel` satisfies `HasQuarticUpperBound` with
`C = 1 / 2` and `C' = 1 / 8`. -/
theorem hasQuarticUpperBound_truncCosKernel_global {R : ℝ} (hR : 0 < R) :
    HasQuarticUpperBound truncCosKernel (1 / 2) (1 / 8) R :=
  ⟨by norm_num, by norm_num, hR, fun z hz0 _ ↦ by
    simpa only [show (1 / 2 : ℝ) * z ^ 2 = z ^ 2 / 2 by ring,
      show (1 / 8 : ℝ) * z ^ 4 = z ^ 4 / 8 by ring] using
      truncCosKernel_le_one_sub_sq_add_oct_quartic hz0⟩

/-- `gaussianConeKernel` satisfies `HasQuadraticLowerBound` with `C = 1`
(Eq. `\label{eq:ineq_exp}`). -/
theorem hasQuadraticLowerBound_gaussianConeKernel :
    HasQuadraticLowerBound gaussianConeKernel 1 :=
  ⟨zero_le_one, fun z _ ↦ by simpa only [one_mul] using one_sub_sq_le_gaussianConeKernel z⟩

/-- `gaussianConeKernel` satisfies `HasQuarticUpperBound` with `C = 1`, `C' = 1 / 2`, and
any `0 < R` (Eq. `\label{eq:ineq_exp}`). -/
theorem hasQuarticUpperBound_gaussianConeKernel {R : ℝ} (hR : 0 < R) :
    HasQuarticUpperBound gaussianConeKernel 1 (1 / 2) R :=
  ⟨zero_le_one, by norm_num, hR, fun z hz0 _ ↦ by
    simpa only [one_mul, show (1 / 2 : ℝ) * z ^ 2 = z ^ 2 / 2 by ring,
      show (1 / 2 : ℝ) * z ^ 4 = z ^ 4 / 2 by ring] using
      gaussianConeKernel_le_one_sub_sq_add_quartic hz0⟩

end KernelBounds

end Papers.arxiv_2508_10888
