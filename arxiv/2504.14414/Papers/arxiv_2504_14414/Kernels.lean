module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stanislav Semenov, "A Smooth Analytical
   Approximation of the Prime Characteristic Function", arXiv:2504.14414 (v1),
   https://arxiv.org/abs/2504.14414v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_14414.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Section 1.3 Kernel Analysis, Admissibility, and Bounds for `P(n)`

This module establishes the analytical properties of the bump function `ψ`, perturbed ratio
`z(t, u, v)`, normalized product measure `cubeMeasure`, density and kernel admissibility APIs
(including the non-constant witness `cosineDensity`), verification and refutation of the Section 1.3
kernel examples (`main.tex:165-181`), `[0, 1]` bounds on `P(n)`, `P(4) < 1`, and joint non-vacuity
of the standing hypotheses.
-/

namespace Papers.arxiv_2504_14414

open Filter MeasureTheory Set Topology

public section

/-! ### Unit cube compactness, bump function, and ratio bounds -/

theorem isCompact_unitCube : IsCompact unitCube :=
  isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)

theorem bumpPsi_nonneg (s : ℝ) : 0 ≤ bumpPsi s := sq_nonneg _

theorem bumpPsi_le_one (s : ℝ) : bumpPsi s ≤ 1 := by
  rw [bumpPsi_eq, sq_le_one_iff_abs_le_one]
  exact Real.abs_sin_le_one _

theorem bumpPsi_mem_Icc (s : ℝ) : bumpPsi s ∈ Icc (0 : ℝ) 1 :=
  ⟨bumpPsi_nonneg s, bumpPsi_le_one s⟩

theorem bumpPsi_half : bumpPsi (1 / 2) = 1 := by
  rw [bumpPsi_eq, show Real.pi * (1 / 2) = Real.pi / 2 by ring, Real.sin_pi_div_two]
  norm_num

/-- `ψ(s) = sin^2(π s)` is `C^∞` on `ℝ`. -/
theorem contDiff_bumpPsi : ContDiff ℝ (⊤ : ℕ∞) bumpPsi := by
  have h : bumpPsi = fun s ↦ (Real.sin (Real.pi * s)) ^ 2 := funext bumpPsi_eq
  rw [h]
  exact (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).pow 2

theorem continuous_bumpPsi : Continuous bumpPsi := contDiff_bumpPsi.continuous

theorem two_add_sub_two_mul_ge_min {x u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    min 2 x ≤ 2 + (x - 2) * u := by
  rcases hu with ⟨hu0, hu1⟩
  have hconv : 2 + (x - 2) * u = 2 * (1 - u) + x * u := by ring
  rw [hconv]
  have h1 : min 2 x * (1 - u) ≤ 2 * (1 - u) :=
    mul_le_mul_of_nonneg_right (min_le_left _ _) (sub_nonneg.mpr hu1)
  have h2 : min 2 x * u ≤ x * u :=
    mul_le_mul_of_nonneg_right (min_le_right _ _) hu0
  linarith

theorem two_add_sub_two_mul_pos {x u : ℝ} (hx : 0 < x) (hu : u ∈ Icc (0 : ℝ) 1) :
    0 < 2 + (x - 2) * u :=
  lt_of_lt_of_le (lt_min two_pos hx) (two_add_sub_two_mul_ge_min hu)

theorem two_le_yPerturb {x δ u v : ℝ} (hx : 2 ≤ x) (hδ : 0 ≤ δ) (hu : u ∈ Icc (0 : ℝ) 1) :
    2 ≤ yPerturb x δ u v := by
  rw [yPerturb_eq]
  have h1 : 0 ≤ (x - 2) * u := mul_nonneg (sub_nonneg.mpr hx) hu.1
  have h2 : 0 ≤ δ * bumpPsi v := mul_nonneg hδ (bumpPsi_nonneg v)
  linarith

theorem yPerturb_pos {x δ u v : ℝ} (hx : 0 < x) (hδ : 0 ≤ δ) (hu : u ∈ Icc (0 : ℝ) 1) :
    0 < yPerturb x δ u v := by
  rw [yPerturb_eq]
  have h1 : 0 < 2 + (x - 2) * u := two_add_sub_two_mul_pos hx hu
  have h2 : 0 ≤ δ * bumpPsi v := mul_nonneg hδ (bumpPsi_nonneg v)
  linarith

theorem xPerturb_nonneg {x δ t : ℝ} (hx : 0 ≤ x) (hδ : 0 ≤ δ) :
    0 ≤ xPerturb x δ t := by
  rw [xPerturb_eq]
  exact add_nonneg hx (mul_nonneg hδ (bumpPsi_nonneg t))

theorem zRatio_zero_delta {x t u v : ℝ} :
    zRatio x 0 t u v = zZero x u := by
  simp only [zRatio_eq, xPerturb_eq, yPerturb_eq, zZero_eq, zero_mul, add_zero]

theorem zRatio_at_zero_one_zero {n δ : ℝ} (hn : n ≠ 0) : zRatio n δ 0 1 0 = 1 := by
  rw [zRatio_eq, xPerturb_eq, yPerturb_eq]
  simp [div_self hn]

theorem continuousOn_zRatio_cube {x δ : ℝ} (hx : 0 < x) (hδ : 0 ≤ δ) :
    ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ zRatio x δ p.1 p.2.1 p.2.2) unitCube := by
  have hxcont : Continuous (fun p : ℝ × ℝ × ℝ ↦ xPerturb x δ p.1) := by
    simp only [xPerturb_eq]
    exact continuous_const.add (continuous_const.mul (continuous_bumpPsi.comp continuous_fst))
  have hycont : Continuous (fun p : ℝ × ℝ × ℝ ↦ yPerturb x δ p.2.1 p.2.2) := by
    simp only [yPerturb_eq]
    exact (continuous_const.add (continuous_const.mul (continuous_fst.comp continuous_snd))).add
      (continuous_const.mul (continuous_bumpPsi.comp (continuous_snd.comp continuous_snd)))
  refine ContinuousOn.div hxcont.continuousOn hycont.continuousOn ?_
  intro p hp
  exact (yPerturb_pos hx hδ (mem_unitCube_iff.mp hp).2.1).ne'

/-! ### Measure-theoretic bridge between `cubeMeasure` and triple interval integrals -/

theorem ae_mem_unitIntervalMeasure : ∀ᵐ x ∂unitIntervalMeasure, x ∈ Icc (0 : ℝ) 1 := by
  rw [unitIntervalMeasure_def]
  exact ae_restrict_mem measurableSet_Icc

theorem ae_mem_cubeMeasure : ∀ᵐ p ∂cubeMeasure, p ∈ unitCube := by
  have h1 : ∀ᵐ x ∂unitIntervalMeasure, x ∈ Icc (0 : ℝ) 1 := ae_mem_unitIntervalMeasure
  have hm23 : MeasurableSet {q : ℝ × ℝ | q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1} :=
    measurableSet_Icc.prod measurableSet_Icc
  have h23 : ∀ᵐ q ∂(unitIntervalMeasure.prod unitIntervalMeasure),
      q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 :=
    (Measure.ae_prod_iff_ae_ae hm23).mpr (by
      filter_upwards [h1] with u hu
      filter_upwards [h1] with v hv
      exact ⟨hu, hv⟩)
  have hm123 : MeasurableSet {p : ℝ × ℝ × ℝ | p ∈ unitCube} :=
    measurableSet_Icc.prod (measurableSet_Icc.prod measurableSet_Icc)
  rw [cubeMeasure_def]
  exact (Measure.ae_prod_iff_ae_ae hm123).mpr (by
    filter_upwards [h1] with t ht
    filter_upwards [h23] with q hq
    exact ⟨ht, hq⟩)

theorem intervalIntegral_zero_one_eq_unitIntervalMeasure {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : ℝ → E) :
    (∫ x in (0 : ℝ)..1, f x) = ∫ x, f x ∂unitIntervalMeasure := by
  rw [intervalIntegral.integral_of_le zero_le_one, unitIntervalMeasure_def]
  exact setIntegral_congr_set Ioc_ae_eq_Icc

theorem integrable_cubeMeasure_of_continuousOn {f : ℝ × ℝ × ℝ → ℝ}
    (hf : ContinuousOn f unitCube) : Integrable f cubeMeasure := by
  have h_intOn : IntegrableOn f unitCube (volume.prod (volume.prod volume)) :=
    hf.integrableOn_compact isCompact_unitCube
  have hprod_eq : cubeMeasure = (volume.prod (volume.prod volume)).restrict unitCube := by
    rw [cubeMeasure_def, unitIntervalMeasure_def, Measure.prod_restrict, Measure.prod_restrict,
      unitCube_def]
  rwa [hprod_eq]

/-- Rewrites a product-measure integral over `cubeMeasure` as an iterated triple interval
integral over `[0, 1]^3`. -/
theorem integral_cubeMeasure_eq_triple {f : ℝ × ℝ × ℝ → ℝ}
    (hf : ContinuousOn f unitCube) :
    (∫ p, f p ∂cubeMeasure) =
      ∫ t in (0 : ℝ)..1, ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, f (t, u, v) := by
  have hint_prod : Integrable f cubeMeasure := integrable_cubeMeasure_of_continuousOn hf
  rw [cubeMeasure_def] at hint_prod ⊢
  rw [MeasureTheory.integral_prod _ hint_prod,
    ← intervalIntegral_zero_one_eq_unitIntervalMeasure]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [Set.uIcc_of_le zero_le_one] at ht
  have hcont_t : ContinuousOn (fun q : ℝ × ℝ ↦ f (t, q)) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
    hf.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun q hq ↦ mem_unitCube_iff.mpr ⟨ht, hq.1, hq.2⟩)
  have hint_t : Integrable (fun q : ℝ × ℝ ↦ f (t, q))
      (unitIntervalMeasure.prod unitIntervalMeasure) := by
    have h_intOn : IntegrableOn (fun q : ℝ × ℝ ↦ f (t, q)) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
        (volume.prod volume) := hcont_t.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    have hprod_eq : unitIntervalMeasure.prod unitIntervalMeasure =
        (volume.prod volume).restrict (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := by
      rw [unitIntervalMeasure_def, Measure.prod_restrict]
    rwa [hprod_eq]
  rw [MeasureTheory.integral_prod _ hint_t, ← intervalIntegral_zero_one_eq_unitIntervalMeasure]
  exact intervalIntegral.integral_congr fun u _ ↦
    (intervalIntegral_zero_one_eq_unitIntervalMeasure _).symm

/-! ### Standing density and kernel API -/

theorem IsAdmissibleDensity.contDiffOn {φ : ℝ × ℝ × ℝ → ℝ} (hφ : IsAdmissibleDensity φ) :
    ContDiffOn ℝ (⊤ : ℕ∞) φ unitCube := (isAdmissibleDensity_iff.mp hφ).1

theorem IsAdmissibleDensity.continuousOn {φ : ℝ × ℝ × ℝ → ℝ} (hφ : IsAdmissibleDensity φ) :
    ContinuousOn φ unitCube := hφ.contDiffOn.continuousOn

theorem IsAdmissibleDensity.pos {φ : ℝ × ℝ × ℝ → ℝ} (hφ : IsAdmissibleDensity φ)
    {p : ℝ × ℝ × ℝ} (hp : p ∈ unitCube) : 0 < φ p := (isAdmissibleDensity_iff.mp hφ).2.1 p hp

theorem IsAdmissibleDensity.nonneg {φ : ℝ × ℝ × ℝ → ℝ} (hφ : IsAdmissibleDensity φ)
    {p : ℝ × ℝ × ℝ} (hp : p ∈ unitCube) : 0 ≤ φ p := (hφ.pos hp).le

theorem IsAdmissibleDensity.tripleIntegral_eq_one {φ : ℝ × ℝ × ℝ → ℝ}
    (hφ : IsAdmissibleDensity φ) :
    (∫ t in (0 : ℝ)..1, ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, φ (t, u, v)) = 1 :=
  (isAdmissibleDensity_iff.mp hφ).2.2

theorem IsAdmissibleDensity.integrable_cubeMeasure {φ : ℝ × ℝ × ℝ → ℝ}
    (hφ : IsAdmissibleDensity φ) : Integrable φ cubeMeasure :=
  integrable_cubeMeasure_of_continuousOn hφ.continuousOn

theorem IsAdmissibleDensity.cubeMeasure_integral_eq_one {φ : ℝ × ℝ × ℝ → ℝ}
    (hφ : IsAdmissibleDensity φ) :
    (∫ p, φ p ∂cubeMeasure) = 1 := by
  rw [integral_cubeMeasure_eq_triple hφ.continuousOn, hφ.tripleIntegral_eq_one]

/-- Every admissible density attains a strictly positive uniform lower bound on `[0, 1]^3`. -/
theorem IsAdmissibleDensity.exists_pos_le {φ : ℝ × ℝ × ℝ → ℝ}
    (hφ : IsAdmissibleDensity φ) : ∃ c : ℝ, 0 < c ∧ ∀ p ∈ unitCube, c ≤ φ p := by
  have hne : unitCube.Nonempty :=
    ⟨(0, 0, 0), mem_unitCube_iff.mpr ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩,
      ⟨le_rfl, zero_le_one⟩⟩⟩
  obtain ⟨p₀, hp₀, hmin⟩ := isCompact_unitCube.exists_isMinOn hne hφ.continuousOn
  exact ⟨φ p₀, hφ.pos hp₀, fun p hp ↦ hmin hp⟩

/-- The uniform density `constDensity ≡ 1` is admissible. -/
theorem isAdmissibleDensity_const : IsAdmissibleDensity constDensity := by
  refine isAdmissibleDensity_iff.mpr ⟨?_, fun _ _ ↦ zero_lt_one, ?_⟩
  · have h : constDensity = fun _ ↦ 1 := funext constDensity_apply
    rw [h]
    exact contDiffOn_const
  · simp [constDensity_apply]

/-- Non-constant smooth strictly positive normalized density `1 + (1 / 2) cos(2 π t)`. -/
@[expose] noncomputable def cosineDensity (p : ℝ × ℝ × ℝ) : ℝ :=
  1 + (1 / 2) * Real.cos (2 * Real.pi * p.1)

@[simp]
theorem cosineDensity_apply (p : ℝ × ℝ × ℝ) :
    cosineDensity p = 1 + (1 / 2) * Real.cos (2 * Real.pi * p.1) := rfl

/-- The non-constant cosine density `cosineDensity` is admissible. -/
theorem isAdmissibleDensity_cosine : IsAdmissibleDensity cosineDensity := by
  have hcd : ContDiff ℝ (⊤ : ℕ∞) cosineDensity := by
    unfold cosineDensity
    exact contDiff_const.add
      (contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_fst)))
  refine isAdmissibleDensity_iff.mpr ⟨hcd.contDiffOn, fun p _ ↦ ?_, ?_⟩
  · rw [cosineDensity_apply]
    linarith [Real.neg_one_le_cos (2 * Real.pi * p.1)]
  · simp only [cosineDensity_apply, intervalIntegral.integral_const, sub_zero, one_smul]
    have hi : IntervalIntegrable (fun t : ℝ ↦ (1 / 2) * Real.cos (2 * Real.pi * t)) volume 0 1 :=
      ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).const_mul
        (1 / 2)).intervalIntegrable 0 1
    rw [intervalIntegral.integral_add intervalIntegrable_const hi, intervalIntegral.integral_const,
      sub_zero, one_smul, intervalIntegral.integral_const_mul]
    have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ Real.sin (2 * Real.pi * s) / (2 * Real.pi))
          (Real.cos (2 * Real.pi * t)) t := fun t _ ↦ by
      have hd : HasDerivAt (fun s : ℝ ↦ Real.sin (2 * Real.pi * s))
          (Real.cos (2 * Real.pi * t) * (2 * Real.pi)) t := by
        simpa [Function.comp_def, mul_one] using
          (Real.hasDerivAt_sin (2 * Real.pi * t)).comp t
            ((hasDerivAt_id t).const_mul (2 * Real.pi))
      exact (hd.div_const (2 * Real.pi)).congr_deriv
        (mul_div_cancel_right₀ _ (mul_ne_zero two_ne_zero Real.pi_ne_zero))
    have hcos_int : IntervalIntegrable (fun s : ℝ ↦ Real.cos (2 * Real.pi * s)) volume 0 1 :=
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcos_int]
    simp

theorem IsAdmissibleKernel.contDiff {K : ℝ → ℕ → ℝ → ℝ} (hK : IsAdmissibleKernel K)
    {ε : ℝ} (hε : 0 < ε) {p : ℕ} (hp : 1 ≤ p) : ContDiff ℝ (⊤ : ℕ∞) (K ε p) :=
  (isAdmissibleKernel_iff.mp hK).1 ε hε p hp

theorem IsAdmissibleKernel.continuous {K : ℝ → ℕ → ℝ → ℝ} (hK : IsAdmissibleKernel K)
    {ε : ℝ} (hε : 0 < ε) {p : ℕ} (hp : 1 ≤ p) : Continuous (K ε p) :=
  (hK.contDiff hε hp).continuous

theorem IsAdmissibleKernel.mem_Icc {K : ℝ → ℕ → ℝ → ℝ} (hK : IsAdmissibleKernel K)
    {ε : ℝ} (hε : 0 < ε) {p : ℕ} (hp : 1 ≤ p) (z : ℝ) : K ε p z ∈ Icc (0 : ℝ) 1 :=
  (isAdmissibleKernel_iff.mp hK).2.1 ε hε p hp z

theorem IsAdmissibleKernel.nonneg {K : ℝ → ℕ → ℝ → ℝ} (hK : IsAdmissibleKernel K)
    {ε : ℝ} (hε : 0 < ε) {p : ℕ} (hp : 1 ≤ p) (z : ℝ) : 0 ≤ K ε p z :=
  (hK.mem_Icc hε hp z).1

theorem IsAdmissibleKernel.le_one {K : ℝ → ℕ → ℝ → ℝ} (hK : IsAdmissibleKernel K)
    {ε : ℝ} (hε : 0 < ε) {p : ℕ} (hp : 1 ≤ p) (z : ℝ) : K ε p z ≤ 1 :=
  (hK.mem_Icc hε hp z).2

theorem IsAdmissibleKernel.tendsto_int {K : ℝ → ℕ → ℝ → ℝ} (hK : IsAdmissibleKernel K)
    (k : ℤ) {p : ℕ} (hp : 1 ≤ p) : Tendsto (fun ε ↦ K ε p (k : ℝ)) (𝓝[>] 0) (𝓝 0) :=
  (isAdmissibleKernel_iff.mp hK).2.2.1 k p hp

theorem IsAdmissibleKernel.tendsto_not_int {K : ℝ → ℕ → ℝ → ℝ} (hK : IsAdmissibleKernel K)
    {z : ℝ} (hz : ∀ k : ℤ, z ≠ (k : ℝ)) {p : ℕ} (hp : 1 ≤ p) :
    Tendsto (fun ε ↦ K ε p z) (𝓝[>] 0) (𝓝 1) :=
  (isAdmissibleKernel_iff.mp hK).2.2.2 z hz p hp

/-! ### Verification and refutation of concrete kernels from Section 1.3 -/

theorem sineKernel_mem_Icc {ε : ℝ} (hε : 0 < ε) (p : ℕ) (z : ℝ) :
    sineKernel ε p z ∈ Icc (0 : ℝ) 1 := by
  rw [sineKernel_eq]
  have hs : 0 ≤ (Real.sin (Real.pi * z)) ^ 2 := sq_nonneg _
  have hden : 0 < (Real.sin (Real.pi * z)) ^ 2 + ε := by linarith
  have hq0 : 0 ≤ (Real.sin (Real.pi * z)) ^ 2 / ((Real.sin (Real.pi * z)) ^ 2 + ε) :=
    div_nonneg hs hden.le
  have hq1 : (Real.sin (Real.pi * z)) ^ 2 / ((Real.sin (Real.pi * z)) ^ 2 + ε) ≤ 1 :=
    (div_le_one hden).mpr (by linarith)
  exact ⟨pow_nonneg hq0 p, pow_le_one₀ hq0 hq1⟩

theorem sineKernel_nonneg {ε : ℝ} (hε : 0 < ε) (p : ℕ) (z : ℝ) : 0 ≤ sineKernel ε p z :=
  (sineKernel_mem_Icc hε p z).1

theorem sineKernel_le_one {ε : ℝ} (hε : 0 < ε) (p : ℕ) (z : ℝ) : sineKernel ε p z ≤ 1 :=
  (sineKernel_mem_Icc hε p z).2

theorem sineKernel_at_int (ε : ℝ) (k : ℤ) {p : ℕ} (hp : 1 ≤ p) :
    sineKernel ε p (k : ℝ) = 0 := by
  rw [sineKernel_eq, mul_comm Real.pi (k : ℝ), Real.sin_int_mul_pi]
  have hp0 : p ≠ 0 := Nat.ne_zero_of_lt hp
  simp [zero_pow hp0]

theorem contDiff_sineKernel {ε : ℝ} (hε : 0 < ε) (p : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (sineKernel ε p) := by
  have h : sineKernel ε p =
      fun z : ℝ ↦ ((Real.sin (Real.pi * z)) ^ 2 / ((Real.sin (Real.pi * z)) ^ 2 + ε)) ^ p :=
    funext (sineKernel_eq ε p)
  rw [h]
  have hnum : ContDiff ℝ (⊤ : ℕ∞) (fun z : ℝ ↦ (Real.sin (Real.pi * z)) ^ 2) :=
    (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).pow 2
  have hden : ContDiff ℝ (⊤ : ℕ∞) (fun z : ℝ ↦ (Real.sin (Real.pi * z)) ^ 2 + ε) :=
    hnum.add contDiff_const
  exact (hnum.div hden fun z ↦ by positivity).pow p

theorem sin_pi_sq_pos_of_not_int {z : ℝ} (hz : ∀ k : ℤ, z ≠ (k : ℝ)) :
    0 < (Real.sin (Real.pi * z)) ^ 2 := by
  refine sq_pos_of_ne_zero ?_
  intro hsin
  obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hsin
  exact hz k (mul_left_cancel₀ Real.pi_ne_zero (by linarith))

/-- The canonical sine kernel `sineKernel` satisfies all standing kernel hypotheses. -/
theorem isAdmissibleKernel_sine : IsAdmissibleKernel sineKernel := by
  refine isAdmissibleKernel_iff.mpr
    ⟨fun ε hε p _ ↦ contDiff_sineKernel hε p, fun ε hε p _ z ↦ sineKernel_mem_Icc hε p z,
      ?_, ?_⟩
  · intro k p hp
    exact tendsto_const_nhds.congr fun ε ↦ (sineKernel_at_int ε k hp).symm
  · intro z hz p _
    have hs : 0 < (Real.sin (Real.pi * z)) ^ 2 := sin_pi_sq_pos_of_not_int hz
    have hden_t : Tendsto (fun ε : ℝ ↦ (Real.sin (Real.pi * z)) ^ 2 + ε) (𝓝[>] 0)
        (𝓝 ((Real.sin (Real.pi * z)) ^ 2 + 0)) :=
      tendsto_const_nhds.add continuousWithinAt_id.tendsto
    have hbase : Tendsto
        (fun ε : ℝ ↦ (Real.sin (Real.pi * z)) ^ 2 / ((Real.sin (Real.pi * z)) ^ 2 + ε))
        (𝓝[>] 0) (𝓝 1) := by
      have hdiv := (tendsto_const_nhds (x := (Real.sin (Real.pi * z)) ^ 2)).div hden_t
        (by linarith)
      rwa [add_zero, div_self hs.ne'] at hdiv
    simpa only [sineKernel_eq, one_pow] using hbase.pow p

theorem modifiedGaussianKernel_mem_Icc {ε : ℝ} (hε : 0 < ε) (p : ℕ) (z : ℝ) :
    modifiedGaussianKernel ε p z ∈ Icc (0 : ℝ) 1 := by
  rw [modifiedGaussianKernel_eq]
  have harg : 0 ≤ (Real.sin (Real.pi * z)) ^ 2 / ε := div_nonneg (sq_nonneg _) hε.le
  have hexp_le : Real.exp (-((Real.sin (Real.pi * z)) ^ 2 / ε)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr harg)
  have hexp_pos : 0 < Real.exp (-((Real.sin (Real.pi * z)) ^ 2 / ε)) := Real.exp_pos _
  exact ⟨sub_nonneg.mpr hexp_le, by linarith⟩

theorem modifiedGaussianKernel_at_int (ε : ℝ) (p : ℕ) (k : ℤ) :
    modifiedGaussianKernel ε p (k : ℝ) = 0 := by
  rw [modifiedGaussianKernel_eq, mul_comm Real.pi (k : ℝ), Real.sin_int_mul_pi]
  simp

theorem contDiff_modifiedGaussianKernel (ε : ℝ) (p : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (modifiedGaussianKernel ε p) := by
  have h : modifiedGaussianKernel ε p =
      fun z : ℝ ↦ 1 - Real.exp (-((Real.sin (Real.pi * z)) ^ 2 / ε)) :=
    funext (modifiedGaussianKernel_eq ε p)
  rw [h]
  have hsin : ContDiff ℝ (⊤ : ℕ∞) (fun z : ℝ ↦ (Real.sin (Real.pi * z)) ^ 2) :=
    (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).pow 2
  exact contDiff_const.sub (((hsin.div_const ε).neg).exp)

/-- The modified Gaussian kernel `1 - exp(-sin^2(π z)/ε)` satisfies all standing kernel
hypotheses. -/
theorem isAdmissibleKernel_gaussian : IsAdmissibleKernel modifiedGaussianKernel := by
  refine isAdmissibleKernel_iff.mpr
    ⟨fun ε _ p _ ↦ contDiff_modifiedGaussianKernel ε p,
      fun ε hε p _ z ↦ modifiedGaussianKernel_mem_Icc hε p z, ?_, ?_⟩
  · intro k p _
    exact tendsto_const_nhds.congr fun ε ↦ (modifiedGaussianKernel_at_int ε p k).symm
  · intro z hz p _
    have hs : 0 < (Real.sin (Real.pi * z)) ^ 2 := sin_pi_sq_pos_of_not_int hz
    have hdiv : Tendsto (fun ε : ℝ ↦ (Real.sin (Real.pi * z)) ^ 2 / ε) (𝓝[>] 0) atTop :=
      Tendsto.const_mul_atTop hs tendsto_inv_nhdsGT_zero
    have hexp : Tendsto (fun ε : ℝ ↦ Real.exp (-((Real.sin (Real.pi * z)) ^ 2 / ε)))
        (𝓝[>] 0) (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hdiv)
    simpa only [modifiedGaussianKernel_eq, sub_zero] using tendsto_const_nhds.sub hexp

theorem singularExpKernel_mem_Icc {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 < ε) (z : ℝ) :
    singularExpKernel C ε z ∈ Icc (0 : ℝ) 1 := by
  rw [singularExpKernel_eq]
  split_ifs with h
  · exact ⟨le_rfl, zero_le_one⟩
  · have hden : 0 < ε * (Real.sin (Real.pi * z)) ^ 2 := mul_pos hε (sq_pos_of_ne_zero h)
    exact ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg hC hden.le))⟩

theorem singularExpKernel_at_int (C ε : ℝ) (k : ℤ) :
    singularExpKernel C ε (k : ℝ) = 0 := by
  rw [singularExpKernel_eq, mul_comm Real.pi (k : ℝ), Real.sin_int_mul_pi]
  simp

/-- The singular exponential kernel `exp(-C / (ε sin^2(π z)))` converges to `0` everywhere
(including non-integers) as `ε → 0⁺` when `C > 0`. -/
theorem singularExpKernel_tendsto_zero {C : ℝ} (hC : 0 < C) (z : ℝ) :
    Tendsto (fun ε ↦ singularExpKernel C ε z) (𝓝[>] 0) (𝓝 0) := by
  by_cases hz : Real.sin (Real.pi * z) = 0
  · simp [singularExpKernel_eq, hz]
  · have hs : 0 < (Real.sin (Real.pi * z)) ^ 2 := sq_pos_of_ne_zero hz
    have hdiv : Tendsto (fun ε : ℝ ↦ C / (ε * (Real.sin (Real.pi * z)) ^ 2)) (𝓝[>] 0) atTop := by
      have hmul : Tendsto (fun ε : ℝ ↦ (C / (Real.sin (Real.pi * z)) ^ 2) * ε⁻¹)
          (𝓝[>] 0) atTop :=
        Tendsto.const_mul_atTop (div_pos hC hs) tendsto_inv_nhdsGT_zero
      exact hmul.congr fun ε ↦ by ring
    have hexp : Tendsto (fun ε : ℝ ↦ Real.exp (-(C / (ε * (Real.sin (Real.pi * z)) ^ 2))))
        (𝓝[>] 0) (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hdiv)
    simpa only [singularExpKernel_eq, ite_eq_right_iff.mpr fun h ↦ (hz h).elim] using hexp

private theorem half_ne_int (k : ℤ) : (1 / 2 : ℝ) ≠ (k : ℝ) := by
  intro hk
  have h2 : (2 : ℝ) * (k : ℝ) = 1 := by linarith
  have h2z : (2 * k : ℤ) = 1 := by exact_mod_cast h2
  omega

/-- For `C > 0`, `singularExpKernel C` fails kernel admissibility at `z = 1 / 2`. -/
theorem singularExpKernel_not_admissible {C : ℝ} (hC : 0 < C) :
    ¬ IsAdmissibleKernel (fun ε _ z ↦ singularExpKernel C ε z) := fun hK ↦
  one_ne_zero (tendsto_nhds_unique (hK.tendsto_not_int half_ne_int le_rfl)
    (singularExpKernel_tendsto_zero hC (1 / 2)))

/-- For `C > 0`, `singularExpKernelRaw C` fails kernel admissibility at `z = 1 / 2`. -/
theorem singularExpKernelRaw_not_admissible {C : ℝ} (hC : 0 < C) :
    ¬ IsAdmissibleKernel (fun ε _ z ↦ singularExpKernelRaw C ε z) := by
  intro hK
  have hsin : Real.sin (Real.pi * (1 / 2)) ≠ 0 := by
    rw [show Real.pi * (1 / 2) = Real.pi / 2 by ring, Real.sin_pi_div_two]
    exact one_ne_zero
  have h0 : Tendsto (fun ε ↦ singularExpKernelRaw C ε (1 / 2)) (𝓝[>] 0) (𝓝 0) := by
    have heq : (fun ε ↦ singularExpKernelRaw C ε (1 / 2)) =
        fun ε ↦ singularExpKernel C ε (1 / 2) := by
      ext ε
      rw [singularExpKernelRaw_eq, singularExpKernel_eq,
        ite_eq_right_iff.mpr fun h ↦ (hsin h).elim]
    rw [heq]
    exact singularExpKernel_tendsto_zero hC (1 / 2)
  exact one_ne_zero (tendsto_nhds_unique (hK.tendsto_not_int half_ne_int le_rfl) h0)

/-- The inverse polynomial kernel equals `1` at every integer `k ∈ ℤ`. -/
theorem inversePolyKernel_at_int (ε : ℝ) {p : ℕ} (hp : 1 ≤ p) (k : ℤ) :
    inversePolyKernel ε p (k : ℝ) = 1 := by
  rw [inversePolyKernel_eq, mul_comm Real.pi (k : ℝ), Real.sin_int_mul_pi]
  have hp0 : p ≠ 0 := Nat.ne_zero_of_lt hp
  simp [zero_pow hp0]

/-- The inverse polynomial kernel converges to `0` as `ε → 0⁺` at every non-integer `z ∉ ℤ`. -/
theorem inversePolyKernel_tendsto_zero {z : ℝ} (hz : ∀ k : ℤ, z ≠ (k : ℝ)) {p : ℕ}
    (hp : 1 ≤ p) :
    Tendsto (fun ε ↦ inversePolyKernel ε p z) (𝓝[>] 0) (𝓝 0) := by
  have hs : 0 < (Real.sin (Real.pi * z)) ^ 2 := sin_pi_sq_pos_of_not_int hz
  have hdiv : Tendsto (fun ε : ℝ ↦ (Real.sin (Real.pi * z)) ^ 2 / ε) (𝓝[>] 0) atTop :=
    Tendsto.const_mul_atTop hs tendsto_inv_nhdsGT_zero
  have hp0 : p ≠ 0 := Nat.ne_zero_of_lt hp
  have hpow : Tendsto (fun ε : ℝ ↦ ((Real.sin (Real.pi * z)) ^ 2 / ε) ^ p) (𝓝[>] 0) atTop :=
    (tendsto_pow_atTop hp0).comp hdiv
  have hden : Tendsto (fun ε : ℝ ↦ 1 + ((Real.sin (Real.pi * z)) ^ 2 / ε) ^ p) (𝓝[>] 0) atTop :=
    tendsto_const_nhds.add_atTop hpow
  have hcomp :
      Tendsto (fun ε : ℝ ↦ (1 + ((Real.sin (Real.pi * z)) ^ 2 / ε) ^ p)⁻¹) (𝓝[>] 0) (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hden
  simpa only [inversePolyKernel_eq, one_div] using hcomp

/-- `inversePolyKernel` fails kernel admissibility (tending to `0` instead of `1` at `1 / 2`). -/
theorem inversePolyKernel_not_admissible : ¬ IsAdmissibleKernel inversePolyKernel := fun hK ↦
  one_ne_zero (tendsto_nhds_unique (hK.tendsto_not_int half_ne_int le_rfl)
    (inversePolyKernel_tendsto_zero half_ne_int le_rfl))

/-- The reflected inverse polynomial kernel `1 - inversePolyKernel ε p z` is admissible. -/
theorem one_sub_inversePolyKernel_isAdmissible :
    IsAdmissibleKernel (fun ε p z ↦ 1 - inversePolyKernel ε p z) := by
  refine isAdmissibleKernel_iff.mpr
    ⟨fun ε hε p _ ↦ ?_, fun ε hε p _ z ↦ ?_, fun k p hp ↦ ?_, fun z hz p hp ↦ ?_⟩
  · have h : (fun z : ℝ ↦ 1 - inversePolyKernel ε p z) =
        fun z : ℝ ↦ 1 - 1 / (1 + ((Real.sin (Real.pi * z)) ^ 2 / ε) ^ p) := by
      ext z
      rw [inversePolyKernel_eq]
    rw [h]
    have hsin : ContDiff ℝ (⊤ : ℕ∞) (fun z : ℝ ↦ (Real.sin (Real.pi * z)) ^ 2) :=
      (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).pow 2
    have hden : ContDiff ℝ (⊤ : ℕ∞)
        (fun z : ℝ ↦ 1 + ((Real.sin (Real.pi * z)) ^ 2 / ε) ^ p) :=
      contDiff_const.add ((hsin.div_const ε).pow p)
    exact contDiff_const.sub (contDiff_const.div hden fun z ↦ by positivity)
  · rw [inversePolyKernel_eq]
    have hpow : 0 ≤ ((Real.sin (Real.pi * z)) ^ 2 / ε) ^ p := by positivity
    have hden : 0 < 1 + ((Real.sin (Real.pi * z)) ^ 2 / ε) ^ p := by linarith
    have h0 : 0 ≤ 1 / (1 + ((Real.sin (Real.pi * z)) ^ 2 / ε) ^ p) := by positivity
    have h1 : 1 / (1 + ((Real.sin (Real.pi * z)) ^ 2 / ε) ^ p) ≤ 1 :=
      (div_le_one hden).mpr (by linarith)
    exact ⟨by linarith, by linarith⟩
  · exact tendsto_const_nhds.congr fun ε ↦ by rw [inversePolyKernel_at_int ε hp k, sub_self]
  · simpa using tendsto_const_nhds.sub (inversePolyKernel_tendsto_zero hz hp)

/-! ### Properties of `P(n)` and joint non-vacuity -/

theorem smoothPrimeIndicator_eq_cubeMeasure {φ : ℝ × ℝ × ℝ → ℝ} {K : ℝ → ℕ → ℝ → ℝ}
    {δ ε : ℝ} {p : ℕ} {x : ℝ} (hφ : ContinuousOn φ unitCube)
    (hK : Continuous (K ε p)) (hx : 0 < x) (hδ : 0 ≤ δ) :
    smoothPrimeIndicator φ K δ ε p x =
      ∫ q, φ q * K ε p (zRatio x δ q.1 q.2.1 q.2.2) ∂cubeMeasure := by
  rw [smoothPrimeIndicator_eq]
  exact (integral_cubeMeasure_eq_triple
    (hφ.mul (hK.comp_continuousOn (continuousOn_zRatio_cube hx hδ)))).symm

/-- Lower bound on `∫ q, f q ∂cubeMeasure` from a uniform lower bound `c` on a sub-box
`[a₁, b₁] × [a₂, b₂] × [a₃, b₃] ⊆ [0, 1]^3`, for `f ≥ 0` continuous on `[0, 1]^3`. -/
theorem integral_cubeMeasure_ge_box {f : ℝ × ℝ × ℝ → ℝ}
    (hf : ContinuousOn f unitCube) (hf_nonneg : ∀ q ∈ unitCube, 0 ≤ f q)
    {a₁ b₁ a₂ b₂ a₃ b₃ c : ℝ}
    (ha₁ : 0 ≤ a₁) (hab₁ : a₁ ≤ b₁) (hb₁ : b₁ ≤ 1)
    (ha₂ : 0 ≤ a₂) (hab₂ : a₂ ≤ b₂) (hb₂ : b₂ ≤ 1)
    (ha₃ : 0 ≤ a₃) (hab₃ : a₃ ≤ b₃) (hb₃ : b₃ ≤ 1)
    (hc : ∀ q ∈ Icc a₁ b₁ ×ˢ Icc a₂ b₂ ×ˢ Icc a₃ b₃, c ≤ f q) :
    c * ((b₁ - a₁) * ((b₂ - a₂) * (b₃ - a₃))) ≤ ∫ q, f q ∂cubeMeasure := by
  let B : Set (ℝ × ℝ × ℝ) := Icc a₁ b₁ ×ˢ Icc a₂ b₂ ×ˢ Icc a₃ b₃
  have hB_meas : MeasurableSet B :=
    measurableSet_Icc.prod (measurableSet_Icc.prod measurableSet_Icc)
  have hint_f : Integrable f cubeMeasure := integrable_cubeMeasure_of_continuousOn hf
  have hmono : ∫ q in B, f q ∂cubeMeasure ≤ ∫ q, f q ∂cubeMeasure :=
    setIntegral_le_integral hint_f (ae_mem_cubeMeasure.mono hf_nonneg)
  have hset_ge : ∫ q in B, c ∂cubeMeasure ≤ ∫ q in B, f q ∂cubeMeasure :=
    setIntegral_mono_on (integrableOn_const (hs := measure_ne_top _ _))
      hint_f.integrableOn hB_meas hc
  have hm : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ 1 →
      unitIntervalMeasure (Icc a b) = ENNReal.ofReal (b - a) := fun {a b} ha _ hb ↦ by
    have hsub : Icc a b ⊆ Icc (0 : ℝ) 1 := fun x hx ↦ ⟨ha.trans hx.1, hx.2.trans hb⟩
    rw [unitIntervalMeasure_def, Measure.restrict_apply measurableSet_Icc,
      inter_eq_left.mpr hsub, Real.volume_Icc]
  have hprod : cubeMeasure B =
      unitIntervalMeasure (Icc a₁ b₁) *
        (unitIntervalMeasure (Icc a₂ b₂) * unitIntervalMeasure (Icc a₃ b₃)) := by
    rw [cubeMeasure_def, Measure.prod_prod, Measure.prod_prod]
  have hB_vol : cubeMeasure.real B = (b₁ - a₁) * ((b₂ - a₂) * (b₃ - a₃)) := by
    rw [Measure.real, hprod, hm ha₁ hab₁ hb₁, hm ha₂ hab₂ hb₂, hm ha₃ hab₃ hb₃,
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sub_nonneg.mpr hab₁),
      ENNReal.toReal_ofReal (sub_nonneg.mpr hab₂), ENNReal.toReal_ofReal (sub_nonneg.mpr hab₃)]
  have hconst_eq : (∫ q in B, c ∂cubeMeasure) = c * ((b₁ - a₁) * ((b₂ - a₂) * (b₃ - a₃))) := by
    rw [setIntegral_const, smul_eq_mul, hB_vol, mul_comm]
  linarith

/-- For any admissible density and kernel, `P(x) ∈ [0, 1]` for all `x > 0`. -/
theorem smoothPrimeIndicator_mem_Icc {φ : ℝ × ℝ × ℝ → ℝ} {K : ℝ → ℕ → ℝ → ℝ}
    (hφ : IsAdmissibleDensity φ) (hK : IsAdmissibleKernel K)
    {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) {p : ℕ} (hp : 1 ≤ p) {x : ℝ} (hx : 0 < x) :
    smoothPrimeIndicator φ K δ ε p x ∈ Icc (0 : ℝ) 1 := by
  rw [smoothPrimeIndicator_eq_cubeMeasure hφ.continuousOn (hK.continuous hε hp) hx hδ.le]
  have hint_prod : Integrable (fun q : ℝ × ℝ × ℝ ↦ φ q * K ε p (zRatio x δ q.1 q.2.1 q.2.2))
      cubeMeasure := integrable_cubeMeasure_of_continuousOn (hφ.continuousOn.mul
    ((hK.continuous hε hp).comp_continuousOn (continuousOn_zRatio_cube hx hδ.le)))
  refine ⟨integral_nonneg_of_ae (ae_mem_cubeMeasure.mono fun q hq ↦
    mul_nonneg (hφ.nonneg hq) (hK.nonneg hε hp _)), ?_⟩
  calc
    ∫ q, φ q * K ε p (zRatio x δ q.1 q.2.1 q.2.2) ∂cubeMeasure
        ≤ ∫ q, φ q ∂cubeMeasure :=
      integral_mono_ae hint_prod hφ.integrable_cubeMeasure
        (ae_mem_cubeMeasure.mono fun q hq ↦ mul_le_of_le_one_right (hφ.nonneg hq)
          (hK.le_one hε hp _))
    _ = 1 := hφ.cubeMeasure_integral_eq_one

theorem smoothPrimeIndicator_nonneg {φ : ℝ × ℝ × ℝ → ℝ} {K : ℝ → ℕ → ℝ → ℝ}
    (hφ : IsAdmissibleDensity φ) (hK : IsAdmissibleKernel K)
    {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) {p : ℕ} (hp : 1 ≤ p) {x : ℝ} (hx : 0 < x) :
    0 ≤ smoothPrimeIndicator φ K δ ε p x :=
  (smoothPrimeIndicator_mem_Icc hφ hK hδ hε hp hx).1

theorem smoothPrimeIndicator_le_one {φ : ℝ × ℝ × ℝ → ℝ} {K : ℝ → ℕ → ℝ → ℝ}
    (hφ : IsAdmissibleDensity φ) (hK : IsAdmissibleKernel K)
    {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) {p : ℕ} (hp : 1 ≤ p) {x : ℝ} (hx : 0 < x) :
    smoothPrimeIndicator φ K δ ε p x ≤ 1 :=
  (smoothPrimeIndicator_mem_Icc hφ hK hδ hε hp hx).2

/-- For `n = 4` and any admissible kernel with `K ε p 2 < 1`, the prime indicator satisfies
`P(4) < 1`. -/
theorem smoothPrimeIndicator_four_lt_one {φ : ℝ × ℝ × ℝ → ℝ} {K : ℝ → ℕ → ℝ → ℝ}
    (hφ : IsAdmissibleDensity φ) (hK : IsAdmissibleKernel K)
    {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) {p : ℕ} (hp : 1 ≤ p)
    (hK2 : K ε p 2 < 1) :
    smoothPrimeIndicator φ K δ ε p 4 < 1 := by
  let g : ℝ × ℝ × ℝ → ℝ := fun q ↦ φ q * (1 - K ε p (zRatio 4 δ q.1 q.2.1 q.2.2))
  have hg_cont : ContinuousOn g unitCube :=
    hφ.continuousOn.mul (continuousOn_const.sub
      ((hK.continuous hε hp).comp_continuousOn (continuousOn_zRatio_cube (by norm_num) hδ.le)))
  have h0_mem : (0, 0, 0) ∈ unitCube := by simp
  have hz0 : zRatio 4 δ 0 0 0 = 2 := by
    simp [zRatio_eq, xPerturb_eq, yPerturb_eq]
    norm_num
  have hg0 : 0 < g (0, 0, 0) := by
    dsimp [g]; rw [hz0]; exact mul_pos (hφ.pos h0_mem) (sub_pos.mpr hK2)
  have hev : ∀ᶠ q in 𝓝[unitCube] (0, 0, 0), g (0, 0, 0) / 2 ≤ g q :=
    (hg_cont (0, 0, 0) h0_mem).eventually (Ici_mem_nhds (half_lt_self hg0))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨r, hr0, hr_sub⟩ := hev
  let s : ℝ := min (1 / 2) (r / 4)
  have hs0 : 0 < s := lt_min (by norm_num) (by positivity)
  have hs1 : s ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hg_nonneg : ∀ q ∈ unitCube, 0 ≤ g q := fun q hq ↦
    mul_nonneg (hφ.nonneg hq) (sub_nonneg.mpr (hK.le_one hε hp _))
  have hg_box : ∀ q ∈ Icc (0 : ℝ) s ×ˢ Icc (0 : ℝ) s ×ˢ Icc (0 : ℝ) s, g (0, 0, 0) / 2 ≤ g q := by
    intro q ⟨⟨hq10, hq1s⟩, ⟨hq20, hq2s⟩, ⟨hq30, hq3s⟩⟩
    have hq_cube : q ∈ unitCube := mem_unitCube_iff.mpr
      ⟨⟨hq10, hq1s.trans hs1⟩, ⟨hq20, hq2s.trans hs1⟩, ⟨hq30, hq3s.trans hs1⟩⟩
    have hbd : ∀ {t : ℝ}, 0 ≤ t → t ≤ s → dist t 0 < r := fun ht0 hts ↦ by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg ht0]
      exact hts.trans_lt ((min_le_right _ _).trans_lt (by linarith))
    have hq_dist : dist q (0, 0, 0) < r := by
      simp only [Prod.dist_eq, max_lt_iff]
      exact ⟨hbd hq10 hq1s, hbd hq20 hq2s, hbd hq30 hq3s⟩
    exact hr_sub hq_dist hq_cube
  have hint_g_pos : 0 < ∫ q, g q ∂cubeMeasure := by
    have hle := integral_cubeMeasure_ge_box hg_cont hg_nonneg le_rfl hs0.le hs1
      le_rfl hs0.le hs1 le_rfl hs0.le hs1 hg_box
    exact lt_of_lt_of_le (by positivity : 0 < (g (0, 0, 0) / 2) * ((s - 0) * ((s - 0) * (s -
      0)))) hle
  have hfK_cont : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ φ q * K ε p (zRatio 4 δ q.1 q.2.1 q.2.2))
      unitCube :=
    hφ.continuousOn.mul ((hK.continuous hε hp).comp_continuousOn (continuousOn_zRatio_cube
      (by norm_num) hδ.le))
  have hint_eq : (∫ q, g q ∂cubeMeasure) = 1 - smoothPrimeIndicator φ K δ ε p 4 := by
    have heq_fun : g = fun q ↦ φ q - φ q * K ε p (zRatio 4 δ q.1 q.2.1 q.2.2) := by
      ext q; dsimp [g]; ring
    rw [heq_fun, integral_sub hφ.integrable_cubeMeasure
      (integrable_cubeMeasure_of_continuousOn hfK_cont), hφ.cubeMeasure_integral_eq_one,
      smoothPrimeIndicator_eq_cubeMeasure hφ.continuousOn (hK.continuous hε hp)
        (by norm_num) hδ.le]
  linarith

/-- For the sine kernel `sineKernel`, `P(4) < 1` for all `δ > 0`, `ε > 0`, and `p ≥ 1`. -/
theorem smoothPrimeIndicator_sine_four_lt_one {φ : ℝ × ℝ × ℝ → ℝ}
    (hφ : IsAdmissibleDensity φ) {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε)
    {p : ℕ} (hp : 1 ≤ p) :
    smoothPrimeIndicator φ sineKernel δ ε p 4 < 1 :=
  smoothPrimeIndicator_four_lt_one hφ isAdmissibleKernel_sine hδ hε hp
    (by simpa using (sineKernel_at_int ε 2 hp).trans_lt zero_lt_one)

/-- For the modified Gaussian kernel, `P(4) < 1` for all `δ > 0`, `ε > 0`, and `p : ℕ`. -/
theorem smoothPrimeIndicator_gaussian_four_lt_one {φ : ℝ × ℝ × ℝ → ℝ}
    (hφ : IsAdmissibleDensity φ) {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) (p : ℕ) :
    smoothPrimeIndicator φ modifiedGaussianKernel δ ε p 4 < 1 := by
  have h1 : smoothPrimeIndicator φ modifiedGaussianKernel δ ε 1 4 < 1 :=
    smoothPrimeIndicator_four_lt_one hφ isAdmissibleKernel_gaussian hδ hε le_rfl
      (by simpa using (modifiedGaussianKernel_at_int ε 1 2).trans_lt zero_lt_one)
  simpa [smoothPrimeIndicator_eq, modifiedGaussianKernel_eq] using h1

/-- For any admissible density and kernel, `P(4) < 1` for sufficiently small `ε > 0`. -/
theorem smoothPrimeIndicator_four_lt_one_eventually {φ : ℝ × ℝ × ℝ → ℝ}
    {K : ℝ → ℕ → ℝ → ℝ} (hφ : IsAdmissibleDensity φ) (hK : IsAdmissibleKernel K)
    {δ : ℝ} (hδ : 0 < δ) {p : ℕ} (hp : 1 ≤ p) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), smoothPrimeIndicator φ K δ ε p 4 < 1 := by
  filter_upwards [self_mem_nhdsWithin,
    (hK.tendsto_int 2 hp).eventually (gt_mem_nhds zero_lt_one)] with ε hε hK2
  exact smoothPrimeIndicator_four_lt_one hφ hK hδ hε hp (by simpa using hK2)

/-- Joint non-vacuity: the standing density and kernel hypotheses are jointly inhabited by
`(constDensity, sineKernel)`. -/
theorem standingHypotheses_nonempty :
    ∃ φ : ℝ × ℝ × ℝ → ℝ, ∃ K : ℝ → ℕ → ℝ → ℝ,
      IsAdmissibleDensity φ ∧ IsAdmissibleKernel K :=
  ⟨constDensity, sineKernel, isAdmissibleDensity_const, isAdmissibleKernel_sine⟩

/-- Joint non-vacuity: the standing density and kernel hypotheses are jointly inhabited by
`(cosineDensity, modifiedGaussianKernel)`. -/
theorem standingHypotheses_nonempty_gaussian :
    ∃ φ : ℝ × ℝ × ℝ → ℝ, ∃ K : ℝ → ℕ → ℝ → ℝ,
      IsAdmissibleDensity φ ∧ IsAdmissibleKernel K :=
  ⟨cosineDensity, modifiedGaussianKernel, isAdmissibleDensity_cosine,
    isAdmissibleKernel_gaussian⟩

end

end Papers.arxiv_2504_14414
