module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xavier Tolsa, "Riesz transforms and the
   BAUPP and BWGL criteria for uniform rectifiability", arXiv:2509.26547v1,
   https://arxiv.org/abs/2509.26547v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_26547.Theorem1

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Def
import TauCeti.MeasureTheory.Measure.Dirac

/-!
# Positive-Diameter Non-Vacuity and Source Discrepancy Counterexamples (`arXiv:2509.26547`)

Provides an unconditional positive-diameter $n = 0$ instantiation of `theorem1` with nonzero
truncated Riesz transform (`hasBWGL_three_point_zero`), together with formal Lean 4 counterexamples
for the two source discrepancies documented in `README.md#formalization-notes`.

## Main declarations

* `Papers.«arxiv-2509.26547».hasBWGL_three_point_zero`: unconditional positive-diameter
  ($\mathrm{diam} = 100$) non-vacuity witness in dimension $n = 0$ with nonzero $0$-Riesz transform.
* `Papers.«arxiv-2509.26547».erratum_constant_one_bwgl_counterexample`: disproof showing literal
  constant-$1$ `BWGL` fails while literal constant-$1$ `BAUPP` and `0`-ADR + $L^2$-Riesz hold on
  $\delta_0 + \delta_{e_0} + \delta_{100 e_0}$.
* `Papers.«arxiv-2509.26547».erratum_parallelHyperplanePair_baup_not_bwgl`: disproof showing
  `IsBAUPAt` holds while single-plane `IsBWGLAt` fails on `parallelHyperplanePair 1` at
  $(0, 3, 1/20)$.

## Source correspondence

* `BAUP-BWGL.tex` (`arXiv:2509.26547`, Section 1 lines 311, 315,
  329, 341–344 and Section 2 lines 365–377).

## Formalization notes

See `README.md#formalization-notes` Items 1 and 2.
-/

public section

open Set Filter Metric MeasureTheory Measure
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace Papers.arxiv_2509_26547

private lemma single_zero_dist_eq (a b : ℝ) :
    dist (EuclideanSpace.single (0 : Fin 1) a) (EuclideanSpace.single (0 : Fin 1) b) = |a - b| := by
  rw [dist_eq_norm, show EuclideanSpace.single (0 : Fin 1) a - EuclideanSpace.single (0 : Fin 1) b =
    EuclideanSpace.single (0 : Fin 1) (a - b) by
      ext i; simp [EuclideanSpace.single]; split_ifs <;> ring,
    PiLp.norm_single, Real.norm_eq_abs]

private lemma threePointZero_support_eq :
    (Measure.dirac (0 : Euc 0) +
      Measure.dirac (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) +
      Measure.dirac (EuclideanSpace.single (0 : Fin 1) (100 : ℝ))).support =
      ({0, EuclideanSpace.single (0 : Fin 1) (1 : ℝ),
        EuclideanSpace.single (0 : Fin 1) (100 : ℝ)} : Set (Euc 0)) := by
  simp only [Measure.support_add, Measure.support_dirac, isClosed_singleton.closure_eq]
  ext x
  simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_insert_iff]
  tauto

private lemma threePointZero_isADRegular :
    let μ : Measure (Euc 0) :=
      Measure.dirac 0 + Measure.dirac (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) +
        Measure.dirac (EuclideanSpace.single (0 : Fin 1) (100 : ℝ))
    IsADRegularMeasureWith 0 3 μ := by
  intro μ
  have hsupp : μ.support = {0, EuclideanSpace.single (0 : Fin 1) (1 : ℝ),
      EuclideanSpace.single (0 : Fin 1) (100 : ℝ)} := threePointZero_support_eq
  have hfin : IsFiniteMeasureOnCompacts μ := inferInstance
  rw [isADRegularMeasureWith_iff]
  refine ⟨hfin, by norm_num, ⟨0, hsupp ▸ Set.mem_insert _ _⟩, ?_, fun h ↦ by omega, ?_⟩
  · rw [hsupp]
    simp [μ]
  · intro x hx r hr _
    rw [hsupp] at hx
    have hlo : ENNReal.ofReal ((3 : ℝ)⁻¹ * r ^ 0) ≤ 1 := by norm_num
    have hdirac_one : (1 : ℝ≥0∞) ≤ μ (Metric.ball x r) := by
      have hxB : x ∈ Metric.ball x r := Metric.mem_ball_self hr
      rcases hx with rfl | rfl | rfl
      · exact le_trans (by simp [Measure.dirac_apply' _ measurableSet_ball, hxB])
          (le_add_of_le_left le_self_add)
      · exact le_trans (by simp [Measure.dirac_apply' _ measurableSet_ball, hxB])
          (le_add_of_le_left le_add_self)
      · exact le_trans (by simp [Measure.dirac_apply' _ measurableSet_ball, hxB]) le_add_self
    refine ⟨hlo.trans hdirac_one, ?_⟩
    calc μ (Metric.ball x r) ≤ μ Set.univ := measure_mono (Set.subset_univ _)
      _ = 3 := by simp [μ]; norm_num
      _ = ENNReal.ofReal (3 * r ^ 0) := by norm_num

private lemma threePointZero_ediam_pos :
    0 < Metric.ediam
      (Measure.dirac (0 : Euc 0) +
        Measure.dirac (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) +
        Measure.dirac (EuclideanSpace.single (0 : Fin 1) (100 : ℝ))).support := by
  rw [threePointZero_support_eq]
  have h0 : (0 : Euc 0) ∈ ({0, EuclideanSpace.single (0 : Fin 1) (1 : ℝ),
      EuclideanSpace.single (0 : Fin 1) (100 : ℝ)} : Set (Euc 0)) := by simp
  have h2 : EuclideanSpace.single (0 : Fin 1) (100 : ℝ) ∈
      ({0, EuclideanSpace.single (0 : Fin 1) (1 : ℝ),
        EuclideanSpace.single (0 : Fin 1) (100 : ℝ)} : Set (Euc 0)) := by simp
  have hdist : (0 : ℝ≥0∞) < edist (0 : Euc 0) (EuclideanSpace.single (0 : Fin 1) (100 : ℝ)) := by
    rw [edist_dist, show (0 : Euc 0) = EuclideanSpace.single (0 : Fin 1) (0 : ℝ) by
        ext i; simp [EuclideanSpace.single],
      single_zero_dist_eq]
    norm_num
  exact lt_of_lt_of_le hdist (Metric.edist_le_ediam_of_mem h0 h2)

private lemma threePointZero_baupp_integral_zero (ε : ℝ) (hε : 0 < ε)
    {x₀ : Euc 0} (r : ℝ) :
    let μ : Measure (Euc 0) :=
      Measure.dirac 0 + Measure.dirac (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) +
        Measure.dirac (EuclideanSpace.single (0 : Fin 1) (100 : ℝ))
    ∫⁻ x in μ.support ∩ Metric.ball x₀ r, ∫⁻ t in Set.Ioo (0 : ℝ) r,
      (@ite ℝ≥0∞ (IsBAUPPAt 0 μ.support x t ε) (Classical.propDecidable _) 0 1) *
        ENNReal.ofReal t⁻¹ ∂volume ∂μ = 0 := by
  intro μ
  have hbat : ∀ x ∈ μ.support ∩ Metric.ball x₀ r, ∀ t ∈ Set.Ioo (0 : ℝ) r,
      IsBAUPPAt 0 μ.support x t ε := by
    intro x hx t ht
    let I : Set (AffineSubspace ℝ (Euc 0)) :=
      {L | ∃ y ∈ μ.support ∩ Metric.ball x t, L = AffineSubspace.mk' y (⊥ : Submodule ℝ (Euc 0))}
    have hI_union : planeFamilyUnion I = μ.support ∩ Metric.ball x t := by
      ext z
      simp only [I, mem_planeFamilyUnion_iff, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨L, ⟨y, hy, rfl⟩, hz⟩
        have hzy : z = y := by simpa [AffineSubspace.mem_mk', sub_eq_zero] using hz
        exact hzy ▸ hy
      · intro hz
        exact ⟨AffineSubspace.mk' z ⊥, ⟨z, hz, rfl⟩, AffineSubspace.self_mem_mk' z ⊥⟩
    refine ⟨I, ?_, ⟨AffineSubspace.mk' x ⊥, ⟨x, ⟨hx.1, Metric.mem_ball_self ht.1⟩, rfl⟩⟩,
      ?_, ?_, ?_⟩
    · rintro L₁ ⟨_, _, rfl⟩ L₂ ⟨_, _, rfl⟩; simp
    · rintro L ⟨y, _, rfl⟩
      exact ⟨⟨y, AffineSubspace.self_mem_mk' y ⊥⟩, by simp⟩
    · rw [hI_union]
      exact ⟨x, ⟨hx.1, Metric.mem_ball_self ht.1⟩, Metric.mem_ball_self ht.1⟩
    · rw [hI_union, bilateralApproxError_def]
      have h1 : (⨆ y ∈ μ.support ∩ Metric.ball x t,
          Metric.infDist y (μ.support ∩ Metric.ball x t) / t) = 0 := by
        refine le_antisymm
          (Real.iSup_le (fun y ↦ Real.iSup_le (fun hy ↦ by
            rw [Metric.infDist_zero_of_mem hy, zero_div]) le_rfl) le_rfl)
          (Real.iSup_nonneg fun _ ↦ Real.iSup_nonneg fun _ ↦
            div_nonneg Metric.infDist_nonneg ht.1.le)
      have h2 : (⨆ z ∈ (μ.support ∩ Metric.ball x t) ∩ Metric.ball x t,
          Metric.infDist z μ.support / t) = 0 := by
        refine le_antisymm
          (Real.iSup_le (fun z ↦ Real.iSup_le (fun hz ↦ by
            rw [Metric.infDist_zero_of_mem hz.1.1, zero_div]) le_rfl) le_rfl)
          (Real.iSup_nonneg fun _ ↦ Real.iSup_nonneg fun _ ↦
            div_nonneg Metric.infDist_nonneg ht.1.le)
      rw [h1, h2, add_zero]; exact hε.le
  have hzero : ∀ x ∈ μ.support ∩ Metric.ball x₀ r, ∀ t ∈ Set.Ioo (0 : ℝ) r,
      (@ite ℝ≥0∞ (IsBAUPPAt 0 μ.support x t ε) (Classical.propDecidable _) 0 1) *
        ENNReal.ofReal t⁻¹ = 0 := fun x hx t ht ↦ by
    simp only [hbat x hx t ht, ↓reduceIte, zero_mul]
  have hint0 : ∀ x ∈ μ.support ∩ Metric.ball x₀ r,
      ∫⁻ t in Set.Ioo (0 : ℝ) r,
        (@ite ℝ≥0∞ (IsBAUPPAt 0 μ.support x t ε) (Classical.propDecidable _) 0 1) *
          ENNReal.ofReal t⁻¹ ∂volume = 0 := fun x hx ↦ by
    rw [setLIntegral_congr_fun measurableSet_Ioo (hzero x hx)]
    simp
  have hm_supp : MeasurableSet (μ.support ∩ Metric.ball x₀ r) :=
    Measure.isClosed_support.measurableSet.inter measurableSet_ball
  rw [setLIntegral_congr_fun hm_supp hint0]
  simp

private lemma threePointZero_hasL2BoundedRiesz :
    let μ : Measure (Euc 0) :=
      Measure.dirac 0 + Measure.dirac (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) +
        Measure.dirac (EuclideanSpace.single (0 : Fin 1) (100 : ℝ))
    HasL2BoundedRieszTransformWith 0 3 μ := by
  intro μ
  let p₁ : Euc 0 := EuclideanSpace.single 0 1
  let p₂ : Euc 0 := EuclideanSpace.single 0 100
  have hfin : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  rw [hasL2BoundedRieszTransformWith_iff]
  refine ⟨by norm_num, fun ε hε f hf ↦ ?_⟩
  let M : ℝ := |f 0| + |f p₁| + |f p₂|
  have hM_nn : 0 ≤ M := by positivity
  have hf_int_abs : Integrable (fun y ↦ |f y|) μ := (hf.integrable one_le_two).abs
  have hM_eq : ∫ y, |f y| ∂μ = M := by
    have h01 : Integrable (fun y ↦ |f y|) (Measure.dirac (0 : Euc 0) + Measure.dirac p₁) :=
      (integrable_dirac (by simp)).add_measure (integrable_dirac (by simp))
    rw [show μ = (Measure.dirac 0 + Measure.dirac p₁) + Measure.dirac p₂ from rfl,
      integral_add_measure h01 (integrable_dirac (by simp)),
      integral_add_measure (integrable_dirac (by simp)) (integrable_dirac (by simp)),
      integral_dirac, integral_dirac, integral_dirac]
  have hsq_eq : ∫ y, f y ^ 2 ∂μ = f 0 ^ 2 + f p₁ ^ 2 + f p₂ ^ 2 := by
    have h01 : Integrable (fun y ↦ f y ^ 2) (Measure.dirac (0 : Euc 0) + Measure.dirac p₁) :=
      (integrable_dirac (by simp)).add_measure (integrable_dirac (by simp))
    rw [show μ = (Measure.dirac 0 + Measure.dirac p₁) + Measure.dirac p₂ from rfl,
      integral_add_measure h01 (integrable_dirac (by simp)),
      integral_add_measure (integrable_dirac (by simp)) (integrable_dirac (by simp)),
      integral_dirac, integral_dirac, integral_dirac]
  have hpt_bound : ∀ x : Euc 0, ‖truncatedRieszTransform 0 μ ε f x‖ ≤ M := fun x ↦ by
    refine (norm_truncatedRieszTransform_le hε.le f x).trans ?_
    calc ∫ y in {y | ε < dist x y}, |f y| * ‖x - y‖ ^ (-(↑(0 : ℕ) : ℝ)) ∂μ
        = ∫ y in {y | ε < dist x y}, |f y| ∂μ := by simp
      _ ≤ ∫ y, |f y| ∂μ := setIntegral_le_integral hf_int_abs (ae_of_all _ fun _ ↦ abs_nonneg _)
      _ = M := hM_eq
  let T := truncatedRieszTransform 0 μ ε f
  let g_fin : Euc 0 → Euc 0 :=
    Set.indicator {(0 : Euc 0)} (fun _ ↦ T 0) + Set.indicator {p₁} (fun _ ↦ T p₁) +
      Set.indicator {p₂} (fun _ ↦ T p₂)
  have hg_meas : Measurable g_fin :=
    ((measurable_const.indicator (measurableSet_singleton _)).add
      (measurable_const.indicator (measurableSet_singleton _))).add
      (measurable_const.indicator (measurableSet_singleton _))
  have h01_ne : (0 : Euc 0) ≠ p₁ := fun h ↦ by
    have := congrArg (fun v : Euc 0 ↦ v 0) h
    simp [p₁, EuclideanSpace.single] at this
  have h02_ne : (0 : Euc 0) ≠ p₂ := fun h ↦ by
    have := congrArg (fun v : Euc 0 ↦ v 0) h
    simp [p₂, EuclideanSpace.single] at this
  have h12_ne : p₁ ≠ p₂ := fun h ↦ by
    have := congrArg (fun v : Euc 0 ↦ v 0) h
    simp [p₁, p₂, EuclideanSpace.single] at this
  have hT_ae : T =ᵐ[μ] g_fin := by
    rw [Filter.EventuallyEq, ae_iff]
    refine measure_mono_null (fun x hx ↦ ?_) (Measure.measure_compl_support (μ := μ))
    intro hx_supp
    rw [threePointZero_support_eq] at hx_supp
    apply hx
    rcases hx_supp with rfl | rfl | rfl
    · simp [g_fin, h01_ne, h02_ne]
    · change T p₁ = g_fin p₁
      simp [g_fin, h01_ne.symm, h12_ne]
    · change T p₂ = g_fin p₂
      simp [g_fin, h02_ne.symm, h12_ne.symm]
  have hT_memLp : MemLp T 2 μ :=
    MemLp.of_bound (hg_meas.aestronglyMeasurable.congr hT_ae.symm) M (ae_of_all _ hpt_bound)
  have hT_sq_le : ∫ x, ‖T x‖ ^ 2 ∂μ ≤ (3 : ℝ) ^ 2 * ∫ x, f x ^ 2 ∂μ := by
    have hT_sq_int : Integrable (fun x ↦ ‖T x‖ ^ 2) μ := by
      simpa using hT_memLp.integrable_norm_pow two_ne_zero
    have hM_sq_le : M ^ 2 ≤ 3 * (f 0 ^ 2 + f p₁ ^ 2 + f p₂ ^ 2) := by
      dsimp only [M]
      nlinarith [sq_nonneg (|f 0| - |f p₁|), sq_nonneg (|f 0| - |f p₂|),
        sq_nonneg (|f p₁| - |f p₂|), sq_abs (f 0), sq_abs (f p₁), sq_abs (f p₂)]
    calc ∫ x, ‖T x‖ ^ 2 ∂μ
        ≤ ∫ _ : Euc 0, M ^ 2 ∂μ :=
          integral_mono hT_sq_int (integrable_const _) fun x ↦
            sq_le_sq' (by linarith [norm_nonneg (T x)]) (hpt_bound x)
      _ = 3 * M ^ 2 := by
          rw [integral_const, smul_eq_mul, Measure.real]
          have : μ Set.univ = 3 := by simp [μ]; norm_num
          rw [this, ENNReal.toReal_ofNat]
      _ ≤ 3 * (3 * (f 0 ^ 2 + f p₁ ^ 2 + f p₂ ^ 2)) :=
          mul_le_mul_of_nonneg_left hM_sq_le (by norm_num)
      _ = (3 : ℝ) ^ 2 * ∫ x, f x ^ 2 ∂μ := by rw [hsq_eq]; ring
  refine ⟨hT_memLp, ?_⟩
  have heLp_T : eLpNorm T 2 μ =
      (ENNReal.ofReal (∫ x, ‖T x‖ ^ 2 ∂μ)) ^ (2⁻¹ : ℝ) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
      hT_memLp.aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat, one_div]
    congr 1
    calc ∫⁻ x, ‖T x‖ₑ ^ (2 : ℝ) ∂μ
        = ∫⁻ x, ENNReal.ofReal (‖T x‖ ^ 2) ∂μ := by
          refine lintegral_congr_ae (ae_of_all _ fun x ↦ ?_)
          dsimp only
          rw [← ofReal_norm (T x), ENNReal.rpow_two, ← ENNReal.ofReal_pow (norm_nonneg _) 2]
      _ = ENNReal.ofReal (∫ x, ‖T x‖ ^ 2 ∂μ) :=
          ofReal_integral_eq_lintegral_ofReal (hT_memLp.integrable_norm_pow two_ne_zero)
            (ae_of_all _ fun _ ↦ sq_nonneg _) |>.symm
  have heLp_f : eLpNorm f 2 μ =
      (ENNReal.ofReal (∫ x, f x ^ 2 ∂μ)) ^ (2⁻¹ : ℝ) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
      hf.aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat, one_div]
    congr 1
    calc ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μ
        = ∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂μ := by
          refine lintegral_congr_ae (ae_of_all _ fun x ↦ ?_)
          dsimp only
          rw [← ofReal_norm (f x), ENNReal.rpow_two, ← ENNReal.ofReal_pow (norm_nonneg _) 2,
            Real.norm_eq_abs, sq_abs]
      _ = ENNReal.ofReal (∫ x, f x ^ 2 ∂μ) :=
          ofReal_integral_eq_lintegral_ofReal (by
              simpa [Real.norm_eq_abs, sq_abs] using hf.integrable_norm_pow two_ne_zero :
                Integrable (fun x ↦ f x ^ 2) μ)
            (ae_of_all _ fun _ ↦ sq_nonneg _) |>.symm
  rw [heLp_T, heLp_f]
  calc (ENNReal.ofReal (∫ x, ‖T x‖ ^ 2 ∂μ)) ^ (2⁻¹ : ℝ)
      ≤ (ENNReal.ofReal ((3 : ℝ) ^ 2 * ∫ x, f x ^ 2 ∂μ)) ^ (2⁻¹ : ℝ) :=
        ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hT_sq_le) (by norm_num)
    _ = (ENNReal.ofReal ((3 : ℝ) ^ 2) * ENNReal.ofReal (∫ x, f x ^ 2 ∂μ)) ^ (2⁻¹ : ℝ) := by
        rw [ENNReal.ofReal_mul (sq_nonneg 3)]
    _ = (ENNReal.ofReal ((3 : ℝ) ^ 2)) ^ (2⁻¹ : ℝ) *
          (ENNReal.ofReal (∫ x, f x ^ 2 ∂μ)) ^ (2⁻¹ : ℝ) :=
        ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)
    _ = ENNReal.ofReal 3 * (ENNReal.ofReal (∫ x, f x ^ 2 ∂μ)) ^ (2⁻¹ : ℝ) := by
        rw [ENNReal.ofReal_pow (by norm_num), ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
        norm_num

/-- Unconditional positive-diameter non-vacuity check in dimension $n = 0$: the discrete measure
$\mu_{\mathrm{ex}} = \delta_0 + \delta_{e_0} + \delta_{100 e_0}$ on $\mathbb{R}^1$ has positive
support diameter ($\mathrm{diam} = 100$), nonzero truncated Riesz transform at `x = 0`, and
satisfies `HasBWGL 0 μ_ex` unconditionally via `theorem1`. -/
theorem hasBWGL_three_point_zero :
    let μ : Measure (Euc 0) :=
      Measure.dirac 0 + Measure.dirac (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) +
        Measure.dirac (EuclideanSpace.single (0 : Fin 1) (100 : ℝ))
    HasBWGL 0 μ ∧ 0 < Metric.ediam μ.support ∧
      truncatedRieszTransform 0 μ (1 / 2) 1 0 ≠ 0 := by
  intro μ
  have hbaupp : HasBAUPP 0 μ := by
    rw [hasBAUPP_iff]
    refine fun ε hε ↦ ⟨0, le_rfl, fun x₀ _ r _ _ ↦ ?_⟩
    rw [threePointZero_baupp_integral_zero ε hε r]
    simp
  have hbwgl : HasBWGL 0 μ :=
    theorem1 threePointZero_isADRegular.isADRegularMeasure hbaupp
      threePointZero_hasL2BoundedRiesz.hasL2BoundedRieszTransform
  have hriesz_ne : truncatedRieszTransform 0 μ (1 / 2) 1 0 ≠ 0 := by
    let p₁ : Euc 0 := EuclideanSpace.single 0 1
    let p₂ : Euc 0 := EuclideanSpace.single 0 100
    let S : Set (Euc 0) := {y | (1 / 2 : ℝ) < dist (0 : Euc 0) y}
    have hSm : MeasurableSet S := measurableSet_dist_gt 0 (1 / 2)
    have h0S : (0 : Euc 0) ∉ S := by simp [S]
    have h1S : p₁ ∈ S := by
      simp only [S, Set.mem_ofPred_eq, p₁]
      rw [dist_zero_left, PiLp.norm_single, Real.norm_of_nonneg zero_le_one]
      norm_num
    have h2S : p₂ ∈ S := by
      simp only [S, Set.mem_ofPred_eq, p₂]
      rw [dist_zero_left, PiLp.norm_single, Real.norm_of_nonneg (by norm_num)]
      norm_num
    have h0_int : Integrable (fun y ↦ (1 : ℝ) • rieszLayerKernel 0 (0 - y))
        ((Measure.dirac (0 : Euc 0)).restrict S) := by
      rw [restrict_dirac' hSm]
      simp only [h0S, ↓reduceIte]
      exact integrable_zero_measure
    have h1_int : Integrable (fun y ↦ (1 : ℝ) • rieszLayerKernel 0 (0 - y))
        ((Measure.dirac p₁).restrict S) := by
      rw [restrict_dirac' hSm]
      simp only [h1S, ↓reduceIte]
      exact integrable_dirac (by simp)
    have h2_int : Integrable (fun y ↦ (1 : ℝ) • rieszLayerKernel 0 (0 - y))
        ((Measure.dirac p₂).restrict S) := by
      rw [restrict_dirac' hSm]
      simp only [h2S, ↓reduceIte]
      exact integrable_dirac (by simp)
    have hval : truncatedRieszTransform 0 μ (1 / 2) 1 0 =
        rieszLayerKernel 0 (0 - p₁) + rieszLayerKernel 0 (0 - p₂) := by
      rw [truncatedRieszTransform_apply]
      change ∫ y in S, (1 : ℝ) • rieszLayerKernel 0 (0 - y)
        ∂((Measure.dirac 0 + Measure.dirac p₁) + Measure.dirac p₂) = _
      rw [Measure.restrict_add, Measure.restrict_add,
        integral_add_measure (h0_int.add_measure h1_int) h2_int,
        integral_add_measure h0_int h1_int]
      have hi0 : ∫ y, (1 : ℝ) • rieszLayerKernel 0 (0 - y)
          ∂((Measure.dirac (0 : Euc 0)).restrict S) = 0 := by
        rw [restrict_dirac' hSm]
        simp only [h0S, ↓reduceIte, integral_zero_measure]
      have hi1 : ∫ y, (1 : ℝ) • rieszLayerKernel 0 (0 - y) ∂((Measure.dirac p₁).restrict S) =
          rieszLayerKernel 0 (0 - p₁) := by
        rw [restrict_dirac' hSm]
        simp only [h1S, ↓reduceIte, integral_dirac, one_smul]
      have hi2 : ∫ y, (1 : ℝ) • rieszLayerKernel 0 (0 - y) ∂((Measure.dirac p₂).restrict S) =
          rieszLayerKernel 0 (0 - p₂) := by
        rw [restrict_dirac' hSm]
        simp only [h2S, ↓reduceIte, integral_dirac, one_smul]
      simp only [hi0, hi1, hi2, zero_add]
    intro hzero
    have hcoord := congrArg (fun v : Euc 0 ↦ v 0) (hval.symm.trans hzero)
    have hnp1 : ‖(0 : Euc 0) - p₁‖ = 1 := by
      rw [zero_sub, norm_neg, PiLp.norm_single, Real.norm_of_nonneg zero_le_one]
    have hnp2 : ‖(0 : Euc 0) - p₂‖ = 100 := by
      rw [zero_sub, norm_neg, PiLp.norm_single, Real.norm_of_nonneg (by norm_num)]
    have hker1 : (rieszLayerKernel 0 (0 - p₁)) 0 = -1 := by
      rw [rieszLayerKernel_def, hnp1]; simp [p₁, EuclideanSpace.single]
    have hker2 : (rieszLayerKernel 0 (0 - p₂)) 0 = -1 := by
      rw [rieszLayerKernel_def, hnp2]
      simp [p₂, EuclideanSpace.single]
      norm_num
    simp only [PiLp.add_apply, hker1, hker2] at hcoord
    norm_num at hcoord
  exact ⟨hbwgl, threePointZero_ediam_pos, hriesz_ne⟩

/-- **Erratum 1 Counterexample (`BAUP-BWGL.tex:311, 315, 329`)**:
under the literal constant-$1$ Carleson inequality written in Section 1 of the preprint (omitting
$C(\varepsilon)$), Theorem 1 (`teo1`) fails even for the $0$-ADR positive-diameter measure
$\mu = \delta_0 + \delta_{e_0} + \delta_{100 e_0}$ in $\mathbb{R}^1$: it has $L^2(\mu)$-bounded
$0$-Riesz transform and literal constant-$1$ $\mathrm{BAUPP}$ (`= 0 ≤ μ(B)`), yet literal
constant-$1$ $\mathrm{BWGL}$ fails on $B(0, 100)$ at $\varepsilon = 1/1000$ because the
Carleson integral is at least $2 \log 50 > 2 = \mu(B(0, 100))$. -/
theorem erratum_constant_one_bwgl_counterexample :
    let μ : Measure (Euc 0) :=
      Measure.dirac 0 + Measure.dirac (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) +
        Measure.dirac (EuclideanSpace.single (0 : Fin 1) (100 : ℝ))
    IsADRegularMeasureWith 0 3 μ ∧
      0 < Metric.ediam μ.support ∧
      HasL2BoundedRieszTransformWith 0 3 μ ∧
      (∀ ε : ℝ, 0 < ε → ∀ x₀ ∈ μ.support, ∀ r : ℝ, 0 < r →
        ENNReal.ofReal r ≤ Metric.ediam μ.support →
        (∫⁻ x in μ.support ∩ Metric.ball x₀ r, ∫⁻ t in Set.Ioo (0 : ℝ) r,
          (@ite ℝ≥0∞ (IsBAUPPAt 0 μ.support x t ε) (Classical.propDecidable _) 0 1) *
            ENNReal.ofReal t⁻¹ ∂volume ∂μ) ≤ μ (Metric.ball x₀ r)) ∧
      (ENNReal.ofReal 100 ≤ Metric.ediam μ.support ∧
        μ (Metric.ball (0 : Euc 0) 100) <
          ∫⁻ x in μ.support ∩ Metric.ball (0 : Euc 0) 100, ∫⁻ t in Set.Ioo (0 : ℝ) 100,
            (@ite ℝ≥0∞ (IsBWGLAt 0 μ.support x t (1 / 1000))
              (Classical.propDecidable _) 0 1) * ENNReal.ofReal t⁻¹ ∂volume ∂μ) := by
  intro μ
  let p₁ : Euc 0 := EuclideanSpace.single 0 1
  let p₂ : Euc 0 := EuclideanSpace.single 0 100
  have hsupp : μ.support = {0, p₁, p₂} := threePointZero_support_eq
  have h0p₁_dist : dist (0 : Euc 0) p₁ = 1 := by
    rw [show (0 : Euc 0) = EuclideanSpace.single (0 : Fin 1) (0 : ℝ) by
        ext i; simp [EuclideanSpace.single],
      single_zero_dist_eq]
    norm_num
  have h0p₂_dist : dist (0 : Euc 0) p₂ = 100 := by
    rw [show (0 : Euc 0) = EuclideanSpace.single (0 : Fin 1) (0 : ℝ) by
        ext i; simp [EuclideanSpace.single],
      single_zero_dist_eq]
    norm_num
  have hdiam_ge : ENNReal.ofReal 100 ≤ Metric.ediam μ.support := by
    have h0 : (0 : Euc 0) ∈ μ.support := by rw [hsupp]; simp
    have h2 : p₂ ∈ μ.support := by rw [hsupp]; simp
    simpa [edist_dist, h0p₂_dist] using Metric.edist_le_ediam_of_mem h0 h2
  have hball_meas : μ (Metric.ball (0 : Euc 0) 100) = 2 := by
    have h0B : (0 : Euc 0) ∈ Metric.ball (0 : Euc 0) 100 := Metric.mem_ball_self (by norm_num)
    have h1B : p₁ ∈ Metric.ball (0 : Euc 0) 100 := by
      rw [Metric.mem_ball, dist_comm, h0p₁_dist]; norm_num
    have h2B : p₂ ∉ Metric.ball (0 : Euc 0) 100 := by
      rw [Metric.mem_ball, dist_comm, h0p₂_dist]; norm_num
    have h0a : (Measure.dirac (0 : Euc 0)) (Metric.ball 0 100) = 1 := by
      simp [Measure.dirac_apply' _ measurableSet_ball, h0B]
    have h1a : (Measure.dirac p₁) (Metric.ball 0 100) = 1 := by
      simp [Measure.dirac_apply' _ measurableSet_ball, h1B]
    have h2a : (Measure.dirac p₂) (Metric.ball 0 100) = 0 := by
      simp [Measure.dirac_apply' _ measurableSet_ball, h2B]
    simp only [μ, add_apply]
    change (Measure.dirac (0 : Euc 0)) (Metric.ball 0 100) +
      (Measure.dirac p₁) (Metric.ball 0 100) +
      (Measure.dirac p₂) (Metric.ball 0 100) = 2
    rw [h0a, h1a, h2a]
    norm_num
  have hnot_bwgl : ∀ x ∈ ({0, p₁} : Set (Euc 0)), ∀ t ∈ Set.Ioo (2 : ℝ) 100,
      ¬ IsBWGLAt 0 μ.support x t (1 / 1000) := by
    intro x hx t ht ⟨L, _, hL_dim, _, hL_err⟩
    obtain ⟨⟨p, hpL⟩, hL_finrank⟩ := hL_dim L rfl
    have hL_dir : L.direction = ⊥ := Submodule.finrank_eq_zero.mp hL_finrank
    have hL_coe : (L : Set (Euc 0)) = {p} := by
      ext z
      refine ⟨fun hz ↦ ?_, fun hz ↦ hz ▸ hpL⟩
      have hzsub : z -ᵥ p = 0 := by
        rw [← Submodule.mem_bot ℝ, ← hL_dir]
        exact AffineSubspace.vsub_mem_direction hz hpL
      exact eq_of_vsub_eq_zero hzsub
    have h0_mem : (0 : Euc 0) ∈ μ.support ∩ Metric.ball x t := by
      refine ⟨by rw [hsupp]; simp, Metric.mem_ball.mpr ?_⟩
      rcases hx with rfl | rfl
      · simpa using ht.1.trans' zero_lt_two
      · rw [h0p₁_dist]; linarith [ht.1]
    have h1_mem : p₁ ∈ μ.support ∩ Metric.ball x t := by
      refine ⟨by rw [hsupp]; simp, Metric.mem_ball.mpr ?_⟩
      rcases hx with rfl | rfl
      · rw [dist_comm, h0p₁_dist]; linarith [ht.1]
      · simpa using ht.1.trans' zero_lt_two
    have ht_pos : 0 < t := zero_lt_two.trans ht.1
    rw [planeFamilyUnion_singleton, hL_coe, bilateralApproxError_def] at hL_err
    have hbdd : BddAbove (Set.range (fun y : Euc 0 ↦
        ⨆ (_ : y ∈ μ.support ∩ Metric.ball x t),
          Metric.infDist y ({p} : Set (Euc 0)) / t)) := by
      refine ⟨(t + dist x p) / t, Set.forall_mem_range.mpr fun y ↦ ?_⟩
      by_cases hy : y ∈ μ.support ∩ Metric.ball x t
      · rw [ciSup_pos hy]
        gcongr
        have hyx : dist y x < t := Metric.mem_ball.mp hy.2
        have hid : Metric.infDist y ({p} : Set (Euc 0)) = dist y p := Metric.infDist_singleton
        linarith [dist_triangle y x p]
      · rw [ciSup_neg hy, Real.sSup_empty]
        exact div_nonneg (add_nonneg ht_pos.le dist_nonneg) ht_pos.le
    have hsup2_nn : 0 ≤ ⨆ z ∈ ({p} : Set (Euc 0)) ∩ Metric.ball x t,
        Metric.infDist z μ.support / t :=
      Real.iSup_nonneg fun _ ↦ Real.iSup_nonneg fun _ ↦
        div_nonneg Metric.infDist_nonneg ht_pos.le
    have hdist0 : dist (0 : Euc 0) p / t ≤ 1 / 1000 := by
      calc dist (0 : Euc 0) p / t = Metric.infDist (0 : Euc 0) {p} / t := by
            rw [Metric.infDist_singleton]
        _ = ⨆ (_ : (0 : Euc 0) ∈ μ.support ∩ Metric.ball x t),
              Metric.infDist (0 : Euc 0) {p} / t := by rw [ciSup_pos h0_mem]
        _ ≤ ⨆ y ∈ μ.support ∩ Metric.ball x t, Metric.infDist y {p} / t :=
            le_ciSup hbdd 0
        _ ≤ (1 / 1000 : ℝ) := by linarith
    have hdist1 : dist p₁ p / t ≤ 1 / 1000 := by
      calc dist p₁ p / t = Metric.infDist p₁ {p} / t := by rw [Metric.infDist_singleton]
        _ = ⨆ (_ : p₁ ∈ μ.support ∩ Metric.ball x t),
              Metric.infDist p₁ {p} / t := by rw [ciSup_pos h1_mem]
        _ ≤ ⨆ y ∈ μ.support ∩ Metric.ball x t, Metric.infDist y {p} / t :=
            le_ciSup hbdd p₁
        _ ≤ (1 / 1000 : ℝ) := by linarith
    have hd0 : dist (0 : Euc 0) p ≤ t / 1000 := by rw [div_le_iff₀ ht_pos] at hdist0; linarith
    have hd1 : dist p₁ p ≤ t / 1000 := by rw [div_le_iff₀ ht_pos] at hdist1; linarith
    have htri := dist_triangle (0 : Euc 0) p p₁
    rw [dist_comm p p₁, h0p₁_dist] at htri
    linarith [ht.2]
  have hinner_ge : ∀ x ∈ ({0, p₁} : Set (Euc 0)), ENNReal.ofReal (Real.log 50) ≤
      ∫⁻ t in Set.Ioo (0 : ℝ) 100,
        (@ite ℝ≥0∞ (IsBWGLAt 0 μ.support x t (1 / 1000)) (Classical.propDecidable _) 0 1) *
          ENNReal.ofReal t⁻¹ ∂volume := fun x hx ↦ by
    have hIoo_sub : Set.Ioo (2 : ℝ) 100 ⊆ Set.Ioo (0 : ℝ) 100 :=
      fun t ht ↦ ⟨zero_lt_two.trans ht.1, ht.2⟩
    have hval_Ioo : ∫⁻ t in Set.Ioo (2 : ℝ) 100, ENNReal.ofReal t⁻¹ ∂volume =
        ENNReal.ofReal (Real.log 50) := by
      have hint_on : IntegrableOn (fun t : ℝ ↦ t⁻¹) (Set.Ioc 2 100) volume :=
        (ContinuousOn.intervalIntegrable_of_Icc (by norm_num) fun t ht ↦
          (continuousAt_inv₀ (by linarith [ht.1])).continuousWithinAt).1
      have hnn : 0 ≤ᶠ[ae (volume.restrict (Set.Ioc 2 100))] fun t : ℝ ↦ t⁻¹ := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        exact inv_nonneg.mpr (by linarith [ht.1])
      rw [MeasureTheory.restrict_Ioo_eq_restrict_Ioc,
        ← ofReal_integral_eq_lintegral_ofReal hint_on hnn,
        ← intervalIntegral.integral_of_le (by norm_num),
        integral_inv_of_pos (by norm_num) (by norm_num)]
      norm_num
    rw [← hval_Ioo]
    refine (setLIntegral_congr_fun measurableSet_Ioo (fun t ht ↦ ?_)).symm.le.trans
      (lintegral_mono_set hIoo_sub)
    have hneg : ¬ IsBWGLAt 0 μ.support x t (1 / 1000) := hnot_bwgl x hx t ht
    simp only [hneg, ↓reduceIte, one_mul]
  have h0_mem : (0 : Euc 0) ∈ μ.support ∩ Metric.ball (0 : Euc 0) 100 :=
    ⟨by rw [hsupp]; simp, Metric.mem_ball_self (by norm_num)⟩
  have h1_mem : p₁ ∈ μ.support ∩ Metric.ball (0 : Euc 0) 100 :=
    ⟨by rw [hsupp]; simp, by rw [Metric.mem_ball, dist_comm, h0p₁_dist]; norm_num⟩
  have houter_ge : ENNReal.ofReal (2 * Real.log 50) ≤
      ∫⁻ x in μ.support ∩ Metric.ball (0 : Euc 0) 100, ∫⁻ t in Set.Ioo (0 : ℝ) 100,
        (@ite ℝ≥0∞ (IsBWGLAt 0 μ.support x t (1 / 1000)) (Classical.propDecidable _) 0 1) *
          ENNReal.ofReal t⁻¹ ∂volume ∂μ := by
    let F : Euc 0 → ℝ≥0∞ := fun x ↦ ∫⁻ t in Set.Ioo (0 : ℝ) 100,
      (@ite ℝ≥0∞ (IsBWGLAt 0 μ.support x t (1 / 1000)) (Classical.propDecidable _) 0 1) *
        ENNReal.ofReal t⁻¹ ∂volume
    have hle_sum : ENNReal.ofReal (Real.log 50) + ENNReal.ofReal (Real.log 50) ≤ F 0 + F p₁ :=
      add_le_add (hinner_ge 0 (by simp)) (hinner_ge p₁ (by simp))
    have h2log : ENNReal.ofReal (2 * Real.log 50) =
        ENNReal.ofReal (Real.log 50) + ENNReal.ofReal (Real.log 50) := by
      rw [← ENNReal.ofReal_add (Real.log_nonneg (by norm_num)) (Real.log_nonneg (by norm_num))]
      ring_nf
    have hm_set : MeasurableSet (μ.support ∩ Metric.ball (0 : Euc 0) 100) :=
      Measure.isClosed_support.measurableSet.inter measurableSet_ball
    have hF_dirac : F 0 + F p₁ ≤ ∫⁻ x in μ.support ∩ Metric.ball (0 : Euc 0) 100, F x ∂μ := by
      classical
      calc F 0 + F p₁
          ≤ F 0 + F p₁ + ∫⁻ x in μ.support ∩ Metric.ball (0 : Euc 0) 100, F x
              ∂(Measure.dirac (EuclideanSpace.single (0 : Fin 1) (100 : ℝ))) := le_self_add
        _ = ∫⁻ x in μ.support ∩ Metric.ball (0 : Euc 0) 100, F x ∂μ := by
            rw [Measure.restrict_add, Measure.restrict_add, lintegral_add_measure,
              lintegral_add_measure, restrict_dirac' (a := (0 : Euc 0)) hm_set,
              restrict_dirac' (a := p₁) hm_set]
            simp only [h0_mem, h1_mem, ↓reduceIte, lintegral_dirac]
    exact h2log.le.trans (hle_sum.trans hF_dirac)
  have hlog_gt : (2 : ℝ) < 2 * Real.log 50 := by
    have hexp2 : Real.exp 2 < 50 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      nlinarith [Real.exp_pos 1, Real.exp_one_lt_d9]
    have h2_lt : 2 < Real.log 50 := (Real.lt_log_iff_exp_lt (by norm_num)).mpr hexp2
    linarith
  have hstrict : μ (Metric.ball (0 : Euc 0) 100) <
      ∫⁻ x in μ.support ∩ Metric.ball (0 : Euc 0) 100, ∫⁻ t in Set.Ioo (0 : ℝ) 100,
        (@ite ℝ≥0∞ (IsBWGLAt 0 μ.support x t (1 / 1000)) (Classical.propDecidable _) 0 1) *
          ENNReal.ofReal t⁻¹ ∂volume ∂μ := by
    rw [hball_meas]
    refine lt_of_lt_of_le ?_ houter_ge
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hlog_gt
  refine ⟨threePointZero_isADRegular, threePointZero_ediam_pos,
    threePointZero_hasL2BoundedRiesz, fun ε hε _ _ r _ _ ↦ ?_, hdiam_ge, hstrict⟩
  rw [threePointZero_baupp_integral_zero ε hε r]
  exact zero_le

/-- **Erratum 2 Counterexample (`BAUP-BWGL.tex:375-377`)**:
on `parallelHyperplanePair 1` in $\mathbb{R}^2$ at $(x, r, \varepsilon) = (0, 3, 1/20)$,
bilateral approximation by a union of $1$-planes holds (`IsBAUPAt`, infimum over plane families),
whereas single-plane bilateral approximation (`IsBWGLAt`) fails. Thus `b\beta_\infty(Q)` at
lines 375–376 requires the infimum over single $n$-planes `L` rather than plane families. -/
theorem erratum_parallelHyperplanePair_baup_not_bwgl :
    IsBAUPAt 1 (parallelHyperplanePair 1) 0 3 (1 / 20) ∧
      ¬ IsBWGLAt 1 (parallelHyperplanePair 1) 0 3 (1 / 20) := by
  constructor
  · let I : Set (AffineSubspace ℝ (Euc 1)) :=
      {EuclideanSpace.hyperplane 1 0, EuclideanSpace.hyperplane 1 1}
    have hI_union : planeFamilyUnion I = parallelHyperplanePair 1 := by
      ext y
      simp only [I, mem_planeFamilyUnion_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
        mem_parallelHyperplanePair_iff]
      constructor
      · rintro ⟨L, rfl | rfl, hyL⟩
        · exact Or.inl (EuclideanSpace.mem_hyperplane_iff.mp hyL)
        · exact Or.inr (EuclideanSpace.mem_hyperplane_iff.mp hyL)
      · rintro (hy0 | hy1)
        · exact ⟨EuclideanSpace.hyperplane 1 0, Or.inl rfl,
            EuclideanSpace.mem_hyperplane_iff.mpr hy0⟩
        · exact ⟨EuclideanSpace.hyperplane 1 1, Or.inr rfl,
            EuclideanSpace.mem_hyperplane_iff.mpr hy1⟩
    refine ⟨I, ⟨EuclideanSpace.hyperplane 1 0, Set.mem_insert _ _⟩, fun L hL ↦ ?_, ?_, ?_⟩
    · rcases hL with rfl | rfl
      · exact ⟨⟨(0 : EuclideanSpace ℝ (Fin 1)).snocCoords 0,
          EuclideanSpace.mem_hyperplane_iff.mpr (EuclideanSpace.snocCoords_last _ 0)⟩,
          EuclideanSpace.finrank_direction_hyperplane 1 0⟩
      · exact ⟨⟨(0 : EuclideanSpace ℝ (Fin 1)).snocCoords 1,
          EuclideanSpace.mem_hyperplane_iff.mpr (EuclideanSpace.snocCoords_last _ 1)⟩,
          EuclideanSpace.finrank_direction_hyperplane 1 1⟩
    · rw [hI_union]
      exact ⟨0, Or.inl rfl, Metric.mem_ball_self (by norm_num)⟩
    · rw [hI_union, bilateralApproxError_def]
      have hself : (⨆ y ∈ parallelHyperplanePair 1 ∩ Metric.ball (0 : Euc 1) 3,
          Metric.infDist y (parallelHyperplanePair 1) / 3) = 0 :=
        le_antisymm (Real.iSup_le (fun y ↦ Real.iSup_le (fun hy ↦ by
          rw [Metric.infDist_zero_of_mem hy.1, zero_div]) le_rfl) le_rfl)
          (Real.iSup_nonneg fun _ ↦ Real.iSup_nonneg fun _ ↦
            div_nonneg Metric.infDist_nonneg (by norm_num))
      rw [hself, add_zero]; norm_num
  · rintro ⟨L, _, hL_dim, _, hL_err⟩
    obtain ⟨⟨p, hpL⟩, hL_finrank⟩ := hL_dim L rfl
    have hsum_dim := Submodule.finrank_add_finrank_orthogonal L.direction
    have hE_dim : Module.finrank ℝ (Euc 1) = 2 := by
      change Module.finrank ℝ (EuclideanSpace ℝ (Fin (1 + 1))) = 2
      simp
    have horth_dim : Module.finrank ℝ L.directionᗮ = 1 := by
      have : Module.finrank ℝ (Euc 1) = Module.finrank ℝ (EuclideanSpace ℝ (Fin (1 + 1))) := rfl
      omega
    have horth_ne : L.directionᗮ ≠ ⊥ := fun hbot ↦ by
      rw [hbot, finrank_bot] at horth_dim; exact one_ne_zero horth_dim.symm
    obtain ⟨w₀, hw₀_mem, hw₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot horth_ne
    let w : Euc 1 := (‖w₀‖)⁻¹ • w₀
    have hw_mem : w ∈ L.directionᗮ := L.directionᗮ.smul_mem _ hw₀_mem
    have hw_norm : ‖w‖ = 1 := by
      simp [w, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw₀_ne)]
    have hinner_le_infDist : ∀ y : Euc 1, |⟪w, y - p⟫| ≤ Metric.infDist y (L : Set (Euc 1)) := by
      intro y
      refine (Metric.le_infDist ⟨p, hpL⟩).mpr fun z hz ↦ ?_
      have hzp : z - p ∈ L.direction := AffineSubspace.vsub_mem_direction hz hpL
      have horth_zp : ⟪w, z - p⟫ = 0 := by
        rw [real_inner_comm]
        exact (Submodule.mem_orthogonal _ _).mp hw_mem _ hzp
      have heq : ⟪w, y - p⟫ = ⟪w, y - z⟫ := by
        calc ⟪w, y - p⟫ = ⟪w, (y - z) + (z - p)⟫ := by congr 1; abel
          _ = ⟪w, y - z⟫ + ⟪w, z - p⟫ := inner_add_right _ _ _
          _ = ⟪w, y - z⟫ := by rw [horth_zp, add_zero]
      rw [heq, dist_eq_norm]
      calc |⟪w, y - z⟫| ≤ ‖w‖ * ‖y - z‖ := abs_real_inner_le_norm w (y - z)
        _ = ‖y - z‖ := by rw [hw_norm, one_mul]
    rw [planeFamilyUnion_singleton, bilateralApproxError_def] at hL_err
    have hbdd : BddAbove (Set.range (fun y : Euc 1 ↦
        ⨆ (_ : y ∈ parallelHyperplanePair 1 ∩ Metric.ball (0 : Euc 1) 3),
          Metric.infDist y (L : Set (Euc 1)) / 3)) := by
      refine ⟨(3 + Metric.infDist (0 : Euc 1) (L : Set (Euc 1))) / 3,
        Set.forall_mem_range.mpr fun y ↦ ?_⟩
      by_cases hy : y ∈ parallelHyperplanePair 1 ∩ Metric.ball (0 : Euc 1) 3
      · rw [ciSup_pos hy]
        have hy0 : dist y 0 < 3 := Metric.mem_ball.mp hy.2
        have htri : Metric.infDist y (L : Set (Euc 1)) ≤
            Metric.infDist (0 : Euc 1) (L : Set (Euc 1)) + dist y 0 :=
          Metric.infDist_le_infDist_add_dist
        gcongr; linarith
      · rw [ciSup_neg hy, Real.sSup_empty]
        exact div_nonneg (add_nonneg (by norm_num) Metric.infDist_nonneg) (by norm_num)
    have hsup2_nn : 0 ≤ ⨆ z ∈ (L : Set (Euc 1)) ∩ Metric.ball (0 : Euc 1) 3,
        Metric.infDist z (parallelHyperplanePair 1) / 3 :=
      Real.iSup_nonneg fun _ ↦ Real.iSup_nonneg fun _ ↦
        div_nonneg Metric.infDist_nonneg (by norm_num)
    have hpt_le : ∀ y ∈ parallelHyperplanePair 1 ∩ Metric.ball (0 : Euc 1) 3,
        |⟪w, y - p⟫| ≤ 3 / 20 := fun y hy ↦ by
      have hdiv : Metric.infDist y (L : Set (Euc 1)) / 3 ≤ 1 / 20 := by
        calc Metric.infDist y (L : Set (Euc 1)) / 3
            = ⨆ (_ : y ∈ parallelHyperplanePair 1 ∩ Metric.ball (0 : Euc 1) 3),
                Metric.infDist y (L : Set (Euc 1)) / 3 := by rw [ciSup_pos hy]
          _ ≤ ⨆ z ∈ parallelHyperplanePair 1 ∩ Metric.ball (0 : Euc 1) 3,
                Metric.infDist z (L : Set (Euc 1)) / 3 :=
              le_ciSup hbdd y
          _ ≤ 1 / 20 := by linarith
      exact (hinner_le_infDist y).trans (by linarith)
    let q₀ : Euc 1 := 0
    let q₁ : Euc 1 := EuclideanSpace.single (1 : Fin 2) 1
    let q₂ : Euc 1 := EuclideanSpace.single (0 : Fin 2) 2
    have hq₀ : q₀ ∈ parallelHyperplanePair 1 ∩ Metric.ball (0 : Euc 1) 3 :=
      ⟨Or.inl rfl, Metric.mem_ball_self (by norm_num)⟩
    have hq₁ : q₁ ∈ parallelHyperplanePair 1 ∩ Metric.ball (0 : Euc 1) 3 :=
      ⟨Or.inr (by simp [q₁, EuclideanSpace.single]), by
        rw [Metric.mem_ball, dist_zero_right, PiLp.norm_single]; norm_num⟩
    have hq₂ : q₂ ∈ parallelHyperplanePair 1 ∩ Metric.ball (0 : Euc 1) 3 :=
      ⟨Or.inl (by simp [q₂, EuclideanSpace.single]), by
        rw [Metric.mem_ball, dist_zero_right, PiLp.norm_single]; norm_num⟩
    have hw1 : |w 1| ≤ 3 / 10 := by
      have heq1 : w 1 = ⟪w, q₁ - p⟫ - ⟪w, q₀ - p⟫ := by
        have : ⟪w, q₁ - p⟫ - ⟪w, q₀ - p⟫ = ⟪w, q₁ - q₀⟫ := by
          rw [← inner_sub_right]; congr 1; abel
        rw [this, show q₁ - q₀ = EuclideanSpace.single (1 : Fin 2) 1 by simp [q₁, q₀],
          EuclideanSpace.inner_single_right]
        simp
      rw [heq1]
      exact (abs_sub _ _).trans (by linarith [hpt_le q₁ hq₁, hpt_le q₀ hq₀])
    have hw0 : |w 0| ≤ 3 / 20 := by
      have heq0 : 2 * w 0 = ⟪w, q₂ - p⟫ - ⟪w, q₀ - p⟫ := by
        have : ⟪w, q₂ - p⟫ - ⟪w, q₀ - p⟫ = ⟪w, q₂ - q₀⟫ := by
          rw [← inner_sub_right]; congr 1; abel
        rw [this, show q₂ - q₀ = EuclideanSpace.single (0 : Fin 2) 2 by simp [q₂, q₀],
          EuclideanSpace.inner_single_right]
        simp
      have h2w0 : |2 * w 0| ≤ 3 / 10 := by
        rw [heq0]
        exact (abs_sub _ _).trans (by linarith [hpt_le q₂ hq₂, hpt_le q₀ hq₀])
      rw [abs_mul, abs_of_pos two_pos] at h2w0
      linarith
    have hnorm_sq : w 0 ^ 2 + w 1 ^ 2 = 1 := by
      have hsq : ‖w‖ ^ 2 = 1 := by rw [hw_norm, one_pow]
      rwa [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs,
        Real.norm_eq_abs, sq_abs] at hsq
    have hw0_sq : w 0 ^ 2 ≤ (3 / 20 : ℝ) ^ 2 := by
      rw [← sq_abs (w 0)]; exact sq_le_sq' (by linarith [abs_nonneg (w 0)]) hw0
    have hw1_sq : w 1 ^ 2 ≤ (3 / 10 : ℝ) ^ 2 := by
      rw [← sq_abs (w 1)]; exact sq_le_sq' (by linarith [abs_nonneg (w 1)]) hw1
    nlinarith

end Papers.arxiv_2509_26547
