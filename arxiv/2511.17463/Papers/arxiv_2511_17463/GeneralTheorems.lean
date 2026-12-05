module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jared N. Lakhani, "Extending the
   Accelerated Failure Conditionals Model to Location-Scale Families", arXiv:2511.17463 (v1),
   https://arxiv.org/abs/2511.17463. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Dependence.Correlation
public import PaperLib.Statistics.Survival.Defs
public import Mathlib.Probability.Moments.Covariance
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.PiSystem
import Mathlib.Probability.Independence.Basic
import TauCeti.Probability.Moments.Covariance

/-!
# General Covariance and Shift Theorems for Accelerated Failure Conditionals

This module formalizes Appendix A ("General Theorems") of Jared N. Lakhani,
*Extending the Accelerated Failure Conditionals Model to Location-Scale Families*:

1. **Hoeffding's covariance identity** (`hoeffding_covariance_nonneg_real` and
   `hoeffding_covariance_nonneg_real_swap`): for square-integrable real random variables `X, Y`
   on a probability space `(Ω, P)` with `0 ≤ X` almost surely, `cov[X, Y; P]` equals the double
   integral over `(0, ∞) × ℝ` of `P(X > x, Y > y) - P(X > x) P(Y > y)`.
2. **Zero covariance under symmetric conditional survival** (`afc_covariance_eq_zero_of_symmetric`):
   when `P(Y > y | X > x) = S₁((y - μ) / β(x))` with constant location `μ` and `S₁` symmetric
   about `0`, `cov[X, Y; P] = 0`.
3. **Covariance sign and independence under monotone/constant location**
   (`afc_covariance_nonpos_of_location_le`, `afc_covariance_nonneg_of_location_ge`,
   `afc_covariance_nonpos_of_deriv_location_nonpos`,
   `afc_covariance_nonneg_of_deriv_location_nonneg`,
   `afc_indep_and_covariance_eq_zero_of_const_location`): when `β` is constant and `μ(x)` is
   non-increasing (resp. non-decreasing, constant), `cov[X, Y; P] ≤ 0` (resp. `0 ≤ cov[X, Y; P]`,
   `X ⟂ᵢ[P] Y` and `cov[X, Y; P] = 0`).
4. **Survival-function shift identity** (`integral_survivalFun_shift_sub`): for any probability
   measure `ν` on `ℝ`, scale `β > 0`, and locations `μ, γ ∈ ℝ`,
   `∫ y : ℝ, (survivalFun ν ((y - μ) / β) - survivalFun ν ((y - γ) / β)) = μ - γ`.

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2511_17463

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

/-! ### Auxiliary indicator-difference and survival lemmas -/

private lemma integrable_indicator_one {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {s : Set α} (hs : MeasurableSet s) (hfin : μ s ≠ ⊤) :
    Integrable (s.indicator (1 : α → ℝ)) μ :=
  (integrableOn_const hfin).integrable_indicator hs

private lemma integral_indicator_one {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {s : Set α} (hs : MeasurableSet s) :
    ∫ x : α, s.indicator (1 : α → ℝ) x ∂μ = μ.real s := by
  have h : (fun x : α ↦ s.indicator (1 : α → ℝ) x) = s.indicator (fun _ ↦ (1 : ℝ)) := rfl
  rw [h, integral_indicator_const (1 : ℝ) hs, smul_eq_mul, mul_one]

private lemma norm_indicator_one (s : Set ℝ) (y : ℝ) :
    ‖s.indicator (1 : ℝ → ℝ) y‖ = s.indicator (1 : ℝ → ℝ) y :=
  Real.norm_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) y)

private lemma survivalFun_map_eq_measureReal_Ioi
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Ω → ℝ} (hZ : AEMeasurable Z P) (z : ℝ) :
    survivalFun (P.map Z) z = P.real {ω | z < Z ω} := by
  have : IsProbabilityMeasure (P.map Z) :=
    (Measure.isProbabilityMeasure_map_iff hZ).mpr inferInstance
  rw [survivalFun_eq_measureReal_Ioi, measureReal_def, measureReal_def,
    Measure.map_apply_of_aemeasurable hZ measurableSet_Ioi]; rfl

private lemma integrableOn_indicator_Iio_Ioi_zero (a : ℝ) :
    IntegrableOn (Set.indicator (Set.Iio a) (1 : ℝ → ℝ)) (Set.Ioi (0 : ℝ)) := by
  have h_eq : Set.EqOn (Set.indicator (Set.Iio a) (1 : ℝ → ℝ))
      (Set.indicator (Set.Ioo 0 a) (1 : ℝ → ℝ)) (Set.Ioi 0) := by
    intro x hx; simp only [Set.mem_Ioi] at hx; by_cases hxa : x < a <;> simp [hx, hxa]
  exact ((integrable_indicator_one measurableSet_Ioo measure_Ioo_lt_top.ne).integrableOn).congr_fun
    h_eq.symm measurableSet_Ioi

private lemma indicator_Iio_sub_eq (c d : ℝ) :
    (fun y : ℝ ↦ Set.indicator (Set.Iio c) (1 : ℝ → ℝ) y - Set.indicator (Set.Iio d) 1 y) =
      if c ≤ d then fun y ↦ -Set.indicator (Set.Ico c d) (1 : ℝ → ℝ) y
      else Set.indicator (Set.Ico d c) (1 : ℝ → ℝ) := by
  ext y; split_ifs with hcd
  · by_cases hyc : y < c
    · simp [hyc, lt_of_lt_of_le hyc hcd, not_le.mpr hyc]
    · by_cases hyd : y < d <;> simp [hyc, hyd, not_lt.mp hyc]
  · have hdc : d ≤ c := le_of_not_ge hcd
    by_cases hyd : y < d
    · simp [hyd, lt_of_lt_of_le hyd hdc, not_le.mpr hyd]
    · by_cases hyc : y < c <;> simp [hyd, hyc, not_lt.mp hyd]

private lemma integrable_indicator_Iio_sub (c d : ℝ) :
    Integrable (fun y : ℝ ↦
      Set.indicator (Set.Iio c) (1 : ℝ → ℝ) y - Set.indicator (Set.Iio d) 1 y) := by
  rw [indicator_Iio_sub_eq]; split_ifs
  · exact (integrable_indicator_one measurableSet_Ico measure_Ico_lt_top.ne).neg
  · exact integrable_indicator_one measurableSet_Ico measure_Ico_lt_top.ne

private lemma integral_indicator_Iio_sub (c d : ℝ) :
    ∫ y : ℝ, (Set.indicator (Set.Iio c) (1 : ℝ → ℝ) y - Set.indicator (Set.Iio d) 1 y) =
      c - d := by
  rw [indicator_Iio_sub_eq]; split_ifs with hcd
  · rw [integral_neg, integral_indicator_one measurableSet_Ico,
      Real.volume_real_Ico_of_le hcd, neg_sub]
  · rw [integral_indicator_one measurableSet_Ico, Real.volume_real_Ico_of_le (le_of_not_ge hcd)]

private lemma integral_norm_indicator_Iio_sub (c d : ℝ) :
    ∫ y : ℝ, ‖Set.indicator (Set.Iio c) (1 : ℝ → ℝ) y - Set.indicator (Set.Iio d) 1 y‖ =
      |c - d| := by
  simp_rw [congrFun (indicator_Iio_sub_eq c d)]; split_ifs with hcd
  · simp_rw [norm_neg, norm_indicator_one]
    rw [integral_indicator_one measurableSet_Ico, Real.volume_real_Ico_of_le hcd,
      abs_of_nonpos (sub_nonpos.mpr hcd), neg_sub]
  · simp_rw [norm_indicator_one]
    rw [integral_indicator_one measurableSet_Ico, Real.volume_real_Ico_of_le (le_of_not_ge hcd),
      abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge hcd))]

private lemma integral_Ioi_zero_indicator_Ico {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    ∫ x in Set.Ioi (0 : ℝ), Set.indicator (Set.Ico u v) (1 : ℝ → ℝ) x = v - u := by
  rw [setIntegral_indicator measurableSet_Ico]
  simp only [Pi.one_apply, setIntegral_const, smul_eq_mul, mul_one]
  refine le_antisymm
    ((measureReal_mono Set.inter_subset_right measure_Ico_lt_top.ne).trans_eq
      (Real.volume_real_Ico_of_le huv)) ?_
  calc v - u = volume.real (Set.Ioo u v) := (Real.volume_real_Ioo_of_le huv).symm
    _ ≤ volume.real (Set.Ioi (0 : ℝ) ∩ Set.Ico u v) :=
        measureReal_mono (fun x hx ↦ ⟨lt_of_le_of_lt hu hx.1, hx.1.le, hx.2⟩)
          (ne_top_of_le_ne_top measure_Ico_lt_top.ne (measure_mono Set.inter_subset_right))

private lemma integral_Ioi_zero_indicator_Iio_sub {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∫ x in Set.Ioi (0 : ℝ),
      (Set.indicator (Set.Iio a) (1 : ℝ → ℝ) x - Set.indicator (Set.Iio b) 1 x) = a - b := by
  simp_rw [congrFun (indicator_Iio_sub_eq a b)]; split_ifs with hab
  · rw [integral_neg, integral_Ioi_zero_indicator_Ico ha hab, neg_sub]
  · exact integral_Ioi_zero_indicator_Ico hb (le_of_not_ge hab)

private lemma integral_Ioi_zero_norm_indicator_Iio_sub {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∫ x in Set.Ioi (0 : ℝ),
      ‖Set.indicator (Set.Iio a) (1 : ℝ → ℝ) x - Set.indicator (Set.Iio b) 1 x‖ = |a - b| := by
  simp_rw [congrFun (indicator_Iio_sub_eq a b)]; split_ifs with hab
  · simp_rw [norm_neg, norm_indicator_one]
    rw [integral_Ioi_zero_indicator_Ico ha hab, abs_of_nonpos (sub_nonpos.mpr hab), neg_sub]
  · simp_rw [norm_indicator_one]
    rw [integral_Ioi_zero_indicator_Ico hb (le_of_not_ge hab),
      abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge hab))]

/-! ### Section 1: Hoeffding's Covariance Identity -/

private lemma measurable_indicator_lt {Ω : Type*} [MeasurableSpace Ω] {Z : Ω → ℝ}
    (hZ : Measurable Z) :
    Measurable (fun p : Ω × ℝ ↦ Set.indicator (Set.Iio (Z p.1)) (1 : ℝ → ℝ) p.2) := by
  have h_eq : (fun p : Ω × ℝ ↦ Set.indicator (Set.Iio (Z p.1)) (1 : ℝ → ℝ) p.2) =
      Set.indicator {p : Ω × ℝ | p.2 < Z p.1} 1 := by ext p; simp [Set.indicator_apply]
  rw [h_eq]; exact measurable_const.indicator
    (measurableSet_lt measurable_snd (hZ.comp measurable_fst))

private lemma integral_prod_hoeffding_kernel_inner
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y) (x y : ℝ) :
    ∫ p : Ω × Ω,
      (Set.indicator (Set.Iio (X p.1)) (1 : ℝ → ℝ) x - Set.indicator (Set.Iio (X p.2)) 1 x) *
      (Set.indicator (Set.Iio (Y p.1)) (1 : ℝ → ℝ) y - Set.indicator (Set.Iio (Y p.2)) 1 y)
      ∂(P.prod P) =
    2 * (P.real {ω | x < X ω ∧ y < Y ω} -
      survivalFun (P.map X) x * survivalFun (P.map Y) y) := by
  let BX : Set Ω := {ω | x < X ω}
  let BY : Set Ω := {ω | y < Y ω}
  have hBX : MeasurableSet BX := measurableSet_lt measurable_const hX
  have hBY : MeasurableSet BY := measurableSet_lt measurable_const hY
  have hBXY : MeasurableSet (BX ∩ BY) := hBX.inter hBY
  have h1 : Integrable (fun p : Ω × Ω ↦ Set.indicator (BX ∩ BY) (1 : Ω → ℝ) p.1) (P.prod P) :=
    (integrable_indicator_one hBXY (measure_ne_top P _)).comp_fst P
  have h2 : Integrable (fun p : Ω × Ω ↦
      Set.indicator BX (1 : Ω → ℝ) p.1 * Set.indicator BY 1 p.2) (P.prod P) :=
    (integrable_indicator_one hBX (measure_ne_top P _)).mul_prod
      (integrable_indicator_one hBY (measure_ne_top P _))
  have h3 : Integrable (fun p : Ω × Ω ↦
      Set.indicator BX (1 : Ω → ℝ) p.2 * Set.indicator BY 1 p.1) (P.prod P) :=
    ((integrable_indicator_one hBY (measure_ne_top P _)).mul_prod
      (integrable_indicator_one hBX (measure_ne_top P _))).congr
      (Eventually.of_forall fun p ↦ mul_comm _ _)
  have h4 : Integrable (fun p : Ω × Ω ↦ Set.indicator (BX ∩ BY) (1 : Ω → ℝ) p.2) (P.prod P) :=
    (integrable_indicator_one hBXY (measure_ne_top P _)).comp_snd P
  have hexp : (fun p : Ω × Ω ↦
      (Set.indicator (Set.Iio (X p.1)) (1 : ℝ → ℝ) x - Set.indicator (Set.Iio (X p.2)) 1 x) *
      (Set.indicator (Set.Iio (Y p.1)) (1 : ℝ → ℝ) y - Set.indicator (Set.Iio (Y p.2)) 1 y)) =
      fun p : Ω × Ω ↦
        (Set.indicator (BX ∩ BY) (1 : Ω → ℝ) p.1 -
          Set.indicator BX (1 : Ω → ℝ) p.1 * Set.indicator BY 1 p.2) +
        (Set.indicator (BX ∩ BY) (1 : Ω → ℝ) p.2 -
          Set.indicator BX (1 : Ω → ℝ) p.2 * Set.indicator BY 1 p.1) := by
    ext p; by_cases hx1 : x < X p.1 <;> by_cases hx2 : x < X p.2 <;>
      by_cases hy1 : y < Y p.1 <;> by_cases hy2 : y < Y p.2 <;> simp [BX, BY, hx1, hx2, hy1, hy2]
  have h_swap : ∫ a : Ω × Ω, BX.indicator (1 : Ω → ℝ) a.2 * BY.indicator 1 a.1 ∂(P.prod P) =
      ∫ a : Ω × Ω, BY.indicator (1 : Ω → ℝ) a.1 * BX.indicator 1 a.2 ∂(P.prod P) :=
    integral_congr_ae (Eventually.of_forall fun a ↦ mul_comm _ _)
  rw [hexp,
    integral_add
      (f := fun p : Ω × Ω ↦ Set.indicator (BX ∩ BY) (1 : Ω → ℝ) p.1 -
        Set.indicator BX (1 : Ω → ℝ) p.1 * Set.indicator BY 1 p.2)
      (g := fun p : Ω × Ω ↦ Set.indicator (BX ∩ BY) (1 : Ω → ℝ) p.2 -
        Set.indicator BX (1 : Ω → ℝ) p.2 * Set.indicator BY 1 p.1)
      (h1.sub h2) (h4.sub h3),
    integral_sub h1 h2, integral_sub h4 h3, integral_fun_fst, integral_fun_snd, h_swap,
    integral_prod_mul (Set.indicator BX (1 : Ω → ℝ)) (Set.indicator BY (1 : Ω → ℝ)),
    integral_prod_mul (Set.indicator BY (1 : Ω → ℝ)) (Set.indicator BX (1 : Ω → ℝ)),
    probReal_univ, one_smul, integral_indicator_one hBXY, integral_indicator_one hBX,
    integral_indicator_one hBY, survivalFun_map_eq_measureReal_Ioi hX.aemeasurable,
    survivalFun_map_eq_measureReal_Ioi hY.aemeasurable]
  have hset : BX ∩ BY = {ω | x < X ω ∧ y < Y ω} := rfl
  rw [hset]; ring

private lemma hoeffding_covariance_and_integrable
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : Ω → ℝ} (hX : MemLp X 2 P) (hY : MemLp Y 2 P) (hX_nonneg : ∀ᵐ ω ∂P, 0 ≤ X ω) :
    Integrable (fun q : ℝ × ℝ ↦
      P.real {ω | q.1 < X ω ∧ q.2 < Y ω} -
        survivalFun (P.map X) q.1 * survivalFun (P.map Y) q.2)
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod volume) ∧
    cov[X, Y; P] = ∫ x in Set.Ioi (0 : ℝ), ∫ y : ℝ,
      (P.real {ω | x < X ω ∧ y < Y ω} -
        survivalFun (P.map X) x * survivalFun (P.map Y) y) := by
  let X' := hX.aemeasurable.mk X
  let Y' := hY.aemeasurable.mk Y
  have hXX' : X =ᵐ[P] X' := hX.aemeasurable.ae_eq_mk
  have hYY' : Y =ᵐ[P] Y' := hY.aemeasurable.ae_eq_mk
  have hXm : Measurable X' := hX.aemeasurable.measurable_mk
  have hYm : Measurable Y' := hY.aemeasurable.measurable_mk
  have hX'_nn : ∀ᵐ ω ∂P, 0 ≤ X' ω := by
    filter_upwards [hX_nonneg, hXX'] with ω h0 h1; rwa [← h1]
  let H : ℝ × ℝ → ℝ := fun q ↦
    P.real {ω | q.1 < X ω ∧ q.2 < Y ω} - survivalFun (P.map X) q.1 * survivalFun (P.map Y) q.2
  let μ₁ := P.prod P
  let μ₂ : Measure (ℝ × ℝ) := (volume.restrict (Set.Ioi (0 : ℝ))).prod volume
  let K : (Ω × Ω) × (ℝ × ℝ) → ℝ := fun pq ↦
    (Set.indicator (Set.Iio (X' pq.1.1)) (1 : ℝ → ℝ) pq.2.1 -
      Set.indicator (Set.Iio (X' pq.1.2)) 1 pq.2.1) *
    (Set.indicator (Set.Iio (Y' pq.1.1)) (1 : ℝ → ℝ) pq.2.2 -
      Set.indicator (Set.Iio (Y' pq.1.2)) 1 pq.2.2)
  have hK_meas : Measurable K :=
    (((measurable_indicator_lt hXm).comp (measurable_fst.fst.prodMk measurable_snd.fst)).sub
      ((measurable_indicator_lt hXm).comp (measurable_fst.snd.prodMk measurable_snd.fst))).mul
    (((measurable_indicator_lt hYm).comp (measurable_fst.fst.prodMk measurable_snd.snd)).sub
      ((measurable_indicator_lt hYm).comp (measurable_fst.snd.prodMk measurable_snd.snd)))
  have hae_nonneg : ∀ᵐ p ∂μ₁, 0 ≤ X' p.1 ∧ 0 ≤ X' p.2 :=
    (Measure.quasiMeasurePreserving_fst (μ := P) (ν := P)).ae hX'_nn |>.and
      ((Measure.quasiMeasurePreserving_snd (μ := P) (ν := P)).ae hX'_nn)
  have hK : Integrable K (μ₁.prod μ₂) := by
    rw [integrable_prod_iff hK_meas.aestronglyMeasurable]
    refine ⟨?_, ?_⟩
    · filter_upwards [hae_nonneg] with p _
      exact ((integrableOn_indicator_Iio_Ioi_zero (X' p.1)).sub
        (integrableOn_indicator_Iio_Ioi_zero (X' p.2))).mul_prod
        (integrable_indicator_Iio_sub (Y' p.1) (Y' p.2))
    · have h_norm_eq : (fun p : Ω × Ω ↦ ∫ q, ‖K (p, q)‖ ∂μ₂) =ᵐ[μ₁]
          fun p : Ω × Ω ↦ ‖(X' p.1 - X' p.2) * (Y' p.1 - Y' p.2)‖ := by
        filter_upwards [hae_nonneg] with p ⟨hp1, hp2⟩
        dsimp only [K, μ₂]; simp_rw [norm_mul]
        rw [integral_prod_mul (fun x ↦ ‖Set.indicator (Set.Iio (X' p.1)) (1 : ℝ → ℝ) x -
              Set.indicator (Set.Iio (X' p.2)) 1 x‖)
            (fun y ↦ ‖Set.indicator (Set.Iio (Y' p.1)) (1 : ℝ → ℝ) y -
              Set.indicator (Set.Iio (Y' p.2)) 1 y‖),
          integral_Ioi_zero_norm_indicator_Iio_sub hp1 hp2,
          integral_norm_indicator_Iio_sub, Real.norm_eq_abs, Real.norm_eq_abs]
      exact ((integrable_sub_mul_sub_prod (hX.ae_eq hXX') (hY.ae_eq hYY')).norm).congr
        h_norm_eq.symm
  have h_inner_q : (fun q : ℝ × ℝ ↦ ∫ p : Ω × Ω, K (p, q) ∂μ₁) = fun q : ℝ × ℝ ↦ 2 * H q := by
    ext q; dsimp only [H]
    rw [integral_prod_hoeffding_kernel_inner hXm hYm q.1 q.2,
      Measure.map_congr hXX', Measure.map_congr hYY']
    congr 2; refine measureReal_congr ?_
    filter_upwards [hXX', hYY'] with ω h1 h2; simp [h1, h2]
  have h_ker_int : Integrable H μ₂ := by
    have h2 : Integrable (fun q : ℝ × ℝ ↦ 2 * H q) μ₂ := by
      rw [← h_inner_q]; exact hK.integral_prod_right
    simpa using h2.const_mul (2⁻¹ : ℝ)
  refine ⟨h_ker_int, ?_⟩
  have h_iter1 : ∫ p : Ω × Ω, ∫ q : ℝ × ℝ, K (p, q) ∂μ₂ ∂μ₁ = 2 * cov[X, Y; P] := by
    have h_inner_p : (fun p : Ω × Ω ↦ ∫ q : ℝ × ℝ, K (p, q) ∂μ₂) =ᵐ[μ₁]
        fun p : Ω × Ω ↦ (X' p.1 - X' p.2) * (Y' p.1 - Y' p.2) := by
      filter_upwards [hae_nonneg] with p ⟨hp1, hp2⟩
      dsimp only [K, μ₂]
      rw [integral_prod_mul (fun x ↦ Set.indicator (Set.Iio (X' p.1)) (1 : ℝ → ℝ) x -
            Set.indicator (Set.Iio (X' p.2)) 1 x)
          (fun y ↦ Set.indicator (Set.Iio (Y' p.1)) (1 : ℝ → ℝ) y -
            Set.indicator (Set.Iio (Y' p.2)) 1 y),
        integral_Ioi_zero_indicator_Iio_sub hp1 hp2, integral_indicator_Iio_sub]
    rw [integral_congr_ae h_inner_p,
      integral_sub_mul_sub_prod_eq_two_mul_covariance (hX.ae_eq hXX') (hY.ae_eq hYY'),
      TauCeti.covariance_congr_ae hXX' hYY']
  have h_iter2 : ∫ q : ℝ × ℝ, ∫ p : Ω × Ω, K (p, q) ∂μ₁ ∂μ₂ =
      2 * ∫ x in Set.Ioi (0 : ℝ), ∫ y : ℝ, H (x, y) := by
    rw [h_inner_q, integral_const_mul (2 : ℝ) H, integral_prod H h_ker_int]
  have h_swap := integral_integral_swap (f := fun (p : Ω × Ω) (q : ℝ × ℝ) ↦ K (p, q)) hK
  rw [h_iter1, h_iter2] at h_swap; linarith

/-- **Hoeffding kernel joint integrability**: for square-integrable real random variables `X` and
`Y` on a probability space `(Ω, P)` with `0 ≤ X` almost surely, the Hoeffding covariance integrand
`(x, y) ↦ P.real {ω | x < X ω ∧ y < Y ω} - survivalFun (P.map X) x * survivalFun (P.map Y) y`
is jointly integrable on `(0, ∞) × ℝ` with respect to
`(volume.restrict (Set.Ioi 0)).prod volume`. -/
theorem integrable_hoeffding_kernel
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : Ω → ℝ} (hX : MemLp X 2 P) (hY : MemLp Y 2 P) (hX_nonneg : ∀ᵐ ω ∂P, 0 ≤ X ω) :
    Integrable (fun q : ℝ × ℝ ↦
      P.real {ω | q.1 < X ω ∧ q.2 < Y ω} -
        survivalFun (P.map X) q.1 * survivalFun (P.map Y) q.2)
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod volume) :=
  (hoeffding_covariance_and_integrable hX hY hX_nonneg).1

/-- **Hoeffding's covariance identity** for a nonnegative square-integrable random variable `X`
and an arbitrary square-integrable real random variable `Y` on a probability space `(Ω, P)`:
`cov[X, Y; P] = ∫ x in Set.Ioi 0, ∫ y, (P.real {ω | x < X ω ∧ y < Y ω} - S_X(x) * S_Y(y))`. -/
theorem hoeffding_covariance_nonneg_real
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : Ω → ℝ} (hX : MemLp X 2 P) (hY : MemLp Y 2 P) (hX_nonneg : ∀ᵐ ω ∂P, 0 ≤ X ω) :
    cov[X, Y; P] = ∫ x in Set.Ioi (0 : ℝ), ∫ y : ℝ,
      (P.real {ω | x < X ω ∧ y < Y ω} -
        survivalFun (P.map X) x * survivalFun (P.map Y) y) :=
  (hoeffding_covariance_and_integrable hX hY hX_nonneg).2

/-- Swapped-order form of **Hoeffding's covariance identity** (equation (32) of Appendix A):
`cov[X, Y; P] = ∫ y, ∫ x in Set.Ioi 0, (P.real {ω | x < X ω ∧ y < Y ω} - S_X(x) * S_Y(y))`. -/
theorem hoeffding_covariance_nonneg_real_swap
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : Ω → ℝ} (hX : MemLp X 2 P) (hY : MemLp Y 2 P) (hX_nonneg : ∀ᵐ ω ∂P, 0 ≤ X ω) :
    cov[X, Y; P] = ∫ y : ℝ, ∫ x in Set.Ioi (0 : ℝ),
      (P.real {ω | x < X ω ∧ y < Y ω} -
        survivalFun (P.map X) x * survivalFun (P.map Y) y) := by
  rw [hoeffding_covariance_nonneg_real hX hY hX_nonneg,
    integral_integral_swap
      (f := fun (x y : ℝ) ↦
        P.real {ω | x < X ω ∧ y < Y ω} -
          survivalFun (P.map X) x * survivalFun (P.map Y) y)
      (integrable_hoeffding_kernel hX hY hX_nonneg)]

/-- Right-limit derivation of the marginal survival function `P(Y > y) = S₁((y - μ 0) / β 0)`
from the joint survival specification `P(X > x, Y > y) = S₀(x) * S₁((y - μ x) / β x)` as `x → 0⁺`,
assuming `0 < X` almost surely. -/
theorem afc_marginal_survivalFun_of_tendsto_right
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : Ω → ℝ} (hY : AEMeasurable Y P) (hX_pos : ∀ᵐ ω ∂P, 0 < X ω)
    {S₀ S₁ μ β : ℝ → ℝ} {y : ℝ}
    (hjoint : ∀ x > 0, P.real {ω | x < X ω ∧ y < Y ω} = S₀ x * S₁ ((y - μ x) / β x))
    (hS₀ : Tendsto S₀ (𝓝[>] 0) (𝓝 1)) (hμ : Tendsto μ (𝓝[>] 0) (𝓝 (μ 0)))
    (hβ : Tendsto β (𝓝[>] 0) (𝓝 (β 0))) (hβ₀ : β 0 ≠ 0)
    (hS₁ : ContinuousAt S₁ ((y - μ 0) / β 0)) :
    survivalFun (P.map Y) y = S₁ ((y - μ 0) / β 0) := by
  have h_lim_rhs : Tendsto (fun x ↦ S₀ x * S₁ ((y - μ x) / β x)) (𝓝[>] 0)
      (𝓝 (S₁ ((y - μ 0) / β 0))) := by
    simpa using hS₀.mul (hS₁.tendsto.comp ((tendsto_const_nhds.sub hμ).div hβ hβ₀))
  have h_lim_lhs : Tendsto (fun x ↦ P.real {ω | x < X ω ∧ y < Y ω}) (𝓝[>] 0)
      (𝓝 (survivalFun (P.map Y) y)) := by
    have h_target : survivalFun (P.map Y) y = P.real {ω | 0 < X ω ∧ y < Y ω} := by
      rw [survivalFun_map_eq_measureReal_Ioi hY]
      refine measureReal_congr ?_; filter_upwards [hX_pos] with ω h0; simp [h0]
    rw [h_target, Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    have h_seq : Tendsto (fun n : ℕ ↦ P.real {ω | (1 / (n + 1 : ℝ)) < X ω ∧ y < Y ω})
        atTop (𝓝 (P.real {ω | 0 < X ω ∧ y < Y ω})) := by
      have h_union : (⋃ n : ℕ, {ω | (1 / (n + 1 : ℝ)) < X ω ∧ y < Y ω}) =
          {ω | 0 < X ω ∧ y < Y ω} := by
        ext ω; simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
        refine ⟨fun ⟨_, hn, hy⟩ ↦ ⟨lt_trans (by positivity) hn, hy⟩, fun ⟨h0, hy⟩ ↦ ?_⟩
        obtain ⟨k, hk⟩ := exists_nat_gt (1 / X ω)
        refine ⟨k, ?_, hy⟩; rw [div_lt_iff₀ (by positivity)]
        have h2 := (div_lt_iff₀ h0).mp (lt_trans hk (lt_add_one _)); linarith
      rw [← h_union]
      refine (ENNReal.tendsto_toReal (measure_ne_top P _)).comp
        (tendsto_measure_iUnion_atTop fun i j hij ω h ↦ ⟨lt_of_le_of_lt
          (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hij)) h.1,
          h.2⟩)
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp h_seq ε hε
    refine ⟨1 / (N + 1 : ℝ), by positivity, fun x hx0 hx_dist ↦ ?_⟩
    simp only [Set.mem_Ioi] at hx0; rw [Real.dist_eq, sub_zero, abs_of_pos hx0] at hx_dist
    have h_mono2 := measureReal_mono (s₁ := {ω | x < X ω ∧ y < Y ω})
      (s₂ := {ω | 0 < X ω ∧ y < Y ω}) (fun ω h ↦ ⟨lt_trans hx0 h.1, h.2⟩) (measure_ne_top P _)
    have h_monoN := measureReal_mono (s₁ := {ω | (1 / (N + 1 : ℝ)) < X ω ∧ y < Y ω})
      (s₂ := {ω | 0 < X ω ∧ y < Y ω}) (fun ω h ↦ ⟨lt_trans (by positivity) h.1, h.2⟩)
      (measure_ne_top P _)
    have h_mono_xN := measureReal_mono (s₁ := {ω | (1 / (N + 1 : ℝ)) < X ω ∧ y < Y ω})
      (s₂ := {ω | x < X ω ∧ y < Y ω}) (fun ω h ↦ ⟨lt_trans hx_dist h.1, h.2⟩) (measure_ne_top P _)
    have hN0 := hN N le_rfl
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr h_monoN), neg_sub] at hN0
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr h_mono2), neg_sub]; linarith
  exact tendsto_nhds_unique (h_lim_lhs.congr' (by
    filter_upwards [self_mem_nhdsWithin] with x hx; exact hjoint x hx)) h_lim_rhs

/-! ### Section 2: Theorem 1 (Symmetric Conditional Survival) -/

/-- **Theorem 1** (`\label{thm: cov(x, y) symmetric}`, Appendix A):
In an accelerated conditionals model with joint survival
`P(X > x, Y > y) = S₀(x) * S₁((y - μ) / β(x))` for `x > 0`, constant location `μ`, positive scale
`β(x) > 0` (`x ≥ 0`), marginal `P(Y > y) = S₁((y - μ) / β(0))`, and symmetric survival
`S₁(-z) = 1 - S₁(z)` for `z > 0`, we have `cov[X, Y; P] = 0`. -/
theorem afc_covariance_eq_zero_of_symmetric
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : Ω → ℝ} (hX : MemLp X 2 P) (hY : MemLp Y 2 P) (hX_nonneg : ∀ᵐ ω ∂P, 0 ≤ X ω)
    {S₀ S₁ β : ℝ → ℝ} {μ : ℝ} (hβ_pos : ∀ x > 0, 0 < β x) (hβ₀_pos : 0 < β 0)
    (hjoint : ∀ x > 0, ∀ y, P.real {ω | x < X ω ∧ y < Y ω} = S₀ x * S₁ ((y - μ) / β x))
    (hmargY : ∀ y, survivalFun (P.map Y) y = S₁ ((y - μ) / β 0))
    (hS₁_symm : ∀ z > 0, S₁ (-z) = 1 - S₁ z) :
    cov[X, Y; P] = 0 := by
  rw [hoeffding_covariance_nonneg_real hX hY hX_nonneg]
  have h_joint_int := integrable_hoeffding_kernel hX hY hX_nonneg
  let H : ℝ × ℝ → ℝ := fun q ↦
    P.real {ω | q.1 < X ω ∧ q.2 < Y ω} - survivalFun (P.map X) q.1 * survivalFun (P.map Y) q.2
  have h_ae_int := ((integrable_prod_iff h_joint_int.aestronglyMeasurable).mp h_joint_int).1
  refine integral_eq_zero_of_ae ?_
  rw [ae_restrict_iff' measurableSet_Ioi] at h_ae_int
  change ∀ᵐ x ∂(volume.restrict (Set.Ioi (0 : ℝ))), (∫ y : ℝ, H (x, y)) = 0
  rw [ae_restrict_iff' measurableSet_Ioi]
  filter_upwards [h_ae_int] with x h_int_x hx
  have h_int_x' : Integrable (fun y : ℝ ↦ H (x, y)) := h_int_x hx
  simp only [Set.mem_Ioi] at hx
  have : IsProbabilityMeasure (P.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).mpr inferInstance
  have hSX : survivalFun (P.map X) x = S₀ x := by
    have h_eq : {ω | x < X ω} = ⋃ n : ℕ, {ω | x < X ω ∧ -(n : ℝ) < Y ω} := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
      refine ⟨fun hxω ↦ ?_, fun ⟨_, hxω, _⟩ ↦ hxω⟩
      obtain ⟨n, hn⟩ := exists_nat_gt (-Y ω); exact ⟨n, hxω, by linarith⟩
    have h_lim : Tendsto (fun n : ℕ ↦ P.real {ω | x < X ω ∧ -(n : ℝ) < Y ω})
        atTop (𝓝 (P.real {ω | x < X ω})) := by
      rw [h_eq]; exact (ENNReal.tendsto_toReal (measure_ne_top P _)).comp
        (tendsto_measure_iUnion_atTop fun i j hij ω h ↦
          ⟨h.1, lt_of_le_of_lt (neg_le_neg (Nat.cast_le.mpr hij)) h.2⟩)
    have h_lim_rhs : Tendsto (fun n : ℕ ↦ S₀ x * S₁ ((-(n : ℝ) - μ) / β x)) atTop (𝓝 (S₀ x)) := by
      have h_arg : Tendsto (fun n : ℕ ↦ (-(n : ℝ) - μ) / β x) atTop atBot :=
        Tendsto.atBot_div_const (hβ_pos x hx) (tendsto_atBot_add_const_right atTop (-μ)
          (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop))
      have hS₁_atBot : Tendsto S₁ atBot (𝓝 1) := by
        have hS₁_atTop : Tendsto S₁ atTop (𝓝 0) := by
          refine ((tendsto_survivalFun_atTop (P.map Y)).comp (tendsto_atTop_add_const_left atTop μ
            (Tendsto.const_mul_atTop hβ₀_pos tendsto_id))).congr fun z ↦ ?_
          simp only [Function.comp_apply, id_eq]; rw [hmargY]; congr 1
          have hnum : μ + β 0 * z - μ = β 0 * z := by ring
          rw [hnum, mul_div_cancel_left₀ _ hβ₀_pos.ne']
        have h_neg :=
          ((tendsto_const_nhds (x := (1 : ℝ))).sub hS₁_atTop).comp tendsto_neg_atBot_atTop
        rw [sub_zero] at h_neg; refine h_neg.congr' ?_
        filter_upwards [eventually_lt_atBot (0 : ℝ)] with z hz
        simp only [Function.comp_apply]; rw [← hS₁_symm (-z) (neg_pos.mpr hz), neg_neg]
      simpa using tendsto_const_nhds.mul (hS₁_atBot.comp h_arg)
    rw [survivalFun_map_eq_measureReal_Ioi hX.aemeasurable]
    exact tendsto_nhds_unique (h_lim.congr fun n : ℕ ↦ hjoint x hx (-(n : ℝ))) h_lim_rhs
  let g : ℝ → ℝ := fun y ↦ S₀ x * (S₁ ((y - μ) / β x) - S₁ ((y - μ) / β 0))
  have hg_eq : (fun y : ℝ ↦ H (x, y)) = g := by
    ext y; dsimp only [H, g]; rw [hjoint x hx y, hSX, hmargY y]; ring
  rw [hg_eq] at h_int_x' ⊢
  have h_split : ∫ y : ℝ, g y = (∫ y in Set.Iic μ, g y) + ∫ y in Set.Ioi μ, g y := by
    rw [← setIntegral_univ, ← Set.Iic_union_Ioi, setIntegral_union (Set.Iic_disjoint_Ioi le_rfl)
      measurableSet_Ioi h_int_x'.integrableOn h_int_x'.integrableOn]
  have h_odd : Set.EqOn g (fun y ↦ -g (2 * μ - y)) (Set.Iio μ) := by
    intro y hy; simp only [Set.mem_Iio] at hy; dsimp only [g]
    have h12 : ∀ b, (y - μ) / b = -((μ - y) / b) ∧ (2 * μ - y - μ) / b = (μ - y) / b :=
      fun b ↦ ⟨by ring, by ring⟩
    rw [(h12 (β x)).1, (h12 (β 0)).1, (h12 (β x)).2, (h12 (β 0)).2,
      hS₁_symm ((μ - y) / β x) (div_pos (sub_pos.mpr hy) (hβ_pos x hx)),
      hS₁_symm ((μ - y) / β 0) (div_pos (sub_pos.mpr hy) hβ₀_pos)]; ring
  have h_refl : ∫ y in Set.Iio μ, g (2 * μ - y) = ∫ y in Set.Ioi μ, g y := by
    have hpre : (fun y : ℝ ↦ 2 * μ - y) ⁻¹' (Set.Ioi μ) = Set.Iio μ := by
      ext y; simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_Iio]
      constructor <;> intro h <;> linarith
    rw [← hpre]; exact (Measure.measurePreserving_sub_left volume (2 * μ)).setIntegral_preimage_emb
      (Homeomorph.subLeft (2 * μ)).measurableEmbedding g (Set.Ioi μ)
  rw [h_split, setIntegral_congr_set Iio_ae_eq_Iic.symm,
    setIntegral_congr_fun measurableSet_Iio h_odd, integral_neg, h_refl, neg_add_cancel]

/-! ### Section 3: Theorem 2 (Covariance Sign and Independence) -/

/-- **Theorem 2, Part 1 (non-increasing location)**:
If `μ(x) ≤ μ(0)` for all `x > 0` in the constant-scale AFC model (`β > 0`, `S₁` antitone,
`S₀(x) ≥ 0`), then `cov[X, Y; P] ≤ 0`. -/
theorem afc_covariance_nonpos_of_location_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : Ω → ℝ} (hX : MemLp X 2 P) (hY : MemLp Y 2 P) (hX_nonneg : ∀ᵐ ω ∂P, 0 ≤ X ω)
    {S₀ S₁ μ : ℝ → ℝ} {β : ℝ} (hβ : 0 < β)
    (hS₀_nonneg : ∀ x > 0, 0 ≤ S₀ x) (hS₁_anti : Antitone S₁)
    (hjoint : ∀ x > 0, ∀ y, P.real {ω | x < X ω ∧ y < Y ω} = S₀ x * S₁ ((y - μ x) / β))
    (hmargX : ∀ x > 0, survivalFun (P.map X) x = S₀ x)
    (hmargY : ∀ y, survivalFun (P.map Y) y = S₁ ((y - μ 0) / β))
    (hμ_le : ∀ x > 0, μ x ≤ μ 0) :
    cov[X, Y; P] ≤ 0 := by
  rw [hoeffding_covariance_nonneg_real_swap hX hY hX_nonneg]
  refine integral_nonpos fun y ↦ setIntegral_nonpos measurableSet_Ioi fun x hx ↦ ?_
  simp only [Set.mem_Ioi] at hx; rw [hjoint x hx y, hmargX x hx, hmargY y, ← mul_sub]
  exact mul_nonpos_of_nonneg_of_nonpos (hS₀_nonneg x hx) (sub_nonpos.mpr
    (hS₁_anti (div_le_div_of_nonneg_right (sub_le_sub_left (hμ_le x hx) y) hβ.le)))

/-- **Theorem 2, Part 2 (non-decreasing location)**:
If `μ(0) ≤ μ(x)` for all `x > 0` in the constant-scale AFC model (`β > 0`, `S₁` antitone,
`S₀(x) ≥ 0`), then `0 ≤ cov[X, Y; P]`. -/
theorem afc_covariance_nonneg_of_location_ge
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : Ω → ℝ} (hX : MemLp X 2 P) (hY : MemLp Y 2 P) (hX_nonneg : ∀ᵐ ω ∂P, 0 ≤ X ω)
    {S₀ S₁ μ : ℝ → ℝ} {β : ℝ} (hβ : 0 < β)
    (hS₀_nonneg : ∀ x > 0, 0 ≤ S₀ x) (hS₁_anti : Antitone S₁)
    (hjoint : ∀ x > 0, ∀ y, P.real {ω | x < X ω ∧ y < Y ω} = S₀ x * S₁ ((y - μ x) / β))
    (hmargX : ∀ x > 0, survivalFun (P.map X) x = S₀ x)
    (hmargY : ∀ y, survivalFun (P.map Y) y = S₁ ((y - μ 0) / β))
    (hμ_ge : ∀ x > 0, μ 0 ≤ μ x) :
    0 ≤ cov[X, Y; P] := by
  rw [hoeffding_covariance_nonneg_real_swap hX hY hX_nonneg]
  refine integral_nonneg fun y ↦ setIntegral_nonneg measurableSet_Ioi fun x hx ↦ ?_
  simp only [Set.mem_Ioi] at hx; rw [hjoint x hx y, hmargX x hx, hmargY y, ← mul_sub]
  exact mul_nonneg (hS₀_nonneg x hx) (sub_nonneg.mpr
    (hS₁_anti (div_le_div_of_nonneg_right (sub_le_sub_left (hμ_ge x hx) y) hβ.le)))

/-- **Theorem 2, Part 1 (derivative form)**: if `μ` is right-continuous at `0` and `μ'(x) ≤ 0`
for all `x > 0`, then `cov[X, Y; P] ≤ 0`. -/
theorem afc_covariance_nonpos_of_deriv_location_nonpos
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : Ω → ℝ} (hX : MemLp X 2 P) (hY : MemLp Y 2 P) (hX_nonneg : ∀ᵐ ω ∂P, 0 ≤ X ω)
    {S₀ S₁ μ μ' : ℝ → ℝ} {β : ℝ} (hβ : 0 < β)
    (hS₀_nonneg : ∀ x > 0, 0 ≤ S₀ x) (hS₁_anti : Antitone S₁)
    (hjoint : ∀ x > 0, ∀ y, P.real {ω | x < X ω ∧ y < Y ω} = S₀ x * S₁ ((y - μ x) / β))
    (hmargX : ∀ x > 0, survivalFun (P.map X) x = S₀ x)
    (hmargY : ∀ y, survivalFun (P.map Y) y = S₁ ((y - μ 0) / β))
    (hμ_cont : ContinuousWithinAt μ (Set.Ici 0) 0)
    (hμ_deriv : ∀ x > 0, HasDerivAt μ (μ' x) x) (hμ'_nonpos : ∀ x > 0, μ' x ≤ 0) :
    cov[X, Y; P] ≤ 0 := by
  have h_anti : AntitoneOn μ (Set.Ici 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun x hx ↦ (eq_or_lt_of_le hx).elim (fun h ↦ h ▸ hμ_cont)
        (fun h ↦ (hμ_deriv x h).continuousAt.continuousWithinAt))
      (fun x hx ↦ by
        rw [interior_Ici] at hx; exact (hμ_deriv x hx).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ by rw [interior_Ici] at hx; rw [(hμ_deriv x hx).deriv]; exact hμ'_nonpos x hx)
  exact afc_covariance_nonpos_of_location_le hX hY hX_nonneg hβ hS₀_nonneg hS₁_anti
    hjoint hmargX hmargY fun x hx ↦ h_anti (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hx.le hx.le

/-- **Theorem 2, Part 2 (derivative form)**: if `μ` is right-continuous at `0` and `0 ≤ μ'(x)`
for all `x > 0`, then `0 ≤ cov[X, Y; P]`. -/
theorem afc_covariance_nonneg_of_deriv_location_nonneg
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : Ω → ℝ} (hX : MemLp X 2 P) (hY : MemLp Y 2 P) (hX_nonneg : ∀ᵐ ω ∂P, 0 ≤ X ω)
    {S₀ S₁ μ μ' : ℝ → ℝ} {β : ℝ} (hβ : 0 < β)
    (hS₀_nonneg : ∀ x > 0, 0 ≤ S₀ x) (hS₁_anti : Antitone S₁)
    (hjoint : ∀ x > 0, ∀ y, P.real {ω | x < X ω ∧ y < Y ω} = S₀ x * S₁ ((y - μ x) / β))
    (hmargX : ∀ x > 0, survivalFun (P.map X) x = S₀ x)
    (hmargY : ∀ y, survivalFun (P.map Y) y = S₁ ((y - μ 0) / β))
    (hμ_cont : ContinuousWithinAt μ (Set.Ici 0) 0)
    (hμ_deriv : ∀ x > 0, HasDerivAt μ (μ' x) x) (hμ'_nonneg : ∀ x > 0, 0 ≤ μ' x) :
    0 ≤ cov[X, Y; P] := by
  have h_mono : MonotoneOn μ (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x hx ↦ (eq_or_lt_of_le hx).elim (fun h ↦ h ▸ hμ_cont)
        (fun h ↦ (hμ_deriv x h).continuousAt.continuousWithinAt))
      (fun x hx ↦ by
        rw [interior_Ici] at hx; exact (hμ_deriv x hx).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ by rw [interior_Ici] at hx; rw [(hμ_deriv x hx).deriv]; exact hμ'_nonneg x hx)
  exact afc_covariance_nonneg_of_location_ge hX hY hX_nonneg hβ hS₀_nonneg hS₁_anti
    hjoint hmargX hmargY fun x hx ↦ h_mono (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hx.le hx.le

private lemma prob_inter_preimage_eq_mul_of_Ioi_right
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {A : Set Ω} (hA : MeasurableSet A) {Z : Ω → ℝ} (hZ : Measurable Z)
    (h_Ioi : ∀ x : ℝ, P (A ∩ Z ⁻¹' Set.Ioi x) = P A * P (Z ⁻¹' Set.Ioi x)) :
    ∀ t : Set ℝ, MeasurableSet t → P (A ∩ Z ⁻¹' t) = P A * P (Z ⁻¹' t) := by
  have h_pi : IsPiSystem (Set.range (Set.Ioi : ℝ → Set ℝ)) := by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ _; exact ⟨a ⊔ b, Set.Ioi_inter_Ioi.symm⟩
  intro t ht
  refine MeasurableSpace.induction_on_inter
    (s := Set.range (Set.Ioi : ℝ → Set ℝ)) (borel_eq_generateFrom_Ioi ℝ) h_pi
    (by simp) (by rintro _ ⟨b, rfl⟩; exact h_Ioi b) ?_ ?_ t ht
  · intro v hv ih
    have h1 : P (A ∩ Z ⁻¹' v) + P (A ∩ Z ⁻¹' vᶜ) = P A := by
      rw [← measure_union (μ := P) (Disjoint.mono Set.inter_subset_right Set.inter_subset_right
        (disjoint_compl_right.preimage Z)) (hA.inter (hZ hv.compl)),
        ← Set.inter_union_distrib_left, ← Set.preimage_union, Set.union_compl_self,
        Set.preimage_univ, Set.inter_univ]
    have h2 : P (Z ⁻¹' v) + P (Z ⁻¹' vᶜ) = 1 := by
      rw [← measure_union (μ := P) (disjoint_compl_right.preimage Z) (hZ hv.compl),
        ← Set.preimage_union, Set.union_compl_self, Set.preimage_univ, measure_univ]
    have h3 : P A * P (Z ⁻¹' v) + P A * P (Z ⁻¹' vᶜ) = P A := by rw [← mul_add, h2, mul_one]
    rw [← h3, ih] at h1
    exact (ENNReal.add_right_inj (ENNReal.mul_ne_top (measure_ne_top P _)
      (measure_ne_top P _))).mp h1
  · intro f hdisj hf ih
    rw [Set.preimage_iUnion, Set.inter_iUnion,
      measure_iUnion (μ := P) (fun i j hij ↦ Disjoint.mono Set.inter_subset_right
        Set.inter_subset_right ((hdisj hij).preimage Z)) (fun i ↦ hA.inter (hZ (hf i))),
      measure_iUnion (μ := P) (fun i j hij ↦ (hdisj hij).preimage Z) (fun i ↦ hZ (hf i)),
      ← ENNReal.tsum_mul_left]
    exact tsum_congr ih

/-- **Theorem 2, Part 3 (constant location implies independence and zero covariance)**:
When `μ(x) = μ(0)` for all `x > 0` and `0 < X` almost surely, `X` and `Y` are independent
(`X ⟂ᵢ[P] Y`) and `cov[X, Y; P] = 0`. -/
theorem afc_indep_and_covariance_eq_zero_of_const_location
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : Ω → ℝ} (hX : MemLp X 2 P) (hY : MemLp Y 2 P) (hX_pos : ∀ᵐ ω ∂P, 0 < X ω)
    {S₀ S₁ μ : ℝ → ℝ} {β : ℝ}
    (hjoint : ∀ x > 0, ∀ y, P.real {ω | x < X ω ∧ y < Y ω} = S₀ x * S₁ ((y - μ x) / β))
    (hmargX : ∀ x > 0, survivalFun (P.map X) x = S₀ x)
    (hmargY : ∀ y, survivalFun (P.map Y) y = S₁ ((y - μ 0) / β))
    (hμ_const : ∀ x > 0, μ x = μ 0) :
    X ⟂ᵢ[P] Y ∧ cov[X, Y; P] = 0 := by
  let X' := hX.aemeasurable.mk X
  let Y' := hY.aemeasurable.mk Y
  have hXX' : X =ᵐ[P] X' := hX.aemeasurable.ae_eq_mk
  have hYY' : Y =ᵐ[P] Y' := hY.aemeasurable.ae_eq_mk
  have hXm : Measurable X' := hX.aemeasurable.measurable_mk
  have hYm : Measurable Y' := hY.aemeasurable.measurable_mk
  have h_rect : ∀ x y : ℝ,
      P (X' ⁻¹' Set.Ioi x ∩ Y' ⁻¹' Set.Ioi y) = P (X' ⁻¹' Set.Ioi x) * P (Y' ⁻¹' Set.Ioi y) := by
    intro x y
    have hae1 : X' ⁻¹' Set.Ioi x ∩ Y' ⁻¹' Set.Ioi y =ᵐ[P] X ⁻¹' Set.Ioi x ∩ Y ⁻¹' Set.Ioi y := by
      filter_upwards [hXX', hYY'] with ω hx hy; simp [Set.preimage, hx, hy]
    have hae2 : X' ⁻¹' Set.Ioi x =ᵐ[P] X ⁻¹' Set.Ioi x := by
      filter_upwards [hXX'] with ω hx; simp [Set.preimage, hx]
    have hae3 : Y' ⁻¹' Set.Ioi y =ᵐ[P] Y ⁻¹' Set.Ioi y := by
      filter_upwards [hYY'] with ω hy; simp [Set.preimage, hy]
    rw [measure_congr hae1, measure_congr hae2, measure_congr hae3]
    have h_real : P.real (X ⁻¹' Set.Ioi x ∩ Y ⁻¹' Set.Ioi y) =
        P.real (X ⁻¹' Set.Ioi x) * P.real (Y ⁻¹' Set.Ioi y) := by
      have hSX : P.real (X ⁻¹' Set.Ioi x) = survivalFun (P.map X) x :=
        (survivalFun_map_eq_measureReal_Ioi hX.aemeasurable x).symm
      have hSY : P.real (Y ⁻¹' Set.Ioi y) = survivalFun (P.map Y) y :=
        (survivalFun_map_eq_measureReal_Ioi hY.aemeasurable y).symm
      rw [hSX, hSY]
      by_cases hx : 0 < x
      · have hset : X ⁻¹' Set.Ioi x ∩ Y ⁻¹' Set.Ioi y = {ω | x < X ω ∧ y < Y ω} := rfl
        rw [hset, hjoint x hx y, hmargX x hx, hmargY y, hμ_const x hx]
      · push Not at hx
        have hae_inter : X ⁻¹' Set.Ioi x ∩ Y ⁻¹' Set.Ioi y =ᵐ[P] Y ⁻¹' Set.Ioi y := by
          filter_upwards [hX_pos] with ω hω; simp [Set.preimage, lt_of_le_of_lt hx hω]
        have hae_full : X ⁻¹' Set.Ioi x =ᵐ[P] Set.univ := by
          filter_upwards [hX_pos] with ω hω; simp [Set.preimage, lt_of_le_of_lt hx hω]
        rw [measureReal_congr hae_inter, hSY, ← hSX, measureReal_congr hae_full,
          probReal_univ, one_mul]
    rw [← ofReal_measureReal (measure_ne_top P _), ← ofReal_measureReal (measure_ne_top P _),
      ← ofReal_measureReal (measure_ne_top P _), h_real, ENNReal.ofReal_mul measureReal_nonneg]
  have h_indep' : X' ⟂ᵢ[P] Y' := by
    rw [indepFun_iff_measure_inter_preimage_eq_mul]; intro s t hs ht
    have h_right : ∀ a : ℝ, P (Y' ⁻¹' t ∩ X' ⁻¹' Set.Ioi a) =
        P (Y' ⁻¹' t) * P (X' ⁻¹' Set.Ioi a) := fun a ↦ by
      rw [Set.inter_comm, prob_inter_preimage_eq_mul_of_Ioi_right (hXm measurableSet_Ioi) hYm
        (h_rect a) t ht, mul_comm]
    rw [Set.inter_comm, prob_inter_preimage_eq_mul_of_Ioi_right (hYm ht) hXm h_right s hs, mul_comm]
  have h_indep : X ⟂ᵢ[P] Y := h_indep'.congr hXX'.symm hYY'.symm
  exact ⟨h_indep, h_indep.covariance_eq_zero hX hY⟩

/-! ### Section 4: Theorem 3 (Survival-Function Shift Identity) -/

private lemma shift_indicator_section_y (β a b z : ℝ) :
    (fun y : ℝ ↦
      {p : ℝ × ℝ | a + β * p.2 ≤ p.1 ∧ p.1 < b + β * p.2}.indicator (1 : ℝ × ℝ → ℝ) (y, z)) =
      (Set.Ico (a + β * z) (b + β * z)).indicator (1 : ℝ → ℝ) := by
  ext y; simp [Set.indicator_apply]

private lemma prod_integrable_shift_indicator
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ) {a b : ℝ} (hab : a ≤ b) :
    Integrable ({p : ℝ × ℝ | a + β * p.2 ≤ p.1 ∧ p.1 < b + β * p.2}.indicator (1 : ℝ × ℝ → ℝ))
      (volume.prod ν) := by
  let E : Set (ℝ × ℝ) := {p : ℝ × ℝ | a + β * p.2 ≤ p.1 ∧ p.1 < b + β * p.2}
  let E' : Set (ℝ × ℝ) := {q : ℝ × ℝ | a + β * q.1 ≤ q.2 ∧ q.2 < b + β * q.1}
  have hE' : MeasurableSet E' :=
    (measurableSet_le (measurable_const.add (measurable_const.mul measurable_fst))
      measurable_snd).inter
      (measurableSet_lt measurable_snd (measurable_const.add (measurable_const.mul measurable_fst)))
  have h_int_swap : Integrable (E'.indicator (1 : ℝ × ℝ → ℝ)) (ν.prod volume) := by
    rw [integrable_prod_iff (f := E'.indicator (1 : ℝ × ℝ → ℝ))
      (measurable_const.indicator hE').aestronglyMeasurable]
    refine ⟨Eventually.of_forall fun z ↦ ?_, ?_⟩
    · have h_sec : (fun y : ℝ ↦ E'.indicator (1 : ℝ × ℝ → ℝ) (z, y)) =
          (Set.Ico (a + β * z) (b + β * z)).indicator (1 : ℝ → ℝ) := by
        ext y; simp [E', Set.indicator_apply]
      rw [h_sec]; exact integrable_indicator_one measurableSet_Ico measure_Ico_lt_top.ne
    · have h_norm_z : (fun z : ℝ ↦ ∫ y, ‖E'.indicator (1 : ℝ × ℝ → ℝ) (z, y)‖) =
          fun _ : ℝ ↦ b - a := by
        ext z
        have h_sec : (fun y : ℝ ↦ ‖E'.indicator (1 : ℝ × ℝ → ℝ) (z, y)‖) =
            (Set.Ico (a + β * z) (b + β * z)).indicator (1 : ℝ → ℝ) := by
          ext y
          rw [Real.norm_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ by norm_num) (z, y))]
          exact congrFun (shift_indicator_section_y β a b z) y
        rw [h_sec, integral_indicator_one measurableSet_Ico,
          Real.volume_real_Ico_of_le (by linarith)]; ring
      rw [h_norm_z]; exact integrable_const (b - a)
  have h_comp : Integrable ((E'.indicator (1 : ℝ × ℝ → ℝ)) ∘ Prod.swap) (volume.prod ν) :=
    (MeasurePreserving.integrable_comp_emb (Measure.measurePreserving_swap (μ := volume) (ν := ν))
      MeasurableEquiv.prodComm.measurableEmbedding).mpr h_int_swap
  have h_eq : (E'.indicator (1 : ℝ × ℝ → ℝ)) ∘ Prod.swap = E.indicator (1 : ℝ × ℝ → ℝ) := by
    ext p; simp [E, E', Set.indicator_apply]
  rwa [h_eq] at h_comp

private lemma survivalFun_sub_eq_integral_shift_indicator
    (ν : Measure ℝ) [IsProbabilityMeasure ν] {β : ℝ} (hβ : 0 < β) {a b : ℝ} (hab : a ≤ b) :
    (fun y : ℝ ↦ survivalFun ν ((y - b) / β) - survivalFun ν ((y - a) / β)) =
      fun y : ℝ ↦ ∫ z : ℝ,
        {p : ℝ × ℝ | a + β * p.2 ≤ p.1 ∧ p.1 < b + β * p.2}.indicator
          (1 : ℝ × ℝ → ℝ) (y, z) ∂ν := by
  ext y
  have h_sec : (fun z : ℝ ↦
      {p : ℝ × ℝ | a + β * p.2 ≤ p.1 ∧ p.1 < b + β * p.2}.indicator (1 : ℝ × ℝ → ℝ) (y, z)) =
      (Set.Ioc ((y - b) / β) ((y - a) / β)).indicator (1 : ℝ → ℝ) := by
    ext z; have hcomm : β * z = z * β := mul_comm β z
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, Set.mem_Ioc, Pi.one_apply,
      div_lt_iff₀ hβ, le_div_iff₀ hβ]
    by_cases h1 : y - b < z * β <;> by_cases h2 : z * β ≤ y - a <;>
      by_cases h3 : a + β * z ≤ y <;> by_cases h4 : y < b + β * z <;>
      simp [h1, h2, h3, h4] <;> rw [← hcomm] at h1 h2 <;> linarith
  rw [h_sec, integral_indicator_one measurableSet_Ioc,
    survivalFun_eq_measureReal_Ioi, survivalFun_eq_measureReal_Ioi]
  have hsub : Set.Ioi ((y - a) / β) ⊆ Set.Ioi ((y - b) / β) :=
    Set.Ioi_subset_Ioi (div_le_div_of_nonneg_right (sub_le_sub_left hab y) hβ.le)
  rw [← measureReal_sdiff hsub measurableSet_Ioi, Set.Ioi_sdiff_Ioi]

/-- Integrability of the shifted survival-function difference
`y ↦ survivalFun ν ((y - μ) / β) - survivalFun ν ((y - γ) / β)` on `ℝ` for any probability
measure `ν` on `ℝ` and `β > 0`. -/
theorem integrable_survivalFun_shift_sub
    (ν : Measure ℝ) [IsProbabilityMeasure ν] {β : ℝ} (hβ : 0 < β) (μ γ : ℝ) :
    Integrable (fun y : ℝ ↦ survivalFun ν ((y - μ) / β) - survivalFun ν ((y - γ) / β)) := by
  rcases le_total γ μ with hγμ | hμγ
  · rw [survivalFun_sub_eq_integral_shift_indicator ν hβ hγμ]
    exact (prod_integrable_shift_indicator ν β hγμ).integral_prod_left
  · have h_eq : (fun y : ℝ ↦ survivalFun ν ((y - μ) / β) - survivalFun ν ((y - γ) / β)) =
        fun y : ℝ ↦ -(survivalFun ν ((y - γ) / β) - survivalFun ν ((y - μ) / β)) := by ext y; ring
    rw [h_eq]; exact ((prod_integrable_shift_indicator ν β hμγ).integral_prod_left.congr
      (Eventually.of_forall
        (congrFun (survivalFun_sub_eq_integral_shift_indicator ν hβ hμγ).symm))).neg

/-- **Theorem 3** (`\label{thm: shift identitiy}`, Appendix A):
For any probability measure `ν` on `ℝ`, scale `β > 0`, and locations `μ, γ ∈ ℝ`,
`∫ y : ℝ, (survivalFun ν ((y - μ) / β) - survivalFun ν ((y - γ) / β)) = μ - γ`. -/
theorem integral_survivalFun_shift_sub
    (ν : Measure ℝ) [IsProbabilityMeasure ν] {β : ℝ} (hβ : 0 < β) (μ γ : ℝ) :
    ∫ y : ℝ, (survivalFun ν ((y - μ) / β) - survivalFun ν ((y - γ) / β)) = μ - γ := by
  suffices h_le : ∀ a b : ℝ, a ≤ b →
      ∫ y : ℝ, (survivalFun ν ((y - b) / β) - survivalFun ν ((y - a) / β)) = b - a by
    rcases le_total γ μ with hγμ | hμγ
    · exact h_le γ μ hγμ
    · have h_eq : (fun y : ℝ ↦ survivalFun ν ((y - μ) / β) - survivalFun ν ((y - γ) / β)) =
          fun y : ℝ ↦ -(survivalFun ν ((y - γ) / β) - survivalFun ν ((y - μ) / β)) := by ext y; ring
      rw [h_eq, integral_neg, h_le μ γ hμγ, neg_sub]
  intro a b hab
  let E : Set (ℝ × ℝ) := {p : ℝ × ℝ | a + β * p.2 ≤ p.1 ∧ p.1 < b + β * p.2}
  rw [survivalFun_sub_eq_integral_shift_indicator ν hβ hab,
    integral_integral_swap (f := fun (y z : ℝ) ↦ E.indicator (1 : ℝ × ℝ → ℝ) (y, z))
      (prod_integrable_shift_indicator ν β hab)]
  have h_rhs : (fun z : ℝ ↦ ∫ y : ℝ, E.indicator (1 : ℝ × ℝ → ℝ) (y, z)) = fun _ : ℝ ↦ b - a := by
    ext z; rw [shift_indicator_section_y, integral_indicator_one measurableSet_Ico,
      Real.volume_real_Ico_of_le (by linarith)]; ring
  simp [h_rhs]

end Papers.arxiv_2511_17463

end
