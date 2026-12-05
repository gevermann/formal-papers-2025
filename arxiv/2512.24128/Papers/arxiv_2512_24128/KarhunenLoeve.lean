module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bruno Ebner, Daniel Hlubinka, "A
   goodness-of-fit test for the Zeta distribution with unknown parameter", arXiv:2512.24128,
   https://arxiv.org/abs/2512.24128. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_24128.LimitNullCovariance
import TauCeti.Analysis.InnerProductSpace.Spectrum

/-!
# Fredholm Integral Operator and Karhunen–Loève Expansion (`arXiv:2512.24128v1`)

Formalizes Remark 2.4 (`\label{rem:KLE}`, `main.tex`,
lines 675–685) of Bruno Ebner and Daniel Hlubinka, *A goodness-of-fit test for the Zeta
distribution with unknown parameter* (`arXiv:2512.24128v1`), under standard Lean axioms:

* `Papers.arxiv_2512_24128.limitNullIntegralOp` &
  `Papers.arxiv_2512_24128.inner_limitNullCovOperator_eq_integral_kernel`: identification of
  `limitNullCovOperator` with the Fredholm integral operator
  `(\mathcal{C} f)(s) = \int_0^1 C(s, t) f(t) w(t)\,dt` on `L^2_w([0, 1])`.
* `Papers.arxiv_2512_24128.exists_karhunenLoeve_basis_limitNullCovOperator`: existence of an
  orthonormal eigenbasis `(e_i)` of `L^2_w([0, 1])` with nonnegative summable eigenvalues
  `(\lambda_i)` summing to `\mathbb{E}_{s_0}[\|W_{s_0}(X)\|_{L^2_w}^2]` and Parseval expansion
  `\|z\|_{L^2_w}^2 = \sum_i \langle z, e_i \rangle^2`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal Topology InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2512_24128

open RiemannZeta

/-! ### Remark 2.4: Fredholm Integral Operator and Karhunen–Loève Decomposition -/

section KarhunenLoeve

/-- Action of the covariance integral operator `(C f)(s) = ∫_0^1 C(s, t) f(t) w(t) dt`
(Remark 2.4, `main.tex:682`). -/
def limitNullIntegralOp (w : ℝ → ℝ) (s₀ s : ℝ) (f : ℝ → ℝ) : ℝ :=
  ∫ t in Set.Icc (0 : ℝ) 1, limitNullCovKernel s₀ s t * f t * w t

/-- Definitional formula for `limitNullIntegralOp`. -/
theorem limitNullIntegralOp_def (w : ℝ → ℝ) (s₀ s : ℝ) (f : ℝ → ℝ) :
    limitNullIntegralOp w s₀ s f =
      ∫ t in Set.Icc (0 : ℝ) 1, limitNullCovKernel s₀ s t * f t * w t := rfl

private lemma measurable_limitNullSummand {s₀ : ℝ} (hs₀ : 1 < s₀) (x : ℕ) :
    Measurable (limitNullSummand s₀ x) := by
  have heq : limitNullSummand s₀ x =
      fun t ↦ steinKernel s₀ x t +
        expectedSteinDeriv s₀ t * ((zetaFisherInfo s₀)⁻¹ * zetaScore s₀ x) := rfl
  rw [heq]
  refine (continuous_steinKernel s₀ x).measurable.add ?_
  have hm_exp : Measurable (expectedSteinDeriv s₀) := by
    have heq_exp : expectedSteinDeriv s₀ = fun t : ℝ ↦
        (1 - t) / riemannZetaReal s₀ *
          ∑' k : ℕ, if k < 2 then 0 else
            t ^ (k - 1) * ((k : ℝ) / ((k : ℝ) - 1)) ^ s₀ * (k : ℝ) ^ (-s₀) *
              Real.log ((k : ℝ) / ((k : ℝ) - 1)) :=
      funext fun t ↦ expectedSteinDeriv_eq_tsum hs₀ t
    rw [heq_exp]
    refine (by fun_prop : Measurable fun t : ℝ ↦ (1 - t) / riemannZetaReal s₀).mul ?_
    refine Measurable.tsum fun k ↦ ?_
    by_cases hk : k < 2
    · simp only [hk, ↓reduceIte]
      exact measurable_const
    · simp only [hk, ↓reduceIte]
      fun_prop
  exact hm_exp.mul measurable_const

private lemma abs_limitNullSummand_le {s₀ : ℝ} (hs₀ : 1 < s₀) (x : ℕ) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    |limitNullSummand s₀ x t| ≤
      (2 : ℝ) ^ max s₀ 0 +
        ((Real.log 2 * 2 ^ max s₀ 0) * (zetaFisherInfo s₀)⁻¹) * |zetaScore s₀ x| := by
  rw [limitNullSummand_def]
  have hsc_nn : 0 ≤ (zetaFisherInfo s₀)⁻¹ * |zetaScore s₀ x| :=
    mul_nonneg (inv_nonneg.mpr (zetaFisherInfo_pos hs₀).le) (abs_nonneg _)
  calc |steinKernel s₀ x t +
          expectedSteinDeriv s₀ t * ((zetaFisherInfo s₀)⁻¹ * zetaScore s₀ x)|
      ≤ |steinKernel s₀ x t| +
          |expectedSteinDeriv s₀ t * ((zetaFisherInfo s₀)⁻¹ * zetaScore s₀ x)| :=
        abs_add_le _ _
    _ ≤ (2 : ℝ) ^ max s₀ 0 +
          (Real.log 2 * 2 ^ max s₀ 0) * ((zetaFisherInfo s₀)⁻¹ * |zetaScore s₀ x|) := by
        rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr (zetaFisherInfo_pos hs₀))]
        gcongr
        · exact abs_steinKernel_le s₀ x ht
        · exact abs_expectedSteinDeriv_le hs₀ ht
    _ = (2 : ℝ) ^ max s₀ 0 +
          ((Real.log 2 * 2 ^ max s₀ 0) * (zetaFisherInfo s₀)⁻¹) * |zetaScore s₀ x| := by ring

private lemma integrable_limitNullSummand_mul_lp {w : ℝ → ℝ}
    (hw_int : IntegrableOn w (Set.Icc (0 : ℝ) 1) volume) {s₀ : ℝ} (hs₀ : 1 < s₀)
    (f : Lp ℝ 2 (unitIntervalWeightMeasure w)) :
    Integrable (Function.uncurry fun x : ℕ ↦ fun t : ℝ ↦ limitNullSummand s₀ x t * f t)
      ((zipfMeasure s₀).prod (unitIntervalWeightMeasure w)) := by
  have _ := isFiniteMeasure_unitIntervalWeightMeasure hw_int
  have _ := isProbabilityMeasure_zipfMeasure hs₀
  let B₁ : ℝ := (2 : ℝ) ^ max s₀ 0
  let B₂ : ℝ := (Real.log 2 * 2 ^ max s₀ 0) * (zetaFisherInfo s₀)⁻¹
  have hB₁ : 0 ≤ B₁ := Real.rpow_nonneg zero_le_two _
  have hB₂ : 0 ≤ B₂ := by have := (zetaFisherInfo_pos hs₀).le; positivity
  refine ⟨?_, ?_⟩
  · have hm1 : Measurable (fun p : ℕ × ℝ ↦ limitNullSummand s₀ p.1 p.2) :=
      measurable_from_prod_countable_right fun x ↦ measurable_limitNullSummand hs₀ x
    exact hm1.aestronglyMeasurable.mul
      ((Lp.aestronglyMeasurable f).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
  · have hint_x : Integrable (fun x : ℕ ↦ B₁ + B₂ * |zetaScore s₀ x|) (zipfMeasure s₀) :=
      (integrable_const B₁).add ((integrable_zetaScore_zipfMeasure hs₀).norm.const_mul B₂)
    have hdom : Integrable
        (fun p : ℕ × ℝ ↦ (B₁ + B₂ * |zetaScore s₀ p.1|) * ‖f p.2‖)
        ((zipfMeasure s₀).prod (unitIntervalWeightMeasure w)) :=
      hint_x.mul_prod ((Lp.memLp f).integrable one_le_two).norm
    refine hdom.hasFiniteIntegral.mono' ?_
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae
      (ae_mem_Icc_unitIntervalWeightMeasure w)] with p hp
    dsimp only [Function.uncurry]
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (abs_limitNullSummand_le hs₀ p.1 hp) (abs_nonneg _)

/-- **Remark 2.4 (`\label{rem:KLE}`, `main.tex:682`)**: in inner product with every
`g ∈ L^2_w([0, 1])`, `limitNullCovOperator` agrees with the Fredholm integral operator
`(C f)(s) = ∫_0^1 C(s, t) f(t) w(t) dt`. -/
theorem inner_limitNullCovOperator_eq_integral_kernel {w : ℝ → ℝ}
    (hw_int : IntegrableOn w (Set.Icc (0 : ℝ) 1) volume)
    [MeasurableSpace (Lp ℝ 2 (unitIntervalWeightMeasure w))]
    [BorelSpace (Lp ℝ 2 (unitIntervalWeightMeasure w))]
    (hw_nonneg : ∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) 1), 0 ≤ w t)
    {s₀ : ℝ} (hs₀ : 1 < s₀) (f g : Lp ℝ 2 (unitIntervalWeightMeasure w)) :
    ⟪limitNullCovOperator w hw_int s₀ f, g⟫_ℝ =
      ∫ s in Set.Icc (0 : ℝ) 1, limitNullIntegralOp w s₀ s f * g s * w s := by
  have _ := isFiniteMeasure_unitIntervalWeightMeasure hw_int
  have _ := isProbabilityMeasure_zipfMeasure hs₀
  have hinner_f (x : ℕ) :
      ⟪limitNullSummandLp w hw_int s₀ x, f⟫_ℝ =
        ∫ t, limitNullSummand s₀ x t * f t ∂unitIntervalWeightMeasure w := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_limitNullSummandLp w hw_int s₀ x] with t ht
    simp only [RCLike.inner_apply, conj_trivial, ht, mul_comm]
  have hinner_g (x : ℕ) :
      ⟪limitNullSummandLp w hw_int s₀ x, g⟫_ℝ =
        ∫ s, limitNullSummand s₀ x s * g s ∂unitIntervalWeightMeasure w := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_limitNullSummandLp w hw_int s₀ x] with s hs
    simp only [RCLike.inner_apply, conj_trivial, hs, mul_comm]
  rw [inner_limitNullCovOperator_eq_integral w hw_int hs₀ f g]
  simp_rw [hinner_f, hinner_g]
  let B₁ : ℝ := (2 : ℝ) ^ max s₀ 0
  let B₂ : ℝ := (Real.log 2 * 2 ^ max s₀ 0) * (zetaFisherInfo s₀)⁻¹
  have hB₁ : 0 ≤ B₁ := Real.rpow_nonneg zero_le_two _
  have hB₂ : 0 ≤ B₂ := by have := (zetaFisherInfo_pos hs₀).le; positivity
  let Cf : ℝ := √((unitIntervalWeightMeasure w).real Set.univ) * ‖f‖
  have hf_l1 : ∫ t, |f t| ∂unitIntervalWeightMeasure w ≤ Cf := by
    let gAbs : Lp ℝ 2 (unitIntervalWeightMeasure w) := (Lp.memLp f).norm.toLp (fun t ↦ ‖f t‖)
    let cOne : Lp ℝ 2 (unitIntervalWeightMeasure w) :=
      (memLp_const (1 : ℝ)).toLp (fun _ ↦ (1 : ℝ))
    have hinner_abs : ⟪gAbs, cOne⟫_ℝ = ∫ t, |f t| ∂unitIntervalWeightMeasure w := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(Lp.memLp f).norm.coeFn_toLp,
        (memLp_const (1 : ℝ)).coeFn_toLp] with t ht1 ht2
      dsimp only [gAbs, cOne]
      rw [RCLike.inner_apply, conj_trivial, ht1, ht2, Real.norm_eq_abs, one_mul]
    have hgAbs_norm : ‖gAbs‖ = ‖f‖ := by
      dsimp only [gAbs]
      rw [Lp.norm_toLp _ (Lp.memLp f).norm, Lp.norm_def,
        eLpNorm_norm ⇑f (Lp.aestronglyMeasurable f)]
    have hcOne_norm : ‖cOne‖ = √((unitIntervalWeightMeasure w).real Set.univ) := by
      dsimp only [cOne]
      rw [Lp.norm_toLp _ (memLp_const (1 : ℝ))]
      by_cases hμ : unitIntervalWeightMeasure w = 0
      · simp [hμ, Measure.real]
      · rw [eLpNorm_const (1 : ℝ) (by norm_num : (2 : ℝ≥0∞) ≠ 0) hμ]
        simp [Measure.real, Real.sqrt_eq_rpow, ENNReal.toReal_rpow]
    rw [← hinner_abs]
    calc ⟪gAbs, cOne⟫_ℝ ≤ ‖gAbs‖ * ‖cOne‖ := real_inner_le_norm gAbs cOne
      _ = Cf := by rw [hgAbs_norm, hcOne_norm]; ring
  have hsc2 : Integrable (fun x : ℕ ↦ zetaScore s₀ x ^ 2) (zipfMeasure s₀) :=
    ((memLp_zetaScore_zipfMeasure hs₀).integrable_norm_pow (by norm_num)).congr
      (Eventually.of_forall fun x ↦ by simp)
  have hsq_x : Integrable (fun x : ℕ ↦ (B₁ + B₂ * |zetaScore s₀ x|) ^ 2) (zipfMeasure s₀) := by
    refine ((integrable_const (B₁ ^ 2)).add
      (((integrable_zetaScore_zipfMeasure hs₀).norm.const_mul (2 * B₁ * B₂)).add
        (hsc2.const_mul (B₂ ^ 2)))).congr (Eventually.of_forall fun x ↦ ?_)
    simp only [Pi.add_apply, Real.norm_eq_abs]
    symm
    calc (B₁ + B₂ * |zetaScore s₀ x|) ^ 2
        = B₁ ^ 2 + (2 * B₁ * B₂ * |zetaScore s₀ x| + B₂ ^ 2 * |zetaScore s₀ x| ^ 2) := by ring
      _ = B₁ ^ 2 + (2 * B₁ * B₂ * |zetaScore s₀ x| + B₂ ^ 2 * zetaScore s₀ x ^ 2) := by
          rw [sq_abs]
  have hprod_xs : Integrable
      (Function.uncurry fun x : ℕ ↦ fun s : ℝ ↦
        (∫ t, limitNullSummand s₀ x t * f t ∂unitIntervalWeightMeasure w) *
          (limitNullSummand s₀ x s * g s))
      ((zipfMeasure s₀).prod (unitIntervalWeightMeasure w)) := by
    have h1 := integrable_limitNullSummand_mul_lp hw_int hs₀ f
    have h2 := integrable_limitNullSummand_mul_lp hw_int hs₀ g
    refine ⟨(h1.integral_prod_left.aestronglyMeasurable.comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_fst).mul h2.aestronglyMeasurable, ?_⟩
    have hdom : Integrable
        (fun p : ℕ × ℝ ↦ ((B₁ + B₂ * |zetaScore s₀ p.1|) ^ 2 * Cf) * ‖g p.2‖)
        ((zipfMeasure s₀).prod (unitIntervalWeightMeasure w)) :=
      (hsq_x.mul_const Cf).mul_prod ((Lp.memLp g).integrable one_le_two).norm
    refine hdom.hasFiniteIntegral.mono' ?_
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae
      (ae_mem_Icc_unitIntervalWeightMeasure w)] with p hp
    dsimp only [Function.uncurry]
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    have hbound_int : |∫ t, limitNullSummand s₀ p.1 t * f t ∂unitIntervalWeightMeasure w| ≤
        (B₁ + B₂ * |zetaScore s₀ p.1|) * Cf := by
      calc |∫ t, limitNullSummand s₀ p.1 t * f t ∂unitIntervalWeightMeasure w|
          ≤ ∫ t, |limitNullSummand s₀ p.1 t * f t| ∂unitIntervalWeightMeasure w :=
            abs_integral_le_integral_abs
        _ ≤ ∫ t, (B₁ + B₂ * |zetaScore s₀ p.1|) * |f t| ∂unitIntervalWeightMeasure w := by
            refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _)
              (((Lp.memLp f).integrable one_le_two).norm.const_mul _) ?_
            filter_upwards [ae_mem_Icc_unitIntervalWeightMeasure w] with t ht
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_right (abs_limitNullSummand_le hs₀ p.1 ht) (abs_nonneg _)
        _ = (B₁ + B₂ * |zetaScore s₀ p.1|) * ∫ t, |f t| ∂unitIntervalWeightMeasure w :=
            integral_const_mul _ _
        _ ≤ (B₁ + B₂ * |zetaScore s₀ p.1|) * Cf :=
            mul_le_mul_of_nonneg_left hf_l1 (by positivity)
    calc |∫ t, limitNullSummand s₀ p.1 t * f t ∂unitIntervalWeightMeasure w| *
            (|limitNullSummand s₀ p.1 p.2| * |g p.2|)
        ≤ ((B₁ + B₂ * |zetaScore s₀ p.1|) * Cf) *
            ((B₁ + B₂ * |zetaScore s₀ p.1|) * ‖g p.2‖) := by
          rw [Real.norm_eq_abs]; gcongr
          exact abs_limitNullSummand_le hs₀ p.1 hp
      _ = ((B₁ + B₂ * |zetaScore s₀ p.1|) ^ 2 * Cf) * ‖g p.2‖ := by ring
  have hswap1 :
      (∫ x : ℕ, (∫ t, limitNullSummand s₀ x t * f t ∂unitIntervalWeightMeasure w) *
        (∫ s, limitNullSummand s₀ x s * g s ∂unitIntervalWeightMeasure w) ∂zipfMeasure s₀) =
      ∫ s, (∫ x : ℕ, (∫ t, limitNullSummand s₀ x t * f t ∂unitIntervalWeightMeasure w) *
        (limitNullSummand s₀ x s * g s) ∂zipfMeasure s₀) ∂unitIntervalWeightMeasure w := by
    have hmul_in :
        (∫ x : ℕ, (∫ t, limitNullSummand s₀ x t * f t ∂unitIntervalWeightMeasure w) *
          (∫ s, limitNullSummand s₀ x s * g s ∂unitIntervalWeightMeasure w) ∂zipfMeasure s₀) =
        ∫ x : ℕ, ∫ s, (∫ t, limitNullSummand s₀ x t * f t ∂unitIntervalWeightMeasure w) *
          (limitNullSummand s₀ x s * g s) ∂unitIntervalWeightMeasure w ∂zipfMeasure s₀ := by
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [← integral_const_mul]
    rw [hmul_in, integral_integral_swap hprod_xs]
  rw [hswap1, integral_unitIntervalWeightMeasure hw_int hw_nonneg]
  refine setIntegral_congr_fun measurableSet_Icc fun s hs ↦ ?_
  have hprod_xt : Integrable
      (Function.uncurry fun x : ℕ ↦ fun t : ℝ ↦
        (limitNullSummand s₀ x t * f t) * (limitNullSummand s₀ x s * g s))
      ((zipfMeasure s₀).prod (unitIntervalWeightMeasure w)) := by
    have h1 := integrable_limitNullSummand_mul_lp hw_int hs₀ f
    have hm2 : Measurable (fun p : ℕ × ℝ ↦ limitNullSummand s₀ p.1 s * g s) :=
      measurable_from_prod_countable_right fun x : ℕ ↦
        (measurable_const : Measurable fun _ : ℝ ↦ limitNullSummand s₀ x s * g s)
    refine ⟨h1.aestronglyMeasurable.mul hm2.aestronglyMeasurable, ?_⟩
    have hdom : Integrable
        (fun p : ℕ × ℝ ↦ ((B₁ + B₂ * |zetaScore s₀ p.1|) ^ 2 * |g s|) * ‖f p.2‖)
        ((zipfMeasure s₀).prod (unitIntervalWeightMeasure w)) :=
      (hsq_x.mul_const |g s|).mul_prod ((Lp.memLp f).integrable one_le_two).norm
    refine hdom.hasFiniteIntegral.mono' ?_
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae
      (ae_mem_Icc_unitIntervalWeightMeasure w)] with p hp
    dsimp only [Function.uncurry]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
    calc |limitNullSummand s₀ p.1 p.2| * |f p.2| * (|limitNullSummand s₀ p.1 s| * |g s|)
        ≤ (B₁ + B₂ * |zetaScore s₀ p.1|) * ‖f p.2‖ *
            ((B₁ + B₂ * |zetaScore s₀ p.1|) * |g s|) := by
          rw [Real.norm_eq_abs]; gcongr
          · exact abs_limitNullSummand_le hs₀ p.1 hp
          · exact abs_limitNullSummand_le hs₀ p.1 hs
      _ = ((B₁ + B₂ * |zetaScore s₀ p.1|) ^ 2 * |g s|) * ‖f p.2‖ := by ring
  have hswap2 :
      (∫ x : ℕ, (∫ t, limitNullSummand s₀ x t * f t ∂unitIntervalWeightMeasure w) *
        (limitNullSummand s₀ x s * g s) ∂zipfMeasure s₀) =
      (∫ t, (∫ x : ℕ, (limitNullSummand s₀ x t * f t) *
        (limitNullSummand s₀ x s * g s) ∂zipfMeasure s₀) ∂unitIntervalWeightMeasure w) := by
    have hmul_in :
        (∫ x : ℕ, (∫ t, limitNullSummand s₀ x t * f t ∂unitIntervalWeightMeasure w) *
          (limitNullSummand s₀ x s * g s) ∂zipfMeasure s₀) =
        ∫ x : ℕ, ∫ t, (limitNullSummand s₀ x t * f t) *
          (limitNullSummand s₀ x s * g s) ∂unitIntervalWeightMeasure w ∂zipfMeasure s₀ := by
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [← integral_mul_const]
    rw [hmul_in, integral_integral_swap hprod_xt]
  rw [hswap2, integral_unitIntervalWeightMeasure hw_int hw_nonneg, limitNullIntegralOp_def,
    ← integral_mul_const, ← integral_mul_const, ← integral_mul_const]
  refine setIntegral_congr_fun measurableSet_Icc fun t ht ↦ ?_
  have hfactor :
      (∫ x : ℕ, (limitNullSummand s₀ x t * f t) *
        (limitNullSummand s₀ x s * g s) ∂zipfMeasure s₀) =
      (f t * g s) * ∫ x : ℕ, limitNullSummand s₀ x s * limitNullSummand s₀ x t ∂zipfMeasure s₀ := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ by ring)
  rw [hfactor, integral_limitNullSummand_mul_zipfMeasure hs₀ hs ht]
  ring

/-- **Remark 2.4 (`\label{rem:KLE}`, `main.tex:676–683`)**: `limitNullCovOperator` admits an
orthonormal eigenbasis `(e_i)` of `L^2_w([0, 1])` with nonnegative summable eigenvalues `(λ_i)`
whose sum equals `E_{s_0}[‖W_{s_0}(X)‖^2]`, and every `z ∈ L^2_w([0, 1])` satisfies the
Parseval expansion `‖z‖^2 = ∑' i, ⟪z, e_i⟫^2`. -/
theorem exists_karhunenLoeve_basis_limitNullCovOperator {w : ℝ → ℝ}
    (hw_int : IntegrableOn w (Set.Icc (0 : ℝ) 1) volume)
    [MeasurableSpace (Lp ℝ 2 (unitIntervalWeightMeasure w))]
    [BorelSpace (Lp ℝ 2 (unitIntervalWeightMeasure w))]
    {s₀ : ℝ} (hs₀ : 1 < s₀) :
    ∃ (ι : Type) (b : HilbertBasis ι ℝ (Lp ℝ 2 (unitIntervalWeightMeasure w)))
      (lam : ι → ℝ),
      (∀ i, limitNullCovOperator w hw_int s₀ (b i) = lam i • b i) ∧
      (∀ i, 0 ≤ lam i) ∧
      Summable lam ∧
      ∑' i, lam i = ∫ x : ℕ, ‖limitNullSummandLp w hw_int s₀ x‖ ^ 2 ∂zipfMeasure s₀ ∧
      ∀ z : Lp ℝ 2 (unitIntervalWeightMeasure w),
        Summable (fun i ↦ ⟪z, b i⟫_ℝ ^ 2) ∧ ∑' i, ⟪z, b i⟫_ℝ ^ 2 = ‖z‖ ^ 2 := by
  let H := Lp ℝ 2 (unitIntervalWeightMeasure w)
  let C := limitNullCovOperator w hw_int s₀
  have hC_pos : C.IsPositive := isPositive_limitNullCovOperator w hw_int s₀
  have hC_tc : C ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge H H).finiteSubmodule :=
    limitNullCovOperator_mem_traceClass w hw_int hs₀
  have hfin : C.nuclearENorm < ∞ := by
    rwa [TauCeti.OperatorGauge.mem_finiteSubmodule,
      TauCeti.OperatorIdealFamily.operatorGauge_apply,
      TauCeti.OperatorIdealFamily.gauge_traceClass] at hC_tc
  obtain ⟨ι, b, lam, hb_coe, hev⟩ := ContinuousLinearMap.exists_hilbertBasis_forall_hasEigenvector
    (C.isCompactOperator_of_nuclearENorm_ne_top hfin.ne) hC_pos.isSymmetric
  have hC_apply (i : ι) : C (b i) = lam i • b i :=
    congrFun hb_coe i ▸ (hev i).apply_eq_smul
  have hlam_nn (i : ι) : 0 ≤ lam i := by
    have hi := hC_pos.re_inner_nonneg_right (b i)
    rw [RCLike.re_to_real, hC_apply i, inner_smul_right, real_inner_self_eq_norm_sq,
      b.orthonormal.1 i] at hi
    linarith
  have hinner_eq (i : ι) : ⟪C (b i), b i⟫_ℝ = lam i := by
    rw [hC_apply i, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
      b.orthonormal.1 i]
    ring
  have hsum_inner : Summable (fun i : ι ↦ ⟪C (b i), b i⟫_ℝ) :=
    .of_norm <| (ContinuousLinearMap.summable_norm_inner_apply_of_mem_traceClass hC_tc b).congr
      fun i ↦ by rw [real_inner_comm (b i)]
  have htrace_inner : ∑' i : ι, ⟪C (b i), b i⟫_ℝ = C.operatorTrace := by
    rw [← ContinuousLinearMap.tsum_inner_apply_eq_operatorTrace_of_mem_traceClass hC_tc b]
    exact tsum_congr fun i ↦ real_inner_comm (b i) (C (b i))
  refine ⟨ι, b, lam, hC_apply, hlam_nn,
    hsum_inner.congr hinner_eq, ?_, fun z ↦ ?_⟩
  · simp_rw [← hinner_eq]
    exact htrace_inner.trans (operatorTrace_limitNullCovOperator w hw_int hs₀)
  · have hpar := b.hasSum_inner_mul_inner z z
    have hpar' : HasSum (fun i : ι ↦ ⟪z, b i⟫_ℝ ^ 2) (‖z‖ ^ 2) := by
      rw [← real_inner_self_eq_norm_sq]
      exact hpar.congr_fun fun i ↦ by rw [real_inner_comm (b i) z, sq]
    exact ⟨hpar'.summable, hpar'.tsum_eq⟩

end KarhunenLoeve

end Papers.arxiv_2512_24128
