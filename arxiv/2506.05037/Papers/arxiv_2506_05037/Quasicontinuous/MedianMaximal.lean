module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Angha Agarwal, Antti V. Vähäkangas,
   "Limits at infinity for Hajłasz-Sobolev functions in metric spaces", arXiv:2506.05037v1,
   https://arxiv.org/abs/2506.05037v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_05037.Quasicontinuous.NetSmoothing

import PaperLib.Analysis.MetricMeasure.MaximalFunction

/-!
# Capacitary Weak-Type Inequality for the Median Maximal Operator

This module defines the centered ball-median maximal function
$M_m u(x) = \sup_{r > 0} |m_u(B(x, r))|$
and establishes its capacitary weak-type inequality in $M^{s,p}(X)$ for $0 < s \le 1$ and
$0 < p < \infty$ under the standing metric measure assumptions, under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2506.05037».medianMaximal`, `Papers.«arxiv-2506.05037».medianMaximal_def`:
  centered ball-median maximal operator $M_m u(x) = \sup_{r > 0} |m_u(B(x, r))|$.
* `Papers.«arxiv-2506.05037».hajlaszCapacity_median_maximal_le`:
  capacitary weak-type bound $\mathrm{Cap}_{M^{s,p}}(\{M_m w > t\}) \le C (\|w\|_{M^{s,p}} / t)^p$.

## Source correspondence

* `AV_Limit_at_infinity.tex`, Section 4 part 2 (median maximal
  weak-type capacity inequality for `thm:quasicont repesent`).
-/

@[expose] public section

namespace Papers.arxiv_2506_05037

open MeasureTheory Set Filter ENNReal
open scoped NNReal Topology

noncomputable section

section CapacitaryMaximal

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]

private lemma two_rpow_lt_top_mm (x : ℝ) : (2 : ℝ≥0∞) ^ x < ⊤ := by
  rcases le_or_gt 0 x with hx | hx
  · exact ENNReal.rpow_lt_top_of_nonneg hx ofNat_ne_top
  · exact (ENNReal.rpow_le_one_of_one_le_of_neg one_le_two hx).trans_lt one_lt_top

/-- Centered ball-median maximal function `M_m u(x) = sup_{r > 0} |m_u(B(x, r))|`. -/
def medianMaximal (μ : Measure X) (u : X → EReal) (x : X) : ℝ≥0∞ :=
  ⨆ (r : ℝ) (_ : 0 < r), ENNReal.ofReal |median μ u (Metric.ball x r)|

lemma medianMaximal_def (μ : Measure X) (u : X → EReal) (x : X) :
    medianMaximal μ u x =
      ⨆ (r : ℝ) (_ : 0 < r), ENNReal.ofReal |median μ u (Metric.ball x r)| :=
  rfl

omit [MetricSpace X] in
private lemma median_le_qmedian_of_subset {θ : ℝ} {μ : Measure X} {u : X → EReal}
    {E F : Set X} (hθ0 : 0 < θ) (hu : InL0 μ u) (hEF : E ⊆ F)
    (hE : MeasurableSet E) (hE_pos : 0 < μ E) (hE_top : μ E < ⊤)
    (hF : MeasurableSet F) (hF_top : μ F < ⊤) (hμ : ENNReal.ofReal (2 * θ) * μ F ≤ μ E) :
    |median μ u E| ≤ qmedian θ μ (fun x ↦ erealAbs (u x)) F := by
  refine (abs_median_le_median_abs hu hE hE_pos hE_top).trans ?_
  rw [median_eq_qmedian]
  refine csInf_le_csInf (qmedianSet_bddBelow (by norm_num) hu.erealAbs hE_pos hE_top)
    (qmedianSet_nonempty hθ0 hu.erealAbs hF (hE_pos.trans_le (measure_mono hEF)) hF_top)
    fun a ha ↦ ?_
  change μ {x ∈ E | (a : EReal) < erealAbs (u x)} < ENNReal.ofReal (1 / 2) * μ E
  refine (measure_mono (s := {x ∈ E | (a : EReal) < erealAbs (u x)})
    (t := {x ∈ F | (a : EReal) < erealAbs (u x)}) fun x hx ↦ ⟨hEF hx.1, hx.2⟩).trans_lt
    (ha.trans_le ?_)
  calc ENNReal.ofReal θ * μ F
      = ENNReal.ofReal (1 / 2) * (ENNReal.ofReal (2 * θ) * μ F) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num)]; congr 2; ring
    _ ≤ ENNReal.ofReal (1 / 2) * μ E := mul_le_mul_right hμ _

private lemma laverage_ball_four_mul_le [OpensMeasurableSpace X] {c_μ c_R κ : ℝ}
    {μ : Measure X} (hstand : IsStandingMetricMeasure c_μ c_R κ μ) {x y : X} {ρ : ℝ}
    (hρ : 0 < ρ) (hxy : dist x y < 3 * ρ) (f : X → ℝ≥0∞) :
    ⨍⁻ z in Metric.ball y (4 * ρ), f z ∂μ ≤
      ENNReal.ofReal (c_μ ^ 2) * TauCeti.maximalFunction μ f x := by
  have hsub1 : Metric.ball y (4 * ρ) ⊆ Metric.ball x (7 * ρ) := fun z hz ↦ by
    rw [Metric.mem_ball] at hz ⊢; linarith [dist_triangle z y x, dist_comm x y]
  have hsub2 : Metric.ball x (7 * ρ) ⊆ Metric.ball y ((2 : ℝ) ^ 2 * (4 * ρ)) := fun z hz ↦ by
    rw [Metric.mem_ball] at hz ⊢; linarith [dist_triangle z x y]
  have hμ_le := (measure_mono hsub2).trans (hstand.measure_ball_two_pow_mul_le 2 y (by positivity))
  have hB_pos := hstand.measure_ball_pos y (by positivity : 0 < 4 * ρ)
  have hB_top := hstand.measure_ball_lt_top y (by positivity : 0 < 4 * ρ)
  have hB7_pos := hstand.measure_ball_pos x (by positivity : 0 < 7 * ρ)
  have hB7_top := hstand.measure_ball_lt_top x (by positivity : 0 < 7 * ρ)
  have hinv : (μ (Metric.ball y (4 * ρ)))⁻¹ ≤
      ENNReal.ofReal (c_μ ^ 2) * (μ (Metric.ball x (7 * ρ)))⁻¹ := calc
    (μ (Metric.ball y (4 * ρ)))⁻¹
        = (μ (Metric.ball y (4 * ρ)))⁻¹ *
            (μ (Metric.ball x (7 * ρ)) * (μ (Metric.ball x (7 * ρ)))⁻¹) := by
          rw [ENNReal.mul_inv_cancel hB7_pos.ne' hB7_top.ne, mul_one]
    _ ≤ (μ (Metric.ball y (4 * ρ)))⁻¹ *
          (ENNReal.ofReal (c_μ ^ 2) * μ (Metric.ball y (4 * ρ))) *
            (μ (Metric.ball x (7 * ρ)))⁻¹ := by rw [← mul_assoc]; gcongr
    _ = ENNReal.ofReal (c_μ ^ 2) *
          ((μ (Metric.ball y (4 * ρ)))⁻¹ * μ (Metric.ball y (4 * ρ))) *
            (μ (Metric.ball x (7 * ρ)))⁻¹ := by ring
    _ = ENNReal.ofReal (c_μ ^ 2) * (μ (Metric.ball x (7 * ρ)))⁻¹ := by
        rw [ENNReal.inv_mul_cancel hB_pos.ne' hB_top.ne, mul_one]
  calc ⨍⁻ z in Metric.ball y (4 * ρ), f z ∂μ
      = (μ (Metric.ball y (4 * ρ)))⁻¹ * ∫⁻ z in Metric.ball y (4 * ρ), f z ∂μ := by
        rw [setLAverage_eq, ENNReal.div_eq_inv_mul]
    _ ≤ ENNReal.ofReal (c_μ ^ 2) * (μ (Metric.ball x (7 * ρ)))⁻¹ *
          ∫⁻ z in Metric.ball x (7 * ρ), f z ∂μ := mul_le_mul' hinv (lintegral_mono_set hsub1)
    _ = ENNReal.ofReal (c_μ ^ 2) * ⨍⁻ z in Metric.ball x (7 * ρ), f z ∂μ := by
        rw [setLAverage_eq, ENNReal.div_eq_inv_mul, mul_assoc]
    _ ≤ ENNReal.ofReal (c_μ ^ 2) * TauCeti.maximalFunction μ f x := by
        gcongr
        simpa only [eNorm_eq_self] using
          TauCeti.setLAverage_le_maximalFunction μ f x (by positivity : 0 < 7 * ρ)

private lemma lpQuasiNorm_maximalFunction_rpow_le [OpensMeasurableSpace X] {c_μ c_R κ : ℝ}
    {μ : Measure X} (hstand : IsStandingMetricMeasure c_μ c_R κ μ) {p : ℝ} (hp : 0 < p)
    {f : X → ℝ≥0∞} (hf : Measurable f) :
    lpQuasiNorm p μ (fun x ↦ TauCeti.maximalFunction μ (fun y ↦ f y ^ (p / 2)) x ^ (2 / p)) ≤
      ENNReal.ofReal (8 * (c_μ ^ 2) ^ 3) ^ (1 / p) * lpQuasiNorm p μ f := by
  have : TopologicalSpace.SeparableSpace X := hstand.separableSpace
  have hmax := hstand.isDoublingMeasureWith.lintegral_rpow_maximalFunction_ennreal_le
    (hf.pow_const (p / 2)).aemeasurable (by norm_num : (1 : ℝ) < 2)
  have h_eq1 : (fun x ↦ (TauCeti.maximalFunction μ (fun y ↦ f y ^ (p / 2)) x ^ (2 / p)) ^ p) =
      fun x ↦ TauCeti.maximalFunction μ (fun y ↦ f y ^ (p / 2)) x ^ (2 : ℝ) := by
    ext x; rw [← ENNReal.rpow_mul, div_mul_cancel₀ _ hp.ne']
  have h_eq2 : (fun x ↦ (f x ^ (p / 2)) ^ (2 : ℝ)) = fun x ↦ f x ^ p := by
    ext x; rw [← ENNReal.rpow_mul, div_mul_cancel₀ _ two_ne_zero]
  let c2 : ℝ≥0 := ⟨c_μ ^ 2, sq_nonneg c_μ⟩
  have h_const : ENNReal.ofReal (2 * 2 ^ (2 : ℝ) / (2 - 1)) * (c2 : ℝ≥0∞) ^ 3 =
      ENNReal.ofReal (8 * (c_μ ^ 2) ^ 3) := by
    rw [show (2 * 2 ^ (2 : ℝ) / (2 - 1) : ℝ) = 8 by norm_num,
      ← ENNReal.ofReal_coe_nnreal (p := c2), show (c2 : ℝ) = c_μ ^ 2 from rfl,
      ← ENNReal.ofReal_pow (sq_nonneg c_μ) 3, ← ENNReal.ofReal_mul (by norm_num)]
  rw [h_eq2, h_const] at hmax
  rw [lpQuasiNorm_def, lpQuasiNorm_def, h_eq1,
    ← ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp.le)]
  exact ENNReal.rpow_le_rpow hmax (one_div_nonneg.mpr hp.le)

private lemma isSGradient_erealAbs {s : ℝ} {μ : Measure X} {u : X → EReal} {g : X → ℝ≥0∞}
    (hg : IsSGradient s μ u g) : IsSGradient s μ (fun x ↦ erealAbs (u x)) g := by
  rcases hg with ⟨hu, hg_meas, N, hN, hpt⟩
  refine ⟨hu.erealAbs, hg_meas, N, hN, fun x hx y hy ↦ ?_⟩
  obtain ⟨hxb, hxt, hyb, hyt, hdiff⟩ := hpt hx hy
  have h_eq : ∀ {z}, u z ≠ ⊥ → u z ≠ ⊤ →
      erealAbs (u z) = ((|(u z).toReal| : ℝ) : EReal) :=
    fun {z} hzb hzt ↦ by conv_lhs => rw [← EReal.coe_toReal hzt hzb, erealAbs_coe]
  dsimp only; rw [h_eq hxb hxt, h_eq hyb hyt]
  refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, EReal.coe_ne_bot _, EReal.coe_ne_top _, ?_⟩
  rw [EReal.toReal_coe, EReal.toReal_coe]
  exact (ENNReal.ofReal_le_ofReal (abs_abs_sub_abs_le_abs_sub _ _)).trans hdiff

private noncomputable def maxGradOp (μ : Measure X) (p : ℝ) (g : X → ℝ≥0∞) (x : X) : ℝ≥0∞ :=
  TauCeti.maximalFunction μ (fun z ↦ g z ^ (p / 2)) x ^ (2 / p)

private noncomputable def smoothMedianSeq (θ : ℝ) (μ : Measure X) (Γ : ℤ → Set X)
    (w : X → EReal) (k : ℤ) (x : X) : ℝ :=
  smoothNetSum (Γ k) ((2 : ℝ) ^ k)
    (fun y ↦ qmedian θ μ (fun z ↦ erealAbs (w z)) (Metric.ball y (4 * (2 : ℝ) ^ k))) x

private noncomputable def smoothMedianSup (θ : ℝ) (μ : Measure X) (Γ : ℤ → Set X)
    (w : X → EReal) (x : X) : ℝ≥0∞ :=
  ⨆ k : ℤ, ENNReal.ofReal (smoothMedianSeq θ μ Γ w k x)

private noncomputable def smoothMedianConst (c_μ θ p : ℝ) : ℝ≥0 :=
  ((Real.toNNReal θ)⁻¹ * Real.toNNReal (c_μ ^ 2)) ^ (2 / p)

private lemma smoothMedianConst_pos {c_μ θ p : ℝ} (hc : 0 < c_μ) (hθ : 0 < θ) :
    0 < smoothMedianConst c_μ θ p :=
  NNReal.rpow_pos (mul_pos (inv_pos.mpr (Real.toNNReal_pos.mpr hθ))
    (Real.toNNReal_pos.mpr (pow_pos hc 2)))

private lemma smoothNet_median_bounds [OpensMeasurableSpace X] {c_μ c_R κ : ℝ} {μ : Measure X}
    (hstand : IsStandingMetricMeasure c_μ c_R κ μ) {p θ : ℝ} (hp : 0 < p) (hθ0 : 0 < θ)
    (hθ : θ ≤ min (1 / 2) (1 / (2 * c_μ ^ 3))) {Γ : ℤ → Set X}
    (hcov : ∀ k : ℤ, Set.univ ⊆ ⋃ y ∈ Γ k, Metric.ball y ((2 : ℝ) ^ k))
    (hfin3 : ∀ k x, (Γ k ∩ Metric.ball x (3 * (2 : ℝ) ^ k)).Finite)
    {w : X → EReal} (hwL0 : InL0 μ w) :
    (∀ t : ℝ≥0∞, IsOpen {x | t < smoothMedianSup θ μ Γ w x}) ∧
    (∀ x, medianMaximal μ w x ≤ smoothMedianSup θ μ Γ w x) ∧
    (∀ x, smoothMedianSup θ μ Γ w x ≤
      (smoothMedianConst c_μ θ p : ℝ≥0∞) * maxGradOp μ p (fun z ↦ (w z).abs) x) ∧
    Measurable (smoothMedianSup θ μ Γ w) := by
  have hc_pos : 0 < c_μ := zero_lt_one.trans_le hstand.one_le_c_μ
  have hθ1 : θ < 1 := (hθ.trans (min_le_left _ _)).trans_lt (by norm_num)
  have hρ : ∀ k : ℤ, 0 < (2 : ℝ) ^ k := fun k ↦ zpow_pos two_pos k
  have hfin2 : ∀ k x, (Γ k ∩ Metric.ball x (2 * (2 : ℝ) ^ k)).Finite := fun k x ↦
    (hfin3 k x).subset
      (Set.inter_subset_inter_right _ (Metric.ball_subset_ball (by linarith [hρ k])))
  have hcont : ∀ k, Continuous (smoothMedianSeq θ μ Γ w k) := fun k ↦
    continuous_smoothNetSum (hρ k) (hcov k) (hfin3 k) _
  let C_m : ℝ≥0 := smoothMedianConst c_μ θ p
  let M_w : X → ℝ≥0∞ := maxGradOp μ p (fun z ↦ (w z).abs)
  refine ⟨fun t ↦ ?_, fun x ↦ ?_, fun x ↦ ?_, ?_⟩
  · rw [show {x | t < smoothMedianSup θ μ Γ w x} =
        ⋃ k : ℤ, {x | t < ENNReal.ofReal (smoothMedianSeq θ μ Γ w k x)} by
      ext x; simp [smoothMedianSup, lt_iSup_iff]]
    exact isOpen_iUnion fun k ↦
      isOpen_lt continuous_const (ENNReal.continuous_ofReal.comp (hcont k))
  · rw [medianMaximal_def]; refine iSup₂_le fun r hr ↦ ?_
    let k : ℤ := Int.floor (Real.logb 2 r)
    have hr1 : (2 : ℝ) ^ k ≤ r := by
      rw [show (2 : ℝ) ^ k = (2 : ℝ) ^ (k : ℝ) from (Real.rpow_intCast 2 k).symm,
        ← Real.rpow_logb zero_lt_two one_lt_two.ne' hr]
      exact Real.rpow_le_rpow_of_exponent_le one_le_two (Int.floor_le _)
    have hr2 : r < 2 * (2 : ℝ) ^ k := by
      rw [show 2 * (2 : ℝ) ^ k = (2 : ℝ) ^ ((k : ℝ) + 1) by
          rw [Real.rpow_add two_pos, Real.rpow_one, Real.rpow_intCast]; ring,
        ← Real.rpow_logb zero_lt_two one_lt_two.ne' hr]
      exact Real.rpow_lt_rpow_of_exponent_lt one_lt_two (Int.lt_floor_add_one _)
    have hbd : |median μ w (Metric.ball x r)| ≤ smoothMedianSeq θ μ Γ w k x := by
      refine smoothNetSum_ge (hρ k) (hcov k) (hfin2 k) fun y _ hxy ↦ ?_
      have hsub : Metric.ball x r ⊆ Metric.ball y (4 * (2 : ℝ) ^ k) := fun z hz ↦ by
        rw [Metric.mem_ball] at hz hxy ⊢; linarith [dist_triangle z x y]
      have hcov_r : Metric.ball y (4 * (2 : ℝ) ^ k) ⊆ Metric.ball x ((2 : ℝ) ^ 3 * r) :=
        fun z hz ↦ by
          rw [Metric.mem_ball] at hz hxy ⊢; norm_num; linarith [dist_triangle z y x, dist_comm x y]
      have hμ_sub : ENNReal.ofReal (2 * θ) * μ (Metric.ball y (4 * (2 : ℝ) ^ k)) ≤
          μ (Metric.ball x r) := calc
        ENNReal.ofReal (2 * θ) * μ (Metric.ball y (4 * (2 : ℝ) ^ k))
            ≤ ENNReal.ofReal (c_μ ^ 3)⁻¹ * (ENNReal.ofReal (c_μ ^ 3) * μ (Metric.ball x r)) := by
              refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_)
                ((measure_mono hcov_r).trans (hstand.measure_ball_two_pow_mul_le 3 x hr))
              calc 2 * θ ≤ 2 * (1 / (2 * c_μ ^ 3)) := by gcongr; exact hθ.trans (min_le_right _ _)
                _ = (c_μ ^ 3)⁻¹ := by field_simp
        _ = μ (Metric.ball x r) := by
              rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
                inv_mul_cancel₀ (by positivity), ENNReal.ofReal_one, one_mul]
      exact median_le_qmedian_of_subset hθ0 hwL0 hsub Metric.isOpen_ball.measurableSet
        (hstand.measure_ball_pos x hr) (hstand.measure_ball_lt_top x hr)
        Metric.isOpen_ball.measurableSet (hstand.measure_ball_lt_top y (by positivity)) hμ_sub
    refine (ENNReal.ofReal_le_ofReal hbd).trans ?_
    exact le_iSup (fun j ↦ ENNReal.ofReal (smoothMedianSeq θ μ Γ w j x)) k
  · refine iSup_le fun k ↦ ?_
    rcases eq_or_ne (TauCeti.maximalFunction μ (fun z ↦ (w z).abs ^ (p / 2)) x) ⊤
      with htop | hne
    · have hCm0 : (C_m : ℝ≥0∞) ≠ 0 :=
        ENNReal.coe_ne_zero.mpr (smoothMedianConst_pos hc_pos hθ0).ne'
      simp only [maxGradOp, htop, ENNReal.top_rpow_of_pos (div_pos two_pos hp)]
      rw [show (smoothMedianConst c_μ θ p : ℝ≥0∞) = C_m from rfl, ENNReal.mul_top hCm0]
      exact le_top
    · have hM_top : (C_m : ℝ≥0∞) * M_w x ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity) hne)
      rw [← ENNReal.ofReal_toReal hM_top]
      refine ENNReal.ofReal_le_ofReal
        (smoothNetSum_le (hρ k) (hcov k) (hfin2 k) fun y _ hxy ↦ ?_)
      have hxy_dist : dist x y < 2 * (2 : ℝ) ^ k := hxy
      have hq_bd := qmedian_abs_le_laverage_rpow' hθ0 hθ1 hwL0
        (E := Metric.ball y (4 * (2 : ℝ) ^ k)) Metric.isOpen_ball.measurableSet
        (hstand.measure_ball_pos y (by positivity))
        (hstand.measure_ball_lt_top y (by positivity)) (half_pos hp)
      have h_lav := laverage_ball_four_mul_le hstand (x := x) (y := y) (hρ k)
        (by linarith [hρ k, hxy_dist]) (fun z ↦ (w z).abs ^ (p / 2))
      have hCm_eq : (C_m : ℝ≥0∞) =
          ((ENNReal.ofReal θ)⁻¹ * ENNReal.ofReal (c_μ ^ 2)) ^ (2 / p) := by
        dsimp only [C_m, smoothMedianConst]
        rw [ENNReal.coe_rpow_of_nonneg _ (by positivity), ENNReal.coe_mul,
          ENNReal.coe_inv (Real.toNNReal_pos.mpr hθ0).ne']
        rfl
      have h1 : ENNReal.ofReal (qmedian θ μ (fun z ↦ erealAbs (w z))
          (Metric.ball y (4 * (2 : ℝ) ^ k))) ≤ (C_m : ℝ≥0∞) * M_w x := by
        refine hq_bd.trans ?_; rw [show 1 / (p / 2) = 2 / p by ring]
        calc ((ENNReal.ofReal θ)⁻¹ * ⨍⁻ z in Metric.ball y (4 * (2 : ℝ) ^ k),
              (w z).abs ^ (p / 2) ∂μ) ^ (2 / p)
            ≤ ((ENNReal.ofReal θ)⁻¹ * (ENNReal.ofReal (c_μ ^ 2) *
                TauCeti.maximalFunction μ (fun z ↦ (w z).abs ^ (p / 2)) x)) ^ (2 / p) := by gcongr
          _ = (C_m : ℝ≥0∞) * M_w x := by
              rw [← mul_assoc, ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← hCm_eq]; rfl
      have ha_nn : 0 ≤ qmedian θ μ (fun z ↦ erealAbs (w z)) (Metric.ball y (4 * (2 : ℝ) ^ k)) :=
        qmedian_nonneg_of_nonneg hθ0 hθ1 hwL0.erealAbs Metric.isOpen_ball.measurableSet
          (hstand.measure_ball_pos y (by positivity))
          (hstand.measure_ball_lt_top y (by positivity)) (fun z _ ↦ erealAbs_nonneg (w z))
      simpa [ENNReal.ofReal_toReal hM_top, ha_nn] using ENNReal.toReal_mono hM_top h1
  · exact Measurable.iSup fun k ↦ ENNReal.continuous_ofReal.measurable.comp (hcont k).measurable

private lemma qmedian_ball_four_diff_le [OpensMeasurableSpace X] {c_μ c_R κ : ℝ} {μ : Measure X}
    (hstand : IsStandingMetricMeasure c_μ c_R κ μ) {s p θ : ℝ} (hs0 : 0 ≤ s) (hp : 0 < p)
    (hθ0 : 0 < θ) (hθ : θ ≤ 1 / 2) {w : X → EReal} {g : X → ℝ≥0∞}
    (hg_abs : IsSGradient s μ (fun x ↦ erealAbs (w x)) g)
    {k : ℤ} {x₁ x₂ y₁ y₂ : X} {D_r : ℝ} (hD_pos : 0 < D_r)
    (hxy₁ : dist x₁ y₁ < 3 * (2 : ℝ) ^ k) (hxy₂ : dist x₂ y₂ < 3 * (2 : ℝ) ^ k)
    (hdist : ∀ p₁ ∈ Metric.ball y₁ (4 * (2 : ℝ) ^ k),
      ∀ p₂ ∈ Metric.ball y₂ (4 * (2 : ℝ) ^ k), dist p₁ p₂ ≤ D_r) :
    let q : ℝ := p / 2
    let θ_nn : ℝ≥0 := ⟨θ, hθ0.le⟩
    let c2_nn : ℝ≥0 := ⟨c_μ ^ 2, sq_nonneg c_μ⟩
    let C_base : ℝ≥0 := ((2 : ℝ≥0) ^ q * θ_nn⁻¹ * c2_nn) ^ (2 / p)
    ENNReal.ofReal |qmedian θ μ (fun z ↦ erealAbs (w z)) (Metric.ball y₁ (4 * (2 : ℝ) ^ k)) -
        qmedian θ μ (fun z ↦ erealAbs (w z)) (Metric.ball y₂ (4 * (2 : ℝ) ^ k))| ≤
      (C_base : ℝ≥0∞) * ENNReal.ofReal (D_r ^ s) * 2 ^ (2 / p) *
        (maxGradOp μ p g x₁ + maxGradOp μ p g x₂) := by
  intro q θ_nn c2_nn C_base
  have hq : 0 < q := half_pos hp
  have hρ : 0 < (2 : ℝ) ^ k := zpow_pos two_pos k
  have hCb_eq : (C_base : ℝ≥0∞) =
      (2 ^ q * (ENNReal.ofReal θ)⁻¹ * ENNReal.ofReal (c_μ ^ 2)) ^ (2 / p) := by
    dsimp only [C_base]
    rw [ENNReal.coe_rpow_of_nonneg _ (by positivity), ENNReal.coe_mul, ENNReal.coe_mul,
      ENNReal.coe_rpow_of_nonneg _ hq.le, ENNReal.coe_ofNat,
      ENNReal.coe_inv (Subtype.coe_ne_coe.mp hθ0.ne'),
      ← ENNReal.ofReal_coe_nnreal (p := θ_nn),
      ← ENNReal.ofReal_coe_nnreal (p := c2_nn)]; rfl
  have hsub := qmedian_sub_qmedian_rpow_le hθ0 hθ hs0 hq hg_abs
    (E := Metric.ball y₁ (4 * (2 : ℝ) ^ k)) (F := Metric.ball y₂ (4 * (2 : ℝ) ^ k))
    Metric.isOpen_ball.measurableSet Metric.isOpen_ball.measurableSet
    (hstand.measure_ball_pos y₁ (by positivity)) (hstand.measure_ball_lt_top y₁ (by positivity))
    (hstand.measure_ball_pos y₂ (by positivity)) (hstand.measure_ball_lt_top y₂ (by positivity))
    (D := ENNReal.ofReal D_r) (fun p₁ hp₁ p₂ hp₂ ↦ by
      rw [edist_dist]; exact ENNReal.ofReal_le_ofReal (hdist p₁ hp₁ p₂ hp₂))
  have havg_sum :
      ⨍⁻ z in Metric.ball y₁ (4 * (2 : ℝ) ^ k), g z ^ q ∂μ +
        ⨍⁻ z in Metric.ball y₂ (4 * (2 : ℝ) ^ k), g z ^ q ∂μ ≤
      ENNReal.ofReal (c_μ ^ 2) * (TauCeti.maximalFunction μ (fun z ↦ g z ^ q) x₁ +
        TauCeti.maximalFunction μ (fun z ↦ g z ^ q) x₂) := by
    rw [mul_add]
    exact add_le_add (laverage_ball_four_mul_le hstand (x := x₁) (y := y₁) hρ hxy₁ _)
      (laverage_ball_four_mul_le hstand (x := x₂) (y := y₂) hρ hxy₂ _)
  have hpow := ENNReal.rpow_le_rpow
    (hsub.trans (mul_le_mul_right havg_sum _)) (one_div_nonneg.mpr hq.le)
  rw [← ENNReal.rpow_mul, mul_one_div_cancel hq.ne', ENNReal.rpow_one,
    show 1 / q = 2 / p by dsimp [q]; ring] at hpow
  refine hpow.trans ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ENNReal.mul_rpow_of_nonneg (2 ^ q * (ENNReal.ofReal θ)⁻¹) _ (by positivity),
    ENNReal.mul_rpow_of_nonneg (ENNReal.ofReal (c_μ ^ 2)) _ (by positivity),
    ← ENNReal.rpow_mul (ENNReal.ofReal D_r),
    show (s * q) * (2 / p) = s by dsimp [q]; field_simp,
    ENNReal.ofReal_rpow_of_nonneg hD_pos.le hs0]
  have hadd := ENNReal.add_rpow_le_two_rpow_mul_rpow_add_rpow
    (TauCeti.maximalFunction μ (fun z ↦ g z ^ q) x₁)
    (TauCeti.maximalFunction μ (fun z ↦ g z ^ q) x₂) (div_nonneg two_pos.le hp.le)
  rw [← mul_assoc]
  calc ((2 ^ q * (ENNReal.ofReal θ)⁻¹) ^ (2 / p) * ENNReal.ofReal (D_r ^ s)) *
        (ENNReal.ofReal (c_μ ^ 2)) ^ (2 / p) *
        (TauCeti.maximalFunction μ (fun z ↦ g z ^ q) x₁ +
          TauCeti.maximalFunction μ (fun z ↦ g z ^ q) x₂) ^ (2 / p)
      ≤ ((2 ^ q * (ENNReal.ofReal θ)⁻¹) ^ (2 / p) * ENNReal.ofReal (D_r ^ s)) *
          (ENNReal.ofReal (c_μ ^ 2)) ^ (2 / p) *
          (2 ^ (2 / p) * (maxGradOp μ p g x₁ + maxGradOp μ p g x₂)) :=
        mul_le_mul_right hadd _
    _ = (C_base : ℝ≥0∞) * ENNReal.ofReal (D_r ^ s) * 2 ^ (2 / p) *
          (maxGradOp μ p g x₁ + maxGradOp μ p g x₂) := by
        rw [hCb_eq,
          ENNReal.mul_rpow_of_nonneg (2 ^ q * (ENNReal.ofReal θ)⁻¹) (ENNReal.ofReal (c_μ ^ 2))
            (by positivity),
          ENNReal.mul_rpow_of_nonneg (2 ^ q) (ENNReal.ofReal θ)⁻¹ (by positivity)]
        ring

private lemma smoothMedianSeq_sub_le [OpensMeasurableSpace X] {c_μ c_R κ : ℝ} {μ : Measure X}
    (hstand : IsStandingMetricMeasure c_μ c_R κ μ) {s p θ : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1)
    (hp : 0 < p) (hθ0 : 0 < θ) (hθ : θ ≤ 1 / 2) :
    ∃ C_grad : ℝ≥0, 0 < C_grad ∧
      ∀ {Γ : ℤ → Set X},
        (∀ k : ℤ, Set.univ ⊆ ⋃ y ∈ Γ k, Metric.ball y ((2 : ℝ) ^ k)) →
        ∀ {hfin3 : ∀ k x, (Γ k ∩ Metric.ball x (3 * (2 : ℝ) ^ k)).Finite},
        (∀ k x, ((hfin3 k x).toFinset.card : ℝ) ≤ c_μ ^ 4) →
        ∀ {w : X → EReal} {g : X → ℝ≥0∞},
          IsSGradient s μ (fun x ↦ erealAbs (w x)) g →
          ∀ {x y : X}, maxGradOp μ p g x ≠ ⊤ → maxGradOp μ p g y ≠ ⊤ → ∀ k : ℤ,
            |smoothMedianSeq θ μ Γ w k x - smoothMedianSeq θ μ Γ w k y| ≤
              dist x y ^ s * ((C_grad : ℝ) * (maxGradOp μ p g x).toReal +
                (C_grad : ℝ) * (maxGradOp μ p g y).toReal) := by
  have hc_pos : 0 < c_μ := zero_lt_one.trans_le hstand.one_le_c_μ
  let q : ℝ := p / 2
  let θ_nn : ℝ≥0 := ⟨θ, hθ0.le⟩
  let c2_nn : ℝ≥0 := ⟨c_μ ^ 2, sq_nonneg c_μ⟩
  let C_base : ℝ≥0 := ((2 : ℝ≥0) ^ q * θ_nn⁻¹ * c2_nn) ^ (2 / p)
  let r13 : ℝ≥0 := ⟨13 ^ s, by positivity⟩
  let r12 : ℝ≥0 := ⟨12 ^ s, by positivity⟩
  let rc4 : ℝ≥0 := ⟨c_μ ^ 4 * (1 + c_μ ^ 4), by positivity⟩
  let C_far : ℝ≥0 := C_base * r13 * (2 : ℝ≥0) ^ (2 / p)
  let C_near : ℝ≥0 := 2 * C_base * r12 * (2 : ℝ≥0) ^ (2 / p) * rc4
  let C_grad : ℝ≥0 := max C_far C_near
  have hr13_pos : 0 < r13 := Subtype.coe_lt_coe.mp (by change (0 : ℝ) < 13 ^ s; positivity)
  have hCbase_pos : 0 < C_base := NNReal.rpow_pos
    (mul_pos (mul_pos (NNReal.rpow_pos (by norm_num)) (inv_pos.mpr hθ0)) (pow_pos hc_pos 2))
  have hCgrad_pos : 0 < C_grad :=
    (mul_pos (mul_pos hCbase_pos hr13_pos) (NNReal.rpow_pos (by norm_num))).trans_le
      (le_max_left _ _)
  have hCfar_eq : (C_far : ℝ≥0∞) =
      (C_base : ℝ≥0∞) * ENNReal.ofReal (13 ^ s) * (2 : ℝ≥0∞) ^ (2 / p) := by
    dsimp only [C_far]
    rw [ENNReal.coe_mul, ENNReal.coe_mul,
      ENNReal.coe_rpow_of_nonneg (2 : ℝ≥0) (div_nonneg two_pos.le hp.le), ENNReal.coe_ofNat,
      ← ENNReal.ofReal_coe_nnreal (p := r13)]; rfl
  have hCnear_eq : (C_near : ℝ≥0∞) =
      2 * (C_base : ℝ≥0∞) * ENNReal.ofReal (12 ^ s) * (2 : ℝ≥0∞) ^ (2 / p) *
        ENNReal.ofReal (c_μ ^ 4 * (1 + c_μ ^ 4)) := by
    dsimp only [C_near]
    simp only [ENNReal.coe_mul, ENNReal.coe_ofNat,
      ENNReal.coe_rpow_of_nonneg _ (div_nonneg two_pos.le hp.le)]
    rw [← ENNReal.ofReal_coe_nnreal (p := r12), ← ENNReal.ofReal_coe_nnreal (p := rc4)]; rfl
  refine ⟨C_grad, hCgrad_pos, fun {Γ} hcov {hfin3} hcard {w} {g} hg_abs {x y}
      hMgx hMgy k ↦ ?_⟩
  have hρ : 0 < (2 : ℝ) ^ k := zpow_pos two_pos k
  have hfin2 : ∀ z, (Γ k ∩ Metric.ball z (2 * (2 : ℝ) ^ k)).Finite := fun z ↦
    (hfin3 k z).subset (Set.inter_subset_inter_right _ (Metric.ball_subset_ball (by linarith)))
  rcases eq_or_ne x y with rfl | hne
  · simp only [sub_self, abs_zero, dist_self]; positivity
  have hxy_pos : 0 < dist x y := dist_pos.mpr hne
  have h_pack : ENNReal.ofReal (dist x y ^ s *
      ((C_grad : ℝ) * (maxGradOp μ p g x).toReal +
        (C_grad : ℝ) * (maxGradOp μ p g y).toReal)) =
      ENNReal.ofReal (dist x y ^ s) *
        ((C_grad : ℝ≥0∞) * (maxGradOp μ p g x + maxGradOp μ p g y)) := by
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg dist_nonneg s),
      ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul (NNReal.coe_nonneg C_grad),
      ENNReal.ofReal_mul (NNReal.coe_nonneg C_grad),
      ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_toReal hMgx, ENNReal.ofReal_toReal hMgy]
    ring
  rcases le_or_gt ((2 : ℝ) ^ k) (dist x y) with hfar | hnear
  · refine abs_smoothNetSum_sub_le_far hρ (hcov k) hfin2 fun y₁ _ hxy₁ y₂ _ hyy₂ ↦ ?_
    have hxy₁' : dist x y₁ < 3 * (2 : ℝ) ^ k := by
      have hx₁ : dist x y₁ < 2 * (2 : ℝ) ^ k := hxy₁
      linarith
    have hyy₂' : dist y y₂ < 3 * (2 : ℝ) ^ k := by
      have hy₂ : dist y y₂ < 2 * (2 : ℝ) ^ k := hyy₂
      linarith
    have hq_d := qmedian_ball_four_diff_le hstand hs0.le hp hθ0 hθ hg_abs
      (D_r := 13 * dist x y) (by positivity) hxy₁' hyy₂' fun p₁ hp₁ p₂ hp₂ ↦ by
        have hp₁' : dist p₁ y₁ < 4 * (2 : ℝ) ^ k := hp₁
        have hp₂' : dist p₂ y₂ < 4 * (2 : ℝ) ^ k := hp₂
        have hx₁' : dist x y₁ < 2 * (2 : ℝ) ^ k := hxy₁
        have hy₂' : dist y y₂ < 2 * (2 : ℝ) ^ k := hyy₂
        have h1 : dist p₁ x ≤ dist p₁ y₁ + dist x y₁ := by
          linarith [dist_triangle p₁ y₁ x, dist_comm x y₁]
        have h2 : dist y p₂ ≤ dist y y₂ + dist p₂ y₂ := by
          linarith [dist_triangle y y₂ p₂, dist_comm p₂ y₂]
        have h3 : dist p₁ p₂ ≤ dist p₁ x + dist x y + dist y p₂ := dist_triangle4 p₁ x y p₂
        linarith
    refine (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (hq_d.trans ?_)
    rw [h_pack, Real.mul_rpow (by norm_num) dist_nonneg, ENNReal.ofReal_mul (by positivity)]
    calc (C_base : ℝ≥0∞) * (ENNReal.ofReal (13 ^ s) * ENNReal.ofReal (dist x y ^ s)) *
          2 ^ (2 / p) * (maxGradOp μ p g x + maxGradOp μ p g y)
        = ENNReal.ofReal (dist x y ^ s) *
            ((C_far : ℝ≥0∞) * (maxGradOp μ p g x + maxGradOp μ p g y)) := by
          rw [hCfar_eq]; ring
      _ ≤ ENNReal.ofReal (dist x y ^ s) *
            ((C_grad : ℝ≥0∞) * (maxGradOp μ p g x + maxGradOp μ p g y)) := by
          gcongr; exact show C_far ≤ C_grad from le_max_left _ _
  · obtain ⟨y₀, hy₀, hxy₀⟩ := Set.mem_iUnion₂.mp ((hcov k) (Set.mem_univ x))
    have hxy₀' : dist x y₀ < 3 * (2 : ℝ) ^ k := by
      have hx₀ : dist x y₀ < (2 : ℝ) ^ k := hxy₀
      linarith
    have hM_top : (C_base : ℝ≥0∞) * ENNReal.ofReal ((12 * (2 : ℝ) ^ k) ^ s) * 2 ^ (2 / p) *
        (maxGradOp μ p g x + maxGradOp μ p g x) ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top
        ENNReal.ofReal_ne_top) (two_rpow_lt_top_mm _).ne) (ENNReal.add_ne_top.mpr ⟨hMgx, hMgx⟩)
    refine (abs_smoothNetSum_sub_le_near hρ (hcov k) (hfin3 k) hnear hy₀ hxy₀
      (M := ((C_base : ℝ≥0∞) * ENNReal.ofReal ((12 * (2 : ℝ) ^ k) ^ s) * 2 ^ (2 / p) *
        (maxGradOp μ p g x + maxGradOp μ p g x)).toReal) fun y₁ _ hy₁B ↦ ?_).trans ?_
    · have hy₁' : dist x y₁ < 3 * (2 : ℝ) ^ k := by
        rw [Metric.mem_ball, dist_comm] at hy₁B; exact hy₁B
      have hq_d := qmedian_ball_four_diff_le hstand hs0.le hp hθ0 hθ hg_abs
        (D_r := 12 * (2 : ℝ) ^ k) (by positivity) hy₁' hxy₀'
        fun p₁ hp₁ p₂ hp₂ ↦ by
          have hp₁' : dist p₁ y₁ < 4 * (2 : ℝ) ^ k := hp₁
          have hp₂' : dist p₂ y₀ < 4 * (2 : ℝ) ^ k := hp₂
          have hx₀' : dist x y₀ < (2 : ℝ) ^ k := hxy₀
          have hy₁B' : dist y₁ x < 3 * (2 : ℝ) ^ k := hy₁B
          have h1 : dist p₁ p₂ ≤ dist p₁ y₁ + dist y₁ x + dist x y₀ + dist y₀ p₂ :=
            (dist_triangle4 p₁ y₁ x p₂).trans (by linarith [dist_triangle x y₀ p₂])
          rw [dist_comm y₀ p₂] at h1
          linarith
      exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp
        (hq_d.trans_eq (ENNReal.ofReal_toReal hM_top).symm)
    · have hdiv_rpow : (dist x y / (2 : ℝ) ^ k) * ((2 : ℝ) ^ k) ^ s ≤ dist x y ^ s := by
        have hlt1 : dist x y / (2 : ℝ) ^ k < 1 := (div_lt_one hρ).mpr hnear
        have hle : dist x y / (2 : ℝ) ^ k ≤ (dist x y / (2 : ℝ) ^ k) ^ s := by
          simpa only [Real.rpow_one] using
            Real.rpow_le_rpow_of_exponent_ge (div_pos hxy_pos hρ) hlt1.le hs1
        calc (dist x y / (2 : ℝ) ^ k) * ((2 : ℝ) ^ k) ^ s
            ≤ (dist x y / (2 : ℝ) ^ k) ^ s * ((2 : ℝ) ^ k) ^ s :=
              mul_le_mul_of_nonneg_right hle (by positivity)
          _ = dist x y ^ s := by
              rw [Real.div_rpow dist_nonneg hρ.le, div_mul_cancel₀ _ (by positivity)]
      have hcard_mul : ((hfin3 k x).toFinset.card : ℝ) *
          (1 + ((hfin3 k x).toFinset.card : ℝ)) ≤ c_μ ^ 4 * (1 + c_μ ^ 4) :=
        mul_le_mul (hcard k x) (by linarith [hcard k x]) (by positivity) (by positivity)
      let M_near : ℝ := ((C_base : ℝ≥0∞) * ENNReal.ofReal ((12 * (2 : ℝ) ^ k) ^ s) * 2 ^ (2 / p) *
        (maxGradOp μ p g x + maxGradOp μ p g x)).toReal
      have h_bd : ((hfin3 k x).toFinset.card : ℝ) * (1 + ((hfin3 k x).toFinset.card : ℝ)) *
          (dist x y / (2 : ℝ) ^ k) * M_near ≤
          (c_μ ^ 4 * (1 + c_μ ^ 4)) * (dist x y / (2 : ℝ) ^ k) * M_near :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hcard_mul (div_nonneg dist_nonneg hρ.le))
          ENNReal.toReal_nonneg
      refine h_bd.trans ((ENNReal.ofReal_le_ofReal_iff (by positivity)).mp ?_)
      have hM_near_eq : ENNReal.ofReal M_near =
          (C_base : ℝ≥0∞) * ENNReal.ofReal ((12 * (2 : ℝ) ^ k) ^ s) * 2 ^ (2 / p) *
            (maxGradOp μ p g x + maxGradOp μ p g x) := ENNReal.ofReal_toReal hM_top
      calc ENNReal.ofReal ((c_μ ^ 4 * (1 + c_μ ^ 4)) * (dist x y / (2 : ℝ) ^ k) * M_near)
          = ENNReal.ofReal (c_μ ^ 4 * (1 + c_μ ^ 4)) * ENNReal.ofReal (dist x y / (2 : ℝ) ^ k) *
              ((C_base : ℝ≥0∞) * (ENNReal.ofReal (12 ^ s) * ENNReal.ofReal (((2 : ℝ) ^ k) ^ s)) *
                2 ^ (2 / p) * (maxGradOp μ p g x + maxGradOp μ p g x)) := by
            rw [ENNReal.ofReal_mul (p := c_μ ^ 4 * (1 + c_μ ^ 4) * (dist x y / (2 : ℝ) ^ k))
                (by positivity),
              ENNReal.ofReal_mul (p := c_μ ^ 4 * (1 + c_μ ^ 4)) (by positivity), hM_near_eq,
              Real.mul_rpow (by norm_num) hρ.le,
              ENNReal.ofReal_mul (p := (12 : ℝ) ^ s) (by positivity)]
        _ = (ENNReal.ofReal (dist x y / (2 : ℝ) ^ k) * ENNReal.ofReal (((2 : ℝ) ^ k) ^ s)) *
              ((C_near : ℝ≥0∞) * maxGradOp μ p g x) := by
            rw [hCnear_eq, show maxGradOp μ p g x + maxGradOp μ p g x = 2 * maxGradOp μ p g x by
              ring]; ring
        _ ≤ ENNReal.ofReal (dist x y ^ s * ((C_grad : ℝ) * (maxGradOp μ p g x).toReal +
              (C_grad : ℝ) * (maxGradOp μ p g y).toReal)) := by
            rw [h_pack]
            refine mul_le_mul' ?_ (mul_le_mul
              (ENNReal.coe_le_coe.mpr (le_max_right C_far C_near))
              le_self_add (by positivity) (by positivity))
            rw [← ENNReal.ofReal_mul (div_nonneg dist_nonneg hρ.le)]
            exact ENNReal.ofReal_le_ofReal hdiv_rpow

private lemma smoothMedianSup_isSGradient {s θ : ℝ} {μ : Measure X} {Γ : ℤ → Set X}
    {w : X → EReal} {N : Set X} (hN : μ N = 0)
    (hV_L0 : InL0 μ (fun x ↦ (smoothMedianSup θ μ Γ w x : EReal)))
    (hV_top : ∀ x ∉ N, smoothMedianSup θ μ Γ w x ≠ ⊤)
    {C_grad : ℝ≥0} {M_g : X → ℝ≥0∞} (hMg_meas : Measurable M_g)
    (hMg_top : ∀ x ∉ N, M_g x ≠ ⊤)
    (hseq : ∀ {x y : X}, x ∉ N → y ∉ N → ∀ k : ℤ,
      |smoothMedianSeq θ μ Γ w k x - smoothMedianSeq θ μ Γ w k y| ≤
        dist x y ^ s * ((C_grad : ℝ) * (M_g x).toReal + (C_grad : ℝ) * (M_g y).toReal)) :
    IsSGradient s μ (fun x ↦ (smoothMedianSup θ μ Γ w x : EReal))
      (fun x ↦ (C_grad : ℝ≥0∞) * M_g x) := by
  let V := smoothMedianSup θ μ Γ w
  refine ⟨hV_L0, measurable_const.mul hMg_meas, N, hN, fun x hx y hy ↦ ?_⟩
  have hV_side : ∀ {a b : X}, a ∉ N → b ∉ N →
      (V a).toReal ≤ (V b).toReal + dist a b ^ s *
        ((C_grad : ℝ) * (M_g a).toReal + (C_grad : ℝ) * (M_g b).toReal) := by
    intro a b ha hb
    have hVb := hV_top b hb
    have hVa_le : V a ≤ V b + ENNReal.ofReal (dist a b ^ s *
        ((C_grad : ℝ) * (M_g a).toReal + (C_grad : ℝ) * (M_g b).toReal)) := by
      refine iSup_le fun k ↦ ?_
      have hvb_le : smoothMedianSeq θ μ Γ w k b ≤ (V b).toReal := by
        by_cases h0 : smoothMedianSeq θ μ Γ w k b ≤ 0
        · exact h0.trans ENNReal.toReal_nonneg
        · have := ENNReal.toReal_mono hVb (le_iSup (fun j ↦
            ENNReal.ofReal (smoothMedianSeq θ μ Γ w j b)) k)
          rwa [ENNReal.toReal_ofReal (not_le.mp h0).le] at this
      have h_step : smoothMedianSeq θ μ Γ w k a ≤ (V b).toReal + dist a b ^ s *
          ((C_grad : ℝ) * (M_g a).toReal + (C_grad : ℝ) * (M_g b).toReal) := by
        linarith [(abs_sub_le_iff.mp (hseq ha hb k)).1]
      refine (ENNReal.ofReal_le_ofReal h_step).trans_eq ?_
      rw [ENNReal.ofReal_add ENNReal.toReal_nonneg (by positivity), ENNReal.ofReal_toReal hVb]
    simpa only [ENNReal.toReal_add hVb ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (by positivity : 0 ≤ dist a b ^ s *
        ((C_grad : ℝ) * (M_g a).toReal + (C_grad : ℝ) * (M_g b).toReal))] using
      ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hVb, ENNReal.ofReal_ne_top⟩) hVa_le
  have hV_diff : |(V x).toReal - (V y).toReal| ≤ dist x y ^ s *
      ((C_grad : ℝ) * (M_g x).toReal + (C_grad : ℝ) * (M_g y).toReal) :=
    abs_sub_le_iff.mpr
      ⟨sub_le_iff_le_add'.mpr (hV_side hx hy),
        sub_le_iff_le_add'.mpr ((hV_side hy hx).trans_eq (by
          rw [dist_comm y x, add_comm ((C_grad : ℝ) * (M_g y).toReal)]))⟩
  have h_toReal : ∀ {z}, V z ≠ ⊤ → ((V z : ℝ≥0∞) : EReal) = ((V z).toReal : EReal) :=
    fun {z} hz ↦ by conv_lhs => rw [← ENNReal.ofReal_toReal hz, EReal.coe_ennreal_ofReal,
      max_eq_left ENNReal.toReal_nonneg]
  have hVx_eq : ((smoothMedianSup θ μ Γ w x : ℝ≥0∞) : EReal) = ((V x).toReal : EReal) :=
    h_toReal (hV_top x hx)
  have hVy_eq : ((smoothMedianSup θ μ Γ w y : ℝ≥0∞) : EReal) = ((V y).toReal : EReal) :=
    h_toReal (hV_top y hy)
  dsimp only
  rw [hVx_eq, hVy_eq]
  refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, EReal.coe_ne_bot _, EReal.coe_ne_top _, ?_⟩
  rw [EReal.toReal_coe, EReal.toReal_coe]
  refine (ENNReal.ofReal_le_ofReal hV_diff).trans_eq ?_
  rw [ENNReal.ofReal_mul (Real.rpow_nonneg dist_nonneg s),
    ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul (NNReal.coe_nonneg C_grad),
    ENNReal.ofReal_mul (NNReal.coe_nonneg C_grad),
    ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_toReal (hMg_top x hx),
    ENNReal.ofReal_toReal (hMg_top y hy)]

private lemma exists_dyadic_separated_nets [OpensMeasurableSpace X] {c_μ c_R κ : ℝ}
    {μ : Measure X} (hstand : IsStandingMetricMeasure c_μ c_R κ μ) :
    ∃ (Γ : ℤ → Set X) (hfin3 : ∀ k x, (Γ k ∩ Metric.ball x (3 * (2 : ℝ) ^ k)).Finite),
      (∀ k : ℤ, Set.univ ⊆ ⋃ y ∈ Γ k, Metric.ball y ((2 : ℝ) ^ k)) ∧
      (∀ k x, ((hfin3 k x).toFinset.card : ℝ) ≤ c_μ ^ 4) := by
  classical
  have : TopologicalSpace.SeparableSpace X := hstand.separableSpace
  have hnet_ex : ∀ k : ℤ, ∃ Γ : Set X, Metric.IsSeparatedBy ((2 : ℝ) ^ k) Γ ∧
      Set.univ ⊆ ⋃ y ∈ Γ, Metric.ball y ((2 : ℝ) ^ k) := fun k ↦ by
    obtain ⟨Γ, -, hsep, hcov, -⟩ :=
      Metric.exists_maximal_isSeparatedBy (C := (Set.univ : Set X)) (zpow_pos (two_pos (α := ℝ)) k)
    exact ⟨Γ, hsep, hcov⟩
  let Γ : ℤ → Set X := fun k ↦ (hnet_ex k).choose
  have hfin3 : ∀ k x, (Γ k ∩ Metric.ball x (3 * (2 : ℝ) ^ k)).Finite := fun k x ↦ by
    have hρ : 0 < (2 : ℝ) ^ k := zpow_pos two_pos k
    exact (separated_inter_ball_finite_card_le hstand hρ (R := 3 * (2 : ℝ) ^ k) (by positivity)
      (hnet_ex k).choose_spec.1 (m := 4) (by linarith) x).1
  refine ⟨Γ, hfin3, fun k ↦ (hnet_ex k).choose_spec.2, fun k x ↦ ?_⟩
  have hρ : 0 < (2 : ℝ) ^ k := zpow_pos two_pos k
  exact (separated_inter_ball_finite_card_le hstand hρ (R := 3 * (2 : ℝ) ^ k) (by positivity)
    (hnet_ex k).choose_spec.1 (m := 4) (by linarith) x).2 _ (by rw [(hfin3 k x).coe_toFinset])

private lemma medianMaximal_smooth_dominated_of_net [OpensMeasurableSpace X] {c_μ c_R κ : ℝ}
    {μ : Measure X} (hstand : IsStandingMetricMeasure c_μ c_R κ μ) {s p θ : ℝ} (_hs0 : 0 < s)
    (hp : 0 < p) (hθ0 : 0 < θ) (hθ : θ ≤ min (1 / 2) (1 / (2 * c_μ ^ 3)))
    {Γ : ℤ → Set X} (hΓ_cov : ∀ k : ℤ, Set.univ ⊆ ⋃ y ∈ Γ k, Metric.ball y ((2 : ℝ) ^ k))
    {hfin3 : ∀ k x, (Γ k ∩ Metric.ball x (3 * (2 : ℝ) ^ k)).Finite}
    (_hcard : ∀ k x, ((hfin3 k x).toFinset.card : ℝ) ≤ c_μ ^ 4)
    {C_grad : ℝ≥0}
    (hseq : ∀ {w : X → EReal} {g : X → ℝ≥0∞},
      IsSGradient s μ (fun x ↦ erealAbs (w x)) g →
      ∀ {x y : X}, maxGradOp μ p g x ≠ ⊤ → maxGradOp μ p g y ≠ ⊤ → ∀ k : ℤ,
        |smoothMedianSeq θ μ Γ w k x - smoothMedianSeq θ μ Γ w k y| ≤
          dist x y ^ s * ((C_grad : ℝ) * (maxGradOp μ p g x).toReal +
            (C_grad : ℝ) * (maxGradOp μ p g y).toReal))
    {w : X → EReal} {g : X → ℝ≥0∞}
    (hw_lp : lpQuasiNorm p μ (fun x ↦ (w x).abs) < ⊤)
    (hg_grad : IsSGradient s μ w g) (hg_lp : lpQuasiNorm p μ g < ⊤) :
    let c8 : ℝ≥0 := Real.toNNReal (8 * (c_μ ^ 2) ^ 3)
    let C_tot : ℝ≥0 :=
      max (smoothMedianConst c_μ θ p * c8 ^ (1 / p)) (C_grad * c8 ^ (1 / p))
    ∃ V : X → ℝ≥0∞,
      (∀ t : ℝ≥0∞, IsOpen {x | t < V x}) ∧
      (∀ x, medianMaximal μ w x ≤ V x) ∧
      MemHajlasz s p μ (fun x ↦ (V x : EReal)) ∧
      hajlaszNorm s p μ (fun x ↦ (V x : EReal)) ≤
        (C_tot : ℝ≥0∞) * (lpQuasiNorm p μ (fun x ↦ (w x).abs) + lpQuasiNorm p μ g) := by
  intro c8 C_tot
  have : TopologicalSpace.SeparableSpace X := hstand.separableSpace
  have hc8_eq : (c8 : ℝ≥0∞) = ENNReal.ofReal (8 * (c_μ ^ 2) ^ 3) := rfl
  let C_m : ℝ≥0 := smoothMedianConst c_μ θ p
  let V : X → ℝ≥0∞ := smoothMedianSup θ μ Γ w
  let M_w : X → ℝ≥0∞ := maxGradOp μ p (fun z ↦ (w z).abs)
  let M_g : X → ℝ≥0∞ := maxGradOp μ p g
  obtain ⟨hV_open, hV_ge, hV_le, hV_meas⟩ :=
    smoothNet_median_bounds hstand hp hθ0 hθ hΓ_cov hfin3 hg_grad.inL0
  have hMw_meas : Measurable M_w :=
    (hstand.isDoublingMeasureWith.measurable_maximalFunction
      ((measurable_ereal_abs.comp hg_grad.inL0.measurable).pow_const
        (p / 2)).aemeasurable).pow_const _
  have hMg_meas : Measurable M_g := (hstand.isDoublingMeasureWith.measurable_maximalFunction
    (hg_grad.measurable.pow_const (p / 2)).aemeasurable).pow_const _
  have hMw_lp : lpQuasiNorm p μ M_w ≤
      ((c8 ^ (1 / p) : ℝ≥0) : ℝ≥0∞) * lpQuasiNorm p μ (fun x ↦ (w x).abs) := by
    rw [ENNReal.coe_rpow_of_nonneg _ (one_div_nonneg.mpr hp.le), hc8_eq]
    exact lpQuasiNorm_maximalFunction_rpow_le hstand hp
      (measurable_ereal_abs.comp hg_grad.inL0.measurable)
  have hMg_lp : lpQuasiNorm p μ M_g ≤ ((c8 ^ (1 / p) : ℝ≥0) : ℝ≥0∞) * lpQuasiNorm p μ g := by
    rw [ENNReal.coe_rpow_of_nonneg _ (one_div_nonneg.mpr hp.le), hc8_eq]
    exact lpQuasiNorm_maximalFunction_rpow_le hstand hp hg_grad.measurable
  have hV_lp : lpQuasiNorm p μ V ≤
      ((C_m * c8 ^ (1 / p) : ℝ≥0) : ℝ≥0∞) * lpQuasiNorm p μ (fun x ↦ (w x).abs) := calc
    lpQuasiNorm p μ V ≤ lpQuasiNorm p μ (fun x ↦ (C_m : ℝ≥0∞) * M_w x) :=
        lpQuasiNorm_mono hp.le hV_le
    _ = (C_m : ℝ≥0∞) * lpQuasiNorm p μ M_w :=
        lpQuasiNorm_const_mul hp (ENNReal.coe_ne_top (r := C_m)) M_w
    _ ≤ (C_m : ℝ≥0∞) * (((c8 ^ (1 / p) : ℝ≥0) : ℝ≥0∞) * lpQuasiNorm p μ (fun x ↦ (w x).abs)) :=
        mul_le_mul_right hMw_lp _
    _ = ((C_m * c8 ^ (1 / p) : ℝ≥0) : ℝ≥0∞) * lpQuasiNorm p μ (fun x ↦ (w x).abs) := by
        rw [ENNReal.coe_mul, mul_assoc]
  let N : Set X := {x | M_w x = ⊤} ∪ {x | M_g x = ⊤}
  have hN_zero : μ N = 0 := by
    have hae_fin : ∀ {f : X → ℝ≥0∞}, Measurable f → lpQuasiNorm p μ f < ⊤ →
        μ {x | f x = ⊤} = 0 := fun {f} hf hf_lp ↦ by
      have hae : ∀ᵐ x ∂μ, f x ^ p < ⊤ :=
        ae_lt_top (hf.pow_const p) ((lpQuasiNorm_lt_top_iff hp).mp hf_lp).ne
      have hsub : {x | f x = ⊤} ⊆ {x | ¬ f x ^ p < ⊤} := fun x hx hlt ↦ by
        simp only [mem_ofPred_eq] at hx hlt
        rw [hx, ENNReal.top_rpow_of_pos hp] at hlt
        exact lt_irrefl ⊤ hlt
      exact measure_mono_null hsub (ae_iff.mp hae)
    exact measure_union_null
      (hae_fin hMw_meas (hMw_lp.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hw_lp)))
      (hae_fin hMg_meas (hMg_lp.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hg_lp)))
  have hV_L0 : InL0 μ (fun x ↦ (V x : EReal)) := InL0.of_ennreal hV_meas (by
    rw [ae_iff]; refine measure_mono_null (fun x hx ↦ Or.inl ?_) hN_zero
    by_contra hmw; exact hx (lt_top_iff_ne_top.mp ((hV_le x).trans_lt
      (ENNReal.mul_lt_top ENNReal.coe_lt_top (lt_top_iff_ne_top.mpr hmw)))))
  have hV_grad := smoothMedianSup_isSGradient hN_zero hV_L0
    (fun x hx ↦ lt_top_iff_ne_top.mp ((hV_le x).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top
      (lt_top_iff_ne_top.mpr fun h ↦ hx (Or.inl h))))) hMg_meas (fun x hx ↦ fun h ↦ hx (Or.inr h))
    (fun {x y} hx hy k ↦ hseq (isSGradient_erealAbs hg_grad)
      (fun h ↦ hx (Or.inr h)) (fun h ↦ hy (Or.inr h)) k)
  have hV_grad_lp : lpQuasiNorm p μ (fun x ↦ (C_grad : ℝ≥0∞) * M_g x) ≤
      ((C_grad * c8 ^ (1 / p) : ℝ≥0) : ℝ≥0∞) * lpQuasiNorm p μ g := by
    rw [lpQuasiNorm_const_mul hp (ENNReal.coe_ne_top (r := C_grad)) M_g, ENNReal.coe_mul, mul_assoc]
    exact mul_le_mul_right hMg_lp _
  have hV_lp_abs : lpQuasiNorm p μ (fun x ↦ ((V x : ℝ≥0∞) : EReal).abs) = lpQuasiNorm p μ V := by
    congr 1; ext x; rcases eq_or_ne (V x) ⊤ with htop | hne
    · simp [htop]
    · rw [← ENNReal.ofReal_toReal hne, EReal.coe_ennreal_ofReal, max_eq_left ENNReal.toReal_nonneg,
        EReal.abs_def, abs_of_nonneg ENNReal.toReal_nonneg]
  have hV_mem : MemHajlasz s p μ (fun x ↦ (V x : EReal)) :=
    ⟨⟨hV_L0, _, hV_grad, hV_grad_lp.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hg_lp)⟩,
      by rw [hV_lp_abs]; exact hV_lp.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hw_lp)⟩
  refine ⟨V, hV_open, hV_ge, hV_mem, ?_⟩
  rw [hajlaszNorm_def, hV_lp_abs]
  calc lpQuasiNorm p μ V + hajlaszDotSeminorm s p μ (fun x ↦ (V x : EReal))
      ≤ lpQuasiNorm p μ V + lpQuasiNorm p μ (fun x ↦ (C_grad : ℝ≥0∞) * M_g x) :=
        add_le_add le_rfl (hajlaszDotSeminorm_le hV_grad)
    _ ≤ (C_tot : ℝ≥0∞) * lpQuasiNorm p μ (fun x ↦ (w x).abs) +
          (C_tot : ℝ≥0∞) * lpQuasiNorm p μ g :=
        add_le_add (hV_lp.trans (by gcongr; exact le_max_left _ _))
          (hV_grad_lp.trans (by gcongr; exact le_max_right _ _))
    _ = (C_tot : ℝ≥0∞) * (lpQuasiNorm p μ (fun x ↦ (w x).abs) + lpQuasiNorm p μ g) := by
        rw [← mul_add]

private lemma medianMaximal_smooth_dominated [OpensMeasurableSpace X] {c_μ c_R κ : ℝ}
    {μ : Measure X} (hstand : IsStandingMetricMeasure c_μ c_R κ μ) {s p : ℝ} (hs0 : 0 < s)
    (hs1 : s ≤ 1) (hp : 0 < p) :
    ∃ C : ℝ≥0∞, 0 < C ∧ C ≠ ⊤ ∧
      ∀ {w : X → EReal} {g : X → ℝ≥0∞},
        lpQuasiNorm p μ (fun x ↦ (w x).abs) < ⊤ →
        IsSGradient s μ w g → lpQuasiNorm p μ g < ⊤ →
        ∃ V : X → ℝ≥0∞,
          (∀ t : ℝ≥0∞, IsOpen {x | t < V x}) ∧
          (∀ x, medianMaximal μ w x ≤ V x) ∧
          MemHajlasz s p μ (fun x ↦ (V x : EReal)) ∧
          hajlaszNorm s p μ (fun x ↦ (V x : EReal)) ≤
            C * (lpQuasiNorm p μ (fun x ↦ (w x).abs) + lpQuasiNorm p μ g) := by
  have hc_pos : 0 < c_μ := zero_lt_one.trans_le hstand.one_le_c_μ
  let θ : ℝ := min (1 / 2) (1 / (2 * c_μ ^ 3))
  have hθ0 : 0 < θ := lt_min (by norm_num) (by positivity)
  obtain ⟨Γ, hfin3, hΓ_cov, hcard⟩ := exists_dyadic_separated_nets hstand
  obtain ⟨C_grad, -, hseq⟩ := smoothMedianSeq_sub_le hstand hs0 hs1 hp hθ0 (min_le_left _ _)
  let c8 : ℝ≥0 := Real.toNNReal (8 * (c_μ ^ 2) ^ 3)
  let C_tot : ℝ≥0 :=
    max (smoothMedianConst c_μ θ p * c8 ^ (1 / p)) (C_grad * c8 ^ (1 / p))
  have hc8_pos : 0 < c8 ^ (1 / p) := NNReal.rpow_pos (Real.toNNReal_pos.mpr (by positivity))
  have hC_pos : 0 < C_tot :=
    (mul_pos (smoothMedianConst_pos hc_pos hθ0) hc8_pos).trans_le (le_max_left _ _)
  refine ⟨C_tot, ENNReal.coe_pos.mpr hC_pos, ENNReal.coe_ne_top,
    fun {w} {g} hw_lp hg_grad hg_lp ↦ medianMaximal_smooth_dominated_of_net hstand hs0 hp hθ0
      le_rfl hΓ_cov hcard (fun {w' g'} hg' {x y} hx hy k ↦ hseq hΓ_cov hcard hg' hx hy k)
      hw_lp hg_grad hg_lp⟩

/-- **Capacitary weak-type maximal inequality** for the centered ball-median maximal operator
`M_m`: for `w ∈ M^{s,p}(X)` (`0 < s ≤ 1`, `0 < p < ∞`) and `0 < t < ∞`,
`Cap_{M^{s,p}}({x | t < M_m w(x)}) ≤ C * (‖w‖_{M^{s,p}} / t)^p`. -/
theorem hajlaszCapacity_median_maximal_le [OpensMeasurableSpace X] {c_μ c_R κ : ℝ}
    {μ : Measure X} (hstand : IsStandingMetricMeasure c_μ c_R κ μ) {s p : ℝ} (hs0 : 0 < s)
    (hs1 : s ≤ 1) (hp : 0 < p) :
    ∃ C > (0 : ℝ≥0∞), C ≠ ⊤ ∧
      ∀ {w : X → EReal}, MemHajlasz s p μ w →
        ∀ {t : ℝ≥0∞}, 0 < t → t ≠ ⊤ →
          hajlaszCapacity s p μ {x | t < medianMaximal μ w x} ≤
            C * (hajlaszNorm s p μ w / t) ^ p := by
  obtain ⟨C₀, hC₀_pos, hC₀_top, hdom⟩ := medianMaximal_smooth_dominated hstand hs0 hs1 hp
  refine ⟨C₀ ^ p, ENNReal.rpow_pos hC₀_pos hC₀_top,
    ENNReal.rpow_ne_top_of_nonneg hp.le hC₀_top, fun {w} hw {t} ht0 htop ↦ ?_⟩
  have h_forall : ∀ ε : ℝ, 0 < ε →
      hajlaszCapacity s p μ {x | t < medianMaximal μ w x} ≤
        C₀ ^ p * ((hajlaszNorm s p μ w + ENNReal.ofReal ε) / t) ^ p := by
    intro ε hε
    have hnorm_lt := memHajlasz_iff_hajlaszNorm_lt_top.mp hw
    have hdot_top : hajlaszDotSeminorm s p μ w ≠ ⊤ :=
      (lt_of_le_of_lt (by rw [hajlaszNorm_def]; exact le_add_self) hnorm_lt).ne
    have hdot_lt : hajlaszDotSeminorm s p μ w < hajlaszDotSeminorm s p μ w + ENNReal.ofReal ε :=
      ENNReal.lt_add_right hdot_top (ENNReal.ofReal_pos.mpr hε).ne'
    rw [hajlaszDotSeminorm_def, sInf_lt_iff] at hdot_lt
    obtain ⟨_, ⟨g, hg_grad, rfl⟩, hg_lt⟩ := hdot_lt
    have hg_top : lpQuasiNorm p μ g < ⊤ :=
      hg_lt.trans (ENNReal.add_lt_top.mpr ⟨hdot_top.lt_top, ENNReal.ofReal_lt_top⟩)
    obtain ⟨V, hV_open, hV_ge, hV_mem, hV_norm⟩ := hdom hw.2 hg_grad hg_top
    let c_t : ℝ := t.toReal⁻¹
    have hc_t_pos : 0 < c_t := inv_pos.mpr (ENNReal.toReal_pos ht0.ne' htop)
    let u_cap : X → EReal := fun x ↦ (c_t : EReal) * (V x : EReal)
    have h1_open : ∀ x ∈ {x | t < V x}, (1 : EReal) ≤ u_cap x := fun x hx ↦ by
      have hct_eq : ENNReal.ofReal c_t = t⁻¹ := by
        dsimp only [c_t]; rw [ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos ht0.ne' htop),
          ENNReal.ofReal_toReal htop]
      rcases eq_or_ne (V x) ⊤ with hVtop | hVne
      · dsimp only [u_cap]
        rw [hVtop, EReal.coe_ennreal_top, EReal.mul_top_of_pos (EReal.coe_pos.mpr hc_t_pos)]
        exact le_top
      · have h1 : ENNReal.ofReal 1 ≤ ENNReal.ofReal (c_t * (V x).toReal) := by
          rw [ENNReal.ofReal_one, ENNReal.ofReal_mul hc_t_pos.le, hct_eq,
            ENNReal.ofReal_toReal hVne, ← ENNReal.inv_mul_cancel ht0.ne' htop]
          exact mul_le_mul_right hx.le _
        dsimp only [u_cap]
        conv_lhs => rw [show (1 : EReal) = ((1 : ℝ) : EReal) by rfl]
        conv_rhs => rw [← ENNReal.ofReal_toReal hVne, EReal.coe_ennreal_ofReal,
          max_eq_left ENNReal.toReal_nonneg, ← EReal.coe_mul]
        exact EReal.coe_le_coe_iff.mpr ((ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h1)
    have hcap_le := hajlaszCapacity_le (E := {x | t < medianMaximal μ w x}) (U := {x | t < V x})
      (hV_mem.const_mul hp c_t) (hV_open t) (fun x hx ↦ hx.trans_le (hV_ge x)) h1_open
    have hunorm :
        hajlaszNorm s p μ u_cap ≤ C₀ * ((hajlaszNorm s p μ w + ENNReal.ofReal ε) / t) := by
      rw [show u_cap = fun x ↦ (c_t : EReal) * (V x : EReal) from rfl,
        hajlaszNorm_const_mul hp, abs_of_pos hc_t_pos,
        show ENNReal.ofReal c_t = t⁻¹ by
          dsimp only [c_t]; rw [ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos ht0.ne' htop),
            ENNReal.ofReal_toReal htop]]
      calc t⁻¹ * hajlaszNorm s p μ (fun x ↦ (V x : EReal))
          ≤ t⁻¹ * (C₀ * (lpQuasiNorm p μ (fun x ↦ (w x).abs) + lpQuasiNorm p μ g)) :=
            mul_le_mul_right hV_norm _
        _ ≤ t⁻¹ * (C₀ * (lpQuasiNorm p μ (fun x ↦ (w x).abs) +
              (hajlaszDotSeminorm s p μ w + ENNReal.ofReal ε))) :=
            mul_le_mul_right (mul_le_mul_right (add_le_add le_rfl hg_lt.le) _) _
        _ = C₀ * ((hajlaszNorm s p μ w + ENNReal.ofReal ε) / t) := by
            rw [hajlaszNorm_def, add_assoc, ENNReal.div_eq_inv_mul]; ring
    exact hcap_le.trans ((ENNReal.rpow_le_rpow hunorm hp.le).trans_eq
      (ENNReal.mul_rpow_of_nonneg _ _ hp.le))
  have htend : Tendsto (fun ε : ℝ ↦ C₀ ^ p * ((hajlaszNorm s p μ w + ENNReal.ofReal ε) / t) ^ p)
      (𝓝[>] (0 : ℝ)) (𝓝 (C₀ ^ p * (hajlaszNorm s p μ w / t) ^ p)) := by
    have hadd : Tendsto (fun ε : ℝ ↦ (hajlaszNorm s p μ w + ENNReal.ofReal ε) / t)
        (𝓝[>] (0 : ℝ)) (𝓝 (hajlaszNorm s p μ w / t)) := by
      have h1 : Tendsto (fun ε : ℝ ↦ hajlaszNorm s p μ w + ENNReal.ofReal ε)
          (𝓝[>] (0 : ℝ)) (𝓝 (hajlaszNorm s p μ w + 0)) :=
        tendsto_const_nhds.add ((ENNReal.continuous_ofReal.continuousAt.tendsto.mono_left
          nhdsWithin_le_nhds).trans_eq (by simp))
      simpa only [add_zero, ENNReal.div_eq_inv_mul] using
        ENNReal.Tendsto.const_mul h1 (Or.inr (ENNReal.inv_ne_top.mpr ht0.ne'))
    exact ENNReal.Tendsto.const_mul
      ((ENNReal.continuous_rpow_const (y := p)).continuousAt.tendsto.comp hadd)
      (Or.inr (ENNReal.rpow_ne_top_of_nonneg hp.le hC₀_top))
  exact ge_of_tendsto htend (eventually_nhdsWithin_of_forall fun ε hε ↦ h_forall ε hε)

end CapacitaryMaximal

end

end Papers.arxiv_2506_05037
