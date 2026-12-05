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

public import Papers.arxiv_2509_26547.Carleson
public import Papers.arxiv_2509_26547.MainLemmaOne
public import Papers.arxiv_2509_26547.MainLemmaTwo

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Def
import TauCeti.MeasureTheory.Measure.Dirac

/-!
# Theorem 1: BAUPP and $L^2$-Bounded Riesz Transform Imply BWGL (`arXiv:2509.26547`)

Complete formalization of Theorem 1 (`\label{teo1}`, lines 341–456) of Xavier Tolsa's paper
*Riesz transforms and the BAUPP and BWGL criteria for uniform rectifiability* (`arXiv:2509.26547`):
any $n$-Ahlfors–David regular measure $\mu$ on $\mathbb{R}^{n+1}$ satisfying $\mathrm{BAUPP}$
whose $n$-dimensional Riesz transform is $L^2(\mu)$-bounded satisfies $\mathrm{BWGL}$.

## Main declarations

* `Papers.«arxiv-2509.26547».theorem1_dim_zero`: zero-dimensional case $n = 0$ on $\mathbb{R}^1$
  via finite atom counting in $0$-ADR balls.
* `Papers.«arxiv-2509.26547».theorem1_dim_succ`: positive-dimension case $n \ge 1$ combining
  `hasBAUPP_implies_ancestorBad_carleson`, `lemmaAux_carleson`, and
  `dyadicBWGLCarleson_implies_hasBWGL`.
* `Papers.«arxiv-2509.26547».theorem1_with` and `Papers.«arxiv-2509.26547».theorem1`: main
  Theorem 1 (`\label{teo1}`) in all dimensions $n \ge 0$.
* `Papers.«arxiv-2509.26547».theorem1_set` and
  `Papers.«arxiv-2509.26547».bwgl_iff_baupp_of_riesz`: Hausdorff-measure set form and the
  equivalence $\mathrm{BWGL} \iff \mathrm{BAUPP}$ under $L^2$-boundedness of the Riesz transform.
* `Papers.«arxiv-2509.26547».hasBWGL_dirac_zero`,
  `Papers.«arxiv-2509.26547».hasBAUPP_parallelHyperplanePair`, and
  `Papers.«arxiv-2509.26547».hasBWGL_parallelHyperplanePair`: baseline non-vacuity and
  conditional `parallelHyperplanePair` instantiation (see `ErrataWitnesses.lean` and
  `HyperplaneWitness.lean` for unconditional positive-diameter and positive-dimension witnesses).

## Source correspondence

* `BAUP-BWGL.tex` (`arXiv:2509.26547`, Section 1 Theorem `teo1`,
  lines 341–344, and Section 2 proof, lines 356–456).

## Formalization notes

See `README.md#formalization-notes` for documented source discrepancies (including the
omitted $C(\varepsilon)$ factor in Section 1 and single-plane $b\beta_\infty(Q)$ in Section 2).
-/

public section

open Set Filter Metric MeasureTheory Measure
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2509_26547

/-! ### 1. Monotonicity and Zero-Dimensional Case ($n = 0$) -/

section DimZero

private lemma isBWGLAt_mono {m n : ℕ} {E : Set (EuclideanSpace ℝ (Fin m))}
    {x : EuclideanSpace ℝ (Fin m)} {r ε₁ ε₂ : ℝ}
    (h : IsBWGLAt n E x r ε₁) (hε : ε₁ ≤ ε₂) :
    IsBWGLAt n E x r ε₂ := by
  rcases h with ⟨L, hL_ne, hL_dim, hL_hit, hL_err⟩
  exact ⟨L, hL_ne, hL_dim, hL_hit, hL_err.trans hε⟩

private lemma lintegral_inv_Ioo_le_log {a b M : ℝ} (ha : 0 < a) (hab : a ≤ b) (hM : b / a ≤ M) :
    ∫⁻ t in Set.Ioo a b, ENNReal.ofReal t⁻¹ ∂volume ≤ ENNReal.ofReal (Real.log M) := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hint_on : IntegrableOn (fun t : ℝ ↦ t⁻¹) (Set.Ioc a b) volume :=
    (ContinuousOn.intervalIntegrable_of_Icc hab fun t ht ↦
      (continuousAt_inv₀ (lt_of_lt_of_le ha ht.1).ne').continuousWithinAt).1
  have hnonneg : 0 ≤ᶠ[ae (volume.restrict (Set.Ioc a b))] fun t : ℝ ↦ t⁻¹ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact inv_nonneg.mpr (ha.trans ht.1).le
  refine (lintegral_mono_set Set.Ioo_subset_Ioc_self).trans ?_
  rw [← ofReal_integral_eq_lintegral_ofReal hint_on hnonneg,
    ← intervalIntegral.integral_of_le hab, integral_inv_of_pos ha hb]
  exact ENNReal.ofReal_le_ofReal (Real.log_le_log (div_pos hb ha) hM)

private lemma measure_singleton_ge_of_adr_zero {C : ℝ} {μ : Measure (Euc 0)}
    (hμ : IsADRegularMeasureWith 0 C μ) (hdiam : 0 < Metric.ediam μ.support)
    {y : Euc 0} (hy : y ∈ μ.support) :
    ENNReal.ofReal C⁻¹ ≤ μ {y} := by
  have : IsLocallyFiniteMeasure μ := isLocallyFiniteMeasure_of_adr hμ
  obtain ⟨s₀, hs₀_pos, hs₀_diam⟩ :
      ∃ s₀ : ℝ, 0 < s₀ ∧ ENNReal.ofReal s₀ ≤ Metric.ediam μ.support := by
    by_cases htop : Metric.ediam μ.support = ⊤
    · exact ⟨1, zero_lt_one, htop ▸ le_top⟩
    · refine ⟨ENNReal.toReal (Metric.ediam μ.support),
        ENNReal.toReal_pos hdiam.ne' htop, ?_⟩
      rw [ENNReal.ofReal_toReal htop]
  let B : ℕ → Set (Euc 0) := fun k ↦ Metric.ball y (s₀ / ((k : ℝ) + 1))
  have hB_anti : Antitone B := fun i j hij ↦ Metric.ball_subset_ball
    (div_le_div_of_nonneg_left hs₀_pos.le (by positivity)
      (by exact_mod_cast Nat.add_le_add_right hij 1))
  have hB_inter : (⋂ k : ℕ, B k) = {y} := by
    ext z
    simp only [mem_iInter, mem_singleton_iff, B, Metric.mem_ball]
    refine ⟨fun hz ↦ ?_, fun hzy k ↦ by rw [hzy, dist_self]; positivity⟩
    by_contra hne
    have hdist_pos : 0 < dist z y := dist_pos.mpr hne
    obtain ⟨k, hk⟩ := exists_nat_gt (s₀ / dist z y)
    have hlt := hz k
    rw [lt_div_iff₀ (by positivity)] at hlt
    have hmul := (div_lt_iff₀ hdist_pos).mp hk
    linarith
  have hlim : Tendsto (fun k ↦ μ (B k)) atTop (nhds (μ {y})) := by
    rw [← hB_inter]
    exact tendsto_measure_iInter_atTop (fun _ ↦ measurableSet_ball.nullMeasurableSet)
      hB_anti ⟨0, Metric.isBounded_ball.measure_lt_top.ne⟩
  refine ge_of_tendsto' hlim fun k ↦ ?_
  have hrk_pos : 0 < s₀ / ((k : ℝ) + 1) := by positivity
  have hrk_diam : ENNReal.ofReal (s₀ / ((k : ℝ) + 1)) ≤ Metric.ediam μ.support :=
    (ENNReal.ofReal_le_ofReal
      (div_le_self hs₀_pos.le (by linarith [Nat.cast_nonneg (α := ℝ) k]))).trans hs₀_diam
  simpa using hμ.lower_bound hy hrk_pos hrk_diam

private lemma support_inter_ball_finite_of_adr_zero {C : ℝ} {μ : Measure (Euc 0)}
    (hμ : IsADRegularMeasureWith 0 C μ) (hdiam : 0 < Metric.ediam μ.support)
    {x₀ : Euc 0} {r : ℝ} (hr : 0 < r) :
    ∃ F : Finset (Euc 0),
      (↑F : Set (Euc 0)) = μ.support ∩ Metric.ball x₀ (2 * r) ∧
      F.card ≤ Nat.floor (8 * C ^ 2) := by
  have hC := hμ.pos_constant
  have hgrow := hμ.hasBallUpperGrowth hdiam
  have hcard_le : ∀ F : Finset (Euc 0),
      (↑F : Set (Euc 0)) ⊆ μ.support ∩ Metric.ball x₀ (2 * r) →
      F.card ≤ Nat.floor (8 * C ^ 2) := by
    intro F hF_sub
    have hsum_le : ∑ y ∈ F, ENNReal.ofReal C⁻¹ ≤ ENNReal.ofReal (8 * C) := by
      calc ∑ y ∈ F, ENNReal.ofReal C⁻¹
          ≤ ∑ y ∈ F, μ {y} :=
            Finset.sum_le_sum fun y hy ↦
              measure_singleton_ge_of_adr_zero hμ hdiam (hF_sub (Finset.mem_coe.mpr hy)).1
        _ = μ (↑F : Set (Euc 0)) := by
            have hU : (↑F : Set (Euc 0)) = ⋃ y ∈ F, ({y} : Set (Euc 0)) := by
              ext z; simp
            rw [hU, measure_biUnion_finset (fun a _ b _ hab ↦ Set.disjoint_singleton.mpr hab)
              (fun _ _ ↦ measurableSet_singleton _)]
        _ ≤ μ (Metric.ball x₀ (2 * r)) := measure_mono (hF_sub.trans Set.inter_subset_right)
        _ ≤ ENNReal.ofReal ((8 : ℝ) ^ 1 * C * (2 * r) ^ 0) :=
            hgrow.measure_ball_le x₀ (by positivity)
        _ = ENNReal.ofReal (8 * C) := by norm_num
    rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at hsum_le
    have hreal : (F.card : ℝ) * C⁻¹ ≤ 8 * C :=
      (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hsum_le
    rw [← div_eq_mul_inv, div_le_iff₀ hC] at hreal
    exact Nat.le_floor (by nlinarith)
  have hfin : (μ.support ∩ Metric.ball x₀ (2 * r)).Finite := by
    by_contra hinf
    obtain ⟨F, hF_sub, hF_card⟩ :=
      Set.Infinite.exists_subset_card_eq hinf (Nat.floor (8 * C ^ 2) + 1)
    have := hcard_le F hF_sub
    omega
  exact ⟨hfin.toFinset, hfin.coe_toFinset, hcard_le hfin.toFinset (by rw [hfin.coe_toFinset])⟩

/-- Zero-dimensional case ($n = 0$) of Theorem 1 (`\label{teo1}`): every $0$-ADR measure on
$\mathbb{R}^1$ automatically satisfies `HasBWGL 0 μ`. -/
theorem theorem1_dim_zero {C : ℝ} {μ : Measure (Euc 0)}
    (hμ : IsADRegularMeasureWith 0 C μ) :
    HasBWGL 0 μ := by
  classical
  have hC := hμ.pos_constant
  rw [hasBWGL_iff]
  intro ε hε
  let ε' : ℝ := min ε (1 / 2)
  have hε'_pos : 0 < ε' := lt_min hε (by norm_num)
  have hε'_le_one : ε' ≤ 1 := (min_le_right _ _).trans (by norm_num)
  let N_max : ℕ := Nat.floor (8 * C ^ 2)
  refine ⟨(N_max : ℝ) * Real.log (1 / ε'),
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (one_le_one_div hε'_pos hε'_le_one)), ?_⟩
  intro x₀ hx₀ r hr hr_diam
  have hdiam : 0 < Metric.ediam μ.support :=
    lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hr) hr_diam
  obtain ⟨F, hF_eq, hF_card⟩ := support_inter_ball_finite_of_adr_zero hμ hdiam (x₀ := x₀) hr
  have hinner : ∀ x ∈ μ.support ∩ Metric.ball x₀ r,
      ∫⁻ t in Set.Ioo (0 : ℝ) r,
        (@ite ℝ≥0∞ (IsBWGLAt 0 μ.support x t ε) (Classical.propDecidable _) 0 1) *
          ENNReal.ofReal t⁻¹ ∂volume ≤
      ENNReal.ofReal ((N_max : ℝ) * Real.log (1 / ε')) := by
    intro x hx
    let L₀ : AffineSubspace ℝ (Euc 0) := AffineSubspace.mk' x ⊥
    have hL₀_coe : (L₀ : Set (Euc 0)) = {x} := by
      ext y; simp [L₀, AffineSubspace.mem_mk', sub_eq_zero]
    have hbad_cov : {t ∈ Set.Ioo (0 : ℝ) r | ¬ IsBWGLAt 0 μ.support x t ε} ⊆
        ⋃ y ∈ F.erase x, Set.Ioo (dist y x) (dist y x / ε') := by
      intro t ⟨ht_Ioo, hnot_bwgl⟩
      have hnot_bwgl' : ¬ IsBWGLAt 0 μ.support x t ε' :=
        fun h' ↦ hnot_bwgl (isBWGLAt_mono h' (min_le_left _ _))
      have ht_pos : 0 < t := ht_Ioo.1
      have hL₀_dim : ∀ L ∈ ({L₀} : Set (AffineSubspace ℝ (Euc 0))),
          (L : Set (Euc 0)).Nonempty ∧ Module.finrank ℝ L.direction = 0 := by
        intro L hL
        rw [Set.mem_singleton_iff.mp hL]
        exact ⟨⟨x, AffineSubspace.self_mem_mk' x ⊥⟩, by simp [L₀]⟩
      have hL₀_hit : (planeFamilyUnion ({L₀} : Set (AffineSubspace ℝ (Euc 0))) ∩
          Metric.ball x t).Nonempty := by
        rw [planeFamilyUnion_singleton, hL₀_coe]
        exact ⟨x, Set.mem_singleton x, Metric.mem_ball_self ht_pos⟩
      have herr_gt : ε' < bilateralApproxError μ.support x t
          (planeFamilyUnion ({L₀} : Set (AffineSubspace ℝ (Euc 0)))) := by
        by_contra hle
        push Not at hle
        exact hnot_bwgl' ⟨L₀, Set.singleton_nonempty L₀, hL₀_dim, hL₀_hit, hle⟩
      rw [planeFamilyUnion_singleton, hL₀_coe, bilateralApproxError_def] at herr_gt
      have hsup2_zero : (⨆ z ∈ ({x} : Set (Euc 0)) ∩ Metric.ball x t,
          Metric.infDist z μ.support / t) = 0 := by
        refine le_antisymm (Real.iSup_le (fun z ↦ Real.iSup_le (fun hz ↦ ?_) le_rfl) le_rfl)
          (Real.iSup_nonneg fun _ ↦ Real.iSup_nonneg fun _ ↦
            div_nonneg Metric.infDist_nonneg ht_pos.le)
        rw [Set.mem_singleton_iff.mp hz.1, Metric.infDist_zero_of_mem hx.1, zero_div]
      rw [hsup2_zero, add_zero] at herr_gt
      have hex_y : ∃ y ∈ μ.support ∩ Metric.ball x t, ε' < dist y x / t := by
        by_contra hall
        push Not at hall
        have hle1 : (⨆ y ∈ μ.support ∩ Metric.ball x t,
            Metric.infDist y ({x} : Set (Euc 0)) / t) ≤ ε' :=
          Real.iSup_le (fun y ↦ Real.iSup_le (fun hy ↦ by
            rw [Metric.infDist_singleton]; exact hall y hy) hε'_pos.le) hε'_pos.le
        linarith
      obtain ⟨y, hy_mem, hy_gt⟩ := hex_y
      have hyx_lt : dist y x < t := Metric.mem_ball.mp hy_mem.2
      have hyx_gt : ε' * t < dist y x := (lt_div_iff₀ ht_pos).mp hy_gt
      have hy_ne : y ≠ x := fun hxy ↦ by
        rw [hxy, dist_self] at hyx_gt; linarith [mul_pos hε'_pos ht_pos]
      have hy_in_F : y ∈ F := by
        rw [← Finset.mem_coe, hF_eq]
        refine ⟨hy_mem.1, Metric.mem_ball.mpr ?_⟩
        have hx₀ := Metric.mem_ball.mp hx.2
        linarith [dist_triangle y x x₀, ht_Ioo.2]
      refine Set.mem_iUnion₂.mpr ⟨y, Finset.mem_erase.mpr ⟨hy_ne, hy_in_F⟩, hyx_lt, ?_⟩
      rwa [lt_div_iff₀ hε'_pos, mul_comm]
    have hrew : ∀ t,
        (@ite ℝ≥0∞ (IsBWGLAt 0 μ.support x t ε) (Classical.propDecidable _) 0 1) *
          ENNReal.ofReal t⁻¹ =
        {t | ¬ IsBWGLAt 0 μ.support x t ε}.indicator (fun t ↦ ENNReal.ofReal t⁻¹) t :=
      fun t ↦ by
      by_cases h : IsBWGLAt 0 μ.support x t ε
      · simp only [h, ↓reduceIte, zero_mul, Set.indicator_apply, Set.mem_ofPred_eq,
          not_true_eq_false]
      · simp only [h, ↓reduceIte, one_mul, Set.indicator_apply, Set.mem_ofPred_eq,
          not_false_eq_true]
    have hpt_bad : ∀ t ∈ Set.Ioo (0 : ℝ) r,
        (@ite ℝ≥0∞ (IsBWGLAt 0 μ.support x t ε) (Classical.propDecidable _) 0 1) *
          ENNReal.ofReal t⁻¹ ≤
        (⋃ y ∈ F.erase x, Set.Ioo (dist y x) (dist y x / ε')).indicator
          (fun t ↦ ENNReal.ofReal t⁻¹) t := by
      intro t ht
      rw [hrew t]
      by_cases h : IsBWGLAt 0 μ.support x t ε
      · simp only [Set.indicator_apply, Set.mem_ofPred_eq, h, not_true_eq_false, ↓reduceIte]
        exact zero_le
      · rw [Set.indicator_of_mem (show t ∈ {t | ¬ IsBWGLAt 0 μ.support x t ε} from h),
          Set.indicator_of_mem (hbad_cov ⟨ht, h⟩)]
    refine (setLIntegral_mono' measurableSet_Ioo hpt_bad).trans
      ((lintegral_mono' Measure.restrict_le_self le_rfl).trans ?_)
    have hbiU : (⋃ y ∈ F.erase x, Set.Ioo (dist y x) (dist y x / ε')) =
        ⋃ y : ↑(F.erase x), Set.Ioo (dist y.1 x) (dist y.1 x / ε') := by
      ext t; simp
    rw [lintegral_indicator (Finset.measurableSet_biUnion _ fun _ _ ↦ measurableSet_Ioo), hbiU]
    refine (lintegral_iUnion_le (fun y : ↑(F.erase x) ↦
        Set.Ioo (dist y.1 x) (dist y.1 x / ε')) _).trans ?_
    rw [tsum_fintype, Finset.sum_coe_sort (F.erase x)
      (fun y ↦ ∫⁻ t in Set.Ioo (dist y x) (dist y x / ε'), ENNReal.ofReal t⁻¹ ∂volume)]
    have hterm : ∀ y ∈ F.erase x,
        ∫⁻ t in Set.Ioo (dist y x) (dist y x / ε'), ENNReal.ofReal t⁻¹ ∂volume ≤
          ENNReal.ofReal (Real.log (1 / ε')) := fun y hy ↦ by
      have hdy_pos : 0 < dist y x := dist_pos.mpr (Finset.mem_erase.mp hy).1
      refine lintegral_inv_Ioo_le_log hdy_pos
        ((le_div_iff₀ hε'_pos).mpr (mul_le_of_le_one_right hdy_pos.le hε'_le_one)) ?_
      rw [div_right_comm, div_self hdy_pos.ne']
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hcard_er : ((F.erase x).card : ℝ) ≤ (N_max : ℝ) := by
      exact_mod_cast (Finset.card_erase_le.trans hF_card)
    exact mul_le_mul_of_nonneg_right hcard_er (Real.log_nonneg (one_le_one_div hε'_pos hε'_le_one))
  calc (∫⁻ x in μ.support ∩ Metric.ball x₀ r,
          ∫⁻ t in Set.Ioo (0 : ℝ) r,
            (@ite ℝ≥0∞ (IsBWGLAt 0 μ.support x t ε) (Classical.propDecidable _) 0 1) *
              ENNReal.ofReal t⁻¹ ∂volume ∂μ)
      ≤ ∫⁻ _ in μ.support ∩ Metric.ball x₀ r,
          ENNReal.ofReal ((N_max : ℝ) * Real.log (1 / ε')) ∂μ :=
        setLIntegral_mono' (hμ.isClosed_support.measurableSet.inter measurableSet_ball) hinner
    _ = ENNReal.ofReal ((N_max : ℝ) * Real.log (1 / ε')) * μ (μ.support ∩ Metric.ball x₀ r) := by
        rw [setLIntegral_const, mul_comm]
    _ ≤ ENNReal.ofReal ((N_max : ℝ) * Real.log (1 / ε')) * μ (Metric.ball x₀ r) := by
        gcongr; exact Set.inter_subset_right

end DimZero

/-! ### 2. Positive-Dimensional Case ($n \ge 1$) and Main Theorem 1 -/

section DimSuccAndMain

/-- Positive-dimensional case ($n \ge 1$) of Theorem 1 (`\label{teo1}`): any $n$-ADR measure $\mu$
on $\mathbb{R}^{n+1}$ with $\mathrm{BAUPP}$ and $L^2(\mu)$-bounded $n$-Riesz transform satisfies
`HasBWGL n μ`. -/
theorem theorem1_dim_succ {n : ℕ} {C C_R : ℝ} {μ : Measure (Euc n)}
    (hn : 1 ≤ n) (hμ : IsADRegularMeasureWith n C μ)
    (hbaupp : HasBAUPP n μ) (hRiesz : HasL2BoundedRieszTransformWith n C_R μ) :
    HasBWGL n μ := by
  classical
  have hC := hμ.pos_constant
  obtain ⟨D⟩ := exists_davidSemmesLattice hμ.isClosed_support
  refine dyadicBWGLCarleson_implies_hasBWGL hμ hn D fun δ hδ_pos ↦ ?_
  let δ' : ℝ := min δ 1
  have hδ'_pos : 0 < δ' := lt_min hδ_pos zero_lt_one
  have hδ'_le_one : δ' ≤ 1 := min_le_right _ _
  have hδ'_le_δ : δ' ≤ δ := min_le_left _ _
  let K : ℕ := bauppPlaneCountBound n C
  let N : ℕ := lemma1MinN n C
  have hN3 : 3 ≤ N := three_le_lemma1MinN n C
  let m : ℕ := (K + 1) * (N + 1)
  have hm_ge : (bauppPlaneCountBound n C + 1) * (N + 1) ≤ m := le_rfl
  let ε₀ : ℝ := min (δ' / (16384 * (K + 1 : ℝ) * (2 : ℝ) ^ (2 * m)))
    (lemma1MaxEps n C N / (64 * (K + 1 : ℝ) * (2 : ℝ) ^ m))
  have hlemma1MaxEps_pos : 0 < lemma1MaxEps n C N := lemma1MaxEps_pos n hC N
  have hε₀_pos : 0 < ε₀ := lt_min (by positivity) (by positivity)
  have hε₀_16384 :
      16384 * (bauppPlaneCountBound n C + 1 : ℝ) * (2 : ℝ) ^ (2 * m) * ε₀ ≤ δ' := by
    have hle : ε₀ ≤ δ' / (16384 * (K + 1 : ℝ) * (2 : ℝ) ^ (2 * m)) := min_le_left _ _
    calc 16384 * (bauppPlaneCountBound n C + 1 : ℝ) * (2 : ℝ) ^ (2 * m) * ε₀
        = 16384 * (K + 1 : ℝ) * (2 : ℝ) ^ (2 * m) * ε₀ := rfl
      _ ≤ 16384 * (K + 1 : ℝ) * (2 : ℝ) ^ (2 * m) *
            (δ' / (16384 * (K + 1 : ℝ) * (2 : ℝ) ^ (2 * m))) := by gcongr
      _ = δ' := mul_div_cancel₀ _ (by positivity)
  have hε₀_max : 64 * (bauppPlaneCountBound n C + 1 : ℝ) * (2 : ℝ) ^ m * ε₀ ≤
      lemma1MaxEps n C N := by
    have hle : ε₀ ≤ lemma1MaxEps n C N / (64 * (K + 1 : ℝ) * (2 : ℝ) ^ m) := min_le_right _ _
    calc 64 * (bauppPlaneCountBound n C + 1 : ℝ) * (2 : ℝ) ^ m * ε₀
        = 64 * (K + 1 : ℝ) * (2 : ℝ) ^ m * ε₀ := rfl
      _ ≤ 64 * (K + 1 : ℝ) * (2 : ℝ) ^ m *
            (lemma1MaxEps n C N / (64 * (K + 1 : ℝ) * (2 : ℝ) ^ m)) := by gcongr
      _ = lemma1MaxEps n C N := mul_div_cancel₀ _ (by positivity)
  obtain ⟨C_anc, _, hcar_anc⟩ :=
    hasBAUPP_implies_ancestorBad_carleson hμ D hbaupp m hε₀_pos
  obtain ⟨C_filt, _, hcar_filt_all⟩ :=
    lemmaAux_carleson (C := C) (C_R := C_R) (m := m) (N := N) (δ := δ') (ε₀ := ε₀)
      hn hC hN3 le_rfl hm_ge hδ'_pos hδ'_le_one hε₀_pos hε₀_max hε₀_16384
  have hcar_filt := hcar_filt_all hμ hRiesz D
  have hbad_sub : dyadicBadBWGL n μ D δ ⊆
      dyadicAncestorBadBAUPP n μ D m ε₀ ∪ dyadicFilteredBad n μ D m δ' ε₀ :=
    Set.Subset.trans
      (fun Q hQ ↦ mem_dyadicBadBWGL_iff.mpr
        (fun hbwgl ↦ (mem_dyadicBadBWGL_iff.mp hQ)
          (isDyadicBWGL_iff.mpr (isBWGLAt_mono (isDyadicBWGL_iff.mp hbwgl) hδ'_le_δ))))
      (dyadicBadBWGL_subset_ancestorBad_union_filteredBad n μ D m δ' ε₀)
  have hcar_union := (hcar_anc.union hcar_filt).mono hbad_sub le_rfl le_rfl
  refine ⟨C_anc + C_filt, 8 * (2 : ℝ) ^ m, (isCarlesonFamilyOn_iff.mp hcar_union).1, ?_,
    hcar_union⟩
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ one_le_two
  linarith

/-- **Main Theorem 1 (`BAUP-BWGL.tex`, Theorem `teo1`, quantitative form)**:
every $n$-Ahlfors–David regular measure $\mu$ on $\mathbb{R}^{n+1}$ satisfying $\mathrm{BAUPP}$
whose $n$-dimensional Riesz transform is $L^2(\mu)$-bounded satisfies $\mathrm{BWGL}$. -/
theorem theorem1_with {n : ℕ} {C C_R : ℝ} {μ : Measure (Euc n)}
    (hμ : IsADRegularMeasureWith n C μ)
    (hbaupp : HasBAUPP n μ) (hRiesz : HasL2BoundedRieszTransformWith n C_R μ) :
    HasBWGL n μ := by
  cases n with
  | zero => exact theorem1_dim_zero hμ
  | succ k => exact theorem1_dim_succ (Nat.succ_pos k) hμ hbaupp hRiesz

/-- **Main Theorem 1 (`BAUP-BWGL.tex`, Theorem `teo1`)**:
every $n$-Ahlfors–David regular measure $\mu$ on $\mathbb{R}^{n+1}$ satisfying $\mathrm{BAUPP}$
whose $n$-dimensional Riesz transform is $L^2(\mu)$-bounded satisfies $\mathrm{BWGL}$. -/
theorem theorem1 {n : ℕ} {μ : Measure (Euc n)}
    (hμ : IsADRegularMeasure n μ)
    (hbaupp : HasBAUPP n μ) (hRiesz : HasL2BoundedRieszTransform n μ) :
    HasBWGL n μ := by
  obtain ⟨C, hμC⟩ := isADRegularMeasure_iff.mp hμ
  obtain ⟨C_R, hRC⟩ := hasL2BoundedRieszTransform_iff.mp hRiesz
  exact theorem1_with hμC hbaupp hRC

/-- Hausdorff-measure set form of Theorem 1 (`\label{teo1}`): for any $n$-ADR subset
$E \subseteq \mathbb{R}^{n+1}$ with $\mathrm{BAUPP}$ and $L^2(\mathcal{H}^n|_E)$-bounded
$n$-Riesz transform, $\mathcal{H}^n|_E$ satisfies $\mathrm{BWGL}$. -/
theorem theorem1_set {n : ℕ} {E : Set (Euc n)}
    (hE : IsADRegularSet n E)
    (hbaupp : HasBAUPP n (μH[n].restrict E))
    (hRiesz : HasL2BoundedRieszTransform n (μH[n].restrict E)) :
    HasBWGL n (μH[n].restrict E) :=
  theorem1 hE.isADRegularMeasure hbaupp hRiesz

/-- Equivalence $\mathrm{BWGL} \iff \mathrm{BAUPP}$ for any $n$-ADR measure $\mu$ on
$\mathbb{R}^{n+1}$ with $L^2(\mu)$-bounded $n$-Riesz transform
(`\eqref{eqtriv}` + `\label{teo1}`). -/
theorem bwgl_iff_baupp_of_riesz {n : ℕ} {μ : Measure (Euc n)}
    (hμ : IsADRegularMeasure n μ) (hRiesz : HasL2BoundedRieszTransform n μ) :
    HasBWGL n μ ↔ HasBAUPP n μ :=
  ⟨bwgl_implies_baupp, fun hbaupp ↦ theorem1 hμ hbaupp hRiesz⟩

end DimSuccAndMain

/-! ### 3. Non-Vacuity Instantiations on Genuine ADR Measures -/

section NonVacuity

/-- Unconditional non-vacuity check in dimension $n = 0$: the Dirac measure $\delta_0$ on
$\mathbb{R}^1$ is $0$-ADR with $\mathrm{BAUPP}$ and $0$-Riesz transform norm $0$, and
`theorem1` yields `HasBWGL 0 (Measure.dirac 0)`. -/
theorem hasBWGL_dirac_zero :
    HasBWGL 0 (Measure.dirac (0 : Euc 0)) := by
  let μ : Measure (Euc 0) := Measure.dirac 0
  have hsupp : μ.support = {0} := by simp [μ, Measure.support_dirac]
  have hμ : IsADRegularMeasureWith 0 1 μ := by
    rw [isADRegularMeasureWith_iff]
    refine ⟨inferInstance, zero_lt_one, ?_, ?_, fun h ↦ by omega, ?_⟩
    · rw [hsupp]; exact Set.singleton_nonempty 0
    · rw [hsupp]; simp [μ]
    · intro x hx r hr _
      rw [hsupp, Set.mem_singleton_iff] at hx
      subst hx
      simp [μ, Metric.mem_ball, hr]
  have hbaupp : HasBAUPP 0 μ := by
    rw [hasBAUPP_iff]
    intro ε hε
    refine ⟨0, le_rfl, fun x₀ hx₀ r hr _ ↦ ?_⟩
    rw [hsupp, Set.mem_singleton_iff] at hx₀
    subst hx₀
    have hzero : ∀ x ∈ μ.support ∩ Metric.ball (0 : Euc 0) r,
        ∀ t ∈ Set.Ioo (0 : ℝ) r,
          (@ite ℝ≥0∞ (IsBAUPPAt 0 μ.support x t ε) (Classical.propDecidable _) 0 1) *
            ENNReal.ofReal t⁻¹ = 0 := by
      intro x hx t ht
      have hx0 : x = 0 := Set.mem_singleton_iff.mp (hsupp ▸ hx.1)
      subst hx0
      have hbat : IsBAUPPAt 0 μ.support 0 t ε := by
        have hmk : (AffineSubspace.mk' (0 : Euc 0) (⊥ : Submodule ℝ (Euc 0)) :
            Set (Euc 0)) = {0} := by
          ext y; simp [AffineSubspace.mem_mk']
        refine ⟨{AffineSubspace.mk' (0 : Euc 0) (⊥ : Submodule ℝ (Euc 0))},
          ?_, Set.singleton_nonempty _, ?_, ?_, ?_⟩
        · intro L₁ h₁ L₂ h₂
          rw [Set.mem_singleton_iff.mp h₁, Set.mem_singleton_iff.mp h₂]
        · intro L hL
          rw [Set.mem_singleton_iff.mp hL]
          exact ⟨⟨0, AffineSubspace.self_mem_mk' (0 : Euc 0) (⊥ : Submodule ℝ (Euc 0))⟩, by simp⟩
        · rw [planeFamilyUnion_singleton, hmk]
          exact ⟨0, Set.mem_singleton 0, Metric.mem_ball_self ht.1⟩
        · rw [planeFamilyUnion_singleton, hmk, bilateralApproxError_def]
          have h1 : (⨆ y ∈ μ.support ∩ Metric.ball (0 : Euc 0) t,
              Metric.infDist y ({0} : Set (Euc 0)) / t) = 0 := by
            refine le_antisymm (Real.iSup_le (fun y ↦ Real.iSup_le (fun hy ↦ ?_) le_rfl) le_rfl)
              (Real.iSup_nonneg fun _ ↦ Real.iSup_nonneg fun _ ↦
                div_nonneg Metric.infDist_nonneg ht.1.le)
            have hy0 : y = 0 := Set.mem_singleton_iff.mp (hsupp ▸ hy.1)
            subst hy0; simp
          have h2 : (⨆ z ∈ ({0} : Set (Euc 0)) ∩ Metric.ball (0 : Euc 0) t,
              Metric.infDist z μ.support / t) = 0 := by
            refine le_antisymm (Real.iSup_le (fun z ↦ Real.iSup_le (fun hz ↦ ?_) le_rfl) le_rfl)
              (Real.iSup_nonneg fun _ ↦ Real.iSup_nonneg fun _ ↦
                div_nonneg Metric.infDist_nonneg ht.1.le)
            rw [Set.mem_singleton_iff.mp hz.1, Metric.infDist_zero_of_mem hx.1, zero_div]
          rw [h1, h2, add_zero]; exact hε.le
      simp only [hbat, ↓reduceIte, zero_mul]
    have hint0 : ∀ x ∈ μ.support ∩ Metric.ball (0 : Euc 0) r,
        ∫⁻ t in Set.Ioo (0 : ℝ) r,
          (@ite ℝ≥0∞ (IsBAUPPAt 0 μ.support x t ε) (Classical.propDecidable _) 0 1) *
            ENNReal.ofReal t⁻¹ ∂volume = 0 := by
      intro x hx
      rw [setLIntegral_congr_fun measurableSet_Ioo (fun t ht ↦ hzero x hx t ht)]
      simp
    rw [setLIntegral_congr_fun
      (hμ.isClosed_support.measurableSet.inter measurableSet_ball) hint0]
    simp
  have hRiesz : HasL2BoundedRieszTransformWith 0 0 μ := by
    rw [hasL2BoundedRieszTransformWith_iff]
    refine ⟨le_rfl, fun ε hε f _ ↦ ?_⟩
    have hT0_at : truncatedRieszTransform 0 μ ε f 0 = 0 := by
      rw [truncatedRieszTransform_apply]
      have hnull : μ {y | ε < dist (0 : Euc 0) y} = 0 := by
        rw [Measure.dirac_apply' _ (measurableSet_dist_gt 0 ε),
          Set.indicator_of_notMem (by simp [hε.not_gt])]
      exact setIntegral_measure_zero _ hnull
    have hT_ae : truncatedRieszTransform 0 μ ε f =ᵐ[μ] (0 : Euc 0 → Euc 0) := by
      rw [EventuallyEq, ae_dirac_eq]
      exact hT0_at
    refine ⟨MemLp.zero.ae_eq hT_ae.symm, ?_⟩
    rw [eLpNorm_congr_ae hT_ae, eLpNorm_zero]
    exact zero_le
  exact theorem1 hμ.isADRegularMeasure hbaupp hRiesz.hasL2BoundedRieszTransform

/-- Unconditional positive-dimension non-vacuity check: the genuinely non-flat parallel
hyperplane pair $E = \{x \in \mathbb{R}^{n+1} : x_n \in \{0, 1\}\}$ satisfies `HasBAUPP`
for every $n \in \mathbb{N}$. -/
theorem hasBAUPP_parallelHyperplanePair (n : ℕ) :
    HasBAUPP n (μH[n].restrict (parallelHyperplanePair n)) := by
  classical
  let μ : Measure (Euc n) := μH[n].restrict (parallelHyperplanePair n)
  have hsupp : μ.support = parallelHyperplanePair n :=
    (isADRegularSetWith_parallelHyperplanePair n).support_restrict_hausdorffMeasure_eq
  let I : Set (AffineSubspace ℝ (Euc n)) :=
    {EuclideanSpace.hyperplane n 0, EuclideanSpace.hyperplane n 1}
  have hI_union : planeFamilyUnion I = parallelHyperplanePair n := by
    ext y
    simp only [I, mem_planeFamilyUnion_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
      mem_parallelHyperplanePair_iff]
    constructor
    · rintro ⟨L, rfl | rfl, hyL⟩
      · exact Or.inl (EuclideanSpace.mem_hyperplane_iff.mp hyL)
      · exact Or.inr (EuclideanSpace.mem_hyperplane_iff.mp hyL)
    · rintro (hy0 | hy1)
      · exact ⟨EuclideanSpace.hyperplane n 0, Or.inl rfl,
          EuclideanSpace.mem_hyperplane_iff.mpr hy0⟩
      · exact ⟨EuclideanSpace.hyperplane n 1, Or.inr rfl,
          EuclideanSpace.mem_hyperplane_iff.mpr hy1⟩
  rw [hasBAUPP_iff]
  intro ε hε
  refine ⟨0, le_rfl, fun x₀ hx₀ r hr _ ↦ ?_⟩
  have hzero : ∀ x ∈ μ.support ∩ Metric.ball x₀ r,
      ∀ t ∈ Set.Ioo (0 : ℝ) r,
        (@ite ℝ≥0∞ (IsBAUPPAt n μ.support x t ε) (Classical.propDecidable _) 0 1) *
          ENNReal.ofReal t⁻¹ = 0 := by
    intro x hx t ht
    have hxE : x ∈ parallelHyperplanePair n := hsupp ▸ hx.1
    have hbat : IsBAUPPAt n μ.support x t ε := by
      refine ⟨I, ?_, ⟨EuclideanSpace.hyperplane n 0, Set.mem_insert _ _⟩, ?_, ?_, ?_⟩
      · intro L₁ h₁ L₂ h₂
        rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;>
          exact EuclideanSpace.direction_hyperplane n _ _
      · intro L hL
        rcases hL with rfl | rfl
        · refine ⟨⟨(0 : Euc n).initCoords.snocCoords 0, ?_⟩,
            EuclideanSpace.finrank_direction_hyperplane n 0⟩
          exact EuclideanSpace.mem_hyperplane_iff.mpr (EuclideanSpace.snocCoords_last _ 0)
        · refine ⟨⟨(0 : Euc n).initCoords.snocCoords 1, ?_⟩,
            EuclideanSpace.finrank_direction_hyperplane n 1⟩
          exact EuclideanSpace.mem_hyperplane_iff.mpr (EuclideanSpace.snocCoords_last _ 1)
      · rw [hI_union]
        exact ⟨x, hxE, Metric.mem_ball_self ht.1⟩
      · rw [hI_union, hsupp, bilateralApproxError_def]
        have hself : (⨆ y ∈ parallelHyperplanePair n ∩ Metric.ball x t,
            Metric.infDist y (parallelHyperplanePair n) / t) = 0 := by
          refine le_antisymm
            (Real.iSup_le (fun y ↦ Real.iSup_le (fun hy ↦ ?_) le_rfl) le_rfl)
            (Real.iSup_nonneg fun _ ↦ Real.iSup_nonneg fun _ ↦
              div_nonneg Metric.infDist_nonneg ht.1.le)
          rw [Metric.infDist_zero_of_mem hy.1, zero_div]
        rw [hself, add_zero]
        exact hε.le
    simp only [hbat, ↓reduceIte, zero_mul]
  have hint0 : ∀ x ∈ μ.support ∩ Metric.ball x₀ r,
      ∫⁻ t in Set.Ioo (0 : ℝ) r,
        (@ite ℝ≥0∞ (IsBAUPPAt n μ.support x t ε) (Classical.propDecidable _) 0 1) *
          ENNReal.ofReal t⁻¹ ∂volume = 0 := fun x hx ↦ by
    rw [setLIntegral_congr_fun measurableSet_Ioo (fun t ht ↦ hzero x hx t ht)]
    simp
  have hsupp_meas : MeasurableSet (μ.support ∩ Metric.ball x₀ r) :=
    hsupp ▸ (isClosed_parallelHyperplanePair n).measurableSet.inter measurableSet_ball
  rw [setLIntegral_congr_fun hsupp_meas (fun x hx ↦ hint0 x hx)]
  simp

/-- Conditional instantiation of Theorem 1 on the genuinely non-flat parallel hyperplane pair
$E = \{x \in \mathbb{R}^{n+1} : x_n \in \{0, 1\}\}$ ($n \in \mathbb{N}$), assuming `hRiesz`. -/
theorem hasBWGL_parallelHyperplanePair {n : ℕ}
    (hRiesz : HasL2BoundedRieszTransform n (μH[n].restrict (parallelHyperplanePair n))) :
    HasBWGL n (μH[n].restrict (parallelHyperplanePair n)) :=
  theorem1_set (isADRegularSet_parallelHyperplanePair n)
    (hasBAUPP_parallelHyperplanePair n) hRiesz


end NonVacuity

end Papers.arxiv_2509_26547
