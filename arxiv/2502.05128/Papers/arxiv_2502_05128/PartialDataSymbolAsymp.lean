module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rahul Bhardwaj, "Tensor tomography for a
   set of generalized V-line transforms in $\mathbb{R}^2$", arXiv:2502.05128,
   https://arxiv.org/abs/2502.05128. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import Papers.arxiv_2502_05128.PartialDataMellinSymbols

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Analysis.Complex.ParameterSeries

/-!
# Mellin Identities, Analytic Continuation, and Asymptotics of `mellinSymbol`

This module extends `PartialDataMellinSymbols` with the Section 4 Mellin transform identities,
contour non-vanishing, meromorphic/analytic continuation `mellinSymbolExt`, and upper-half-plane
asymptotic expansion needed for the Rouché zero-density analysis of `arXiv:2502.05128` under
standard Lean axioms:

1. **Section 4 Mellin identities (`main.tex:439–440`)**: `mellin_pow_mul`, `mellin_rpow_mul`,
   and `mellin_integral_Ioi`.
2. **Vertical contour non-vanishing**: `exists_contour_mellinSymbol_ne_zero` finding
   $c \in (a, b)$ on which all three channel symbols avoid zeros for all $n \in \mathbb{Z}$.
3. **Analytic continuation `mellinSymbolExt`**: power-series continuation of the $(0, 1]$
   contribution via `phiComplex` and `phiTaylorCoeff`, giving `analyticOnNhd_mellinSymbolExt`,
   `analyticOnNhd_mellinSymbolExt_re_pos`, `mellinSymbolExt_eq_mellinSymbol`, and
   `mellinSymbolExt_conj`.
4. **Taylor tail bound**: `phiTaylorSeries_asymp` bounding the deviation of the Taylor series
   from $\varphi(1)/z$ on $\{z \in \mathbb{C} \mid \mathrm{Im}\, z > 0\}$.
-/

public section

open MeasureTheory Set Filter Real Complex
open scoped Topology Interval ContDiff

namespace Papers.arxiv_2502_05128

section MellinIdentities

/-- Multiplication by a complex power shifts the Mellin variable for continuous compactly
supported radial profiles: for `0 < R`, `u` continuous vanishing on `[R, ∞)`, and
`0 < (s + a).re`, `r ↦ (r : ℂ) ^ a * u r` is Mellin-convergent at `s` with Mellin transform
`mellin u (s + a)`. -/
theorem mellin_rpow_mul {R : ℝ} (hR : 0 < R) {u : ℝ → ℂ}
    (hu_cont : Continuous u) (hu_supp : ∀ r : ℝ, R ≤ r → u r = 0)
    {s a : ℂ} (hsa : 0 < (s + a).re) :
    MellinConvergent (fun r : ℝ ↦ (r : ℂ) ^ a * u r) s ∧
      mellin (fun r : ℝ ↦ (r : ℂ) ^ a * u r) s = mellin u (s + a) := by
  have hbigO_top : u =O[atTop] (fun r : ℝ ↦ r ^ (-((s + a).re + 1))) := by
    refine Asymptotics.IsBigO.of_bound 0 ?_
    filter_upwards [eventually_ge_atTop R] with r hr
    simp [hu_supp r hr]
  have hbigO_bot : u =O[𝓝[>] (0 : ℝ)] (fun r : ℝ ↦ r ^ (-(0 : ℝ))) := by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hu_cont.continuousOn
    refine Asymptotics.IsBigO.of_bound (max C 0) ?_
    filter_upwards [Ioo_mem_nhdsGT hR] with r hr
    rw [neg_zero, Real.rpow_zero, Real.norm_of_nonneg zero_le_one, mul_one]
    exact (hC r ⟨hr.1.le, hr.2.le⟩).trans (le_max_left _ _)
  have hconv_u : MellinConvergent u (s + a) :=
    mellinConvergent_of_isBigO_rpow (hu_cont.locallyIntegrable.locallyIntegrableOn _)
      hbigO_top (by linarith) hbigO_bot (by simpa using hsa)
  have hconv : MellinConvergent (fun r : ℝ ↦ (r : ℂ) ^ a * u r) s := by
    refine hconv_u.congr_fun (fun r hr ↦ ?_) measurableSet_Ioi
    have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hr)
    simp only [smul_eq_mul]
    rw [show s + a - 1 = (s - 1) + a by ring, Complex.cpow_add _ _ hr_ne, mul_assoc]
  refine ⟨hconv, ?_⟩
  have hsmul : (fun r : ℝ ↦ (r : ℂ) ^ a * u r) = fun r : ℝ ↦ (r : ℂ) ^ a • u r := by
    ext r; simp [smul_eq_mul]
  rw [hsmul, mellin_cpow_smul]

/-- Multiplication by a natural power `r ^ k` shifts the Mellin transform by `k` for continuous
radial profiles vanishing on `[R, ∞)` whenever `0 < s.re`. -/
theorem mellin_pow_mul {R : ℝ} (hR : 0 < R) {u : ℝ → ℂ}
    (hu_cont : Continuous u) (hu_supp : ∀ r : ℝ, R ≤ r → u r = 0)
    (k : ℕ) {s : ℂ} (hs : 0 < s.re) :
    MellinConvergent (fun r : ℝ ↦ (r : ℂ) ^ k * u r) s ∧
      mellin (fun r : ℝ ↦ (r : ℂ) ^ k * u r) s = mellin u (s + k) := by
  have hsa : 0 < (s + (k : ℂ)).re := by
    simp only [Complex.add_re, Complex.natCast_re]
    positivity
  have h := mellin_rpow_mul hR hu_cont hu_supp hsa
  have heq : (fun r : ℝ ↦ (r : ℂ) ^ k * u r) = fun r : ℝ ↦ (r : ℂ) ^ (k : ℂ) * u r := by
    ext r; rw [Complex.cpow_natCast]
  rwa [heq]

/-- Mellin transform of the tail integral `t ↦ ∫ r in Set.Ioi t, u r` for a continuous profile
`u` vanishing on `[R, ∞)` and `0 < s.re`: it is Mellin-convergent at `s` and equals
`mellin u (s + 1) / s`. -/
theorem mellin_integral_Ioi {R : ℝ} (hR : 0 < R) {u : ℝ → ℂ}
    (hu_cont : Continuous u) (hu_supp : ∀ r : ℝ, R ≤ r → u r = 0)
    {s : ℂ} (hs : 0 < s.re) :
    MellinConvergent (fun t : ℝ ↦ ∫ r in Set.Ioi t, u r) s ∧
      mellin (fun t : ℝ ↦ ∫ r in Set.Ioi t, u r) s = mellin u (s + 1) / s := by
  have hs1 : 1 < (s + 1).re := by simp [hs]
  obtain ⟨hconv_mul, hm_mul⟩ := mellin_mul_id_eq_mellin hR hu_cont hu_supp hs1
  obtain ⟨hconv_ind, hm_ind⟩ := mellin_indicator_Ioc_one_sub hs1
  rw [add_sub_cancel_right] at hconv_mul hm_mul hconv_ind hm_ind
  have heq_Ioi : EqOn (fun t : ℝ ↦ ∫ r in Set.Ioi t, u r)
      (MeasureTheory.mellinMulConv (fun r : ℝ ↦ (r : ℂ) * u r)
        (Set.indicator (Set.Ioc 0 1) (1 : ℝ → ℂ))) (Set.Ioi 0) := fun t ht ↦ by
    dsimp only
    rw [← intervalIntegral_eq_mellinMulConv_indicator hu_cont hu_supp ht]
    rcases le_or_gt t R with htR | htR
    · rw [intervalIntegral.integral_of_le htR]
      have hdisj : Disjoint (Set.Ioc t R) (Set.Ioi R) :=
        Set.disjoint_iff_forall_ne.mpr fun x hx y hy _ ↦ by linarith [hx.2, Set.mem_Ioi.mp hy]
      have hunion : Set.Ioc t R ∪ Set.Ioi R = Set.Ioi t := by
        ext r; simp only [Set.mem_union, Set.mem_Ioc, Set.mem_Ioi]
        constructor
        · rintro (⟨h1, _⟩ | h)
          · exact h1
          · exact htR.trans_lt h
        · intro hr
          rcases le_or_gt r R with hle | hgt
          · exact Or.inl ⟨hr, hle⟩
          · exact Or.inr hgt
      have hint_Ioc : IntegrableOn u (Set.Ioc t R) :=
        hu_cont.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
      have hint_Ioi : IntegrableOn u (Set.Ioi R) :=
        (MeasureTheory.integrableOn_zero (μ := volume) (s := Set.Ioi R)).congr_fun
          (fun r hr ↦ (hu_supp r (Set.mem_Ioi.mp hr).le).symm) measurableSet_Ioi
      rw [← hunion, MeasureTheory.setIntegral_union hdisj measurableSet_Ioi hint_Ioc hint_Ioi,
        MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun r hr ↦
          hu_supp r (Set.mem_Ioi.mp hr).le, add_zero]
    · rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le htR.le,
        MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero
          fun r (hr : r ∈ Set.Ioc R t) ↦ hu_supp r hr.1.le, neg_zero,
        MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun r (hr : r ∈ Set.Ioi t) ↦
          hu_supp r (htR.le.trans (Set.mem_Ioi.mp hr).le)]
  have hconv : MellinConvergent (fun t : ℝ ↦ ∫ r in Set.Ioi t, u r) s :=
    (hconv_mul.mellinMulConv hconv_ind).congr_fun
      (fun t ht ↦ by dsimp only; rw [← heq_Ioi ht]) measurableSet_Ioi
  refine ⟨hconv, ?_⟩
  have hm : mellin (fun t : ℝ ↦ ∫ r in Set.Ioi t, u r) s =
      mellin (MeasureTheory.mellinMulConv (fun r : ℝ ↦ (r : ℂ) * u r)
        (Set.indicator (Set.Ioc 0 1) (1 : ℝ → ℂ))) s :=
    MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by
      simp only [smul_eq_mul, heq_Ioi ht]
  rw [hm, MeasureTheory.mellin_mellinMulConv hconv_mul hconv_ind, hm_mul, hm_ind, div_eq_mul_inv]

end MellinIdentities

section ContourNonVanishing

private lemma countable_zeros_on_halfPlane {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f {s : ℂ | 1 < s.re})
    (hne : ∃ s₀ : ℂ, 1 < s₀.re ∧ f s₀ ≠ 0) :
    {s : ℂ | 1 < s.re ∧ f s = 0}.Countable := by
  obtain ⟨s₀, hs₀_re, hs₀_ne⟩ := hne
  have hpre : IsPreconnected {s : ℂ | 1 < s.re} := (convex_halfSpace_re_gt 1).isPreconnected
  let Z : Set ℂ := {s : ℂ | 1 < s.re ∧ f s = 0}
  have hisol : ∀ z ∈ Z, ∃ r : ℝ, 0 < r ∧ Metric.ball z r ∩ Z = {z} := by
    intro z hz
    have hnotfreq : ¬ (∃ᶠ w in 𝓝[≠] z, f w = 0) := by
      intro hfreq
      have hzero : EqOn f 0 {s : ℂ | 1 < s.re} :=
        hf.eqOn_zero_of_preconnected_of_frequently_eq_zero hpre hz.1 hfreq
      exact hs₀_ne (hzero hs₀_re)
    rw [Filter.not_frequently, eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hnotfreq
    obtain ⟨r, hr_pos, hr⟩ := hnotfreq
    refine ⟨r, hr_pos, ?_⟩
    ext w
    simp only [Set.mem_inter_iff, Metric.mem_ball, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hd, hwZ⟩
      by_contra hwne
      exact hr hd hwne hwZ.2
    · rintro rfl
      exact ⟨by simpa using hr_pos, hz⟩
  obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense ℂ
  have hchoose : ∀ z : Z, ∃ r : ℝ, 0 < r ∧ Metric.ball (z : ℂ) r ∩ Z = {(z : ℂ)} :=
    fun z ↦ hisol z.1 z.2
  choose r hr_pos hr_eq using hchoose
  have hchoose_q : ∀ z : Z, ∃ q : D, (q : ℂ) ∈ Metric.ball (z : ℂ) (r z / 2) := fun z ↦ by
    have hne_ball : (Metric.ball (z : ℂ) (r z / 2)).Nonempty :=
      ⟨z.1, Metric.mem_ball_self (half_pos (hr_pos z))⟩
    obtain ⟨q, hq_ball, hq_D⟩ := hD_dense.inter_open_nonempty _ Metric.isOpen_ball hne_ball
    exact ⟨⟨q, hq_D⟩, hq_ball⟩
  choose q hq using hchoose_q
  have hq_inj : Function.Injective q := by
    intro z₁ z₂ hqq
    have hd1 : dist (q z₁ : ℂ) (z₁ : ℂ) < r z₁ / 2 := Metric.mem_ball.mp (hq z₁)
    have hd2 : dist (q z₂ : ℂ) (z₂ : ℂ) < r z₂ / 2 := Metric.mem_ball.mp (hq z₂)
    rw [hqq] at hd1
    rcases le_total (r z₁) (r z₂) with hle | hle
    · have hdist : dist (z₁ : ℂ) (z₂ : ℂ) < r z₂ := by
        calc dist (z₁ : ℂ) (z₂ : ℂ)
            ≤ dist (z₁ : ℂ) (q z₂ : ℂ) + dist (q z₂ : ℂ) (z₂ : ℂ) := dist_triangle _ _ _
          _ = dist (q z₂ : ℂ) (z₁ : ℂ) + dist (q z₂ : ℂ) (z₂ : ℂ) := by rw [dist_comm (z₁ : ℂ)]
          _ < r z₁ / 2 + r z₂ / 2 := add_lt_add hd1 hd2
          _ ≤ r z₂ := by linarith
      have hmem : (z₁ : ℂ) ∈ Metric.ball (z₂ : ℂ) (r z₂) ∩ Z := ⟨Metric.mem_ball.mpr hdist, z₁.2⟩
      rw [hr_eq z₂] at hmem
      exact Subtype.ext (Set.mem_singleton_iff.mp hmem)
    · have hdist : dist (z₂ : ℂ) (z₁ : ℂ) < r z₁ := by
        calc dist (z₂ : ℂ) (z₁ : ℂ)
            ≤ dist (z₂ : ℂ) (q z₂ : ℂ) + dist (q z₂ : ℂ) (z₁ : ℂ) := dist_triangle _ _ _
          _ = dist (q z₂ : ℂ) (z₂ : ℂ) + dist (q z₂ : ℂ) (z₁ : ℂ) := by rw [dist_comm (z₂ : ℂ)]
          _ < r z₂ / 2 + r z₁ / 2 := add_lt_add hd2 hd1
          _ ≤ r z₁ := by linarith
      have hmem : (z₂ : ℂ) ∈ Metric.ball (z₁ : ℂ) (r z₁) ∩ Z := ⟨Metric.mem_ball.mpr hdist, z₂.2⟩
      rw [hr_eq z₁] at hmem
      exact Subtype.ext (Set.mem_singleton_iff.mp hmem).symm
  have : Countable D := Set.countable_coe_iff.mpr hD_count
  exact Set.countable_coe_iff.mp hq_inj.countable

/-- For `0 < θ < π / 2` and any open abscissa interval `(a, b)` with `1 < a < b`, there exists
a vertical contour abscissa `c ∈ (a, b)` along which all three channel Mellin symbols
`mellinSymbol θ n α` (`α ∈ {1, exp(-2iθ), exp(2iθ)}`, `n : ℤ`) are everywhere non-vanishing. -/
theorem exists_contour_mellinSymbol_ne_zero {θ a b : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < Real.pi / 2)
    (ha : 1 < a) (hab : a < b) :
    ∃ c ∈ Set.Ioo a b, ∀ (n : ℤ) (y : ℝ),
      mellinSymbol θ n 1 ((c : ℂ) + (y : ℂ) * Complex.I) ≠ 0 ∧
      mellinSymbol θ n (Complex.exp (-2 * Complex.I * θ)) ((c : ℂ) + (y : ℂ) * Complex.I) ≠ 0 ∧
      mellinSymbol θ n (Complex.exp (2 * Complex.I * θ)) ((c : ℂ) + (y : ℂ) * Complex.I) ≠ 0 := by
  have hZ_count : ∀ (n : ℤ) {α : ℂ}, α ≠ 0 →
      (Complex.re '' {s : ℂ | 1 < s.re ∧ mellinSymbol θ n α s = 0}).Countable := fun n α hα ↦ by
    obtain ⟨σ, hσ1, hσne⟩ := exists_mellinSymbol_ne_zero hθ₀ hθ₁ n hα
    exact (countable_zeros_on_halfPlane (analyticOnNhd_mellinSymbol hθ₀ hθ₁ n α)
      ⟨(σ : ℂ), by simpa using hσ1, hσne⟩).image Complex.re
  let bad : Set ℝ :=
    ⋃ n : ℤ,
      (Complex.re '' {s : ℂ | 1 < s.re ∧ mellinSymbol θ n 1 s = 0}) ∪
      (Complex.re '' {s : ℂ | 1 < s.re ∧
        mellinSymbol θ n (Complex.exp (-2 * Complex.I * θ)) s = 0}) ∪
      (Complex.re '' {s : ℂ | 1 < s.re ∧
        mellinSymbol θ n (Complex.exp (2 * Complex.I * θ)) s = 0})
  have hbad_count : bad.Countable :=
    Set.countable_iUnion fun n ↦
      ((hZ_count n one_ne_zero).union (hZ_count n (Complex.exp_ne_zero _))).union
        (hZ_count n (Complex.exp_ne_zero _))
  have hIoo_uncount : ¬ (Set.Ioo a b).Countable := by
    intro hc
    have hle : Cardinal.mk (Set.Ioo a b) ≤ Cardinal.aleph0 :=
      Cardinal.le_aleph0_iff_set_countable.mpr hc
    rw [Cardinal.mk_Ioo_real hab] at hle
    exact not_le_of_gt Cardinal.aleph0_lt_continuum hle
  have hnot_sub : ¬ Set.Ioo a b ⊆ bad := fun hsub ↦ hIoo_uncount (hbad_count.mono hsub)
  obtain ⟨c, hc_mem, hc_not⟩ := Set.not_subset.mp hnot_sub
  refine ⟨c, hc_mem, fun n y ↦ ?_⟩
  have hc_gt : 1 < c := ha.trans hc_mem.1
  have hre : ((c : ℂ) + (y : ℂ) * Complex.I).re = c := by simp
  have hmem_re : 1 < ((c : ℂ) + (y : ℂ) * Complex.I).re := by rw [hre]; exact hc_gt
  refine ⟨?_, ?_, ?_⟩
  · intro h0
    apply hc_not
    refine Set.mem_iUnion.mpr ⟨n, Or.inl (Or.inl ?_)⟩
    exact ⟨(c : ℂ) + (y : ℂ) * Complex.I, ⟨hmem_re, h0⟩, hre⟩
  · intro h0
    apply hc_not
    refine Set.mem_iUnion.mpr ⟨n, Or.inl (Or.inr ?_)⟩
    exact ⟨(c : ℂ) + (y : ℂ) * Complex.I, ⟨hmem_re, h0⟩, hre⟩
  · intro h0
    apply hc_not
    refine Set.mem_iUnion.mpr ⟨n, Or.inr ?_⟩
    exact ⟨(c : ℂ) + (y : ℂ) * Complex.I, ⟨hmem_re, h0⟩, hre⟩

end ContourNonVanishing

section AnalyticContinuation

/-- Holomorphic extension of the $(0, 1]$ kernel
$\phi_{\theta,n}(v) = (-1)^n e^{in(\arcsin(v\sin\theta)+\theta)} / \sqrt{1 - v^2\sin^2\theta}$
to the open disk $|w| < (\sin\theta)^{-1}$ via
$e^{i\arcsin(w\sin\theta)} = (1 - w^2\sin^2\theta)^{1/2} + i w\sin\theta$. -/
noncomputable def phiComplex (θ : ℝ) (n : ℤ) (w : ℂ) : ℂ :=
  let s : ℂ := (1 - w ^ 2 * ((Real.sin θ : ℝ) : ℂ) ^ 2) ^ (1 / 2 : ℂ)
  (-1 : ℂ) ^ n * Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) *
    (s + Complex.I * w * (Real.sin θ : ℂ)) ^ n / s

lemma phiComplex_def (θ : ℝ) (n : ℤ) :
    phiComplex θ n = fun w : ℂ ↦
      let s : ℂ := (1 - w ^ 2 * ((Real.sin θ : ℝ) : ℂ) ^ 2) ^ (1 / 2 : ℂ)
      (-1 : ℂ) ^ n * Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) *
        (s + Complex.I * w * (Real.sin θ : ℂ)) ^ n / s := by
  ext w; unfold phiComplex; rfl

@[simp, grind =]
theorem phiComplex_apply (θ : ℝ) (n : ℤ) (w : ℂ) :
    phiComplex θ n w =
      let s : ℂ := (1 - w ^ 2 * ((Real.sin θ : ℝ) : ℂ) ^ 2) ^ (1 / 2 : ℂ)
      (-1 : ℂ) ^ n * Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) *
        (s + Complex.I * w * (Real.sin θ : ℂ)) ^ n / s := by
  unfold phiComplex; rfl

/-- Taylor coefficient $c_j(\theta, n)$ of `phiComplex θ n` at $0$, extracted from the Cauchy
power series on the circle of radius $(1 + (\sin\theta)^{-1})/2 \in (1, (\sin\theta)^{-1})$. -/
noncomputable def phiTaylorCoeff (θ : ℝ) (n : ℤ) (j : ℕ) : ℂ :=
  cauchyPowerSeries (phiComplex θ n) 0 ((1 + (Real.sin θ)⁻¹) / 2) j (fun _ ↦ 1)

lemma phiTaylorCoeff_def (θ : ℝ) (n : ℤ) :
    phiTaylorCoeff θ n = fun j : ℕ ↦
      cauchyPowerSeries (phiComplex θ n) 0 ((1 + (Real.sin θ)⁻¹) / 2) j (fun _ ↦ 1) := by
  ext j; unfold phiTaylorCoeff; rfl

@[simp, grind =]
theorem phiTaylorCoeff_apply (θ : ℝ) (n : ℤ) (j : ℕ) :
    phiTaylorCoeff θ n j =
      cauchyPowerSeries (phiComplex θ n) 0 ((1 + (Real.sin θ)⁻¹) / 2) j (fun _ ↦ 1) := by
  unfold phiTaylorCoeff; rfl

/-- Meromorphic / analytic continuation of `z ↦ mellinSymbol θ n α (z + 1)` to
$\mathbb{C} \setminus \{0, -1, -2, \dots\}$. -/
noncomputable def mellinSymbolExt (θ : ℝ) (n : ℤ) (α : ℂ) (z : ℂ) : ℂ :=
  z⁻¹ + α * (∑' j : ℕ, phiTaylorCoeff θ n j / (z + j)) +
    α * ∫ v in Set.Ioo (1 : ℝ) (Real.sin θ)⁻¹, (v : ℂ) ^ (z - 1) * vLineKernel θ n v

lemma mellinSymbolExt_def (θ : ℝ) (n : ℤ) (α : ℂ) :
    mellinSymbolExt θ n α = fun z : ℂ ↦
      z⁻¹ + α * (∑' j : ℕ, phiTaylorCoeff θ n j / (z + j)) +
        α * ∫ v in Set.Ioo (1 : ℝ) (Real.sin θ)⁻¹, (v : ℂ) ^ (z - 1) * vLineKernel θ n v := by
  ext z; unfold mellinSymbolExt; rfl

@[simp, grind =]
theorem mellinSymbolExt_apply (θ : ℝ) (n : ℤ) (α : ℂ) (z : ℂ) :
    mellinSymbolExt θ n α z =
      z⁻¹ + α * (∑' j : ℕ, phiTaylorCoeff θ n j / (z + j)) +
        α * ∫ v in Set.Ioo (1 : ℝ) (Real.sin θ)⁻¹, (v : ℂ) ^ (z - 1) * vLineKernel θ n v := by
  unfold mellinSymbolExt; rfl

private lemma sin_pos_and_lt_one {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < Real.pi / 2) :
    0 < Real.sin θ ∧ Real.sin θ < 1 := by
  have hsin_pos : 0 < Real.sin θ :=
    Real.sin_pos_of_pos_of_lt_pi hθ₀ (by linarith [Real.pi_pos])
  have hcos_pos : 0 < Real.cos θ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ₁⟩
  exact ⟨hsin_pos, by nlinarith [Real.sin_sq_add_cos_sq θ]⟩

private lemma phiComplex_eq_vLineKernel_on_Ioc {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < Real.pi / 2)
    (n : ℤ) {v : ℝ} (hv₀ : 0 < v) (hv₁ : v ≤ 1) :
    phiComplex θ n (v : ℂ) = vLineKernel θ n v := by
  obtain ⟨hsin_pos, hsin_lt⟩ := sin_pos_and_lt_one hθ₀ hθ₁
  have hvs_lt : v * Real.sin θ < 1 := by nlinarith
  have hvs_nn : 0 ≤ v * Real.sin θ := mul_nonneg hv₀.le hsin_pos.le
  have hq_pos : 0 < 1 - v ^ 2 * Real.sin θ ^ 2 := by nlinarith
  have hs_eq : (1 - (v : ℂ) ^ 2 * ((Real.sin θ : ℝ) : ℂ) ^ 2) ^ (1 / 2 : ℂ) =
      ((Real.sqrt (1 - v ^ 2 * Real.sin θ ^ 2) : ℝ) : ℂ) := by
    rw [show 1 - (v : ℂ) ^ 2 * ((Real.sin θ : ℝ) : ℂ) ^ 2 =
        ((1 - v ^ 2 * Real.sin θ ^ 2 : ℝ) : ℂ) by push_cast; ring,
      show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_cpow hq_pos.le, ← Real.sqrt_eq_rpow]
  have heuler : ((Real.sqrt (1 - v ^ 2 * Real.sin θ ^ 2) : ℝ) : ℂ) +
      Complex.I * (v : ℂ) * (Real.sin θ : ℂ) =
      Complex.exp (Complex.I * ((Real.arcsin (v * Real.sin θ) : ℝ) : ℂ)) := by
    have hmul : Complex.I * ((Real.arcsin (v * Real.sin θ) : ℝ) : ℂ) =
        ((Real.arcsin (v * Real.sin θ) : ℝ) : ℂ) * Complex.I := mul_comm _ _
    rw [hmul, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_arcsin, Real.sin_arcsin (by linarith) hvs_lt.le]
    have hsq : 1 - (v * Real.sin θ) ^ 2 = 1 - v ^ 2 * Real.sin θ ^ 2 := by ring
    rw [hsq]; push_cast; ring
  rw [phiComplex_apply, vLineKernel_apply, ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hv₀, hv₁⟩ h),
    scatterPsi_apply]
  dsimp only
  rw [hs_eq, heuler, ← Complex.exp_int_mul, mul_assoc ((-1 : ℂ) ^ n), ← Complex.exp_add]
  congr 2
  push_cast
  ring

private lemma differentiableOn_phiComplex {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < Real.pi / 2)
    (n : ℤ) :
    DifferentiableOn ℂ (phiComplex θ n) (Metric.ball (0 : ℂ) (Real.sin θ)⁻¹) := by
  obtain ⟨hsin_pos, _⟩ := sin_pos_and_lt_one hθ₀ hθ₁
  intro w hw
  rw [Metric.mem_ball, dist_zero_right] at hw
  have hws : ‖w * (Real.sin θ : ℂ)‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hsin_pos.le]
    calc ‖w‖ * Real.sin θ < (Real.sin θ)⁻¹ * Real.sin θ := mul_lt_mul_of_pos_right hw hsin_pos
      _ = 1 := inv_mul_cancel₀ hsin_pos.ne'
  have hre_pos : 0 < (1 - w ^ 2 * ((Real.sin θ : ℝ) : ℂ) ^ 2).re := by
    have hnorm_sq : ‖w ^ 2 * ((Real.sin θ : ℝ) : ℂ) ^ 2‖ < 1 := by
      have heq : w ^ 2 * ((Real.sin θ : ℝ) : ℂ) ^ 2 = (w * (Real.sin θ : ℂ)) ^ 2 := by ring
      rw [heq, norm_pow]
      nlinarith [norm_nonneg (w * (Real.sin θ : ℂ))]
    have hre_le := Complex.re_le_norm (w ^ 2 * ((Real.sin θ : ℝ) : ℂ) ^ 2)
    simp only [Complex.sub_re, Complex.one_re]
    linarith
  have hslit : 1 - w ^ 2 * ((Real.sin θ : ℝ) : ℂ) ^ 2 ∈ Complex.slitPlane := Or.inl hre_pos
  have hq_ne : 1 - w ^ 2 * ((Real.sin θ : ℝ) : ℂ) ^ 2 ≠ 0 := Complex.slitPlane_ne_zero hslit
  have hq_diff : DifferentiableAt ℂ (fun u : ℂ ↦ 1 - u ^ 2 * ((Real.sin θ : ℝ) : ℂ) ^ 2) w :=
    (differentiableAt_const 1).sub ((differentiableAt_id.pow 2).mul (differentiableAt_const _))
  have hs_diff : DifferentiableAt ℂ
      (fun u : ℂ ↦ (1 - u ^ 2 * ((Real.sin θ : ℝ) : ℂ) ^ 2) ^ (1 / 2 : ℂ)) w :=
    hq_diff.cpow (differentiableAt_const _) hslit
  set s : ℂ := (1 - w ^ 2 * ((Real.sin θ : ℝ) : ℂ) ^ 2) ^ (1 / 2 : ℂ)
  have hs_ne : s ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hq_ne)
  have hprod_one : (s + Complex.I * w * (Real.sin θ : ℂ)) *
      (s - Complex.I * w * (Real.sin θ : ℂ)) = 1 := by
    have hs_sq : s * s = 1 - w ^ 2 * ((Real.sin θ : ℝ) : ℂ) ^ 2 := by
      dsimp only [s]
      rw [← Complex.cpow_add _ _ hq_ne]
      norm_num
    calc (s + Complex.I * w * (Real.sin θ : ℂ)) * (s - Complex.I * w * (Real.sin θ : ℂ))
        = s * s - (Complex.I ^ 2) * w ^ 2 * ((Real.sin θ : ℝ) : ℂ) ^ 2 := by ring
      _ = (1 - w ^ 2 * ((Real.sin θ : ℝ) : ℂ) ^ 2) -
            (-1) * w ^ 2 * ((Real.sin θ : ℝ) : ℂ) ^ 2 := by rw [hs_sq, Complex.I_sq]
      _ = 1 := by ring
  have hbase_ne : s + Complex.I * w * (Real.sin θ : ℂ) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hprod_one
    exact zero_ne_one hprod_one
  have hbase_diff : DifferentiableAt ℂ
      (fun u : ℂ ↦ (1 - u ^ 2 * ((Real.sin θ : ℝ) : ℂ) ^ 2) ^ (1 / 2 : ℂ) +
        Complex.I * u * (Real.sin θ : ℂ)) w :=
    hs_diff.add
      (((differentiableAt_const _).mul differentiableAt_id).mul (differentiableAt_const _))
  have hphi_diff : DifferentiableAt ℂ (phiComplex θ n) w := by
    rw [phiComplex_def]
    exact ((differentiableAt_const _).mul (hbase_diff.zpow (Or.inl hbase_ne))).div hs_diff hs_ne
  exact hphi_diff.differentiableWithinAt

private lemma phiComplex_hasFPowerSeries {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < Real.pi / 2)
    (n : ℤ) :
    let R : NNReal := ⟨(1 + (Real.sin θ)⁻¹) / 2, by
      obtain ⟨hsin_pos, _⟩ := sin_pos_and_lt_one hθ₀ hθ₁; positivity⟩
    HasFPowerSeriesOnBall (phiComplex θ n)
      (cauchyPowerSeries (phiComplex θ n) 0 R) 0 R := by
  obtain ⟨hsin_pos, hsin_lt⟩ := sin_pos_and_lt_one hθ₀ hθ₁
  have hinv_gt : 1 < (Real.sin θ)⁻¹ := (one_lt_inv₀ hsin_pos).mpr hsin_lt
  set R : NNReal := ⟨(1 + (Real.sin θ)⁻¹) / 2, by positivity⟩
  have hR_pos : 0 < R := by
    change (0 : ℝ) < (1 + (Real.sin θ)⁻¹) / 2
    linarith
  have hR_lt : (R : ℝ) < (Real.sin θ)⁻¹ := by
    change (1 + (Real.sin θ)⁻¹) / 2 < (Real.sin θ)⁻¹
    linarith
  have hsub : Metric.closedBall (0 : ℂ) R ⊆ Metric.ball (0 : ℂ) (Real.sin θ)⁻¹ :=
    Metric.closedBall_subset_ball hR_lt
  exact ((differentiableOn_phiComplex hθ₀ hθ₁ n).mono hsub).hasFPowerSeriesOnBall hR_pos

private lemma phiTaylorCoeff_bound {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < Real.pi / 2) (n : ℤ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ j : ℕ,
      ‖phiTaylorCoeff θ n j‖ ≤ M * (((1 + (Real.sin θ)⁻¹) / 2)⁻¹) ^ j := by
  obtain ⟨hsin_pos, hsin_lt⟩ := sin_pos_and_lt_one hθ₀ hθ₁
  have hinv_gt : 1 < (Real.sin θ)⁻¹ := (one_lt_inv₀ hsin_pos).mpr hsin_lt
  set R : ℝ := (1 + (Real.sin θ)⁻¹) / 2 with hR_def
  have hR_pos : 0 < R := by rw [hR_def]; linarith
  have hR_lt : R < (Real.sin θ)⁻¹ := by rw [hR_def]; linarith
  have hcont : ContinuousOn (phiComplex θ n) (Metric.sphere (0 : ℂ) R) :=
    ((differentiableOn_phiComplex hθ₀ hθ₁ n).mono
      (Metric.sphere_subset_closedBall.trans (Metric.closedBall_subset_ball hR_lt))).continuousOn
  obtain ⟨M, hM⟩ := (isCompact_sphere (0 : ℂ) R).exists_bound_of_continuousOn hcont
  refine ⟨max M 0, le_max_right _ _, fun j ↦ ?_⟩
  have hle := TauCeti.norm_cauchyPowerSeries_le_of_bound (f := phiComplex θ n) (c := 0)
    (R := R) (M := max M 0) hR_pos (fun z hz ↦ (hM z hz).trans (le_max_left _ _)) j
  have h1 : ‖phiTaylorCoeff θ n j‖ ≤ ‖cauchyPowerSeries (phiComplex θ n) 0 R j‖ := by
    rw [phiTaylorCoeff_apply, ← hR_def]
    have hop := (cauchyPowerSeries (phiComplex θ n) 0 R j).le_opNorm (fun _ : Fin j ↦ (1 : ℂ))
    have hprod : ∏ _i : Fin j, ‖(1 : ℂ)‖ = 1 := by simp
    rw [hprod, mul_one] at hop
    exact hop
  exact h1.trans hle

private lemma summable_norm_phiTaylorCoeff {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < Real.pi / 2)
    (n : ℤ) :
    Summable (fun j : ℕ ↦ ‖phiTaylorCoeff θ n j‖) := by
  obtain ⟨hsin_pos, hsin_lt⟩ := sin_pos_and_lt_one hθ₀ hθ₁
  have hinv_gt : 1 < (Real.sin θ)⁻¹ := (one_lt_inv₀ hsin_pos).mpr hsin_lt
  have hR_gt : 1 < (1 + (Real.sin θ)⁻¹) / 2 := by linarith
  obtain ⟨M, _, hM⟩ := phiTaylorCoeff_bound hθ₀ hθ₁ n
  have hr_lt : ((1 + (Real.sin θ)⁻¹) / 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hR_gt
  have hr_nn : 0 ≤ ((1 + (Real.sin θ)⁻¹) / 2)⁻¹ := inv_nonneg.mpr (by linarith)
  exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hM
    ((summable_geometric_of_lt_one hr_nn hr_lt).mul_left M)

private lemma summable_mul_norm_phiTaylorCoeff {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < Real.pi / 2)
    (n : ℤ) :
    Summable (fun j : ℕ ↦ (j : ℝ) * ‖phiTaylorCoeff θ n j‖) := by
  obtain ⟨hsin_pos, hsin_lt⟩ := sin_pos_and_lt_one hθ₀ hθ₁
  have hinv_gt : 1 < (Real.sin θ)⁻¹ := (one_lt_inv₀ hsin_pos).mpr hsin_lt
  set r : ℝ := ((1 + (Real.sin θ)⁻¹) / 2)⁻¹
  have hr_pos : 0 < r := inv_pos.mpr (by linarith)
  have hr_lt : r < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  obtain ⟨M, _, hM⟩ := phiTaylorCoeff_bound hθ₀ hθ₁ n
  have hgeom : Summable (fun j : ℕ ↦ (j : ℝ) * r ^ j) := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1
      (by rw [Real.norm_of_nonneg hr_pos.le]; exact hr_lt)
  refine Summable.of_nonneg_of_le (fun j ↦ mul_nonneg (Nat.cast_nonneg j) (norm_nonneg _))
    (fun j ↦ ?_) (hgeom.mul_left M)
  calc (j : ℝ) * ‖phiTaylorCoeff θ n j‖
      ≤ (j : ℝ) * (M * r ^ j) := mul_le_mul_of_nonneg_left (hM j) (Nat.cast_nonneg j)
    _ = M * ((j : ℝ) * r ^ j) := by ring

private lemma hasSum_phiTaylorCoeff_mul_pow {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < Real.pi / 2)
    (n : ℤ) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    HasSum (fun j : ℕ ↦ phiTaylorCoeff θ n j * w ^ j) (phiComplex θ n w) := by
  obtain ⟨hsin_pos, hsin_lt⟩ := sin_pos_and_lt_one hθ₀ hθ₁
  have hinv_gt : 1 < (Real.sin θ)⁻¹ := (one_lt_inv₀ hsin_pos).mpr hsin_lt
  set R : NNReal := ⟨(1 + (Real.sin θ)⁻¹) / 2, by positivity⟩
  have hR_val : (R : ℝ) = (1 + (Real.sin θ)⁻¹) / 2 := rfl
  have hw_lt : ‖w‖ < (R : ℝ) := hw.trans_lt (by rw [hR_val]; linarith)
  have hps := phiComplex_hasFPowerSeries hθ₀ hθ₁ n
  dsimp only at hps
  have hmem : w ∈ Metric.eball (0 : ℂ) R := by
    rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm, ← ENNReal.ofReal_coe_nnreal]
    exact (ENNReal.ofReal_lt_ofReal_iff (by rw [hR_val]; linarith)).mpr hw_lt
  have hs := hps.hasSum hmem
  rw [zero_add] at hs
  refine hs.congr_fun fun j ↦ ?_
  have hsmul : cauchyPowerSeries (phiComplex θ n) 0 (R : ℝ) j (fun _ ↦ w) =
      w ^ j * cauchyPowerSeries (phiComplex θ n) 0 (R : ℝ) j (fun _ ↦ 1) := by
    have h := (cauchyPowerSeries (phiComplex θ n) 0 (R : ℝ) j).map_smul_univ
      (fun _ : Fin j ↦ w) (fun _ : Fin j ↦ (1 : ℂ))
    simp only [smul_eq_mul, mul_one, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
    exact h
  rw [phiTaylorCoeff_apply, mul_comm]
  exact hsmul.symm

private lemma tsum_phiTaylorCoeff_eq_phiComplex_one {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < Real.pi / 2)
    (n : ℤ) :
    (∑' j : ℕ, phiTaylorCoeff θ n j) = phiComplex θ n 1 := by
  have h := (hasSum_phiTaylorCoeff_mul_pow hθ₀ hθ₁ n (w := 1) (by simp)).tsum_eq
  simpa using h

private lemma phiComplex_conj {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < Real.pi / 2)
    (n : ℤ) {w : ℂ} (hw : ‖w‖ < (Real.sin θ)⁻¹) :
    starRingEnd ℂ (phiComplex θ n (starRingEnd ℂ w)) = phiComplex θ (-n) w := by
  obtain ⟨hsin_pos, _⟩ := sin_pos_and_lt_one hθ₀ hθ₁
  have hws : ‖w * (Real.sin θ : ℂ)‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hsin_pos.le]
    calc ‖w‖ * Real.sin θ < (Real.sin θ)⁻¹ * Real.sin θ := mul_lt_mul_of_pos_right hw hsin_pos
      _ = 1 := inv_mul_cancel₀ hsin_pos.ne'
  have hre_pos : 0 < (1 - w ^ 2 * ((Real.sin θ : ℝ) : ℂ) ^ 2).re := by
    have hnorm_sq : ‖w ^ 2 * ((Real.sin θ : ℝ) : ℂ) ^ 2‖ < 1 := by
      have heq : w ^ 2 * ((Real.sin θ : ℝ) : ℂ) ^ 2 = (w * (Real.sin θ : ℂ)) ^ 2 := by ring
      rw [heq, norm_pow]
      nlinarith [norm_nonneg (w * (Real.sin θ : ℂ))]
    have hre_le := Complex.re_le_norm (w ^ 2 * ((Real.sin θ : ℝ) : ℂ) ^ 2)
    simp only [Complex.sub_re, Complex.one_re]
    linarith
  have hslit : 1 - w ^ 2 * ((Real.sin θ : ℝ) : ℂ) ^ 2 ∈ Complex.slitPlane := Or.inl hre_pos
  have hq_ne : 1 - w ^ 2 * ((Real.sin θ : ℝ) : ℂ) ^ 2 ≠ 0 := Complex.slitPlane_ne_zero hslit
  set q : ℂ := 1 - w ^ 2 * ((Real.sin θ : ℝ) : ℂ) ^ 2
  set s : ℂ := q ^ (1 / 2 : ℂ)
  have hq_conj : starRingEnd ℂ q = 1 - (starRingEnd ℂ w) ^ 2 * ((Real.sin θ : ℝ) : ℂ) ^ 2 := by
    dsimp only [q]
    simp only [map_sub, map_one, map_mul, map_pow, Complex.conj_ofReal]
  have hs_conj : starRingEnd ℂ ((1 - (starRingEnd ℂ w) ^ 2 *
      ((Real.sin θ : ℝ) : ℂ) ^ 2) ^ (1 / 2 : ℂ)) = s := by
    have harg : q.arg ≠ Real.pi := by
      intro h
      rw [Complex.arg_eq_pi_iff] at h
      linarith [h.1]
    have hhalf : starRingEnd ℂ (1 / 2 : ℂ) = (1 / 2 : ℂ) := by
      simp [map_ofNat]
    have hcp := Complex.cpow_conj q (1 / 2 : ℂ) harg
    rw [hhalf, hq_conj] at hcp
    exact hcp.symm
  have hprod_one : (s + Complex.I * w * (Real.sin θ : ℂ)) *
      (s - Complex.I * w * (Real.sin θ : ℂ)) = 1 := by
    have hs_sq : s * s = q := by
      dsimp only [s]
      rw [← Complex.cpow_add _ _ hq_ne]
      norm_num
    calc (s + Complex.I * w * (Real.sin θ : ℂ)) * (s - Complex.I * w * (Real.sin θ : ℂ))
        = s * s - (Complex.I ^ 2) * w ^ 2 * ((Real.sin θ : ℝ) : ℂ) ^ 2 := by ring
      _ = q - (-1) * w ^ 2 * ((Real.sin θ : ℝ) : ℂ) ^ 2 := by rw [hs_sq, Complex.I_sq]
      _ = 1 := by dsimp only [q]; ring
  have hinv_eq : s - Complex.I * w * (Real.sin θ : ℂ) =
      (s + Complex.I * w * (Real.sin θ : ℂ))⁻¹ :=
    eq_inv_of_mul_eq_one_right hprod_one
  rw [phiComplex_apply, phiComplex_apply]
  dsimp only
  rw [map_div₀, map_mul, map_mul, map_zpow₀, map_zpow₀, map_neg, map_one, ← Complex.exp_conj,
    map_mul, map_mul, Complex.conj_I, Complex.conj_ofReal, map_intCast, map_add, map_mul, map_mul,
    Complex.conj_I, Complex.conj_ofReal, Complex.conj_conj, hs_conj]
  have hneg1 : (-1 : ℂ) ^ n = (-1 : ℂ) ^ (-n) := by
    rw [zpow_neg, ← inv_zpow, inv_neg, inv_one]
  have hexp : Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ)) =
      Complex.exp (Complex.I * ((-n : ℤ) : ℂ) * (θ : ℂ)) := by
    congr 1; push_cast; ring
  have hbase : (s + -Complex.I * w * (Real.sin θ : ℂ)) ^ n =
      (s + Complex.I * w * (Real.sin θ : ℂ)) ^ (-n) := by
    rw [show s + -Complex.I * w * (Real.sin θ : ℂ) =
        s - Complex.I * w * (Real.sin θ : ℂ) by ring,
      hinv_eq, inv_zpow, zpow_neg]
  rw [hneg1, hexp, hbase]

private lemma phiTaylorCoeff_conj {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < Real.pi / 2)
    (n : ℤ) (j : ℕ) :
    starRingEnd ℂ (phiTaylorCoeff θ n j) = phiTaylorCoeff θ (-n) j := by
  obtain ⟨hsin_pos, hsin_lt⟩ := sin_pos_and_lt_one hθ₀ hθ₁
  have hinv_gt : 1 < (Real.sin θ)⁻¹ := (one_lt_inv₀ hsin_pos).mpr hsin_lt
  let p₁ : FormalMultilinearSeries ℂ ℂ ℂ :=
    FormalMultilinearSeries.ofScalars ℂ (fun k ↦ starRingEnd ℂ (phiTaylorCoeff θ n k))
  have hp₁_ball : HasFPowerSeriesOnBall (phiComplex θ (-n)) p₁ 0 1 := by
    refine ⟨?_, by norm_num, ?_⟩
    · obtain ⟨M, hM_nn, hM⟩ := phiTaylorCoeff_bound hθ₀ hθ₁ n
      have hR_gt : 1 < (1 + (Real.sin θ)⁻¹) / 2 := by linarith
      have hr_le : ((1 + (Real.sin θ)⁻¹) / 2)⁻¹ ≤ 1 := (inv_lt_one_of_one_lt₀ hR_gt).le
      have hr_nn : 0 ≤ ((1 + (Real.sin θ)⁻¹) / 2)⁻¹ := inv_nonneg.mpr (by linarith)
      refine le_trans (by norm_num) (p₁.le_radius_of_bound (C := M) (r := 1) fun k ↦ ?_)
      have hnorm : ‖p₁ k‖ ≤ ‖starRingEnd ℂ (phiTaylorCoeff θ n k)‖ := by
        dsimp only [p₁]
        rw [FormalMultilinearSeries.ofScalars_norm]
      rw [Complex.norm_conj] at hnorm
      calc ‖p₁ k‖ * (1 : ℝ) ^ k
          = ‖p₁ k‖ := by simp
        _ ≤ ‖phiTaylorCoeff θ n k‖ := hnorm
        _ ≤ M * (((1 + (Real.sin θ)⁻¹) / 2)⁻¹) ^ k := hM k
        _ ≤ M * 1 ^ k := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr_nn hr_le k) hM_nn
        _ = M := by simp
    · intro w hw
      rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm] at hw
      have hw_lt : ‖w‖ < 1 := by simpa using ENNReal.ofReal_lt_one.mp hw
      have hconj_w : ‖starRingEnd ℂ w‖ ≤ 1 := by simpa using hw_lt.le
      have hs := (hasSum_phiTaylorCoeff_mul_pow hθ₀ hθ₁ n hconj_w).map
        Complex.conjCLE.toAddMonoidHom Complex.conjCLE.continuous
      have hval : (Complex.conjCLE.toAddMonoidHom) (phiComplex θ n (starRingEnd ℂ w)) =
          phiComplex θ (-n) w := phiComplex_conj hθ₀ hθ₁ n (hw_lt.trans hinv_gt)
      rw [hval] at hs
      rw [zero_add]
      convert hs using 1
      ext k
      dsimp only [p₁, Function.comp_apply]
      rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
      change starRingEnd ℂ (phiTaylorCoeff θ n k) * w ^ k =
        starRingEnd ℂ (phiTaylorCoeff θ n k * (starRingEnd ℂ w) ^ k)
      simp [map_mul, map_pow]
  have hp₂ := (phiComplex_hasFPowerSeries hθ₀ hθ₁ (-n)).hasFPowerSeriesAt
  have heq : p₁ = cauchyPowerSeries (phiComplex θ (-n)) 0 ((1 + (Real.sin θ)⁻¹) / 2) :=
    hp₁_ball.hasFPowerSeriesAt.eq_formalMultilinearSeries hp₂
  have hval := congrArg (fun p : FormalMultilinearSeries ℂ ℂ ℂ ↦ p j (fun _ ↦ 1)) heq
  dsimp only [p₁] at hval
  rw [FormalMultilinearSeries.ofScalars_apply_eq, one_pow, smul_eq_mul, mul_one,
    ← phiTaylorCoeff_apply] at hval
  exact hval

private lemma integrableOn_vLineKernel_Ioo_one {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < Real.pi / 2)
    (n : ℤ) :
    IntegrableOn (vLineKernel θ n) (Set.Ioo 1 (Real.sin θ)⁻¹) := by
  obtain ⟨hsin_pos, hsin_lt⟩ := sin_pos_and_lt_one hθ₀ hθ₁
  have hinv_gt : 1 < (Real.sin θ)⁻¹ := (one_lt_inv₀ hsin_pos).mpr hsin_lt
  have hm := mellinConvergent_vLineKernel hθ₀ hθ₁ n (s := 2) (by norm_num)
  have hsub : Set.Ioo (1 : ℝ) (Real.sin θ)⁻¹ ⊆ Set.Ioi 0 :=
    fun v hv ↦ zero_lt_one.trans hv.1
  refine (hm.mono_set hsub).congr_fun (fun v hv ↦ ?_) measurableSet_Ioo
  simp only [show (2 : ℂ) - 1 - 1 = 0 by ring, Complex.cpow_zero, one_smul]

private lemma differentiable_integral_vLineKernel_Ioo {θ : ℝ} (hθ₀ : 0 < θ)
    (hθ₁ : θ < Real.pi / 2) (n : ℤ) :
    Differentiable ℂ (fun z : ℂ ↦
      ∫ v in Set.Ioo (1 : ℝ) (Real.sin θ)⁻¹, (v : ℂ) ^ (z - 1) * vLineKernel θ n v) := by
  obtain ⟨hsin_pos, hsin_lt⟩ := sin_pos_and_lt_one hθ₀ hθ₁
  set a : ℝ := (Real.sin θ)⁻¹
  have ha_gt : 1 < a := (one_lt_inv₀ hsin_pos).mpr hsin_lt
  have ha_pos : 0 < a := zero_lt_one.trans ha_gt
  have hlog_a_nn : 0 ≤ Real.log a := Real.log_nonneg ha_gt.le
  have hk_int : IntegrableOn (vLineKernel θ n) (Set.Ioo 1 a) :=
    integrableOn_vLineKernel_Ioo_one hθ₀ hθ₁ n
  intro z₀
  let F : ℂ → ℝ → ℂ := fun z v ↦ (v : ℂ) ^ (z - 1) * vLineKernel θ n v
  let F' : ℂ → ℝ → ℂ := fun z v ↦ Complex.log (v : ℂ) * (v : ℂ) ^ (z - 1) * vLineKernel θ n v
  let M : ℝ := Real.log a * a ^ (‖z₀‖ + 1)
  have hM_nn : 0 ≤ M := mul_nonneg hlog_a_nn (Real.rpow_nonneg ha_pos.le _)
  have hmeas_cpow : ∀ z : ℂ, AEStronglyMeasurable (fun v : ℝ ↦ (v : ℂ) ^ (z - 1))
      (volume.restrict (Set.Ioo 1 a)) := fun z ↦ by
    refine ContinuousOn.aestronglyMeasurable (fun v hv ↦ ?_) measurableSet_Ioo
    have hv_pos : 0 < v := zero_lt_one.trans hv.1
    exact (Complex.continuousAt_ofReal_cpow_const v (z - 1) (Or.inr hv_pos.ne')).continuousWithinAt
  have hmeas_F : ∀ z : ℂ, AEStronglyMeasurable (F z) (volume.restrict (Set.Ioo 1 a)) := fun z ↦
    (hmeas_cpow z).mul hk_int.aestronglyMeasurable
  have hmeas_F' : AEStronglyMeasurable (F' z₀) (volume.restrict (Set.Ioo 1 a)) := by
    have hmeas_log : AEStronglyMeasurable (fun v : ℝ ↦ Complex.log (v : ℂ))
        (volume.restrict (Set.Ioo 1 a)) :=
      (Complex.measurable_log.comp Complex.measurable_ofReal).aestronglyMeasurable
    exact (hmeas_log.mul (hmeas_cpow z₀)).mul hk_int.aestronglyMeasurable
  have hcpow_le : ∀ z ∈ Metric.ball z₀ 1, ∀ v ∈ Set.Ioo (1 : ℝ) a,
      ‖(v : ℂ) ^ (z - 1)‖ ≤ a ^ (‖z₀‖ + 1) := fun z hz v hv ↦ by
    have hv_pos : 0 < v := zero_lt_one.trans hv.1
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hv_pos, Complex.sub_re, Complex.one_re]
    have hre_le : z.re - 1 ≤ ‖z₀‖ + 1 := by
      have hd : ‖z - z₀‖ < 1 := by simpa [dist_eq_norm] using Metric.mem_ball.mp hz
      have hz_le : ‖z‖ ≤ ‖z₀‖ + 1 := by
        calc ‖z‖ = ‖(z - z₀) + z₀‖ := by ring_nf
          _ ≤ ‖z - z₀‖ + ‖z₀‖ := norm_add_le _ _
          _ ≤ 1 + ‖z₀‖ := by linarith
          _ = ‖z₀‖ + 1 := by ring
      linarith [Complex.re_le_norm z]
    calc v ^ (z.re - 1)
        ≤ v ^ (‖z₀‖ + 1) := Real.rpow_le_rpow_of_exponent_le hv.1.le hre_le
      _ ≤ a ^ (‖z₀‖ + 1) := Real.rpow_le_rpow hv_pos.le hv.2.le (by positivity)
  have hF_int : Integrable (F z₀) (volume.restrict (Set.Ioo 1 a)) := by
    refine (hk_int.norm.const_mul (a ^ (‖z₀‖ + 1))).mono' (hmeas_F z₀) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
    dsimp only [F]
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right
      (hcpow_le z₀ (Metric.mem_ball_self zero_lt_one) v hv) (norm_nonneg _)
  have hbound : ∀ᵐ v ∂(volume.restrict (Set.Ioo 1 a)), ∀ z ∈ Metric.ball z₀ 1,
      ‖F' z v‖ ≤ M * ‖vLineKernel θ n v‖ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv z hz
    have hv_pos : 0 < v := zero_lt_one.trans hv.1
    have hlog_eq : Complex.log (v : ℂ) = ((Real.log v : ℝ) : ℂ) :=
      (Complex.ofReal_log hv_pos.le).symm
    have hlog_le : ‖Complex.log (v : ℂ)‖ ≤ Real.log a := by
      rw [hlog_eq, Complex.norm_real, Real.norm_of_nonneg (Real.log_nonneg hv.1.le)]
      exact Real.log_le_log hv_pos hv.2.le
    dsimp only [F', M]
    rw [norm_mul, norm_mul]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul hlog_le (hcpow_le z hz v hv) (norm_nonneg _) hlog_a_nn) (norm_nonneg _)
  have hderiv : ∀ᵐ v ∂(volume.restrict (Set.Ioo 1 a)), ∀ z ∈ Metric.ball z₀ 1,
      HasDerivAt (fun w ↦ F w v) (F' z v) z := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv z _
    have hv_ne : (v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (zero_lt_one.trans hv.1).ne'
    have h1 : HasDerivAt (fun w : ℂ ↦ w - 1) 1 z := (hasDerivAt_id z).sub_const 1
    have h2 : HasDerivAt (fun w : ℂ ↦ (v : ℂ) ^ (w - 1))
        ((v : ℂ) ^ (z - 1) * Complex.log (v : ℂ) * 1) z :=
      h1.const_cpow (Or.inl hv_ne)
    simpa [F, F', mul_comm, mul_left_comm, mul_assoc] using h2.mul_const (vLineKernel θ n v)
  have hhas := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds z₀ zero_lt_one)
    (Filter.Eventually.of_forall hmeas_F) hF_int hmeas_F' hbound
    (hk_int.norm.const_mul M) hderiv
  exact hhas.2.differentiableAt

private lemma analyticOnNhd_mellinSymbolExt_compl_negNat {θ : ℝ} (hθ₀ : 0 < θ)
    (hθ₁ : θ < Real.pi / 2) (n : ℤ) (α : ℂ) :
    AnalyticOnNhd ℂ (mellinSymbolExt θ n α) {z : ℂ | ∀ m : ℕ, z ≠ -(m : ℂ)} := by
  intro z₀ hz₀
  have hdelta : ∃ δ : ℝ, 0 < δ ∧ ∀ m : ℕ, δ ≤ ‖z₀ + (m : ℂ)‖ := by
    let N : ℕ := Nat.ceil ‖z₀‖ + 1
    have hfin : ∀ s : Finset ℕ, ∃ δ : ℝ, 0 < δ ∧ ∀ m ∈ s, δ ≤ ‖z₀ + (m : ℂ)‖ := by
      intro s
      induction s using Finset.induction_on with
      | empty => exact ⟨1, zero_lt_one, fun _ h ↦ absurd h (Finset.notMem_empty _)⟩
      | @insert a s _ ih =>
        obtain ⟨δ, hδ, hle⟩ := ih
        have hne : z₀ + (a : ℂ) ≠ 0 := by
          intro h0; exact hz₀ a (eq_neg_of_add_eq_zero_left h0)
        refine ⟨min δ ‖z₀ + (a : ℂ)‖, lt_min hδ (norm_pos_iff.mpr hne), fun m hm ↦ ?_⟩
        rcases Finset.mem_insert.mp hm with rfl | hms
        · exact min_le_right _ _
        · exact (min_le_left _ _).trans (hle m hms)
    obtain ⟨δ, hδ, hle⟩ := hfin (Finset.range N)
    refine ⟨min δ 1, lt_min hδ zero_lt_one, fun m ↦ ?_⟩
    by_cases hm : m < N
    · exact (min_le_left _ _).trans (hle m (Finset.mem_range.mpr hm))
    · push Not at hm
      have hge1 : (1 : ℝ) ≤ ‖z₀ + (m : ℂ)‖ := by
        have hceil : ‖z₀‖ + 1 ≤ (m : ℝ) := by
          have h1 : ‖z₀‖ ≤ (Nat.ceil ‖z₀‖ : ℝ) := Nat.le_ceil _
          have h2 : (N : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
          simp only [N, Nat.cast_add, Nat.cast_one] at h2
          linarith
        have htr : (m : ℝ) ≤ ‖z₀ + (m : ℂ)‖ + ‖z₀‖ := by
          have h := norm_add_le (z₀ + (m : ℂ)) (-z₀)
          rw [show z₀ + (m : ℂ) + -z₀ = (m : ℂ) by ring, norm_neg, Complex.norm_natCast] at h
          exact h
        linarith
      exact (min_le_right _ _).trans hge1
  obtain ⟨δ, hδ_pos, hδ⟩ := hdelta
  have hsum_diff : DifferentiableOn ℂ (fun z : ℂ ↦ ∑' j : ℕ, phiTaylorCoeff θ n j / (z + j))
      (Metric.ball z₀ (δ / 2)) := by
    refine Complex.differentiableOn_tsum_of_summable_norm
      (u := fun j : ℕ ↦ ‖phiTaylorCoeff θ n j‖ / (δ / 2))
      ((summable_norm_phiTaylorCoeff hθ₀ hθ₁ n).div_const (δ / 2))
      (fun j ↦ ?_) Metric.isOpen_ball (fun j z hz ↦ ?_)
    · intro z hz
      have hne : z + (j : ℂ) ≠ 0 := by
        have h1 : δ / 2 ≤ ‖z + (j : ℂ)‖ := by
          have hd : ‖z - z₀‖ < δ / 2 := by simpa [dist_eq_norm] using Metric.mem_ball.mp hz
          have htr : ‖z₀ + (j : ℂ)‖ ≤ ‖z + (j : ℂ)‖ + ‖z₀ - z‖ := by
            simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using
              norm_add_le (z + (j : ℂ)) (z₀ - z)
          rw [norm_sub_rev] at htr
          linarith [hδ j]
        exact norm_ne_zero_iff.mp (by linarith)
      have hdenom : DifferentiableAt ℂ (fun w : ℂ ↦ w + (j : ℂ)) z :=
        differentiableAt_id.add (differentiableAt_const (j : ℂ))
      exact ((differentiableAt_const (phiTaylorCoeff θ n j)).div hdenom hne).differentiableWithinAt
    · have h1 : δ / 2 ≤ ‖z + (j : ℂ)‖ := by
        have hd : ‖z - z₀‖ < δ / 2 := by simpa [dist_eq_norm] using Metric.mem_ball.mp hz
        have htr : ‖z₀ + (j : ℂ)‖ ≤ ‖z + (j : ℂ)‖ + ‖z₀ - z‖ := by
          simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using
            norm_add_le (z + (j : ℂ)) (z₀ - z)
        rw [norm_sub_rev] at htr
        linarith [hδ j]
      rw [norm_div]
      exact div_le_div_of_nonneg_left (norm_nonneg _) (half_pos hδ_pos) h1
  have hsum_an : AnalyticAt ℂ (fun z : ℂ ↦ ∑' j : ℕ, phiTaylorCoeff θ n j / (z + j)) z₀ :=
    hsum_diff.analyticAt (Metric.ball_mem_nhds z₀ (half_pos hδ_pos))
  have hint_an : AnalyticAt ℂ (fun z : ℂ ↦
      ∫ v in Set.Ioo (1 : ℝ) (Real.sin θ)⁻¹, (v : ℂ) ^ (z - 1) * vLineKernel θ n v) z₀ :=
    (differentiable_integral_vLineKernel_Ioo hθ₀ hθ₁ n).analyticAt z₀
  have hinv_an : AnalyticAt ℂ (fun z : ℂ ↦ z⁻¹) z₀ :=
    analyticAt_id.inv (by simpa using hz₀ 0)
  rw [mellinSymbolExt_def]
  exact (hinv_an.add (analyticAt_const.mul hsum_an)).add (analyticAt_const.mul hint_an)

/-- `mellinSymbolExt θ n α` is complex-analytic on the complement of the real axis
`{z : ℂ | z.im ≠ 0}`. -/
theorem analyticOnNhd_mellinSymbolExt {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < Real.pi / 2)
    (n : ℤ) (α : ℂ) :
    AnalyticOnNhd ℂ (mellinSymbolExt θ n α) {z : ℂ | z.im ≠ 0} :=
  (analyticOnNhd_mellinSymbolExt_compl_negNat hθ₀ hθ₁ n α).mono fun z hz m hzm ↦ by
    have him := congrArg Complex.im hzm
    simp only [Complex.neg_im, Complex.natCast_im, neg_zero] at him
    exact hz him

/-- `mellinSymbolExt θ n α` is complex-analytic on the open right half-plane
`{z : ℂ | 0 < z.re}`. -/
theorem analyticOnNhd_mellinSymbolExt_re_pos {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < Real.pi / 2)
    (n : ℤ) (α : ℂ) :
    AnalyticOnNhd ℂ (mellinSymbolExt θ n α) {z : ℂ | 0 < z.re} :=
  (analyticOnNhd_mellinSymbolExt_compl_negNat hθ₀ hθ₁ n α).mono fun z hz m hzm ↦ by
    have hz_pos : 0 < z.re := hz
    have hre := congrArg Complex.re hzm
    simp only [Complex.neg_re, Complex.natCast_re] at hre
    have : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
    linarith

/-- On the open right half-plane `0 < z.re`, `mellinSymbolExt θ n α z` agrees with
`mellinSymbol θ n α (z + 1)`. -/
theorem mellinSymbolExt_eq_mellinSymbol {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < Real.pi / 2)
    (n : ℤ) (α : ℂ) {z : ℂ} (hz : 0 < z.re) :
    mellinSymbolExt θ n α z = mellinSymbol θ n α (z + 1) := by
  obtain ⟨hsin_pos, hsin_lt⟩ := sin_pos_and_lt_one hθ₀ hθ₁
  set a : ℝ := (Real.sin θ)⁻¹
  have ha_gt : 1 < a := (one_lt_inv₀ hsin_pos).mpr hsin_lt
  have ha_pos : 0 < a := zero_lt_one.trans ha_gt
  rw [mellinSymbolExt_apply, mellinSymbol_apply, add_sub_cancel_right]
  have hconv : MellinConvergent (vLineKernel θ n) z := by
    have h := mellinConvergent_vLineKernel hθ₀ hθ₁ n (s := z + 1) (by simp [hz])
    rwa [add_sub_cancel_right] at h
  have hdisj1 : Disjoint (Set.Ioc (0 : ℝ) 1) (Set.Ioo 1 a) :=
    Set.disjoint_iff_forall_ne.mpr fun x hx y hy _ ↦ by linarith [hx.2, hy.1]
  have hunion1 : Set.Ioc (0 : ℝ) 1 ∪ Set.Ioo 1 a = Set.Ioo 0 a := by
    ext v; simp only [Set.mem_union, Set.mem_Ioc, Set.mem_Ioo]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨h1, h2.trans_lt ha_gt⟩
      · exact ⟨zero_lt_one.trans h1, h2⟩
    · rintro ⟨h1, h2⟩
      rcases le_or_gt v 1 with hle | hgt
      · exact Or.inl ⟨h1, hle⟩
      · exact Or.inr ⟨hgt, h2⟩
  have hdisj2 : Disjoint (Set.Ioo (0 : ℝ) a) (Set.Ici a) :=
    Set.disjoint_iff_forall_ne.mpr fun x hx y hy _ ↦ by linarith [hx.2, Set.mem_Ici.mp hy]
  have hunion2 : Set.Ioo (0 : ℝ) a ∪ Set.Ici a = Set.Ioi 0 := by
    ext v; simp only [Set.mem_union, Set.mem_Ioo, Set.mem_Ici, Set.mem_Ioi]
    constructor
    · rintro (⟨h1, _⟩ | h)
      · exact h1
      · exact ha_pos.trans_le h
    · intro hv
      rcases lt_or_ge v a with hlt | hge
      · exact Or.inl ⟨hv, hlt⟩
      · exact Or.inr hge
  have hint_Ioo : IntegrableOn (fun v : ℝ ↦ (v : ℂ) ^ (z - 1) • vLineKernel θ n v)
      (Set.Ioo 0 a) := hconv.mono_set Set.Ioo_subset_Ioi_self
  have hint_Ioc : IntegrableOn (fun v : ℝ ↦ (v : ℂ) ^ (z - 1) • vLineKernel θ n v)
      (Set.Ioc 0 1) := hconv.mono_set Set.Ioc_subset_Ioi_self
  have hint_Ioo1 : IntegrableOn (fun v : ℝ ↦ (v : ℂ) ^ (z - 1) • vLineKernel θ n v)
      (Set.Ioo 1 a) := hconv.mono_set (fun v hv ↦ zero_lt_one.trans hv.1)
  have hint_Ici : IntegrableOn (fun v : ℝ ↦ (v : ℂ) ^ (z - 1) • vLineKernel θ n v)
      (Set.Ici a) := hconv.mono_set (Set.Ici_subset_Ioi.mpr ha_pos)
  have hzero_Ici : (∫ v in Set.Ici a, (v : ℂ) ^ (z - 1) • vLineKernel θ n v) = 0 :=
    MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun v hv ↦ by
      have hv_ge : (Real.sin θ)⁻¹ ≤ v := Set.mem_Ici.mp hv
      have hk0 : vLineKernel θ n v = 0 := by
        rw [vLineKernel_apply]
        split_ifs with h1 h2
        · exfalso; linarith [h1.2]
        · exfalso; linarith [h2.2]
        · rfl
      rw [hk0, smul_zero]
  have hsplit : mellin (vLineKernel θ n) z =
      (∫ v in Set.Ioc (0 : ℝ) 1, (v : ℂ) ^ (z - 1) * vLineKernel θ n v) +
      (∫ v in Set.Ioo (1 : ℝ) a, (v : ℂ) ^ (z - 1) * vLineKernel θ n v) := by
    rw [mellin, ← hunion2,
      MeasureTheory.setIntegral_union hdisj2 measurableSet_Ici hint_Ioo hint_Ici,
      hzero_Ici, add_zero, ← hunion1,
      MeasureTheory.setIntegral_union hdisj1 measurableSet_Ioo hint_Ioc hint_Ioo1]
    simp only [smul_eq_mul]
  have hIoc_eq : (∫ v in Set.Ioc (0 : ℝ) 1, (v : ℂ) ^ (z - 1) * vLineKernel θ n v) =
      ∑' j : ℕ, phiTaylorCoeff θ n j / (z + j) := by
    have hcongr : EqOn (fun v : ℝ ↦ (v : ℂ) ^ (z - 1) * vLineKernel θ n v)
        (fun v : ℝ ↦ ∑' j : ℕ, phiTaylorCoeff θ n j * (v : ℂ) ^ (z + (j : ℂ) - 1))
        (Set.Ioc 0 1) := fun v hv ↦ by
      dsimp only
      have hv_ne : (v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv.1.ne'
      have hnorm_v : ‖(v : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real, Real.norm_of_nonneg hv.1.le]; exact hv.2
      rw [← phiComplex_eq_vLineKernel_on_Ioc hθ₀ hθ₁ n hv.1 hv.2,
        ← (hasSum_phiTaylorCoeff_mul_pow hθ₀ hθ₁ n hnorm_v).tsum_eq,
        ← tsum_mul_left]
      congr 1; ext j
      rw [show z + (j : ℂ) - 1 = (z - 1) + (j : ℂ) by ring,
        Complex.cpow_add _ _ hv_ne, Complex.cpow_natCast]
      ring
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioc hcongr]
    have hmeas_j : ∀ j : ℕ, AEStronglyMeasurable
        (fun v : ℝ ↦ phiTaylorCoeff θ n j * (v : ℂ) ^ (z + (j : ℂ) - 1))
        (volume.restrict (Set.Ioc 0 1)) := fun j ↦ by
      refine continuousOn_const.aestronglyMeasurable measurableSet_Ioc |>.mul ?_
      refine ContinuousOn.aestronglyMeasurable (fun v hv ↦ ?_) measurableSet_Ioc
      exact (Complex.continuousAt_ofReal_cpow_const v _ (Or.inr hv.1.ne')).continuousWithinAt
    have hrpow_int : IntegrableOn (fun v : ℝ ↦ v ^ (z.re - 1)) (Set.Ioc 0 1) :=
      (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) (r := z.re - 1)
        (by linarith)).1
    have hlintegral_ne :
        (∑' j : ℕ, ∫⁻ v in Set.Ioc (0 : ℝ) 1,
          ‖phiTaylorCoeff θ n j * (v : ℂ) ^ (z + (j : ℂ) - 1)‖ₑ) ≠ ⊤ := by
      have hle_term : ∀ j : ℕ,
          (∫⁻ v in Set.Ioc (0 : ℝ) 1,
            ‖phiTaylorCoeff θ n j * (v : ℂ) ^ (z + (j : ℂ) - 1)‖ₑ) ≤
          ENNReal.ofReal (‖phiTaylorCoeff θ n j‖ * ∫ v in Set.Ioc (0 : ℝ) 1, v ^ (z.re - 1)) := by
        intro j
        have hdom_j : IntegrableOn (fun v : ℝ ↦ ‖phiTaylorCoeff θ n j‖ * v ^ (z.re - 1))
            (Set.Ioc 0 1) := hrpow_int.const_mul _
        have hle_ae : ∀ᵐ (v : ℝ) ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)),
            ‖phiTaylorCoeff θ n j * (v : ℂ) ^ (z + (j : ℂ) - 1)‖ₑ ≤
            ENNReal.ofReal (‖phiTaylorCoeff θ n j‖ * v ^ (z.re - 1)) := by
          filter_upwards [ae_restrict_mem (μ := volume) (s := Set.Ioc (0 : ℝ) 1) measurableSet_Ioc]
            with v hv
          rw [← ofReal_norm]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hv.1]
          have hre_ge : z.re - 1 ≤ (z + (j : ℂ) - 1).re := by simp
          exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_ge hv.1 hv.2 hre_ge) (norm_nonneg _)
        calc (∫⁻ v in Set.Ioc (0 : ℝ) 1,
                ‖phiTaylorCoeff θ n j * (v : ℂ) ^ (z + (j : ℂ) - 1)‖ₑ)
            ≤ ∫⁻ v in Set.Ioc (0 : ℝ) 1,
                ENNReal.ofReal (‖phiTaylorCoeff θ n j‖ * v ^ (z.re - 1)) :=
              MeasureTheory.lintegral_mono_ae hle_ae
          _ = ENNReal.ofReal (∫ v in Set.Ioc (0 : ℝ) 1,
                ‖phiTaylorCoeff θ n j‖ * v ^ (z.re - 1)) := by
              rw [MeasureTheory.ofReal_integral_eq_lintegral_ofReal hdom_j
                (by filter_upwards [ae_restrict_mem (μ := volume) (s := Set.Ioc (0 : ℝ) 1)
                      measurableSet_Ioc] with v hv
                    exact mul_nonneg (norm_nonneg _) (Real.rpow_nonneg hv.1.le _))]
          _ = ENNReal.ofReal (‖phiTaylorCoeff θ n j‖ *
                ∫ v in Set.Ioc (0 : ℝ) 1, v ^ (z.re - 1)) := by
              rw [MeasureTheory.integral_const_mul]
      refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hle_term)
      have hI_nn : 0 ≤ ∫ v in Set.Ioc (0 : ℝ) 1, v ^ (z.re - 1) :=
        MeasureTheory.setIntegral_nonneg measurableSet_Ioc fun v hv ↦
          Real.rpow_nonneg hv.1.le _
      rw [← ENNReal.ofReal_tsum_of_nonneg
        (fun j ↦ mul_nonneg (norm_nonneg _) hI_nn)
        ((summable_norm_phiTaylorCoeff hθ₀ hθ₁ n).mul_right _)]
      exact ENNReal.ofReal_ne_top
    rw [MeasureTheory.integral_tsum hmeas_j hlintegral_ne]
    congr 1; ext j
    rw [MeasureTheory.integral_const_mul]
    have hmel := (hasMellin_one_Ioc (s := z + (j : ℂ)) (by simp; linarith)).2
    rw [mellin] at hmel
    have hind : (∫ v in Set.Ioi (0 : ℝ), (v : ℂ) ^ (z + (j : ℂ) - 1) •
        Set.indicator (Set.Ioc 0 1) (fun _ : ℝ ↦ (1 : ℂ)) v) =
        ∫ v in Set.Ioc (0 : ℝ) 1, (v : ℂ) ^ (z + (j : ℂ) - 1) := by
      have hcongr2 : EqOn (fun v : ℝ ↦ (v : ℂ) ^ (z + (j : ℂ) - 1) •
          Set.indicator (Set.Ioc 0 1) (fun _ : ℝ ↦ (1 : ℂ)) v)
          (Set.indicator (Set.Ioc 0 1) (fun v : ℝ ↦ (v : ℂ) ^ (z + (j : ℂ) - 1))) (Set.Ioi 0) :=
        fun v _ ↦ by
          by_cases hv : v ∈ Set.Ioc (0 : ℝ) 1
          · simp [Set.indicator_of_mem hv]
          · simp [Set.indicator_of_notMem hv]
      rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hcongr2,
        MeasureTheory.integral_indicator measurableSet_Ioc,
        MeasureTheory.Measure.restrict_restrict measurableSet_Ioc,
        Set.inter_eq_left.mpr Set.Ioc_subset_Ioi_self]
    change (∫ v in Set.Ioi (0 : ℝ), (v : ℂ) ^ (z + (j : ℂ) - 1) •
        Set.indicator (Set.Ioc 0 1) (fun _ : ℝ ↦ (1 : ℂ)) v) = 1 / (z + (j : ℂ)) at hmel
    rw [hind] at hmel
    rw [hmel, mul_one_div]
  rw [hsplit, hIoc_eq]
  ring

/-- Schwarz reflection / conjugation symmetry of `mellinSymbolExt`:
`conj (mellinSymbolExt θ n α (conj z)) = mellinSymbolExt θ (-n) (conj α) z`. -/
theorem mellinSymbolExt_conj {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < Real.pi / 2)
    (n : ℤ) (α : ℂ) (z : ℂ) :
    starRingEnd ℂ (mellinSymbolExt θ n α (starRingEnd ℂ z)) =
      mellinSymbolExt θ (-n) (starRingEnd ℂ α) z := by
  rw [mellinSymbolExt_apply, mellinSymbolExt_apply]
  simp only [map_add, map_mul, map_inv₀, Complex.conj_conj]
  have hsum_conj : starRingEnd ℂ (∑' j : ℕ, phiTaylorCoeff θ n j / (starRingEnd ℂ z + (j : ℂ))) =
      ∑' j : ℕ, phiTaylorCoeff θ (-n) j / (z + (j : ℂ)) := by
    change Complex.conjCLE (∑' j : ℕ, phiTaylorCoeff θ n j / (starRingEnd ℂ z + (j : ℂ))) = _
    rw [Complex.conjCLE.map_tsum]
    congr 1; ext j
    change starRingEnd ℂ (phiTaylorCoeff θ n j / (starRingEnd ℂ z + (j : ℂ))) = _
    rw [map_div₀, map_add, Complex.conj_conj, map_natCast, phiTaylorCoeff_conj hθ₀ hθ₁ n j]
  have hint_conj : starRingEnd ℂ
      (∫ v in Set.Ioo (1 : ℝ) (Real.sin θ)⁻¹, (v : ℂ) ^ (starRingEnd ℂ z - 1) * vLineKernel θ n v) =
      ∫ v in Set.Ioo (1 : ℝ) (Real.sin θ)⁻¹, (v : ℂ) ^ (z - 1) * vLineKernel θ (-n) v := by
    change Complex.conjCLE
      (∫ v in Set.Ioo (1 : ℝ) (Real.sin θ)⁻¹,
        (v : ℂ) ^ (starRingEnd ℂ z - 1) * vLineKernel θ n v) = _
    rw [← Complex.conjCLE.integral_comp_comm]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun v hv ↦ ?_
    have hv_pos : 0 < v := zero_lt_one.trans hv.1
    change starRingEnd ℂ ((v : ℂ) ^ (starRingEnd ℂ z - 1) * vLineKernel θ n v) = _
    rw [map_mul]
    have hpow_conj : starRingEnd ℂ ((v : ℂ) ^ (starRingEnd ℂ z - 1)) = (v : ℂ) ^ (z - 1) := by
      have harg : (v : ℂ).arg ≠ Real.pi := by
        intro h; rw [Complex.arg_eq_pi_iff] at h; simp at h; linarith
      have h := Complex.cpow_conj (v : ℂ) (starRingEnd ℂ z - 1) harg
      simp only [Complex.conj_ofReal, map_sub, Complex.conj_conj, map_one] at h
      exact h.symm
    have hk_conj : starRingEnd ℂ (vLineKernel θ n v) = vLineKernel θ (-n) v := by
      have hnot1 : ¬ (0 < v ∧ v ≤ 1) := fun h ↦ not_lt_of_ge h.2 hv.1
      have hmem2 : 1 < v ∧ v < (Real.sin θ)⁻¹ := hv
      rw [vLineKernel_apply, vLineKernel_apply,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hnot1),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hnot1),
        ite_eq_left_iff.mpr (fun h ↦ absurd hmem2 h),
        ite_eq_left_iff.mpr (fun h ↦ absurd hmem2 h)]
      rw [map_div₀, Complex.conj_ofReal, map_add, map_mul, map_zpow₀, map_neg, map_one,
        ← Complex.exp_conj, ← Complex.exp_conj,
        map_mul, map_mul, map_mul, map_mul,
        Complex.conj_I, map_intCast, Complex.conj_ofReal, Complex.conj_ofReal]
      have hneg1 : (-1 : ℂ) ^ n = (-1 : ℂ) ^ (-n) := by
        rw [zpow_neg, ← inv_zpow, inv_neg, inv_one]
      rw [hneg1]
      congr 2
      · congr 1; push_cast; ring
      · congr 1; push_cast; ring
    rw [hpow_conj, hk_conj]
  rw [hsum_conj, hint_conj]

/-- Upper-half-plane tail bound for the meromorphic Taylor series of the $(0, 1]$ kernel:
for `0 < θ < π / 2`, `n : ℤ`, and `0 < z.im`,
`‖(∑' j, phiTaylorCoeff θ n j / (z + j)) - phiComplex θ n 1 / z‖ ≤ C / (‖z‖ * z.im)`. -/
theorem phiTaylorSeries_asymp {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < Real.pi / 2) (n : ℤ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, 0 < z.im →
      ‖(∑' j : ℕ, phiTaylorCoeff θ n j / (z + (j : ℂ))) - phiComplex θ n 1 / z‖ ≤
        C / (‖z‖ * z.im) := by
  refine ⟨∑' j : ℕ, (j : ℝ) * ‖phiTaylorCoeff θ n j‖,
    tsum_nonneg fun j ↦ mul_nonneg (Nat.cast_nonneg j) (norm_nonneg _), fun z hz ↦ ?_⟩
  have hz_ne : z ≠ 0 := by
    intro h0; rw [h0, Complex.zero_im] at hz; exact lt_irrefl 0 hz
  have hzj_ge : ∀ j : ℕ, z.im ≤ ‖z + (j : ℂ)‖ := fun j ↦ by
    have him : (z + (j : ℂ)).im = z.im := by simp
    calc z.im = |(z + (j : ℂ)).im| := by rw [him, abs_of_pos hz]
      _ ≤ ‖z + (j : ℂ)‖ := Complex.abs_im_le_norm _
  have hzj_ne : ∀ j : ℕ, z + (j : ℂ) ≠ 0 := fun j ↦ norm_ne_zero_iff.mp (by linarith [hzj_ge j])
  have hsum1 : Summable (fun j : ℕ ↦ phiTaylorCoeff θ n j / (z + (j : ℂ))) := by
    refine Summable.of_norm_bounded (g := fun j : ℕ ↦ ‖phiTaylorCoeff θ n j‖ / z.im)
      ((summable_norm_phiTaylorCoeff hθ₀ hθ₁ n).div_const z.im) fun j ↦ ?_
    rw [norm_div]
    exact div_le_div_of_nonneg_left (norm_nonneg _) hz (hzj_ge j)
  have hsum2 : Summable (fun j : ℕ ↦ phiTaylorCoeff θ n j / z) := by
    refine Summable.of_norm_bounded (g := fun j : ℕ ↦ ‖phiTaylorCoeff θ n j‖ / ‖z‖)
      ((summable_norm_phiTaylorCoeff hθ₀ hθ₁ n).div_const ‖z‖) fun j ↦ ?_
    rw [norm_div]
  have htsum_phi : (∑' j : ℕ, phiTaylorCoeff θ n j / z) = phiComplex θ n 1 / z := by
    rw [← tsum_phiTaylorCoeff_eq_phiComplex_one hθ₀ hθ₁ n, tsum_div_const]
  rw [← htsum_phi, ← hsum1.tsum_sub hsum2]
  have hdom : Summable (fun j : ℕ ↦ ((j : ℝ) * ‖phiTaylorCoeff θ n j‖) / (‖z‖ * z.im)) :=
    (summable_mul_norm_phiTaylorCoeff hθ₀ hθ₁ n).div_const (‖z‖ * z.im)
  have hterm : ∀ j : ℕ,
      ‖phiTaylorCoeff θ n j / (z + (j : ℂ)) - phiTaylorCoeff θ n j / z‖ ≤
        ((j : ℝ) * ‖phiTaylorCoeff θ n j‖) / (‖z‖ * z.im) := fun j ↦ by
    have halg : phiTaylorCoeff θ n j / (z + (j : ℂ)) - phiTaylorCoeff θ n j / z =
        -(((j : ℂ) * phiTaylorCoeff θ n j) / (z * (z + (j : ℂ)))) := by
      field_simp [hz_ne, hzj_ne j]
      ring
    rw [halg, norm_neg, norm_div, norm_mul, norm_mul, Complex.norm_natCast]
    exact div_le_div_of_nonneg_left (mul_nonneg (Nat.cast_nonneg j) (norm_nonneg _))
      (mul_pos (norm_pos_iff.mpr hz_ne) hz)
      (mul_le_mul_of_nonneg_left (hzj_ge j) (norm_nonneg z))
  calc ‖∑' j : ℕ, (phiTaylorCoeff θ n j / (z + (j : ℂ)) - phiTaylorCoeff θ n j / z)‖
      ≤ ∑' j : ℕ, ‖phiTaylorCoeff θ n j / (z + (j : ℂ)) - phiTaylorCoeff θ n j / z‖ :=
        norm_tsum_le_tsum_norm (hsum1.sub hsum2).norm
    _ ≤ ∑' j : ℕ, ((j : ℝ) * ‖phiTaylorCoeff θ n j‖) / (‖z‖ * z.im) :=
        Summable.tsum_le_tsum hterm (hsum1.sub hsum2).norm hdom
    _ = (∑' j : ℕ, (j : ℝ) * ‖phiTaylorCoeff θ n j‖) / (‖z‖ * z.im) := tsum_div_const

end AnalyticContinuation

end Papers.arxiv_2502_05128
