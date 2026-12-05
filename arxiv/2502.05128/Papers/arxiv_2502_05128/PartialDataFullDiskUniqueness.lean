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

public import Papers.arxiv_2502_05128.PartialDataSymbolZeros

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Full-Disk Partial-Data Uniqueness and Mellin Regularity for Symmetric 2-Tensor Fields

This module proves the analytic regularity, vertical Mellin integrability, and full-disk channel
uniqueness theorems needed for Theorem 2.10 (`th:partial data recovery`) and unconditional Mellin
series recovery in `arXiv:2502.05128` under standard Lean axioms:

1. **Smoothness of angular Fourier coefficients**: `contDiff_tensorFourierA`,
   `contDiff_tensorFourierB`, `contDiff_tensorFourierC`, `contDiff_uPlus`, `contDiff_uMinusPlus`,
   `contDiff_uMinusMinus`.
2. **Vertical integrability of Mellin transforms**: `verticalIntegrable_mellin_of_contDiff_supp`.
3. **Full-disk channel uniqueness**: `eq_zero_of_channelIntegral_eqOn_Ioo`.
-/

public section

open MeasureTheory Set Filter Real Complex
open scoped Topology Interval ContDiff

namespace Papers.arxiv_2502_05128

section FourierSmoothness

private lemma contDiff_nat_intervalIntegral {a b : ℝ} :
    ∀ (k : ℕ) {G : ℝ × ℝ → ℂ}, ContDiff ℝ ∞ G →
      ContDiff ℝ k (fun r : ℝ ↦ ∫ β in a..b, G (β, r))
  | 0, G, hG => by
    rw [Nat.cast_zero, contDiff_zero]
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun r β ↦ G (β, r)) (hG.continuous.comp continuous_swap) a b
  | k + 1, G, hG => by
    let G' : ℝ × ℝ → ℂ := fun p ↦ fderiv ℝ G p (0, 1)
    have hG'_diff : ContDiff ℝ ∞ G' :=
      (ContinuousLinearMap.apply ℝ ℂ ((0 : ℝ), (1 : ℝ))).contDiff.comp (hG.fderiv_right (by simp))
    have hhasDeriv : ∀ r₀ : ℝ,
        HasDerivAt (fun r : ℝ ↦ ∫ β in a..b, G (β, r)) (∫ β in a..b, G' (β, r₀)) r₀ := fun r₀ ↦ by
      obtain ⟨M, hM⟩ :=
        (isCompact_uIcc.prod (isCompact_closedBall r₀ 1)).exists_bound_of_continuousOn
        hG'_diff.continuous.continuousOn
      exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (F := fun r β ↦ G (β, r)) (F' := fun r β ↦ G' (β, r))
        (x₀ := r₀) (s := Metric.ball r₀ 1) (a := a) (b := b) (μ := volume) (bound := fun _ ↦ M)
        (Metric.ball_mem_nhds r₀ zero_lt_one)
        (Filter.Eventually.of_forall fun r ↦
          (hG.continuous.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable)
        ((hG.continuous.comp (continuous_id.prodMk continuous_const)).intervalIntegrable a b)
        (hG'_diff.continuous.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun β hβ r hr ↦
          hM (β, r) ⟨Set.uIoc_subset_uIcc hβ, Metric.ball_subset_closedBall hr⟩)
        intervalIntegrable_const
        (Filter.Eventually.of_forall fun β _ r _ ↦
          (hG.differentiable (by simp) (β, r)).hasFDerivAt.comp_hasDerivAt r
            ((hasDerivAt_const r β).prodMk (hasDerivAt_id r)))).2
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
    refine ⟨fun r₀ ↦ (hhasDeriv r₀).differentiableAt, fun h ↦ by simp at h, ?_⟩
    rw [show deriv (fun r : ℝ ↦ ∫ β in a..b, G (β, r)) = fun r ↦ ∫ β in a..b, G' (β, r) from
      funext fun r₀ ↦ (hhasDeriv r₀).deriv]
    exact contDiff_nat_intervalIntegral k hG'_diff

private noncomputable def evalCompCLM (idx : Fin 2 → Fin 2) : SymmetricTensor 2 →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun T ↦ T.comp idx
      map_add' := fun T S ↦ T.comp_add S idx
      map_smul' := fun c T ↦ SymmetricTensor.comp_smul c T idx }
    1 fun T ↦ by
      change |T.comp idx| ≤ 1 * ‖T‖
      rw [one_mul, SymmetricTensor.comp_apply, ← SymmetricTensor.coe_toContinuousMultilinearMap]
      refine (T.toContinuousMultilinearMap.le_opNorm _).trans_eq ?_
      rw [SymmetricTensor.norm_toContinuousMultilinearMap]; simp [PiLp.norm_single]

private lemma contDiff_polarFourier_aux {f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor 2}
    (hf : ContDiff ℝ ∞ f) (idx : Fin 2 → Fin 2) (n : ℤ) :
    ContDiff ℝ ∞ (fun r : ℝ ↦ (1 / (2 * Real.pi) : ℝ) • ∫ β in (0 : ℝ)..(2 * Real.pi),
      ((f !₂[r * Real.cos β, r * Real.sin β]).comp idx : ℂ) *
        Complex.exp (-Complex.I * n * β)) := by
  have hpol : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ !₂[p.2 * Real.cos p.1, p.2 * Real.sin p.1]) := by
    have h : (fun p : ℝ × ℝ ↦ !₂[p.2 * Real.cos p.1, p.2 * Real.sin p.1]) =
        fun p : ℝ × ℝ ↦ (p.2 * Real.cos p.1) • EuclideanSpace.single 0 (1 : ℝ) +
          (p.2 * Real.sin p.1) • EuclideanSpace.single 1 (1 : ℝ) := by
      ext p i; fin_cases i <;> simp [EuclideanSpace.single]
    rw [h]; fun_prop
  have hexp : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ Complex.exp (-Complex.I * n * p.1)) :=
    ((Complex.contDiff_exp : ContDiff ℂ ∞ Complex.exp).restrict_scalars ℝ).comp
      ((contDiff_const (𝕜 := ℝ) (c := -Complex.I * (n : ℂ))).mul
        (Complex.ofRealCLM.contDiff.comp contDiff_fst))
  have hG : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦
      ((f !₂[p.2 * Real.cos p.1, p.2 * Real.sin p.1]).comp idx : ℂ) *
        Complex.exp (-Complex.I * n * p.1)) :=
    (Complex.ofRealCLM.contDiff.comp ((evalCompCLM idx).contDiff.comp (hf.comp hpol))).mul hexp
  exact (contDiff_infty.mpr fun k ↦ contDiff_nat_intervalIntegral k hG).const_smul
    (1 / (2 * Real.pi) : ℝ)

/-- Smoothness of $a_n(r)$ for $C^\infty$ symmetric $2$-tensor fields. -/
theorem contDiff_tensorFourierA {f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor 2}
    (hf : ContDiff ℝ ∞ f) (n : ℤ) : ContDiff ℝ ∞ (tensorFourierA f n) := by
  rw [tensorFourierA_def]; exact contDiff_polarFourier_aux hf ![0, 0] n

/-- Smoothness of $b_n(r)$ for $C^\infty$ symmetric $2$-tensor fields. -/
theorem contDiff_tensorFourierB {f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor 2}
    (hf : ContDiff ℝ ∞ f) (n : ℤ) : ContDiff ℝ ∞ (tensorFourierB f n) := by
  rw [tensorFourierB_def]; exact contDiff_polarFourier_aux hf ![0, 1] n

/-- Smoothness of $c_n(r)$ for $C^\infty$ symmetric $2$-tensor fields. -/
theorem contDiff_tensorFourierC {f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor 2}
    (hf : ContDiff ℝ ∞ f) (n : ℤ) : ContDiff ℝ ∞ (tensorFourierC f n) := by
  rw [tensorFourierC_def]; exact contDiff_polarFourier_aux hf ![1, 1] n

/-- Smoothness of $u^+_n = a_n + c_n$ for $C^\infty$ symmetric $2$-tensor fields. -/
theorem contDiff_uPlus {f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor 2}
    (hf : ContDiff ℝ ∞ f) (n : ℤ) : ContDiff ℝ ∞ (uPlus f n) := by
  rw [uPlus_def]; exact (contDiff_tensorFourierA hf n).add (contDiff_tensorFourierC hf n)

/-- Smoothness of $u^{-,+}_n = a_n - c_n + 2i b_n$ for $C^\infty$ symmetric $2$-tensor fields. -/
theorem contDiff_uMinusPlus {f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor 2}
    (hf : ContDiff ℝ ∞ f) (n : ℤ) : ContDiff ℝ ∞ (uMinusPlus f n) := by
  rw [uMinusPlus_def]
  exact ((contDiff_tensorFourierA hf n).sub (contDiff_tensorFourierC hf n)).add
    (contDiff_const.mul (contDiff_tensorFourierB hf n))

/-- Smoothness of $u^{-,-}_n = a_n - c_n - 2i b_n$ for $C^\infty$ symmetric $2$-tensor fields. -/
theorem contDiff_uMinusMinus {f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor 2}
    (hf : ContDiff ℝ ∞ f) (n : ℤ) : ContDiff ℝ ∞ (uMinusMinus f n) := by
  rw [uMinusMinus_def]
  exact ((contDiff_tensorFourierA hf n).sub (contDiff_tensorFourierC hf n)).sub
    (contDiff_const.mul (contDiff_tensorFourierB hf n))

end FourierSmoothness

section MellinIBPAndVerticalIntegrability

private lemma iteratedDeriv_eq_zero_of_ge {R₀ : ℝ} {u : ℝ → ℂ}
    (hu_supp : ∀ r : ℝ, R₀ ≤ r → u r = 0) :
    ∀ (k : ℕ), ContDiff ℝ k u → ∀ r : ℝ, R₀ ≤ r → iteratedDeriv k u r = 0
  | 0, _, r, hr => by simpa using hu_supp r hr
  | k + 1, hu, r, hr => by
    have hk : ContDiff ℝ k u := hu.of_le (by exact_mod_cast Nat.le_succ k)
    have hgt : ∀ x : ℝ, R₀ < x → deriv (iteratedDeriv k u) x = 0 := fun x hx ↦ by
      have hev : iteratedDeriv k u =ᶠ[𝓝 x] (fun _ : ℝ ↦ (0 : ℂ)) :=
        Filter.eventually_of_mem (Ioi_mem_nhds hx) fun y hy ↦
          iteratedDeriv_eq_zero_of_ge hu_supp k hk y (le_of_lt hy)
      rw [hev.deriv_eq, deriv_const']
    rw [iteratedDeriv_succ]
    rcases hr.eq_or_lt with rfl | hlt
    · have hcont : Continuous (deriv (iteratedDeriv k u)) := by
        rw [← iteratedDeriv_succ]; exact hu.continuous_iteratedDeriv (k + 1) le_rfl
      have htend : Tendsto (deriv (iteratedDeriv k u)) (𝓝[>] R₀)
          (𝓝 (deriv (iteratedDeriv k u) R₀)) :=
        hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have htend0 : Tendsto (deriv (iteratedDeriv k u)) (𝓝[>] R₀) (𝓝 0) :=
        tendsto_const_nhds.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun x hx ↦
          (hgt x hx).symm)
      exact tendsto_nhds_unique htend htend0
    · exact hgt r hlt

private lemma continuousOn_ofReal_cpow_Icc {R₀ : ℝ} {w : ℂ} (hw : 0 < w.re) :
    ContinuousOn (fun r : ℝ ↦ (r : ℂ) ^ w) (Set.Icc 0 R₀) := by
  have hw_ne : w ≠ 0 := fun h0 ↦ by rw [h0] at hw; simp at hw
  intro r hr
  rcases hr.1.eq_or_lt with rfl | hpos
  · rw [ContinuousWithinAt, Complex.ofReal_zero, Complex.zero_cpow hw_ne, Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 (Real.rpow_pos_of_pos hε w.re⁻¹)),
      self_mem_nhdsWithin] with x hx hxm
    simp only [dist_zero_right]
    rcases hxm.1.eq_or_lt with rfl | hxpos
    · simpa [Complex.zero_cpow hw_ne] using hε
    · rw [Complex.norm_cpow_eq_rpow_re_of_pos hxpos]
      have hxlt : x < ε ^ w.re⁻¹ := by
        have h1 : |x| < ε ^ w.re⁻¹ := by simpa [Real.dist_eq] using Metric.mem_ball.mp hx
        rwa [abs_of_pos hxpos] at h1
      calc x ^ w.re < (ε ^ w.re⁻¹) ^ w.re := Real.rpow_lt_rpow hxpos.le hxlt hw
        _ = ε := by rw [← Real.rpow_mul hε.le, inv_mul_cancel₀ hw.ne', Real.rpow_one]
  · exact (Complex.continuousAt_ofReal_cpow_const r w (Or.inr hpos.ne')).continuousWithinAt

private lemma hasDerivAt_ofReal_const_cpow {r : ℝ} (hr : 0 < r) (z : ℂ) :
    HasDerivAt (fun w : ℂ ↦ (r : ℂ) ^ w) ((r : ℂ) ^ z * (Real.log r : ℂ)) z := by
  have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hfun : (fun w : ℂ ↦ (r : ℂ) ^ w) = fun w : ℂ ↦ Complex.exp ((Real.log r : ℂ) * w) := by
    ext w; rw [Complex.cpow_def_of_ne_zero hr_ne, Complex.ofReal_log hr.le]
  have hd : HasDerivAt (fun w : ℂ ↦ Complex.exp ((Real.log r : ℂ) * w))
      (Complex.exp ((Real.log r : ℂ) * z) * ((Real.log r : ℂ) * 1)) z :=
    ((hasDerivAt_id z).const_mul (Real.log r : ℂ)).cexp
  have hval : Complex.exp ((Real.log r : ℂ) * z) = (r : ℂ) ^ z :=
    (congrFun hfun z).symm
  rw [← hfun, hval, mul_one] at hd
  exact hd

private lemma contDiff_one_iteratedDeriv {u : ℝ → ℂ} :
    ∀ (N : ℕ), ContDiff ℝ (↑(N + 1) : WithTop ℕ∞) u → ContDiff ℝ 1 (iteratedDeriv N u)
  | 0, hu => by simpa using hu
  | N + 1, hu => by
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv] at hu
    rw [iteratedDeriv_succ']
    exact contDiff_one_iteratedDeriv N hu.2.2

private lemma intervalIntegral_cpow_mul_eq_ibp {R₀ : ℝ} (hR₀ : 0 < R₀) {v : ℝ → ℂ}
    (hv_diff : ContDiff ℝ 1 v) (hv_R₀ : v R₀ = 0) {w : ℂ} (hw : 0 < w.re) :
    (∫ r in (0 : ℝ)..R₀, (r : ℂ) ^ (w - 1) * v r) =
      -w⁻¹ * ∫ r in (0 : ℝ)..R₀, (r : ℂ) ^ w * deriv v r := by
  have hw_ne : w ≠ 0 := fun h0 ↦ by rw [h0] at hw; simp at hw
  have hu_cont : ContinuousOn (fun r : ℝ ↦ (r : ℂ) ^ w / w) [[0, R₀]] := by
    rw [Set.uIcc_of_le hR₀.le]; exact (continuousOn_ofReal_cpow_Icc hw).div_const w
  have hu_deriv : ∀ r ∈ Set.Ioo (min 0 R₀) (max 0 R₀),
      HasDerivAt (fun x : ℝ ↦ (x : ℂ) ^ w / w) ((r : ℂ) ^ (w - 1)) r := fun r hr ↦ by
    have hr_pos : 0 < r := by rw [min_eq_left hR₀.le] at hr; exact hr.1
    have h1 : HasDerivAt (fun x : ℝ ↦ (x : ℂ) ^ w) (w * (r : ℂ) ^ (w - 1)) r := by
      have h2 := ((hasDerivAt_id (r : ℂ)).cpow_const (c := w)
        (Or.inl (by simpa using hr_pos))).comp_ofReal
      simpa [mul_one] using h2
    simpa [mul_div_cancel_left₀ _ hw_ne] using h1.div_const w
  have hu'_int : IntervalIntegrable (fun r : ℝ ↦ (r : ℂ) ^ (w - 1)) volume 0 R₀ := by
    refine (intervalIntegral.intervalIntegrable_rpow' (r := w.re - 1) (by linarith)).mono_fun ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable (fun r hr ↦ ?_) measurableSet_uIoc
      rw [Set.uIoc_of_le hR₀.le] at hr
      exact (Complex.continuousAt_ofReal_cpow_const r (w - 1) (Or.inr hr.1.ne')).continuousWithinAt
    · filter_upwards [ae_restrict_mem measurableSet_uIoc] with r hr
      rw [Set.uIoc_of_le hR₀.le] at hr
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hr.1, Complex.sub_re, Complex.one_re,
        Real.norm_of_nonneg (Real.rpow_nonneg hr.1.le _)]
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    hu_cont hv_diff.continuous.continuousOn hu_deriv
    (fun r _ ↦ (hv_diff.differentiable one_ne_zero r).hasDerivAt) hu'_int
    ((hv_diff.continuous_deriv le_rfl).intervalIntegrable 0 R₀)
  rw [hv_R₀, mul_zero, Complex.ofReal_zero, Complex.zero_cpow hw_ne, zero_div, zero_mul, sub_zero]
    at hibp
  have h1 : (∫ r in (0 : ℝ)..R₀, (r : ℂ) ^ w / w * deriv v r) =
      w⁻¹ * ∫ r in (0 : ℝ)..R₀, (r : ℂ) ^ w * deriv v r := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun r _ ↦ by ring
  rw [h1] at hibp; linear_combination hibp

private lemma mellin_eq_ibp_iteratedDeriv {R₀ : ℝ} (hR₀ : 0 < R₀) {u : ℝ → ℂ} :
    ∀ (N : ℕ), ContDiff ℝ N u → (∀ r : ℝ, R₀ ≤ r → u r = 0) →
      ∀ {z : ℂ}, 0 < z.re →
        mellin u (z + 1) =
          (-1 : ℂ) ^ N / (∏ j ∈ Finset.range N, (z + 1 + (j : ℂ))) *
            ∫ r in (0 : ℝ)..R₀, (r : ℂ) ^ (z + (N : ℂ)) * iteratedDeriv N u r
  | 0, _, hu_supp, z, _ => by
    simp only [pow_zero, Finset.range_zero, Finset.prod_empty, div_one, one_mul,
      Nat.cast_zero, add_zero, iteratedDeriv_zero]
    rw [mellin, add_sub_cancel_right, intervalIntegral.integral_of_le hR₀.le]
    have heq : (∫ r in Set.Ioi (0 : ℝ), (r : ℂ) ^ z • u r) =
        ∫ r in Set.Ioc (0 : ℝ) R₀, (r : ℂ) ^ z • u r := by
      rw [← MeasureTheory.integral_indicator measurableSet_Ioi,
        ← MeasureTheory.integral_indicator measurableSet_Ioc]
      congr 1; ext r
      by_cases hr0 : 0 < r
      · by_cases hrR : r ≤ R₀
        · simp [hr0, hrR]
        · push Not at hrR; simp [hr0, hrR.not_ge, hu_supp r hrR.le]
      · simp [hr0]
    rw [heq]; simp only [smul_eq_mul]
  | N + 1, hu_diff, hu_supp, z, hz => by
    have hN : ContDiff ℝ N u := hu_diff.of_le (by exact_mod_cast Nat.le_succ N)
    have hih := mellin_eq_ibp_iteratedDeriv hR₀ N hN hu_supp hz
    have hw : 0 < (z + 1 + (N : ℂ)).re := by
      simp only [Complex.add_re, Complex.one_re, Complex.natCast_re]; positivity
    have hibp := intervalIntegral_cpow_mul_eq_ibp hR₀ (contDiff_one_iteratedDeriv N hu_diff)
      (iteratedDeriv_eq_zero_of_ge hu_supp N hN R₀ le_rfl) hw
    have hexp2 : z + 1 + (N : ℂ) = z + ((N + 1 : ℕ) : ℂ) := by push_cast; ring
    rw [show z + 1 + (N : ℂ) - 1 = z + (N : ℂ) by ring, hexp2, ← iteratedDeriv_succ] at hibp
    rw [hih, hibp, Finset.prod_range_succ, pow_succ, div_eq_mul_inv, div_eq_mul_inv, mul_inv, hexp2]
    ring

private lemma rpow_mul_abs_log_le {r δ : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) (hδ : 0 < δ) :
    r ^ δ * |Real.log r| ≤ 2 / δ := by
  rw [abs_of_nonpos (Real.log_nonpos hr0.le hr1)]
  have hlog_le : Real.log (r ^ (-(δ / 2))) ≤ r ^ (-(δ / 2)) :=
    (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hr0 _)).trans (by linarith)
  rw [Real.log_rpow hr0] at hlog_le
  have hneg_log : -Real.log r ≤ (2 / δ) * r ^ (-(δ / 2)) := by
    have hmul := mul_le_mul_of_nonneg_left hlog_le (by positivity : 0 ≤ 2 / δ)
    have hlhs : 2 / δ * (-(δ / 2) * Real.log r) = -Real.log r := by field_simp [hδ.ne']
    linarith
  calc r ^ δ * (-Real.log r)
      ≤ r ^ δ * ((2 / δ) * r ^ (-(δ / 2))) :=
        mul_le_mul_of_nonneg_left hneg_log (Real.rpow_nonneg hr0.le _)
    _ = (2 / δ) * r ^ (δ / 2) := by
        rw [mul_left_comm, ← Real.rpow_add hr0, show δ + -(δ / 2) = δ / 2 by ring]
    _ ≤ (2 / δ) * 1 := mul_le_mul_of_nonneg_left (Real.rpow_le_one hr0.le hr1 (by positivity))
        (by positivity)
    _ = 2 / δ := mul_one _

private lemma analyticOnNhd_cpow_integral_zero_R₀ {R₀ : ℝ} (hR₀ : 0 < R₀) (N : ℕ)
    {v : ℝ → ℂ} (hv_cont : Continuous v) :
    AnalyticOnNhd ℂ (fun z : ℂ ↦ ∫ r in (0 : ℝ)..R₀, (r : ℂ) ^ (z + (N : ℂ)) * v r)
      {z : ℂ | -(N : ℝ) < z.re} := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hv_cont.continuousOn (s := Set.Icc 0 R₀))
  have hdiff : DifferentiableOn ℂ
      (fun z : ℂ ↦ ∫ r in (0 : ℝ)..R₀, (r : ℂ) ^ (z + (N : ℂ)) * v r)
      {z : ℂ | -(N : ℝ) < z.re} := fun z₀ hz₀ ↦ by
    set δ : ℝ := (z₀.re + (N : ℝ)) / 2 with hδ_def
    have hδ : 0 < δ := by rw [hδ_def]; linarith [show -(N : ℝ) < z₀.re from hz₀]
    set B : ℝ :=
      max (2 / δ) (max 1 R₀ ^ (z₀.re + (N : ℝ) + δ) * |Real.log (max 1 R₀)|) * max M 0
    refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun z r ↦ (r : ℂ) ^ (z + (N : ℂ)) * v r)
      (F' := fun z r ↦ (r : ℂ) ^ (z + (N : ℂ)) * (Real.log r : ℂ) * v r)
      (x₀ := z₀) (s := Metric.ball z₀ δ) (a := 0) (b := R₀) (μ := volume) (bound := fun _ ↦ B)
      (Metric.ball_mem_nhds z₀ hδ)
      (Filter.Eventually.of_forall fun z ↦ ContinuousOn.aestronglyMeasurable (fun r hr ↦ by
        rw [Set.uIoc_of_le hR₀.le] at hr
        exact ((Complex.continuousAt_ofReal_cpow_const r _ (Or.inr hr.1.ne')).mul
          hv_cont.continuousAt).continuousWithinAt) measurableSet_uIoc)
      (ContinuousOn.intervalIntegrable_of_Icc hR₀.le
        ((continuousOn_ofReal_cpow_Icc (by simp; linarith [show -(N : ℝ) < z₀.re from hz₀])).mul
          hv_cont.continuousOn))
      (ContinuousOn.aestronglyMeasurable (fun r hr ↦ by
        rw [Set.uIoc_of_le hR₀.le] at hr
        exact (((Complex.continuousAt_ofReal_cpow_const r _ (Or.inr hr.1.ne')).mul
          (Complex.continuous_ofReal.continuousAt.comp (Real.continuousAt_log hr.1.ne'))).mul
            hv_cont.continuousAt).continuousWithinAt) measurableSet_uIoc)
      (Filter.Eventually.of_forall fun r hr z hz ↦ by
        rw [Set.uIoc_of_le hR₀.le] at hr
        have hre_dist : |z.re - z₀.re| < δ :=
          (Complex.abs_re_le_norm (z - z₀)).trans_lt
            (by simpa [dist_eq_norm] using Metric.mem_ball.mp hz)
        have hre_ge : δ ≤ (z + (N : ℂ)).re := by
          simp only [Complex.add_re, Complex.natCast_re]; linarith [(abs_lt.mp hre_dist).1, hδ_def]
        have hre_le : (z + (N : ℂ)).re ≤ z₀.re + (N : ℝ) + δ := by
          simp only [Complex.add_re, Complex.natCast_re]; linarith [(abs_lt.mp hre_dist).2]
        have hprod_le : r ^ (z + (N : ℂ)).re * |Real.log r| ≤
            max (2 / δ) (max 1 R₀ ^ (z₀.re + (N : ℝ) + δ) * |Real.log (max 1 R₀)|) := by
          rcases le_or_gt r 1 with hr1 | hr1
          · exact ((mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow_of_exponent_ge hr.1 hr1 hre_ge) (abs_nonneg _)).trans
              (rpow_mul_abs_log_le hr.1 hr1 hδ)).trans (le_max_left _ _)
          · have hmax_ge : 1 ≤ max 1 R₀ := le_max_left _ _
            have hr_le_max : r ≤ max 1 R₀ := hr.2.trans (le_max_right _ _)
            have hpow : r ^ (z + (N : ℂ)).re ≤ max 1 R₀ ^ (z₀.re + (N : ℝ) + δ) :=
              (Real.rpow_le_rpow hr.1.le hr_le_max (hδ.le.trans hre_ge)).trans
                (Real.rpow_le_rpow_of_exponent_le hmax_ge hre_le)
            have hlog_le : |Real.log r| ≤ |Real.log (max 1 R₀)| := by
              rw [abs_of_nonneg (Real.log_nonneg hr1.le), abs_of_nonneg (Real.log_nonneg hmax_ge)]
              exact Real.log_le_log hr.1 hr_le_max
            exact (mul_le_mul hpow hlog_le (abs_nonneg _) (by positivity)).trans (le_max_right _ _)
        rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hr.1, Complex.norm_real,
          Real.norm_eq_abs]
        exact mul_le_mul hprod_le ((hM r ⟨hr.1.le, hr.2⟩).trans (le_max_left _ _))
          (norm_nonneg _) (by positivity))
      intervalIntegrable_const
      (Filter.Eventually.of_forall fun r hr z _ ↦ by
        rw [Set.uIoc_of_le hR₀.le] at hr
        have hd1 : HasDerivAt (fun w : ℂ ↦ (r : ℂ) ^ (w + (N : ℂ)))
            ((r : ℂ) ^ (z + (N : ℂ)) * (Real.log r : ℂ)) z := by
          simpa [Function.comp_def] using (hasDerivAt_ofReal_const_cpow hr.1 (z + (N : ℂ))).comp z
            ((hasDerivAt_id z).add_const (N : ℂ))
        exact hd1.mul_const (v r))).2.differentiableAt.differentiableWithinAt
  exact hdiff.analyticOnNhd (isOpen_lt continuous_const Complex.continuous_re)

/-- **Vertical integrability of Mellin transforms of $C^2$ compactly supported profiles**:
for $R > 0$, $c > 1$, and $u \in C^2(\mathbb{R}, \mathbb{C})$ vanishing on $[R, \infty)$, the
Mellin transform $\mathcal{P}u$ is vertically integrable along $\mathrm{Re}(s) = c$. -/
theorem verticalIntegrable_mellin_of_contDiff_supp {R c : ℝ} (hR : 0 < R) (hc : 1 < c)
    {u : ℝ → ℂ} (hu_diff : ContDiff ℝ 2 u) (hu_supp : ∀ r : ℝ, R ≤ r → u r = 0) :
    Complex.VerticalIntegrable (mellin u) c := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((hu_diff.continuous_iteratedDeriv 2 le_rfl).continuousOn (s := Set.Icc 0 R))
  set B : ℝ := max M 0 * R ^ (c + 1) * R
  have hbound : ∀ y : ℝ,
      ‖mellin u ((c : ℂ) + (y : ℂ) * Complex.I)‖ ≤ B * (1 + y ^ 2)⁻¹ := fun y ↦ by
    set z : ℂ := ((c - 1 : ℝ) : ℂ) + (y : ℂ) * Complex.I
    have hz : 0 < z.re := by simp [z]; linarith
    have hz1 : z + 1 = (c : ℂ) + (y : ℂ) * Complex.I := by dsimp only [z]; push_cast; ring
    have hibp := mellin_eq_ibp_iteratedDeriv hR 2 hu_diff hu_supp hz
    rw [hz1] at hibp
    have hprod : (∏ j ∈ Finset.range 2, ((c : ℂ) + (y : ℂ) * Complex.I + (j : ℂ))) =
        ((c : ℂ) + (y : ℂ) * Complex.I) * ((c : ℂ) + (y : ℂ) * Complex.I + 1) := by
      rw [Finset.prod_range_succ, Finset.prod_range_one]; simp
    rw [hibp, hprod, norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow, norm_mul]
    have hint_le : ‖∫ r in (0 : ℝ)..R, (r : ℂ) ^ (z + (2 : ℂ)) * iteratedDeriv 2 u r‖ ≤ B := by
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := R)
        (f := fun r : ℝ ↦ (r : ℂ) ^ (z + (2 : ℂ)) * iteratedDeriv 2 u r)
        (C := max M 0 * R ^ (c + 1)) fun r hr ↦ by
          rw [Set.uIoc_of_le hR.le] at hr
          rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hr.1,
            show (z + (2 : ℂ)).re = c + 1 by simp [z]; ring, mul_comm (max M 0)]
          exact mul_le_mul (Real.rpow_le_rpow hr.1.le hr.2 (by linarith))
            ((hM r ⟨hr.1.le, hr.2⟩).trans (le_max_left _ _)) (norm_nonneg _) (by positivity)
      simpa [B, abs_of_pos hR] using hle
    have hden1 : 1 + y ^ 2 ≤ ‖(c : ℂ) + (y : ℂ) * Complex.I‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp; nlinarith
    have hden2 : 1 + y ^ 2 ≤ ‖(c : ℂ) + (y : ℂ) * Complex.I + 1‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp; nlinarith
    have hden : 1 + y ^ 2 ≤ ‖(c : ℂ) + (y : ℂ) * Complex.I‖ *
        ‖(c : ℂ) + (y : ℂ) * Complex.I + 1‖ := by
      have hsq : (1 + y ^ 2) ^ 2 ≤
          (‖(c : ℂ) + (y : ℂ) * Complex.I‖ * ‖(c : ℂ) + (y : ℂ) * Complex.I + 1‖) ^ 2 := by
        rw [sq, mul_pow]; exact mul_le_mul hden1 hden2 (by positivity) (by positivity)
      nlinarith [mul_nonneg (norm_nonneg ((c : ℂ) + (y : ℂ) * Complex.I))
        (norm_nonneg ((c : ℂ) + (y : ℂ) * Complex.I + 1))]
    have hB_nn : 0 ≤ B := by dsimp only [B]; positivity
    calc 1 / (‖(c : ℂ) + (y : ℂ) * Complex.I‖ * ‖(c : ℂ) + (y : ℂ) * Complex.I + 1‖) *
            ‖∫ r in (0 : ℝ)..R, (r : ℂ) ^ (z + (2 : ℂ)) * iteratedDeriv 2 u r‖
        ≤ 1 / (1 + y ^ 2) * B :=
          mul_le_mul (one_div_le_one_div_of_le (by positivity) hden) hint_le (norm_nonneg _)
            (by positivity)
      _ = B * (1 + y ^ 2)⁻¹ := by ring
  have hcont : Continuous (fun y : ℝ ↦ mellin u ((c : ℂ) + (y : ℂ) * Complex.I)) := by
    have han := analyticOnNhd_cpow_integral_zero_R₀ hR 0 hu_diff.continuous
    have heq : (fun y : ℝ ↦ mellin u ((c : ℂ) + (y : ℂ) * Complex.I)) =
        fun y : ℝ ↦ ∫ r in (0 : ℝ)..R,
          (r : ℂ) ^ ((((c - 1 : ℝ) : ℂ) + (y : ℂ) * Complex.I) + (0 : ℕ)) * u r := by
      ext y
      have h0 := mellin_eq_ibp_iteratedDeriv hR 0 (hu_diff.of_le (by simp)) hu_supp
        (z := ((c - 1 : ℝ) : ℂ) + (y : ℂ) * Complex.I) (by simp; linarith)
      rw [show (((c - 1 : ℝ) : ℂ) + (y : ℂ) * Complex.I) + 1 = (c : ℂ) + (y : ℂ) * Complex.I by
        push_cast; ring] at h0
      simpa using h0
    rw [heq]; exact han.continuousOn.comp_continuous (by fun_prop) fun y ↦ by simp; linarith
  exact (integrable_inv_one_add_sq.const_mul B).mono' hcont.aestronglyMeasurable
    (Filter.Eventually.of_forall hbound)

end MellinIBPAndVerticalIntegrability

section FullDiskChannelUniqueness

private lemma scatterPoint_norm_ge_mul_sin {t θ s : ℝ} :
    t * Real.sin θ ≤ ‖scatterPoint t θ s‖ := by
  have hsq : (t * Real.sin θ) ^ 2 ≤ ‖scatterPoint t θ s‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp only [scatterPoint_zero, scatterPoint_one]
    have hnorm : (t - s * Real.cos θ) ^ 2 + (-(s * Real.sin θ)) ^ 2 =
        (s - t * Real.cos θ) ^ 2 + (t * Real.sin θ) ^ 2 := by
      linear_combination (s ^ 2 - t ^ 2) * Real.cos_sq_add_sin_sq θ
    nlinarith [sq_nonneg (s - t * Real.cos θ)]
  nlinarith [norm_nonneg (scatterPoint t θ s)]

private lemma analyticOnNhd_cpow_integral_Icc {a b : ℝ} (ha : 0 < a) (hab : a < b)
    {g : ℝ → ℂ} (hg : IntervalIntegrable g volume a b) :
    AnalyticOnNhd ℂ (fun z : ℂ ↦ ∫ t in a..b, (t : ℂ) ^ (z - 1) * g t) Set.univ := by
  have hg_meas : AEStronglyMeasurable g (volume.restrict (Ι a b)) := by
    rw [Set.uIoc_of_le hab.le]; exact hg.aestronglyMeasurable
  have hdiff : Differentiable ℂ (fun z : ℂ ↦ ∫ t in a..b, (t : ℂ) ^ (z - 1) * g t) := fun z₀ ↦ by
    set Clog : ℝ := max |Real.log a| |Real.log b|
    set Cpow : ℝ := max (max (a ^ (z₀.re - 2)) (a ^ z₀.re)) (max (b ^ (z₀.re - 2)) (b ^ z₀.re))
    have hCpow_nn : 0 ≤ Cpow := le_trans (by positivity) ((le_max_left _ _).trans (le_max_left _ _))
    have hcpow_cont : ∀ w : ℂ, ContinuousOn (fun t : ℝ ↦ (t : ℂ) ^ w) (Set.Icc a b) :=
      fun w t ht ↦ (Complex.continuousAt_ofReal_cpow_const t w
        (Or.inr (ha.trans_le ht.1).ne')).continuousWithinAt
    refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun z t ↦ (t : ℂ) ^ (z - 1) * g t)
      (F' := fun z t ↦ (t : ℂ) ^ (z - 1) * (Real.log t : ℂ) * g t)
      (x₀ := z₀) (s := Metric.ball z₀ 1) (a := a) (b := b) (μ := volume)
      (bound := fun t ↦ Cpow * Clog * ‖g t‖) (Metric.ball_mem_nhds z₀ zero_lt_one)
      (Filter.Eventually.of_forall fun z ↦
        ((hcpow_cont (z - 1)).mono (by rw [Set.uIoc_of_le hab.le]; exact Set.Ioc_subset_Icc_self)
          |>.aestronglyMeasurable measurableSet_uIoc).mul hg_meas)
      (hg.continuousOn_mul (by rw [Set.uIcc_of_le hab.le]; exact hcpow_cont (z₀ - 1)))
      ((((hcpow_cont (z₀ - 1)).mul (Complex.continuous_ofReal.comp_continuousOn
          (Real.continuousOn_log.mono fun t ht ↦ (ha.trans_le ht.1).ne'))).mono
          (by rw [Set.uIoc_of_le hab.le]; exact Set.Ioc_subset_Icc_self)).aestronglyMeasurable
          measurableSet_uIoc |>.mul hg_meas)
      (Filter.Eventually.of_forall fun t ht z hz ↦ by
        rw [Set.uIoc_of_le hab.le] at ht
        have ht_pos : 0 < t := ha.trans ht.1
        have hre_dist : |z.re - z₀.re| < 1 := (Complex.abs_re_le_norm (z - z₀)).trans_lt
          (by simpa [dist_eq_norm] using Metric.mem_ball.mp hz)
        have h1 : ∀ {x : ℝ}, 0 < x → x ^ (z - 1).re ≤ max (x ^ (z₀.re - 2)) (x ^ z₀.re) :=
          fun {x} hx ↦ (le_or_gt x 1).elim
            (fun h ↦ (Real.rpow_le_rpow_of_exponent_ge hx h
              (by rw [Complex.sub_re, Complex.one_re]; linarith [(abs_lt.mp hre_dist).1])).trans
              (le_max_left _ _))
            (fun h ↦ (Real.rpow_le_rpow_of_exponent_le h.le
              (by rw [Complex.sub_re, Complex.one_re]; linarith [(abs_lt.mp hre_dist).2])).trans
              (le_max_right _ _))
        have hpow : t ^ (z - 1).re ≤ Cpow := (le_or_gt (z - 1).re 0).elim
          (fun h ↦ ((Real.rpow_le_rpow_of_nonpos ha ht.1.le h).trans (h1 ha)).trans
            (le_max_left _ _))
          (fun h ↦ ((Real.rpow_le_rpow ht_pos.le ht.2 h.le).trans (h1 (ha.trans hab))).trans
            (le_max_right _ _))
        have hlog_le : |Real.log t| ≤ Clog := abs_le.mpr
          ⟨by linarith [Real.log_le_log ha ht.1.le, neg_abs_le (Real.log a),
              le_max_left |Real.log a| |Real.log b|],
            by linarith [Real.log_le_log ht_pos ht.2, le_abs_self (Real.log b),
              le_max_right |Real.log a| |Real.log b|]⟩
        rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht_pos, Complex.norm_real,
          Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul hpow hlog_le (abs_nonneg _) hCpow_nn) (norm_nonneg _))
      (hg.norm.const_mul (Cpow * Clog))
      (Filter.Eventually.of_forall fun t ht z _ ↦ by
        rw [Set.uIoc_of_le hab.le] at ht
        have hd1 : HasDerivAt (fun w : ℂ ↦ (t : ℂ) ^ (w - 1))
            ((t : ℂ) ^ (z - 1) * (Real.log t : ℂ)) z := by
          simpa [Function.comp_def] using (hasDerivAt_ofReal_const_cpow (ha.trans ht.1) (z -
            1)).comp
            z ((hasDerivAt_id z).sub_const 1)
        exact hd1.mul_const (g t))).2.differentiableAt
  exact hdiff.differentiableOn.analyticOnNhd isOpen_univ

private lemma integral_max_cos_zero_two_pi :
    (∫ φ in (0 : ℝ)..(2 * Real.pi), max (Real.cos φ) 0) = 2 := by
  have hcont : Continuous (fun φ : ℝ ↦ max (Real.cos φ) 0) :=
    Real.continuous_cos.max continuous_const
  have hc1 : EqOn (fun φ : ℝ ↦ max (Real.cos φ) 0) Real.cos (Set.uIcc 0 (Real.pi / 2)) :=
    fun φ hφ ↦ by
      rw [Set.uIcc_of_le (by positivity)] at hφ
      exact max_eq_left (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hφ.1, Real.pi_pos], hφ.2⟩)
  have hc2 : EqOn (fun φ : ℝ ↦ max (Real.cos φ) 0) (fun _ ↦ 0)
      (Set.uIcc (Real.pi / 2) (3 * Real.pi / 2)) := fun φ hφ ↦ by
    rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hφ
    refine max_eq_right ?_
    rw [show Real.cos φ = -Real.cos (φ - Real.pi) by rw [Real.cos_sub_pi]; ring]
    linarith [Real.cos_nonneg_of_mem_Icc (x :=
      φ - Real.pi) ⟨by linarith [hφ.1], by linarith [hφ.2]⟩]
  have hc3 : EqOn (fun φ : ℝ ↦ max (Real.cos φ) 0) Real.cos
      (Set.uIcc (3 * Real.pi / 2) (2 * Real.pi)) := fun φ hφ ↦ by
    rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hφ
    refine max_eq_left ?_
    rw [← Real.cos_sub_two_pi]
    exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [hφ.1], by linarith [hφ.2, Real.pi_pos]⟩
  have h1 : (∫ φ in (0 : ℝ)..(Real.pi / 2), max (Real.cos φ) 0) = 1 := by
    rw [intervalIntegral.integral_congr hc1, integral_cos, Real.sin_pi_div_two, Real.sin_zero,
      sub_zero]
  have h2 : (∫ φ in (Real.pi / 2)..(3 * Real.pi / 2), max (Real.cos φ) 0) = 0 := by
    rw [intervalIntegral.integral_congr hc2, intervalIntegral.integral_zero]
  have h3 : (∫ φ in (3 * Real.pi / 2)..(2 * Real.pi), max (Real.cos φ) 0) = 1 := by
    rw [intervalIntegral.integral_congr hc3, integral_cos, Real.sin_two_pi,
      show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi, Real.sin_pi_div_two]
    norm_num
  have ha := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) 0 (Real.pi / 2))
    (hcont.intervalIntegrable (μ := volume) (Real.pi / 2) (3 * Real.pi / 2))
  have hb := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) 0 (3 * Real.pi / 2))
    (hcont.intervalIntegrable (μ := volume) (3 * Real.pi / 2) (2 * Real.pi))
  linarith

private lemma divisor_ge_one_of_analytic_eq_zero {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f Set.univ)
    {c₀ u : ℂ} {R₁ : ℝ} (hc₀ : f c₀ ≠ 0) (hu_mem : u ∈ Metric.closedBall c₀ R₁) (hu_zero : f u =
      0) :
    (1 : ℤ) ≤ MeromorphicOn.divisor f (Metric.closedBall c₀ R₁) u := by
  rw [MeromorphicOn.AnalyticOnNhd.divisor_apply (hf.mono (Set.subset_univ _)) hu_mem]
  have hne_top : analyticOrderAt f u ≠ ⊤ := fun htop ↦
    hc₀ (hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ trivial
      (analyticOrderAt_eq_top.mp htop) trivial)
  have hne_zero : analyticOrderAt f u ≠ 0 := fun h0 ↦
    ((hf u trivial).analyticOrderAt_eq_zero.mp h0) hu_zero
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hne_top
  have hk_pos : 1 ≤ k := Nat.pos_of_ne_zero fun hk0 ↦ hne_zero (by rw [← hk, hk0]; rfl)
  rw [← hk]; simp only [ENat.map_natCast, WithTop.untop₀_coe]; exact_mod_cast hk_pos

private lemma sum_Ico_log_div {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    (∑ j ∈ Finset.Ico a b, Real.log (((j + 1 : ℕ) : ℝ) / (j : ℝ))) =
      Real.log ((b : ℝ) / (a : ℝ)) := by
  have hcongr : ∀ j ∈ Finset.Ico a b, Real.log (((j + 1 : ℕ) : ℝ) / (j : ℝ)) =
      Real.log ((j + 1 : ℕ) : ℝ) - Real.log (j : ℝ) := fun j hj ↦
    Real.log_div (Nat.cast_pos.mpr (Nat.succ_pos j)).ne'
      (Nat.cast_pos.mpr (ha.trans (Finset.mem_Ico.mp hj).1)).ne'
  rw [Finset.sum_congr rfl hcongr, Finset.sum_Ico_eq_sum_range]
  have h1 := Finset.sum_range_sub (fun k ↦ Real.log (((a + k : ℕ) : ℝ))) (b - a)
  rw [show a + (b - a) = b by omega, Nat.add_zero,
    ← Real.log_div (Nat.cast_pos.mpr (ha.trans hab)).ne' (Nat.cast_pos.mpr ha).ne'] at h1
  simpa [Nat.add_assoc] using h1

private lemma sum_Ico_mul_log_div_ge {M : ℕ} (hM : 2 ≤ M) :
    (M : ℝ) - 1 - Real.log (M : ℝ) ≤
      ∑ j ∈ Finset.Ico 1 M, (j : ℝ) * Real.log (((j + 1 : ℕ) : ℝ) / (j : ℝ)) := by
  have h1 : ∀ j ∈ Finset.Ico 1 M,
      (1 : ℝ) / ((j + 1 : ℕ) : ℝ) ≤ Real.log (((j + 1 : ℕ) : ℝ) / (j : ℝ)) := fun j hj ↦ by
    have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (Finset.mem_Ico.mp hj).1
    have hj1_pos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos j)
    have hlog := Real.one_sub_inv_le_log_of_pos (div_pos hj1_pos hj_pos)
    have halg : 1 - (((j + 1 : ℕ) : ℝ) / (j : ℝ))⁻¹ = 1 / ((j + 1 : ℕ) : ℝ) := by
      push_cast; field_simp [hj_pos.ne', hj1_pos.ne']; ring
    linarith
  have hsum_inv : (∑ j ∈ Finset.Ico 1 M, (1 : ℝ) / ((j + 1 : ℕ) : ℝ)) ≤ Real.log (M : ℝ) :=
    (Finset.sum_le_sum h1).trans_eq (by rw [sum_Ico_log_div le_rfl (by omega), Nat.cast_one,
      div_one])
  have hsum_one : (∑ _j ∈ Finset.Ico 1 M, (1 : ℝ)) = (M : ℝ) - 1 := by
    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one, Nat.cast_sub (by omega),
      Nat.cast_one]
  calc (M : ℝ) - 1 - Real.log (M : ℝ)
      ≤ ∑ j ∈ Finset.Ico 1 M, (1 - (1 : ℝ) / ((j + 1 : ℕ) : ℝ)) := by
        rw [Finset.sum_sub_distrib]; linarith
    _ ≤ ∑ j ∈ Finset.Ico 1 M, (j : ℝ) * Real.log (((j + 1 : ℕ) : ℝ) / (j : ℝ)) :=
        Finset.sum_le_sum fun j hj ↦ by
          have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (Finset.mem_Ico.mp hj).1
          have hj1_pos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos j)
          have hlhs : (j : ℝ) * (1 / ((j + 1 : ℕ) : ℝ)) = 1 - 1 / ((j + 1 : ℕ) : ℝ) := by
            push_cast; field_simp [hj1_pos.ne']; ring
          linarith [mul_le_mul_of_nonneg_left (h1 j hj) hj_pos.le]

private lemma eq_zero_of_analytic_exp_bound_and_many_zeros {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f Set.univ) {a x₀ C₀ : ℝ}
    (ha : 0 < a) (hx₀ : 0 < x₀) (hax : 0 < a - x₀) (hC₀ : 1 ≤ C₀)
    (hbound : ∀ z : ℂ, ‖f z‖ ≤ C₀ * Real.exp ((a - x₀) * max z.re 0))
    (hzeros : ∃ (C_z R_z : ℝ), 0 < R_z ∧ ∀ r : ℝ, R_z ≤ r →
      ∃ S : Finset ℂ, (∀ z ∈ S, ‖z‖ ≤ r ∧ f z = 0) ∧ (a / Real.pi) * r - C_z ≤ (S.card : ℝ)) :
    ∀ z : ℂ, f z = 0 := by
  by_contra hne; push Not at hne
  obtain ⟨c₀, hc₀⟩ := hne
  obtain ⟨C_z, R_z, hRz_pos, hZ⟩ := hzeros
  set M : ℕ := max 2 (Nat.ceil ((4 * a / x₀) ^ 2))
  have hM2 : 2 ≤ M := le_max_left _ _
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hslope_gt : (a - x₀) / Real.pi <
      (a / Real.pi) * (1 - (1 + Real.log (M : ℝ)) / (M : ℝ)) := by
    have hsq_pos : 0 < Real.sqrt (M : ℝ) := Real.sqrt_pos.mpr hM_pos
    have hlogM : Real.log (M : ℝ) ≤ 2 * Real.sqrt (M : ℝ) := by
      have h1 := Real.log_le_sub_one_of_pos hsq_pos; rw [Real.log_sqrt hM_pos.le] at h1; linarith
    have hsqrt_ge : 4 * a / x₀ ≤ Real.sqrt (M : ℝ) := by
      have hM_ge : (4 * a / x₀) ^ 2 ≤ (M : ℝ) :=
        (Nat.le_ceil ((4 * a / x₀) ^ 2)).trans (Nat.cast_le.mpr (le_max_right 2 _))
      have h1 := Real.sqrt_le_sqrt hM_ge; rwa [Real.sqrt_sq (by positivity)] at h1
    have hsqrt_ge1 : 1 ≤ Real.sqrt (M : ℝ) := by
      have h1 := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ (M : ℝ) by exact_mod_cast (by omega : 1 ≤ M))
      rwa [Real.sqrt_one] at h1
    have hfrac_lt : (1 + Real.log (M : ℝ)) / (M : ℝ) < x₀ / a := by
      have hfrac_le : (1 + Real.log (M : ℝ)) / (M : ℝ) ≤ 3 / Real.sqrt (M : ℝ) := by
        rw [div_le_div_iff₀ hM_pos hsq_pos]; nlinarith [Real.mul_self_sqrt hM_pos.le]
      have h3_lt : 3 / Real.sqrt (M : ℝ) < x₀ / a := by
        rw [div_lt_div_iff₀ hsq_pos ha]
        have hmul := mul_le_mul_of_nonneg_left hsqrt_ge hx₀.le
        rw [mul_div_cancel₀ _ hx₀.ne'] at hmul; linarith
      exact hfrac_le.trans_lt h3_lt
    have halg : (a - x₀) / Real.pi = (a / Real.pi) * (1 - x₀ / a) := by
      field_simp [ha.ne', Real.pi_ne_zero]
    rw [halg]; exact mul_lt_mul_of_pos_left (by linarith) (div_pos ha Real.pi_pos)
  set c_hi : ℝ := (a - x₀) / Real.pi
  set c_lo : ℝ := (a / Real.pi) * (1 - (1 + Real.log (M : ℝ)) / (M : ℝ))
  set C_up : ℝ := Real.log C₀ + (a - x₀) * |c₀.re|
  set C_lo : ℝ := ((a / Real.pi) * ‖c₀‖ + max C_z 0) * Real.log (M : ℝ) - Real.log ‖f c₀‖
  set R₁ : ℝ := max ((M : ℝ) * (R_z + ‖c₀‖ + 1)) ((C_up + C_lo + 1) / (c_lo - c_hi))
  have hR₁_pos : 0 < R₁ := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hjensen := (hf.mono (Set.subset_univ _)).circleAverage_log_norm (c := c₀) (R := R₁) hc₀
  rw [abs_of_pos hR₁_pos] at hjensen
  have hupper : circleAverage (fun z ↦ Real.log ‖f z‖) c₀ R₁ ≤ c_hi * R₁ + C_up := by
    have hlog_le : ∀ z : ℂ, Real.log ‖f z‖ ≤ Real.log C₀ + (a - x₀) * max z.re 0 := fun z ↦ by
      by_cases hfz : f z = 0
      · rw [hfz, norm_zero, Real.log_zero]
        linarith [Real.log_nonneg hC₀, mul_nonneg hax.le (le_max_right z.re 0)]
      · calc Real.log ‖f z‖
            ≤ Real.log (C₀ * Real.exp ((a - x₀) * max z.re 0)) :=
              Real.log_le_log (norm_pos_iff.mpr hfz) (hbound z)
          _ = Real.log C₀ + (a - x₀) * max z.re 0 := by
              rw [Real.log_mul (zero_lt_one.trans_le hC₀).ne' (Real.exp_ne_zero _), Real.log_exp]
    have hg_cont : Continuous (fun z : ℂ ↦ Real.log C₀ + (a - x₀) * max z.re 0) :=
      continuous_const.add (continuous_const.mul (Complex.continuous_re.max continuous_const))
    refine (Real.circleAverage_mono
      (hf.mono (Set.subset_univ _)).meromorphicOn.circleIntegrable_log_norm
      (hg_cont.continuousOn.circleIntegrable hR₁_pos.le) (fun z _ ↦ hlog_le z)).trans ?_
    rw [Real.circleAverage_def, smul_eq_mul]
    have hint_le : (∫ φ in (0 : ℝ)..(2 * Real.pi),
        (Real.log C₀ + (a - x₀) * max (circleMap c₀ R₁ φ).re 0)) ≤
        (Real.log C₀ + (a - x₀) * |c₀.re|) * (2 * Real.pi) + (a - x₀) * R₁ * 2 := by
      have hmono : (∫ φ in (0 : ℝ)..(2 * Real.pi),
          (Real.log C₀ + (a - x₀) * max (circleMap c₀ R₁ φ).re 0)) ≤
          ∫ φ in (0 : ℝ)..(2 * Real.pi),
            (Real.log C₀ + (a - x₀) * |c₀.re| + (a - x₀) * R₁ * max (Real.cos φ) 0) :=
        intervalIntegral.integral_mono (by positivity)
          ((hg_cont.comp (continuous_circleMap c₀ R₁)).intervalIntegrable 0 (2 * Real.pi))
          ((continuous_const.add (continuous_const.mul
            (Real.continuous_cos.max continuous_const))).intervalIntegrable 0 (2 * Real.pi))
          fun φ ↦ by
            have hre_map : (circleMap c₀ R₁ φ).re = c₀.re + R₁ * Real.cos φ := by
              simp [circleMap, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
            rw [hre_map]
            have hmax : max (c₀.re + R₁ * Real.cos φ) 0 ≤ |c₀.re| + R₁ * max (Real.cos φ) 0 :=
              max_le (by linarith [le_abs_self c₀.re,
                  mul_le_mul_of_nonneg_left (le_max_left (Real.cos φ) 0) hR₁_pos.le])
                (add_nonneg (abs_nonneg _) (mul_nonneg hR₁_pos.le (le_max_right _ _)))
            nlinarith
      refine hmono.trans_eq ?_
      rw [intervalIntegral.integral_add intervalIntegrable_const
        ((Real.continuous_cos.max continuous_const).intervalIntegrable 0 (2 * Real.pi)
          |>.const_mul _),
        intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm (2 * Real.pi),
        intervalIntegral.integral_const_mul, integral_max_cos_zero_two_pi]
    have hmul := mul_le_mul_of_nonneg_left hint_le (by positivity : 0 ≤ (2 * Real.pi)⁻¹)
    have hrhs_eq : (2 * Real.pi)⁻¹ *
        ((Real.log C₀ + (a - x₀) * |c₀.re|) * (2 * Real.pi) + (a - x₀) * R₁ * 2) =
        c_hi * R₁ + C_up := by dsimp only [c_hi, C_up]; field_simp [Real.pi_ne_zero]; ring
    linarith
  have hlower : c_lo * R₁ - C_lo ≤ circleAverage (fun z ↦ Real.log ‖f z‖) c₀ R₁ := by
    have hSj : ∀ j ∈ Finset.Ico 1 M, ∃ S : Finset ℂ,
        (∀ u ∈ S, ‖u‖ ≤ (j : ℝ) / (M : ℝ) * R₁ - ‖c₀‖ ∧ f u = 0) ∧
        (a / Real.pi) * ((j : ℝ) / (M : ℝ) * R₁ - ‖c₀‖) - C_z ≤ (S.card : ℝ) := fun j hj ↦ by
      have hj1 : (1 : ℝ) ≤ (j : ℝ) := Nat.one_le_cast.mpr (Finset.mem_Ico.mp hj).1
      have hR₁_big : (M : ℝ) * (R_z + ‖c₀‖ + 1) ≤ R₁ := le_max_left _ _
      have h1 : R_z + ‖c₀‖ + 1 ≤ R₁ / (M : ℝ) := (le_div_iff₀ hM_pos).mpr (by linarith)
      have h2 : R₁ / (M : ℝ) ≤ (j : ℝ) / (M : ℝ) * R₁ := by
        rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right (by nlinarith) hM_pos.le
      exact hZ _ (by linarith)
    classical
    choose S hS_prop hS_card using hSj
    let S' : ℕ → Finset ℂ := fun j ↦ if hj : j ∈ Finset.Ico 1 M then S j hj else ∅
    let T : Finset ℂ := (Finset.Ico 1 M).biUnion S'
    have hT_prop : ∀ u ∈ T, u ∈ Metric.closedBall c₀ R₁ ∧ f u = 0 ∧ u ≠ c₀ := fun u hu ↦ by
      obtain ⟨j, hj, huS⟩ := Finset.mem_biUnion.mp hu
      simp only [S', hj, ↓reduceDIte] at huS
      obtain ⟨hnorm, hfz⟩ := hS_prop j hj u huS
      have hdist : ‖u - c₀‖ ≤ R₁ := calc
        ‖u - c₀‖ ≤ ‖u‖ + ‖c₀‖ := norm_sub_le u c₀
        _ ≤ (j : ℝ) / (M : ℝ) * R₁ := by linarith
        _ ≤ 1 * R₁ := mul_le_mul_of_nonneg_right
            ((div_le_one hM_pos).mpr (Nat.cast_lt.mpr (Finset.mem_Ico.mp hj).2).le) hR₁_pos.le
        _ = R₁ := one_mul R₁
      exact ⟨Metric.mem_closedBall.mpr (by simpa [dist_eq_norm] using hdist), hfz,
        fun heq ↦ hc₀ (heq ▸ hfz)⟩
    let D := MeromorphicOn.divisor f (Metric.closedBall c₀ R₁)
    have hterm_nn : ∀ u : ℂ, 0 ≤ (D u : ℝ) * Real.log (R₁ * ‖c₀ - u‖⁻¹) := fun u ↦ by
      by_cases hDu : D u = 0
      · simp [hDu]
      · by_cases huc : u = c₀
        · subst huc; simp
        · have hdist_pos : 0 < ‖c₀ - u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm huc))
          have hdist_le : ‖c₀ - u‖ ≤ R₁ := by
            simpa [dist_eq_norm, norm_sub_rev] using
              Metric.mem_closedBall.mp (D.supportWithinDomain hDu)
          have hD_nn : (0 : ℝ) ≤ (D u : ℝ) := by
            exact_mod_cast MeromorphicOn.AnalyticOnNhd.divisor_nonneg
              (hf.mono (Set.subset_univ _)) u
          exact mul_nonneg hD_nn
            (Real.log_nonneg (by rw [← div_eq_mul_inv, one_le_div hdist_pos]; exact hdist_le))
    have hD_fin :
        (Function.support (fun u : ℂ ↦ (D u : ℝ) * Real.log (R₁ * ‖c₀ - u‖⁻¹))).Finite :=
      (D.finiteSupport (isCompact_closedBall c₀ R₁)).subset fun u hu h0 ↦ hu (by simp [h0])
    have hfinsum_ge : (∑ u ∈ T, Real.log (R₁ * ‖c₀ - u‖⁻¹)) ≤
        ∑ᶠ u : ℂ, (D u : ℝ) * Real.log (R₁ * ‖c₀ - u‖⁻¹) := by
      rw [finsum_eq_sum_of_support_subset _ (s := T ∪ hD_fin.toFinset) fun u hu ↦
        Finset.mem_coe.mpr (Finset.mem_union_right T (hD_fin.mem_toFinset.mpr hu))]
      refine le_trans (Finset.sum_le_sum fun u hu ↦ ?_)
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_union_left (s₂ := hD_fin.toFinset))
          fun u _ _ ↦ hterm_nn u)
      obtain ⟨hu_mem, hu_zero, hu_ne⟩ := hT_prop u hu
      have hDu_ge : (1 : ℝ) ≤ (D u : ℝ) := by
        exact_mod_cast divisor_ge_one_of_analytic_eq_zero hf hc₀ hu_mem hu_zero
      have hdist_pos : 0 < ‖c₀ - u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hu_ne))
      have hdist_le : ‖c₀ - u‖ ≤ R₁ := by
        simpa [dist_eq_norm, norm_sub_rev] using Metric.mem_closedBall.mp hu_mem
      nlinarith [Real.log_nonneg (show 1 ≤ R₁ * ‖c₀ - u‖⁻¹ by
        rw [← div_eq_mul_inv, one_le_div hdist_pos]; exact hdist_le)]
    have hT_ge : (∑ j ∈ Finset.Ico 1 M,
        ((S' j).card : ℝ) * Real.log (((j + 1 : ℕ) : ℝ) / (j : ℝ))) ≤
        ∑ u ∈ T, Real.log (R₁ * ‖c₀ - u‖⁻¹) := by
      have hswap : (∑ j ∈ Finset.Ico 1 M,
          ((S' j).card : ℝ) * Real.log (((j + 1 : ℕ) : ℝ) / (j : ℝ))) =
          ∑ u ∈ T, ∑ j ∈ (Finset.Ico 1 M).filter (fun j ↦ u ∈ S' j),
            Real.log (((j + 1 : ℕ) : ℝ) / (j : ℝ)) := by
        have h1 : ∀ j ∈ Finset.Ico 1 M,
            ((S' j).card : ℝ) * Real.log (((j + 1 : ℕ) : ℝ) / (j : ℝ)) =
            ∑ u ∈ T, if u ∈ S' j then Real.log (((j + 1 : ℕ) : ℝ) / (j : ℝ)) else 0 := fun j hj ↦ by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          have hfilt : T.filter (fun u ↦ u ∈ S' j) = S' j := by
            ext u; simp only [Finset.mem_filter, and_iff_right_iff_imp]
            exact fun hu ↦ Finset.mem_biUnion.mpr ⟨j, hj, hu⟩
          rw [hfilt]
        rw [Finset.sum_congr rfl h1, Finset.sum_comm]
        exact Finset.sum_congr rfl fun u _ ↦ (Finset.sum_filter _ _).symm
      rw [hswap]
      refine Finset.sum_le_sum fun u hu ↦ ?_
      have hne_J : ((Finset.Ico 1 M).filter (fun j ↦ u ∈ S' j)).Nonempty := by
        obtain ⟨j, hj, huS⟩ := Finset.mem_biUnion.mp hu
        exact ⟨j, Finset.mem_filter.mpr ⟨hj, huS⟩⟩
      set j₀ := ((Finset.Ico 1 M).filter (fun j ↦ u ∈ S' j)).min' hne_J
      have hj₀_mem := Finset.mem_filter.mp (Finset.min'_mem _ hne_J)
      have hj₀_Ico : j₀ ∈ Finset.Ico 1 M := hj₀_mem.1
      have hj₀_pos : (0 : ℝ) < (j₀ : ℝ) := Nat.cast_pos.mpr (Finset.mem_Ico.mp hj₀_Ico).1
      have hsum_le := Finset.sum_le_sum_of_subset_of_nonneg
        (f := fun j : ℕ ↦ Real.log (((j + 1 : ℕ) : ℝ) / (j : ℝ)))
        (fun j hj ↦ Finset.mem_Ico.mpr ⟨Finset.min'_le _ j hj,
          (Finset.mem_Ico.mp (Finset.mem_filter.mp hj).1).2⟩)
        fun j hj _ ↦ Real.log_nonneg ((one_le_div (Nat.cast_pos.mpr
          ((Finset.mem_Ico.mp hj₀_Ico).1.trans (Finset.mem_Ico.mp hj).1))).mpr
          (by exact_mod_cast Nat.le_succ j))
      rw [sum_Ico_log_div (Finset.mem_Ico.mp hj₀_Ico).1 (Finset.mem_Ico.mp hj₀_Ico).2.le] at hsum_le
      have hu_Sj₀ : u ∈ S' j₀ := hj₀_mem.2; simp only [S', hj₀_Ico, ↓reduceDIte] at hu_Sj₀
      have hdist_u : ‖c₀ - u‖ ≤ (j₀ : ℝ) / (M : ℝ) * R₁ :=
        (norm_sub_le c₀ u).trans (by linarith [(hS_prop j₀ hj₀_Ico u hu_Sj₀).1])
      have hdist_pos : 0 < ‖c₀ - u‖ :=
        norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm (hT_prop u hu).2.2))
      have hratio : (M : ℝ) / (j₀ : ℝ) ≤ R₁ * ‖c₀ - u‖⁻¹ := by
        rw [← div_eq_mul_inv, div_le_div_iff₀ hj₀_pos hdist_pos]
        have hmul := mul_le_mul_of_nonneg_left hdist_u hM_pos.le
        have halg : (M : ℝ) * ((j₀ : ℝ) / (M : ℝ) * R₁) = R₁ * (j₀ : ℝ) := by
          field_simp [hM_pos.ne']
        rw [halg] at hmul
        linarith
      exact hsum_le.trans (Real.log_le_log (div_pos hM_pos hj₀_pos) hratio)
    have hlog_sum : (∑ j ∈ Finset.Ico 1 M, Real.log (((j + 1 : ℕ) : ℝ) / (j : ℝ))) =
        Real.log (M : ℝ) := by rw [sum_Ico_log_div le_rfl (by omega), Nat.cast_one, div_one]
    have hstep1 : (∑ j ∈ Finset.Ico 1 M,
        ((a / Real.pi) * ((j : ℝ) / (M : ℝ) * R₁ - ‖c₀‖) - max C_z 0) *
          Real.log (((j + 1 : ℕ) : ℝ) / (j : ℝ))) ≤
        ∑ j ∈ Finset.Ico 1 M, ((S' j).card : ℝ) * Real.log (((j + 1 : ℕ) : ℝ) / (j : ℝ)) :=
      Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_right (by
        simp only [S', hj, ↓reduceDIte]; linarith [hS_card j hj, le_max_left C_z 0])
        (Real.log_nonneg ((one_le_div (Nat.cast_pos.mpr (Finset.mem_Ico.mp hj).1)).mpr
          (by exact_mod_cast Nat.le_succ j)))
    have hsplit : (∑ j ∈ Finset.Ico 1 M,
        ((a / Real.pi) * ((j : ℝ) / (M : ℝ) * R₁ - ‖c₀‖) - max C_z 0) *
          Real.log (((j + 1 : ℕ) : ℝ) / (j : ℝ))) =
        (a / Real.pi) * (R₁ / (M : ℝ)) *
          (∑ j ∈ Finset.Ico 1 M, (j : ℝ) * Real.log (((j + 1 : ℕ) : ℝ) / (j : ℝ))) -
        ((a / Real.pi) * ‖c₀‖ + max C_z 0) * Real.log (M : ℝ) := by
      rw [← hlog_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hmain := mul_le_mul_of_nonneg_left (sum_Ico_mul_log_div_ge hM2)
      (by positivity : 0 ≤ (a / Real.pi) * (R₁ / (M : ℝ)))
    have hcloeq : (a / Real.pi) * (R₁ / (M : ℝ)) * ((M : ℝ) - 1 - Real.log (M : ℝ)) =
        c_lo * R₁ := by dsimp only [c_lo]; field_simp [hM_pos.ne', Real.pi_ne_zero]; ring
    rw [hjensen]; dsimp only [C_lo]; linarith
  have hmul := (div_le_iff₀ (sub_pos.mpr hslope_gt)).mp
    (le_max_right ((M : ℝ) * (R_z + ‖c₀‖ + 1)) ((C_up + C_lo + 1) / (c_lo - c_hi)))
  linarith

private lemma analytic_eq_on_im_ne_zero {f g : ℂ → ℂ} {N : ℕ}
    (hf : AnalyticOnNhd ℂ f Set.univ)
    (hg : AnalyticOnNhd ℂ g {w : ℂ | -(N : ℝ) < w.re ∧ w.im ≠ 0})
    (heq : ∀ w : ℂ, 0 < w.re → f w = g w)
    {z : ℂ} (hz_re : -(N : ℝ) < z.re) (hz_im : z.im ≠ 0) :
    f z = g z := by
  have hopen_re : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const Complex.continuous_re
  have hconv : ∀ s : ℝ, Convex ℝ {w : ℂ | -(N : ℝ) < w.re ∧ 0 < s * w.im} := fun s ↦
    convex_iff_forall_pos.mpr fun x hx y hy c d hc hd hcd ↦ ⟨by
      simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]; nlinarith [hx.1, hy.1], by
      simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero]; nlinarith [hx.2, hy.2]⟩
  set s : ℝ := if 0 < z.im then 1 else -1
  have hs_z : 0 < s * z.im := by
    dsimp only [s]; split_ifs with h
    · simpa using h
    · push Not at h; have hlt := lt_of_le_of_ne h hz_im; linarith
  let U : Set ℂ := {w : ℂ | -(N : ℝ) < w.re ∧ 0 < s * w.im}
  have hU_sub : U ⊆ {w : ℂ | -(N : ℝ) < w.re ∧ w.im ≠ 0} := fun w hw ↦
    ⟨hw.1, fun h0 ↦ by
      have h2 : 0 < s * w.im := hw.2; rw [h0, mul_zero] at h2; exact lt_irrefl 0 h2⟩
  have hx₀_U : ((1 : ℂ) + (s : ℂ) * Complex.I) ∈ U :=
    ⟨by simp; linarith [Nat.cast_nonneg (α := ℝ) N], by simp [s]; split_ifs <;> norm_num⟩
  have hev : f =ᶠ[𝓝 ((1 : ℂ) + (s : ℂ) * Complex.I)] g :=
    Filter.eventually_of_mem
      (hopen_re.mem_nhds (by simp : (0 : ℝ) < ((1 : ℂ) + (s : ℂ) * Complex.I).re))
      fun w hw ↦ heq w hw
  exact (hf.mono (Set.subset_univ U)).eqOn_of_preconnected_of_eventuallyEq (hg.mono hU_sub)
    (hconv s).isPreconnected hx₀_U hev ⟨hz_re, hs_z⟩

/-- **Full-disk channel uniqueness**: if $u \in C^\infty(\mathbb{R}, \mathbb{C})$ vanishes on
$[R_0, \infty)$ for some $0 < R_0 < R$ and its broken-ray channel integral
`channelIntegral R θ n α u` vanishes on $(0, R)$ with $0 < \theta < \pi / 2$ and $\|\alpha\| = 1$,
then $u(r) = 0$ for all $r \ge 0$. -/
theorem eq_zero_of_channelIntegral_eqOn_Ioo {R θ : ℝ} (hR : 0 < R)
    (hθ₀ : 0 < θ) (hθ₁ : θ < Real.pi / 2)
    (n : ℤ) {α : ℂ} (hα : ‖α‖ = 1) {u : ℝ → ℂ}
    (hu_diff : ContDiff ℝ ∞ u)
    (hu_supp : ∃ R₀ : ℝ, 0 < R₀ ∧ R₀ < R ∧ ∀ r : ℝ, R₀ ≤ r → u r = 0)
    (hzero : ∀ t ∈ Set.Ioo 0 R, channelIntegral R θ n α u t = 0) :
    ∀ r : ℝ, 0 ≤ r → u r = 0 := by
  obtain ⟨R₀, hR₀_pos, hR₀_lt, hu_R₀⟩ := hu_supp
  have hα_ne : α ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hα; norm_num at hα
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ₀ (by linarith [Real.pi_pos])
  have hcos_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ₁⟩
  have hsin_lt : Real.sin θ < 1 := by nlinarith [Real.sin_sq_add_cos_sq θ]
  have hu_R : ∀ r : ℝ, R ≤ r → u r = 0 := fun r hr ↦ hu_R₀ r (hR₀_lt.le.trans hr)
  let g : ℝ → ℂ := channelIntegral R θ n α u
  have hg_zero_hi : ∀ t : ℝ, R₀ / Real.sin θ ≤ t → g t = 0 := fun t ht ↦ by
    have ht_ge_R₀ : R₀ ≤ t := ((le_div_iff₀ hsin_pos).mpr (by nlinarith)).trans ht
    have hrad : (∫ r in t..R, u r) = 0 := by
      rcases le_or_gt R t with hRt | htR
      · rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le hRt,
          MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun r (hr : r ∈ Set.Ioc R t) ↦
            hu_R₀ r (hR₀_lt.le.trans hr.1.le), neg_zero]
      · rw [intervalIntegral.integral_of_le htR.le,
          MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun r (hr : r ∈ Set.Ioc t R) ↦
            hu_R₀ r (ht_ge_R₀.trans hr.1.le)]
    have hscat : brokenRayAngularIntegral θ n u t = 0 := by
      rw [brokenRayAngularIntegral_apply]
      refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun s _ ↦ ?_
      have hnorm : R₀ ≤ ‖scatterPoint t θ s‖ := calc
        R₀ = (R₀ / Real.sin θ) * Real.sin θ := (div_mul_cancel₀ R₀ hsin_pos.ne').symm
        _ ≤ t * Real.sin θ := mul_le_mul_of_nonneg_right ht hsin_pos.le
        _ ≤ ‖scatterPoint t θ s‖ := scatterPoint_norm_ge_mul_sin
      rw [hu_R₀ _ hnorm, zero_mul]
    change channelIntegral R θ n α u t = 0
    rw [channelIntegral_apply, hrad, hscat, mul_zero, add_zero]
  by_cases hcase : R₀ ≤ R * Real.sin θ
  · have hall : ∀ t : ℝ, 0 < t → channelIntegral R θ n α u t = 0 := fun t ht ↦
      (lt_or_ge t R).elim (fun hlt ↦ hzero t ⟨ht, hlt⟩)
        (fun hge ↦ hg_zero_hi t (((div_le_iff₀ hsin_pos).mpr hcase).trans hge))
    refine eq_zero_of_mellinSymbol_mul_mellin_eq_zero hR hθ₀ hθ₁ n hα_ne
      hu_diff.continuous hu_R fun s hs ↦ ?_
    rw [← (mellin_channelIntegral hR hθ₀ hθ₁ hu_diff.continuous hu_R n α hs).2, mellin]
    exact MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ by
      rw [hall t ht, smul_zero]
  · push Not at hcase
    have hR_lt_hi : R < R₀ / Real.sin θ := (lt_div_iff₀ hsin_pos).mpr hcase
    have hg_int_Ioi : IntegrableOn g (Set.Ioi 0) :=
      ((mellin_channelIntegral hR hθ₀ hθ₁ hu_diff.continuous hu_R n α (s := (2 : ℂ))
        (by norm_num)).1).congr_fun (fun t _ ↦ by
          simp only [show (2 : ℂ) - 1 - 1 = 0 by norm_num, Complex.cpow_zero, one_smul]; rfl)
        measurableSet_Ioi
    have hg_int : IntervalIntegrable g volume R (R₀ / Real.sin θ) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hR_lt_hi.le).mpr
        (hg_int_Ioi.mono_set (Set.Ioc_subset_Ioi_self.trans (Set.Ioi_subset_Ioi hR.le)))
    let L : ℂ → ℂ := fun z ↦ ∫ t in R..(R₀ / Real.sin θ), (t : ℂ) ^ (z - 1) * g t
    let tildeL : ℂ → ℂ := fun z ↦ (R : ℂ) ^ (-z) * L z
    have hL_an : AnalyticOnNhd ℂ L Set.univ := analyticOnNhd_cpow_integral_Icc hR hR_lt_hi hg_int
    have htildeL_an : AnalyticOnNhd ℂ tildeL Set.univ := by
      have hpow_diff : Differentiable ℂ (fun z : ℂ ↦ (R : ℂ) ^ (-z)) := fun z ↦ by
        have hd : HasDerivAt (fun w : ℂ ↦ (R : ℂ) ^ (-w))
            ((R : ℂ) ^ (-z) * (Real.log R : ℂ) * (-1)) z := by
          simpa [Function.comp_def] using (hasDerivAt_ofReal_const_cpow hR (-z)).comp z
            (hasDerivAt_id z).neg
        exact hd.differentiableAt
      exact (hpow_diff.differentiableOn.analyticOnNhd isOpen_univ).mul hL_an
    have hL_eq_mellin : ∀ z : ℂ, 0 < z.re →
        L z = mellinSymbolExt θ n α z * mellin u (z + 1) := fun z hz ↦ by
      have hm := (mellin_channelIntegral hR hθ₀ hθ₁ hu_diff.continuous hu_R n α
        (s := z + 1) (by simp [hz])).2
      rw [add_sub_cancel_right] at hm
      rw [mellinSymbolExt_eq_mellinSymbol hθ₀ hθ₁ n α hz, ← hm, mellin]
      dsimp only [L]
      rw [intervalIntegral.integral_of_le hR_lt_hi.le, MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← MeasureTheory.integral_indicator measurableSet_Ioo,
        ← MeasureTheory.integral_indicator measurableSet_Ioi]
      refine MeasureTheory.integral_congr_ae ?_
      filter_upwards [show ∀ᵐ t : ℝ ∂volume, t ≠ R by rw [ae_iff]; simp] with t htR
      by_cases ht0 : 0 < t
      · by_cases ht_lt : t < R
        · rw [Set.indicator_of_notMem (s := Set.Ioo R (R₀ / Real.sin θ))
              (fun h ↦ ht_lt.not_gt h.1),
            Set.indicator_of_mem (s := Set.Ioi 0) ht0, smul_eq_mul, hzero t ⟨ht0, ht_lt⟩, mul_zero]
        · push Not at ht_lt
          have hRt : R < t := lt_of_le_of_ne ht_lt (Ne.symm htR)
          by_cases ht_hi : t < R₀ / Real.sin θ
          · rw [Set.indicator_of_mem (s := Set.Ioo R (R₀ / Real.sin θ)) ⟨hRt, ht_hi⟩,
              Set.indicator_of_mem (s := Set.Ioi 0) ht0, smul_eq_mul]
          · push Not at ht_hi
            rw [Set.indicator_of_notMem (s := Set.Ioo R (R₀ / Real.sin θ))
                (fun h ↦ ht_hi.not_gt h.2),
              Set.indicator_of_mem (s := Set.Ioi 0) ht0, smul_eq_mul,
              show channelIntegral R θ n α u t = 0 from hg_zero_hi t ht_hi, mul_zero]
      · rw [Set.indicator_of_notMem (s := Set.Ioo R (R₀ / Real.sin θ))
            (fun h ↦ ht0 (hR.trans h.1)), Set.indicator_of_notMem (s := Set.Ioi 0) ht0]
    have hL_zero_of_sym : ∀ z : ℂ, z.im ≠ 0 → mellinSymbolExt θ n α z = 0 → tildeL z = 0 := by
      intro z hzim hsym0
      set N : ℕ := Nat.floor (max 0 (-z.re)) + 1
      have hz_re : -(N : ℝ) < z.re := by
        have h1 : max 0 (-z.re) < (N : ℝ) := by
          dsimp only [N]; exact_mod_cast Nat.lt_floor_add_one (max 0 (-z.re))
        linarith [le_max_right 0 (-z.re)]
      let uN : ℂ → ℂ := fun w ↦
        (-1 : ℂ) ^ N / (∏ j ∈ Finset.range N, (w + 1 + (j : ℂ))) *
          ∫ r in (0 : ℝ)..R₀, (r : ℂ) ^ (w + (N : ℂ)) * iteratedDeriv N u r
      let S_N : Set ℂ := {w : ℂ | -(N : ℝ) < w.re ∧ w.im ≠ 0}
      have huN_an : AnalyticOnNhd ℂ uN S_N := by
        have hint_an : AnalyticOnNhd ℂ
            (fun w : ℂ ↦ ∫ r in (0 : ℝ)..R₀, (r : ℂ) ^ (w + (N : ℂ)) * iteratedDeriv N u r) S_N :=
          (analyticOnNhd_cpow_integral_zero_R₀ hR₀_pos N
            ((hu_diff.of_le (by simp)).continuous_iteratedDeriv N le_rfl)).mono fun _ hw ↦ hw.1
        have hprod_an : AnalyticOnNhd ℂ
            (fun w : ℂ ↦ ∏ j ∈ Finset.range N, (w + 1 + (j : ℂ))) S_N := fun _ _ ↦
          Finset.analyticAt_fun_prod (Finset.range N) fun _ _ ↦
            (analyticAt_id.add analyticAt_const).add analyticAt_const
        refine (analyticOnNhd_const.div hprod_an fun w hw ↦ ?_).mul hint_an
        rw [Finset.prod_ne_zero_iff]
        intro j _ h0; have him := congrArg Complex.im h0
        simp only [Complex.add_im, Complex.one_im, Complex.natCast_im, add_zero,
          Complex.zero_im] at him
        exact hw.2 him
      have hsym_an : AnalyticOnNhd ℂ (mellinSymbolExt θ n α) S_N :=
        (analyticOnNhd_mellinSymbolExt hθ₀ hθ₁ n α).mono fun _ hw ↦ hw.2
      have hL_eq_z := analytic_eq_on_im_ne_zero hL_an (hsym_an.mul huN_an)
        (fun w hw ↦ by
          rw [hL_eq_mellin w hw,
            mellin_eq_ibp_iteratedDeriv hR₀_pos N (hu_diff.of_le (by simp)) hu_R₀ hw])
        hz_re hzim
      dsimp only [tildeL]; rw [hL_eq_z, hsym0, zero_mul, mul_zero]
    set a : ℝ := -Real.log (Real.sin θ)
    set x₀ : ℝ := Real.log (R / R₀)
    have ha_pos : 0 < a := neg_pos.mpr (Real.log_neg hsin_pos hsin_lt)
    have hx₀_pos : 0 < x₀ := Real.log_pos ((one_lt_div hR₀_pos).mpr hR₀_lt)
    have hax_eq : a - x₀ = Real.log (R₀ / (R * Real.sin θ)) := by
      dsimp only [a, x₀]
      rw [Real.log_div hR.ne' hR₀_pos.ne', Real.log_div hR₀_pos.ne' (mul_pos hR hsin_pos).ne',
        Real.log_mul hR.ne' hsin_pos.ne']; ring
    have hax_pos : 0 < a - x₀ := by
      rw [hax_eq]; exact Real.log_pos ((one_lt_div (mul_pos hR hsin_pos)).mpr hcase)
    set C₀ : ℝ := max 1 (R⁻¹ * ∫ t in R..(R₀ / Real.sin θ), ‖g t‖)
    have htilde_bound : ∀ z : ℂ, ‖tildeL z‖ ≤ C₀ * Real.exp ((a - x₀) * max z.re 0) := fun z ↦ by
      dsimp only [tildeL, L]
      rw [← intervalIntegral.integral_const_mul]
      have hint_norm := intervalIntegral.norm_integral_le_integral_norm (μ := volume) (a := R)
        (b := R₀ / Real.sin θ) (f := fun t : ℝ ↦ (R : ℂ) ^ (-z) * ((t : ℂ) ^ (z - 1) * g t))
        hR_lt_hi.le
      have hint_le : (∫ t in R..(R₀ / Real.sin θ), ‖(R : ℂ) ^ (-z) * ((t : ℂ) ^ (z - 1) * g t)‖) ≤
          ∫ t in R..(R₀ / Real.sin θ), (Real.exp ((a - x₀) * max z.re 0) * R⁻¹) * ‖g t‖ := by
        refine intervalIntegral.integral_mono_on hR_lt_hi.le ?_ (hg_int.norm.const_mul _)
          fun t ht ↦ ?_
        · refine ((hg_int.continuousOn_mul (by
            rw [Set.uIcc_of_le hR_lt_hi.le]
            exact fun x hx ↦ (Complex.continuousAt_ofReal_cpow_const x (z - 1)
              (Or.inr (hR.trans_le hx.1).ne')).continuousWithinAt)).const_mul _).norm
        · have ht_pos : 0 < t := hR.trans_le ht.1
          have hnorm_eq : ‖(R : ℂ) ^ (-z) * ((t : ℂ) ^ (z - 1) * g t)‖ =
              (t / R) ^ z.re * t⁻¹ * ‖g t‖ := by
            rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hR, Complex.neg_re,
              Complex.norm_cpow_eq_rpow_re_of_pos ht_pos, Complex.sub_re, Complex.one_re,
              Real.rpow_sub ht_pos, Real.rpow_one, Real.rpow_neg hR.le,
              Real.div_rpow ht_pos.le hR.le]
            ring
          rw [hnorm_eq]
          have htr_ge : 1 ≤ t / R := (one_le_div hR).mpr ht.1
          have htr_le : t / R ≤ R₀ / (R * Real.sin θ) := by
            rw [div_le_div_iff₀ hR (mul_pos hR hsin_pos)]
            have h1 := (le_div_iff₀ hsin_pos).mp ht.2; nlinarith
          have hpow : (t / R) ^ z.re ≤ Real.exp ((a - x₀) * max z.re 0) := by
            rw [hax_eq, ← Real.rpow_def_of_pos (by positivity)]
            exact (Real.rpow_le_rpow_of_exponent_le htr_ge (le_max_left z.re 0)).trans
              (Real.rpow_le_rpow (by positivity) htr_le (le_max_right z.re 0))
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul hpow (inv_anti₀ hR ht.1) (by positivity) (Real.exp_nonneg _))
            (norm_nonneg _)
      rw [intervalIntegral.integral_const_mul] at hint_le
      have hcomb : ‖∫ t in R..(R₀ / Real.sin θ), (R : ℂ) ^ (-z) * ((t : ℂ) ^ (z - 1) * g t)‖ ≤
          (R⁻¹ * ∫ t in R..(R₀ / Real.sin θ), ‖g t‖) * Real.exp ((a - x₀) * max z.re 0) := by
        linarith [hint_norm.trans hint_le]
      exact hcomb.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_nonneg _))
    have hzeros_tilde : ∃ (C_z R_z : ℝ), 0 < R_z ∧ ∀ r : ℝ, R_z ≤ r →
        ∃ S : Finset ℂ, (∀ z ∈ S, ‖z‖ ≤ r ∧ tildeL z = 0) ∧
          (a / Real.pi) * r - C_z ≤ (S.card : ℝ) := by
      obtain ⟨C_z, R_z, hRz, hZ⟩ := exists_many_zeros_mellinSymbolExt hθ₀ hθ₁ n hα
      refine ⟨C_z, R_z, hRz, fun r hr ↦ ?_⟩
      obtain ⟨S, hSp, hSc⟩ := hZ r hr
      exact ⟨S, fun z hz ↦ ⟨(hSp z hz).2.1, hL_zero_of_sym z (hSp z hz).1 (hSp z hz).2.2⟩, hSc⟩
    have htilde_zero := eq_zero_of_analytic_exp_bound_and_many_zeros htildeL_an ha_pos hx₀_pos
      hax_pos (le_max_left _ _) htilde_bound hzeros_tilde
    have hL_zero : ∀ z : ℂ, L z = 0 := fun z ↦
      (mul_eq_zero.mp (htilde_zero z)).resolve_left
        (Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr hR.ne')))
    refine eq_zero_of_mellinSymbol_mul_mellin_eq_zero hR hθ₀ hθ₁ n hα_ne
      hu_diff.continuous hu_R fun s hs ↦ ?_
    have hz : 0 < (s - 1).re := by simp [hs]
    have h1 := hL_eq_mellin (s - 1) hz
    rw [hL_zero (s - 1), mellinSymbolExt_eq_mellinSymbol hθ₀ hθ₁ n α hz, sub_add_cancel] at h1
    exact h1.symm

end FullDiskChannelUniqueness

end Papers.arxiv_2502_05128
