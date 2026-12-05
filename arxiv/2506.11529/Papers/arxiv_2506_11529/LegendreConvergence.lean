module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maksym Kyselov, "Error Analysis of
   Truncation Legendre Method for Solving Numerical Differentiation", arXiv:2506.11529,
   https://arxiv.org/abs/2506.11529. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_11529.LegendreDerivativeBounds
public import Papers.arxiv_2506_11529.SummationBounds

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.MeasureTheory.Function.L2Space

/-!
# Convergence of Fourier–Legendre Series and Termwise Derivatives

Formalizes uniform convergence of Fourier–Legendre expansions (`\ref{function}`) and termwise
differentiated series (`\ref{r_deriv}`), weighted Wiener coefficient summability, $C^r([-1, 1])$
representative existence under $\mu > 2r - 1/s + 3/2$, and the $L^2([-1, 1])$ derivative operator
`legendreDerivLp` / `legendreDerivL2Fun` under $\mu > 2r - 1/s + 1/2$.

## Main declarations

* `Papers.arxiv_2506_11529.tendstoUniformlyOn_partialSum_of_summable`: uniform convergence of
  the Fourier–Legendre series (`\ref{function}`) on $[-1, 1]$.
* `Papers.arxiv_2506_11529.tendstoUniformlyOn_truncationLegendreDerivExact_of_summable`:
  uniform convergence of the $r$-th derivative truncation series (`\ref{r_deriv}`).
* `Papers.arxiv_2506_11529.summable_rpow_mul_abs_fourierLegendreCoeff`,
  `Papers.arxiv_2506_11529.summable_sqrt_add_half_mul_abs_fourierLegendreCoeff`:
  weighted Wiener coefficient summability lemmas.
* `Papers.arxiv_2506_11529.exists_contDiffOn_ae_eq_of_memWeightedWiener`: existence of a
  $C^r([-1, 1])$ representative equal to the Fourier–Legendre series (`\ref{function}`,
  `\ref{r_deriv}`) for $f \in W_s^\mu$ with $\mu > 2r - 1/s + 3/2$.
* `Papers.arxiv_2506_11529.legendreDerivLp`,
  `Papers.arxiv_2506_11529.legendreDerivL2Fun`: $L^2([-1, 1])$ derivative operator as the
  $L^2$-limit of $\mathcal{D}_N^{(r)} f$ under $\mu > 2r - 1/s + 1/2$, together with
  `Papers.arxiv_2506_11529.legendreDerivL2Fun_ae_eq_iteratedDerivWithin`.

## Source correspondence

* `Legandre_Kyselov_fin.tex`: Section 1 (lines 172–179, equations
  `\label{function}` and `\label{r_deriv}`), Section 2 (lines 222–273), and Section 3 (lines
  366–441).

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Set Filter TopologicalSpace
open scoped Polynomial Real Topology ENNReal

namespace Papers.arxiv_2506_11529

private lemma memLp_two_of_continuousOn {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc (-1 : ℝ) 1)) : MemLp g 2 intervalMeasure := by
  have : IsFiniteMeasure intervalMeasure := isFiniteMeasure_intervalMeasure
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  exact (memLp_top_of_bound (hg.aestronglyMeasurable measurableSet_Icc) C
    ((ae_restrict_mem measurableSet_Icc).mono fun t ht ↦ hC t ht)).mono_exponent (by norm_num)

private lemma intervalIntegral_finset_sum_fun (s : Finset ℕ) (F : ℕ → ℝ → ℝ)
    (hF : ∀ k ∈ s, IntervalIntegrable (F k) volume (-1) 1) :
    ∫ t in (-1 : ℝ)..1, ∑ k ∈ s, F k t = ∑ k ∈ s, ∫ t in (-1 : ℝ)..1, F k t := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih =>
    have hs : ∀ k ∈ s, IntervalIntegrable (F k) volume (-1) 1 :=
      fun k hk ↦ hF k (Finset.mem_cons_of_mem hk)
    have hsum : IntervalIntegrable (fun t ↦ ∑ k ∈ s, F k t) volume (-1) 1 :=
      (IntervalIntegrable.sum s hs).congr fun t _ ↦ Finset.sum_apply t s F
    simp only [Finset.sum_cons]
    rw [intervalIntegral.integral_add (hF a (Finset.mem_cons_self a s)) hsum, ih hs]

private lemma ae_eq_of_fourierLegendreCoeff_eq {f g : ℝ → ℝ}
    (hf : MemLp f 2 intervalMeasure) (hg : MemLp g 2 intervalMeasure)
    (hcoeff : ∀ k : ℕ, fourierLegendreCoeff f k = fourierLegendreCoeff g k) :
    f =ᵐ[intervalMeasure] g := by
  let d : ℝ → ℝ := fun t ↦ f t - g t
  have hd_mem : MemLp d 2 intervalMeasure := hf.sub hg
  have hd_coeff : ∀ k : ℕ, fourierLegendreCoeff d k = 0 := fun k ↦ by
    rw [fourierLegendreCoeff_sub (intervalIntegrable_of_memLp_two hf)
      (intervalIntegrable_of_memLp_two hg), hcoeff k, sub_self]
  have hint_zero : ∫ t in (-1 : ℝ)..1, (d t) ^ 2 = 0 := by
    rw [← tsum_fourierLegendreCoeff_sq_eq_integral_sq hd_mem]; simp [hd_coeff]
  rw [intervalIntegral.integral_of_le (by norm_num),
    integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp
        (intervalIntegrable_sq_of_memLp_two hd_mem))] at hint_zero
  have hcongr : intervalMeasure = volume.restrict (Set.Ioc (-1 : ℝ) 1) :=
    (Measure.restrict_congr_set Ioc_ae_eq_Icc).symm
  rw [hcongr]; filter_upwards [hint_zero] with t ht
  have h0 : d t = 0 := sq_eq_zero_iff.mp ht; dsimp [d] at h0; linarith

private lemma eqOn_Icc_of_continuousOn_of_integral_sq_eq_zero {h : ℝ → ℝ}
    (hh : ContinuousOn h (Set.Icc (-1 : ℝ) 1)) (hint : ∫ t in (-1 : ℝ)..1, (h t) ^ 2 = 0) :
    Set.EqOn h 0 (Set.Icc (-1 : ℝ) 1) := by
  have hae : h =ᵐ[intervalMeasure] fun _ ↦ 0 :=
    ae_eq_of_fourierLegendreCoeff_eq (memLp_two_of_continuousOn hh)
      (memLp_two_of_continuousOn continuousOn_const) fun k ↦ by
        rw [fourierLegendreCoeff_def, fourierLegendreCoeff_zero]
        let φ := fun t ↦ (orthonormalLegendre k).eval t
        let I := ∫ t in (-1 : ℝ)..1, h t * φ t
        let C := ∫ t in (-1 : ℝ)..1, (φ t) ^ 2
        have hI_bound : ∀ ε : ℝ, 0 < ε → ε * |I| ≤ (1 / 2) * ε ^ 2 * C := fun ε hε ↦ by
          have hpt : ∀ t ∈ Set.Icc (-1 : ℝ) 1,
              |h t * (ε * φ t)| ≤ (1 / 2) * (h t) ^ 2 + (1 / 2) * ε ^ 2 * (φ t) ^ 2 := fun t _ ↦ by
            rw [abs_mul, abs_mul, abs_of_pos hε]
            nlinarith [sq_nonneg (|h t| - ε * |φ t|), sq_abs (h t), sq_abs (φ t)]
          have hint1 : IntervalIntegrable (fun t ↦ h t * (ε * φ t)) volume (-1) 1 :=
            (hh.mul ((orthonormalLegendre k).continuous.continuousOn.const_mul
              ε)).intervalIntegrable_of_Icc (by norm_num)
          have hint_h2 : IntervalIntegrable (fun t ↦ (1 / 2) * (h t) ^ 2) volume (-1) 1 := by
            simpa [sq] using ((hh.mul hh).const_mul (1 / 2)).intervalIntegrable_of_Icc (by norm_num)
          have hint_φ2 : IntervalIntegrable
              (fun t ↦ (1 / 2) * ε ^ 2 * (φ t) ^ 2) volume (-1) 1 :=
            (by fun_prop : Continuous fun t : ℝ ↦
              (1 / 2) * ε ^ 2 * ((orthonormalLegendre k).eval t) ^ 2).intervalIntegrable (-1) 1
          have habs_int :=
            (intervalIntegral.abs_integral_le_integral_abs (a := -1) (b := 1) (by norm_num)).trans
              (intervalIntegral.integral_mono_on (a := -1) (b := 1) (by norm_num)
                hint1.abs (hint_h2.add hint_φ2) hpt)
          have hlhs : |∫ t in (-1 : ℝ)..1, h t * (ε * φ t)| = ε * |I| := by
            rw [show (fun t ↦ h t * (ε * φ t)) = fun t ↦ ε * (h t * φ t) by ext t; ring,
              intervalIntegral.integral_const_mul, abs_mul, abs_of_pos hε]
          have hrhs : ∫ t in (-1 : ℝ)..1,
              ((1 / 2) * (h t) ^ 2 + (1 / 2) * ε ^ 2 * (φ t) ^ 2) = (1 / 2) * ε ^ 2 * C := by
            rw [intervalIntegral.integral_add hint_h2 hint_φ2,
              intervalIntegral.integral_const_mul, hint, mul_zero, zero_add,
              intervalIntegral.integral_const_mul]
          linarith
        have hI0 : |I| ≤ 0 := by
          refine le_of_forall_pos_le_add fun η hη ↦ ?_
          rw [zero_add]
          let ε := η / (|C| + 1)
          have hε : 0 < ε := div_pos hη (by positivity)
          have hb := hI_bound ε hε
          rw [← le_div_iff₀' hε] at hb
          have hdiv : ((1 / 2) * ε ^ 2 * C) / ε = (1 / 2) * ε * C := by
            field_simp [hε.ne']
          rw [hdiv] at hb
          have hC_le : C ≤ |C| + 1 := by linarith [le_abs_self C]
          have hhalf : (1 / 2) * ε * C ≤ ε * (|C| + 1) := by
            have h1 : (1 / 2) * C ≤ |C| + 1 := by linarith [abs_nonneg C]
            exact (mul_le_mul_of_nonneg_left h1 hε.le).trans_eq' (by ring)
          have heq_η : ε * (|C| + 1) = η := div_mul_cancel₀ η (by positivity)
          linarith
        exact abs_nonpos_iff.mp hI0
  exact Measure.eqOn_of_ae_eq hae hh continuousOn_const
    (by rw [interior_Icc, closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1)])

private lemma iterate_derivative_finset_sum (r : ℕ) (s : Finset ℕ) (g : ℕ → ℝ[X]) :
    Polynomial.derivative^[r] (∑ j ∈ s, g j) = ∑ j ∈ s, Polynomial.derivative^[r] (g j) := by
  induction r with
  | zero => rfl
  | succ r ih => simp only [Function.iterate_succ_apply', ih, map_sum]

private lemma iterate_derivative_C_mul (r : ℕ) (c : ℝ) (p : ℝ[X]) :
    Polynomial.derivative^[r] (Polynomial.C c * p) =
      Polynomial.C c * Polynomial.derivative^[r] p := by
  induction r with
  | zero => rfl
  | succ r ih => simp only [Function.iterate_succ_apply', ih, Polynomial.derivative_C_mul]

private lemma polynomial_sum_range_iterate_derivative (r N : ℕ) (f : ℝ → ℝ) :
    Polynomial.derivative^[r] (∑ k ∈ Finset.range (N + 1),
      Polynomial.C (fourierLegendreCoeff f k) * orthonormalLegendre k) =
    truncationLegendreDerivExact r N f := by
  rw [iterate_derivative_finset_sum]; simp_rw [iterate_derivative_C_mul]
  rw [truncationLegendreDerivExact_def, truncationLegendreDeriv_def]
  have hsub : Finset.Icc r N ⊆ Finset.range (N + 1) := fun k hk ↦
    Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega)
  refine (Finset.sum_subset hsub fun k hk_range hk_not ↦ ?_).symm
  have hkr : k < r := by
    have := Finset.mem_range.mp hk_range; rw [Finset.mem_Icc, not_and_or] at hk_not; omega
  simp [Polynomial.iterate_derivative_eq_zero (by rw [natDegree_orthonormalLegendre]; exact hkr)]

private lemma truncation_eval_eq_range_sum (r N : ℕ) (f : ℝ → ℝ) (t : ℝ) :
    (truncationLegendreDerivExact r N f).eval t = ∑ k ∈ Finset.range (N + 1),
      fourierLegendreCoeff f k * (Polynomial.derivative^[r] (orthonormalLegendre k)).eval t := by
  rw [← polynomial_sum_range_iterate_derivative r N f, iterate_derivative_finset_sum]
  simp_rw [iterate_derivative_C_mul]
  simpa only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C] using
    map_sum (Polynomial.evalRingHom t) (fun k ↦ Polynomial.C (fourierLegendreCoeff f k) *
      (Polynomial.derivative^[r] (orthonormalLegendre k))) (Finset.range (N + 1))

private lemma tendsto_integral_of_tendstoUniformlyOn_uIcc {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ}
    {a b : ℝ} (hF : ∀ N, IntervalIntegrable (F N) volume a b)
    (hG : IntervalIntegrable G volume a b)
    (hunif : TendstoUniformlyOn F G atTop (Set.uIcc a b)) :
    Tendsto (fun N : ℕ ↦ ∫ t in a..b, F N t) atTop (nhds (∫ t in a..b, G t)) := by
  rw [Metric.tendstoUniformlyOn_iff] at hunif; rw [Metric.tendsto_atTop]
  intro ε hε; let len := |b - a| + 1
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hunif (ε / len) (by positivity))
  refine ⟨N₀, fun N hN ↦ ?_⟩
  rw [Real.dist_eq, ← intervalIntegral.integral_sub (hF N) hG]
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const (C := ε / len)
    (f := fun t ↦ F N t - G t) (a := a) (b := b) fun t ht ↦ by
      rw [Real.norm_eq_abs, abs_sub_comm]; exact (hN₀ N hN t (Set.uIoc_subset_uIcc ht)).le
  rw [Real.norm_eq_abs] at hb
  calc |∫ t in a..b, (F N t - G t)| ≤ (ε / len) * |b - a| := hb
    _ < ε := by rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith [abs_nonneg (b - a)]

private lemma continuous_sum_iterate_orthonormal (m N : ℕ) (c : ℕ → ℝ) :
    Continuous (fun t ↦ ∑ k ∈ Finset.range N,
      c k * (Polynomial.derivative^[m] (orthonormalLegendre k)).eval t) := by fun_prop

private lemma hasDerivAt_poly_eval (p : ℝ[X]) (x : ℝ) :
    HasDerivAt (fun z ↦ p.eval z) ((Polynomial.derivative p).eval x) x := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq => simp only [Polynomial.eval_add, Polynomial.derivative_add]; exact ihp.add ihq
  | monomial n c =>
    have hpow : ∀ m : ℕ, HasDerivAt (fun z : ℝ ↦ z ^ m) ((m : ℝ) * x ^ (m - 1)) x := fun m ↦ by
      induction m with
      | zero => simpa using hasDerivAt_const x (1 : ℝ)
      | succ m ihm =>
        rcases m with _ | m
        · simpa using hasDerivAt_id' x
        · convert (hasDerivAt_id' x).mul ihm using 1
          · ext z; simp only [Pi.mul_apply]; ring
          · simp only [Nat.add_sub_cancel]; push_cast; ring
    simp only [Polynomial.eval_monomial, Polynomial.derivative_monomial]
    convert (hpow n).const_mul c using 1; ring

/-- Uniform convergence of the Fourier–Legendre series `(\ref{function})` on $[-1, 1]$
when $f$ is continuous on $[-1, 1]$ and
$\sum_{k=0}^\infty \sqrt{k + 1/2}\,\lvert\langle f, \varphi_k\rangle\rvert < \infty$. -/
theorem tendstoUniformlyOn_partialSum_of_summable {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc (-1 : ℝ) 1))
    (hsumm : Summable (fun k : ℕ ↦ Real.sqrt ((k : ℝ) + 1 / 2) * |fourierLegendreCoeff f k|)) :
    TendstoUniformlyOn
      (fun N t ↦ ∑ k ∈ Finset.range N, fourierLegendreCoeff f k * (orthonormalLegendre k).eval t)
      f atTop (Set.Icc (-1 : ℝ) 1) := by
  let u : ℕ → ℝ → ℝ := fun k t ↦ fourierLegendreCoeff f k * (orthonormalLegendre k).eval t
  have hunif : TendstoUniformlyOn (fun N t ↦ ∑ k ∈ Finset.range N, u k t)
      (fun t ↦ ∑' k : ℕ, u k t) atTop (Set.Icc (-1 : ℝ) 1) :=
    tendstoUniformlyOn_tsum_nat hsumm fun k t ht ↦ by
      rw [Real.norm_eq_abs, abs_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (abs_orthonormalLegendre_eval_le k ht) (abs_nonneg _)
  let g : ℝ → ℝ := fun t ↦ ∑' k : ℕ, u k t
  have hg_cont : ContinuousOn g (Set.Icc (-1 : ℝ) 1) := hunif.continuousOn
    (Eventually.of_forall fun N ↦
      (continuous_sum_iterate_orthonormal 0 N (fourierLegendreCoeff f)).continuousOn).frequently
  have hf2 : MemLp f 2 intervalMeasure := memLp_two_of_continuousOn hf
  have hint_zero : Tendsto
      (fun N : ℕ ↦ ∫ t in (-1 : ℝ)..1, (f t - ∑ k ∈ Finset.range N, u k t) ^ 2) atTop (nhds 0) := by
    simp_rw [show ∀ N : ℕ, ∫ t in (-1 : ℝ)..1, (f t - ∑ k ∈ Finset.range N, u k t) ^ 2 =
        (∫ t in (-1 : ℝ)..1, (f t) ^ 2) - ∑ k ∈ Finset.range N, (fourierLegendreCoeff f k) ^ 2 from
      fun N ↦ by linarith [integral_sub_partialSum_sq_add_sum_sq hf2 N]]
    have hparseval := (summable_fourierLegendreCoeff_sq hf2).hasSum.tendsto_sum_nat
    rw [tsum_fourierLegendreCoeff_sq_eq_integral_sq hf2] at hparseval
    convert (tendsto_const_nhds (x := ∫ t in (-1 : ℝ)..1, (f t) ^ 2)).sub hparseval using 1; simp
  have hunif_sq : TendstoUniformlyOn (fun N t ↦ (f t - ∑ k ∈ Finset.range N, u k t) ^ 2)
      (fun t ↦ (f t - g t) ^ 2) atTop (Set.uIcc (-1 : ℝ) 1) := by
    rw [Set.uIcc_of_le (by norm_num), Metric.tendstoUniformlyOn_iff]
    rw [Metric.tendstoUniformlyOn_iff] at hunif
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hf.sub hg_cont)
    intro ε hε; let δ := min 1 (ε / (2 * max M 1 + 2))
    have hδ : 0 < δ := lt_min zero_lt_one (by positivity)
    filter_upwards [hunif δ hδ] with N hN t ht; simp_rw [Real.dist_eq] at hN ⊢
    rw [show (f t - g t) ^ 2 - (f t - ∑ k ∈ Finset.range N, u k t) ^ 2 =
        (∑ k ∈ Finset.range N, u k t - g t) *
          (2 * (f t - g t) + (g t - ∑ k ∈ Finset.range N, u k t)) by ring, abs_mul]
    have h1 : |∑ k ∈ Finset.range N, u k t - g t| < δ := by rw [abs_sub_comm]; exact hN t ht
    have h2 : |2 * (f t - g t) + (g t - ∑ k ∈ Finset.range N, u k t)| ≤ 2 * max M 1 + 1 := by
      have habs := abs_add_le (2 * (f t - g t)) (g t - ∑ k ∈ Finset.range N, u k t)
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at habs
      have hMt : |f t - g t| ≤ M := by simpa [Pi.sub_apply, Real.norm_eq_abs] using hM t ht
      linarith [hMt.trans (le_max_left M 1), (hN t ht).le.trans (min_le_left _ _)]
    calc |∑ k ∈ Finset.range N, u k t - g t| *
          |2 * (f t - g t) + (g t - ∑ k ∈ Finset.range N, u k t)|
        ≤ δ * (2 * max M 1 + 1) := mul_le_mul h1.le h2 (abs_nonneg _) hδ.le
      _ ≤ (ε / (2 * max M 1 + 2)) * (2 * max M 1 + 1) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ < ε := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith [le_max_right M (1 : ℝ)]
  have hint_g := tendsto_integral_of_tendstoUniformlyOn_uIcc
    (fun N ↦ ((hf.sub (continuous_sum_iterate_orthonormal 0 N
      (fourierLegendreCoeff f)).continuousOn).pow 2).intervalIntegrable_of_Icc (by norm_num))
    (((hf.sub hg_cont).pow 2).intervalIntegrable_of_Icc (by norm_num)) hunif_sq
  exact hunif.congr_right fun t ht ↦ (sub_eq_zero.mp
    (eqOn_Icc_of_continuousOn_of_integral_sq_eq_zero
      (hf.sub hg_cont) (tendsto_nhds_unique hint_g hint_zero) ht)).symm

private lemma hasDerivWithinAt_of_tendstoUniformlyOn_deriv {m : ℕ} {f F G : ℝ → ℝ}
    (hF_unif : TendstoUniformlyOn (fun N t ↦ ∑ k ∈ Finset.range N,
      fourierLegendreCoeff f k * (Polynomial.derivative^[m] (orthonormalLegendre k)).eval t)
      F atTop (Set.Icc (-1 : ℝ) 1))
    (hG_unif : TendstoUniformlyOn (fun N t ↦ ∑ k ∈ Finset.range N,
      fourierLegendreCoeff f k * (Polynomial.derivative^[m + 1] (orthonormalLegendre k)).eval t)
      G atTop (Set.Icc (-1 : ℝ) 1))
    (hG_cont : ContinuousOn G (Set.Icc (-1 : ℝ) 1)) :
    ∀ t ∈ Set.Icc (-1 : ℝ) 1, HasDerivWithinAt F (G t) (Set.Icc (-1 : ℝ) 1) t := by
  let gExt : ℝ → ℝ := fun x ↦ G (Set.projIcc (-1) 1 (by norm_num) x)
  have hgExt_cont : Continuous gExt := hG_cont.comp_continuous
    (continuous_subtype_val.comp continuous_projIcc) fun x ↦ (Set.projIcc (-1) 1 (by norm_num) x).2
  have hgExt_eq : Set.EqOn gExt G (Set.Icc (-1 : ℝ) 1) := fun x hx ↦ by
    simp [gExt, Set.projIcc_of_mem (by norm_num : (-1 : ℝ) ≤ 1) hx]
  have hftc_lim : ∀ t ∈ Set.Icc (-1 : ℝ) 1, F t - F (-1) = ∫ v in (-1 : ℝ)..t, gExt v := by
    intro t ht
    have h_lhs := (hF_unif.tendsto_at ht).sub (hF_unif.tendsto_at ⟨le_rfl, by norm_num⟩)
    have h_eq_int : ∀ N : ℕ,
        (∑ k ∈ Finset.range N, fourierLegendreCoeff f k *
          (Polynomial.derivative^[m] (orthonormalLegendre k)).eval t) -
        (∑ k ∈ Finset.range N, fourierLegendreCoeff f k *
          (Polynomial.derivative^[m] (orthonormalLegendre k)).eval (-1)) =
        ∫ v in (-1 : ℝ)..t, ∑ k ∈ Finset.range N, fourierLegendreCoeff f k *
          (Polynomial.derivative^[m + 1] (orthonormalLegendre k)).eval v := fun N ↦ by
      have hd : ∀ x : ℝ, HasDerivAt
          (fun z ↦ ∑ k ∈ Finset.range N, fourierLegendreCoeff f k *
            (Polynomial.derivative^[m] (orthonormalLegendre k)).eval z)
          (∑ k ∈ Finset.range N, fourierLegendreCoeff f k *
            (Polynomial.derivative^[m + 1] (orthonormalLegendre k)).eval x) x := fun x ↦ by
        have hs := HasDerivAt.sum fun k (_ : k ∈ Finset.range N) ↦
          (hasDerivAt_poly_eval (Polynomial.derivative^[m] (orthonormalLegendre k)) x).const_mul
            (fourierLegendreCoeff f k)
        convert hs using 1
        · ext z; simp
        · exact Finset.sum_congr rfl fun k _ ↦ by rw [Function.iterate_succ_apply']
      exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hd x)
        ((continuous_sum_iterate_orthonormal (m + 1) N
          (fourierLegendreCoeff f)).intervalIntegrable _ _)).symm
    have hsub : Set.uIcc (-1 : ℝ) t ⊆ Set.Icc (-1 : ℝ) 1 := by
      rw [Set.uIcc_of_le ht.1]; exact Set.Icc_subset_Icc_right ht.2
    have h_rhs := tendsto_integral_of_tendstoUniformlyOn_uIcc
      (fun N ↦ (continuous_sum_iterate_orthonormal (m + 1) N
        (fourierLegendreCoeff f)).intervalIntegrable _ _)
      (hgExt_cont.intervalIntegrable _ _)
      ((hG_unif.mono hsub).congr_right (hgExt_eq.mono hsub).symm)
    simp_rw [h_eq_int] at h_lhs; exact tendsto_nhds_unique h_lhs h_rhs
  intro t ht; let H : ℝ → ℝ := fun x ↦ F (-1) + ∫ v in (-1 : ℝ)..x, gExt v
  have hH_deriv : HasDerivAt H (gExt t) t := by
    simpa [H] using (intervalIntegral.integral_hasDerivAt_right
      (hgExt_cont.intervalIntegrable (-1) t)
      (hgExt_cont.stronglyMeasurableAtFilter _ _) hgExt_cont.continuousAt).const_add (F (-1))
  rw [← hgExt_eq ht]
  exact hH_deriv.hasDerivWithinAt.congr (fun x hx ↦ by dsimp [H]; linarith [hftc_lim x hx])
    (by dsimp [H]; linarith [hftc_lim t ht])

private lemma tendstoUniformlyOn_truncation_of_range {r : ℕ} {f G : ℝ → ℝ}
    (hr : TendstoUniformlyOn (fun N t ↦ ∑ k ∈ Finset.range N, fourierLegendreCoeff f k *
      (Polynomial.derivative^[r] (orthonormalLegendre k)).eval t) G atTop (Set.Icc (-1 : ℝ) 1)) :
    TendstoUniformlyOn (fun N t ↦ (truncationLegendreDerivExact r N f).eval t)
      G atTop (Set.Icc (-1 : ℝ) 1) := by
  have hshift : TendstoUniformlyOn (fun N t ↦ ∑ k ∈ Finset.range (N + 1),
      fourierLegendreCoeff f k * (Polynomial.derivative^[r] (orthonormalLegendre k)).eval t)
      G atTop (Set.Icc (-1 : ℝ) 1) := by
    rw [Metric.tendstoUniformlyOn_iff] at hr ⊢
    intro ε hε; obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hr ε hε)
    rw [eventually_atTop]; exact ⟨N₀, fun N hN t ht ↦ hN₀ (N + 1) (by omega) t ht⟩
  exact hshift.congr (Eventually.of_forall fun N t _ ↦ (truncation_eval_eq_range_sum r N f t).symm)

private lemma tendstoUniformlyOn_derivSeries {r m : ℕ} (hmpos : 1 ≤ m) (hmr : m ≤ r) {f : ℝ → ℝ}
    (hsumm : Summable
      (fun k : ℕ ↦ (k : ℝ) ^ (2 * (r : ℝ) + 1 / 2) * |fourierLegendreCoeff f k|)) :
    TendstoUniformlyOn (fun N t ↦ ∑ k ∈ Finset.range N,
      fourierLegendreCoeff f k * (Polynomial.derivative^[m] (orthonormalLegendre k)).eval t)
      (legendreSeriesDeriv m f) atTop (Set.Icc (-1 : ℝ) 1) := by
  have hsumm_m : Summable (fun k : ℕ ↦ 2 ^ (2 * m + 1) *
      ((k : ℝ) ^ (2 * (m : ℝ) + 1 / 2) * |fourierLegendreCoeff f k|)) := by
    refine (hsumm.of_nonneg_of_le (fun _ ↦ by positivity) fun k ↦ ?_).mul_left _
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [Nat.cast_zero, Real.zero_rpow (by positivity), Real.zero_rpow (by positivity)]
    · exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hk)
        (by have : (m : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr hmr; linarith)) (abs_nonneg _)
  exact tendstoUniformlyOn_tsum_nat hsumm_m fun k t ht ↦ by
    rw [Real.norm_eq_abs, abs_mul, mul_comm (|fourierLegendreCoeff f k|), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (abs_iterate_derivative_orthonormalLegendre_eval_le hmpos k ht) (abs_nonneg _)

/-- Uniform convergence of the $r$-th derivative truncation series `(\ref{r_deriv})` on
$[-1, 1]$ when $f \in C^r([-1, 1])$ and
$\sum_{k=0}^\infty k^{2r + 1/2}\,\lvert\langle f, \varphi_k\rangle\rvert < \infty$. -/
theorem tendstoUniformlyOn_truncationLegendreDerivExact_of_summable (r : ℕ) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ r f (Set.Icc (-1 : ℝ) 1))
    (hsumm0 : Summable (fun k : ℕ ↦ Real.sqrt ((k : ℝ) + 1 / 2) * |fourierLegendreCoeff f k|))
    (hsumm : Summable
      (fun k : ℕ ↦ (k : ℝ) ^ (2 * (r : ℝ) + 1 / 2) * |fourierLegendreCoeff f k|)) :
    TendstoUniformlyOn (fun N t ↦ (truncationLegendreDerivExact r N f).eval t)
      (iteratedDerivWithin r f (Set.Icc (-1 : ℝ) 1)) atTop (Set.Icc (-1 : ℝ) 1) := by
  refine tendstoUniformlyOn_truncation_of_range ?_
  have hrange : ∀ m ≤ r, TendstoUniformlyOn (fun N t ↦ ∑ k ∈ Finset.range N,
      fourierLegendreCoeff f k * (Polynomial.derivative^[m] (orthonormalLegendre k)).eval t)
      (iteratedDerivWithin m f (Set.Icc (-1 : ℝ) 1)) atTop (Set.Icc (-1 : ℝ) 1) := by
    intro m hm; induction m with
    | zero =>
      simp only [Function.iterate_zero, id_eq, iteratedDerivWithin_zero]
      exact tendstoUniformlyOn_partialSum_of_summable hf.continuousOn hsumm0
    | succ m ih =>
      have hunif := tendstoUniformlyOn_derivSeries (by omega : 1 ≤ m + 1) hm hsumm
      have hg_cont := hunif.continuousOn (Eventually.of_forall fun N ↦
        (continuous_sum_iterate_orthonormal (m + 1) N
          (fourierLegendreCoeff f)).continuousOn).frequently
      have hderiv := hasDerivWithinAt_of_tendstoUniformlyOn_deriv (ih (by omega)) hunif hg_cont
      refine hunif.congr_right fun t ht ↦ ?_; rw [iteratedDerivWithin_succ]
      exact ((hderiv t ht).derivWithin ((uniqueDiffOn_Icc (by norm_num : (-1 : ℝ) < 1)) t ht)).symm
  exact hrange r le_rfl

/-! ### Weighted Wiener Summability and Smooth Representative (`\ref{function}`, `\ref{r_deriv}`) -/

/-- Weighted Wiener coefficient summability: if $1 \le s$, $\beta - \mu < 1/s - 1$, and
$f \in W_s^\mu$, then $\sum_{k=0}^\infty k^\beta \lvert \langle f, \varphi_k \rangle \rvert <
\infty$. -/
theorem summable_rpow_mul_abs_fourierLegendreCoeff {s μ β : ℝ} (hs : 1 ≤ s)
    (hβ : β - μ < 1 / s - 1) {f : ℝ → ℝ} (hf : MemWeightedWiener s μ f) :
    Summable (fun k : ℕ ↦ (k : ℝ) ^ β * |fourierLegendreCoeff f k|) := by
  have htail := (weighted_tail_sum_le hs hβ ((memWeightedWiener_iff s μ f).mp hf).2
    (M := 1) le_rfl).1
  rw [← summable_nat_add_iff 2] at htail ⊢
  exact htail.congr fun k ↦ by simp [show 1 < k + 2 by omega]

/-- Weighted Wiener summability of $\sqrt{k + 1/2}\,\lvert\langle f, \varphi_k\rangle\rvert$
when $1 \le s$ and $\mu > 3/2 - 1/s$. -/
theorem summable_sqrt_add_half_mul_abs_fourierLegendreCoeff {s μ : ℝ} (hs : 1 ≤ s)
    (hμ : 3 / 2 - 1 / s < μ) {f : ℝ → ℝ} (hf : MemWeightedWiener s μ f) :
    Summable (fun k : ℕ ↦ Real.sqrt ((k : ℝ) + 1 / 2) * |fourierLegendreCoeff f k|) := by
  have hbase := summable_rpow_mul_abs_fourierLegendreCoeff (β := 1 / 2) hs (by linarith) hf
  rw [← summable_nat_add_iff 1] at hbase ⊢
  refine (hbase.mul_left 2).of_nonneg_of_le (fun _ ↦ by positivity) fun k ↦ ?_
  have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := Nat.one_le_cast.mpr (by omega)
  have hsqrt : Real.sqrt (((k + 1 : ℕ) : ℝ) + 1 / 2) ≤ 2 * ((k + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) := by
    calc Real.sqrt (((k + 1 : ℕ) : ℝ) + 1 / 2)
        ≤ Real.sqrt (4 * ((k + 1 : ℕ) : ℝ)) := Real.sqrt_le_sqrt (by linarith)
      _ = 2 * ((k + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) := by
          rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
            Real.sqrt_sq (by norm_num), Real.sqrt_eq_rpow]
  calc Real.sqrt (((k + 1 : ℕ) : ℝ) + 1 / 2) * |fourierLegendreCoeff f (k + 1)|
      ≤ (2 * ((k + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ)) * |fourierLegendreCoeff f (k + 1)| :=
        mul_le_mul_of_nonneg_right hsqrt (abs_nonneg _)
    _ = _ := by ring

private lemma tendstoUniformlyOn_legendreSeriesDeriv {r m : ℕ} (hm : m ≤ r) {s μ : ℝ}
    (hs : 1 ≤ s) (hμ : 2 * (r : ℝ) - 1 / s + 3 / 2 < μ) {f : ℝ → ℝ}
    (hf : MemWeightedWiener s μ f) :
    TendstoUniformlyOn (fun N t ↦ ∑ k ∈ Finset.range N,
        fourierLegendreCoeff f k * (Polynomial.derivative^[m] (orthonormalLegendre k)).eval t)
      (legendreSeriesDeriv m f) atTop (Set.Icc (-1 : ℝ) 1) := by
  rcases Nat.eq_zero_or_pos m with rfl | hmpos
  · have hμ0 : 3 / 2 - 1 / s < μ := by have : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r; linarith
    exact tendstoUniformlyOn_tsum_nat
      (summable_sqrt_add_half_mul_abs_fourierLegendreCoeff hs hμ0 hf)
      fun k t ht ↦ by
        rw [Function.iterate_zero, id_eq, Real.norm_eq_abs, abs_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right (abs_orthonormalLegendre_eval_le k ht) (abs_nonneg _)
  · exact tendstoUniformlyOn_derivSeries hmpos hm
      (summable_rpow_mul_abs_fourierLegendreCoeff (β := 2 * (r : ℝ) + 1 / 2) hs (by linarith) hf)

/-- Existence of a $C^r([-1, 1])$ representative `fRep` of $f \in W_s^\mu$ when $1 \le r$,
$1 \le s$, and $\mu > 2r - 1/s + 3/2$, realizing the Fourier–Legendre series (`\ref{function}`)
and its termwise $r$-th derivative (`\ref{r_deriv}`). -/
theorem exists_contDiffOn_ae_eq_of_memWeightedWiener {r : ℕ} (hr : 1 ≤ r) {s μ : ℝ}
    (hs : 1 ≤ s) (hμ : 2 * (r : ℝ) - 1 / s + 3 / 2 < μ) {f : ℝ → ℝ}
    (hf : MemWeightedWiener s μ f) :
    ∃ fRep : ℝ → ℝ, fRep =ᵐ[intervalMeasure] f ∧ ContDiffOn ℝ r fRep (Set.Icc (-1 : ℝ) 1) ∧
      Set.EqOn (iteratedDerivWithin r fRep (Set.Icc (-1 : ℝ) 1))
        (legendreSeriesDeriv r f) (Set.Icc (-1 : ℝ) 1) ∧
      (ContDiffOn ℝ r f (Set.Icc (-1 : ℝ) 1) → Set.EqOn f fRep (Set.Icc (-1 : ℝ) 1) ∧
        Set.EqOn (iteratedDerivWithin r f (Set.Icc (-1 : ℝ) 1))
          (legendreSeriesDeriv r f) (Set.Icc (-1 : ℝ) 1)) := by
  let fRep : ℝ → ℝ := legendreSeriesDeriv 0 f
  have hunif : ∀ m ≤ r, TendstoUniformlyOn (fun N t ↦ ∑ k ∈ Finset.range N,
      fourierLegendreCoeff f k * (Polynomial.derivative^[m] (orthonormalLegendre k)).eval t)
      (legendreSeriesDeriv m f) atTop (Set.Icc (-1 : ℝ) 1) :=
    fun m hm ↦ tendstoUniformlyOn_legendreSeriesDeriv hm hs hμ hf
  have hcont : ∀ m ≤ r, ContinuousOn (legendreSeriesDeriv m f) (Set.Icc (-1 : ℝ) 1) :=
    fun m hm ↦ (hunif m hm).continuousOn (Eventually.of_forall fun N ↦
      (continuous_sum_iterate_orthonormal m N (fourierLegendreCoeff f)).continuousOn).frequently
  have hfRep_ae : fRep =ᵐ[intervalMeasure] f := by
    have hcoeff : ∀ k : ℕ, fourierLegendreCoeff fRep k = fourierLegendreCoeff f k := fun k ↦ by
      have hunif_mul : TendstoUniformlyOn (fun N t ↦ (∑ j ∈ Finset.range N,
          fourierLegendreCoeff f j * (orthonormalLegendre j).eval t) *
          (orthonormalLegendre k).eval t) (fun t ↦ fRep t * (orthonormalLegendre k).eval t)
          atTop (Set.uIcc (-1 : ℝ) 1) := by
        rw [Set.uIcc_of_le (by norm_num), Metric.tendstoUniformlyOn_iff]
        have h0 := Metric.tendstoUniformlyOn_iff.mp (hunif 0 (Nat.zero_le r))
        let C := Real.sqrt ((k : ℝ) + 1 / 2) + 1
        intro ε hε; filter_upwards [h0 (ε / C) (div_pos hε (by positivity))] with N hN t ht
        rw [Real.dist_eq, ← sub_mul, abs_mul]
        have hle1 : |fRep t - ∑ j ∈ Finset.range N,
            fourierLegendreCoeff f j * (orthonormalLegendre j).eval t| < ε / C := by
          simpa [Real.dist_eq] using hN t ht
        calc _ ≤ (ε / C) * Real.sqrt ((k : ℝ) + 1 / 2) :=
              mul_le_mul hle1.le (abs_orthonormalLegendre_eval_le k ht)
                (abs_nonneg _) (by positivity)
          _ < ε := by rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity : 0 < C)]
                      nlinarith [Real.sqrt_nonneg ((k : ℝ) + 1 / 2)]
      have hint_lim := tendsto_integral_of_tendstoUniformlyOn_uIcc
        (fun N ↦ ((continuous_sum_iterate_orthonormal 0 N (fourierLegendreCoeff f)).mul
          (orthonormalLegendre k).continuous).intervalIntegrable _ _)
        (((hcont 0 (Nat.zero_le r)).mul
          (orthonormalLegendre k).continuous.continuousOn).intervalIntegrable_of_Icc (by norm_num))
        hunif_mul
      have hev : ∀ N > k, (∫ t in (-1 : ℝ)..1, (∑ j ∈ Finset.range N,
            fourierLegendreCoeff f j * (orthonormalLegendre j).eval t) *
            (orthonormalLegendre k).eval t) = fourierLegendreCoeff f k := fun N hN ↦ by
        simp_rw [Finset.sum_mul]
        refine (intervalIntegral_finset_sum_fun (Finset.range N) _ fun j _ ↦
          ((continuous_const.mul (orthonormalLegendre j).continuous).mul
            (orthonormalLegendre k).continuous).intervalIntegrable _ _).trans ?_
        have hterm : ∀ j ∈ Finset.range N,
            (∫ t in (-1 : ℝ)..1, (fourierLegendreCoeff f j * (orthonormalLegendre j).eval t) *
              (orthonormalLegendre k).eval t) =
            if j = k then fourierLegendreCoeff f k else 0 := fun j _ ↦ by
          simp_rw [mul_assoc]
          rw [intervalIntegral.integral_const_mul, integral_orthonormalLegendre_mul]
          by_cases hjk : j = k <;> simp [hjk]
        simp only [Pi.mul_apply]
        rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' (Finset.range N) k,
          ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_range.mpr hN) h]
      rw [fourierLegendreCoeff_def]; exact tendsto_nhds_unique hint_lim
        (tendsto_atTop_of_eventually_const (i₀ := k + 1) fun N hN ↦ hev N (by omega))
    exact ae_eq_of_fourierLegendreCoeff_eq (memLp_two_of_continuousOn (hcont 0 (Nat.zero_le r)))
      ((memWeightedWiener_iff s μ f).mp hf).1 hcoeff
  have hhasDeriv : ∀ m < r, ∀ t ∈ Set.Icc (-1 : ℝ) 1,
      HasDerivWithinAt (legendreSeriesDeriv m f) (legendreSeriesDeriv (m + 1) f t)
        (Set.Icc (-1 : ℝ) 1) t := fun m hm ↦ hasDerivWithinAt_of_tendstoUniformlyOn_deriv
    (hunif m (by omega)) (hunif (m + 1) hm) (hcont (m + 1) hm)
  have hsmooth : ∀ n m : ℕ, m + n ≤ r →
      ContDiffOn ℝ n (legendreSeriesDeriv m f) (Set.Icc (-1 : ℝ) 1) ∧
        Set.EqOn (iteratedDerivWithin n (legendreSeriesDeriv m f) (Set.Icc (-1 : ℝ) 1))
          (legendreSeriesDeriv (m + n) f) (Set.Icc (-1 : ℝ) 1) := by
    intro n; induction n with
    | zero => intro m hm; exact ⟨contDiffOn_zero.mpr (hcont m hm), fun _ _ ↦ rfl⟩
    | succ n ih =>
      intro m hm; obtain ⟨hCn, hEqn⟩ := ih (m + 1) (by omega)
      have huniq := uniqueDiffOn_Icc (by norm_num : (-1 : ℝ) < 1)
      have hderiv_eq : Set.EqOn (derivWithin (legendreSeriesDeriv m f) (Set.Icc (-1 : ℝ) 1))
          (legendreSeriesDeriv (m + 1) f) (Set.Icc (-1 : ℝ) 1) := fun t ht ↦
        (hhasDeriv m (by omega) t ht).derivWithin (huniq t ht)
      have hC_succ : ContDiffOn ℝ (n + 1 : ℕ) (legendreSeriesDeriv m f) (Set.Icc (-1 : ℝ) 1) := by
        rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_derivWithin huniq]
        exact ⟨fun t ht ↦ (hhasDeriv m (by omega) t ht).differentiableWithinAt,
          fun hω ↦ absurd hω (by simp), hCn.congr hderiv_eq⟩
      refine ⟨hC_succ, fun t ht ↦ ?_⟩
      rw [iteratedDerivWithin_succ', iteratedDerivWithin_congr hderiv_eq ht, hEqn ht,
        show m + 1 + n = m + (n + 1) by omega]
  obtain ⟨hfRep_C, hfRep_deriv⟩ := hsmooth r 0 (by omega); rw [zero_add] at hfRep_deriv
  refine ⟨fRep, hfRep_ae, hfRep_C, hfRep_deriv, fun hfC ↦ ?_⟩
  have hμ0 : 3 / 2 - 1 / s < μ := by have : (1 : ℝ) ≤ (r : ℝ) := Nat.one_le_cast.mpr hr; linarith
  have hpart := tendstoUniformlyOn_partialSum_of_summable hfC.continuousOn
    (summable_sqrt_add_half_mul_abs_fourierLegendreCoeff hs hμ0 hf)
  have heq_on : Set.EqOn f fRep (Set.Icc (-1 : ℝ) 1) := fun t ht ↦
    tendsto_nhds_unique (hpart.tendsto_at ht) ((hunif 0 (Nat.zero_le r)).tendsto_at ht)
  exact ⟨heq_on, (iteratedDerivWithin_congr heq_on).trans hfRep_deriv⟩

/-! ### $L^2([-1, 1])$ Derivative Operator (`legendreDerivLp`, `legendreDerivL2Fun`) -/

private lemma memLp_two_poly (p : ℝ[X]) : MemLp (fun t ↦ p.eval t) 2 intervalMeasure :=
  memLp_two_of_continuousOn p.continuous.continuousOn

private def polyLp (p : ℝ[X]) : Lp ℝ 2 intervalMeasure :=
  (memLp_two_poly p).toLp (fun t ↦ p.eval t)

private lemma polyLp_zero : polyLp 0 = 0 :=
  (MemLp.toLp_congr _ _ (Eventually.of_forall fun _ ↦ by simp)).trans
    (((memLp_two_poly 0).toLp_const_smul (0 : ℝ)).trans (zero_smul _ _))

private lemma polyLp_add (p q : ℝ[X]) : polyLp (p + q) = polyLp p + polyLp q :=
  (MemLp.toLp_congr _ _ (Eventually.of_forall fun _ ↦ by simp)).trans
    ((memLp_two_poly p).toLp_add (memLp_two_poly q))

private lemma polyLp_C_mul (c : ℝ) (p : ℝ[X]) : polyLp (Polynomial.C c * p) = c • polyLp p :=
  (MemLp.toLp_congr _ _ (Eventually.of_forall fun _ ↦ by simp [smul_eq_mul])).trans
    ((memLp_two_poly p).toLp_const_smul c)

private lemma polyLp_sum_C_mul {c : ℕ → ℝ} {p : ℕ → ℝ[X]} (s : Finset ℕ) :
    polyLp (∑ k ∈ s, Polynomial.C (c k) * p k) = ∑ k ∈ s, c k • polyLp (p k) := by
  induction s using Finset.cons_induction with
  | empty => simp [polyLp_zero]
  | cons a s _ ih => rw [Finset.sum_cons, Finset.sum_cons, polyLp_add, polyLp_C_mul, ih]

/-- The $L^2([-1, 1])$ derivative operator $f^{(r)}$ defined as the $L^2$-limit of
$\mathcal{D}_N^{(r)} f$ when Cauchy in $L^2([-1, 1])$, and $0$ otherwise. -/
def legendreDerivLp (r : ℕ) (f : ℝ → ℝ) : Lp ℝ 2 intervalMeasure :=
  @ite _ (CauchySeq (fun N : ℕ ↦ polyLp (truncationLegendreDerivExact r N f)))
    (Classical.propDecidable _)
    (Filter.limUnder atTop (fun N : ℕ ↦ polyLp (truncationLegendreDerivExact r N f))) 0

/-- A real-valued representative of the $L^2([-1, 1])$ derivative `legendreDerivLp r f`. -/
@[expose] def legendreDerivL2Fun (r : ℕ) (f : ℝ → ℝ) : ℝ → ℝ :=
  (legendreDerivLp r f : ℝ → ℝ)

/-- Definitional unfolding of `legendreDerivL2Fun`. -/
lemma legendreDerivL2Fun_def (r : ℕ) (f : ℝ → ℝ) :
    legendreDerivL2Fun r f = (legendreDerivLp r f : ℝ → ℝ) := rfl

/-- Pointwise evaluation of `legendreDerivL2Fun`. -/
@[simp, grind =]
theorem legendreDerivL2Fun_apply (r : ℕ) (f : ℝ → ℝ) (t : ℝ) :
    legendreDerivL2Fun r f t = (legendreDerivLp r f : ℝ → ℝ) t := rfl

/-- Every `legendreDerivL2Fun r f` belongs to $L^2([-1, 1])$. -/
theorem memLp_legendreDerivL2Fun (r : ℕ) (f : ℝ → ℝ) :
    MemLp (legendreDerivL2Fun r f) 2 intervalMeasure := Lp.memLp (legendreDerivLp r f)

private lemma inner_toLp_eq_intervalIntegral {f g : ℝ → ℝ}
    (hf : MemLp f 2 intervalMeasure) (hg : MemLp g 2 intervalMeasure) :
    inner ℝ (hf.toLp f) (hg.toLp g) = ∫ t in (-1 : ℝ)..1, f t * g t := by
  rw [MeasureTheory.L2.inner_toLp, integral_congr_ae (by
    filter_upwards [hf.coeFn_toLp] with t ht; rw [ht, RCLike.inner_apply, conj_trivial, mul_comm]),
    intervalIntegral.integral_of_le (by norm_num), ← integral_Icc_eq_integral_Ioc]

private lemma inner_Lp_toLp_eq_intervalIntegral (L : Lp ℝ 2 intervalMeasure) {g : ℝ → ℝ}
    (hg : MemLp g 2 intervalMeasure) :
    inner ℝ L (hg.toLp g) = ∫ t in (-1 : ℝ)..1, (L : ℝ → ℝ) t * g t := by
  rw [MeasureTheory.L2.inner_toLp, intervalIntegral.integral_of_le (by norm_num),
    ← integral_Icc_eq_integral_Ioc]
  exact integral_congr_ae (Eventually.of_forall fun t ↦ by
    dsimp only; rw [RCLike.inner_apply, conj_trivial, mul_comm])

private lemma tendsto_toLp_of_tendstoUniformlyOn {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ}
    (hF : ∀ N, ContinuousOn (F N) (Set.Icc (-1 : ℝ) 1)) (hG : ContinuousOn G (Set.Icc (-1 : ℝ) 1))
    (hunif : TendstoUniformlyOn F G atTop (Set.Icc (-1 : ℝ) 1)) :
    Tendsto (fun N : ℕ ↦ (memLp_two_of_continuousOn (hF N)).toLp (F N)) atTop
      (nhds ((memLp_two_of_continuousOn hG).toLp G)) := by
  rw [Metric.tendsto_atTop]; rw [Metric.tendstoUniformlyOn_iff] at hunif
  intro ε hε; obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hunif (ε / 2) (by positivity))
  refine ⟨N₀, fun N hN ↦ ?_⟩
  have hsub :=
    (MemLp.toLp_sub (memLp_two_of_continuousOn (hF N)) (memLp_two_of_continuousOn hG)).symm
  have hsq : ‖(memLp_two_of_continuousOn (hF N)).toLp (F N) -
      (memLp_two_of_continuousOn hG).toLp G‖ ^ 2 ≤ 2 * (ε / 2) ^ 2 := by
    rw [hsub, ← real_inner_self_eq_norm_sq, inner_toLp_eq_intervalIntegral]; simp_rw [← sq]
    calc ∫ t in (-1 : ℝ)..1, (F N t - G t) ^ 2
        ≤ ∫ _t in (-1 : ℝ)..1, (ε / 2) ^ 2 :=
          intervalIntegral.integral_mono_on (by norm_num)
            (((hF N).sub hG).pow 2 |>.intervalIntegrable_of_Icc (by norm_num))
            intervalIntegrable_const fun t ht ↦ by
              rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _)
                (by simpa [Real.dist_eq, abs_sub_comm] using (hN₀ N hN t ht).le) 2
      _ = 2 * (ε / 2) ^ 2 := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  rw [dist_eq_norm]; nlinarith [norm_nonneg ((memLp_two_of_continuousOn (hF N)).toLp (F N) -
    (memLp_two_of_continuousOn hG).toLp G), sq_pos_of_pos hε]

private lemma tendsto_truncationLegendreDerivLp {r : ℕ} (hr : 1 ≤ r) {s μ : ℝ} (hs : 1 ≤ s)
    (hμ : 2 * (r : ℝ) - 1 / s + 1 / 2 < μ) {f : ℝ → ℝ} (hf : MemWeightedWiener s μ f) :
    Tendsto (fun N : ℕ ↦ polyLp (truncationLegendreDerivExact r N f)) atTop
      (nhds (legendreDerivLp r f)) := by
  let termLp : ℕ → Lp ℝ 2 intervalMeasure := fun k ↦
    polyLp (Polynomial.derivative^[r] (orthonormalLegendre k))
  let u : ℕ → Lp ℝ 2 intervalMeasure := fun k ↦ fourierLegendreCoeff f k • termLp k
  have hnorm_term : ∀ k : ℕ, ‖termLp k‖ ≤ 2 ^ (r + 1) * (k : ℝ) ^ (2 * (r : ℝ) - 1 / 2) := by
    intro k
    have hsq : ‖termLp k‖ ^ 2 ≤ 2 ^ (2 * r + 1) * (k : ℝ) ^ (4 * r - 1) := by
      rw [← real_inner_self_eq_norm_sq]; dsimp [termLp, polyLp]; rw [inner_toLp_eq_intervalIntegral]
      simpa [sq] using l2_norm_sq_iterate_derivative_orthonormalLegendre hr k
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [Nat.cast_zero, zero_pow (by omega : 4 * r - 1 ≠ 0), mul_zero] at hsq
      rw [show ‖termLp 0‖ = 0 by nlinarith [norm_nonneg (termLp 0)]]; positivity
    · have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
      have hrpow_sq : (k : ℝ) ^ (4 * r - 1) = ((k : ℝ) ^ (2 * (r : ℝ) - 1 / 2)) ^ 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hk_pos.le]
        congr 1; rw [Nat.cast_sub (by omega : 1 ≤ 4 * r)]; push_cast; ring
      have hpow2 : (2 : ℝ) ^ (2 * r + 1) ≤ (2 ^ (r + 1) : ℝ) ^ 2 := by
        rw [← pow_mul]; exact pow_le_pow_right₀ (by norm_num) (by omega)
      have hsq2 : ‖termLp k‖ ^ 2 ≤ (2 ^ (r + 1) * (k : ℝ) ^ (2 * (r : ℝ) - 1 / 2)) ^ 2 := by
        calc ‖termLp k‖ ^ 2 ≤ 2 ^ (2 * r + 1) * (k : ℝ) ^ (4 * r - 1) := hsq
          _ ≤ (2 ^ (r + 1) : ℝ) ^ 2 * ((k : ℝ) ^ (2 * (r : ℝ) - 1 / 2)) ^ 2 := by
              rw [hrpow_sq]; gcongr
          _ = _ := by ring
      nlinarith [norm_nonneg (termLp k), mul_nonneg (by positivity : (0 : ℝ) ≤ 2 ^ (r + 1))
        (Real.rpow_nonneg hk_pos.le (2 * (r : ℝ) - 1 / 2))]
  have hsumm_norm : Summable (fun k : ℕ ↦ ‖u k‖) := by
    refine ((summable_rpow_mul_abs_fourierLegendreCoeff (β := 2 * (r : ℝ) - 1 / 2)
      hs (by linarith) hf).mul_left (2 ^ (r + 1))).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun k ↦ ?_
    calc ‖u k‖ = |fourierLegendreCoeff f k| * ‖termLp k‖ := by
          dsimp [u]; rw [norm_smul, Real.norm_eq_abs]
      _ ≤ |fourierLegendreCoeff f k| * (2 ^ (r + 1) * (k : ℝ) ^ (2 * (r : ℝ) - 1 / 2)) :=
          mul_le_mul_of_nonneg_left (hnorm_term k) (abs_nonneg _)
      _ = _ := by ring
  have htend_sum : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range (N + 1), u k) atTop (nhds (∑' k, u k)) :=
    hsumm_norm.of_norm.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have heq : ∀ N : ℕ, polyLp (truncationLegendreDerivExact r N f) =
      ∑ k ∈ Finset.range (N + 1), u k := fun N ↦ by
    rw [← polynomial_sum_range_iterate_derivative r N f, iterate_derivative_finset_sum]
    simp_rw [iterate_derivative_C_mul]; exact polyLp_sum_C_mul (Finset.range (N + 1))
  have htend_T : Tendsto (fun N : ℕ ↦ polyLp (truncationLegendreDerivExact r N f))
      atTop (nhds (∑' k, u k)) := htend_sum.congr fun N ↦ (heq N).symm
  have hdef : legendreDerivLp r f = ∑' k, u k := by
    rw [legendreDerivLp]; split_ifs with hc
    · exact htend_T.limUnder_eq
    · exact absurd htend_T.cauchySeq hc
  rwa [hdef]

/-- Convergence in $L^2([-1, 1])$ of $\mathcal{D}_N^{(r)} f$ to `legendreDerivL2Fun r f`
when $1 \le r$, $1 \le s$, $\mu > 2r - 1/s + 1/2$, and $f \in W_s^\mu$. -/
theorem tendsto_eLpNorm_truncationLegendreDerivExact_sub_legendreDerivL2Fun {r : ℕ} (hr : 1 ≤ r)
    {s μ : ℝ} (hs : 1 ≤ s) (hμ : 2 * (r : ℝ) - 1 / s + 1 / 2 < μ) {f : ℝ → ℝ}
    (hf : MemWeightedWiener s μ f) :
    Tendsto (fun N : ℕ ↦
      eLpNorm (fun t ↦ legendreDerivL2Fun r f t -
        (truncationLegendreDerivExact r N f).eval t) 2 intervalMeasure) atTop (nhds 0) := by
  have htend := tendsto_truncationLegendreDerivLp hr hs hμ hf
  have hnorm_zero : Tendsto (fun N : ℕ ↦
      ‖legendreDerivLp r f - polyLp (truncationLegendreDerivExact r N f)‖) atTop (nhds 0) := by
    simpa [sub_self] using ((tendsto_const_nhds (x := legendreDerivLp r f)).sub htend).norm
  have h_eq : ∀ N : ℕ,
      eLpNorm (fun t ↦ legendreDerivL2Fun r f t -
        (truncationLegendreDerivExact r N f).eval t) 2 intervalMeasure =
      ENNReal.ofReal ‖legendreDerivLp r f - polyLp (truncationLegendreDerivExact r N f)‖ := by
    intro N
    have hae : (fun t ↦ legendreDerivL2Fun r f t -
        (truncationLegendreDerivExact r N f).eval t) =ᵐ[intervalMeasure]
        ((legendreDerivLp r f - polyLp (truncationLegendreDerivExact r N f) :
          Lp ℝ 2 intervalMeasure) : ℝ → ℝ) := by
      filter_upwards [Lp.coeFn_sub (legendreDerivLp r f)
        (polyLp (truncationLegendreDerivExact r N f)),
        (memLp_two_poly (truncationLegendreDerivExact r N f)).coeFn_toLp] with t ht1 ht2
      change ((polyLp (truncationLegendreDerivExact r N f) : Lp ℝ 2 intervalMeasure) : ℝ → ℝ) t =
        _ at ht2
      rw [ht1, Pi.sub_apply, legendreDerivL2Fun_apply, ht2]
    rw [eLpNorm_congr_ae hae, Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
  simp_rw [h_eq]; simpa using ENNReal.tendsto_ofReal hnorm_zero

/-- Under $\mu > 2r - 1/s + 3/2$, `legendreDerivL2Fun r f` agrees `intervalMeasure`-a.e.
with the pointwise series `legendreSeriesDeriv r f`. -/
theorem legendreDerivL2Fun_ae_eq_legendreSeriesDeriv {r : ℕ} (hr : 1 ≤ r) {s μ : ℝ}
    (hs : 1 ≤ s) (hμ : 2 * (r : ℝ) - 1 / s + 3 / 2 < μ) {f : ℝ → ℝ}
    (hf : MemWeightedWiener s μ f) :
    legendreDerivL2Fun r f =ᵐ[intervalMeasure] legendreSeriesDeriv r f := by
  have htend_lp := tendsto_truncationLegendreDerivLp hr hs (by linarith) hf
  have hunif_trunc := tendstoUniformlyOn_truncation_of_range
    (tendstoUniformlyOn_legendreSeriesDeriv (m := r) le_rfl hs hμ hf)
  have hcont_ser : ContinuousOn (legendreSeriesDeriv r f) (Set.Icc (-1 : ℝ) 1) :=
    hunif_trunc.continuousOn (Eventually.of_forall fun N ↦
      (truncationLegendreDerivExact r N f).continuous.continuousOn).frequently
  have htend_ser := tendsto_toLp_of_tendstoUniformlyOn
    (fun N ↦ (truncationLegendreDerivExact r N f).continuous.continuousOn) hcont_ser hunif_trunc
  have hlp_eq : legendreDerivLp r f = (memLp_two_of_continuousOn hcont_ser).toLp
      (legendreSeriesDeriv r f) := tendsto_nhds_unique htend_lp htend_ser
  rw [legendreDerivL2Fun_def, hlp_eq]; exact (memLp_two_of_continuousOn hcont_ser).coeFn_toLp

private lemma dvd_iterate_derivative_X_sub_C_pow (c : ℝ) (j m : ℕ) (R : ℝ[X]) (hjm : j ≤ m)
    (hdvd : (Polynomial.X - Polynomial.C c) ^ m ∣ R) :
    (Polynomial.X - Polynomial.C c) ^ (m - j) ∣ Polynomial.derivative^[j] R := by
  induction j with
  | zero => simpa using hdvd
  | succ j ih =>
    obtain ⟨T, hT⟩ := ih (by omega); let d := m - (j + 1); have hd : m - j = d + 1 := by omega
    rw [Function.iterate_succ_apply', hT, hd]
    refine ⟨Polynomial.C ((d + 1 : ℕ) : ℝ) * T +
        (Polynomial.X - Polynomial.C c) * Polynomial.derivative T, ?_⟩
    rw [Polynomial.derivative_mul, Polynomial.derivative_pow,
      Polynomial.derivative_X_sub_C, mul_one, Nat.add_sub_cancel, pow_succ]; ring

private lemma eval_iterate_derivative_one_sub_sq_pow_mul (r j : ℕ) (hjr : j < r) (Q : ℝ[X]) :
    (Polynomial.derivative^[j] ((1 - Polynomial.X ^ 2) ^ r * Q)).eval (-1) = 0 ∧
      (Polynomial.derivative^[j] ((1 - Polynomial.X ^ 2) ^ r * Q)).eval 1 = 0 := by
  have heval_c : ∀ c : ℝ, c = -1 ∨ c = 1 →
      (Polynomial.derivative^[j] ((1 - Polynomial.X ^ 2) ^ r * Q)).eval c = 0 := fun c hc ↦ by
    have h1 : Polynomial.X - Polynomial.C c ∣ 1 - Polynomial.X ^ 2 := by
      rcases hc with rfl | rfl
      · refine ⟨-(Polynomial.X - 1), ?_⟩; simp; ring
      · refine ⟨-(Polynomial.X + 1), ?_⟩; simp; ring
    have hdvd : (Polynomial.X - Polynomial.C c) ^ r ∣ (1 - Polynomial.X ^ 2) ^ r * Q :=
      dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd h1 r) Q
    have hdiv : Polynomial.X - Polynomial.C c ∣
        Polynomial.derivative^[j] ((1 - Polynomial.X ^ 2) ^ r * Q) := by
      simpa only [pow_one] using (pow_dvd_pow _ (by omega : 1 ≤ r - j)).trans
        (dvd_iterate_derivative_X_sub_C_pow c j r _ (le_of_lt hjr) hdvd)
    exact Polynomial.dvd_iff_isRoot.mp hdiv
  exact ⟨heval_c (-1) (Or.inl rfl), heval_c 1 (Or.inr rfl)⟩

private lemma iteratedDerivWithin_poly_eval (m : ℕ) (p : ℝ[X]) {t : ℝ}
    (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    iteratedDerivWithin m (fun z ↦ p.eval z) (Set.Icc (-1 : ℝ) 1) t =
      (Polynomial.derivative^[m] p).eval t := by
  induction m generalizing p t with
  | zero => simp [iteratedDerivWithin_zero]
  | succ m ih =>
    have huniq : UniqueDiffOn ℝ (Set.Icc (-1 : ℝ) 1) := uniqueDiffOn_Icc (by norm_num)
    have hderiv : Set.EqOn (derivWithin (fun z ↦ p.eval z) (Set.Icc (-1 : ℝ) 1))
        (fun z ↦ (Polynomial.derivative p).eval z) (Set.Icc (-1 : ℝ) 1) := fun x hx ↦
      (hasDerivAt_poly_eval p x).hasDerivWithinAt.derivWithin (huniq x hx)
    rw [iteratedDerivWithin_succ', iteratedDerivWithin_congr hderiv ht,
      ih (Polynomial.derivative p) ht, ← Function.iterate_succ_apply]

private lemma ibp_iteratedDerivWithin_poly {hFun : ℝ → ℝ} (m : ℕ)
    (hm : ContDiffOn ℝ m hFun (Set.Icc (-1 : ℝ) 1)) (ψ : ℝ[X])
    (hψ : ∀ j < m, (Polynomial.derivative^[j] ψ).eval (-1) = 0 ∧
        (Polynomial.derivative^[j] ψ).eval 1 = 0) :
    ∫ t in (-1 : ℝ)..1, iteratedDerivWithin m hFun (Set.Icc (-1 : ℝ) 1) t * ψ.eval t =
      (-1 : ℝ) ^ m * ∫ t in (-1 : ℝ)..1, hFun t * (Polynomial.derivative^[m] ψ).eval t := by
  induction m generalizing ψ with
  | zero => simp
  | succ m ih =>
    have hm' : ContDiffOn ℝ m hFun (Set.Icc (-1 : ℝ) 1) :=
      hm.of_le (by exact_mod_cast Nat.le_succ m)
    have huniq : UniqueDiffOn ℝ (Set.Icc (-1 : ℝ) 1) := uniqueDiffOn_Icc (by norm_num)
    let u := iteratedDerivWithin m hFun (Set.Icc (-1 : ℝ) 1)
    let u' := iteratedDerivWithin (m + 1) hFun (Set.Icc (-1 : ℝ) 1)
    have hu_hasDeriv : ∀ x ∈ Set.uIcc (-1 : ℝ) 1,
        HasDerivWithinAt u (u' x) (Set.uIcc (-1 : ℝ) 1) x := fun x hx ↦ by
      rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hx ⊢
      have hdx := (hm.differentiableOn_iteratedDerivWithin
        (Nat.cast_lt.mpr m.lt_succ_self) huniq x hx).hasDerivWithinAt
      rwa [← iteratedDerivWithin_succ] at hdx
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt hu_hasDeriv
      (fun x _ ↦ (hasDerivAt_poly_eval ψ x).hasDerivWithinAt)
      ((hm.continuousOn_iteratedDerivWithin le_rfl huniq).intervalIntegrable_of_Icc (by norm_num))
      ((Polynomial.derivative ψ).continuous.intervalIntegrable _ _)
    obtain ⟨hψ_neg, hψ_pos⟩ := hψ 0 (Nat.zero_lt_succ m)
    simp only [Function.iterate_zero, id_eq] at hψ_neg hψ_pos
    rw [hψ_pos, hψ_neg, mul_zero, mul_zero, sub_zero] at hibp
    have hstep : ∫ x in (-1 : ℝ)..1, u' x * ψ.eval x =
        -∫ x in (-1 : ℝ)..1, u x * (Polynomial.derivative ψ).eval x := by linarith
    have hψ_deriv : ∀ j < m,
        (Polynomial.derivative^[j] (Polynomial.derivative ψ)).eval (-1) = 0 ∧
          (Polynomial.derivative^[j] (Polynomial.derivative ψ)).eval 1 = 0 := fun j hj ↦ by
      simpa only [← Function.iterate_succ_apply] using hψ (j + 1) (by omega)
    rw [hstep, ih hm' (Polynomial.derivative ψ) hψ_deriv, ← Function.iterate_succ_apply, pow_succ']
    ring

/-- When $f \in C^r([-1, 1]) \cap W_s^\mu$ with $1 \le r$, $1 \le s$, and
$\mu > 2r - 1/s + 1/2$, `legendreDerivL2Fun r f` agrees `intervalMeasure`-a.e. with
`iteratedDerivWithin r f (Set.Icc (-1 : ℝ) 1)`. -/
theorem legendreDerivL2Fun_ae_eq_iteratedDerivWithin {r : ℕ} (hr : 1 ≤ r) {s μ : ℝ}
    (hs : 1 ≤ s) (hμ : 2 * (r : ℝ) - 1 / s + 1 / 2 < μ) {f : ℝ → ℝ}
    (hf : MemWeightedWiener s μ f) (hfC : ContDiffOn ℝ r f (Set.Icc (-1 : ℝ) 1)) :
    legendreDerivL2Fun r f =ᵐ[intervalMeasure]
      iteratedDerivWithin r f (Set.Icc (-1 : ℝ) 1) := by
  let g := legendreDerivL2Fun r f; let Df := iteratedDerivWithin r f (Set.Icc (-1 : ℝ) 1)
  have hf2 : MemLp f 2 intervalMeasure := ((memWeightedWiener_iff s μ f).mp hf).1
  have huniq : UniqueDiffOn ℝ (Set.Icc (-1 : ℝ) 1) := uniqueDiffOn_Icc (by norm_num)
  have hDf_mem := memLp_two_of_continuousOn (hfC.continuousOn_iteratedDerivWithin le_rfl huniq)
  have hg_mem := memLp_legendreDerivL2Fun r f
  let F : ℕ → ℝ[X] := fun N ↦ ∑ j ∈ Finset.range (N + 1),
    Polynomial.C (fourierLegendreCoeff f j) * orthonormalLegendre j
  let fLp : Lp ℝ 2 intervalMeasure := hf2.toLp f
  have htend_F : Tendsto (fun N : ℕ ↦ polyLp (F N)) atTop (nhds fLp) := by
    have hnorm_sq : ∀ N : ℕ, ‖fLp - polyLp (F N)‖ ^ 2 = (∫ t in (-1 : ℝ)..1, (f t) ^ 2) -
        ∑ j ∈ Finset.range (N + 1), (fourierLegendreCoeff f j) ^ 2 := fun N ↦ by
      dsimp [polyLp]; rw [(MemLp.toLp_sub hf2 (memLp_two_poly (F N))).symm,
        ← real_inner_self_eq_norm_sq, inner_toLp_eq_intervalIntegral]
      simp_rw [← sq, Pi.sub_apply, show ∀ t : ℝ, (F N).eval t = ∑ j ∈ Finset.range (N + 1),
          fourierLegendreCoeff f j * (orthonormalLegendre j).eval t from fun t ↦ by
        simpa only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C] using
          map_sum (Polynomial.evalRingHom t) (fun j ↦ Polynomial.C (fourierLegendreCoeff f j) *
            orthonormalLegendre j) (Finset.range (N + 1))]
      linarith [integral_sub_partialSum_sq_add_sum_sq hf2 (N + 1)]
    have hparseval := (summable_fourierLegendreCoeff_sq hf2).hasSum.tendsto_sum_nat.comp
      (tendsto_add_atTop_nat 1)
    rw [tsum_fourierLegendreCoeff_sq_eq_integral_sq hf2] at hparseval
    have hsq_zero : Tendsto (fun N : ℕ ↦ ‖fLp - polyLp (F N)‖ ^ 2) atTop (nhds 0) := by
      simp_rw [hnorm_sq]; rw [← sub_self (∫ t in (-1 : ℝ)..1, (f t) ^ 2)]
      exact tendsto_const_nhds.sub hparseval
    rw [Metric.tendsto_atTop] at hsq_zero ⊢
    intro ε hε; obtain ⟨N₀, hN₀⟩ := hsq_zero (ε ^ 2) (sq_pos_of_pos hε)
    refine ⟨N₀, fun N hN ↦ ?_⟩
    have hlt : ‖fLp - polyLp (F N)‖ ^ 2 < ε ^ 2 := by
      simpa [Real.dist_eq, abs_of_nonneg (sq_nonneg ‖fLp - polyLp (F N)‖)] using hN₀ N hN
    rw [dist_comm, dist_eq_norm]; nlinarith [norm_nonneg (fLp - polyLp (F N))]
  have htend_trunc := tendsto_truncationLegendreDerivLp hr hs hμ hf
  have hcoeff_w : ∀ k : ℕ, fourierLegendreCoeff (fun t ↦ (g t - Df t) * (1 - t ^ 2) ^ r) k = 0 := by
    intro k; let ψ : ℝ[X] := (1 - Polynomial.X ^ 2) ^ r * orthonormalLegendre k
    have hψ_bdry : ∀ j < r, (Polynomial.derivative^[j] ψ).eval (-1) = 0 ∧
        (Polynomial.derivative^[j] ψ).eval 1 = 0 :=
      fun j hj ↦ eval_iterate_derivative_one_sub_sq_pow_mul r j hj _
    have hibp_f := ibp_iteratedDerivWithin_poly r hfC ψ hψ_bdry
    have hibp_F : ∀ N : ℕ,
        ∫ t in (-1 : ℝ)..1, (truncationLegendreDerivExact r N f).eval t * ψ.eval t =
          (-1 : ℝ) ^ r * ∫ t in (-1 : ℝ)..1,
            (F N).eval t * (Polynomial.derivative^[r] ψ).eval t := fun N ↦ by
      have hFN_C : ContDiffOn ℝ r (fun z ↦ (F N).eval z) (Set.Icc (-1 : ℝ) 1) := by
        have h := (Polynomial.contDiff_aeval (F N) (r : WithTop ℕ∞)).contDiffOn
          (s := Set.Icc (-1 : ℝ) 1)
        have heq : (fun z : ℝ ↦ Polynomial.aeval z (F N)) = fun z ↦ (F N).eval z := by ext z; simp
        rwa [heq] at h
      refine (intervalIntegral.integral_congr fun t ht ↦ ?_).symm.trans
        (ibp_iteratedDerivWithin_poly r hFN_C ψ hψ_bdry)
      rw [Set.uIcc_of_le (by norm_num)] at ht
      rw [iteratedDerivWithin_poly_eval r (F N) ht, polynomial_sum_range_iterate_derivative r N f]
    have hlim_L : Tendsto (fun N : ℕ ↦
        (-1 : ℝ) ^ r * ∫ t in (-1 : ℝ)..1, (F N).eval t * (Polynomial.derivative^[r] ψ).eval t)
        atTop (nhds (∫ t in (-1 : ℝ)..1, g t * ψ.eval t)) := by
      have hinner := Filter.Tendsto.inner (𝕜 := ℝ) htend_trunc (tendsto_const_nhds (x := polyLp ψ))
      simp_rw [polyLp, inner_toLp_eq_intervalIntegral, inner_Lp_toLp_eq_intervalIntegral] at hinner
      exact hinner.congr fun N ↦ hibp_F N
    have hlim_R : Tendsto (fun N : ℕ ↦
        (-1 : ℝ) ^ r * ∫ t in (-1 : ℝ)..1, (F N).eval t * (Polynomial.derivative^[r] ψ).eval t)
        atTop (nhds ((-1 : ℝ) ^ r *
          ∫ t in (-1 : ℝ)..1, f t * (Polynomial.derivative^[r] ψ).eval t)) := by
      have hinner := (Filter.Tendsto.inner (𝕜 := ℝ) htend_F
        (tendsto_const_nhds (x := polyLp (Polynomial.derivative^[r] ψ)))).const_mul ((-1 : ℝ) ^ r)
      simpa only [polyLp, fLp, inner_toLp_eq_intervalIntegral] using hinner
    have heq_int : ∫ t in (-1 : ℝ)..1, g t * ψ.eval t = ∫ t in (-1 : ℝ)..1, Df t * ψ.eval t :=
      (tendsto_nhds_unique hlim_L hlim_R).trans hibp_f.symm
    rw [fourierLegendreCoeff_def, show (fun t : ℝ ↦
        ((g t - Df t) * (1 - t ^ 2) ^ r) * (orthonormalLegendre k).eval t) =
        fun t ↦ g t * ψ.eval t - Df t * ψ.eval t from by
          ext t; dsimp [ψ]; simp only [Polynomial.eval_mul, Polynomial.eval_pow,
            Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X]; ring,
      intervalIntegral.integral_sub
        ((intervalIntegrable_of_memLp_two hg_mem).mul_continuousOn ψ.continuous.continuousOn)
        ((intervalIntegrable_of_memLp_two hDf_mem).mul_continuousOn ψ.continuous.continuousOn),
      heq_int, sub_self]
  have hw_mem : MemLp (fun t ↦ (g t - Df t) * (1 - t ^ 2) ^ r) 2 intervalMeasure := by
    refine (hg_mem.sub hDf_mem).of_le_mul (c := 1)
      (((hg_mem.sub hDf_mem).aestronglyMeasurable).mul (by fun_prop)) ?_
    rw [ae_restrict_iff' measurableSet_Icc]; refine Eventually.of_forall fun t ht ↦ ?_
    have h1t : 0 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    have hpow_le : |(1 - t ^ 2) ^ r| ≤ 1 := by
      rw [abs_of_nonneg (pow_nonneg h1t r)]; exact pow_le_one₀ h1t (by nlinarith [sq_nonneg t])
    rw [Real.norm_eq_abs, abs_mul, one_mul, Real.norm_eq_abs, Pi.sub_apply]
    exact mul_le_of_le_one_right (abs_nonneg _) hpow_le
  have hw_ae : (fun t ↦ (g t - Df t) * (1 - t ^ 2) ^ r) =ᵐ[intervalMeasure] fun _ ↦ 0 :=
    ae_eq_of_fourierLegendreCoeff_eq hw_mem (memLp_two_of_continuousOn continuousOn_const)
      fun k ↦ by rw [fourierLegendreCoeff_zero]; exact hcoeff_w k
  refine ae_intervalMeasure_of_ae_Ioo ?_
  have hw_Ioo := ae_restrict_of_ae_restrict_of_subset Set.Ioo_subset_Icc_self hw_ae
  filter_upwards [hw_Ioo, ae_restrict_mem measurableSet_Ioo] with t ht hIoo
  have hpow_ne : (1 - t ^ 2) ^ r ≠ 0 := pow_ne_zero r (by nlinarith [hIoo.1, hIoo.2])
  rcases mul_eq_zero.mp ht with hsub | h0
  · linarith
  · exact absurd h0 hpow_ne

end Papers.arxiv_2506_11529
