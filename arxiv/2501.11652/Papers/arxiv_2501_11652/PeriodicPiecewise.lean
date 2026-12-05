module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Alberto Cabada and Paula Cambeses-Franco, "Reflection equation with piecewise constant
   arguments", arXiv:2501.11652 (v2), https://arxiv.org/abs/2501.11652. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2501_11652.Defs
public import Papers.arxiv_2501_11652.KernelReduction
public import Papers.arxiv_2501_11652.SecondOrderGreen
public import Papers.arxiv_2501_11652.ReflectionGreen

import PaperLib.Analysis.ODE.Caratheodory
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Reparam

/-!
# Periodic Reflection Problems with Piecewise Constant Arguments

Formalization of Section 5.2 of `arXiv:2501.11652v2`
(`Artigo-reflection-piecewise-periodico-v2.tex`, compiled lines 1084–1096 and 1216–1540) for
Problem `\label{im1}`: `v'(t) + m v(-t) + M v([t]) = h(t)` a.e. on `[-T, T]`, `v(T) = v(-T)`.
Specifically, this module covers Proposition 5.6, `\eqref{exparti}`,
Proposition 5.7, Remark 5.8, Lemma 5.9, Corollary 5.10,
Proposition 5.11, Remark 5.12, Lemma 5.13, Corollary 5.14, and
Proposition 5.15.

Source discrepancies: none in the main statements of Section 5.2 (at line 1313 of Remark 5.8, the
second case `t = j₀, t ∉ D` intends `j₀ ∈ D`).
-/

open MeasureTheory Set Filter Topology
open scoped Matrix Function

namespace Papers.arxiv_2501_11652

public section

private lemma ae_ne_const (c : ℝ) : ∀ᵐ x : ℝ, x ≠ c := by simp [ae_iff, measure_singleton]
private lemma neg_mem_Icc {T x : ℝ} (hx : x ∈ Icc (-T) T) : -x ∈ Icc (-T) T :=
  ⟨by linarith [hx.2], by linarith [hx.1]⟩
private lemma Icc_integral_eq {T : ℝ} (hT : 0 ≤ T) (f : ℝ → ℝ) :
    ∫ s in (-T)..T, f s = ∫ s in Icc (-T) T, f s := by
  rw [intervalIntegral.integral_of_le (by linarith), integral_Icc_eq_integral_Ioc]

/-! ### Problem `\label{im1}` and equivalence with the Fredholm integral equation -/

/-- A function `v` solves the periodic reflection-piecewise problem
`v'(t) + m v(-t) + M v([t]) = h(t)` a.e. on `[-T, T]`, `v(T) = v(-T)`. -/
@[expose] def IsReflPiecewiseSolution (T m M : ℝ) (h v : ℝ → ℝ) : Prop :=
  AbsolutelyContinuousOnInterval v (-T) T ∧
    (∀ᵐ t ∂volume.restrict (Icc (-T) T),
      HasDerivAt v (h t - m * v (-t) - M * v (truncZero t)) t) ∧ v T = v (-T)

/-- Definitional unfolding of `IsReflPiecewiseSolution`. -/
theorem isReflPiecewiseSolution_def (T m M : ℝ) (h v : ℝ → ℝ) :
    IsReflPiecewiseSolution T m M h v ↔
      AbsolutelyContinuousOnInterval v (-T) T ∧
        (∀ᵐ t ∂volume.restrict (Icc (-T) T),
          HasDerivAt v (h t - m * v (-t) - M * v (truncZero t)) t) ∧ v T = v (-T) := Iff.rfl

private lemma integrableOn_truncZero_comp (T M : ℝ) (v : ℝ → ℝ) :
    IntegrableOn (fun s ↦ M * v (truncZero s)) (Icc (-T) T) := by
  rw [← iUnion_pieceInterval_eq_Icc T, integrableOn_finite_iUnion]; intro k
  exact (integrableOn_const (C := M * v k.1) ((measure_mono
    (pieceInterval_subset_Icc T k.1)).trans_lt (measure_Icc_lt_top (μ := volume))).ne).congr_fun
      (fun s hs ↦ by simp [hs.2]) (measurableSet_pieceInterval T k.1)

private lemma reflGreen_bdd_Icc (T m : ℝ) :
    ∃ C : ℝ, ∀ t ∈ Icc (-T) T, ∀ s ∈ Icc (-T) T, |reflGreen T m t s| ≤ C :=
  ⟨1 / |Real.sin (m * T)|, fun _ _ _ _ ↦ abs_reflGreen_le T m _ _⟩

private lemma reflGreen_aeMeas_Icc (T m : ℝ) :
    ∀ t ∈ Icc (-T) T, AEStronglyMeasurable (reflGreen T m t) (volume.restrict (Icc (-T) T)) :=
  fun _ _ ↦ ((measurable_reflGreen T m).comp (measurable_const.prodMk measurable_id)
    ).aestronglyMeasurable.restrict

/-- Equivalence between `IsReflPiecewiseSolution` and the Fredholm integral equation on `[-T, T]`
for `0 < T`, `∀ k : ℤ, m ≠ k * π / T`, and `h ∈ L¹([-T, T])`. -/
theorem isReflPiecewiseSolution_iff_integralEq {T m M : ℝ} {h v : ℝ → ℝ} (hT : 0 < T)
    (hm : ∀ k : ℤ, m ≠ k * Real.pi / T) (hh : IntegrableOn h (Icc (-T) T)) :
    IsReflPiecewiseSolution T m M h v ↔
      ∀ t ∈ Icc (-T) T,
        v t = ∫ s in (-T)..T, reflGreen T m t s * (h s - M * v (truncZero s)) := by
  let σ : ℝ → ℝ := fun s ↦ h s - M * v (truncZero s)
  have hσ : IntegrableOn σ (Icc (-T) T) := hh.sub (integrableOn_truncZero_comp T M v)
  refine ⟨fun hv t ht ↦ eqOn_of_isReflSolution hT hm ⟨hv.1, ?_, hv.2.2⟩
      (isReflSolution_integral hT hm hσ) ht, fun hv ↦ ?_⟩
  · filter_upwards [hv.2.1] with x hx; exact hx.congr_deriv (by simp only [σ]; ring)
  · have hw := isReflSolution_integral hT hm hσ
    have hEq : EqOn v (fun t ↦ ∫ s in (-T)..T, reflGreen T m t s * σ s) (Icc (-T) T) := hv
    refine ⟨hw.1.congr fun t ht ↦ by rw [uIcc_of_le (by linarith)] at ht; exact (hEq ht).symm, ?_,
      by rw [hEq (right_mem_Icc.mpr (by linarith)), hEq (left_mem_Icc.mpr (by linarith))];
         exact hw.2.2⟩
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hw.2.1, ae_ne_const (-T),
      ae_ne_const T] with t hwt ht1 ht2 ht
    refine ((hwt ht).congr_of_eventuallyEq (by
      filter_upwards [Ioo_mem_nhds (ht.1.lt_of_ne' ht1) (ht.2.lt_of_ne ht2)] with x hx
      exact hEq (Ioo_subset_Icc_self hx))).congr_deriv ?_
    rw [hEq ⟨by linarith [ht.2], by linarith [ht.1]⟩]; simp only [σ]; ring

/-! ### Explicit combined Green's kernel `\overline{H}_{m, M}` -/

/-- Explicit Green's kernel `\overline{H}_{m, M}` for the periodic reflection-piecewise BVP. -/
@[expose] noncomputable def reflPieceGreen (T m M : ℝ) : ℝ → ℝ → ℝ :=
  combinedKernel T M (reflGreen T m)

/-- Definitional unfolding of `reflPieceGreen`. -/
theorem reflPieceGreen_def (T m M t s : ℝ) :
    reflPieceGreen T m M t s = combinedKernel T M (reflGreen T m) t s := rfl

/-- Simplified representation of `reflPieceGreen` in terms of `pieceInterval` set integrals. -/
theorem reflPieceGreen_eq_sum_pieceInterval {T : ℝ} (hT : 0 ≤ T) (m M t s : ℝ) :
    reflPieceGreen T m M t s = reflGreen T m t s - M * ∑ j : PieceIndex T, ∑ i : PieceIndex T,
      reflGreen T m j.1 s * (pieceMatrix T M (reflGreen T m))⁻¹ i j *
        ∫ r in pieceInterval T i.1, reflGreen T m t r :=
  combinedKernel_eq_sum_pieceInterval hT (reflGreen T m) t s

private noncomputable def reflPieceTail (T m M : ℝ) (g : PieceIndex T → ℝ) (t : ℝ) : ℝ :=
  M * ∑ j : PieceIndex T, ∑ i : PieceIndex T,
    g j * (pieceMatrix T M (reflGreen T m))⁻¹ i j * ∫ r in pieceInterval T i.1, reflGreen T m t r

private lemma reflPieceGreen_eq_sub_tail {T : ℝ} (hT : 0 ≤ T) (m M t s : ℝ) :
    reflPieceGreen T m M t s =
      reflGreen T m t s - reflPieceTail T m M (fun j ↦ reflGreen T m j.1 s) t :=
  reflPieceGreen_eq_sum_pieceInterval hT m M t s

private lemma reflPieceTail_smul (T m M c : ℝ) (g : PieceIndex T → ℝ) (t : ℝ) :
    reflPieceTail T m M (fun j ↦ c * g j) t = c * reflPieceTail T m M g t := by
  simp only [reflPieceTail, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma continuous_setIntegral_pieceInterval_reflGreen (T m : ℝ) (i : PieceIndex T) :
    Continuous (fun t ↦ ∫ r in pieceInterval T i.1, reflGreen T m t r) := by
  rw [continuous_iff_continuousAt]; intro t₀
  refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ 1 / |Real.sin (m * T)|)
    (Eventually.of_forall fun _ ↦ ((measurable_reflGreen T m).comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable.restrict)
    (Eventually.of_forall fun t ↦ Eventually.of_forall fun r ↦ by
      rw [Real.norm_eq_abs]; exact abs_reflGreen_le T m t r)
    (integrableOn_const ((measure_mono (pieceInterval_subset_Icc T i.1)).trans_lt
      measure_Icc_lt_top).ne) ?_
  filter_upwards [ae_restrict_of_ae (ae_ne_const t₀)] with r hr
  rcases lt_or_gt_of_ne hr with hlt | hgt
  · rw [reflGreen_of_lt hlt]
    exact (by simp only [reflGreenLower_def]; fun_prop :
      ContinuousAt (fun t ↦ reflGreenLower T m t r) t₀).tendsto.congr' (by
        filter_upwards [Ioi_mem_nhds hlt] with t ht; exact (reflGreen_of_lt ht).symm)
  · rw [reflGreen_of_le hgt.le]
    exact (by simp only [reflGreenUpper_def]; fun_prop :
      ContinuousAt (fun t ↦ reflGreenUpper T m t r) t₀).tendsto.congr' (by
        filter_upwards [Iio_mem_nhds hgt] with t (ht : t < r); exact (reflGreen_of_le ht.le).symm)

/-- Uniform bound on `|reflPieceGreen T m M t s|` on `[-T, T] × [-T, T]`. -/
theorem abs_reflPieceGreen_le (T m M : ℝ) :
    ∃ C : ℝ, ∀ t ∈ Icc (-T) T, ∀ s ∈ Icc (-T) T, |reflPieceGreen T m M t s| ≤ C := by
  by_cases hT : 0 ≤ T
  · let B : ℝ := 1 / |Real.sin (m * T)|
    refine ⟨B + |M| * ∑ j : PieceIndex T, ∑ i : PieceIndex T,
      B * |(pieceMatrix T M (reflGreen T m))⁻¹ i j| * (B * (2 * T)), fun t _ s _ ↦ ?_⟩
    rw [reflPieceGreen_eq_sum_pieceInterval hT]
    refine (abs_sub _ _).trans (add_le_add (abs_reflGreen_le T m t s) ?_)
    rw [abs_mul]; refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun j _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun i _ ↦ ?_))) (abs_nonneg M)
    have hvol : volume.real (pieceInterval T i.1) ≤ volume.real (Icc (-T) T) :=
      ENNReal.toReal_mono (measure_Icc_lt_top (μ := volume)).ne
        (measure_mono (pieceInterval_subset_Icc T i.1))
    rw [Real.volume_real_Icc_of_le (by linarith), show T - -T = 2 * T by ring] at hvol
    have hint : |∫ r in pieceInterval T i.1, reflGreen T m t r| ≤ B * (2 * T) :=
      abs_integral_le_integral_abs.trans ((integral_mono_of_nonneg (Eventually.of_forall fun _ ↦
        abs_nonneg _) (integrableOn_const ((measure_mono (pieceInterval_subset_Icc T i.1)).trans_lt
          measure_Icc_lt_top).ne) (Eventually.of_forall fun r ↦ abs_reflGreen_le T m t r)).trans
        (by rw [setIntegral_const, smul_eq_mul, mul_comm]
            exact mul_le_mul_of_nonneg_left hvol (by positivity)))
    rw [abs_mul, abs_mul]; exact mul_le_mul (mul_le_mul (abs_reflGreen_le T m j.1 s) le_rfl
      (abs_nonneg _) (by positivity)) hint (abs_nonneg _) (by positivity)
  · exact ⟨0, fun t ht ↦ absurd (ht.1.trans ht.2) (by linarith)⟩

/-- Joint measurability of `(t, s) ↦ reflPieceGreen T m M t s`. -/
theorem measurable_reflPieceGreen (T m M : ℝ) :
    Measurable (fun p : ℝ × ℝ ↦ reflPieceGreen T m M p.1 p.2) := by
  by_cases hT : 0 ≤ T
  · simp_rw [reflPieceGreen_eq_sum_pieceInterval hT]
    refine (measurable_reflGreen T m).sub (measurable_const.mul (Finset.measurable_sum _ fun j _ ↦
      Finset.measurable_sum _ fun i _ ↦ (((measurable_reflGreen T m).comp
        (measurable_const.prodMk measurable_snd)).mul measurable_const).mul
        ((continuous_setIntegral_pieceInterval_reflGreen T m i).measurable.comp measurable_fst)))
  · push Not at hT
    have hfl : ⌊T⌋ < 0 := Int.floor_lt.mpr (by exact_mod_cast hT)
    have hemp : IsEmpty (PieceIndex T) := ⟨fun k ↦ by rcases k.2 with ⟨h1, h2⟩; omega⟩
    have heq : (fun p : ℝ × ℝ ↦ reflPieceGreen T m M p.1 p.2) = fun p ↦ reflGreen T m p.1 p.2 :=
      by ext p; simp [reflPieceGreen_def, combinedKernel_def]
    rw [heq]; exact measurable_reflGreen T m

/-- Constant-forcing integral identity: `∫ s in (-T)..T, reflPieceGreen T m M t s = 1 / (m + M)`. -/
theorem integral_reflPieceGreen_eq_inv {T m M t : ℝ} (hT : 0 < T)
    (hm : ∀ k : ℤ, m ≠ k * Real.pi / T)
    (hdet : IsUnit (pieceMatrix T M (reflGreen T m)).det) (hmM : m + M ≠ 0)
    (ht : t ∈ Icc (-T) T) : ∫ s in (-T)..T, reflPieceGreen T m M t s = 1 / (m + M) := by
  have ⟨hm_ne, _⟩ := (nonEigenvalue_iff_ne_zero_and_sin_ne_zero hT).mp hm
  have huniq := combinedKernel_integral_eq hT (reflGreen_bdd_Icc T m) (reflGreen_aeMeas_Icc T m)
    (integrableOn_const (C := (1 : ℝ)) (measure_Icc_lt_top (μ := volume)).ne) hdet
  have hw : ∀ u ∈ Icc (-T) T, (1 / (m + M) : ℝ) =
      ∫ s in (-T)..T, reflGreen T m u s * (1 - M * (1 / (m + M))) := fun u hu ↦ by
    rw [intervalIntegral.integral_mul_const, integral_reflGreen_eq_inv hT hm hu]
    field_simp [hmM, hm_ne]; ring
  simpa only [reflPieceGreen_def, mul_one] using (huniq.2 (fun _ ↦ 1 / (m + M)) hw t ht).symm

/-! ### Proposition 5.6: Existence, uniqueness, and matrix invertibility -/

/-- Existence and integral representation for the periodic reflection-piecewise problem. -/
theorem isReflPiecewiseSolution_integral {T m M : ℝ} {h : ℝ → ℝ} (hT : 0 < T)
    (hm : ∀ k : ℤ, m ≠ k * Real.pi / T) (hdet : IsUnit (pieceMatrix T M (reflGreen T m)).det)
    (hh : IntegrableOn h (Icc (-T) T)) :
    IsReflPiecewiseSolution T m M h (fun t ↦ ∫ s in (-T)..T, reflPieceGreen T m M t s * h s) :=
  (isReflPiecewiseSolution_iff_integralEq hT hm hh).mpr
    (combinedKernel_integral_eq hT (reflGreen_bdd_Icc T m) (reflGreen_aeMeas_Icc T m) hh hdet).1

/-- Uniqueness of solutions to the periodic reflection-piecewise problem when `pieceMatrix` is
invertible. -/
theorem eqOn_of_isReflPiecewiseSolution {T m M : ℝ} {h v₁ v₂ : ℝ → ℝ} (hT : 0 < T)
    (hm : ∀ k : ℤ, m ≠ k * Real.pi / T)
    (hdet : IsUnit (pieceMatrix T M (reflGreen T m)).det) (hh : IntegrableOn h (Icc (-T) T))
    (hv₁ : IsReflPiecewiseSolution T m M h v₁) (hv₂ : IsReflPiecewiseSolution T m M h v₂) :
    EqOn v₁ v₂ (Icc (-T) T) := fun t ht ↦ by
  have huniq := (combinedKernel_integral_eq hT (reflGreen_bdd_Icc T m) (reflGreen_aeMeas_Icc T m)
    hh hdet).2
  rw [huniq v₁ ((isReflPiecewiseSolution_iff_integralEq hT hm hh).mp hv₁) t ht,
    huniq v₂ ((isReflPiecewiseSolution_iff_integralEq hT hm hh).mp hv₂) t ht]

/-- Existence and uniqueness of solutions to the periodic reflection-piecewise problem. -/
theorem existsUnique_isReflPiecewiseSolution {T m M : ℝ} {h : ℝ → ℝ} (hT : 0 < T)
    (hm : ∀ k : ℤ, m ≠ k * Real.pi / T) (hdet : IsUnit (pieceMatrix T M (reflGreen T m)).det)
    (hh : IntegrableOn h (Icc (-T) T)) :
    ∃ v : ℝ → ℝ, IsReflPiecewiseSolution T m M h v ∧
      (∀ t ∈ Icc (-T) T, v t = ∫ s in (-T)..T, reflPieceGreen T m M t s * h s) ∧
      ∀ w : ℝ → ℝ, IsReflPiecewiseSolution T m M h w → EqOn w v (Icc (-T) T) :=
  ⟨_, isReflPiecewiseSolution_integral hT hm hdet hh, fun _ _ ↦ rfl, fun _ hw ↦
    eqOn_of_isReflPiecewiseSolution hT hm hdet hh hw
      (isReflPiecewiseSolution_integral hT hm hdet hh)⟩

/-- Converse invertibility equivalence: uniqueness for `h = 0` implies invertibility
of `pieceMatrix T M (reflGreen T m)`. -/
theorem isUnit_det_pieceMatrix_of_unique {T m M : ℝ} (hT : 0 < T)
    (hm : ∀ k : ℤ, m ≠ k * Real.pi / T)
    (huniq : ∀ v : ℝ → ℝ, IsReflPiecewiseSolution T m M 0 v → EqOn v 0 (Icc (-T) T)) :
    IsUnit (pieceMatrix T M (reflGreen T m)).det := by
  rw [isUnit_iff_ne_zero]; intro hdet0
  obtain ⟨c, hc_ne, hmul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
  obtain ⟨hvk, hint⟩ := integralEq_of_pieceMatrix_mulVec hT (reflGreen_bdd_Icc T m)
    (reflGreen_aeMeas_Icc T m) integrableOn_zero (show pieceMatrix T M (reflGreen T m) *ᵥ c =
      fun l ↦ ∫ s in (-T)..T, reflGreen T m l.1 s * (0 : ℝ → ℝ) s from by
        ext l; simp [congr_fun hmul l])
  have hzero := huniq _ ((isReflPiecewiseSolution_iff_integralEq hT hm integrableOn_zero).mpr hint)
  exact hc_ne (funext fun k ↦ (hvk k).symm.trans (hzero (pieceIndex_coe_mem_Icc k)))

/-- Unique solvability of the periodic reflection-piecewise BVP for all `h ∈ L¹([-T, T])` is
equivalent to invertibility of `pieceMatrix T M (reflGreen T m)`. -/
theorem existsUnique_isReflPiecewiseSolution_iff {T m M : ℝ} (hT : 0 < T)
    (hm : ∀ k : ℤ, m ≠ k * Real.pi / T) :
    (∀ h : ℝ → ℝ, IntegrableOn h (Icc (-T) T) →
      ∃ v : ℝ → ℝ, IsReflPiecewiseSolution T m M h v ∧
        ∀ w : ℝ → ℝ, IsReflPiecewiseSolution T m M h w → EqOn w v (Icc (-T) T)) ↔
      IsUnit (pieceMatrix T M (reflGreen T m)).det := by
  refine ⟨fun H ↦ ?_, fun hdet h hh ↦ ?_⟩
  · obtain ⟨_, _, hv0⟩ := H 0 integrableOn_zero
    have h0sol : IsReflPiecewiseSolution T m M 0 0 :=
      ⟨(LipschitzWith.const 0).lipschitzOnWith.absolutelyContinuousOnInterval,
        Eventually.of_forall fun _ ↦ by simp, rfl⟩
    exact isUnit_det_pieceMatrix_of_unique hT hm fun w hw t ht ↦
      (hv0 w hw ht).trans (hv0 0 h0sol ht).symm
  · obtain ⟨v, hv, _, huniq⟩ := existsUnique_isReflPiecewiseSolution hT hm hdet hh
    exact ⟨v, hv, huniq⟩

/-! ### Breakpoint sets `D` and `D_t` -/

/-- Breakpoint set `D = {-[T], ..., 0, ..., [T]}` of integer grid points in `[-T, T]`. -/
@[expose] def reflBreakSet (T : ℝ) : Set ℝ := {x : ℝ | ∃ k : PieceIndex T, x = (k.1 : ℝ)}

/-- Augmented breakpoint set `D_t = D ∪ {t, -t}` for `t ∈ [-T, T]`. -/
@[expose] def reflBreakSetAt (T t : ℝ) : Set ℝ := reflBreakSet T ∪ {t, -t}

/-- Definitional unfolding of `reflBreakSet`. -/
theorem reflBreakSet_def (T : ℝ) :
    reflBreakSet T = {x : ℝ | ∃ k : PieceIndex T, x = (k.1 : ℝ)} := rfl

/-- Definitional unfolding of `reflBreakSetAt`. -/
theorem reflBreakSetAt_def (T t : ℝ) : reflBreakSetAt T t = reflBreakSet T ∪ {t, -t} := rfl

@[simp] theorem mem_reflBreakSet {T x : ℝ} :
    x ∈ reflBreakSet T ↔ ∃ k : PieceIndex T, x = (k.1 : ℝ) := Iff.rfl

@[simp] theorem mem_reflBreakSetAt {T t s : ℝ} :
    s ∈ reflBreakSetAt T t ↔ (∃ k : PieceIndex T, s = (k.1 : ℝ)) ∨ s = t ∨ s = -t := by
  rw [reflBreakSetAt_def, mem_union, mem_insert_iff, mem_singleton_iff]; rfl

private lemma finite_reflBreakSet (T : ℝ) : (reflBreakSet T).Finite :=
  (Set.finite_range (fun k : PieceIndex T ↦ (k.1 : ℝ))).subset fun _ ⟨k, hk⟩ ↦ ⟨k, hk.symm⟩

private lemma finite_reflBreakSetAt (T t : ℝ) : (reflBreakSetAt T t).Finite :=
  (finite_reflBreakSet T).union ((Set.finite_singleton t).union (Set.finite_singleton (-t)))

private lemma neg_mem_reflBreakSet {T x : ℝ} : -x ∈ reflBreakSet T ↔ x ∈ reflBreakSet T :=
  ⟨fun ⟨k, hk⟩ ↦ ⟨pieceIndexNeg T k, by simp; linarith⟩,
    fun ⟨k, hk⟩ ↦ ⟨pieceIndexNeg T k, by simp; linarith⟩⟩

private lemma neg_mem_reflBreakSetAt {T t s : ℝ} :
    -s ∈ reflBreakSetAt T (-t) ↔ s ∈ reflBreakSetAt T t := by
  simp only [mem_reflBreakSetAt, neg_eq_iff_eq_neg]
  constructor <;> rintro (⟨k, hk⟩ | h | h) <;>
    first | exact Or.inl ⟨pieceIndexNeg T k, by simp; linarith⟩ |
            exact Or.inr (Or.inl (by linarith)) | exact Or.inr (Or.inr (by linarith))

private lemma not_mem_reflBreakSet_sdiff_zero_iff {T t : ℝ} (ht : t ∈ Icc (-T) T) :
    t ∉ reflBreakSet T \ {0} ↔ ∀ k : ℤ, k ≠ 0 → t ≠ (k : ℝ) := by
  constructor
  · intro h k hk heq; apply h
    have hle : (-k : ℤ) ≤ ⌊T⌋ := Int.le_floor.mpr (by push_cast; linarith [ht.1])
    refine ⟨⟨⟨k, ⟨by omega, Int.le_floor.mpr (by linarith [ht.2])⟩⟩, heq⟩, by simpa [heq]⟩
  · rintro h ⟨⟨k, hk⟩, h0⟩; exact h k.1 (fun hz ↦ h0 (by simp [hk, hz])) hk

/-! ### Proposition 5.15: Partial derivative in `s` -/

/-- Partial derivative of `\overline{H}_{m, M}` in the second variable:
`∂_s \overline{H}_{m, M}(t, s) = m * \overline{H}_{m, M}(t, -s)` for `s ∉ D_t`. -/
theorem hasDerivAt_reflPieceGreen_snd {T m M t s : ℝ} (hT : 0 ≤ T)
    (hsD : s ∉ reflBreakSetAt T t) :
    HasDerivAt (fun y ↦ reflPieceGreen T m M t y) (m * reflPieceGreen T m M t (-s)) s := by
  have hsB : s ∉ reflBreakSet T := fun h ↦ hsD (mem_reflBreakSetAt.mpr (Or.inl h))
  have hd0 := hasDerivAt_reflGreen_snd (T := T) (m := m)
    (fun h ↦ hsD (mem_reflBreakSetAt.mpr (Or.inr (Or.inl h))))
    (fun h ↦ hsD (mem_reflBreakSetAt.mpr (Or.inr (Or.inr h))))
  have hd_sum : HasDerivAt (fun y ↦ reflPieceTail T m M (fun j ↦ reflGreen T m j.1 y) t)
      (reflPieceTail T m M (fun j ↦ m * reflGreen T m j.1 (-s)) t) s :=
    HasDerivAt.const_mul M (HasDerivAt.fun_sum fun j _ ↦ HasDerivAt.fun_sum fun _ _ ↦
      ((hasDerivAt_reflGreen_snd (T := T) (m := m) (fun h ↦ hsB ⟨j, h⟩)
        (fun h ↦ hsB ⟨pieceIndexNeg T j, by simp [h]⟩)).mul_const _).mul_const _)
  refine ((hd0.fun_sub hd_sum).congr_of_eventuallyEq (Eventually.of_forall fun y ↦
    reflPieceGreen_eq_sub_tail hT m M t y)).congr_deriv ?_
  rw [reflPieceGreen_eq_sub_tail hT, mul_sub, reflPieceTail_smul]

/-- Within-interval partial derivative in `s` on `[-T, T]` for `s ∉ D_t`. -/
theorem hasDerivWithinAt_reflPieceGreen_snd {T m M t s : ℝ} (hT : 0 ≤ T)
    (hsD : s ∉ reflBreakSetAt T t) :
    HasDerivWithinAt (fun y ↦ reflPieceGreen T m M t y) (m * reflPieceGreen T m M t (-s))
      (Icc (-T) T) s := (hasDerivAt_reflPieceGreen_snd hT hsD).hasDerivWithinAt

/-! ### Proposition 5.7 and Remark 5.8 (lines 1267–1316) -/

/-- Continuity in the first argument: `t ↦ reflPieceGreen T m M t s` is continuous on
`[-T, T] \ {s}`. -/
theorem continuousOn_reflPieceGreen_fst_off_pt {T : ℝ} (hT : 0 ≤ T) (m M s : ℝ) :
    ContinuousOn (fun t ↦ reflPieceGreen T m M t s) (Icc (-T) T \ {s}) :=
  ((continuousOn_reflGreen_fst_off_pt T m s).sub (continuousOn_const.mul
    (continuousOn_finsetSum _ fun _ _ ↦ continuousOn_finsetSum _ fun i _ ↦
      continuousOn_const.mul (continuous_setIntegral_pieceInterval_reflGreen T m i).continuousOn))
    ).congr fun t _ ↦ reflPieceGreen_eq_sum_pieceInterval hT m M t s

/-- Continuity in the second argument: `s ↦ reflPieceGreen T m M t s` is continuous on
`[-T, T] \ ({t} ∪ D)`. -/
theorem continuousOn_reflPieceGreen_snd_off_pt_break {T : ℝ} (hT : 0 ≤ T) (m M t : ℝ) :
    ContinuousOn (fun s ↦ reflPieceGreen T m M t s) (Icc (-T) T \ ({t} ∪ reflBreakSet T)) :=
  (((continuousOn_reflGreen_snd_off_pt T m t).mono
    (sdiff_subset_sdiff_right (u := {t} ∪ reflBreakSet T) subset_union_left)).sub
    (continuousOn_const.mul (continuousOn_finsetSum _ fun j _ ↦ continuousOn_finsetSum _ fun _ _ ↦
      (((continuousOn_reflGreen_snd_off_pt T m j.1).mono fun s
        (hs : s ∈ Icc (-T) T \ ({t} ∪ reflBreakSet T)) ↦ ⟨hs.1, fun h ↦ hs.2 (Or.inr ⟨j, h⟩)⟩
        ).mul continuousOn_const).mul continuousOn_const))
    ).congr fun s _ ↦ reflPieceGreen_eq_sum_pieceInterval hT m M t s

/-- Uniqueness of the Green's kernel, a.e. and pointwise off `{t} ∪ D`. -/
theorem reflPieceGreen_unique_of_integral {T m M : ℝ} {K : ℝ → ℝ → ℝ} (hT : 0 < T)
    (hm : ∀ k : ℤ, m ≠ k * Real.pi / T) (hdet : IsUnit (pieceMatrix T M (reflGreen T m)).det)
    (hK_sol : ∀ h : ℝ → ℝ, IntegrableOn h (Icc (-T) T) →
      IsReflPiecewiseSolution T m M h (fun t ↦ ∫ s in (-T)..T, K t s * h s))
    {t : ℝ} (ht : t ∈ Icc (-T) T) (hK_int : IntegrableOn (K t) (Icc (-T) T)) :
    (K t =ᵐ[volume.restrict (Icc (-T) T)] reflPieceGreen T m M t) ∧
    (ContinuousOn (K t) (Icc (-T) T \ ({t} ∪ reflBreakSet T)) →
      ∀ s ∈ Icc (-T) T \ ({t} ∪ reflBreakSet T), K t s = reflPieceGreen T m M t s) := by
  have hae : K t =ᵐ[volume.restrict (Icc (-T) T)] reflPieceGreen T m M t := by
    obtain ⟨C, hC⟩ := abs_reflPieceGreen_le T m M
    have hH_int : IntegrableOn (reflPieceGreen T m M t) (Icc (-T) T) :=
      (integrableOn_const (C := max C 0) (measure_Icc_lt_top (μ := volume)).ne).mono'
        (((measurable_reflPieceGreen T m M).comp
          (measurable_const.prodMk measurable_id)).aestronglyMeasurable.restrict)
        (by filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
            rw [Real.norm_eq_abs]; exact (hC t ht s hs).trans (le_max_left C 0))
    refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
      (fun _ _ _ ↦ hK_int.integrableOn) (fun _ _ _ ↦ hH_int.integrableOn) fun E hE _ ↦ ?_
    let σ : ℝ → ℝ := E.indicator (fun _ ↦ (1 : ℝ))
    have hσ : IntegrableOn σ (Icc (-T) T) :=
      (integrableOn_const measure_Icc_lt_top.ne).indicator hE
    have heq := eqOn_of_isReflPiecewiseSolution hT hm hdet hσ (hK_sol σ hσ)
      (isReflPiecewiseSolution_integral hT hm hdet hσ) ht
    dsimp only at heq
    have hInd : ∀ f : ℝ → ℝ, Set.EqOn (fun s ↦ f s * σ s) (E.indicator f) (Icc (-T) T) :=
      fun f s _ ↦ by by_cases hs : s ∈ E <;> simp [σ, hs]
    rw [Icc_integral_eq hT.le, Icc_integral_eq hT.le, setIntegral_congr_fun measurableSet_Icc
      (hInd (K t)), setIntegral_congr_fun measurableSet_Icc (hInd (reflPieceGreen T m M t))] at heq
    simpa only [← integral_indicator hE] using heq
  refine ⟨hae, fun hKc s hs ↦ eq_of_forall_dist_le fun δ hδ ↦ ?_⟩
  let F := {t} ∪ reflBreakSet T
  have hF_fin : F.Finite := (Set.finite_singleton t).union (finite_reflBreakSet T)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.mp (Eventually.and
    ((hKc s hs).eventually (Metric.ball_mem_nhds (K t s) (half_pos hδ)))
    (((continuousOn_reflPieceGreen_snd_off_pt_break hT.le m M t) s hs).eventually
      (Metric.ball_mem_nhds (reflPieceGreen T m M t s) (half_pos hδ))))
  let a := max (-T) (s - ε); let b := min T (s + ε)
  have hab : a < b := by simp only [a, b, lt_min_iff, max_lt_iff]; exact
    ⟨⟨by linarith, by linarith [hs.1.2]⟩, ⟨by linarith [hs.1.1], by linarith⟩⟩
  have hsub : Ioo a b ⊆ Icc (-T) T ∩ Metric.ball s ε := fun x hx ↦
    ⟨⟨(le_max_left _ _).trans hx.1.le, hx.2.le.trans (min_le_left _ _)⟩, Metric.mem_ball.mpr
      (abs_lt.mpr ⟨by linarith [hx.1, le_max_right (-T) (s - ε)],
        by linarith [hx.2, min_le_right T (s + ε)]⟩)⟩
  have hpos : 0 < volume (Ioo a b \ F) := by
    rw [measure_sdiff_null (hF_fin.measure_zero volume), Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)
  have hae' : ∀ᵐ x ∂volume.restrict (Icc (-T) T), K t x = reflPieceGreen T m M t x := hae
  rw [ae_restrict_iff' measurableSet_Icc, ae_iff] at hae'
  obtain ⟨x, hxmem, hxeq⟩ : ∃ x ∈ Ioo a b \ F, K t x = reflPieceGreen T m M t x := by
    by_contra hnone; push Not at hnone
    exact hpos.ne' (measure_mono_null (fun x hx ↦ by
      simp only [mem_ofPred_eq, not_imp]; exact ⟨(hsub hx.1).1, hnone x hx⟩) hae')
  obtain ⟨hx1, hx2⟩ := hball ⟨(hsub hxmem.1).2, ⟨(hsub hxmem.1).1, hxmem.2⟩⟩
  rw [dist_comm] at hx1; rw [← hxeq] at hx2
  linarith [dist_triangle (K t s) (K t x) (reflPieceGreen T m M t s)]

/-- `C¹` regularity in the second argument: for `t ∈ ℝ`, `s ↦ reflPieceGreen T m M t s` is
`C¹` on `(-T, T) \ D_t`. -/
theorem contDiffOn_reflPieceGreen_snd {T : ℝ} (hT : 0 ≤ T) (m M t : ℝ) :
    ContDiffOn ℝ 1 (fun s ↦ reflPieceGreen T m M t s) (Ioo (-T) T \ reflBreakSetAt T t) := by
  let U := Ioo (-T) T \ reflBreakSetAt T t
  have hU_ud : UniqueDiffOn ℝ U :=
    (isOpen_Ioo.sdiff (finite_reflBreakSetAt T t).isClosed).uniqueDiffOn
  rw [contDiffOn_one_iff_derivWithin hU_ud]
  refine ⟨fun s hs ↦
      (hasDerivAt_reflPieceGreen_snd hT hs.2).differentiableAt.differentiableWithinAt,
    ContinuousOn.congr (continuousOn_const.mul ((continuousOn_reflPieceGreen_snd_off_pt_break
      hT m M t).comp continuousOn_neg fun s hs ↦ ⟨⟨by linarith [hs.1.2], by linarith [hs.1.1]⟩,
      by rintro (h | h)
         · rw [mem_singleton_iff] at h
           exact hs.2 (mem_reflBreakSetAt.mpr (Or.inr (Or.inr (by linarith))))
         · exact hs.2 (mem_reflBreakSetAt.mpr (Or.inl (neg_mem_reflBreakSet.mp h)))⟩))
      fun s hs ↦ (hasDerivAt_reflPieceGreen_snd hT hs.2).hasDerivWithinAt.derivWithin (hU_ud s hs)⟩

private lemma hasDerivWithinAt_setIntegral_pieceInterval_reflGreen {T m t : ℝ} (hT : 0 < T)
    (hm : ∀ k : ℤ, m ≠ k * Real.pi / T) (i : PieceIndex T) (ht : t ∈ Icc (-T) T)
    (htD : t ∉ reflBreakSet T \ {0}) :
    HasDerivWithinAt (fun x ↦ ∫ r in pieceInterval T i.1, reflGreen T m x r)
      ((if truncZero t = i.1 then (1 : ℝ) else 0) -
        m * ∫ r in pieceInterval T i.1, reflGreen T m (-t) r) (Icc (-T) T) t := by
  let F : ℝ → ℝ := fun x ↦ ∫ r in pieceInterval T i.1, reflGreen T m x r
  let χ : ℝ → ℝ := (pieceInterval T i.1).indicator (fun _ ↦ (1 : ℝ))
  let g : ℝ → ℝ := fun u ↦ χ u - m * F (-u)
  have hF_eq : ∀ x, F x = ∫ r in (-T)..T, reflGreen T m x r * χ r := fun x ↦ by
    rw [Icc_integral_eq hT.le, show (fun r ↦ reflGreen T m x r * χ r) =
        (pieceInterval T i.1).indicator (reflGreen T m x) from by
      ext r; by_cases hr : r ∈ pieceInterval T i.1 <;> simp [χ, hr],
      setIntegral_indicator (measurableSet_pieceInterval T i.1),
      inter_eq_right.mpr (pieceInterval_subset_Icc T i.1)]
  have hχ_int : IntegrableOn χ (Icc (-T) T) :=
    (integrableOn_const measure_Icc_lt_top.ne).indicator (measurableSet_pieceInterval T i.1)
  have hsol : IsReflSolution T m χ F := by
    simpa only [← hF_eq] using isReflSolution_integral hT hm hχ_int
  have hF_cont : Continuous F := continuous_setIntegral_pieceInterval_reflGreen T m i
  have hg_int : IntegrableOn g (Icc (-T) T) :=
    hχ_int.sub (continuous_const.mul (hF_cont.comp continuous_neg)).continuousOn.integrableOn_Icc
  have hF_intEq : ∀ x ∈ Icc (-T) T, F x = F (-T) + ∫ u in (-T)..x, g u :=
    (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      (by linarith : -T ≤ T) hg_int).mp ⟨hsol.1, hsol.2.1⟩
  have hg_eq : g =ᶠ[𝓝[Icc (-T) T] t]
      fun u ↦ (if truncZero t = i.1 then 1 else 0) - m * F (-u) := by
    filter_upwards [nhdsWithin_le_nhds (truncZero_eventuallyEq_const
      ((not_mem_reflBreakSet_sdiff_zero_iff ht).mp htD)), self_mem_nhdsWithin] with u hu huIcc
    have hm' : u ∈ pieceInterval T i.1 ↔ truncZero t = i.1 := by simp [mem_pieceInterval, huIcc, hu]
    by_cases h : truncZero t = i.1 <;> simp [g, χ, h, hm'.mpr, hm'.not.mpr]
  have hd_int := @intervalIntegral.integral_hasDerivWithinAt_right ℝ _ _ _ g (-T) t
    ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
      (hg_int.mono_set (Icc_subset_Icc_right ht.2)))
    (Icc (-T) T) (Icc (-T) T) (@intervalIntegral.FTCFilter.nhdsIcc t (-T) T ⟨ht⟩)
    (AEStronglyMeasurable.stronglyMeasurableAtFilter_of_mem hg_int.aestronglyMeasurable
      self_mem_nhdsWithin) ((continuous_const.sub (continuous_const.mul
      (hF_cont.comp continuous_neg))).continuousWithinAt.congr_of_eventuallyEq
      hg_eq (hg_eq.self_of_nhdsWithin ht))
  refine ((hd_int.const_add (F (-T))).congr hF_intEq (hF_intEq t ht)).congr_deriv ?_
  have hm' : t ∈ pieceInterval T i.1 ↔ truncZero t = i.1 := by simp [mem_pieceInterval, ht]
  by_cases h : truncZero t = i.1 <;> simp [g, χ, F, h, hm'.mpr, hm'.not.mpr]

/-- Within-interval differential equation:
`∂_t \overline{H}_{m, M}(t, s) + m \overline{H}_{m, M}(-t, s) + M \overline{H}_{m, M}([t], s) = 0`
for `t ∈ [-T, T] \ ({s, -s} ∪ (D \ {0}))`. -/
theorem hasDerivWithinAt_reflPieceGreen_fst {T m M t s : ℝ} (hT : 0 < T)
    (hm : ∀ k : ℤ, m ≠ k * Real.pi / T) (hdet : IsUnit (pieceMatrix T M (reflGreen T m)).det)
    (ht : t ∈ Icc (-T) T) (hne1 : t ≠ s) (hne2 : t ≠ -s) (htD : t ∉ reflBreakSet T \ {0}) :
    HasDerivWithinAt (fun x ↦ reflPieceGreen T m M x s)
      (-m * reflPieceGreen T m M (-t) s - M * reflPieceGreen T m M (truncZero t) s)
      (Icc (-T) T) t := by
  have hd0 := (hasDerivAt_reflGreen_fst (T := T) (m := m) hne1.symm
    (fun h ↦ hne2 (by linarith))).hasDerivWithinAt (s := Icc (-T) T)
  have hd_sum : HasDerivWithinAt (fun x ↦ reflPieceTail T m M (fun j ↦ reflGreen T m j.1 s) x)
      (M * ∑ j : PieceIndex T, ∑ i : PieceIndex T,
        reflGreen T m j.1 s * (pieceMatrix T M (reflGreen T m))⁻¹ i j *
          ((if truncZero t = i.1 then (1 : ℝ) else 0) -
            m * ∫ r in pieceInterval T i.1, reflGreen T m (-t) r)) (Icc (-T) T) t :=
    HasDerivWithinAt.const_mul M (HasDerivWithinAt.fun_sum fun _ _ ↦
      HasDerivWithinAt.fun_sum fun i _ ↦ HasDerivWithinAt.const_mul _
        (hasDerivWithinAt_setIntegral_pieceInterval_reflGreen hT hm i ht htD))
  refine ((hd0.fun_sub hd_sum).congr (fun x _ ↦ reflPieceGreen_eq_sub_tail hT.le m M x s)
    (reflPieceGreen_eq_sub_tail hT.le m M t s)).congr_deriv ?_
  let l : PieceIndex T := ⟨truncZero t, truncZero_mem_Icc ht⟩
  have hsum_piece : M * ∑ j : PieceIndex T, ∑ i : PieceIndex T,
      reflGreen T m j.1 s * (pieceMatrix T M (reflGreen T m))⁻¹ i j *
        (if truncZero t = i.1 then (1 : ℝ) else 0) = M * reflPieceGreen T m M (truncZero t) s := by
    rw [reflPieceGreen_def, combinedKernel_apply_index (G := reflGreen T m) (M := M) hT.le hdet l s]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_eq_single l (fun i _ hne ↦ by
      simp [show truncZero t ≠ i.1 from fun h ↦ hne (Subtype.ext h.symm)])
      (fun h ↦ absurd (Finset.mem_univ l) h)]; simp [l, mul_comm]
  rw [reflPieceGreen_eq_sub_tail hT.le m M (-t) s]
  have hsplit : M * ∑ j : PieceIndex T, ∑ i : PieceIndex T,
      reflGreen T m j.1 s * (pieceMatrix T M (reflGreen T m))⁻¹ i j *
        ((if truncZero t = i.1 then (1 : ℝ) else 0) -
          m * ∫ r in pieceInterval T i.1, reflGreen T m (-t) r) =
      M * reflPieceGreen T m M (truncZero t) s -
        m * reflPieceTail T m M (fun j ↦ reflGreen T m j.1 s) (-t) := by
    rw [← hsum_piece]; simp only [reflPieceTail, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  linarith

/-- Nonlocal reflection-piecewise ODE:
`∂_t \overline{H}_{m, M}(t, s) + m \overline{H}_{m, M}(-t, s) + M \overline{H}_{m, M}([t], s) = 0`
for `t ∈ (-T, T) \ ({s, -s} ∪ (D \ {0}))`. -/
theorem hasDerivAt_reflPieceGreen_fst {T m M t s : ℝ} (hT : 0 < T)
    (hm : ∀ k : ℤ, m ≠ k * Real.pi / T) (hdet : IsUnit (pieceMatrix T M (reflGreen T m)).det)
    (ht : t ∈ Ioo (-T) T) (hne1 : t ≠ s) (hne2 : t ≠ -s) (htD : t ∉ reflBreakSet T \ {0}) :
    HasDerivAt (fun x ↦ reflPieceGreen T m M x s)
      (-m * reflPieceGreen T m M (-t) s - M * reflPieceGreen T m M (truncZero t) s) t :=
  (hasDerivWithinAt_reflPieceGreen_fst hT hm hdet (Ioo_subset_Icc_self ht) hne1 hne2 htD).hasDerivAt
    (Icc_mem_nhds ht.1 ht.2)

/-- Continuity of the `t`-derivative formula of `reflPieceGreen` on
`[-T, T] \ ({s, -s} ∪ (D \ {0}))`. -/
theorem continuousOn_deriv_fst_reflPieceGreen {T : ℝ} (hT : 0 ≤ T) (m M s : ℝ) :
    ContinuousOn
      (fun t ↦ -m * reflPieceGreen T m M (-t) s - M * reflPieceGreen T m M (truncZero t) s)
      (Icc (-T) T \ ({s, -s} ∪ (reflBreakSet T \ {0}))) := by
  have hmaps : MapsTo (fun t : ℝ ↦ -t) (Icc (-T) T \ ({s, -s} ∪ (reflBreakSet T \ {0})))
      (Icc (-T) T \ {s}) := fun t ht ↦ ⟨neg_mem_Icc ht.1, fun h ↦ by
    rw [mem_singleton_iff] at h; exact ht.2 (Or.inl (Or.inr (mem_singleton_iff.mpr (by linarith))))⟩
  refine ((continuousOn_const (c := -m)).mul ((continuousOn_reflPieceGreen_fst_off_pt hT m M s
    ).comp continuousOn_neg hmaps)).sub fun t ht ↦ (continuousWithinAt_const (b :=
      M * reflPieceGreen T m M (truncZero t) s)).congr_of_eventuallyEq (by
        filter_upwards [nhdsWithin_le_nhds (truncZero_eventuallyEq_const
          ((not_mem_reflBreakSet_sdiff_zero_iff ht.1).mp fun h ↦ ht.2 (Or.inr h)))] with x hx
        simp [hx]) rfl

/-- `C¹` regularity in the first argument: `t ↦ reflPieceGreen T m M t s` is `C¹` on
`(-T, T) \ ({s, -s} ∪ (D \ {0}))`. -/
theorem contDiffOn_reflPieceGreen_fst {T m M s : ℝ} (hT : 0 < T)
    (hm : ∀ k : ℤ, m ≠ k * Real.pi / T) (hdet : IsUnit (pieceMatrix T M (reflGreen T m)).det) :
    ContDiffOn ℝ 1 (fun t ↦ reflPieceGreen T m M t s)
      (Ioo (-T) T \ ({s, -s} ∪ (reflBreakSet T \ {0}))) := by
  let U := Ioo (-T) T \ ({s, -s} ∪ (reflBreakSet T \ {0}))
  have hU_ud : UniqueDiffOn ℝ U := (isOpen_Ioo.sdiff ((((Set.finite_singleton s).union
    (Set.finite_singleton (-s))).union ((finite_reflBreakSet T).subset Set.sdiff_subset)
    ).isClosed)).uniqueDiffOn
  rw [contDiffOn_one_iff_derivWithin hU_ud]
  have hd : ∀ t ∈ U, HasDerivAt (fun x ↦ reflPieceGreen T m M x s)
      (-m * reflPieceGreen T m M (-t) s - M * reflPieceGreen T m M (truncZero t) s) t :=
    fun t ht ↦ hasDerivAt_reflPieceGreen_fst hT hm hdet ht.1 (fun h ↦ ht.2 (Or.inl (Or.inl h)))
      (fun h ↦ ht.2 (Or.inl (Or.inr h))) (fun h ↦ ht.2 (Or.inr h))
  refine ⟨fun t ht ↦ (hd t ht).differentiableAt.differentiableWithinAt, ContinuousOn.congr
    ((continuousOn_deriv_fst_reflPieceGreen hT.le m M s).mono
      (sdiff_subset_sdiff_left Ioo_subset_Icc_self))
    fun t ht ↦ (hd t ht).hasDerivWithinAt.derivWithin (hU_ud t ht)⟩

/-- Lower diagonal limit `\overline{H}_{m, M}(t^+, t) = \overline{H}_{m, M}(t, t^-)` (`t ∉ D`). -/
@[expose] noncomputable def reflPieceGreenLowerAt (T m M t : ℝ) : ℝ :=
  reflGreenLower T m t t - M * ∑ j : PieceIndex T, ∑ i : PieceIndex T,
    reflGreen T m j.1 t * (pieceMatrix T M (reflGreen T m))⁻¹ i j *
      ∫ r in pieceInterval T i.1, reflGreen T m t r

/-- Upper diagonal limit `\overline{H}_{m, M}(t^-, t) = \overline{H}_{m, M}(t, t^+)` (`t ∉ D`). -/
@[expose] noncomputable def reflPieceGreenUpperAt (T m M t : ℝ) : ℝ :=
  reflGreenUpper T m t t - M * ∑ j : PieceIndex T, ∑ i : PieceIndex T,
    reflGreen T m j.1 t * (pieceMatrix T M (reflGreen T m))⁻¹ i j *
      ∫ r in pieceInterval T i.1, reflGreen T m t r

/-- Definitional unfolding of `reflPieceGreenLowerAt`. -/
theorem reflPieceGreenLowerAt_def (T m M t : ℝ) : reflPieceGreenLowerAt T m M t =
    reflGreenLower T m t t - M * ∑ j : PieceIndex T, ∑ i : PieceIndex T,
      reflGreen T m j.1 t * (pieceMatrix T M (reflGreen T m))⁻¹ i j *
        ∫ r in pieceInterval T i.1, reflGreen T m t r := rfl

/-- Definitional unfolding of `reflPieceGreenUpperAt`. -/
theorem reflPieceGreenUpperAt_def (T m M t : ℝ) : reflPieceGreenUpperAt T m M t =
    reflGreenUpper T m t t - M * ∑ j : PieceIndex T, ∑ i : PieceIndex T,
      reflGreen T m j.1 t * (pieceMatrix T M (reflGreen T m))⁻¹ i j *
        ∫ r in pieceInterval T i.1, reflGreen T m t r := rfl

private lemma continuousAt_reflGreen_snd_of_ne {T m j t : ℝ} (hne : t ≠ j) :
    ContinuousAt (reflGreen T m j) t := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact (by simp only [reflGreenLower_def]; fun_prop :
      Continuous (fun s ↦ reflGreenLower T m j s)).continuousAt.congr (by
        filter_upwards [Iio_mem_nhds hlt] with s (hs : s < j); exact (reflGreen_of_lt hs).symm)
  · exact (by simp only [reflGreenUpper_def]; fun_prop :
      Continuous (fun s ↦ reflGreenUpper T m j s)).continuousAt.congr (by
        filter_upwards [Ioi_mem_nhds hgt] with s (hs : j < s); exact (reflGreen_of_le hs.le).symm)

private lemma tendsto_reflPieceGreen_tail_snd {T m M t : ℝ} {F : Filter ℝ} {g : PieceIndex T → ℝ}
    (hg : ∀ j : PieceIndex T, Tendsto (reflGreen T m j.1) F (𝓝 (g j))) :
    Tendsto (fun s ↦ reflPieceTail T m M (fun j ↦ reflGreen T m j.1 s) t) F
      (𝓝 (reflPieceTail T m M g t)) :=
  tendsto_const_nhds.mul (tendsto_finsetSum _ fun j _ ↦ tendsto_finsetSum _ fun _ _ ↦
    ((hg j).mul tendsto_const_nhds).mul tendsto_const_nhds)

/-- Left lateral limit in `s` of `\overline{H}_{m, M}(t, ·)` away from `D`. -/
theorem tendsto_reflPieceGreen_snd_left {T m M t : ℝ} (hT : 0 ≤ T) (htD : t ∉ reflBreakSet T) :
    Tendsto (reflPieceGreen T m M t) (𝓝[<] t) (𝓝 (reflPieceGreenLowerAt T m M t)) :=
  ((tendsto_reflGreen_snd_left T m t).sub (tendsto_reflPieceGreen_tail_snd fun j ↦
    (continuousAt_reflGreen_snd_of_ne (fun h ↦ htD ⟨j, h⟩)).tendsto.mono_left
      nhdsWithin_le_nhds)).congr fun s ↦ (reflPieceGreen_eq_sub_tail hT m M t s).symm

/-- Right lateral limit in `s` of `\overline{H}_{m, M}(t, ·)` away from `D`. -/
theorem tendsto_reflPieceGreen_snd_right {T m M t : ℝ} (hT : 0 ≤ T) (htD : t ∉ reflBreakSet T) :
    Tendsto (reflPieceGreen T m M t) (𝓝[>] t) (𝓝 (reflPieceGreenUpperAt T m M t)) :=
  ((tendsto_reflGreen_snd_right T m t).sub (tendsto_reflPieceGreen_tail_snd fun j ↦
    (continuousAt_reflGreen_snd_of_ne (fun h ↦ htD ⟨j, h⟩)).tendsto.mono_left
      nhdsWithin_le_nhds)).congr fun s ↦ (reflPieceGreen_eq_sub_tail hT m M t s).symm

private lemma tendsto_reflPieceGreen_fst_sum (T m M t : ℝ) :
    Tendsto (fun x ↦ reflPieceTail T m M (fun j ↦ reflGreen T m j.1 t) x) (𝓝 t)
      (𝓝 (reflPieceTail T m M (fun j ↦ reflGreen T m j.1 t) t)) :=
  tendsto_const_nhds.mul (tendsto_finsetSum _ fun _ _ ↦ tendsto_finsetSum _ fun i _ ↦
    tendsto_const_nhds.mul
      (continuous_setIntegral_pieceInterval_reflGreen T m i).continuousAt.tendsto)

/-- Right lateral limit in `t` of `\overline{H}_{m, M}(·, t)` at `t`. -/
theorem tendsto_reflPieceGreen_fst_right {T : ℝ} (hT : 0 ≤ T) (m M t : ℝ) :
    Tendsto (fun x ↦ reflPieceGreen T m M x t) (𝓝[>] t) (𝓝 (reflPieceGreenLowerAt T m M t)) :=
  ((tendsto_reflGreen_fst_right T m t).sub ((tendsto_reflPieceGreen_fst_sum T m M t).mono_left
    (nhdsWithin_le_nhds (s := Ioi t)))).congr fun x ↦ (reflPieceGreen_eq_sub_tail hT m M x t).symm

/-- Left lateral limit in `t` of `\overline{H}_{m, M}(·, t)` at `t`. -/
theorem tendsto_reflPieceGreen_fst_left {T : ℝ} (hT : 0 ≤ T) (m M t : ℝ) :
    Tendsto (fun x ↦ reflPieceGreen T m M x t) (𝓝[<] t) (𝓝 (reflPieceGreenUpperAt T m M t)) :=
  ((tendsto_reflGreen_fst_left T m t).sub ((tendsto_reflPieceGreen_fst_sum T m M t).mono_left
    (nhdsWithin_le_nhds (s := Iio t)))).congr fun x ↦ (reflPieceGreen_eq_sub_tail hT m M x t).symm

/-- Diagonal jump of `\overline{H}_{m, M}`:
`reflPieceGreenLowerAt T m M t - reflPieceGreenUpperAt T m M t = 1` whenever `sin (m * T) ≠ 0`. -/
theorem reflPieceGreenLowerAt_sub_reflPieceGreenUpperAt {T m M : ℝ} (hsin : Real.sin (m * T) ≠ 0)
    (t : ℝ) : reflPieceGreenLowerAt T m M t - reflPieceGreenUpperAt T m M t = 1 := by
  rw [reflPieceGreenLowerAt_def, reflPieceGreenUpperAt_def, sub_sub_sub_cancel_right]
  exact reflGreenLower_sub_reflGreenUpper_diag hsin t

/-- General lateral-limit jump identity in `s`: at every `t ∈ ℝ`, left and right lateral limits
of `s ↦ reflPieceGreen T m M t s` exist and satisfy the general jump formula. -/
theorem tendsto_reflPieceGreen_snd_jump_general {T m M t : ℝ} (hT : 0 ≤ T)
    (hsin : Real.sin (m * T) ≠ 0) :
    let gMinus : PieceIndex T → ℝ := fun j ↦
      if (j.1 : ℝ) = t then reflGreenLower T m j.1 t else reflGreen T m j.1 t
    let gPlus : PieceIndex T → ℝ := fun j ↦
      if (j.1 : ℝ) = t then reflGreenUpper T m j.1 t else reflGreen T m j.1 t
    ∃ Lminus Lplus : ℝ, Tendsto (reflPieceGreen T m M t) (𝓝[<] t) (𝓝 Lminus) ∧
      Tendsto (reflPieceGreen T m M t) (𝓝[>] t) (𝓝 Lplus) ∧
      Lminus - Lplus = 1 - M * ∑ j : PieceIndex T, ∑ i : PieceIndex T,
        (gMinus j - gPlus j) * (pieceMatrix T M (reflGreen T m))⁻¹ i j *
          ∫ r in pieceInterval T i.1, reflGreen T m t r := by
  intro gMinus gPlus
  have hj_lim : ∀ j : PieceIndex T, Tendsto (reflGreen T m j.1) (𝓝[<] t) (𝓝 (gMinus j)) ∧
      Tendsto (reflGreen T m j.1) (𝓝[>] t) (𝓝 (gPlus j)) := fun j ↦ by
    by_cases hj : (j.1 : ℝ) = t
    · rw [hj]; simp only [gMinus, gPlus, hj, ↓reduceIte]
      exact ⟨tendsto_reflGreen_snd_left T m t, tendsto_reflGreen_snd_right T m t⟩
    · simp only [gMinus, gPlus, hj, ↓reduceIte]
      have hc := (continuousAt_reflGreen_snd_of_ne (T := T) (m := m) (Ne.symm hj)).tendsto
      exact ⟨hc.mono_left nhdsWithin_le_nhds, hc.mono_left nhdsWithin_le_nhds⟩
  refine ⟨_, _, ((tendsto_reflGreen_snd_left T m t).sub
      (tendsto_reflPieceGreen_tail_snd (g := gMinus) fun j ↦ (hj_lim j).1)).congr fun s ↦
        (reflPieceGreen_eq_sub_tail hT m M t s).symm,
    ((tendsto_reflGreen_snd_right T m t).sub (tendsto_reflPieceGreen_tail_snd (g := gPlus)
      fun j ↦ (hj_lim j).2)).congr fun s ↦ (reflPieceGreen_eq_sub_tail hT m M t s).symm, ?_⟩
  change (reflGreenLower T m t t - reflPieceTail T m M gMinus t) -
      (reflGreenUpper T m t t - reflPieceTail T m M gPlus t) =
    1 - reflPieceTail T m M (fun j ↦ gMinus j - gPlus j) t
  have hsub : reflPieceTail T m M gMinus t - reflPieceTail T m M gPlus t =
      reflPieceTail T m M (fun j ↦ gMinus j - gPlus j) t := by
    simp only [reflPieceTail, ← mul_sub, ← Finset.sum_sub_distrib, ← sub_mul]
  linear_combination reflGreenLower_sub_reflGreenUpper_diag hsin t - hsub

/-- Lateral-limit jump at a breakpoint `t = j₀ ∈ D`:
`\overline{H}_{m, M}(j₀, j₀^-) - \overline{H}_{m, M}(j₀, j₀^+) =
1 - M ∑_i (A⁻¹)_{i, j₀} ∫_{pieceInterval T i} \overline{G}_m(j₀, r) dr`. -/
theorem tendsto_reflPieceGreen_snd_jump_at_break {T m M : ℝ} (hT : 0 ≤ T)
    (hsin : Real.sin (m * T) ≠ 0) (j₀ : PieceIndex T) :
    ∃ Lminus Lplus : ℝ, Tendsto (reflPieceGreen T m M j₀.1) (𝓝[<] j₀.1) (𝓝 Lminus) ∧
      Tendsto (reflPieceGreen T m M j₀.1) (𝓝[>] j₀.1) (𝓝 Lplus) ∧
      Lminus - Lplus = 1 - M * ∑ i : PieceIndex T,
        (pieceMatrix T M (reflGreen T m))⁻¹ i j₀ *
          ∫ r in pieceInterval T i.1, reflGreen T m j₀.1 r := by
  obtain ⟨Lminus, Lplus, hL, hR, hjump⟩ :=
    tendsto_reflPieceGreen_snd_jump_general (M := M) (t := j₀.1) hT hsin
  refine ⟨Lminus, Lplus, hL, hR, ?_⟩; rw [hjump]; congr 2
  rw [Finset.sum_eq_single j₀ (fun j _ hne ↦ by
    simp [show (j.1 : ℝ) ≠ j₀.1 from fun h ↦ hne (Subtype.ext (Int.cast_inj.mp h))])
    (fun h ↦ absurd (Finset.mem_univ j₀) h)]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [reflGreenLower_sub_reflGreenUpper_diag hsin j₀.1]

/-- Periodicity of `\overline{H}_{m, M}` in `t`:
`\overline{H}_{m, M}(T, s) = \overline{H}_{m, M}(-T, s)` for `s ∈ (-T, T)`. -/
theorem reflPieceGreen_period_fst {T m M s : ℝ} (hT : 0 ≤ T) (hs : s ∈ Ioo (-T) T) :
    reflPieceGreen T m M T s = reflPieceGreen T m M (-T) s := by
  rw [reflPieceGreen_eq_sum_pieceInterval hT, reflPieceGreen_eq_sum_pieceInterval hT,
    reflGreen_period_fst hs]
  congr 2; refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1; refine setIntegral_congr_ae (measurableSet_pieceInterval T i.1) ?_
  filter_upwards [ae_ne_const (-T), ae_ne_const T] with r hr1 hr2 hr
  have hm := pieceInterval_subset_Icc T i.1 hr
  exact reflGreen_period_fst ⟨hm.1.lt_of_ne' hr1, hm.2.lt_of_ne hr2⟩

private lemma volume_pieceInterval_eq_zero_of_not_Ioo {T : ℝ} {k : PieceIndex T}
    (hk : (k.1 : ℝ) ∉ Ioo (-T) T) : volume (pieceInterval T k.1) = 0 := by
  have hcc := pieceIndex_coe_mem_Icc k
  let k0 : ℤ := k.1; change volume (pieceInterval T k0) = 0
  rcases eq_or_lt_of_le hcc.1 with hleft | hlt1
  · have hkn : k0 ≤ 0 := by exact_mod_cast (by linarith [hcc.2] : (k0 : ℝ) ≤ 0)
    let N : ℕ := (-k0).toNat; have hkN : k0 = -(N : ℤ) := by omega
    have hcast : (k0 : ℝ) = -(N : ℝ) := by exact_mod_cast hkN
    rw [show T = (N : ℝ) by linarith, hkN]; exact volume_pieceInterval_neg_natCast N
  · have hright : (k0 : ℝ) = T := le_antisymm hcc.2 (not_lt.mp fun hlt2 ↦ hk ⟨hlt1, hlt2⟩)
    have hkp : 0 ≤ k0 := by exact_mod_cast (by linarith [hcc.1, hcc.2] : (0 : ℝ) ≤ k0)
    let N : ℕ := k0.toNat; have hkN : k0 = (N : ℤ) := by omega
    have hcast : (k0 : ℝ) = (N : ℝ) := by exact_mod_cast hkN
    rw [show T = (N : ℝ) by linarith, hkN]; exact volume_pieceInterval_natCast N

/-- Periodicity of `\overline{H}_{m, M}` in `s`:
`\overline{H}_{m, M}(t, T) = \overline{H}_{m, M}(t, -T)` for `t ∈ (-T, T)`. -/
theorem reflPieceGreen_period_snd {T m M t : ℝ} (hT : 0 < T)
    (hdet : IsUnit (pieceMatrix T M (reflGreen T m)).det) (ht : t ∈ Ioo (-T) T) :
    reflPieceGreen T m M t T = reflPieceGreen T m M t (-T) := by
  rw [reflPieceGreen_eq_sum_pieceInterval hT.le, reflPieceGreen_eq_sum_pieceInterval hT.le,
    reflGreen_period_snd ht]
  congr 2; refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hj_oo : (j.1 : ℝ) ∈ Ioo (-T) T
  · exact Finset.sum_congr rfl fun _ _ ↦ by rw [reflGreen_period_snd hj_oo]
  · have hvol := volume_pieceInterval_eq_zero_of_not_Ioo hj_oo
    have hcol : ∀ k, pieceMatrix T M (reflGreen T m) k j = if k = j then 1 else 0 := fun k ↦ by
      rw [pieceMatrix_apply, setIntegral_measure_zero _ hvol, mul_zero, add_zero]
    have hinv_col : ∀ i, (pieceMatrix T M (reflGreen T m))⁻¹ i j = if i = j then 1 else 0 :=
      fun i ↦ by
        have hmul : ((pieceMatrix T M (reflGreen T m))⁻¹ * pieceMatrix T M (reflGreen T m)) i j =
            if i = j then 1 else 0 := by rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_apply]
        rwa [Matrix.mul_apply, Finset.sum_eq_single j (fun k _ hk ↦ by rw [hcol k]; simp [hk])
          (fun h ↦ absurd (Finset.mem_univ j) h), hcol j, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
          mul_one] at hmul
    have hsum0 : ∀ s : ℝ, ∑ i : PieceIndex T, reflGreen T m j.1 s *
        (pieceMatrix T M (reflGreen T m))⁻¹ i j * ∫ r in pieceInterval T i.1, reflGreen T m t r =
        0 := fun s ↦ Finset.sum_eq_zero fun i _ ↦ by
      rw [hinv_col i]; split_ifs with hij
      · subst hij; rw [setIntegral_measure_zero _ hvol, mul_zero]
      · simp
    rw [hsum0 T, hsum0 (-T)]

/-! ### Lemma 5.9, Corollary 5.10, Proposition 5.11, Lemma 5.13, and Corollary 5.14 -/

private lemma integral_pieceInterval_neg_param (T m t : ℝ) (k : ℤ) :
    ∫ s in pieceInterval T (-k), reflGreen T (-m) (-t) s =
      -∫ s in pieceInterval T k, reflGreen T m t s := by
  have h := (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
    (MeasurableEquiv.neg ℝ).measurableEmbedding (fun u ↦ reflGreen T (-m) (-t) (-u))
    (pieceInterval T k)
  change ∫ s in (fun s : ℝ ↦ -s) ⁻¹' pieceInterval T k, reflGreen T (-m) (-t) (-(-s)) =
    ∫ u in pieceInterval T k, reflGreen T (-m) (-t) (-u) at h
  simp only [neg_neg, pieceInterval_neg T k] at h; rw [h, ← integral_neg]
  refine setIntegral_congr_ae (measurableSet_pieceInterval T k) ?_
  filter_upwards [ae_ne_const t] with u hu _
  exact neg_eq_iff_eq_neg.mp (reflGreen_neg_param (T := T) (m := m) hu).symm

/-- Matrix entry centrosymmetry under parameter negation:
`A(m, M)_{i, j} = A(-m, -M)_{-i, -j}`. -/
theorem pieceMatrix_neg_param (T m M : ℝ) (i j : PieceIndex T) :
    pieceMatrix T M (reflGreen T m) i j =
      pieceMatrix T (-M) (reflGreen T (-m)) (pieceIndexNeg T i) (pieceIndexNeg T j) := by
  simp only [pieceMatrix_apply, pieceIndexNeg_apply_val, Int.cast_neg]
  rw [integral_pieceInterval_neg_param]; by_cases hij : i = j <;> simp [hij]

/-- Determinant invariance under parameter negation: `\det A(m, M) = \det A(-m, -M)`. -/
theorem det_pieceMatrix_neg_param (T m M : ℝ) :
    (pieceMatrix T M (reflGreen T m)).det = (pieceMatrix T (-M) (reflGreen T (-m))).det := by
  rw [show pieceMatrix T M (reflGreen T m) = (pieceMatrix T (-M) (reflGreen T (-m))).submatrix
    (pieceIndexNeg T) (pieceIndexNeg T) from by ext i j; exact pieceMatrix_neg_param T m M i j]
  exact Matrix.det_submatrix_equiv_self (pieceIndexNeg T) _

/-- Inverse matrix centrosymmetry under parameter negation:
`(A(m, M)⁻¹)_{i, j} = (A(-m, -M)⁻¹)_{-i, -j}`. -/
theorem inv_pieceMatrix_neg_param (T m M : ℝ) (i j : PieceIndex T) :
    (pieceMatrix T M (reflGreen T m))⁻¹ i j =
      (pieceMatrix T (-M) (reflGreen T (-m)))⁻¹ (pieceIndexNeg T i) (pieceIndexNeg T j) := by
  have hre : pieceMatrix T M (reflGreen T m) = Matrix.reindex (pieceIndexNeg T) (pieceIndexNeg T)
      (pieceMatrix T (-M) (reflGreen T (-m))) := by
    ext a b; simp only [Matrix.reindex_apply, Matrix.submatrix_apply, pieceIndexNeg_symm]
    exact pieceMatrix_neg_param T m M a b
  rw [hre, Matrix.inv_reindex]; simp

/-- Antisymmetry of `\overline{H}_{m, M}` under simultaneous coordinate and parameter negation,
off `s = t` and `s ∈ D`. -/
theorem reflPieceGreen_neg_param_of_ne {T m M t s : ℝ} (hT : 0 ≤ T)
    (hne : s ≠ t) (hsD : s ∉ reflBreakSet T) :
    reflPieceGreen T m M t s = -reflPieceGreen T (-m) (-M) (-t) (-s) := by
  rw [reflPieceGreen_eq_sub_tail hT, reflPieceGreen_eq_sub_tail hT]
  have htail : reflPieceTail T (-m) (-M) (fun j ↦ reflGreen T (-m) j.1 (-s)) (-t) =
      -reflPieceTail T m M (fun j ↦ reflGreen T m j.1 s) t := by
    simp only [reflPieceTail, neg_mul, neg_inj]; congr 1
    rw [← Equiv.sum_comp (pieceIndexNeg T)]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Equiv.sum_comp (pieceIndexNeg T)]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hG : reflGreen T (-m) (pieceIndexNeg T j).1 (-s) = -reflGreen T m j.1 s := by
      simp only [pieceIndexNeg_apply_val, Int.cast_neg]
      exact neg_eq_iff_eq_neg.mp (reflGreen_neg_param (fun h ↦ hsD ⟨j, h⟩)).symm
    have hI : ∫ r in pieceInterval T (pieceIndexNeg T i).1, reflGreen T (-m) (-t) r =
        -∫ r in pieceInterval T i.1, reflGreen T m t r := by
      simp only [pieceIndexNeg_apply_val]; exact integral_pieceInterval_neg_param T m t i.1
    rw [hG, hI, ← inv_pieceMatrix_neg_param T m M i j]; ring
  rw [reflGreen_neg_param hne, htail]; ring

/-- Antisymmetry of `\overline{H}_{m, M}` under simultaneous coordinate and parameter negation,
off `D_t`. -/
theorem reflPieceGreen_neg_param {T m M t s : ℝ} (hT : 0 ≤ T)
    (hsD : s ∉ reflBreakSetAt T t) :
    reflPieceGreen T m M t s = -reflPieceGreen T (-m) (-M) (-t) (-s) :=
  reflPieceGreen_neg_param_of_ne hT (fun h ↦ hsD (mem_reflBreakSetAt.mpr (Or.inr (Or.inl h))))
    (fun h ↦ hsD (mem_reflBreakSetAt.mpr (Or.inl h)))

private lemma pos_iff_neg_of_neg_symm {T : ℝ} {R : ℝ → ℝ → Prop} {f g : ℝ → ℝ → ℝ}
    (hR : ∀ t s, R t s → R (-t) (-s)) (hsym : ∀ t s, R t s → f t s = -g (-t) (-s)) :
    (∀ t ∈ Icc (-T) T, ∀ s ∈ Icc (-T) T, R t s → 0 < f t s) ↔
      (∀ t ∈ Icc (-T) T, ∀ s ∈ Icc (-T) T, R t s → g t s < 0) :=
  ⟨fun H t ht s hs hr ↦ by
    have h1 := H (-t) (neg_mem_Icc ht) (-s) (neg_mem_Icc hs) (hR t s hr)
    rw [hsym (-t) (-s) (hR t s hr), neg_neg, neg_neg] at h1; linarith,
   fun H t ht s hs hr ↦ by
    have h1 := H (-t) (neg_mem_Icc ht) (-s) (neg_mem_Icc hs) (hR t s hr)
    rw [hsym t s hr]; linarith⟩

/-- Constant-sign duality off `s = t` and `s ∈ D`: `\overline{H}_{m, M}` is strictly positive iff
`\overline{H}_{-m, -M}` is strictly negative. -/
theorem reflPieceGreen_pos_iff_neg_param_neg_of_ne {T : ℝ} (hT : 0 ≤ T) (m M : ℝ) :
    (∀ t ∈ Icc (-T) T, ∀ s ∈ Icc (-T) T, s ≠ t → s ∉ reflBreakSet T →
      0 < reflPieceGreen T m M t s) ↔
    (∀ t ∈ Icc (-T) T, ∀ s ∈ Icc (-T) T, s ≠ t → s ∉ reflBreakSet T →
      reflPieceGreen T (-m) (-M) t s < 0) := by
  simpa only [and_imp] using pos_iff_neg_of_neg_symm (T := T)
    (R := fun t s ↦ s ≠ t ∧ s ∉ reflBreakSet T) (f := reflPieceGreen T m M)
    (g := reflPieceGreen T (-m) (-M))
    (fun _ _ ⟨h1, h2⟩ ↦ ⟨fun heq ↦ h1 (neg_inj.mp heq), neg_mem_reflBreakSet.not.mpr h2⟩)
    (fun _ _ ⟨h1, h2⟩ ↦ reflPieceGreen_neg_param_of_ne hT h1 h2)

/-- Constant-sign duality off `D_t`: `\overline{H}_{m, M}` is strictly positive on
`[-T, T] × [-T, T]` away from `D_t` iff `\overline{H}_{-m, -M}` is strictly negative away from
`D_t`. -/
theorem reflPieceGreen_pos_iff_neg_param_neg {T : ℝ} (hT : 0 ≤ T) (m M : ℝ) :
    (∀ t ∈ Icc (-T) T, ∀ s ∈ Icc (-T) T, s ∉ reflBreakSetAt T t →
      0 < reflPieceGreen T m M t s) ↔
    (∀ t ∈ Icc (-T) T, ∀ s ∈ Icc (-T) T, s ∉ reflBreakSetAt T t →
      reflPieceGreen T (-m) (-M) t s < 0) :=
  pos_iff_neg_of_neg_symm (T := T) (R := fun t s ↦ s ∉ reflBreakSetAt T t)
    (f := reflPieceGreen T m M) (g := reflPieceGreen T (-m) (-M))
    (fun _ _ h ↦ neg_mem_reflBreakSetAt.not.mpr h) (fun _ _ h ↦ reflPieceGreen_neg_param hT h)

/-- Singular diagonal line: if `m = -M`, then `\det A(m, M) = 0`. -/
theorem det_pieceMatrix_eq_zero_of_neg {T m M : ℝ} (hT : 0 < T)
    (hm : ∀ k : ℤ, m ≠ k * Real.pi / T) (hmM : m = -M) :
    (pieceMatrix T M (reflGreen T m)).det = 0 := by
  by_contra hdet_ne
  have hc : ∀ c : ℝ, (-m * c - M * c = 0) → IsReflPiecewiseSolution T m M 0 (fun _ ↦ c) :=
    fun c hc ↦ ⟨(LipschitzWith.const c).lipschitzOnWith.absolutelyContinuousOnInterval,
      Eventually.of_forall fun t ↦ (hasDerivAt_const t c).congr_deriv (by simp; linarith [hc]),
      rfl⟩
  have heq := (eqOn_of_isReflPiecewiseSolution hT hm (isUnit_iff_ne_zero.mpr hdet_ne)
    integrableOn_zero (hc 1 (by linarith [hmM])) (hc 0 (by ring)))
    (show (0 : ℝ) ∈ Icc (-T) T from ⟨by linarith, by linarith⟩)
  norm_num at heq

private lemma integral_reflPieceGreen_zero_of_det {T m M : ℝ} (hT : 0 < T)
    (hm : ∀ k : ℤ, m ≠ k * Real.pi / T) (hdet : IsUnit (pieceMatrix T M (reflGreen T m)).det) :
    m + M ≠ 0 ∧ (∀ᵐ s ∂volume.restrict (Icc (-T) T), s ∉ reflBreakSetAt T 0) ∧
      ∫ s in Icc (-T) T, reflPieceGreen T m M 0 s = 1 / (m + M) := by
  have hmM : m + M ≠ 0 := fun h ↦ hdet.ne_zero (det_pieceMatrix_eq_zero_of_neg hT hm (by linarith))
  refine ⟨hmM, ae_restrict_of_ae (mem_ae_iff.mpr ?_), ?_⟩
  · rw [Set.compl_ofPred]; simp_rw [not_not]; exact (finite_reflBreakSetAt T 0).measure_zero volume
  · simpa only [Icc_integral_eq hT.le] using
      integral_reflPieceGreen_eq_inv hT hm hdet hmM (t := 0) ⟨by linarith, by linarith⟩

/-- Necessary condition for nonnegativity: `\overline{H}_{m, M} ≥ 0` off `D_t` implies
`m + M > 0`. -/
theorem add_pos_of_reflPieceGreen_nonneg {T m M : ℝ} (hT : 0 < T)
    (hm : ∀ k : ℤ, m ≠ k * Real.pi / T) (hdet : IsUnit (pieceMatrix T M (reflGreen T m)).det)
    (hnonneg : ∀ t ∈ Icc (-T) T, ∀ s ∈ Icc (-T) T, s ∉ reflBreakSetAt T t →
      0 ≤ reflPieceGreen T m M t s) : 0 < m + M := by
  obtain ⟨hmM, hae, hint⟩ := integral_reflPieceGreen_zero_of_det hT hm hdet
  have hge : 0 ≤ 1 / (m + M) := hint ▸ integral_nonneg_of_ae (by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hae] with s hs hsD
    exact hnonneg 0 ⟨by linarith, by linarith⟩ s hs hsD)
  exact one_div_pos.mp (lt_of_le_of_ne hge (Ne.symm (one_div_ne_zero hmM)))

/-- Necessary condition for strict positivity: `\overline{H}_{m, M} > 0` off `D_t` implies
`m + M > 0`. -/
theorem add_pos_of_reflPieceGreen_pos {T m M : ℝ} (hT : 0 < T)
    (hm : ∀ k : ℤ, m ≠ k * Real.pi / T) (hdet : IsUnit (pieceMatrix T M (reflGreen T m)).det)
    (hpos : ∀ t ∈ Icc (-T) T, ∀ s ∈ Icc (-T) T, s ∉ reflBreakSetAt T t →
      0 < reflPieceGreen T m M t s) : 0 < m + M :=
  add_pos_of_reflPieceGreen_nonneg hT hm hdet fun t ht s hs hsD ↦ (hpos t ht s hs hsD).le

/-- Necessary condition for nonpositivity: `\overline{H}_{m, M} ≤ 0` off `D_t` implies
`m + M < 0`. -/
theorem add_neg_of_reflPieceGreen_nonpos {T m M : ℝ} (hT : 0 < T)
    (hm : ∀ k : ℤ, m ≠ k * Real.pi / T) (hdet : IsUnit (pieceMatrix T M (reflGreen T m)).det)
    (hnonpos : ∀ t ∈ Icc (-T) T, ∀ s ∈ Icc (-T) T, s ∉ reflBreakSetAt T t →
      reflPieceGreen T m M t s ≤ 0) : m + M < 0 := by
  obtain ⟨hmM, hae, hint⟩ := integral_reflPieceGreen_zero_of_det hT hm hdet
  have hle : 1 / (m + M) ≤ 0 := hint ▸ integral_nonpos_of_ae (by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hae] with s hs hsD
    exact hnonpos 0 ⟨by linarith, by linarith⟩ s hs hsD)
  exact one_div_neg.mp (lt_of_le_of_ne hle (one_div_ne_zero hmM))

/-- Necessary condition for strict negativity: `\overline{H}_{m, M} < 0` off `D_t` implies
`m + M < 0`. -/
theorem add_neg_of_reflPieceGreen_neg {T m M : ℝ} (hT : 0 < T)
    (hm : ∀ k : ℤ, m ≠ k * Real.pi / T) (hdet : IsUnit (pieceMatrix T M (reflGreen T m)).det)
    (hneg : ∀ t ∈ Icc (-T) T, ∀ s ∈ Icc (-T) T, s ∉ reflBreakSetAt T t →
      reflPieceGreen T m M t s < 0) : m + M < 0 :=
  add_neg_of_reflPieceGreen_nonpos hT hm hdet fun t ht s hs hsD ↦ (hneg t ht s hs hsD).le

end

end Papers.arxiv_2501_11652
