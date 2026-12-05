module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wuxia Chen, Sean Moushegian, Vahid Tarokh,
   Taposh Banerjee, "Score-Based Quickest Change Detection and Fault Identification for
   Multi-Stream Signals", arXiv:2511.03967 (v1), https://arxiv.org/abs/2511.03967. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Disjoint `C²` Bump Series for Erratum 6 Counterexample (`arXiv:2511.03967v1`)

This module constructs a compactly supported `C²` polynomial bump kernel `bumpKernel`, a family of
exponentially separated spikes `bumpTerm k` at `spikeCenter k = 10 * 16 ^ k` with half-widths
`spikeRadius k = (spikeCenter k ^ 4)⁻¹` and amplitudes `spikeAmp k = (spikeCenter k ^ 2)⁻¹`, the
`C²` series `bumpSum`, and its `C³` bounded antiderivative `bumpAntideriv` used to disprove the
erroneous assertion `ω_i < ∞` (`main.tex:1520`) in `ErrataOvershootCounterexample.lean`.
-/

public section

open Filter Function MeasureTheory Real Set Topology

namespace Papers.arxiv_2511_03967

/-! ### C² Polynomial Bump Kernel -/

section BumpKernel

/-- Compactly supported `C²` polynomial bump kernel `(1 - u²)³` on `(-1, 1)` and `0` outside. -/
noncomputable def bumpKernel (u : ℝ) : ℝ :=
  if |u| < 1 then (1 - u ^ 2) ^ 3 else 0

/-- Definitional formula for `bumpKernel`. -/
theorem bumpKernel_def :
    bumpKernel = fun u : ℝ ↦ if |u| < 1 then (1 - u ^ 2) ^ 3 else 0 := by rfl

/-- Pointwise evaluation of `bumpKernel`. -/
@[simp] theorem bumpKernel_apply (u : ℝ) :
    bumpKernel u = if |u| < 1 then (1 - u ^ 2) ^ 3 else 0 := by rfl

/-- Exact derivative `-6 * u * (1 - u²)²` of `bumpKernel` on `(-1, 1)` and `0` outside. -/
noncomputable def bumpKernelDeriv (u : ℝ) : ℝ :=
  if |u| < 1 then -6 * u * (1 - u ^ 2) ^ 2 else 0

/-- Definitional formula for `bumpKernelDeriv`. -/
theorem bumpKernelDeriv_def :
    bumpKernelDeriv = fun u : ℝ ↦ if |u| < 1 then -6 * u * (1 - u ^ 2) ^ 2 else 0 := by rfl

/-- Pointwise evaluation of `bumpKernelDeriv`. -/
@[simp] theorem bumpKernelDeriv_apply (u : ℝ) :
    bumpKernelDeriv u = if |u| < 1 then -6 * u * (1 - u ^ 2) ^ 2 else 0 := by rfl

private noncomputable def bumpKernelDeriv2 (u : ℝ) : ℝ :=
  if |u| < 1 then 6 * (1 - u ^ 2) * (5 * u ^ 2 - 1) else 0

/-- Nonnegativity of `bumpKernel`. -/
theorem bumpKernel_nonneg (u : ℝ) : 0 ≤ bumpKernel u := by
  rw [bumpKernel_apply]
  split_ifs with hu
  · have h1 : u ^ 2 < 1 := by
      have hlt := abs_lt.mp hu
      nlinarith [hlt.1, hlt.2]
    exact pow_nonneg (by linarith) 3
  · exact le_rfl

/-- Uniform upper bound `bumpKernel u ≤ 1`. -/
theorem bumpKernel_le_one (u : ℝ) : bumpKernel u ≤ 1 := by
  rw [bumpKernel_apply]
  split_ifs with hu
  · have h1 : 1 - u ^ 2 ≤ 1 := by nlinarith [sq_nonneg u]
    have hlt := abs_lt.mp hu
    have h0 : 0 ≤ 1 - u ^ 2 := by nlinarith [hlt.1, hlt.2]
    exact pow_le_one₀ h0 h1
  · exact zero_le_one

private lemma bumpKernel_eq_zero_of_one_le {u : ℝ} (hu : 1 ≤ |u|) : bumpKernel u = 0 := by
  rw [bumpKernel_apply]; exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hu)

private lemma bumpKernelDeriv_eq_zero_of_one_le {u : ℝ} (hu : 1 ≤ |u|) :
    bumpKernelDeriv u = 0 := by
  rw [bumpKernelDeriv_apply]; exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hu)

private lemma bumpKernelDeriv2_eq_zero_of_one_le {u : ℝ} (hu : 1 ≤ |u|) :
    bumpKernelDeriv2 u = 0 := by
  dsimp [bumpKernelDeriv2]; exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hu)

private lemma abs_bumpKernelDeriv_le (u : ℝ) : |bumpKernelDeriv u| ≤ 7 / 4 := by
  rw [bumpKernelDeriv_apply]
  split_ifs with hu
  · have hs0 : 0 ≤ u ^ 2 := sq_nonneg u
    have hlt := abs_lt.mp hu
    have hs1 : u ^ 2 < 1 := by nlinarith [hlt.1, hlt.2]
    let s : ℝ := u ^ 2
    have hpoly : 0 ≤ 325 * (s - 113 / 130) ^ 2 + 543 / 52 + 125 * s ^ 2 * (1 - s) := by
      have h1 : 0 ≤ 325 * (s - 113 / 130) ^ 2 := by positivity
      have h2 : 0 ≤ 125 * s ^ 2 * (1 - s) := mul_nonneg (by positivity) (by linarith)
      linarith
    have hid : 256 - 3125 * s * (1 - s) ^ 4 =
        (5 * s - 1) ^ 2 *
          (325 * (s - 113 / 130) ^ 2 + 543 / 52 + 125 * s ^ 2 * (1 - s)) := by
      ring
    have hbound : 3125 * s * (1 - s) ^ 4 ≤ 256 := by
      nlinarith [sq_nonneg (5 * s - 1)]
    have hsq_le : (-6 * u * (1 - u ^ 2) ^ 2) ^ 2 ≤ (7 / 4 : ℝ) ^ 2 := by
      have hrew : (-6 * u * (1 - u ^ 2) ^ 2) ^ 2 = 36 * s * (1 - s) ^ 4 := by
        dsimp [s]; ring
      rw [hrew]; linarith
    exact abs_le.mpr (abs_le_of_sq_le_sq' hsq_le (by norm_num))
  · norm_num

/-- Lower bound `bumpKernelDeriv u ≥ 192 / 125` on `[-11/25, -2/5]`. -/
theorem bumpKernelDeriv_ge_of_mem {u : ℝ} (hu1 : -(11 / 25 : ℝ) ≤ u)
    (hu2 : u ≤ -(2 / 5 : ℝ)) : (192 / 125 : ℝ) ≤ bumpKernelDeriv u := by
  have habs : |u| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
  rw [bumpKernelDeriv_apply, ite_eq_left_iff.mpr fun h ↦ absurd habs h]
  have hsq : u ^ 2 ≤ 121 / 625 := by nlinarith
  have h1u : 4 / 5 ≤ 1 - u ^ 2 := by linarith
  have hneg : 2 / 5 ≤ -u := by linarith
  have hsq2 : (16 / 25 : ℝ) ≤ (1 - u ^ 2) ^ 2 := by nlinarith
  have hrew : -6 * u * (1 - u ^ 2) ^ 2 = 6 * (-u) * (1 - u ^ 2) ^ 2 := by ring
  rw [hrew]
  nlinarith

private lemma hasDerivAt_bumpKernel (u : ℝ) : HasDerivAt bumpKernel (bumpKernelDeriv u) u := by
  rcases lt_trichotomy |u| 1 with hu | hu | hu
  · have hmem : Set.Ioo (-1 : ℝ) 1 ∈ 𝓝 u := Ioo_mem_nhds (abs_lt.mp hu).1 (abs_lt.mp hu).2
    have heq : bumpKernel =ᶠ[𝓝 u] fun v : ℝ ↦ (1 - v ^ 2) ^ 3 := by
      refine Filter.eventually_of_mem hmem fun v hv ↦ ?_
      rw [bumpKernel_apply]; exact ite_eq_left_iff.mpr fun h ↦ absurd (abs_lt.mpr hv) h
    have hpoly : HasDerivAt (fun v : ℝ ↦ (1 - v ^ 2) ^ 3) (-6 * u * (1 - u ^ 2) ^ 2) u := by
      have hsub : HasDerivAt (fun v : ℝ ↦ 1 - v ^ 2) (0 - 2 * u) u :=
        (hasDerivAt_const u 1).sub (by simpa using hasDerivAt_pow 2 u)
      convert hsub.pow 3 using 1; ring
    rw [bumpKernelDeriv_apply, ite_eq_left_iff.mpr fun h ↦ absurd hu h]
    exact hpoly.congr_of_eventuallyEq heq
  · have hu_eq : u = 1 ∨ u = -1 := (abs_eq zero_le_one).mp hu
    rw [hasDerivAt_iff_tendsto_slope_zero, bumpKernelDeriv_eq_zero_of_one_le hu.ge]
    refine squeeze_zero_norm' (a := fun t : ℝ ↦ 27 * ‖t‖) (Filter.eventually_of_mem
      (nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 zero_lt_one)) fun t ht ↦ ?_) ?_
    · have ht1 : |t| < 1 := by simpa [Real.dist_eq] using ht
      rw [bumpKernel_eq_zero_of_one_le hu.ge, sub_zero]
      by_cases ht0 : t = 0
      · subst ht0; simp
      rw [bumpKernel_apply]
      split_ifs with hlt
      · rcases hu_eq with rfl | rfl
        · have hfac : (1 - (1 + t) ^ 2) ^ 3 = -(t ^ 3 * (2 + t) ^ 3) := by ring
          have h2t : |2 + t| ≤ 3 :=
            abs_le.mpr ⟨by linarith [abs_lt.mp ht1], by linarith [abs_lt.mp ht1]⟩
          rw [hfac, smul_eq_mul, norm_mul, norm_inv, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg,
            abs_mul, abs_pow, abs_pow,
            show |t|⁻¹ * (|t| ^ 3 * |2 + t| ^ 3) = |t| * (|t| * |2 + t| ^ 3) by
              field_simp [abs_ne_zero.mpr ht0]]
          have hpow3 : |2 + t| ^ 3 ≤ 27 :=
            (pow_le_pow_left₀ (abs_nonneg _) h2t 3).trans (by norm_num)
          have hle : |t| * |2 + t| ^ 3 ≤ 27 :=
            (mul_le_mul ht1.le hpow3 (by positivity) zero_le_one).trans (by norm_num)
          nlinarith [abs_nonneg t]
        · have hfac : (1 - (-1 + t) ^ 2) ^ 3 = t ^ 3 * (2 - t) ^ 3 := by ring
          have h2t : |2 - t| ≤ 3 :=
            abs_le.mpr ⟨by linarith [abs_lt.mp ht1], by linarith [abs_lt.mp ht1]⟩
          rw [hfac, smul_eq_mul, norm_mul, norm_inv, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_mul, abs_pow, abs_pow,
            show |t|⁻¹ * (|t| ^ 3 * |2 - t| ^ 3) = |t| * (|t| * |2 - t| ^ 3) by
              field_simp [abs_ne_zero.mpr ht0]]
          have hpow3 : |2 - t| ^ 3 ≤ 27 :=
            (pow_le_pow_left₀ (abs_nonneg _) h2t 3).trans (by norm_num)
          have hle : |t| * |2 - t| ^ 3 ≤ 27 :=
            (mul_le_mul ht1.le hpow3 (by positivity) zero_le_one).trans (by norm_num)
          nlinarith [abs_nonneg t]
      · simp
    · simpa using ((tendsto_const_nhds (x := (27 : ℝ))).mul
        ((continuous_norm : Continuous (norm : ℝ → ℝ)).tendsto 0)).mono_left nhdsWithin_le_nhds
  · have hmem : {v : ℝ | 1 < |v|} ∈ 𝓝 u :=
      (isOpen_lt continuous_const continuous_abs).mem_nhds hu
    have heq : bumpKernel =ᶠ[𝓝 u] fun _ ↦ (0 : ℝ) :=
      Filter.eventually_of_mem hmem fun v hv ↦ bumpKernel_eq_zero_of_one_le hv.le
    rw [bumpKernelDeriv_eq_zero_of_one_le hu.le]
    exact (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq heq

private lemma hasDerivAt_bumpKernelDeriv (u : ℝ) :
    HasDerivAt bumpKernelDeriv (bumpKernelDeriv2 u) u := by
  rcases lt_trichotomy |u| 1 with hu | hu | hu
  · have hmem : Set.Ioo (-1 : ℝ) 1 ∈ 𝓝 u := Ioo_mem_nhds (abs_lt.mp hu).1 (abs_lt.mp hu).2
    have heq : bumpKernelDeriv =ᶠ[𝓝 u] fun v : ℝ ↦ -6 * v * (1 - v ^ 2) ^ 2 := by
      refine Filter.eventually_of_mem hmem fun v hv ↦ ?_
      rw [bumpKernelDeriv_apply]; exact ite_eq_left_iff.mpr fun h ↦ absurd (abs_lt.mpr hv) h
    have hpoly : HasDerivAt (fun v : ℝ ↦ -6 * v * (1 - v ^ 2) ^ 2)
        (6 * (1 - u ^ 2) * (5 * u ^ 2 - 1)) u := by
      have h1 : HasDerivAt (fun v : ℝ ↦ -6 * v) (-6) u := by
        simpa using (hasDerivAt_id u).const_mul (-6)
      have hsub : HasDerivAt (fun v : ℝ ↦ 1 - v ^ 2) (0 - 2 * u) u :=
        (hasDerivAt_const u 1).sub (by simpa using hasDerivAt_pow 2 u)
      refine (h1.mul (hsub.pow 2)).congr_deriv ?_
      simp only [Pi.pow_apply]; ring
    dsimp [bumpKernelDeriv2]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hu h]
    exact hpoly.congr_of_eventuallyEq heq
  · have hu_eq : u = 1 ∨ u = -1 := (abs_eq zero_le_one).mp hu
    rw [hasDerivAt_iff_tendsto_slope_zero, bumpKernelDeriv2_eq_zero_of_one_le hu.ge]
    refine squeeze_zero_norm' (a := fun t : ℝ ↦ 54 * ‖t‖) (Filter.eventually_of_mem
      (nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 zero_lt_one)) fun t ht ↦ ?_) ?_
    · have ht1 : |t| < 1 := by simpa [Real.dist_eq] using ht
      rw [bumpKernelDeriv_eq_zero_of_one_le hu.ge, sub_zero]
      by_cases ht0 : t = 0
      · subst ht0; simp
      rw [bumpKernelDeriv_apply]
      split_ifs with hlt
      · rcases hu_eq with rfl | rfl
        · have hfac : -6 * (1 + t) * (1 - (1 + t) ^ 2) ^ 2 =
              -6 * (1 + t) * (2 + t) ^ 2 * t ^ 2 := by ring
          have h1t : |1 + t| ≤ 1 := hlt.le
          have h2t : |2 + t| ≤ 3 :=
            abs_le.mpr ⟨by linarith [abs_lt.mp ht1], by linarith [abs_lt.mp ht1]⟩
          rw [hfac, smul_eq_mul, norm_mul, norm_inv, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
            abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 6), abs_pow, abs_pow,
            show |t|⁻¹ * (6 * |1 + t| * |2 + t| ^ 2 * |t| ^ 2) =
              6 * |1 + t| * |2 + t| ^ 2 * |t| by field_simp [abs_ne_zero.mpr ht0]]
          have hpow2 : |2 + t| ^ 2 ≤ 9 := by nlinarith [abs_nonneg (2 + t)]
          have h54 : 6 * |1 + t| * |2 + t| ^ 2 ≤ 54 := by nlinarith [abs_nonneg (1 + t)]
          nlinarith [abs_nonneg t]
        · have hfac : -6 * (-1 + t) * (1 - (-1 + t) ^ 2) ^ 2 =
              -6 * (-1 + t) * (2 - t) ^ 2 * t ^ 2 := by ring
          have h1t : |-1 + t| ≤ 1 := hlt.le
          have h2t : |2 - t| ≤ 3 :=
            abs_le.mpr ⟨by linarith [abs_lt.mp ht1], by linarith [abs_lt.mp ht1]⟩
          rw [hfac, smul_eq_mul, norm_mul, norm_inv, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
            abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 6), abs_pow, abs_pow,
            show |t|⁻¹ * (6 * |-1 + t| * |2 - t| ^ 2 * |t| ^ 2) =
              6 * |-1 + t| * |2 - t| ^ 2 * |t| by field_simp [abs_ne_zero.mpr ht0]]
          have hpow2 : |2 - t| ^ 2 ≤ 9 := by nlinarith [abs_nonneg (2 - t)]
          have h54 : 6 * |-1 + t| * |2 - t| ^ 2 ≤ 54 := by nlinarith [abs_nonneg (-1 + t)]
          nlinarith [abs_nonneg t]
      · simp
    · simpa using ((tendsto_const_nhds (x := (54 : ℝ))).mul
        ((continuous_norm : Continuous (norm : ℝ → ℝ)).tendsto 0)).mono_left nhdsWithin_le_nhds
  · have hmem : {v : ℝ | 1 < |v|} ∈ 𝓝 u :=
      (isOpen_lt continuous_const continuous_abs).mem_nhds hu
    have heq : bumpKernelDeriv =ᶠ[𝓝 u] fun _ ↦ (0 : ℝ) :=
      Filter.eventually_of_mem hmem fun v hv ↦ bumpKernelDeriv_eq_zero_of_one_le hv.le
    rw [bumpKernelDeriv2_eq_zero_of_one_le hu.le]
    exact (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq heq

private lemma continuous_bumpKernelDeriv2 : Continuous bumpKernelDeriv2 := by
  let f : ℝ → ℝ := fun u ↦ 6 * (1 - u ^ 2) * (5 * u ^ 2 - 1)
  have hf : Continuous f := by fun_prop
  have hset : {u : ℝ | |u| < 1} = Set.Ioo (-1 : ℝ) 1 := by ext u; simp [abs_lt]
  have hfr : ∀ a ∈ frontier {u : ℝ | |u| < 1}, f a = 0 := by
    intro a ha
    rw [hset, frontier_Ioo (by norm_num : (-1 : ℝ) < 1)] at ha
    rcases ha with rfl | rfl <;> norm_num [f]
  refine continuous_if' (fun a ha ↦ ?_) (fun a ha ↦ ?_) hf.continuousOn continuousOn_const
  · have hnot : ¬ |a| < 1 := by
      rw [hset, frontier_Ioo (by norm_num : (-1 : ℝ) < 1)] at ha
      rcases ha with rfl | rfl <;> norm_num
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
    exact (hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).trans_eq
      (congrArg 𝓝 (hfr a ha))
  · have hnot : ¬ |a| < 1 := by
      rw [hset, frontier_Ioo (by norm_num : (-1 : ℝ) < 1)] at ha
      rcases ha with rfl | rfl <;> norm_num
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
    exact tendsto_const_nhds

private lemma contDiff_bumpKernel : ContDiff ℝ 2 bumpKernel := by
  have hd1 : Differentiable ℝ bumpKernel := fun u ↦ (hasDerivAt_bumpKernel u).differentiableAt
  have hd2 : Differentiable ℝ bumpKernelDeriv :=
    fun u ↦ (hasDerivAt_bumpKernelDeriv u).differentiableAt
  have heq1 : deriv bumpKernel = bumpKernelDeriv :=
    funext fun u ↦ (hasDerivAt_bumpKernel u).deriv
  have heq2 : deriv bumpKernelDeriv = bumpKernelDeriv2 :=
    funext fun u ↦ (hasDerivAt_bumpKernelDeriv u).deriv
  have hcd1 : ContDiff ℝ 1 bumpKernelDeriv := by
    rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl, contDiff_succ_iff_deriv]
    refine ⟨hd2, fun h ↦ absurd h (by decide), ?_⟩
    rw [heq2, contDiff_zero]
    exact continuous_bumpKernelDeriv2
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨hd1, fun h ↦ absurd h (by decide), ?_⟩
  rwa [heq1]

end BumpKernel

/-! ### Disjoint Spike Series and Antiderivative -/

section BumpSeries

/-- Spike centers `x_k = 10 * 16 ^ k`. -/
noncomputable def spikeCenter (k : ℕ) : ℝ := 10 * (16 : ℝ) ^ k

/-- Definitional formula for `spikeCenter`. -/
theorem spikeCenter_def : spikeCenter = fun k : ℕ ↦ 10 * (16 : ℝ) ^ k := by rfl

/-- Pointwise evaluation of `spikeCenter`. -/
@[simp] theorem spikeCenter_apply (k : ℕ) : spikeCenter k = 10 * (16 : ℝ) ^ k := by rfl

/-- Spike half-widths `δ_k = x_k⁻⁴`. -/
noncomputable def spikeRadius (k : ℕ) : ℝ := (spikeCenter k ^ 4)⁻¹

/-- Definitional formula for `spikeRadius`. -/
theorem spikeRadius_def : spikeRadius = fun k : ℕ ↦ (spikeCenter k ^ 4)⁻¹ := by rfl

/-- Pointwise evaluation of `spikeRadius`. -/
@[simp] theorem spikeRadius_apply (k : ℕ) : spikeRadius k = (spikeCenter k ^ 4)⁻¹ := by rfl

/-- Spike amplitudes `a_k = x_k⁻²`. -/
noncomputable def spikeAmp (k : ℕ) : ℝ := (spikeCenter k ^ 2)⁻¹

/-- Definitional formula for `spikeAmp`. -/
theorem spikeAmp_def : spikeAmp = fun k : ℕ ↦ (spikeCenter k ^ 2)⁻¹ := by rfl

/-- Pointwise evaluation of `spikeAmp`. -/
@[simp] theorem spikeAmp_apply (k : ℕ) : spikeAmp k = (spikeCenter k ^ 2)⁻¹ := by rfl

/-- Individual `k`-th bump term `a_k * φ((t - x_k) / δ_k)`. -/
noncomputable def bumpTerm (k : ℕ) (t : ℝ) : ℝ :=
  spikeAmp k * bumpKernel ((t - spikeCenter k) / spikeRadius k)

/-- Definitional formula for `bumpTerm`. -/
theorem bumpTerm_def (k : ℕ) :
    bumpTerm k = fun t : ℝ ↦ spikeAmp k * bumpKernel ((t - spikeCenter k) / spikeRadius k) := by
  rfl

/-- Pointwise evaluation of `bumpTerm`. -/
@[simp] theorem bumpTerm_apply (k : ℕ) (t : ℝ) :
    bumpTerm k t = spikeAmp k * bumpKernel ((t - spikeCenter k) / spikeRadius k) := by rfl

/-- Derivative of the `k`-th bump term `x_k² * φ'((t - x_k) / δ_k)`. -/
noncomputable def bumpTermDeriv (k : ℕ) (t : ℝ) : ℝ :=
  spikeCenter k ^ 2 * bumpKernelDeriv ((t - spikeCenter k) / spikeRadius k)

/-- Definitional formula for `bumpTermDeriv`. -/
theorem bumpTermDeriv_def (k : ℕ) :
    bumpTermDeriv k = fun t : ℝ ↦
      spikeCenter k ^ 2 * bumpKernelDeriv ((t - spikeCenter k) / spikeRadius k) := by rfl

/-- Pointwise evaluation of `bumpTermDeriv`. -/
@[simp] theorem bumpTermDeriv_apply (k : ℕ) (t : ℝ) :
    bumpTermDeriv k t =
      spikeCenter k ^ 2 * bumpKernelDeriv ((t - spikeCenter k) / spikeRadius k) := by
  rfl

/-- Infinite sum `∑' k, bumpTerm k t` of disjoint polynomial spikes. -/
noncomputable def bumpSum (t : ℝ) : ℝ := ∑' k : ℕ, bumpTerm k t

/-- Definitional formula for `bumpSum`. -/
theorem bumpSum_def : bumpSum = fun t : ℝ ↦ ∑' k : ℕ, bumpTerm k t := by rfl

/-- Pointwise evaluation of `bumpSum`. -/
@[simp] theorem bumpSum_apply (t : ℝ) : bumpSum t = ∑' k : ℕ, bumpTerm k t := by rfl

/-- Derivative series `∑' k, bumpTermDeriv k t` of `bumpSum`. -/
noncomputable def bumpSumDeriv (t : ℝ) : ℝ := ∑' k : ℕ, bumpTermDeriv k t

/-- Definitional formula for `bumpSumDeriv`. -/
theorem bumpSumDeriv_def : bumpSumDeriv = fun t : ℝ ↦ ∑' k : ℕ, bumpTermDeriv k t := by rfl

/-- Pointwise evaluation of `bumpSumDeriv`. -/
@[simp] theorem bumpSumDeriv_apply (t : ℝ) : bumpSumDeriv t = ∑' k : ℕ, bumpTermDeriv k t := by
  rfl

/-- Antiderivative `∫ s in 0..t, bumpSum s` perturbing the log-density exponent. -/
noncomputable def bumpAntideriv (t : ℝ) : ℝ := ∫ s in (0 : ℝ)..t, bumpSum s

/-- Definitional formula for `bumpAntideriv`. -/
theorem bumpAntideriv_def : bumpAntideriv = fun t : ℝ ↦ ∫ s in (0 : ℝ)..t, bumpSum s := by rfl

/-- Pointwise evaluation of `bumpAntideriv`. -/
@[simp] theorem bumpAntideriv_apply (t : ℝ) :
    bumpAntideriv t = ∫ s in (0 : ℝ)..t, bumpSum s := by rfl

private noncomputable def bumpTermDeriv2 (k : ℕ) (t : ℝ) : ℝ :=
  spikeCenter k ^ 6 * bumpKernelDeriv2 ((t - spikeCenter k) / spikeRadius k)

private noncomputable def bumpSumDeriv2 (t : ℝ) : ℝ := ∑' k : ℕ, bumpTermDeriv2 k t

/-- Spike centers satisfy `10 ≤ spikeCenter k`. -/
theorem spikeCenter_ge_ten (k : ℕ) : 10 ≤ spikeCenter k := by
  rw [spikeCenter_apply]
  have hpow : (1 : ℝ) ≤ (16 : ℝ) ^ k := one_le_pow₀ (by norm_num)
  linarith

/-- Spike centers are strictly positive. -/
theorem spikeCenter_pos (k : ℕ) : 0 < spikeCenter k := by
  linarith [spikeCenter_ge_ten k]

/-- Spike radii are strictly positive. -/
theorem spikeRadius_pos (k : ℕ) : 0 < spikeRadius k := by
  rw [spikeRadius_apply]; exact inv_pos.mpr (pow_pos (spikeCenter_pos k) 4)

/-- Spike radii satisfy `spikeRadius k ≤ 1 / 10000`. -/
theorem spikeRadius_le (k : ℕ) : spikeRadius k ≤ 1 / 10000 := by
  rw [spikeRadius_apply, one_div]
  have h1 : (10000 : ℝ) ≤ spikeCenter k ^ 4 := by
    have h4 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 10) (spikeCenter_ge_ten k) 4
    norm_num at h4; exact h4
  exact (inv_le_inv₀ (pow_pos (spikeCenter_pos k) 4) (by norm_num)).mpr h1

/-- Spike amplitudes satisfy `spikeAmp k ≤ 1 / 100`. -/
theorem spikeAmp_le (k : ℕ) : spikeAmp k ≤ 1 / 100 := by
  rw [spikeAmp_apply, one_div]
  have h1 : (100 : ℝ) ≤ spikeCenter k ^ 2 := by
    have h2 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 10) (spikeCenter_ge_ten k) 2
    norm_num at h2; exact h2
  exact (inv_le_inv₀ (pow_pos (spikeCenter_pos k) 2) (by norm_num)).mpr h1

/-- Monotonicity of `spikeCenter` in `k`. -/
theorem spikeCenter_mono {j k : ℕ} (h : j ≤ k) : spikeCenter j ≤ spikeCenter k := by
  rw [spikeCenter_apply, spikeCenter_apply]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) h) (by norm_num)

/-- Exponential separation `16 * spikeCenter j ≤ spikeCenter k` for `j < k`. -/
theorem spikeCenter_le_of_lt {j k : ℕ} (h : j < k) :
    16 * spikeCenter j ≤ spikeCenter k := by
  rw [spikeCenter_apply, spikeCenter_apply]
  have hpow : (16 : ℝ) ^ (j + 1) ≤ (16 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) h
  rw [pow_succ'] at hpow
  linarith

/-- Distinct spike centers are separated by at least `150`. -/
theorem dist_spikeCenter_ge {j k : ℕ} (h : j ≠ k) :
    150 ≤ |spikeCenter j - spikeCenter k| := by
  rcases lt_or_gt_of_ne h with hlt | hgt
  · have h1 := spikeCenter_le_of_lt hlt
    have h2 := spikeCenter_ge_ten j
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    linarith
  · have h1 := spikeCenter_le_of_lt hgt
    have h2 := spikeCenter_ge_ten k
    rw [abs_of_nonneg (by linarith)]
    linarith

private lemma abs_div_spikeRadius_ge_one {k : ℕ} {t : ℝ}
    (ht : spikeRadius k ≤ |t - spikeCenter k|) :
    1 ≤ |(t - spikeCenter k) / spikeRadius k| := by
  rw [abs_div, abs_of_pos (spikeRadius_pos k)]
  exact (one_le_div (spikeRadius_pos k)).mpr ht

/-- Outside `[x_k - δ_k, x_k + δ_k]`, `bumpTerm k t = 0`. -/
theorem bumpTerm_eq_zero_of_not_mem {k : ℕ} {t : ℝ}
    (ht : spikeRadius k ≤ |t - spikeCenter k|) : bumpTerm k t = 0 := by
  rw [bumpTerm_apply, bumpKernel_eq_zero_of_one_le (abs_div_spikeRadius_ge_one ht), mul_zero]

private lemma bumpTermDeriv_eq_zero_of_not_mem {k : ℕ} {t : ℝ}
    (ht : spikeRadius k ≤ |t - spikeCenter k|) : bumpTermDeriv k t = 0 := by
  rw [bumpTermDeriv_apply, bumpKernelDeriv_eq_zero_of_one_le (abs_div_spikeRadius_ge_one ht),
    mul_zero]

private lemma bumpTermDeriv2_eq_zero_of_not_mem {k : ℕ} {t : ℝ}
    (ht : spikeRadius k ≤ |t - spikeCenter k|) : bumpTermDeriv2 k t = 0 := by
  dsimp [bumpTermDeriv2]
  rw [bumpKernelDeriv2_eq_zero_of_one_le (abs_div_spikeRadius_ge_one ht), mul_zero]

private lemma not_mem_other_spike {k m : ℕ} (hmk : m ≠ k) {t : ℝ}
    (ht : |t - spikeCenter k| < 2) : spikeRadius m ≤ |t - spikeCenter m| := by
  have hd : 150 ≤ |spikeCenter m - spikeCenter k| := dist_spikeCenter_ge hmk
  have htri : |spikeCenter m - spikeCenter k| ≤ |t - spikeCenter m| + |t - spikeCenter k| := by
    have heq : spikeCenter m - spikeCenter k = (t - spikeCenter k) - (t - spikeCenter m) := by
      ring
    rw [heq]; exact (abs_sub _ _).trans_eq (add_comm _ _)
  have hrad := spikeRadius_le m
  linarith

/-- Within distance `2` of `spikeCenter k`, `bumpSum t = bumpTerm k t`. -/
theorem bumpSum_eq_bumpTerm_of_dist_lt {k : ℕ} {t : ℝ} (ht : |t - spikeCenter k| < 2) :
    bumpSum t = bumpTerm k t :=
  tsum_eq_single k fun _ hm ↦ bumpTerm_eq_zero_of_not_mem (not_mem_other_spike hm ht)

/-- Within distance `2` of `spikeCenter k`, `bumpSumDeriv t = bumpTermDeriv k t`. -/
theorem bumpSumDeriv_eq_bumpTermDeriv_of_dist_lt {k : ℕ} {t : ℝ} (ht : |t - spikeCenter k| < 2) :
    bumpSumDeriv t = bumpTermDeriv k t :=
  tsum_eq_single k fun _ hm ↦ bumpTermDeriv_eq_zero_of_not_mem (not_mem_other_spike hm ht)

private lemma bumpSumDeriv2_eq_bumpTermDeriv2_of_dist_lt {k : ℕ} {t : ℝ}
    (ht : |t - spikeCenter k| < 2) : bumpSumDeriv2 t = bumpTermDeriv2 k t :=
  tsum_eq_single k fun _ hm ↦ bumpTermDeriv2_eq_zero_of_not_mem (not_mem_other_spike hm ht)

/-- Outside all spike intervals, `bumpSum t = 0`. -/
theorem bumpSum_eq_zero_of_forall_not_mem {t : ℝ}
    (ht : ∀ k : ℕ, spikeRadius k ≤ |t - spikeCenter k|) : bumpSum t = 0 := by
  rw [bumpSum_apply, tsum_congr fun k ↦ bumpTerm_eq_zero_of_not_mem (ht k), tsum_zero]

/-- Outside all spike intervals, `bumpSumDeriv t = 0`. -/
theorem bumpSumDeriv_eq_zero_of_forall_not_mem {t : ℝ}
    (ht : ∀ k : ℕ, spikeRadius k ≤ |t - spikeCenter k|) : bumpSumDeriv t = 0 := by
  rw [bumpSumDeriv_apply, tsum_congr fun k ↦ bumpTermDeriv_eq_zero_of_not_mem (ht k), tsum_zero]

private lemma bumpSumDeriv2_eq_zero_of_forall_not_mem {t : ℝ}
    (ht : ∀ k : ℕ, spikeRadius k ≤ |t - spikeCenter k|) : bumpSumDeriv2 t = 0 := by
  dsimp [bumpSumDeriv2]
  rw [tsum_congr fun k ↦ bumpTermDeriv2_eq_zero_of_not_mem (ht k), tsum_zero]

private lemma hasDerivAt_bumpTerm (k : ℕ) (t : ℝ) :
    HasDerivAt (bumpTerm k) (bumpTermDeriv k t) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ (s - spikeCenter k) / spikeRadius k)
      (spikeRadius k)⁻¹ t := by
    simpa [div_eq_mul_inv] using ((hasDerivAt_id t).sub_const (spikeCenter k)).div_const
      (spikeRadius k)
  have hcomp := (hasDerivAt_bumpKernel ((t - spikeCenter k) / spikeRadius k)).comp t hlin
  have hmul := hcomp.const_mul (spikeAmp k)
  have heq : spikeAmp k * (bumpKernelDeriv ((t - spikeCenter k) / spikeRadius k) *
      (spikeRadius k)⁻¹) = bumpTermDeriv k t := by
    rw [bumpTermDeriv_apply, spikeAmp_apply, spikeRadius_apply, inv_inv]
    field_simp [(spikeCenter_pos k).ne']
  exact heq ▸ hmul

private lemma hasDerivAt_bumpTermDeriv (k : ℕ) (t : ℝ) :
    HasDerivAt (bumpTermDeriv k) (bumpTermDeriv2 k t) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ (s - spikeCenter k) / spikeRadius k)
      (spikeRadius k)⁻¹ t := by
    simpa [div_eq_mul_inv] using ((hasDerivAt_id t).sub_const (spikeCenter k)).div_const
      (spikeRadius k)
  have hcomp := (hasDerivAt_bumpKernelDeriv ((t - spikeCenter k) / spikeRadius k)).comp t hlin
  have hmul := hcomp.const_mul (spikeCenter k ^ 2)
  have heq : spikeCenter k ^ 2 * (bumpKernelDeriv2 ((t - spikeCenter k) / spikeRadius k) *
      (spikeRadius k)⁻¹) = bumpTermDeriv2 k t := by
    dsimp [bumpTermDeriv2]
    rw [spikeRadius_apply, inv_inv]
    ring
  exact heq ▸ hmul

private lemma locally_single_spike (t : ℝ) :
    (∃ k : ℕ, ∀ s ∈ Set.Ioo (t - 1 / 2) (t + 1 / 2),
      bumpSum s = bumpTerm k s ∧ bumpSumDeriv s = bumpTermDeriv k s ∧
        bumpSumDeriv2 s = bumpTermDeriv2 k s) ∨
    (∀ s ∈ Set.Ioo (t - 1 / 2) (t + 1 / 2),
      bumpSum s = 0 ∧ bumpSumDeriv s = 0 ∧ bumpSumDeriv2 s = 0) := by
  by_cases h : ∃ k : ℕ, |t - spikeCenter k| < 1
  · obtain ⟨k, hk⟩ := h
    refine Or.inl ⟨k, fun s hs ↦ ?_⟩
    have hst : |s - t| < 1 / 2 := abs_lt.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hsk : |s - spikeCenter k| < 2 := by
      calc |s - spikeCenter k| ≤ |s - t| + |t - spikeCenter k| := by
            simpa [sub_add_sub_cancel] using abs_add_le (s - t) (t - spikeCenter k)
        _ < 1 / 2 + 1 := add_lt_add hst hk
        _ < 2 := by norm_num
    exact ⟨bumpSum_eq_bumpTerm_of_dist_lt hsk, bumpSumDeriv_eq_bumpTermDeriv_of_dist_lt hsk,
      bumpSumDeriv2_eq_bumpTermDeriv2_of_dist_lt hsk⟩
  · push Not at h
    refine Or.inr fun s hs ↦ ?_
    have hst : |s - t| < 1 / 2 := abs_lt.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hall : ∀ k : ℕ, spikeRadius k ≤ |s - spikeCenter k| := by
      intro k
      have hk : 1 ≤ |t - spikeCenter k| := h k
      have htri : |t - spikeCenter k| ≤ |t - s| + |s - spikeCenter k| := by
        simpa [sub_add_sub_cancel] using abs_add_le (t - s) (s - spikeCenter k)
      have hts : |t - s| < 1 / 2 := by rwa [abs_sub_comm]
      have hrad := spikeRadius_le k
      linarith
    exact ⟨bumpSum_eq_zero_of_forall_not_mem hall,
      bumpSumDeriv_eq_zero_of_forall_not_mem hall,
      bumpSumDeriv2_eq_zero_of_forall_not_mem hall⟩

/-- `bumpSum` is everywhere differentiable with derivative `bumpSumDeriv`. -/
theorem hasDerivAt_bumpSum (t : ℝ) : HasDerivAt bumpSum (bumpSumDeriv t) t := by
  have hmem : Set.Ioo (t - 1 / 2) (t + 1 / 2) ∈ 𝓝 t :=
    Ioo_mem_nhds (by linarith) (by linarith)
  have ht_mem : t ∈ Set.Ioo (t - 1 / 2) (t + 1 / 2) := ⟨by linarith, by linarith⟩
  rcases locally_single_spike t with ⟨k, hk⟩ | h0
  · rw [(hk t ht_mem).2.1]
    exact (hasDerivAt_bumpTerm k t).congr_of_eventuallyEq
      (Filter.eventually_of_mem hmem fun s hs ↦ (hk s hs).1)
  · rw [(h0 t ht_mem).2.1]
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
      (Filter.eventually_of_mem hmem fun s hs ↦ (h0 s hs).1)

private lemma hasDerivAt_bumpSumDeriv (t : ℝ) :
    HasDerivAt bumpSumDeriv (bumpSumDeriv2 t) t := by
  have hmem : Set.Ioo (t - 1 / 2) (t + 1 / 2) ∈ 𝓝 t :=
    Ioo_mem_nhds (by linarith) (by linarith)
  have ht_mem : t ∈ Set.Ioo (t - 1 / 2) (t + 1 / 2) := ⟨by linarith, by linarith⟩
  rcases locally_single_spike t with ⟨k, hk⟩ | h0
  · rw [(hk t ht_mem).2.2]
    exact (hasDerivAt_bumpTermDeriv k t).congr_of_eventuallyEq
      (Filter.eventually_of_mem hmem fun s hs ↦ (hk s hs).2.1)
  · rw [(h0 t ht_mem).2.2]
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
      (Filter.eventually_of_mem hmem fun s hs ↦ (h0 s hs).2.1)

private lemma continuous_bumpSumDeriv2 : Continuous bumpSumDeriv2 := by
  rw [continuous_iff_continuousAt]
  intro t
  have hmem : Set.Ioo (t - 1 / 2) (t + 1 / 2) ∈ 𝓝 t :=
    Ioo_mem_nhds (by linarith) (by linarith)
  rcases locally_single_spike t with ⟨k, hk⟩ | h0
  · have hc : Continuous (bumpTermDeriv2 k) := by
      have hc0 : Continuous bumpKernelDeriv2 := continuous_bumpKernelDeriv2
      have hlin : Continuous (fun s : ℝ ↦ (s - spikeCenter k) / spikeRadius k) := by fun_prop
      exact continuous_const.mul (hc0.comp hlin)
    exact hc.continuousAt.congr (Filter.eventually_of_mem hmem fun s hs ↦ (hk s hs).2.2.symm)
  · exact continuous_const.continuousAt.congr
      (Filter.eventually_of_mem hmem fun s hs ↦ (h0 s hs).2.2.symm)

/-- `bumpSum` is `C²` on `ℝ`. -/
theorem contDiff_bumpSum : ContDiff ℝ 2 bumpSum := by
  have hd1 : Differentiable ℝ bumpSum := fun t ↦ (hasDerivAt_bumpSum t).differentiableAt
  have hd2 : Differentiable ℝ bumpSumDeriv :=
    fun t ↦ (hasDerivAt_bumpSumDeriv t).differentiableAt
  have heq1 : deriv bumpSum = bumpSumDeriv := funext fun t ↦ (hasDerivAt_bumpSum t).deriv
  have heq2 : deriv bumpSumDeriv = bumpSumDeriv2 :=
    funext fun t ↦ (hasDerivAt_bumpSumDeriv t).deriv
  have hcd1 : ContDiff ℝ 1 bumpSumDeriv := by
    rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl, contDiff_succ_iff_deriv]
    refine ⟨hd2, fun h ↦ absurd h (by decide), ?_⟩
    rw [heq2, contDiff_zero]
    exact continuous_bumpSumDeriv2
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨hd1, fun h ↦ absurd h (by decide), ?_⟩
  rwa [heq1]

/-- `bumpAntideriv` has everywhere derivative `bumpSum`. -/
theorem hasDerivAt_bumpAntideriv (t : ℝ) : HasDerivAt bumpAntideriv (bumpSum t) t := by
  have hc : Continuous bumpSum := contDiff_bumpSum.continuous
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
    (hc.stronglyMeasurableAtFilter volume (𝓝 t)) hc.continuousAt

/-- `bumpAntideriv` is `C³` on `ℝ`. -/
theorem contDiff_bumpAntideriv : ContDiff ℝ 3 bumpAntideriv := by
  have hd : Differentiable ℝ bumpAntideriv :=
    fun t ↦ (hasDerivAt_bumpAntideriv t).differentiableAt
  have heq : deriv bumpAntideriv = bumpSum := funext fun t ↦ (hasDerivAt_bumpAntideriv t).deriv
  rw [show (3 : WithTop ℕ∞) = 2 + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨hd, fun h ↦ absurd h (by decide), ?_⟩
  rw [heq]
  exact contDiff_bumpSum

/-- `bumpSum` is everywhere nonnegative. -/
theorem bumpSum_nonneg (t : ℝ) : 0 ≤ bumpSum t := by
  by_cases h : ∃ k : ℕ, |t - spikeCenter k| < 2
  · obtain ⟨k, hk⟩ := h
    rw [bumpSum_eq_bumpTerm_of_dist_lt hk, bumpTerm_apply]
    exact mul_nonneg (by rw [spikeAmp_apply]; exact inv_nonneg.mpr (sq_nonneg _))
      (bumpKernel_nonneg _)
  · push Not at h
    have hall : ∀ k : ℕ, spikeRadius k ≤ |t - spikeCenter k| := fun k ↦
      (spikeRadius_le k).trans (by linarith [h k])
    rw [bumpSum_eq_zero_of_forall_not_mem hall]

/-- `bumpSum` is bounded above by `1 / 100`. -/
theorem bumpSum_le (t : ℝ) : bumpSum t ≤ 1 / 100 := by
  by_cases h : ∃ k : ℕ, |t - spikeCenter k| < 2
  · obtain ⟨k, hk⟩ := h
    rw [bumpSum_eq_bumpTerm_of_dist_lt hk, bumpTerm_apply]
    calc spikeAmp k * bumpKernel ((t - spikeCenter k) / spikeRadius k)
        ≤ spikeAmp k * 1 :=
          mul_le_mul_of_nonneg_left (bumpKernel_le_one _)
            (by rw [spikeAmp_apply]; exact inv_nonneg.mpr (sq_nonneg _))
      _ ≤ 1 / 100 := by rw [mul_one]; exact spikeAmp_le k
  · push Not at h
    have hall : ∀ k : ℕ, spikeRadius k ≤ |t - spikeCenter k| := fun k ↦
      (spikeRadius_le k).trans (by linarith [h k])
    rw [bumpSum_eq_zero_of_forall_not_mem hall]; norm_num

/-- For `t ≤ 9`, `bumpSum t = 0`. -/
theorem bumpSum_eq_zero_of_le_nine {t : ℝ} (ht : t ≤ 9) : bumpSum t = 0 := by
  refine bumpSum_eq_zero_of_forall_not_mem fun k ↦ ?_
  have hk := spikeCenter_ge_ten k
  have hr := spikeRadius_le k
  rw [abs_sub_comm, abs_of_nonneg (by linarith)]
  linarith

/-- For `t ≤ 9`, `bumpSumDeriv t = 0`. -/
theorem bumpSumDeriv_eq_zero_of_le_nine {t : ℝ} (ht : t ≤ 9) : bumpSumDeriv t = 0 := by
  refine bumpSumDeriv_eq_zero_of_forall_not_mem fun k ↦ ?_
  have hk := spikeCenter_ge_ten k
  have hr := spikeRadius_le k
  rw [abs_sub_comm, abs_of_nonneg (by linarith)]
  linarith

/-- Quadratic upper bound on `bumpSumDeriv`: `bumpSumDeriv t ≤ (7 / 4) * (1001 / 1000) * t²`. -/
theorem bumpSumDeriv_le_mul_sq (t : ℝ) :
    bumpSumDeriv t ≤ (7 / 4 : ℝ) * (1001 / 1000) * t ^ 2 := by
  by_cases h : ∃ k : ℕ, |t - spikeCenter k| < spikeRadius k
  · obtain ⟨k, hk⟩ := h
    have hlt2 : |t - spikeCenter k| < 2 :=
      hk.trans_le ((spikeRadius_le k).trans (by norm_num))
    rw [bumpSumDeriv_eq_bumpTermDeriv_of_dist_lt hlt2, bumpTermDeriv_apply]
    have hkd : bumpKernelDeriv ((t - spikeCenter k) / spikeRadius k) ≤ 7 / 4 :=
      (abs_le.mp (abs_bumpKernelDeriv_le _)).2
    have hstep1 : spikeCenter k ^ 2 * bumpKernelDeriv ((t - spikeCenter k) / spikeRadius k) ≤
        (7 / 4 : ℝ) * spikeCenter k ^ 2 := by
      have hsq : 0 ≤ spikeCenter k ^ 2 := sq_nonneg _
      nlinarith
    have hx_ge : (99999 / 100000 : ℝ) * spikeCenter k ≤ t := by
      have h1 : spikeCenter k - spikeRadius k ≤ t := by linarith [(abs_lt.mp hk).1]
      have h2 : spikeRadius k ≤ 1 / 10000 := spikeRadius_le k
      have h3 : (10 : ℝ) ≤ spikeCenter k := spikeCenter_ge_ten k
      linarith
    have hxk_le : spikeCenter k ^ 2 ≤ (1001 / 1000 : ℝ) * t ^ 2 := by
      have h0 : 0 ≤ spikeCenter k := (spikeCenter_pos k).le
      have h99 : (spikeCenter k) ^ 2 * ((99999 / 100000 : ℝ) ^ 2) ≤ t ^ 2 := by
        nlinarith [mul_le_mul_of_nonneg_left hx_ge (by positivity : (0 : ℝ) ≤ 99999 / 100000)]
      nlinarith
    nlinarith
  · push Not at h
    rw [bumpSumDeriv_eq_zero_of_forall_not_mem h]
    positivity

/-- Uniform polynomial bound `|bumpSumDeriv t| ≤ (7 / 4) * (|t| + 1)²`. -/
theorem abs_bumpSumDeriv_le (t : ℝ) : |bumpSumDeriv t| ≤ (7 / 4 : ℝ) * (|t| + 1) ^ 2 := by
  by_cases h : ∃ k : ℕ, |t - spikeCenter k| < spikeRadius k
  · obtain ⟨k, hk⟩ := h
    have hlt2 : |t - spikeCenter k| < 2 :=
      hk.trans_le ((spikeRadius_le k).trans (by norm_num))
    rw [bumpSumDeriv_eq_bumpTermDeriv_of_dist_lt hlt2, bumpTermDeriv_apply, abs_mul,
      abs_of_nonneg (sq_nonneg _)]
    have hxk_le : spikeCenter k ≤ |t| + 1 := by
      have := (abs_lt.mp hk).1
      have := spikeRadius_le k
      have := le_abs_self t
      linarith
    have hsq : spikeCenter k ^ 2 ≤ (|t| + 1) ^ 2 := by
      have h0 := (spikeCenter_pos k).le
      nlinarith
    exact (mul_le_mul hsq (abs_bumpKernelDeriv_le _) (abs_nonneg _) (by positivity)).trans_eq
      (mul_comm _ _)
  · push Not at h
    rw [bumpSumDeriv_eq_zero_of_forall_not_mem h, abs_zero]
    positivity

/-- `bumpAntideriv` is everywhere nonnegative. -/
theorem bumpAntideriv_nonneg (t : ℝ) : 0 ≤ bumpAntideriv t := by
  rw [bumpAntideriv_apply]
  rcases le_or_gt t 0 with ht0 | ht0
  · have heq : Set.EqOn bumpSum (fun _ ↦ 0) (Set.uIcc 0 t) := fun s hs ↦
      bumpSum_eq_zero_of_le_nine (by
        rw [Set.uIcc_of_ge ht0] at hs
        linarith [hs.2])
    rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_zero]
  · exact intervalIntegral.integral_nonneg ht0.le fun s _ ↦ bumpSum_nonneg s

/-- `bumpAntideriv` is uniformly bounded above by `1`. -/
theorem bumpAntideriv_le_one (t : ℝ) : bumpAntideriv t ≤ 1 := by
  rcases le_or_gt t 0 with ht0 | ht0
  · have heq : Set.EqOn bumpSum (fun _ ↦ 0) (Set.uIcc 0 t) := fun s hs ↦
      bumpSum_eq_zero_of_le_nine (by
        rw [Set.uIcc_of_ge ht0] at hs
        linarith [hs.2])
    rw [bumpAntideriv_apply, intervalIntegral.integral_congr heq, intervalIntegral.integral_zero]
    exact zero_le_one
  · let N : ℕ := Nat.ceil (t + 1) + 1
    have hN_gt : t + 1 < spikeCenter N := by
      have hc : t + 1 ≤ (Nat.ceil (t + 1) : ℝ) := Nat.le_ceil _
      have hp : Nat.ceil (t + 1) + 1 < 16 ^ (Nat.ceil (t + 1) + 1) :=
        Nat.lt_pow_self (by decide : 1 < 16)
      have hpR : ((Nat.ceil (t + 1) : ℝ) + 1) < (16 : ℝ) ^ N := by exact_mod_cast hp
      rw [spikeCenter_apply]
      have hpos : (0 : ℝ) ≤ (16 : ℝ) ^ N := by positivity
      linarith
    have hsum_eq : Set.EqOn bumpSum (fun s ↦ ∑ k ∈ Finset.range N, bumpTerm k s) (Set.Icc 0 t) :=
      fun s hs ↦ by
        rw [bumpSum_apply]
        refine tsum_eq_sum fun k hk ↦ bumpTerm_eq_zero_of_not_mem ?_
        have hNk : N ≤ k := Finset.mem_range.not.mp hk |> le_of_not_gt
        have hck := hN_gt.trans_le (spikeCenter_mono hNk)
        have hr := spikeRadius_le k
        rw [abs_sub_comm, abs_of_nonneg (by linarith [hs.2])]
        linarith [hs.2]
    have hcongr : bumpAntideriv t =
        ∫ s in (0 : ℝ)..t, ∑ k ∈ Finset.range N, bumpTerm k s := by
      rw [bumpAntideriv_apply]
      refine intervalIntegral.integral_congr fun s hs ↦ hsum_eq ?_
      rwa [Set.uIcc_of_le ht0.le] at hs
    have hint_k : ∀ k : ℕ, Integrable (bumpTerm k) := by
      intro k
      let s_k : Set ℝ := Set.Icc (spikeCenter k - spikeRadius k) (spikeCenter k + spikeRadius k)
      have hcont : Continuous (bumpTerm k) := by
        have hk2 := contDiff_bumpKernel.continuous
        have hlin : Continuous (fun s : ℝ ↦ (s - spikeCenter k) / spikeRadius k) := by fun_prop
        exact continuous_const.mul (hk2.comp hlin)
      have hdom : Integrable (s_k.indicator fun _ ↦ spikeAmp k) :=
        (integrableOn_const (hs := by rw [Real.volume_Icc]; simp)).integrable_indicator
          measurableSet_Icc
      refine hdom.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun s ↦ ?_)
      have hamp_nn : 0 ≤ spikeAmp k := by rw [spikeAmp_apply]; exact inv_nonneg.mpr (sq_nonneg _)
      rw [bumpTerm_apply, Real.norm_of_nonneg (mul_nonneg hamp_nn (bumpKernel_nonneg _))]
      by_cases hs : s ∈ s_k
      · rw [Set.indicator_of_mem hs]
        exact mul_le_of_le_one_right hamp_nn (bumpKernel_le_one _)
      · have hnot : spikeRadius k ≤ |s - spikeCenter k| := by
          simp only [s_k, Set.mem_Icc, not_and, not_le] at hs
          have hr := spikeRadius_pos k
          rcases lt_or_ge s (spikeCenter k - spikeRadius k) with h1 | h1
          · rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
          · rw [abs_of_nonneg (by linarith [hs h1, hr])]; linarith [hs h1]
        rw [Set.indicator_of_notMem hs, ← bumpTerm_apply, bumpTerm_eq_zero_of_not_mem hnot]
    rw [hcongr, intervalIntegral.integral_of_le ht0.le,
      integral_finsetSum (Finset.range N) fun k _ ↦ (hint_k k).integrableOn]
    have hterm_le : ∀ k : ℕ, ∫ s in Set.Ioc 0 t, bumpTerm k s ≤
        (1 / 500000 : ℝ) * (1 / 2 : ℝ) ^ k := by
      intro k
      let s_k : Set ℝ := Set.Icc (spikeCenter k - spikeRadius k) (spikeCenter k + spikeRadius k)
      have hamp_nn : 0 ≤ spikeAmp k := by rw [spikeAmp_apply]; exact inv_nonneg.mpr (sq_nonneg _)
      have h1 : ∫ s in Set.Ioc 0 t, bumpTerm k s ≤ ∫ s, bumpTerm k s :=
        setIntegral_le_integral (hint_k k) (Eventually.of_forall fun s ↦
          mul_nonneg hamp_nn (bumpKernel_nonneg _))
      have hdom : Integrable (s_k.indicator fun _ ↦ spikeAmp k) :=
        (integrableOn_const (hs := by rw [Real.volume_Icc]; simp)).integrable_indicator
          measurableSet_Icc
      have h2 : ∫ s, bumpTerm k s ≤ ∫ s, s_k.indicator (fun _ ↦ spikeAmp k) s := by
        refine integral_mono (hint_k k) hdom fun s ↦ ?_
        by_cases hs : s ∈ s_k
        · rw [Set.indicator_of_mem hs, bumpTerm_apply]
          exact mul_le_of_le_one_right hamp_nn (bumpKernel_le_one _)
        · have hnot : spikeRadius k ≤ |s - spikeCenter k| := by
            simp only [s_k, Set.mem_Icc, not_and, not_le] at hs
            have hr := spikeRadius_pos k
            rcases lt_or_ge s (spikeCenter k - spikeRadius k) with h1' | h1'
            · rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
            · rw [abs_of_nonneg (by linarith [hs h1', hr])]; linarith [hs h1']
          rw [Set.indicator_of_notMem hs, bumpTerm_eq_zero_of_not_mem hnot]
      have h3 : ∫ s, s_k.indicator (fun _ ↦ spikeAmp k) s = 2 * spikeRadius k * spikeAmp k := by
        rw [integral_indicator measurableSet_Icc, setIntegral_const, measureReal_def,
          Real.volume_Icc, ENNReal.toReal_ofReal (by linarith [spikeRadius_pos k]), smul_eq_mul]
        ring
      have h4 : 2 * spikeRadius k * spikeAmp k ≤ (1 / 500000 : ℝ) * (1 / 2 : ℝ) ^ k := by
        rw [spikeRadius_apply, spikeAmp_apply, spikeCenter_apply]
        have hpow_ge : (2 : ℝ) ^ k ≤ ((16 : ℝ) ^ k) ^ 6 := by
          rw [← pow_mul, mul_comm k 6, pow_mul]
          exact pow_le_pow_left₀ (by norm_num) (by norm_num) k
        have hden : (1000000 : ℝ) * (2 : ℝ) ^ k ≤
            (10 * (16 : ℝ) ^ k) ^ 4 * (10 * (16 : ℝ) ^ k) ^ 2 := by
          have heq : (10 * (16 : ℝ) ^ k) ^ 4 * (10 * (16 : ℝ) ^ k) ^ 2 =
              1000000 * ((16 : ℝ) ^ k) ^ 6 := by ring
          rw [heq]; linarith
        have hpos1 : (0 : ℝ) < (1000000 : ℝ) * (2 : ℝ) ^ k := by positivity
        have hinv := (inv_le_inv₀ (by positivity) hpos1).mpr hden
        rw [show (2 : ℝ) * ((10 * (16 : ℝ) ^ k) ^ 4)⁻¹ * ((10 * (16 : ℝ) ^ k) ^ 2)⁻¹ =
            2 * ((10 * (16 : ℝ) ^ k) ^ 4 * (10 * (16 : ℝ) ^ k) ^ 2)⁻¹ by rw [mul_inv]; ring,
          show (1 / 500000 : ℝ) * (1 / 2 : ℝ) ^ k = 2 * ((1000000 : ℝ) * (2 : ℝ) ^ k)⁻¹ by
            rw [one_div, one_div, inv_pow, mul_inv, ← mul_assoc]; congr 1; norm_num]
        exact mul_le_mul_of_nonneg_left hinv (by norm_num)
      exact h1.trans ((h2.trans_eq h3).trans h4)
    have hsum_le : ∑ k ∈ Finset.range N, ∫ s in Set.Ioc 0 t, bumpTerm k s ≤
        ∑ k ∈ Finset.range N, (1 / 500000 : ℝ) * (1 / 2 : ℝ) ^ k :=
      Finset.sum_le_sum fun k _ ↦ hterm_le k
    have hgeom_aux : ∀ n : ℕ, ∑ k ∈ Finset.range n, (1 / 2 : ℝ) ^ k ≤
        2 - 2 * (1 / 2 : ℝ) ^ n := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ]
        have hpow : (1 / 2 : ℝ) ^ (n + 1) = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n := by ring
        linarith
    have hgeom : ∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ k ≤ 2 :=
      (hgeom_aux N).trans (by linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) N])
    rw [← Finset.mul_sum] at hsum_le
    linarith [mul_le_mul_of_nonneg_left hgeom (by norm_num : (0 : ℝ) ≤ 1 / 500000)]

end BumpSeries

end Papers.arxiv_2511_03967
