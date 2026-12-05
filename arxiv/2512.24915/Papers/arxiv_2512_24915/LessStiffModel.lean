module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinxiang Wang, "Existence, uniqueness, and
   approximability of solutions to the classical Melan equation in suspension bridges",
   arXiv:2512.24915, https://arxiv.org/abs/2512.24915. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_24915.GreenSecondOrder
public import Papers.arxiv_2512_24915.HyperbolicBounds

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.UniformSpace.UniformConvergenceTopology

/-!
# Fourth-Order Navier Green's Function `greenK` and Integral Operator `greenKOp`

This module develops under standard Lean axioms the fourth-order Navier Green's function `greenK`
and its integral operator `greenKOp` on `[0, L]` for `K y = y'''' - M y''`, proving the exact
equivalence between the convolution representation `∫₀^L G₀(x, t) G_M(t, s) dt` and the
closed-form hyperbolic kernel, strict interior positivity, row/midpoint/double integrals, and
two-sided `L¹[0, L]` boundary value problem inversion on `InDomainDK L`.

## Main declarations

* `Papers.arxiv_2512_24915.greenKConv`, `Papers.arxiv_2512_24915.greenK`,
  `Papers.arxiv_2512_24915.greenKConv_eq_greenK`: convolution and closed-form fourth-order
  Green's function on `[0, L] × [0, L]`, symmetry, continuity, strict interior positivity, row
  integral, midpoint supremum, and double integral `melanZeta`.
* `Papers.arxiv_2512_24915.greenKOp`, `Papers.arxiv_2512_24915.greenKOp_inDomainDK`,
  `Papers.arxiv_2512_24915.iteratedDerivWithin_two_greenKOp`,
  `Papers.arxiv_2512_24915.opK_greenKOp_ae`, `Papers.arxiv_2512_24915.eq_greenKOp_opK`,
  `Papers.arxiv_2512_24915.integral_greenKOp`: two-sided inversion between `opK` on
  `InDomainDK L` and `greenKOp` on `L¹[0, L]`, exact second derivative `-greenMOp`, and weighted
  spatial integral identity.

## Source correspondence

* Jinxiang Wang, *Existence, uniqueness, and approximability of solutions to the classical Melan
  equation in suspension bridges*, `arXiv:2512.24915v1`, Section 2 (`(2.6)`–`(2.8)`) and Section 3
  (`(3.7)`, `(3.9)`).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set intervalIntegral
open scoped ContDiff ENNReal Interval Topology

namespace Papers.arxiv_2512_24915

/-! ### Section 1: Fourth-Order Green's Function `greenK` and Operator `greenKOp` -/

section FourthOrderGreen

/-- Convolution representation `∫₀^L G₀(x, t) G_M(t, s) dt` of the fourth-order Navier Green's
function on `[0, L] × [0, L]`. -/
noncomputable def greenKConv (M L x s : ℝ) : ℝ :=
  ∫ t in 0..L, green0 L x t * greenM M L t s

/-- Definitional unfolding of `greenKConv`. -/
theorem greenKConv_def (M L x s : ℝ) :
    greenKConv M L x s = ∫ t in 0..L, green0 L x t * greenM M L t s := by
  rfl

/-- Explicit closed-form fourth-order Navier Green's function `G(x, s)` of `K y = y'''' - M y''`
on `[0, L] × [0, L]`. -/
noncomputable def greenK (M L x s : ℝ) : ℝ :=
  if x ≤ s then
    x * (L - s) / (M * L) -
      Real.sinh (√M * x) * Real.sinh (√M * (L - s)) / (M * √M * Real.sinh (√M * L))
  else
    s * (L - x) / (M * L) -
      Real.sinh (√M * s) * Real.sinh (√M * (L - x)) / (M * √M * Real.sinh (√M * L))

/-- Definitional unfolding of `greenK`. -/
theorem greenK_def (M L x s : ℝ) :
    greenK M L x s =
      if x ≤ s then
        x * (L - s) / (M * L) -
          Real.sinh (√M * x) * Real.sinh (√M * (L - s)) / (M * √M * Real.sinh (√M * L))
      else
        s * (L - x) / (M * L) -
          Real.sinh (√M * s) * Real.sinh (√M * (L - x)) / (M * √M * Real.sinh (√M * L)) := by
  rfl

/-- Exact resolvent decomposition `greenK M L x s = (green0 L x s - greenM M L x s) / M`. -/
theorem greenK_eq_sub_div (M L x s : ℝ) :
    greenK M L x s = (green0 L x s - greenM M L x s) / M := by
  rw [greenK_def, green0_def, greenM_def]
  split_ifs with h1 h2 h2
  · have hxs : x = s := le_antisymm h1 h2
    subst hxs; rw [sub_div, div_div, div_div]; ring
  · rw [sub_div, div_div, div_div]; ring
  · rw [sub_div, div_div, div_div]; ring
  · exact absurd (le_of_not_ge h2) h1

/-- Symmetry `G(x, s) = G(s, x)` of `greenK`. -/
theorem greenK_symm (M L x s : ℝ) : greenK M L x s = greenK M L s x := by
  rw [greenK_eq_sub_div, greenK_eq_sub_div, green0_symm, greenM_symm]

/-- Reflection symmetry `G(L - x, L - s) = G(x, s)` of `greenK`. -/
theorem greenK_sub (M L x s : ℝ) : greenK M L (L - x) (L - s) = greenK M L x s := by
  rw [greenK_eq_sub_div, greenK_eq_sub_div, green0_sub, greenM_sub]

/-- Joint continuity of `(x, s) ↦ greenK M L x s` on `ℝ × ℝ`. -/
theorem continuous_uncurry_greenK (M L : ℝ) :
    Continuous (Function.uncurry (greenK M L)) := by
  have heq : Function.uncurry (greenK M L) =
      fun p : ℝ × ℝ ↦ (green0 L p.1 p.2 - greenM M L p.1 p.2) / M :=
    funext fun p ↦ greenK_eq_sub_div M L p.1 p.2
  rw [heq]
  exact ((continuous_uncurry_green0 L).sub (continuous_uncurry_greenM M L)).div_const M

private lemma contDiffOn_one_of_hasDerivAt_off_singleton {L x₀ : ℝ} (hL : 0 < L)
    (hx₀ : x₀ ∈ Icc 0 L) {f f' : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 L))
    (hf' : ContinuousOn f' (Icc 0 L)) (hd : ∀ t ∈ Ioo 0 L \ {x₀}, HasDerivAt f (f' t) t) :
    ContDiffOn ℝ 1 f (Icc 0 L) ∧ EqOn (derivWithin f (Icc 0 L)) f' (Icc 0 L) := by
  let g : ℝ → ℝ := fun t ↦ f' (projIcc 0 L hL.le t)
  have hg_cont : Continuous g :=
    hf'.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      fun t ↦ (projIcc 0 L hL.le t).2
  let F : ℝ → ℝ := fun t ↦ f 0 + ∫ s in (0 : ℝ)..t, g s
  have hF_deriv : ∀ t, HasDerivAt F (g t) t := fun t ↦ by
    have h1 := intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 t)
      (hg_cont.stronglyMeasurableAtFilter volume (𝓝 t)) hg_cont.continuousAt
    exact h1.const_add (f 0)
  have hF_c1 : ContDiff ℝ 1 F := contDiff_one_iff_deriv.mpr
    ⟨fun t ↦ (hF_deriv t).differentiableAt, (funext fun t ↦ (hF_deriv t).deriv) ▸ hg_cont⟩
  have hEq : EqOn F f (Icc 0 L) := fun t ht ↦ by
    set m := min t x₀
    have hm0 : 0 ≤ m := le_min ht.1 hx₀.1
    have hmt : m ≤ t := min_le_left t x₀
    have hmL : m ≤ L := hmt.trans ht.2
    have hsub : uIcc 0 t ⊆ Icc 0 L := by
      rw [uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2
    have hsub1 : Icc 0 m ⊆ Icc 0 L := Icc_subset_Icc_right hmL
    have hsub2 : Icc m t ⊆ Icc 0 L := Icc_subset_Icc hm0 ht.2
    have hftc1 : ∫ s in (0 : ℝ)..m, f' s = f m - f 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hm0 (hf.mono hsub1)
        (fun u hu ↦ hd u ⟨⟨hu.1, lt_of_lt_of_le hu.2 hmL⟩,
          ne_of_lt (lt_of_lt_of_le hu.2 (min_le_right t x₀))⟩)
        ((hf'.mono hsub1).intervalIntegrable_of_Icc (μ := volume) hm0)
    have hftc2 : ∫ s in m..t, f' s = f t - f m :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hmt (hf.mono hsub2)
        (fun u hu ↦ by
          have htx : x₀ < t := by
            by_contra hle
            have hm_eq : m = t := min_eq_left (not_lt.mp hle)
            linarith [hu.1, hu.2]
          have hm_eq : m = x₀ := min_eq_right htx.le
          exact hd u ⟨⟨hm0.trans_lt hu.1, lt_of_lt_of_le hu.2 ht.2⟩,
            ne_of_gt (hm_eq ▸ hu.1)⟩)
        ((hf'.mono hsub2).intervalIntegrable_of_Icc (μ := volume) hmt)
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      ((hf'.mono hsub1).intervalIntegrable_of_Icc (μ := volume) hm0)
      ((hf'.mono hsub2).intervalIntegrable_of_Icc (μ := volume) hmt)
    have hcongr : ∫ s in (0 : ℝ)..t, g s = ∫ s in (0 : ℝ)..t, f' s :=
      intervalIntegral.integral_congr fun s hs ↦ by
        simp only [g, projIcc_of_mem hL.le (hsub hs)]
    dsimp only [F]; linarith [hftc1, hftc2, hsplit, hcongr]
  refine ⟨hF_c1.contDiffOn.congr hEq.symm, fun t ht ↦ ?_⟩
  rw [hEq.symm.eventuallyEq_nhdsWithin.derivWithin_eq (hEq ht).symm,
    ((hF_deriv t).hasDerivWithinAt).derivWithin (uniqueDiffOn_Icc hL t ht)]
  simp only [g, projIcc_of_mem hL.le ht]

/-- Equivalence of the convolution `greenKConv` and the closed-form formula `greenK` on
`[0, L] × [0, L]` (`0 < M`, `0 < L`). -/
theorem greenKConv_eq_greenK {M L x s : ℝ} (hM : 0 < M) (hL : 0 < L)
    (hx : x ∈ Icc 0 L) (hs : s ∈ Icc 0 L) :
    greenKConv M L x s = greenK M L x s := by
  set μ := √M
  have hμ : 0 < μ := Real.sqrt_pos.mpr hM
  have hμ_sq : μ ^ 2 = M := Real.sq_sqrt hM.le
  have hshL : 0 < Real.sinh (μ * L) := Real.sinh_pos_iff.mpr (mul_pos hμ hL)
  let v : ℝ → ℝ := greenK M L x
  let v' : ℝ → ℝ := fun t ↦
    if t ≤ x then
      (L - x) / (M * L) - Real.cosh (μ * t) * Real.sinh (μ * (L - x)) / (M * Real.sinh (μ * L))
    else
      -x / (M * L) + Real.sinh (μ * x) * Real.cosh (μ * (L - t)) / (M * Real.sinh (μ * L))
  have hv_cont : ContinuousOn v (Icc 0 L) :=
    ((continuous_uncurry_greenK M L).comp (Continuous.prodMk_right x)).continuousOn
  have hv'_cont : ContinuousOn v' (Icc 0 L) := by
    refine Continuous.continuousOn (Continuous.if_le ?_ ?_ continuous_id continuous_const ?_)
    · exact continuous_const.sub (((Real.continuous_cosh.comp
        (continuous_const.mul continuous_id)).mul continuous_const).div_const _)
    · exact continuous_const.add ((continuous_const.mul (Real.continuous_cosh.comp
        (continuous_const.mul (continuous_const.sub continuous_id)))).div_const _)
    · intro t ht; subst ht
      have hadd : Real.cosh (μ * t) * Real.sinh (μ * (L - t)) +
          Real.sinh (μ * t) * Real.cosh (μ * (L - t)) = Real.sinh (μ * L) := by
        have h := (Real.sinh_add (μ * (L - t)) (μ * t)).symm
        rw [show μ * (L - t) + μ * t = μ * L by ring] at h; linarith
      have h1 : (L - t) / (M * L) - (-t / (M * L)) = 1 / M := by
        field_simp [hM.ne', hL.ne']; ring
      have h2 : Real.cosh (μ * t) * Real.sinh (μ * (L - t)) / (M * Real.sinh (μ * L)) +
          Real.sinh (μ * t) * Real.cosh (μ * (L - t)) / (M * Real.sinh (μ * L)) = 1 / M := by
        rw [← add_div, hadd, mul_comm M, ← div_div, div_self hshL.ne']
      change (L - t) / (M * L) -
          Real.cosh (μ * t) * Real.sinh (μ * (L - t)) / (M * Real.sinh (μ * L)) =
        -t / (M * L) + Real.sinh (μ * t) * Real.cosh (μ * (L - t)) / (M * Real.sinh (μ * L))
      linarith
  have hv_deriv : ∀ t ∈ Ioo 0 L \ {x}, HasDerivAt v (v' t) t := fun t ht ↦ by
    rcases lt_trichotomy t x with hlt | heq | hgt
    · have hloc : v =ᶠ[𝓝 t] fun u ↦ u * (L - x) / (M * L) -
          Real.sinh (μ * u) * Real.sinh (μ * (L - x)) / (M * μ * Real.sinh (μ * L)) := by
        filter_upwards [Iio_mem_nhds hlt] with u hu
        dsimp only [v]; rw [greenK_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hu)]
      have hd1 : HasDerivAt (fun u ↦ u * (L - x) / (M * L)) ((L - x) / (M * L)) t :=
        (((hasDerivAt_id' t).mul_const (L - x)).div_const (M * L)).congr_deriv (by ring)
      have hd2 : HasDerivAt (fun u ↦
          Real.sinh (μ * u) * Real.sinh (μ * (L - x)) / (M * μ * Real.sinh (μ * L)))
          (Real.cosh (μ * t) * Real.sinh (μ * (L - x)) / (M * Real.sinh (μ * L))) t := by
        have hd0 := ((((hasDerivAt_id' t).const_mul μ).sinh).mul_const
          (Real.sinh (μ * (L - x)))).div_const (M * μ * Real.sinh (μ * L))
        refine hd0.congr_deriv ?_; field_simp [hM.ne', hμ.ne', hshL.ne']
      have hv't : v' t = (L - x) / (M * L) -
          Real.cosh (μ * t) * Real.sinh (μ * (L - x)) / (M * Real.sinh (μ * L)) := by
        dsimp only [v']; exact ite_eq_left_iff.mpr fun h ↦ absurd hlt.le h
      rw [hv't]
      exact (hd1.sub hd2).congr_of_eventuallyEq hloc
    · exact absurd heq ht.2
    · have hloc : v =ᶠ[𝓝 t] fun u ↦ x * (L - u) / (M * L) -
          Real.sinh (μ * x) * Real.sinh (μ * (L - u)) / (M * μ * Real.sinh (μ * L)) := by
        filter_upwards [Ioi_mem_nhds hgt] with u hu
        dsimp only [v]; rw [greenK_def, ite_eq_left_iff.mpr fun h ↦ absurd hu.le h]
      have hd1 : HasDerivAt (fun u ↦ x * (L - u) / (M * L)) (-x / (M * L)) t :=
        ((((hasDerivAt_id' t).const_sub L).const_mul x).div_const (M * L)).congr_deriv (by ring)
      have hd2 : HasDerivAt (fun u ↦
          Real.sinh (μ * x) * Real.sinh (μ * (L - u)) / (M * μ * Real.sinh (μ * L)))
          (-(Real.sinh (μ * x) * Real.cosh (μ * (L - t)) / (M * Real.sinh (μ * L)))) t := by
        have hd0 := (((((hasDerivAt_id' t).const_sub L).const_mul μ).sinh).const_mul
          (Real.sinh (μ * x))).div_const (M * μ * Real.sinh (μ * L))
        refine hd0.congr_deriv ?_; field_simp [hM.ne', hμ.ne', hshL.ne']
      have hv't : v' t = -x / (M * L) +
          Real.sinh (μ * x) * Real.cosh (μ * (L - t)) / (M * Real.sinh (μ * L)) := by
        dsimp only [v']; exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hgt)
      rw [hv't]
      exact ((hd1.sub hd2).congr_deriv (by ring)).congr_of_eventuallyEq hloc
  obtain ⟨hv_c1, hv_dw1⟩ :=
    contDiffOn_one_of_hasDerivAt_off_singleton hL hx hv_cont hv'_cont hv_deriv
  let v'' : ℝ → ℝ := fun t ↦ -greenM M L x t
  have hv''_cont : ContinuousOn v'' (Icc 0 L) :=
    (((continuous_uncurry_greenM M L).comp (Continuous.prodMk_right x)).neg).continuousOn
  have hv'_deriv : ∀ t ∈ Ioo 0 L \ {x}, HasDerivAt v' (v'' t) t := fun t ht ↦ by
    rcases lt_trichotomy t x with hlt | heq | hgt
    · have hloc : v' =ᶠ[𝓝 t] fun u ↦ (L - x) / (M * L) -
          Real.cosh (μ * u) * Real.sinh (μ * (L - x)) / (M * Real.sinh (μ * L)) := by
        filter_upwards [Iio_mem_nhds hlt] with u hu
        dsimp only [v']; exact ite_eq_left_iff.mpr fun h ↦ absurd hu.le h
      have hd0 := ((hasDerivAt_const t ((L - x) / (M * L))).sub
        (((((hasDerivAt_id' t).const_mul μ).cosh).mul_const
          (Real.sinh (μ * (L - x)))).div_const (M * Real.sinh (μ * L))))
      refine (hd0.congr_deriv ?_).congr_of_eventuallyEq hloc
      dsimp only [v'']
      rw [greenM_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hlt)]
      change _ = -(Real.sinh (μ * t) * Real.sinh (μ * (L - x)) / (μ * Real.sinh (μ * L)))
      rw [← hμ_sq]; field_simp [hμ.ne', hshL.ne']; ring
    · exact absurd heq ht.2
    · have hloc : v' =ᶠ[𝓝 t] fun u ↦ -x / (M * L) +
          Real.sinh (μ * x) * Real.cosh (μ * (L - u)) / (M * Real.sinh (μ * L)) := by
        filter_upwards [Ioi_mem_nhds hgt] with u hu
        dsimp only [v']; exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hu)
      have hd0 := ((hasDerivAt_const t (-x / (M * L))).add
        ((((((hasDerivAt_id' t).const_sub L).const_mul μ).cosh).const_mul
          (Real.sinh (μ * x))).div_const (M * Real.sinh (μ * L))))
      refine (hd0.congr_deriv ?_).congr_of_eventuallyEq hloc
      dsimp only [v'']
      rw [greenM_def, ite_eq_left_iff.mpr fun h ↦ absurd hgt.le h]
      change _ = -(Real.sinh (μ * x) * Real.sinh (μ * (L - t)) / (μ * Real.sinh (μ * L)))
      rw [← hμ_sq]; field_simp [hμ.ne', hshL.ne']; ring
  obtain ⟨hv'_c1, hv'_dw1⟩ :=
    contDiffOn_one_of_hasDerivAt_off_singleton hL hx hv'_cont hv''_cont hv'_deriv
  have hv_c2 : ContDiffOn ℝ 2 v (Icc 0 L) := by
    refine (contDiffOn_nat_succ_iff_contDiffOn_one_iteratedDerivWithin (n := 1)
      (uniqueDiffOn_Icc hL)).mpr ⟨hv_c1, ?_⟩
    rw [iteratedDerivWithin_one]; exact hv'_c1.congr hv_dw1
  have hv_d0 : InDomainD0 L v := by
    rw [inDomainD0_iff]
    refine ⟨MemW21Icc.of_contDiffOn hL.le hv_c2, ?_, ?_⟩
    · dsimp only [v]; rw [greenK_symm, greenK_eq_sub_div, green0_zero_left L hx,
        greenM_zero_left M L hx, sub_zero, zero_div]
    · dsimp only [v]; rw [greenK_symm, greenK_eq_sub_div, green0_right_left L hx,
        greenM_right_left M L hx, sub_zero, zero_div]
  have hop_eq : EqOn (opKM M L v) (green0 L x) (Icc 0 L) := fun t ht ↦ by
    have hd2 : iteratedDerivWithin 2 v (Icc 0 L) t = -greenM M L x t := by
      rw [iteratedDerivWithin_succ (n := 1), iteratedDerivWithin_one,
        hv_dw1.eventuallyEq_nhdsWithin.derivWithin_eq (hv_dw1 ht), hv'_dw1 ht]
    rw [opKM_apply, hd2]
    dsimp only [v]
    rw [greenK_eq_sub_div]
    field_simp [hM.ne']; ring
  have hrep := eq_greenMOp_opKM hL hM hv_d0 hs
  dsimp only [v] at hrep
  rw [hrep, greenMOp_apply, greenKConv_def]
  refine (intervalIntegral.integral_congr fun t ht ↦ ?_).symm
  rw [uIcc_of_le hL.le] at ht
  rw [hop_eq ht, greenM_symm M L t s, mul_comm]

/-- Vanishing of `greenK` at `x = 0` for `s ∈ [0, L]`. -/
theorem greenK_zero_left (M L : ℝ) {s : ℝ} (hs : s ∈ Icc 0 L) : greenK M L 0 s = 0 := by
  rw [greenK_eq_sub_div, green0_zero_left L hs, greenM_zero_left M L hs, sub_zero, zero_div]

/-- Vanishing of `greenK` at `x = L` for `s ∈ [0, L]`. -/
theorem greenK_right_left (M L : ℝ) {s : ℝ} (hs : s ∈ Icc 0 L) : greenK M L L s = 0 := by
  rw [greenK_eq_sub_div, green0_right_left L hs, greenM_right_left M L hs, sub_zero, zero_div]

/-- Nonnegativity `0 ≤ G(x, s)` on `[0, L] × [0, L]` (`0 < M`, `0 < L`). -/
theorem greenK_nonneg {M L x s : ℝ} (hM : 0 < M) (hL : 0 < L)
    (hx : x ∈ Icc 0 L) (hs : s ∈ Icc 0 L) :
    0 ≤ greenK M L x s := by
  rw [← greenKConv_eq_greenK hM hL hx hs, greenKConv_def]
  exact intervalIntegral.integral_nonneg hL.le fun t ht ↦
    mul_nonneg (green0_nonneg hL hx ht) (greenM_nonneg hL hM ht hs)

/-- Strict interior positivity `0 < G(x, s)` on `(0, L) × (0, L)` (`0 < M`, `0 < L`). -/
theorem greenK_pos {M L x s : ℝ} (hM : 0 < M) (hL : 0 < L)
    (hx : x ∈ Ioo 0 L) (hs : s ∈ Ioo 0 L) :
    0 < greenK M L x s := by
  rw [← greenKConv_eq_greenK hM hL (Ioo_subset_Icc_self hx) (Ioo_subset_Icc_self hs),
    greenKConv_def, ← green0Op_apply]
  have hf_cont : ContinuousOn (fun t ↦ greenM M L t s) (Icc 0 L) :=
    ((continuous_uncurry_greenM M L).comp (Continuous.prodMk_left s)).continuousOn
  have hf_int : 0 < ∫ t in (0 : ℝ)..L, greenM M L t s := by
    have heq : ∫ t in (0 : ℝ)..L, greenM M L t s = ∫ t in (0 : ℝ)..L, greenM M L s t :=
      intervalIntegral.integral_congr fun t _ ↦ greenM_symm M L t s
    rw [heq, integral_greenM_right hL hM (Ioo_subset_Icc_self hs), ← melanTheta_def]
    exact div_pos (melanTheta_pos hM hs)
      (mul_pos hM (Real.sinh_pos_iff.mpr (mul_pos (Real.sqrt_pos.mpr hM) hL)))
  exact green0Op_pos_of_nonneg hL hf_cont.integrableOn_Icc
    (fun t ht ↦ greenM_nonneg hL hM ht (Ioo_subset_Icc_self hs)) hf_int hx

/-- Exact row integral
`∫₀^L G(x, s) ds = (L x - x²) / (2 M) - θ(x) / (M² sinh(√M L))` on `[0, L]` (`0 < M`, `0 < L`). -/
theorem integral_greenK_right {M L x : ℝ} (hM : 0 < M) (hL : 0 < L) (hx : x ∈ Icc 0 L) :
    ∫ s in 0..L, greenK M L x s =
      (L * x - x ^ 2) / (2 * M) - melanTheta M L x / (M ^ 2 * Real.sinh (√M * L)) := by
  have heq : EqOn (greenK M L x) (fun s ↦ (green0 L x s - greenM M L x s) / M) (uIcc 0 L) :=
    fun s _ ↦ greenK_eq_sub_div M L x s
  have hc0 : IntervalIntegrable (green0 L x) volume 0 L :=
    ((continuous_uncurry_green0 L).comp (Continuous.prodMk_right x)).intervalIntegrable 0 L
  have hcM : IntervalIntegrable (greenM M L x) volume 0 L :=
    ((continuous_uncurry_greenM M L).comp (Continuous.prodMk_right x)).intervalIntegrable 0 L
  rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_div,
    intervalIntegral.integral_sub hc0 hcM, integral_green0_right hL hx,
    integral_greenM_right hL hM hx, ← melanTheta_def]
  have hsh : Real.sinh (√M * L) ≠ 0 :=
    (Real.sinh_pos_iff.mpr (mul_pos (Real.sqrt_pos.mpr hM) hL)).ne'
  field_simp [hM.ne', hsh]

/-- Midpoint maximization `∫₀^L G(x, s) ds ≤ ∫₀^L G(L / 2, s) ds` for `x ∈ [0, L]`
(`0 < M`, `0 < L`). -/
theorem integral_greenK_right_le_mid {M L x : ℝ} (hM : 0 < M) (hL : 0 < L) (hx : x ∈ Icc 0 L) :
    ∫ s in 0..L, greenK M L x s ≤ ∫ s in 0..L, greenK M L (L / 2) s := by
  set μ := √M
  have hμ : 0 < μ := Real.sqrt_pos.mpr hM
  have hμ_sq : μ ^ 2 = M := Real.sq_sqrt hM.le
  have hsh : 0 < Real.sinh (μ * L) := Real.sinh_pos_iff.mpr (mul_pos hμ hL)
  have hmid : L / 2 ∈ Icc 0 L := ⟨by linarith, by linarith⟩
  let g : ℝ → ℝ := fun t ↦
    (L * t - t ^ 2) / (2 * M) - melanTheta M L t / (M ^ 2 * Real.sinh (μ * L))
  let g' : ℝ → ℝ := fun t ↦
    (L - 2 * t) / (2 * M) -
      μ * (Real.cosh (μ * (L - t)) - Real.cosh (μ * t)) / (M ^ 2 * Real.sinh (μ * L))
  have hg_deriv : ∀ t, HasDerivAt g (g' t) t := fun t ↦ by
    have hd1 : HasDerivAt (fun u ↦ (L * u - u ^ 2) / (2 * M)) ((L - 2 * t) / (2 * M)) t :=
      (((((hasDerivAt_id' t).const_mul L).sub (hasDerivAt_pow 2 t))).div_const
        (2 * M)).congr_deriv (by push_cast; ring)
    have hd2 : HasDerivAt (fun u ↦ melanTheta M L u / (M ^ 2 * Real.sinh (μ * L)))
        (μ * (Real.cosh (μ * (L - t)) - Real.cosh (μ * t)) /
          (M ^ 2 * Real.sinh (μ * L))) t := by
      change HasDerivAt (fun u ↦ (Real.sinh (μ * L) - Real.sinh (μ * (L - u)) -
        Real.sinh (μ * u)) / (M ^ 2 * Real.sinh (μ * L))) _ t
      have hda := (((hasDerivAt_id' t).const_sub L).const_mul μ).sinh
      have hdb := ((hasDerivAt_id' t).const_mul μ).sinh
      exact ((((hasDerivAt_const t (Real.sinh (μ * L))).sub hda).sub hdb).div_const _).congr_deriv
        (by ring)
    exact hd1.sub hd2
  have hg'_deriv : ∀ t, HasDerivAt g' (-melanTheta M L t / (M * Real.sinh (μ * L))) t := fun t ↦ by
    have hd1 : HasDerivAt (fun u ↦ (L - 2 * u) / (2 * M)) (-1 / M) t :=
      ((((hasDerivAt_id' t).const_mul 2).const_sub L).div_const (2 * M)).congr_deriv
        (by field_simp [hM.ne'])
    have hd2 : HasDerivAt (fun u ↦
        μ * (Real.cosh (μ * (L - u)) - Real.cosh (μ * u)) / (M ^ 2 * Real.sinh (μ * L)))
        ((-Real.sinh (μ * (L - t)) - Real.sinh (μ * t)) / (M * Real.sinh (μ * L))) t := by
      have hda := (((hasDerivAt_id' t).const_sub L).const_mul μ).cosh
      have hdb := ((hasDerivAt_id' t).const_mul μ).cosh
      have hd0 := (((hda.sub hdb).const_mul μ).div_const (M ^ 2 * Real.sinh (μ * L)))
      refine hd0.congr_deriv ?_
      rw [← hμ_sq]; field_simp [hμ.ne', hsh.ne']
    refine (hd1.sub hd2).congr_deriv ?_
    rw [melanTheta_def]; change _ = -(Real.sinh (μ * L) - Real.sinh (μ * (L - t)) -
      Real.sinh (μ * t)) / (M * Real.sinh (μ * L))
    field_simp [hM.ne', hsh.ne']; ring
  have hg'_anti : AntitoneOn g' (Icc 0 L) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 L)
      (fun t _ ↦ (hg'_deriv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hg'_deriv t).hasDerivWithinAt)
      (fun t ht ↦ div_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (melanTheta_nonneg (interior_subset ht))) (by positivity))
  have hg'_mid : g' (L / 2) = 0 := by
    dsimp only [g']; rw [show L - L / 2 = L / 2 by ring]; ring
  rw [integral_greenK_right hM hL hx, integral_greenK_right hM hL hmid]
  change g x ≤ g (L / 2)
  rcases le_total x (L / 2) with hle | hge
  · refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 (L / 2))
      (fun t _ ↦ (hg_deriv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hg_deriv t).hasDerivWithinAt)
      (fun t ht ↦ ?_) ⟨hx.1, hle⟩ ⟨hmid.1, le_rfl⟩ hle
    have ht0 : t ∈ Icc 0 (L / 2) := interior_subset ht
    rw [← hg'_mid]
    exact hg'_anti ⟨ht0.1, ht0.2.trans hmid.2⟩ hmid ht0.2
  · refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc (L / 2) L)
      (fun t _ ↦ (hg_deriv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hg_deriv t).hasDerivWithinAt)
      (fun t ht ↦ ?_) ⟨le_rfl, hmid.2⟩ ⟨hge, hx.2⟩ hge
    have ht0 : t ∈ Icc (L / 2) L := interior_subset ht
    rw [← hg'_mid]
    exact hg'_anti hmid ⟨hmid.1.trans ht0.1, ht0.2⟩ ht0.1

/-- Exact midpoint row integral
`∫₀^L G(L / 2, s) ds = L² / (8 M) + 2 sinh(√M L / 2) / (M² sinh(√M L)) - 1 / M²`
(`0 < M`, `0 < L`). -/
theorem integral_greenK_right_mid {M L : ℝ} (hM : 0 < M) (hL : 0 < L) :
    ∫ s in 0..L, greenK M L (L / 2) s =
      L ^ 2 / (8 * M) + 2 * Real.sinh (√M * L / 2) / (M ^ 2 * Real.sinh (√M * L)) - 1 / M ^ 2 := by
  have hmid : L / 2 ∈ Icc 0 L := ⟨by linarith, by linarith⟩
  rw [integral_greenK_right hM hL hmid, melanTheta_def]
  have hsh : Real.sinh (√M * L) ≠ 0 :=
    (Real.sinh_pos_iff.mpr (mul_pos (Real.sqrt_pos.mpr hM) hL)).ne'
  rw [show √M * (L - L / 2) = √M * L / 2 by ring, show √M * (L / 2) = √M * L / 2 by ring]
  field_simp [hM.ne', hsh]; ring

/-- Supremum of `x ↦ ∫₀^L G(x, s) ds` over `[0, L]` (`0 < M`, `0 < L`). -/
theorem sSup_integral_greenK_right {M L : ℝ} (hM : 0 < M) (hL : 0 < L) :
    sSup ((fun x ↦ ∫ s in 0..L, greenK M L x s) '' Icc 0 L) =
      L ^ 2 / (8 * M) + 2 * Real.sinh (√M * L / 2) / (M ^ 2 * Real.sinh (√M * L)) - 1 / M ^ 2 := by
  let g : ℝ → ℝ := fun x ↦ ∫ s in 0..L, greenK M L x s
  have hmid : L / 2 ∈ Icc 0 L := ⟨by linarith, by linarith⟩
  have hg_cont : ContinuousOn g (Icc 0 L) := by
    refine ContinuousOn.congr ?_ fun x hx ↦ integral_greenK_right hM hL hx
    have h1 : ContinuousOn (fun x ↦ (L * x - x ^ 2) / (2 * M)) (Icc 0 L) :=
      (((continuous_const.mul continuous_id).sub (continuous_id.pow 2)).div_const _).continuousOn
    have h2 : ContinuousOn (fun x ↦ melanTheta M L x / (M ^ 2 * Real.sinh (√M * L))) (Icc 0 L) := by
      simp only [melanTheta_def]
      exact (((continuous_const.sub (Real.continuous_sinh.comp
        (continuous_const.mul (continuous_const.sub continuous_id)))).sub
        (Real.continuous_sinh.comp (continuous_const.mul continuous_id))).div_const _).continuousOn
    exact h1.sub h2
  have hbdd : BddAbove (g '' Icc 0 L) := (isCompact_Icc.image_of_continuousOn hg_cont).bddAbove
  have hne : (g '' Icc 0 L).Nonempty := ⟨g (L / 2), L / 2, hmid, rfl⟩
  rw [← integral_greenK_right_mid hM hL]
  exact le_antisymm
    (csSup_le hne fun _ ⟨x, hx, hy⟩ ↦ hy ▸ integral_greenK_right_le_mid hM hL hx)
    (le_csSup hbdd ⟨L / 2, hmid, rfl⟩)

/-- Exact double integral `∫₀^L ∫₀^L G(x, s) ds dx = melanZeta M L` (`0 < M`, `0 < L`). -/
theorem double_integral_greenK {M L : ℝ} (hM : 0 < M) (hL : 0 < L) :
    (∫ x in 0..L, ∫ s in 0..L, greenK M L x s) = melanZeta M L := by
  set μ := √M
  have hμ : 0 < μ := Real.sqrt_pos.mpr hM
  have hμ_sq : μ ^ 2 = M := Real.sq_sqrt hM.le
  have hsh : 0 < Real.sinh (μ * L) := Real.sinh_pos_iff.mpr (mul_pos hμ hL)
  have heq : EqOn (fun x ↦ ∫ s in 0..L, greenK M L x s)
      (fun x ↦ (L * x - x ^ 2) / (2 * M) -
        melanTheta M L x / (M ^ 2 * Real.sinh (μ * L))) (uIcc 0 L) := fun x hx ↦ by
    rw [uIcc_of_le hL.le] at hx
    exact integral_greenK_right hM hL hx
  rw [intervalIntegral.integral_congr heq]
  let F : ℝ → ℝ := fun x ↦
    (L * x ^ 2 / 2 - x ^ 3 / 3) / (2 * M) -
      (Real.sinh (μ * L) * x + Real.cosh (μ * (L - x)) / μ - Real.cosh (μ * x) / μ) /
        (M ^ 2 * Real.sinh (μ * L))
  have hderiv : ∀ x, HasDerivAt F
      ((L * x - x ^ 2) / (2 * M) - melanTheta M L x / (M ^ 2 * Real.sinh (μ * L))) x := fun x ↦ by
    have hd1 : HasDerivAt (fun t ↦ (L * t ^ 2 / 2 - t ^ 3 / 3) / (2 * M))
        ((L * x - x ^ 2) / (2 * M)) x := by
      have hd0 := (((((hasDerivAt_pow 2 x).const_mul L).div_const 2).sub
        ((hasDerivAt_pow 3 x).div_const 3))).div_const (2 * M)
      exact hd0.congr_deriv (by push_cast; ring)
    have hd2 : HasDerivAt (fun t ↦
        (Real.sinh (μ * L) * t + Real.cosh (μ * (L - t)) / μ - Real.cosh (μ * t) / μ) /
          (M ^ 2 * Real.sinh (μ * L)))
        (melanTheta M L x / (M ^ 2 * Real.sinh (μ * L))) x := by
      have hda := (hasDerivAt_id' x).const_mul (Real.sinh (μ * L))
      have hdb := ((((hasDerivAt_id' x).const_sub L).const_mul μ).cosh).div_const μ
      have hdc := (((hasDerivAt_id' x).const_mul μ).cosh).div_const μ
      have hd0 := ((hda.add hdb).sub hdc).div_const (M ^ 2 * Real.sinh (μ * L))
      refine hd0.congr_deriv ?_
      rw [melanTheta_def]; change _ = (Real.sinh (μ * L) - Real.sinh (μ * (L - x)) -
        Real.sinh (μ * x)) / (M ^ 2 * Real.sinh (μ * L))
      field_simp [hμ.ne', hM.ne', hsh.ne']; ring
    exact hd1.sub hd2
  have hcont_rhs : Continuous (fun x ↦ (L * x - x ^ 2) / (2 * M) -
      melanTheta M L x / (M ^ 2 * Real.sinh (μ * L))) := by
    simp only [melanTheta_def]
    exact (((continuous_const.mul continuous_id).sub (continuous_id.pow 2)).div_const _).sub
      ((((continuous_const.sub (Real.continuous_sinh.comp
        (continuous_const.mul (continuous_const.sub continuous_id)))).sub
        (Real.continuous_sinh.comp (continuous_const.mul continuous_id)))).div_const _)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hderiv x)
    (hcont_rhs.intervalIntegrable 0 L)]
  dsimp only [F]
  rw [melanZeta_def]
  change (L * L ^ 2 / 2 - L ^ 3 / 3) / (2 * M) -
      (Real.sinh (μ * L) * L + Real.cosh (μ * (L - L)) / μ - Real.cosh (μ * L) / μ) /
        (M ^ 2 * Real.sinh (μ * L)) -
      ((L * 0 ^ 2 / 2 - 0 ^ 3 / 3) / (2 * M) -
        (Real.sinh (μ * L) * 0 + Real.cosh (μ * (L - 0)) / μ - Real.cosh (μ * 0) / μ) /
          (M ^ 2 * Real.sinh (μ * L))) =
    ((μ * L) ^ 3 * Real.sinh (μ * L) + 24 * (Real.cosh (μ * L) - 1) -
        12 * (μ * L) * Real.sinh (μ * L)) /
      (12 * M ^ 2 * μ * Real.sinh (μ * L))
  simp only [sub_self, sub_zero, mul_zero, Real.cosh_zero]
  rw [← hμ_sq]
  field_simp [hμ.ne', hsh.ne']; ring

/-- Integral operator `(G p)(x) = ∫₀^L G(x, s) p(s) ds` associated with `K y = y'''' - M y''`. -/
noncomputable def greenKOp (M L : ℝ) (p : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ s in 0..L, greenK M L x s * p s

/-- Definitional unfolding of `greenKOp`. -/
theorem greenKOp_def (M L : ℝ) (p : ℝ → ℝ) :
    greenKOp M L p = fun x ↦ ∫ s in 0..L, greenK M L x s * p s := by
  rfl

/-- Pointwise evaluation of `greenKOp`. -/
@[simp, grind =]
theorem greenKOp_apply (M L : ℝ) (p : ℝ → ℝ) (x : ℝ) :
    greenKOp M L p x = ∫ s in 0..L, greenK M L x s * p s := by
  rfl

private lemma integrableOn_prod_mul_snd {L : ℝ} (hL : 0 ≤ L) {g : ℝ × ℝ → ℝ}
    (hg : ContinuousOn g (Icc 0 L ×ˢ Icc 0 L)) {f : ℝ → ℝ} (hf : IntegrableOn f (Icc 0 L)) :
    IntegrableOn (fun q : ℝ × ℝ ↦ g q * f q.2) (uIoc 0 L ×ˢ uIoc 0 L) := by
  have h1 : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Icc 0 L) := continuousOn_const.integrableOn_Icc
  have hprod0 : Integrable (fun q : ℝ × ℝ ↦ (1 : ℝ) * f q.2)
      ((volume.restrict (Icc 0 L)).prod (volume.restrict (Icc 0 L))) := h1.mul_prod hf
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod] at hprod0
  have hprod1 : IntegrableOn (fun q : ℝ × ℝ ↦ f q.2) (Icc 0 L ×ˢ Icc 0 L) := by
    simpa only [IntegrableOn, one_mul] using hprod0
  have hprod2 : IntegrableOn (fun q : ℝ × ℝ ↦ g q * f q.2) (Icc 0 L ×ˢ Icc 0 L) :=
    hprod1.continuousOn_mul hg (isCompact_Icc.prod isCompact_Icc)
  refine hprod2.mono_set ?_
  rw [uIoc_of_le hL]
  exact Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self

/-- Operator composition `greenKOp M L p x = green0Op L (greenMOp M L p) x` for `x ∈ [0, L]`
and `p ∈ L¹[0, L]` (`0 < M`, `0 < L`). -/
theorem greenKOp_eq_green0Op_greenMOp {M L : ℝ} (hM : 0 < M) (hL : 0 < L) {p : ℝ → ℝ}
    (hp : IntegrableOn p (Icc 0 L)) {x : ℝ} (hx : x ∈ Icc 0 L) :
    greenKOp M L p x = green0Op L (greenMOp M L p) x := by
  rw [greenKOp_apply, green0Op_apply]
  have h1 : ∫ s in 0..L, greenK M L x s * p s =
      ∫ s in 0..L, ∫ t in 0..L, green0 L x t * greenM M L t s * p s := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le hL.le] at hs
    rw [← greenKConv_eq_greenK hM hL hx hs, greenKConv_def, ← intervalIntegral.integral_mul_const]
  have hg_cont : ContinuousOn (fun q : ℝ × ℝ ↦ green0 L x q.1 * greenM M L q.1 q.2)
      (Icc 0 L ×ˢ Icc 0 L) :=
    (((continuous_uncurry_green0 L).comp (Continuous.prodMk_right x).fst').mul
      (continuous_uncurry_greenM M L)).continuousOn
  have hprod : IntegrableOn
      (Function.uncurry fun t s ↦ green0 L x t * greenM M L t s * p s)
      (uIoc 0 L ×ˢ uIoc 0 L) :=
    integrableOn_prod_mul_snd hL.le hg_cont hp
  rw [h1, ← intervalIntegral_intervalIntegral_swap hprod]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  simp_rw [mul_assoc, intervalIntegral.integral_const_mul, ← greenMOp_apply]

private lemma greenKOp_inDomainDK_and_deriv2 {M L : ℝ} (hM : 0 < M) (hL : 0 < L) {p : ℝ → ℝ}
    (hp : IntegrableOn p (Icc 0 L)) :
    InDomainDK L (greenKOp M L p) ∧
      EqOn (iteratedDerivWithin 2 (greenKOp M L p) (Icc 0 L))
        (fun x ↦ -greenMOp M L p x) (Icc 0 L) := by
  let v : ℝ → ℝ := greenMOp M L p
  let u : ℝ → ℝ := green0Op L v
  have hv_d0 : InDomainD0 L v := greenMOp_inDomainD0 hL hM hp
  obtain ⟨hv_w21, hv_0, hv_L⟩ := (inDomainD0_iff).mp hv_d0
  obtain ⟨hv_c1, hv_ac⟩ := (memW21Icc_iff).mp hv_w21
  have hv_int : IntegrableOn v (Icc 0 L) := hv_c1.continuousOn.integrableOn_Icc
  have hu_d0 : InDomainD0 L u := green0Op_inDomainD0 hL hv_int
  obtain ⟨hu_w21, hu_0, hu_L⟩ := (inDomainD0_iff).mp hu_d0
  obtain ⟨hu_c1, _⟩ := (memW21Icc_iff).mp hu_w21
  have hu_ae : ∀ᵐ t ∂volume.restrict (Ioo 0 L), iteratedDerivWithin 2 u (Icc 0 L) t = -v t := by
    filter_upwards [opK0_green0Op_ae hL hv_int] with t ht
    rw [opK0_apply] at ht; linarith
  have hu1_ftc : ∀ x ∈ Icc 0 L, derivWithin u (Icc 0 L) x =
      derivWithin u (Icc 0 L) 0 + ∫ t in (0 : ℝ)..x, -v t := fun x hx ↦ by
    have hftc := hu_w21.integral_deriv2_eq_sub hL.le (left_mem_Icc.mpr hL.le) hx
    have hcongr : ∫ t in (0 : ℝ)..x, iteratedDerivWithin 2 u (Icc 0 L) t =
        ∫ t in (0 : ℝ)..x, -v t := by
      refine intervalIntegral.integral_congr_ae ?_
      have h_ae := (ae_restrict_iff' measurableSet_Ioo).mp hu_ae
      filter_upwards [h_ae, volume.ae_ne 0, volume.ae_ne L] with t ht _ htL hmem
      rw [uIoc_of_le hx.1] at hmem
      exact ht ⟨hmem.1, lt_of_le_of_ne (hmem.2.trans hx.2) htL⟩
    linarith [hftc, hcongr]
  let vp : ℝ → ℝ := fun t ↦ -v (projIcc 0 L hL.le t)
  have hvp_cont : Continuous vp :=
    hv_c1.continuousOn.neg.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      fun t ↦ (projIcc 0 L hL.le t).2
  let U1 : ℝ → ℝ := fun x ↦ derivWithin u (Icc 0 L) 0 + ∫ t in (0 : ℝ)..x, vp t
  have hU1_deriv : ∀ x, HasDerivAt U1 (vp x) x := fun x ↦ by
    have h1 := intervalIntegral.integral_hasDerivAt_right (hvp_cont.intervalIntegrable 0 x)
      (hvp_cont.stronglyMeasurableAtFilter volume (𝓝 x)) hvp_cont.continuousAt
    exact h1.const_add (derivWithin u (Icc 0 L) 0)
  have hU1_c1 : ContDiff ℝ 1 U1 := contDiff_one_iff_deriv.mpr
    ⟨fun x ↦ (hU1_deriv x).differentiableAt, (funext fun x ↦ (hU1_deriv x).deriv) ▸ hvp_cont⟩
  have hEq_U1 : EqOn U1 (derivWithin u (Icc 0 L)) (Icc 0 L) := fun x hx ↦ by
    have hcongr : ∫ t in (0 : ℝ)..x, vp t = ∫ t in (0 : ℝ)..x, -v t :=
      intervalIntegral.integral_congr fun t ht ↦ by
        rw [uIcc_of_le hx.1] at ht
        simp only [vp, projIcc_of_mem hL.le ⟨ht.1, ht.2.trans hx.2⟩]
    dsimp only [U1]; rw [hcongr, ← hu1_ftc x hx]
  have hu2_eq : EqOn (iteratedDerivWithin 2 u (Icc 0 L)) (fun x ↦ -v x) (Icc 0 L) := fun x hx ↦ by
    rw [iteratedDerivWithin_succ (n := 1), iteratedDerivWithin_one,
      hEq_U1.symm.eventuallyEq_nhdsWithin.derivWithin_eq (hEq_U1 hx).symm,
      ((hU1_deriv x).hasDerivWithinAt).derivWithin (uniqueDiffOn_Icc hL x hx)]
    simp only [vp, projIcc_of_mem hL.le hx]
  have hu1_c2 : ContDiffOn ℝ 2 (derivWithin u (Icc 0 L)) (Icc 0 L) := by
    refine (contDiffOn_nat_succ_iff_contDiffOn_one_iteratedDerivWithin (n := 1)
      (uniqueDiffOn_Icc hL)).mpr ⟨hU1_c1.contDiffOn.congr hEq_U1.symm, ?_⟩
    refine hv_c1.neg.congr (fun x hx ↦ ?_)
    have h2 := hu2_eq hx; dsimp only at h2 ⊢
    rwa [iteratedDerivWithin_one, ← iteratedDerivWithin_one (f := u),
      ← iteratedDerivWithin_succ (n := 1)]
  have hu_c3 : ContDiffOn ℝ 3 u (Icc 0 L) := by
    have hu_c2 : ContDiffOn ℝ 2 u (Icc 0 L) := by
      refine (contDiffOn_nat_succ_iff_contDiffOn_one_iteratedDerivWithin (n := 1)
        (uniqueDiffOn_Icc hL)).mpr ⟨hu_c1, ?_⟩
      rw [iteratedDerivWithin_one]; exact hu1_c2.of_le (by norm_num)
    refine (contDiffOn_nat_succ_iff_contDiffOn_one_iteratedDerivWithin (n := 2)
      (uniqueDiffOn_Icc hL)).mpr ⟨hu_c2, hv_c1.neg.congr hu2_eq⟩
  have hu3_eq : EqOn (iteratedDerivWithin 3 u (Icc 0 L))
      (derivWithin (fun x ↦ -v x) (Icc 0 L)) (Icc 0 L) := fun x hx ↦ by
    rw [iteratedDerivWithin_succ (n := 2)]
    exact hu2_eq.eventuallyEq_nhdsWithin.derivWithin_eq (hu2_eq hx)
  have hv_neg_ac : AbsolutelyContinuousOnInterval (derivWithin (fun x ↦ -v x) (Icc 0 L)) 0 L :=
    ((memW21Icc_iff).mp hv_w21.neg).2
  have hu_w41 : MemW41Icc L u := (memW41Icc_iff).mpr ⟨hu_c3, by
    refine hv_neg_ac.congr ?_
    rw [uIcc_of_le hL.le]; exact hu3_eq.symm⟩
  have hu_dk : InDomainDK L u := (inDomainDK_iff).mpr
    ⟨hu_w41, (isNavierBC_iff).mpr ⟨hu_0, hu_L,
      by rw [hu2_eq (left_mem_Icc.mpr hL.le)]; dsimp only; rw [hv_0, neg_zero],
      by rw [hu2_eq (right_mem_Icc.mpr hL.le)]; dsimp only; rw [hv_L, neg_zero]⟩⟩
  have heq_uk : EqOn u (greenKOp M L p) (Icc 0 L) :=
    fun x hx ↦ (greenKOp_eq_green0Op_greenMOp hM hL hp hx).symm
  exact ⟨hu_dk.congr hL.le heq_uk,
    fun x hx ↦ (iteratedDerivWithin_congr heq_uk.symm hx).trans (hu2_eq hx)⟩

/-- For `p ∈ L¹[0, L]` (`0 < M`, `0 < L`), `greenKOp M L p` belongs to `InDomainDK L`. -/
theorem greenKOp_inDomainDK {M L : ℝ} (hM : 0 < M) (hL : 0 < L) {p : ℝ → ℝ}
    (hp : IntegrableOn p (Icc 0 L)) :
    InDomainDK L (greenKOp M L p) :=
  (greenKOp_inDomainDK_and_deriv2 hM hL hp).1

/-- Exact second derivative `iteratedDerivWithin 2 (greenKOp M L p) (Icc 0 L) x = -greenMOp M L p x`
on `[0, L]` for `p ∈ L¹[0, L]` (`0 < M`, `0 < L`). -/
theorem iteratedDerivWithin_two_greenKOp {M L : ℝ} (hM : 0 < M) (hL : 0 < L) {p : ℝ → ℝ}
    (hp : IntegrableOn p (Icc 0 L)) {x : ℝ} (hx : x ∈ Icc 0 L) :
    iteratedDerivWithin 2 (greenKOp M L p) (Icc 0 L) x = -greenMOp M L p x :=
  (greenKOp_inDomainDK_and_deriv2 hM hL hp).2 hx

private lemma iteratedDerivWithin_four_eq_two_of_two {L : ℝ} {u : ℝ → ℝ} {x : ℝ}
    (hx : x ∈ Ioo 0 L) :
    iteratedDerivWithin 4 u (Icc 0 L) x =
      iteratedDerivWithin 2 (iteratedDerivWithin 2 u (Icc 0 L)) (Icc 0 L) x := by
  have hloc : iteratedDerivWithin 2 u (Icc 0 L) =ᶠ[𝓝 x] iteratedDeriv 2 u := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with z hz
    exact iteratedDerivWithin_eq_iteratedDeriv_of_mem_Ioo 2 u hz
  rw [iteratedDerivWithin_eq_iteratedDeriv_of_mem_Ioo 4 u hx,
    iteratedDerivWithin_eq_iteratedDeriv_of_mem_Ioo 2 _ hx]
  have hloc1 : deriv (iteratedDerivWithin 2 u (Icc 0 L)) =ᶠ[𝓝 x] deriv (iteratedDeriv 2 u) :=
    hloc.deriv
  rw [show (4 : ℕ) = 3 + 1 from rfl, iteratedDeriv_succ,
    show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ,
    iteratedDeriv_succ (n := 1), iteratedDeriv_succ (n := 1),
    iteratedDeriv_one, iteratedDeriv_one, hloc1.deriv_eq,
    iteratedDeriv_succ (n := 1), iteratedDeriv_one]

/-- Almost-everywhere right inversion `K (G p) = p` on `(0, L)` for `p ∈ L¹[0, L]`
(`0 < M`, `0 < L`). -/
theorem opK_greenKOp_ae {M L : ℝ} (hM : 0 < M) (hL : 0 < L) {p : ℝ → ℝ}
    (hp : IntegrableOn p (Icc 0 L)) :
    ∀ᵐ x ∂volume.restrict (Ioo 0 L), opK M L (greenKOp M L p) x = p x := by
  have hd2_eq : EqOn (iteratedDerivWithin 2 (greenKOp M L p) (Icc 0 L))
      (fun t ↦ -greenMOp M L p t) (Icc 0 L) :=
    fun t ht ↦ iteratedDerivWithin_two_greenKOp hM hL hp ht
  filter_upwards [opKM_greenMOp_ae hL hM hp, ae_restrict_mem measurableSet_Ioo] with x hx_km hx
  have hxIcc : x ∈ Icc 0 L := Ioo_subset_Icc_self hx
  rw [opK_apply, iteratedDerivWithin_four_eq_two_of_two hx,
    iteratedDerivWithin_congr hd2_eq hxIcc, iteratedDerivWithin_neg_Icc, hd2_eq hxIcc, ← hx_km,
    opKM_apply]
  ring

/-- Exact representation `y(x) = greenKOp M L (opK M L y) x` for `y ∈ InDomainDK L` and
`x ∈ [0, L]` (`0 < M`, `0 < L`). -/
theorem eq_greenKOp_opK {M L : ℝ} (hM : 0 < M) (hL : 0 < L) {y : ℝ → ℝ}
    (hy : InDomainDK L y) {x : ℝ} (hx : x ∈ Icc 0 L) :
    y x = greenKOp M L (opK M L y) x := by
  obtain ⟨hy_w41, _⟩ := (inDomainDK_iff).mp hy
  have hv_d0 : InDomainD0 L (opK0 L y) := by
    rw [opK0_def]; exact (hy.inDomainD0_deriv2 hL).neg
  have hopK_int : IntegrableOn (opK M L y) (Icc 0 L) := by
    have h4 := hy_w41.integrableOn_deriv4 hL.le
    have hy2_c1 : ContDiffOn ℝ 1 (iteratedDerivWithin 2 y (Icc 0 L)) (Icc 0 L) :=
      ((memW21Icc_iff).mp (hy_w41.memW21Icc_deriv2 hL)).1
    have h2 : IntegrableOn (fun t ↦ M * iteratedDerivWithin 2 y (Icc 0 L) t) (Icc 0 L) :=
      (hy2_c1.continuousOn.const_mul M).integrableOn_Icc
    exact (h4.sub h2).congr_fun (fun t _ ↦ (opK_apply M L y t).symm) measurableSet_Icc
  have hv_eq : EqOn (opK0 L y) (greenMOp M L (opK M L y)) (Icc 0 L) := fun t ht ↦ by
    rw [eq_greenMOp_opKM hL hM hv_d0 ht, greenMOp_apply, greenMOp_apply,
      intervalIntegral.integral_of_le hL.le, intervalIntegral.integral_of_le hL.le]
    refine setIntegral_congr_ae measurableSet_Ioc ?_
    filter_upwards [volume.ae_ne L] with s hsL hsIoc
    have hsIoo : s ∈ Ioo 0 L := ⟨hsIoc.1, lt_of_le_of_ne hsIoc.2 hsL⟩
    have h_op : opKM M L (opK0 L y) s = opK M L y s := by
      rw [opKM_apply, opK0_apply, opK0_def, iteratedDerivWithin_neg_Icc, opK_apply,
        iteratedDerivWithin_four_eq_two_of_two hsIoo]
      ring
    rw [h_op]
  rw [eq_green0Op_opK0 hL (hy.inDomainD0 hL.le) hx, greenKOp_eq_green0Op_greenMOp hM hL hopK_int hx,
    green0Op_apply, green0Op_apply]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [uIcc_of_le hL.le] at ht
  rw [hv_eq ht]

/-- Weighted spatial integral identity
`∫₀^L (G p)(x) dx = 1 / (2 M) ∫₀^L s (L - s) p(s) ds - 1 / (M² sinh(√M L)) ∫₀^L θ(s) p(s) ds`
for `p ∈ L¹[0, L]` (`0 < M`, `0 < L`). -/
theorem integral_greenKOp {M L : ℝ} (hM : 0 < M) (hL : 0 < L) {p : ℝ → ℝ}
    (hp : IntegrableOn p (Icc 0 L)) :
    (∫ x in 0..L, greenKOp M L p x) =
      1 / (2 * M) * (∫ s in 0..L, s * (L - s) * p s) -
        1 / (M ^ 2 * Real.sinh (√M * L)) * (∫ s in 0..L, melanTheta M L s * p s) := by
  have hprod : IntegrableOn (Function.uncurry fun x s ↦ greenK M L x s * p s)
      (uIoc 0 L ×ˢ uIoc 0 L) :=
    integrableOn_prod_mul_snd hL.le (continuous_uncurry_greenK M L).continuousOn hp
  simp_rw [greenKOp_apply]
  rw [intervalIntegral_intervalIntegral_swap hprod]
  have hcongr : EqOn (fun s ↦ ∫ x in 0..L, greenK M L x s * p s)
      (fun s ↦ 1 / (2 * M) * (s * (L - s) * p s) -
        1 / (M ^ 2 * Real.sinh (√M * L)) * (melanTheta M L s * p s)) (uIcc 0 L) := fun s hs ↦ by
    rw [uIcc_of_le hL.le] at hs; dsimp only
    have hsymm : ∫ x in 0..L, greenK M L x s * p s = (∫ x in 0..L, greenK M L s x) * p s := by
      rw [← intervalIntegral.integral_mul_const]
      exact intervalIntegral.integral_congr fun x _ ↦ by rw [greenK_symm]
    rw [hsymm, integral_greenK_right hM hL hs]; ring
  have hi1 : IntervalIntegrable (fun s ↦ s * (L - s) * p s) volume 0 L :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hL.le).mpr
      (hp.continuousOn_mul (continuous_id.mul (continuous_const.sub continuous_id)).continuousOn
        isCompact_Icc)
  have hi2 : IntervalIntegrable (fun s ↦ melanTheta M L s * p s) volume 0 L := by
    have hct : ContinuousOn (melanTheta M L) (Icc 0 L) := by
      rw [funext fun s ↦ melanTheta_def M L s]
      exact ((continuous_const.sub (Real.continuous_sinh.comp
        (continuous_const.mul (continuous_const.sub continuous_id)))).sub
        (Real.continuous_sinh.comp (continuous_const.mul continuous_id))).continuousOn
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le hL.le).mpr
      (hp.continuousOn_mul hct isCompact_Icc)
  rw [intervalIntegral.integral_congr hcongr,
    intervalIntegral.integral_sub (hi1.const_mul _) (hi2.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

end FourthOrderGreen

end Papers.arxiv_2512_24915

end
