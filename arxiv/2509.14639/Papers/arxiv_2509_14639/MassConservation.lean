module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard Beals, Jacek Szmigielski, "A
   generalization of the beam problem: Connection to multi-component Camassa-Holm dynamics",
   arXiv:2509.14639 (v1), https://arxiv.org/abs/2509.14639. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_14639.GreenPotentials

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Longitudinal Mass Conservation for the `α = 1` Clifford String

This module formalizes Proposition 3.1 of Beals and Szmigielski
(`arXiv:2509.14639v1`): under the `α = 1` Clifford matrix string deformation flow
`\eqref{eq:evolalphaMS}`, the longitudinal mass integral `∫ x, (M(x, t), e₁) dx` (and
equivalently `∫ x, m₁(x, t) dx`) is conserved in time (`mass_conservation_e1`,
`mass_integral_e1_const`).

## Main declarations

* `integral_hasDerivAt_of_compact_supp`, `continuous_bilin`
* `mass_conservation_e1`, `mass_integral_e1_const`

## Source correspondence

* Section 3, Proposition 3.1: `mass_conservation_e1`,
  `mass_integral_e1_const`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2509_14639

open Filter MeasureTheory Metric Set Topology
open scoped Interval

private lemma hasDerivAt_bilin_greenFieldV_self {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] [FiniteDimensional ℝ W] {B : LinearMap.BilinForm ℝ W} {d : ℕ}
    (F : CliffordOrthonormalFrame B d) (i₁ : Fin d) {M : ℝ → W} {R : ℝ}
    (hM_cont : Continuous M) (hsupp : ∀ y ∉ Ioo (-R) R, M y = 0) (x : ℝ) :
    HasDerivAt (fun z ↦ -(1 / 4 : ℝ) * B (greenFieldV F i₁ M z) (greenFieldV F i₁ M z))
      (B (greenFieldV F i₁ M x) (M x)) x := by
  have hcoord_cont : ∀ ν : Fin d, Continuous (fun y ↦ F.basis.repr (M y) ν) := fun ν ↦
    (F.basis.coord ν).continuous_of_finiteDimensional.comp hM_cont
  have hcoord_supp : ∀ ν : Fin d, ∀ y ∉ Ioo (-R) R, F.basis.repr (M y) ν = 0 :=
    fun ν y hy ↦ by rw [hsupp y hy, map_zero]; rfl
  have hsum_deriv : HasDerivAt
      (fun z ↦ ∑ ν : Fin d, if ν = i₁ then (0 : ℝ) else
        -(1 / 4 : ℝ) * (F.sign ν * greenPotentialV (fun y ↦ F.basis.repr (M y) ν) z ^ 2))
      (∑ ν : Fin d, if ν = i₁ then (0 : ℝ) else
        F.sign ν * greenPotentialV (fun y ↦ F.basis.repr (M y) ν) x * F.basis.repr (M x) ν) x := by
    refine HasDerivAt.fun_sum fun ν _ ↦ ?_
    by_cases hν : ν = i₁
    · simp only [hν, ↓reduceIte]; exact hasDerivAt_const x 0
    · simp only [ite_eq_right hν]
      have hv := (hasDerivAt_greenPotentialV (hcoord_cont ν) (hcoord_supp ν) x).pow 2
      exact ((hv.const_mul (F.sign ν)).const_mul (-(1 / 4 : ℝ))).congr_deriv (by ring)
  have hfun_eq : (fun z ↦ -(1 / 4 : ℝ) * B (greenFieldV F i₁ M z) (greenFieldV F i₁ M z)) =
      fun z ↦ ∑ ν : Fin d, if ν = i₁ then (0 : ℝ) else
        -(1 / 4 : ℝ) * (F.sign ν * greenPotentialV (fun y ↦ F.basis.repr (M y) ν) z ^ 2) := by
    ext z
    rw [F.bilin_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    by_cases hν : ν = i₁
    · subst hν; simp [repr_greenFieldV_self]
    · simp only [ite_eq_right hν, repr_greenFieldV_ne F hν, sq]
  rw [hfun_eq]
  refine hsum_deriv.congr_deriv ?_
  rw [F.bilin_eq_sum]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  by_cases hν : ν = i₁
  · subst hν; simp [repr_greenFieldV_self]
  · simp only [ite_eq_right hν, repr_greenFieldV_ne F hν]; ring

private lemma integral_bilin_greenFieldV_eq_zero {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] [FiniteDimensional ℝ W] {B : LinearMap.BilinForm ℝ W} {d : ℕ}
    (F : CliffordOrthonormalFrame B d) (i₁ : Fin d) {M : ℝ → W} {R : ℝ}
    (hR : 0 < R) (hM_cont : Continuous M) (hsupp : ∀ y ∉ Ioo (-R) R, M y = 0) :
    ∫ x, B (greenFieldV F i₁ M x) (M x) = 0 := by
  have hcoord_cont : ∀ ν : Fin d, Continuous (fun y ↦ F.basis.repr (M y) ν) := fun ν ↦
    (F.basis.coord ν).continuous_of_finiteDimensional.comp hM_cont
  have hcoord_supp : ∀ ν : Fin d, ∀ y ∉ Ioo (-R) R, F.basis.repr (M y) ν = 0 :=
    fun ν y hy ↦ by rw [hsupp y hy, map_zero]; rfl
  set G : ℝ → ℝ := fun z ↦ -(1 / 4 : ℝ) * B (greenFieldV F i₁ M z) (greenFieldV F i₁ M z)
  have hderiv : ∀ x ∈ uIcc (-R) R, HasDerivAt G (B (greenFieldV F i₁ M x) (M x)) x :=
    fun x _ ↦ hasDerivAt_bilin_greenFieldV_self F i₁ hM_cont hsupp x
  have hcont_g : Continuous (fun x ↦ B (greenFieldV F i₁ M x) (M x)) := by
    have heq : (fun x ↦ B (greenFieldV F i₁ M x) (M x)) = fun x ↦
        ∑ ν : Fin d, if ν = i₁ then (0 : ℝ) else
          F.sign ν * greenPotentialV (fun y ↦ F.basis.repr (M y) ν) x *
            F.basis.repr (M x) ν := by
      ext x
      rw [F.bilin_eq_sum]
      refine Finset.sum_congr rfl fun ν _ ↦ ?_
      by_cases hν : ν = i₁
      · subst hν; simp [repr_greenFieldV_self]
      · simp only [ite_eq_right hν, repr_greenFieldV_ne F hν]; ring
    rw [heq]
    refine continuous_sum_univ fun ν ↦ ?_
    by_cases hν : ν = i₁
    · simp only [hν, ↓reduceIte]; exact continuous_const
    · simp only [ite_eq_right hν]
      have hv_cont : Continuous (greenPotentialV (fun y ↦ F.basis.repr (M y) ν)) :=
        continuous_iff_continuousAt.mpr fun x ↦
          (hasDerivAt_greenPotentialV (hcoord_cont ν) (hcoord_supp ν) x).continuousAt
      exact (continuous_const.mul hv_cont).mul (hcoord_cont ν)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (hcont_g.intervalIntegrable (-R) R)
  have hGR : G R = G (-R) := by
    simp only [G]
    congr 1
    rw [F.bilin_eq_sum, F.bilin_eq_sum]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    by_cases hν : ν = i₁
    · subst hν; simp [repr_greenFieldV_self]
    · rw [repr_greenFieldV_ne F hν, repr_greenFieldV_ne F hν,
        greenPotentialV_tail_right hR (hcoord_supp ν) le_rfl,
        greenPotentialV_tail_left hR (hcoord_supp ν) le_rfl]
      ring
  rw [integral_eq_intervalIntegral_Ioo hR (fun x hx ↦ by rw [hsupp x hx, map_zero]),
    hftc, hGR, sub_self]

private lemma integral_deriv_greenPotentialU_mul_eq_zero {m₁ : ℝ → ℝ} {R : ℝ}
    (hR : 0 < R) (hm : Continuous m₁) (hsupp : ∀ y ∉ Ioo (-R) R, m₁ y = 0) :
    ∫ x, deriv (greenPotentialU m₁) x * m₁ x = 0 := by
  set u := greenPotentialU m₁
  set u' := deriv u
  set G : ℝ → ℝ := fun x ↦ (1 / 4 : ℝ) * (u' x ^ 2 - 4 * u x ^ 2)
  have hderiv : ∀ x ∈ uIcc (-R) R, HasDerivAt G (u' x * m₁ x) x := fun x _ ↦
    (((hasDerivAt_deriv_greenPotentialU hm hsupp x).pow 2).sub
      (((hasDerivAt_greenPotentialU hm hsupp x).congr_deriv
        (hasDerivAt_greenPotentialU hm hsupp x).deriv.symm |>.pow 2).const_mul 4)).const_mul
      (1 / 4 : ℝ) |>.congr_deriv (by ring)
  have hu'_cont : Continuous u' := continuous_iff_continuousAt.mpr fun x ↦
    (hasDerivAt_deriv_greenPotentialU hm hsupp x).continuousAt
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((hu'_cont.mul hm).intervalIntegrable (-R) R)
  have hR_val : u' R = -2 * u R := by
    set M : ℝ := max |R| R + 1
    have hRM : R < M := by linarith [le_max_right |R| R]
    have hxM : R ∈ Ioo (-M) M := abs_lt.mp (by linarith [le_max_left |R| R])
    change deriv (greenPotentialU m₁) R = -2 * greenPotentialU m₁ R
    rw [greenPotentialU_deriv_eq_split hRM hm hsupp hxM,
      greenPotentialU_eq_split_open hRM hm hsupp (Ioo_subset_Icc_self hxM)]
    have hzero : ∫ y in R..M, Real.exp (-2 * y) * m₁ y = 0 := by
      rw [intervalIntegral.integral_of_le (by linarith)]
      exact setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ by
        rw [hsupp y (fun ho ↦ by linarith [hy.1, ho.2]), mul_zero]
    rw [hzero]; ring
  have hmR_val : u' (-R) = 2 * u (-R) := by
    set M : ℝ := max |-R| R + 1
    have hRM : R < M := by linarith [le_max_right |-R| R]
    have hxM : -R ∈ Ioo (-M) M := abs_lt.mp (by linarith [le_max_left |-R| R])
    change deriv (greenPotentialU m₁) (-R) = 2 * greenPotentialU m₁ (-R)
    rw [greenPotentialU_deriv_eq_split hRM hm hsupp hxM,
      greenPotentialU_eq_split_open hRM hm hsupp (Ioo_subset_Icc_self hxM)]
    have hzero : ∫ y in (-M)..(-R), Real.exp (2 * y) * m₁ y = 0 := by
      rw [intervalIntegral.integral_of_le (by linarith)]
      exact setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ by
        rw [hsupp y (fun ho ↦ by linarith [hy.2, ho.1]), mul_zero]
    rw [hzero]; ring
  have hGR : G R = 0 := by simp [G, hR_val]; ring
  have hGmR : G (-R) = 0 := by simp [G, hmR_val]; ring
  rw [integral_eq_intervalIntegral_Ioo hR (fun x hx ↦ by rw [hsupp x hx, mul_zero]),
    hftc, hGR, hGmR, sub_zero]

lemma integral_hasDerivAt_of_compact_supp {f f_t : ℝ → ℝ → ℝ} {R t₀ : ℝ}
    (hf_cont : Continuous (Function.uncurry f))
    (hft_cont : Continuous (Function.uncurry f_t))
    (hsupp : ∀ x ∉ Ioo (-R) R, ∀ t, f x t = 0)
    (hderiv : ∀ x t, HasDerivAt (fun s ↦ f x s) (f_t x t) t) :
    HasDerivAt (fun t ↦ ∫ x, f x t) (∫ x, f_t x t₀) t₀ := by
  have hk : IsCompact (Icc (-R) R ×ˢ closedBall t₀ 1) :=
    isCompact_Icc.prod (isCompact_closedBall t₀ 1)
  obtain ⟨C, hC⟩ := hk.exists_bound_of_continuousOn hft_cont.continuousOn
  set C₀ : ℝ := max C 0
  set bound : ℝ → ℝ := (Icc (-R) R).indicator (fun _ ↦ C₀)
  have hbound_int : Integrable bound :=
    continuousOn_const.integrableOn_Icc.integrable_indicator measurableSet_Icc
  have hF_meas : ∀ᶠ t in 𝓝 t₀, AEStronglyMeasurable (fun x ↦ f x t) volume :=
    Eventually.of_forall fun t ↦
      (hf_cont.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
  have hF_int : Integrable (fun x ↦ f x t₀) volume :=
    integrable_of_continuous_supp_Ioo (hf_cont.comp (continuous_id.prodMk continuous_const))
      (fun x hx ↦ hsupp x hx t₀)
  have hF'_meas : AEStronglyMeasurable (fun x ↦ f_t x t₀) volume :=
    (hft_cont.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
  have h_bound : ∀ᵐ x ∂volume, ∀ t ∈ ball t₀ 1, ‖f_t x t‖ ≤ bound x := by
    refine Eventually.of_forall fun x t ht ↦ ?_
    change ‖f_t x t‖ ≤ (Icc (-R) R).indicator (fun _ ↦ C₀) x
    by_cases hx : x ∈ Ioo (-R) R
    · have hx_icc : x ∈ Icc (-R) R := Ioo_subset_Icc_self hx
      rw [indicator_of_mem hx_icc]
      exact (hC (x, t) ⟨hx_icc, ball_subset_closedBall ht⟩).trans (le_max_left C 0)
    · have hzero : HasDerivAt (fun s ↦ f x s) 0 t :=
        (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
          (Eventually.of_forall fun s ↦ hsupp x hx s)
      rw [(hderiv x t).unique hzero, norm_zero]
      exact indicator_nonneg (fun _ _ ↦ le_max_right C 0) x
  have h_diff : ∀ᵐ x ∂volume, ∀ t ∈ ball t₀ 1, HasDerivAt (fun s ↦ f x s) (f_t x t) t :=
    Eventually.of_forall fun x t _ ↦ hderiv x t
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (ball_mem_nhds t₀ zero_lt_one)
    hF_meas hF_int hF'_meas h_bound hbound_int h_diff).2

lemma continuous_bilin {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] {B : LinearMap.BilinForm ℝ W} {d : ℕ}
    (F : CliffordOrthonormalFrame B d) :
    Continuous (fun p : W × W ↦ B p.1 p.2) := by
  have heq : (fun p : W × W ↦ B p.1 p.2) = fun p : W × W ↦
      ∑ μ : Fin d, F.sign μ * (F.basis.repr p.1 μ * F.basis.repr p.2 μ) := by
    ext p; exact F.bilin_eq_sum p.1 p.2
  rw [heq]
  exact continuous_sum_univ fun μ ↦ continuous_const.mul
    (((F.basis.coord μ).continuous_of_finiteDimensional.comp continuous_fst).mul
      ((F.basis.coord μ).continuous_of_finiteDimensional.comp continuous_snd))

/-- Longitudinal mass conservation: for a `C^{1,0}` compactly supported family `M(x, t)`
evolving under the `α = 1` Clifford string flow, the `e₁`-projection integral
`∫ x, (M(x, t), e₁) dx` (and `e₁`-coordinate integral `∫ x, m₁(x, t) dx`) has zero time
derivative at `t₀`. -/
theorem mass_conservation_e1 {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] {B : LinearMap.BilinForm ℝ W} {d : ℕ}
    (F : CliffordOrthonormalFrame B d) (i₁ : Fin d)
    {M M_x M_t : ℝ → ℝ → W} {R : ℝ} (hR : 0 < R)
    (hsupp : ∀ x ∉ Ioo (-R) R, ∀ t, M x t = 0)
    (hM_cont : Continuous (Function.uncurry M))
    (hMt_cont : Continuous (Function.uncurry M_t))
    (hMt_deriv : ∀ x t, HasDerivAt (fun s ↦ M x s) (M_t x t) t)
    (t₀ : ℝ)
    (hMx_deriv : ∀ x, HasDerivAt (fun y ↦ M y t₀) (M_x x t₀) x)
    (hMx_cont : Continuous (fun x ↦ M_x x t₀))
    (hpde : ∀ x,
      let u : ℝ → ℝ := greenPotentialU (fun y ↦ B (M y t₀) (F.basis i₁))
      let v : ℝ → W := greenFieldV F i₁ (fun y ↦ M y t₀)
      M_t x t₀ = deriv u x • M x t₀ + u x • M_x x t₀ + deriv u x • M x t₀ +
        B (v x) (M x t₀) • F.basis i₁ - B (M x t₀) (F.basis i₁) • v x) :
    HasDerivAt (fun t ↦ ∫ x, B (M x t) (F.basis i₁)) 0 t₀ ∧
    HasDerivAt (fun t ↦ ∫ x, F.basis.repr (M x t) i₁) 0 t₀ := by
  let L : W →L[ℝ] ℝ :=
    ⟨B.flip (F.basis i₁), (B.flip (F.basis i₁)).continuous_of_finiteDimensional⟩
  have hB_cont : Continuous (Function.uncurry fun x t ↦ B (M x t) (F.basis i₁)) :=
    L.continuous.comp hM_cont
  have hBt_cont : Continuous (Function.uncurry fun x t ↦ B (M_t x t) (F.basis i₁)) :=
    L.continuous.comp hMt_cont
  have hB_supp : ∀ x ∉ Ioo (-R) R, ∀ t, B (M x t) (F.basis i₁) = 0 :=
    fun x hx t ↦ by rw [hsupp x hx t, map_zero, LinearMap.zero_apply]
  have hdt := integral_hasDerivAt_of_compact_supp (t₀ := t₀) hB_cont hBt_cont hB_supp
    (fun x t ↦ L.hasFDerivAt.comp_hasDerivAt t (hMt_deriv x t))
  set m₁ : ℝ → ℝ := fun x ↦ B (M x t₀) (F.basis i₁)
  set m₁_x : ℝ → ℝ := fun x ↦ B (M_x x t₀) (F.basis i₁)
  set u : ℝ → ℝ := greenPotentialU m₁
  set v : ℝ → W := greenFieldV F i₁ (fun y ↦ M y t₀)
  have hm₁_cont : Continuous m₁ :=
    L.continuous.comp (hM_cont.comp (continuous_id.prodMk continuous_const))
  have hm₁_supp : ∀ y ∉ Ioo (-R) R, m₁ y = 0 := fun y hy ↦ hB_supp y hy t₀
  have hm₁_deriv : ∀ x, HasDerivAt m₁ (m₁_x x) x :=
    fun x ↦ L.hasFDerivAt.comp_hasDerivAt x (hMx_deriv x)
  have hu_deriv : ∀ x, HasDerivAt u (deriv u x) x := fun x ↦
    (hasDerivAt_greenPotentialU hm₁_cont hm₁_supp x).congr_deriv
      (hasDerivAt_greenPotentialU hm₁_cont hm₁_supp x).deriv.symm
  have hu_cont : Continuous u := continuous_iff_continuousAt.mpr fun x ↦ (hu_deriv x).continuousAt
  have hu'_cont : Continuous (deriv u) := continuous_iff_continuousAt.mpr fun x ↦
    (hasDerivAt_deriv_greenPotentialU hm₁_cont hm₁_supp x).continuousAt
  have hm₁x_cont : Continuous m₁_x := L.continuous.comp hMx_cont
  have hM0_cont : Continuous (fun y ↦ M y t₀) :=
    hM_cont.comp (continuous_id.prodMk continuous_const)
  have hM0_supp : ∀ y ∉ Ioo (-R) R, M y t₀ = 0 := fun y hy ↦ hsupp y hy t₀
  have hbv_cont : Continuous (fun x ↦ B (v x) (M x t₀)) := by
    refine (continuous_bilin F).comp (Continuous.prodMk ?_ hM0_cont)
    refine continuous_sum_univ fun ν ↦ ?_
    by_cases hν : ν = i₁
    · simp only [hν, ↓reduceIte]; exact continuous_const
    · simp only [ite_eq_right hν]
      have hν_cont : Continuous (fun y ↦ F.basis.repr (M y t₀) ν) :=
        (F.basis.coord ν).continuous_of_finiteDimensional.comp hM0_cont
      have hν_supp : ∀ y ∉ Ioo (-R) R, F.basis.repr (M y t₀) ν = 0 :=
        fun y hy ↦ by rw [hM0_supp y hy, map_zero]; rfl
      exact (continuous_iff_continuousAt.mpr fun x ↦
        (hasDerivAt_greenPotentialV hν_cont hν_supp x).continuousAt).smul continuous_const
  have hsupp1 : ∀ x ∉ Ioo (-R) R, deriv u x * m₁ x + u x * m₁_x x = 0 := fun x hx ↦ by
    rw [hm₁_supp x hx, deriv_eq_zero_of_notMem_Ioo hm₁_supp (hm₁_deriv x) hx,
      mul_zero, mul_zero, add_zero]
  have hterm1_int : Integrable (fun x ↦ deriv u x * m₁ x + u x * m₁_x x) :=
    integrable_of_continuous_supp_Ioo ((hu'_cont.mul hm₁_cont).add (hu_cont.mul hm₁x_cont)) hsupp1
  have hterm2_int : Integrable (fun x ↦ deriv u x * m₁ x) :=
    integrable_of_continuous_supp_Ioo (hu'_cont.mul hm₁_cont)
      (fun x hx ↦ by rw [hm₁_supp x hx, mul_zero])
  have hterm3_int : Integrable (fun x ↦ F.sign i₁ * B (v x) (M x t₀)) :=
    integrable_of_continuous_supp_Ioo (continuous_const.mul hbv_cont)
      (fun x hx ↦ by rw [hM0_supp x hx, map_zero, mul_zero])
  have hint_eq : ∫ x, B (M_t x t₀) (F.basis i₁) = 0 := by
    have hpt : (fun x ↦ B (M_t x t₀) (F.basis i₁)) =
        fun x ↦ (deriv u x * m₁ x + u x * m₁_x x) + deriv u x * m₁ x +
          F.sign i₁ * B (v x) (M x t₀) := by
      ext x
      rw [hpde x]
      simp only [map_sub, map_add, map_smul, LinearMap.sub_apply, LinearMap.add_apply,
        LinearMap.smul_apply, smul_eq_mul, F.bilin_basis, ↓reduceIte]
      rw [bilin_greenFieldV_self]
      change deriv u x * m₁ x + u x * m₁_x x + deriv u x * m₁ x +
        B (v x) (M x t₀) * F.sign i₁ - B (M x t₀) (F.basis i₁) * 0 = _
      ring
    rw [hpt,
      integral_add (f := fun x ↦ deriv u x * m₁ x + u x * m₁_x x + deriv u x * m₁ x)
        (g := fun x ↦ F.sign i₁ * B (v x) (M x t₀)) (hterm1_int.add hterm2_int) hterm3_int,
      integral_add (f := fun x ↦ deriv u x * m₁ x + u x * m₁_x x)
        (g := fun x ↦ deriv u x * m₁ x) hterm1_int hterm2_int]
    have hI1 : ∫ x, (deriv u x * m₁ x + u x * m₁_x x) = 0 := by
      rw [integral_eq_intervalIntegral_Ioo hR hsupp1]
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x _ ↦ ((hu_deriv x).mul (hm₁_deriv x)).congr_deriv (by ring))
        (hterm1_int.intervalIntegrable (a := -R) (b := R))
      simp [hftc, hm₁_supp R (fun h ↦ lt_irrefl R h.2), hm₁_supp (-R) (fun h ↦ lt_irrefl (-R) h.1)]
    have hI2 : ∫ x, deriv u x * m₁ x = 0 :=
      integral_deriv_greenPotentialU_mul_eq_zero hR hm₁_cont hm₁_supp
    have hI3 : ∫ x, F.sign i₁ * B (v x) (M x t₀) = 0 := by
      rw [integral_const_mul, integral_bilin_greenFieldV_eq_zero F i₁ hR hM0_cont hM0_supp,
        mul_zero]
    rw [hI1, hI2, hI3, add_zero, add_zero]
  rw [hint_eq] at hdt
  refine ⟨hdt, ?_⟩
  have hrepr_eq : (fun t ↦ ∫ x, F.basis.repr (M x t) i₁) =
      fun t ↦ F.sign i₁ * ∫ x, B (M x t) (F.basis i₁) := by
    ext t; rw [← integral_const_mul]; congr 1; ext x; exact F.repr_eq_sign_mul_bilin (M x t) i₁
  rw [hrepr_eq]
  simpa using hdt.const_mul (F.sign i₁)

/-- Time-independence of the longitudinal mass integral: if `M(x, t)` evolves by the `α = 1`
Clifford string flow for all `t`, then `∫ x, (M(x, t), e₁) dx` is independent of `t`. -/
theorem mass_integral_e1_const {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] {B : LinearMap.BilinForm ℝ W} {d : ℕ}
    (F : CliffordOrthonormalFrame B d) (i₁ : Fin d)
    {M M_x M_t : ℝ → ℝ → W} {R : ℝ} (hR : 0 < R)
    (hsupp : ∀ x ∉ Ioo (-R) R, ∀ t, M x t = 0)
    (hM_cont : Continuous (Function.uncurry M))
    (hMt_cont : Continuous (Function.uncurry M_t))
    (hMt_deriv : ∀ x t, HasDerivAt (fun s ↦ M x s) (M_t x t) t)
    (hMx_deriv : ∀ t x, HasDerivAt (fun y ↦ M y t) (M_x x t) x)
    (hMx_cont : ∀ t, Continuous (fun x ↦ M_x x t))
    (hpde : ∀ t x,
      let u : ℝ → ℝ := greenPotentialU (fun y ↦ B (M y t) (F.basis i₁))
      let v : ℝ → W := greenFieldV F i₁ (fun y ↦ M y t)
      M_t x t = deriv u x • M x t + u x • M_x x t + deriv u x • M x t +
        B (v x) (M x t) • F.basis i₁ - B (M x t) (F.basis i₁) • v x)
    (t₁ t₂ : ℝ) :
    ∫ x, B (M x t₁) (F.basis i₁) = ∫ x, B (M x t₂) (F.basis i₁) := by
  refine is_const_of_deriv_eq_zero
    (fun t ↦ (mass_conservation_e1 F i₁ hR hsupp hM_cont hMt_cont
      hMt_deriv t (hMx_deriv t) (hMx_cont t) (hpde t)).1.differentiableAt)
    (fun t ↦ (mass_conservation_e1 F i₁ hR hsupp hM_cont hMt_cont
      hMt_deriv t (hMx_deriv t) (hMx_cont t) (hpde t)).1.deriv) t₁ t₂


end Papers.arxiv_2509_14639
