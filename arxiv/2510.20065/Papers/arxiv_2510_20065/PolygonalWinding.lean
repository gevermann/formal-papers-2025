module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hugo Arbelaez, Martin Chuaqui, Rodrigo
   Hernandez, Willy Sierra, "On the localization of the poles of the best Mobius approximations
   of f", arXiv:2510.20065, https://arxiv.org/abs/2510.20065. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Complex.BlaschkeProduct
public import Mathlib.Analysis.Complex.Circle

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Data.Finset.Sort
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Analysis.Contour.Argument.Divisor
import TauCeti.Analysis.Meromorphic.Divisor

/-!
# Chuaqui–Duren–Osgood (2014) Convex and Concave Vertex Counts

This module proves the Chuaqui–Duren–Osgood (2014) vertex-count identities cited in Section 4
(`arXiv:2510.20065v1`, lines 512–513 and 539–540), relating the zero counts `A_k.card` and
`A_m.card` of the Blaschke-quotient factorizations (16)–(17) to the numbers of convex and concave
vertices of interior and exterior polygons.

## Main declarations

* `Papers.«arxiv-2510.20065».vertex_counts_of_interior_blaschkeQuotient`: for turning exponents
  `e : Fin N → ℝ` (`∑ i, e i = -2`, `∀ i, e i ≠ 0`) and Blaschke products `B_k`, `B_m` satisfying
  equation (16) on `Metric.sphere 0 1 \ range w`, `A_k.card + 1` equals the number of convex
  vertices `#{i | e i < 0}` and `A_m.card` equals the number of concave vertices `#{i | 0 < e i}`.
* `Papers.«arxiv-2510.20065».vertex_counts_of_exterior_blaschkeQuotient`: for exterior turning
  exponents `e : Fin N → ℝ` (`∑ i, e i = 2`, `∀ i, e i ≠ 0`) and Blaschke products `B_k`, `B_m`
  satisfying equation (17) on `Metric.sphere 0 1 \ range w`, `A_k.card + 2` equals the number of
  convex vertices `#{i | 0 < e i}` and `A_m.card` equals the number of concave vertices
  `#{i | e i < 0}` (recall `e i = -e_int i` for an exterior polygon).
-/

@[expose] public section

namespace Papers.arxiv_2510_20065

open Complex Filter MeasureTheory Metric Set Topology intervalIntegral
open scoped Real

section PolygonalWinding

/-! ### Argument principle for `z ^ d * B_k(z) / B_m(z)` on the unit circle -/

private lemma finsum_divisor_analyticOnNhd_closedBall {h : ℂ → ℂ}
    (hh : AnalyticOnNhd ℂ h (Metric.closedBall (0 : ℂ) 1)) :
    (∑ᶠ z, ((MeromorphicOn.divisor h (Metric.ball 0 1) z : ℤ) : ℂ)) =
      ((∑ᶠ z ∈ Metric.ball (0 : ℂ) 1, analyticOrderNatAt h z : ℕ) : ℂ) := by
  classical
  set S := (MeromorphicOn.divisor_ball_support_finite hh.meromorphicOn).toFinset with hS
  have hsub : (S : Set ℂ) ⊆ Metric.ball 0 1 := fun z hz ↦
    (MeromorphicOn.divisor h (Metric.ball 0 1)).supportWithinDomain
      (by simpa [hS, Set.Finite.mem_toFinset] using hz)
  have h1 : (∑ᶠ z, ((MeromorphicOn.divisor h (Metric.ball 0 1) z : ℤ) : ℂ)) =
      ∑ z ∈ S, ((MeromorphicOn.divisor h (Metric.ball 0 1) z : ℤ) : ℂ) :=
    finsum_eq_finsetSum_of_support_subset _ fun z hz ↦ by
      simp only [Function.mem_support, ne_eq, Int.cast_eq_zero] at hz
      simpa [hS, Set.Finite.mem_toFinset] using hz
  have h2 : (∑ᶠ z ∈ Metric.ball (0 : ℂ) 1, analyticOrderNatAt h z) =
      ∑ z ∈ S, analyticOrderNatAt h z :=
    finsum_mem_eq_sum_of_subset _ (fun z ⟨hzb, hzs⟩ ↦ by
      simp only [Function.mem_support, ne_eq] at hzs
      have hd : MeromorphicOn.divisor h (Metric.ball 0 1) z ≠ 0 := by
        rw [(hh.mono ball_subset_closedBall).meromorphicOn.divisor_eq_analyticOrderNatAt
          (hh _ (ball_subset_closedBall hzb)) hzb]
        exact_mod_cast hzs
      simpa [hS, Set.Finite.mem_toFinset] using hd) hsub
  rw [h1, h2]; push_cast
  refine Finset.sum_congr rfl fun z hz ↦ ?_
  have hzb := hsub (by simpa [hS] using hz)
  rw [(hh.mono ball_subset_closedBall).meromorphicOn.divisor_eq_analyticOrderNatAt
    (hh _ (ball_subset_closedBall hzb)) hzb]
  push_cast; ring

private lemma analyticOrderAt_blaschkeFactor_unitDisc {a z : ℂ} (ha : ‖a‖ < 1)
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    analyticOrderAt (Complex.blaschkeFactor a) z = if a = z then 1 else 0 := by
  have hden : 1 - starRingEnd ℂ a * z ≠ 0 :=
    Complex.one_sub_conj_mul_ne_zero_of_isUnitDiscBlaschkeZeros
      (Complex.isUnitDiscBlaschkeZeros_singleton.mpr ha) (Multiset.mem_singleton_self a)
      (ball_subset_closedBall hz)
  split_ifs with h
  · subst h
    have hinv : AnalyticAt ℂ (fun w : ℂ ↦ (1 - starRingEnd ℂ a * w)⁻¹) a :=
      (by fun_prop : AnalyticAt ℂ (fun w : ℂ ↦ 1 - starRingEnd ℂ a * w) a).inv hden
    rw [show Complex.blaschkeFactor a = (fun w : ℂ ↦ w - a) *
          (fun w : ℂ ↦ (1 - starRingEnd ℂ a * w)⁻¹) from
          funext fun w ↦ by simp [Complex.blaschkeFactor_def, div_eq_mul_inv],
      analyticOrderAt_mul (by fun_prop) hinv, analyticOrderAt_id_sub_const_self,
      hinv.analyticOrderAt_eq_zero.mpr (inv_ne_zero hden), add_zero]
  · exact (Complex.analyticOnNhd_blaschkeFactor a z fun heq ↦ hden (by
      rw [heq, sub_self])).analyticOrderAt_eq_zero.mpr (by
      rw [Complex.blaschkeFactor_def]; exact div_ne_zero (sub_ne_zero.mpr (Ne.symm h)) hden)

private lemma finsum_analyticOrderNatAt_pow_mul_blaschkeProduct (d : ℕ) (u : Circle)
    {A : Multiset ℂ} (hA : Complex.IsUnitDiscBlaschkeZeros A) :
    (∑ᶠ z ∈ Metric.ball (0 : ℂ) 1,
      analyticOrderNatAt (fun w : ℂ ↦ w ^ d * Complex.blaschkeProduct u A w) z) =
      d + A.card := by
  classical
  have hordB : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      analyticOrderAt (Complex.blaschkeProduct u A) z = (A.count z : ENat) := fun z hz ↦ by
    induction A using Multiset.induction_on with
    | empty =>
      rw [show Complex.blaschkeProduct u 0 = fun _ : ℂ ↦ (u : ℂ) from
          funext (Complex.blaschkeProduct_zero u),
        analyticAt_const.analyticOrderAt_eq_zero.mpr (Circle.coe_ne_zero u),
        Multiset.count_zero, Nat.cast_zero]
    | cons a s ih =>
      rw [Complex.isUnitDiscBlaschkeZeros_cons] at hA
      have hden : starRingEnd ℂ a * z ≠ 1 := fun heq ↦
        Complex.one_sub_conj_mul_ne_zero_of_isUnitDiscBlaschkeZeros
          (Complex.isUnitDiscBlaschkeZeros_singleton.mpr hA.1) (Multiset.mem_singleton_self a)
          (ball_subset_closedBall hz) (by rw [heq, sub_self])
      rw [show Complex.blaschkeProduct u (a ::ₘ s) = Complex.blaschkeFactor a *
          Complex.blaschkeProduct u s from funext (Complex.blaschkeProduct_cons u a s),
        analyticOrderAt_mul (Complex.analyticOnNhd_blaschkeFactor a z hden)
          (Complex.analyticOnNhd_blaschkeProduct_closedBall u hA.2 z (ball_subset_closedBall hz)),
        analyticOrderAt_blaschkeFactor_unitDisc hA.1 hz, ih hA.2]
      by_cases h : a = z
      · subst h; simp [Multiset.count_cons_self, add_comm]
      · simp [Multiset.count_cons_of_ne (Ne.symm h), h]
  have hpt : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      analyticOrderNatAt (fun w : ℂ ↦ w ^ d * Complex.blaschkeProduct u A w) z =
        (if z = 0 then d else 0) + A.count z := fun z hz ↦ by
    have hB := Complex.analyticOnNhd_blaschkeProduct_closedBall u hA z (ball_subset_closedBall hz)
    rw [analyticOrderNatAt, show (fun w : ℂ ↦ w ^ d * Complex.blaschkeProduct u A w) =
      (fun w : ℂ ↦ w ^ d) * Complex.blaschkeProduct u A from rfl,
      analyticOrderAt_mul (by fun_prop) hB, hordB z hz]
    split_ifs with hz0
    · subst hz0
      rw [show (fun w : ℂ ↦ w ^ d) = ((· - (0 : ℂ)) ^ d) from funext fun w ↦ by simp,
        analyticOrderAt_centeredMonomial,
        ENat.toNat_add (ENat.natCast_ne_top d) (ENat.natCast_ne_top _),
        ENat.toNat_natCast, ENat.toNat_natCast]
    · rw [(by fun_prop : AnalyticAt ℂ (fun w : ℂ ↦ w ^ d) z).analyticOrderAt_eq_zero.mpr
          (pow_ne_zero d hz0), zero_add, ENat.toNat_natCast, zero_add]
  have hsub0 : Metric.ball (0 : ℂ) 1 ∩
      Function.support (fun z : ℂ ↦ if z = 0 then d else 0) ⊆ ({0} : Finset ℂ) :=
    fun z ⟨_, hz⟩ ↦ by rw [Function.mem_support] at hz; by_contra h; simp_all
  have hsubA : (A.toFinset : Set ℂ) ⊆ Metric.ball (0 : ℂ) 1 := fun z hz ↦
    mem_ball_zero_iff.mpr (hA z (Multiset.mem_toFinset.mp hz))
  have hsuppA : Metric.ball (0 : ℂ) 1 ∩ Function.support (fun z : ℂ ↦ A.count z) ⊆
      (A.toFinset : Set ℂ) := fun z ⟨_, hz⟩ ↦
    Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr (Multiset.count_ne_zero.mp hz))
  have hite : (∑ᶠ z ∈ Metric.ball (0 : ℂ) 1, if z = (0 : ℂ) then d else 0) = d := by
    rcases eq_or_ne d 0 with rfl | hd
    · simp
    · rw [finsum_mem_eq_sum_of_subset _ hsub0 (by simp [mem_ball_self zero_lt_one])]; simp
  rw [finsum_mem_congr rfl hpt,
    finsum_mem_add_distrib' (({0} : Finset ℂ).finite_toSet.subset hsub0)
      (A.toFinset.finite_toSet.subset hsuppA),
    hite, finsum_mem_eq_sum_of_subset _ hsuppA hsubA, Multiset.toFinset_sum_count_eq]

private lemma circleIntegral_logDeriv_pow_blaschke_div (d : ℕ) (u_k u_m : Circle)
    {A_k A_m : Multiset ℂ} (hAk : Complex.IsUnitDiscBlaschkeZeros A_k)
    (hAm : Complex.IsUnitDiscBlaschkeZeros A_m) :
    (∮ z in C(0, 1),
      logDeriv (fun w ↦ w ^ d * (Complex.blaschkeProduct u_k A_k w /
        Complex.blaschkeProduct u_m A_m w)) z) =
      2 * (π : ℂ) * I * (((d + A_k.card : ℕ) : ℂ) - (A_m.card : ℂ)) := by
  let f : ℂ → ℂ := fun w ↦ w ^ d * Complex.blaschkeProduct u_k A_k w
  let g : ℂ → ℂ := Complex.blaschkeProduct u_m A_m
  have hf : AnalyticOnNhd ℂ f (Metric.closedBall (0 : ℂ) 1) :=
    (by fun_prop : AnalyticOnNhd ℂ (fun w : ℂ ↦ w ^ d) (Metric.closedBall 0 1)).mul
      (Complex.analyticOnNhd_blaschkeProduct_closedBall u_k hAk)
  have hg : AnalyticOnNhd ℂ g (Metric.closedBall (0 : ℂ) 1) :=
    Complex.analyticOnNhd_blaschkeProduct_closedBall u_m hAm
  have hf_ne : ∀ z ∈ Metric.sphere (0 : ℂ) 1, f z ≠ 0 := fun z hz ↦
    norm_ne_zero_iff.mp (by
      dsimp [f]
      rw [norm_mul, norm_pow, mem_sphere_zero_iff_norm.mp hz, one_pow, one_mul,
        Complex.norm_blaschkeProduct_eq_one u_k hAk hz]
      exact one_ne_zero)
  have hg_ne : ∀ z ∈ Metric.sphere (0 : ℂ) 1, g z ≠ 0 := fun z hz ↦
    norm_ne_zero_iff.mp (by rw [Complex.norm_blaschkeProduct_eq_one u_m hAm hz]; exact one_ne_zero)
  have hint_f : CircleIntegrable (logDeriv f) 0 1 :=
    ContinuousOn.circleIntegrable zero_le_one
      ((hf.deriv.continuousOn.mono sphere_subset_closedBall).div
        (hf.continuousOn.mono sphere_subset_closedBall) hf_ne)
  have hint_g : CircleIntegrable (logDeriv g) 0 1 :=
    ContinuousOn.circleIntegrable zero_le_one
      ((hg.deriv.continuousOn.mono sphere_subset_closedBall).div
        (hg.continuousOn.mono sphere_subset_closedBall) hg_ne)
  have hcongr : Set.EqOn
      (logDeriv (fun w ↦ w ^ d * (Complex.blaschkeProduct u_k A_k w /
        Complex.blaschkeProduct u_m A_m w)))
      (fun z ↦ logDeriv f z - logDeriv g z) (Metric.sphere (0 : ℂ) 1) := fun z hz ↦ by
    rw [show (fun w ↦ w ^ d * (Complex.blaschkeProduct u_k A_k w /
        Complex.blaschkeProduct u_m A_m w)) = fun w ↦ f w / g w from funext fun w ↦ by
      dsimp [f, g]; ring]
    exact logDeriv_div z (hf_ne z hz) (hg_ne z hz)
      (hf z (sphere_subset_closedBall hz)).differentiableAt
      (hg z (sphere_subset_closedBall hz)).differentiableAt
  have hord_f : ∀ z ∈ Metric.sphere (0 : ℂ) 1, meromorphicOrderAt f z = 0 := fun z hz ↦ by
    rw [(hf z (sphere_subset_closedBall hz)).meromorphicOrderAt_eq,
      (hf z (sphere_subset_closedBall hz)).analyticOrderAt_eq_zero.mpr (hf_ne z hz)]
    rfl
  have hord_g : ∀ z ∈ Metric.sphere (0 : ℂ) 1, meromorphicOrderAt g z = 0 := fun z hz ↦ by
    rw [(hg z (sphere_subset_closedBall hz)).meromorphicOrderAt_eq,
      (hg z (sphere_subset_closedBall hz)).analyticOrderAt_eq_zero.mpr (hg_ne z hz)]
    rfl
  rw [circleIntegral.integral_congr zero_le_one hcongr,
    circleIntegral.integral_sub hint_f hint_g,
    TauCeti.Contour.argumentPrinciple_divisor zero_le_one hf.meromorphicOn hord_f,
    TauCeti.Contour.argumentPrinciple_divisor zero_le_one hg.meromorphicOn hord_g,
    finsum_divisor_analyticOnNhd_closedBall hf, finsum_divisor_analyticOnNhd_closedBall hg,
    finsum_analyticOrderNatAt_pow_mul_blaschkeProduct d u_k hAk,
    show g = fun w ↦ w ^ 0 * Complex.blaschkeProduct u_m A_m w from funext fun w ↦ by simp [g],
    finsum_analyticOrderNatAt_pow_mul_blaschkeProduct 0 u_m hAm, zero_add]
  ring

/-! ### Trigonometric algebraic identities on the unit circle -/

private noncomputable def boundaryCotSum {N : ℕ} (θ e : Fin N → ℝ) (t : ℝ) : ℝ :=
  -(1 / 2) * ∑ i : Fin N, e i * (Real.cos ((t - θ i) / 2) / Real.sin ((t - θ i) / 2))

private lemma exp_sub_exp_div_sin_half (t α : ℝ) (hsin : Real.sin ((t - α) / 2) ≠ 0) :
    Complex.exp ((t : ℂ) * I) /
      (Complex.exp ((t : ℂ) * I) - Complex.exp ((α : ℂ) * I)) =
      (1 / 2 : ℂ) - (I / 2) *
        ((Real.cos ((t - α) / 2) / Real.sin ((t - α) / 2) : ℝ) : ℂ) := by
  set u : ℝ := (t - α) / 2
  set v : ℝ := (t + α) / 2
  have ht_eq : (t : ℂ) * I = (v : ℂ) * I + (u : ℂ) * I := by push_cast [u, v]; ring
  have hα_eq : (α : ℂ) * I = (v : ℂ) * I + -((u : ℂ) * I) := by push_cast [u, v]; ring
  have hexp_v : Complex.exp ((v : ℂ) * I) ≠ 0 := Complex.exp_ne_zero _
  have hnum_exp : Complex.exp ((u : ℂ) * I) =
      (Real.cos u : ℂ) + (Real.sin u : ℂ) * I := by
    rw [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  have hden_exp : Complex.exp (-((u : ℂ) * I)) =
      (Real.cos u : ℂ) - (Real.sin u : ℂ) * I := by
    rw [show -((u : ℂ) * I) = ((-u : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  have hdiff : Complex.exp ((u : ℂ) * I) - Complex.exp (-((u : ℂ) * I)) =
      2 * I * (Real.sin u : ℂ) := by rw [hnum_exp, hden_exp]; ring
  rw [ht_eq, hα_eq, Complex.exp_add, Complex.exp_add, ← mul_sub, hdiff,
    mul_div_mul_left _ _ hexp_v, hnum_exp, Complex.ofReal_div]
  have hsin_r : (Real.sin u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsin
  have hnum_mul : ((Real.cos u : ℂ) + (Real.sin u : ℂ) * I) * (-I) =
      (Real.sin u : ℂ) - (Real.cos u : ℂ) * I := by
    calc
      ((Real.cos u : ℂ) + (Real.sin u : ℂ) * I) * (-I) =
        -(Real.cos u : ℂ) * I - (Real.sin u : ℂ) * I ^ 2 := by ring
      _ = (Real.sin u : ℂ) - (Real.cos u : ℂ) * I := by rw [I_sq]; ring
  calc
    ((Real.cos u : ℂ) + (Real.sin u : ℂ) * I) / (2 * I * (Real.sin u : ℂ)) =
      ((Real.cos u : ℂ) + (Real.sin u : ℂ) * I) * (-I) /
        (2 * I * (Real.sin u : ℂ) * (-I)) := by
        rw [mul_div_mul_right _ _ (neg_ne_zero.mpr I_ne_zero)]
    _ = ((Real.sin u : ℂ) - (Real.cos u : ℂ) * I) / (2 * (Real.sin u : ℂ)) := by
        rw [hnum_mul, show 2 * I * (Real.sin u : ℂ) * (-I) = -(2 * (Real.sin u : ℂ) * I ^ 2) by
          ring, I_sq]; ring
    _ = (1 / 2 : ℂ) - (I / 2) * ((Real.cos u : ℂ) / (Real.sin u : ℂ)) := by field_simp [hsin_r]

private lemma circleMap_sum_eq_boundaryCotSum {N : ℕ} (w : Fin N → Circle)
    (e : Fin N → ℝ) (θ : Fin N → ℝ)
    (hθ : ∀ i, Complex.exp ((θ i : ℂ) * I) = (w i : ℂ)) {t : ℝ}
    (hsin : ∀ i, Real.sin ((t - θ i) / 2) ≠ 0) :
    circleMap 0 1 t * (∑ i : Fin N, (e i : ℂ) / (circleMap 0 1 t - (w i : ℂ))) =
      (((∑ i, e i) / 2 : ℝ) : ℂ) + I * (boundaryCotSum θ e t : ℂ) := by
  have hz : circleMap 0 1 t = Complex.exp ((t : ℂ) * I) := by simp [circleMap]
  have hterm : ∀ i : Fin N, circleMap 0 1 t * ((e i : ℂ) / (circleMap 0 1 t - (w i : ℂ))) =
      (e i : ℂ) * (1 / 2 : ℂ) - (I / 2) *
        (((e i * (Real.cos ((t - θ i) / 2) / Real.sin ((t - θ i) / 2)) : ℝ) : ℂ)) := fun i ↦ by
    rw [hz, ← hθ i, mul_div_left_comm, exp_sub_exp_div_sin_half t (θ i) (hsin i),
      Complex.ofReal_mul]
    ring
  rw [Finset.mul_sum, Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_sub_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum, ← Complex.ofReal_sum, ← Complex.ofReal_sum]
  dsimp [boundaryCotSum]
  rw [Complex.ofReal_mul, Complex.ofReal_sum]
  push_cast; ring

private lemma hasDerivAt_boundaryCotSum {N : ℕ} (θ e : Fin N → ℝ) {t : ℝ}
    (hsin : ∀ i, Real.sin ((t - θ i) / 2) ≠ 0) :
    HasDerivAt (boundaryCotSum θ e)
      ((1 / 4) * ∑ i : Fin N, e i / Real.sin ((t - θ i) / 2) ^ 2) t := by
  have hterm : ∀ i : Fin N,
      HasDerivAt (fun s : ℝ ↦ e i * (Real.cos ((s - θ i) / 2) / Real.sin ((s - θ i) / 2)))
        (-(e i / (2 * Real.sin ((t - θ i) / 2) ^ 2))) t := fun i ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ (s - θ i) / 2) (1 / 2) t := by
      simpa using ((hasDerivAt_id t).sub_const (θ i)).div_const 2
    have hcos : HasDerivAt (fun s : ℝ ↦ Real.cos ((s - θ i) / 2))
        (-Real.sin ((t - θ i) / 2) * (1 / 2)) t := (Real.hasDerivAt_cos _).comp t hlin
    have hsin_d : HasDerivAt (fun s : ℝ ↦ Real.sin ((s - θ i) / 2))
        (Real.cos ((t - θ i) / 2) * (1 / 2)) t := (Real.hasDerivAt_sin _).comp t hlin
    refine ((hcos.div hsin_d (hsin i)).const_mul (e i)).congr_deriv ?_
    have hs := hsin i
    have hpyth := Real.sin_sq_add_cos_sq ((t - θ i) / 2)
    field_simp [hs]
    linear_combination -(e i) * hpyth
  refine ((HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦ hterm i).const_mul
    (-(1 / 2 : ℝ))).congr_deriv ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma sin_half_sub_ne_zero_of_ne {N : ℕ} {θ : Fin N → ℝ}
    (hθ : ∀ i, θ i ∈ Ioc (-π) π) (hθ_inj : Function.Injective θ) {i₀ j : Fin N} (hj : j ≠ i₀) :
    Real.sin ((θ i₀ - θ j) / 2) ≠ 0 := fun h0 ↦ by
  have hi := hθ i₀; have hj' := hθ j
  rcases lt_trichotomy ((θ i₀ - θ j) / 2) 0 with hneg | heq | hpos
  · exact (Real.sin_neg_of_neg_of_neg_pi_lt hneg (by linarith [hi.1, hj'.2])).ne h0
  · exact hj (hθ_inj (by linarith)).symm
  · exact (Real.sin_pos_of_pos_of_lt_pi hpos (by linarith [hi.2, hj'.1])).ne' h0

private lemma boundaryCotSum_tendsto_nhdsWithin {N : ℕ} {θ : Fin N → ℝ}
    (hθ : ∀ i, θ i ∈ Ioc (-π) π) (hθ_inj : Function.Injective θ)
    {e : Fin N → ℝ} (i₀ : Fin N) :
    ((0 < e i₀ → Tendsto (boundaryCotSum θ e) (𝓝[>] (θ i₀)) atBot) ∧
      (e i₀ < 0 → Tendsto (boundaryCotSum θ e) (𝓝[>] (θ i₀)) atTop)) ∧
    ((0 < e i₀ → Tendsto (boundaryCotSum θ e) (𝓝[<] (θ i₀)) atTop) ∧
      (e i₀ < 0 → Tendsto (boundaryCotSum θ e) (𝓝[<] (θ i₀)) atBot)) := by
  let rest : ℝ → ℝ := fun t ↦ -(1 / 2) * ∑ j ∈ Finset.univ.erase i₀,
    e j * (Real.cos ((t - θ j) / 2) / Real.sin ((t - θ j) / 2))
  have hrest_cont : ContinuousAt rest (θ i₀) := by
    refine continuousAt_const.mul (tendsto_finsetSum _ fun j hj ↦ ?_)
    exact ContinuousAt.tendsto (continuousAt_const.mul
      (((Real.continuous_cos.comp (by fun_prop)).continuousAt).div
        ((Real.continuous_sin.comp (by fun_prop)).continuousAt)
        (sin_half_sub_ne_zero_of_ne hθ hθ_inj (Finset.ne_of_mem_erase hj))))
  have hcos_lim : ∀ s : Set ℝ, Tendsto (fun t ↦ Real.cos ((t - θ i₀) / 2)) (𝓝[s] (θ i₀)) (𝓝 1) :=
    fun _ ↦ (by simp : Real.cos ((θ i₀ - θ i₀) / 2) = 1) ▸
      ((by fun_prop : Continuous fun t : ℝ ↦ Real.cos ((t - θ i₀) / 2)).tendsto (θ i₀)).mono_left
        nhdsWithin_le_nhds
  have hcot_gt : Tendsto (fun t ↦ Real.cos ((t - θ i₀) / 2) / Real.sin ((t - θ i₀) / 2))
      (𝓝[>] (θ i₀)) atTop := by
    have hsin_gt : Tendsto (fun t ↦ Real.sin ((t - θ i₀) / 2)) (𝓝[>] (θ i₀)) (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨(by simp : Real.sin ((θ i₀ - θ i₀) / 2) = 0) ▸
        ((by fun_prop : Continuous fun t : ℝ ↦ Real.sin ((t - θ i₀) / 2)).tendsto
          (θ i₀)).mono_left nhdsWithin_le_nhds,
        by filter_upwards [Ioo_mem_nhdsGT (show θ i₀ < θ i₀ + 2 * π by linarith [Real.pi_pos])]
             with t ht
           exact Real.sin_pos_of_pos_of_lt_pi (by linarith [ht.1]) (by linarith [ht.2])⟩
    exact (Tendsto.pos_mul_atTop zero_lt_one (hcos_lim _)
      (tendsto_inv_nhdsGT_zero.comp hsin_gt)).congr fun _ ↦ (div_eq_mul_inv _ _).symm
  have hcot_lt : Tendsto (fun t ↦ -(Real.cos ((t - θ i₀) / 2) / Real.sin ((t - θ i₀) / 2)))
      (𝓝[<] (θ i₀)) atTop := by
    have hnsin_lt : Tendsto (fun t ↦ -Real.sin ((t - θ i₀) / 2)) (𝓝[<] (θ i₀)) (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨(by simp : -Real.sin ((θ i₀ - θ i₀) / 2) = 0) ▸
        ((by fun_prop : Continuous fun t : ℝ ↦ -Real.sin ((t - θ i₀) / 2)).tendsto
          (θ i₀)).mono_left nhdsWithin_le_nhds,
        by filter_upwards [Ioo_mem_nhdsLT (show θ i₀ - 2 * π < θ i₀ by linarith [Real.pi_pos])]
             with t ht
           exact neg_pos.mpr (Real.sin_neg_of_neg_of_neg_pi_lt
             (show (t - θ i₀) / 2 < 0 by linarith [ht.2])
             (show -π < (t - θ i₀) / 2 by linarith [ht.1]))⟩
    exact (Tendsto.pos_mul_atTop zero_lt_one (hcos_lim _)
      (tendsto_inv_nhdsGT_zero.comp hnsin_lt)).congr fun _ ↦ by dsimp; ring
  have hsplit_gt : boundaryCotSum θ e = fun t ↦
      (-(1 / 2) * e i₀) * (Real.cos ((t - θ i₀) / 2) / Real.sin ((t - θ i₀) / 2)) + rest t :=
    funext fun t ↦ by
      dsimp [boundaryCotSum, rest]; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]; ring
  have hsplit_lt : boundaryCotSum θ e = fun t ↦
      ((1 / 2) * e i₀) * (-(Real.cos ((t - θ i₀) / 2) / Real.sin ((t - θ i₀) / 2))) + rest t :=
    funext fun t ↦ by
      dsimp [boundaryCotSum, rest]; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]; ring
  have hr_lim : ∀ s : Set ℝ, Tendsto rest (𝓝[s] (θ i₀)) (𝓝 (rest (θ i₀))) := fun _ ↦
    hrest_cont.tendsto.mono_left nhdsWithin_le_nhds
  refine ⟨⟨fun hp ↦ ?_, fun hn ↦ ?_⟩, ⟨fun hp ↦ ?_, fun hn ↦ ?_⟩⟩
  · rw [hsplit_gt]
    exact (hcot_gt.const_mul_atTop_of_neg (show -(1 / 2) * e i₀ < 0 by linarith)).atBot_add
      (hr_lim _)
  · rw [hsplit_gt]
    exact (hcot_gt.const_mul_atTop (show 0 < -(1 / 2) * e i₀ by linarith)).atTop_add (hr_lim _)
  · rw [hsplit_lt]
    exact (hcot_lt.const_mul_atTop (show 0 < (1 / 2) * e i₀ by linarith)).atTop_add (hr_lim _)
  · rw [hsplit_lt]
    exact (hcot_lt.const_mul_atTop_of_neg (show (1 / 2) * e i₀ < 0 by linarith)).atBot_add
      (hr_lim _)

private lemma periodic_boundaryCotSum {N : ℕ} (θ e : Fin N → ℝ) :
    Function.Periodic (boundaryCotSum θ e) (2 * π) := fun t ↦ by
  dsimp [boundaryCotSum]; congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [show (t + 2 * π - θ i) / 2 = (t - θ i) / 2 + π by ring, Real.cos_add_pi, Real.sin_add_pi,
    neg_div_neg_eq]

/-! ### Relating `deriv (log ∘ G) (exp (i t))` to `-2 * I * deriv (arctan ∘ u) t` -/

private lemma angular_logDeriv_of_cayley_cot {N : ℕ} (θ e : Fin N → ℝ)
    {G : ℂ → ℂ} (hG_an : AnalyticOnNhd ℂ G (Metric.sphere (0 : ℂ) 1)) {t : ℝ}
    (hsin : ∀ i, Real.sin ((t - θ i) / 2) ≠ 0)
    (hev : (G ∘ circleMap 0 1) =ᶠ[𝓝 t] fun s ↦
      (I * (boundaryCotSum θ e s : ℂ) - 1) / (I * (boundaryCotSum θ e s : ℂ) + 1)) :
    deriv (circleMap 0 1) t • logDeriv G (circleMap 0 1 t) =
      (-2 * I) *
        (((1 / 4) * ∑ i : Fin N, e i / Real.sin ((t - θ i) / 2) ^ 2) /
          (1 + boundaryCotSum θ e t ^ 2) : ℝ) := by
  let γ : ℝ → ℂ := circleMap 0 1
  let R : ℝ → ℂ := fun s ↦ (I * (boundaryCotSum θ e s : ℂ) - 1) /
    (I * (boundaryCotSum θ e s : ℂ) + 1)
  have hden_ne : ∀ s : ℝ, I * (boundaryCotSum θ e s : ℂ) + 1 ≠ 0 := fun s h0 ↦ by
    have := congrArg Complex.re h0; simp at this
  have hdγ : HasDerivAt γ (deriv γ t) t := (differentiable_circleMap 0 1 t).hasDerivAt
  have hGγ_deriv : HasDerivAt (G ∘ γ) (deriv γ t * deriv G (γ t)) t :=
    (((hG_an (γ t) (circleMap_mem_sphere 0 zero_le_one t)).differentiableAt.hasDerivAt).scomp t
      hdγ).congr_deriv (by rw [smul_eq_mul])
  set u₀ : ℝ := boundaryCotSum θ e t
  set u'₀ : ℝ := (1 / 4) * ∑ i : Fin N, e i / Real.sin ((t - θ i) / 2) ^ 2
  have hu_c : HasDerivAt (fun s : ℝ ↦ (boundaryCotSum θ e s : ℂ)) (u'₀ : ℂ) t :=
    (hasDerivAt_boundaryCotSum θ e hsin).ofReal_comp
  have hR_deriv : HasDerivAt R ((2 * I * (u'₀ : ℂ)) / (I * (u₀ : ℂ) + 1) ^ 2) t := by
    have hnum : HasDerivAt (fun s : ℝ ↦ I * (boundaryCotSum θ e s : ℂ) - 1) (I * (u'₀ : ℂ)) t := by
      simpa using (hu_c.const_mul I).sub_const 1
    have hden : HasDerivAt (fun s : ℝ ↦ I * (boundaryCotSum θ e s : ℂ) + 1) (I * (u'₀ : ℂ)) t := by
      simpa using (hu_c.const_mul I).add_const 1
    exact ((hnum.div hden (hden_ne t)).congr_deriv (by congr 1; ring))
  have hderiv_eq : deriv γ t * deriv G (γ t) = (2 * I * (u'₀ : ℂ)) / (I * (u₀ : ℂ) + 1) ^ 2 :=
    (hGγ_deriv.congr_of_eventuallyEq hev.symm).unique hR_deriv
  have hval_eq : G (γ t) = (I * (u₀ : ℂ) - 1) / (I * (u₀ : ℂ) + 1) := hev.eq_of_nhds
  have hnum_ne : I * (u₀ : ℂ) - 1 ≠ 0 := fun h0 ↦ by
    have := congrArg Complex.re h0; simp at this
  have hprod_sq : (I * (u₀ : ℂ) + 1) * (I * (u₀ : ℂ) - 1) = -(((1 + u₀ ^ 2 : ℝ) : ℂ)) := by
    push_cast
    calc
      (I * (u₀ : ℂ) + 1) * (I * (u₀ : ℂ) - 1) = I ^ 2 * (u₀ : ℂ) ^ 2 - 1 := by ring
      _ = -(1 + (u₀ : ℂ) ^ 2) := by rw [I_sq]; ring
  have hd1 : I * (u₀ : ℂ) + 1 ≠ 0 := hden_ne t
  rw [smul_eq_mul, logDeriv_apply, ← mul_div_assoc, hderiv_eq, hval_eq]
  change 2 * I * (u'₀ : ℂ) / (I * (u₀ : ℂ) + 1) ^ 2 / ((I * (u₀ : ℂ) - 1) / (I * (u₀ : ℂ) + 1)) =
    (-2 * I) * ((u'₀ / (1 + u₀ ^ 2) : ℝ) : ℂ)
  rw [Complex.ofReal_div]
  calc
    2 * I * (u'₀ : ℂ) / (I * (u₀ : ℂ) + 1) ^ 2 / ((I * (u₀ : ℂ) - 1) / (I * (u₀ : ℂ) + 1)) =
      2 * I * (u'₀ : ℂ) / ((I * (u₀ : ℂ) + 1) * (I * (u₀ : ℂ) - 1)) := by
        field_simp [hd1, hnum_ne]
    _ = 2 * I * (u'₀ : ℂ) / (-(((1 + u₀ ^ 2 : ℝ) : ℂ))) := by rw [hprod_sq]
    _ = (-2 * I) * ((u'₀ : ℂ) / (((1 + u₀ ^ 2 : ℝ) : ℂ))) := by ring

private lemma circleMap_ne_of_sin_half_ne {N : ℕ} {w : Fin N → Circle} {θ : Fin N → ℝ}
    (hθ : ∀ i, Complex.exp ((θ i : ℂ) * I) = (w i : ℂ)) {s : ℝ}
    (hs : ∀ i, Real.sin ((s - θ i) / 2) ≠ 0) (i : Fin N) :
    circleMap 0 1 s ≠ (w i : ℂ) := fun heq ↦ by
  have hz : circleMap 0 1 s = Complex.exp ((s : ℂ) * I) := by simp [circleMap]
  rw [hz, ← hθ i] at heq
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp heq
  have hsub : (s - θ i : ℂ) * I = (n : ℂ) * (2 * π * I) := by linear_combination hn
  have hre : s - θ i = n * (2 * π) := by
    have := mul_right_cancel₀ I_ne_zero (by linear_combination hsub :
      ((s - θ i : ℂ) - n * (2 * π)) * I = 0 * I)
    exact_mod_cast sub_eq_zero.mp this
  exact hs i (by rw [hre, show (n * (2 * π)) / 2 = n * π by ring]; exact Real.sin_int_mul_pi n)

/-! ### Integrating the angular derivative across sorted prevertex arcs -/

private lemma integral_arc_eq_endpoint_signs {K : ℝ → ℂ} (hK : Continuous K) {a b : ℝ}
    (hab : a < b) {u u' : ℝ → ℝ}
    (hK_eq : ∀ t ∈ Ioo a b, K t = (-2 * I) * ((u' t / (1 + u t ^ 2) : ℝ) : ℂ))
    (hu_deriv : ∀ t ∈ Ioo a b, HasDerivAt u (u' t) t) {sa sb : ℝ}
    (hua : Tendsto (fun t ↦ Real.arctan (u t)) (𝓝[>] a) (𝓝 sa))
    (hub : Tendsto (fun t ↦ Real.arctan (u t)) (𝓝[<] b) (𝓝 sb)) :
    (∫ t in a..b, K t) = (-2 * I) * ((sb - sa : ℝ) : ℂ) := by
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hab
    (f := fun t : ℝ ↦ (-2 * I) * ((Real.arctan (u t) : ℝ) : ℂ)) (f' := K)
    (fun t ht ↦ (((Real.hasDerivAt_arctan (u t)).comp t
      (hu_deriv t ht)).ofReal_comp.const_mul (-2 * I)).congr_deriv
      (by rw [hK_eq t ht]; push_cast; ring))
    (hK.intervalIntegrable a b) (hua.ofReal.const_mul (-2 * I)) (hub.ofReal.const_mul (-2 * I))
  rw [hFTC]; push_cast; ring

private lemma circleIntegral_eq_sign_sum {N : ℕ} (hN : 1 ≤ N) (w : Fin N → Circle)
    (hw : Function.Injective w) (e : Fin N → ℝ) (he : ∀ i, e i ≠ 0)
    {G : ℂ → ℂ} (hG_an : AnalyticOnNhd ℂ G (Metric.sphere (0 : ℂ) 1))
    (hG_ne : ∀ z ∈ Metric.sphere (0 : ℂ) 1, G z ≠ 0)
    (hK_arc : ∀ (θ : Fin N → ℝ), (∀ i, Complex.exp ((θ i : ℂ) * I) = (w i : ℂ)) →
      ∀ t : ℝ, (∀ i, Real.sin ((t - θ i) / 2) ≠ 0) →
        deriv (circleMap 0 1) t • logDeriv G (circleMap 0 1 t) =
          (-2 * I) *
            (((1 / 4) * ∑ i : Fin N, e i / Real.sin ((t - θ i) / 2) ^ 2) /
              (1 + boundaryCotSum θ e t ^ 2) : ℝ)) :
    (∮ z in C(0, 1), logDeriv G z) =
      2 * (π : ℂ) * I *
        ((((Finset.univ.filter fun i : Fin N ↦ e i < 0).card : ℕ) : ℂ) -
          (((Finset.univ.filter fun i : Fin N ↦ 0 < e i).card : ℕ) : ℂ)) := by
  classical
  let θ : Fin N → ℝ := fun i ↦ (w i : ℂ).arg
  have hθ_mem : ∀ i, θ i ∈ Ioc (-π) π := fun i ↦
    ⟨Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩
  have hθ_exp : ∀ i, Complex.exp ((θ i : ℂ) * I) = (w i : ℂ) := fun i ↦ by
    have h := Complex.norm_mul_exp_arg_mul_I (w i : ℂ)
    rw [Circle.norm_coe, Complex.ofReal_one, one_mul] at h; exact h
  have hθ_inj : Function.Injective θ := fun i j hij ↦
    hw (Circle.coe_injective (by rw [← hθ_exp i, ← hθ_exp j, hij]))
  let S : Finset ℝ := Finset.univ.image θ
  have hS_card : S.card = N := by rw [Finset.card_image_of_injective _ hθ_inj, Finset.card_fin]
  let emb : Fin N ↪o ℝ := S.orderEmbOfFin hS_card
  have hemb_inv : ∀ k : Fin N, ∃ i : Fin N, θ i = emb k := fun k ↦ by
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (Finset.orderEmbOfFin_mem S hS_card k); exact ⟨i, hi⟩
  let σ_inv : Fin N → Fin N := fun k ↦ Classical.choose (hemb_inv k)
  have hσ_eq : ∀ k : Fin N, θ (σ_inv k) = emb k := fun k ↦ Classical.choose_spec (hemb_inv k)
  let σ : Fin N ≃ Fin N := Equiv.ofBijective σ_inv
    (Finite.injective_iff_bijective.mp fun k₁ k₂ hk ↦
      emb.injective (by rw [← hσ_eq k₁, ← hσ_eq k₂, hk]))
  have hθσ : ∀ k : Fin N, θ (σ k) = emb k := hσ_eq
  let K : ℝ → ℂ := fun t ↦ deriv (circleMap 0 1) t • logDeriv G (circleMap 0 1 t)
  have hK_cont : Continuous K := by
    have hd1 : Continuous (deriv (circleMap 0 1)) := by
      rw [funext (deriv_circleMap 0 1)]; exact (continuous_circleMap 0 1).mul continuous_const
    exact hd1.smul ((hG_an.deriv.continuousOn.div hG_an.continuousOn hG_ne).comp_continuous
      (continuous_circleMap 0 1) fun s ↦ circleMap_mem_sphere 0 zero_le_one s)
  have hK_per : Function.Periodic K (2 * π) := fun t ↦ by
    dsimp [K]; rw [periodic_circleMap 0 1 t]; simp [deriv_circleMap, periodic_circleMap 0 1 t]
  let idx0 : Fin N := ⟨0, by omega⟩
  let a : ℕ → ℝ := fun k ↦ if hk : k < N then emb ⟨k, hk⟩ else emb idx0 + 2 * π
  have ha0 : a 0 = emb idx0 := by simp [a, show 0 < N by omega, idx0]
  have haN : a N = emb idx0 + 2 * π := by simp [a]
  have hcircle :
      (∮ z in C(0, 1), logDeriv G z) = ∑ k ∈ Finset.range N, ∫ t in a k..a (k + 1), K t := by
    rw [circleIntegral, ← zero_add (2 * π), ← hK_per.intervalIntegral_add_eq (a 0) 0, ha0, ← haN,
      ← ha0]
    exact (intervalIntegral.sum_integral_adjacent_intervals
      fun k _ ↦ hK_cont.intervalIntegrable _ _).symm
  let sgn : Fin N → ℝ := fun i ↦ if 0 < e i then -1 else 1
  have hatan_right : ∀ i : Fin N,
      Tendsto (fun t ↦ Real.arctan (boundaryCotSum θ e t)) (𝓝[>] (θ i)) (𝓝 ((π / 2) * sgn i)) :=
    fun i ↦ by
      rcases lt_or_gt_of_ne (he i) with hneg | hpos
      · rw [show (π / 2) * sgn i = π / 2 by simp [sgn, not_lt.mpr hneg.le]]
        exact (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
          ((boundaryCotSum_tendsto_nhdsWithin hθ_mem hθ_inj i).1.2 hneg)
      · rw [show (π / 2) * sgn i = -(π / 2) by simp [sgn, hpos]]
        exact (Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp
          ((boundaryCotSum_tendsto_nhdsWithin hθ_mem hθ_inj i).1.1 hpos)
  have hatan_left : ∀ i : Fin N,
      Tendsto (fun t ↦ Real.arctan (boundaryCotSum θ e t)) (𝓝[<] (θ i))
        (𝓝 (-(π / 2) * sgn i)) := fun i ↦ by
    rcases lt_or_gt_of_ne (he i) with hneg | hpos
    · rw [show -(π / 2) * sgn i = -(π / 2) by simp [sgn, not_lt.mpr hneg.le]]
      exact (Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp
        ((boundaryCotSum_tendsto_nhdsWithin hθ_mem hθ_inj i).2.2 hneg)
    · rw [show -(π / 2) * sgn i = π / 2 by simp [sgn, hpos]]
      exact (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
        ((boundaryCotSum_tendsto_nhdsWithin hθ_mem hθ_inj i).2.1 hpos)
  have harc_val : ∀ k : Fin N,
      (∫ t in a k.1..a (k.1 + 1), K t) =
        (-2 * I) * (((-(π / 2) * sgn (σ ⟨(k.1 + 1) % N, Nat.mod_lt _ (by omega)⟩) -
          (π / 2) * sgn (σ k)) : ℝ) : ℂ) := by
    intro k
    have hak : a k.1 = emb k := by simp [a, k.2]
    by_cases hlast : k.1 + 1 < N
    · let k1 : Fin N := ⟨k.1 + 1, hlast⟩
      have hak1 : a (k.1 + 1) = emb k1 := by simp [a, hlast, k1]
      have hmod : (⟨(k.1 + 1) % N, Nat.mod_lt _ (by omega)⟩ : Fin N) = k1 := by
        ext; exact Nat.mod_eq_of_lt hlast
      rw [hak, hak1, hmod]
      have hlt : emb k < emb k1 := emb.strictMono (Nat.lt_succ_self k.1)
      have hsin_arc : ∀ t ∈ Ioo (emb k) (emb k1),
          ∀ i : Fin N, Real.sin ((t - θ i) / 2) ≠ 0 := by
        intro t ht i h0
        obtain ⟨m, rfl⟩ := σ.surjective i; rw [hθσ m] at h0
        have hm_ne : emb m < emb k ∨ emb k1 < emb m ∨ emb m = emb k ∨ emb m = emb k1 := by
          rcases lt_trichotomy m k with h1 | rfl | h1
          · exact Or.inl (emb.strictMono h1)
          · exact Or.inr (Or.inr (Or.inl rfl))
          · rcases eq_or_lt_of_le (Nat.succ_le_of_lt h1) with heq | hgt
            · exact Or.inr (Or.inr (Or.inr (congrArg emb (Fin.ext heq.symm))))
            · exact Or.inr (Or.inl (emb.strictMono hgt))
        have hsub_ne : t - emb m ≠ 0 := by
          rcases hm_ne with h1 | h1 | h1 | h1 <;> linarith [ht.1, ht.2]
        have ht_in : t ∈ Ioo (-π) π :=
          ⟨lt_of_le_of_lt (hθ_mem (σ k)).1.le (by rw [hθσ]; exact ht.1),
           lt_of_lt_of_le ht.2 (by rw [← hθσ]; exact (hθ_mem _).2)⟩
        have hm_in := hθ_mem (σ m); rw [hθσ] at hm_in
        rcases lt_or_gt_of_ne hsub_ne with hneg | hpos
        · exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith)
            (by linarith [ht_in.1, hm_in.2])).ne h0
        · exact (Real.sin_pos_of_pos_of_lt_pi (by linarith)
            (by linarith [ht_in.2, hm_in.1])).ne' h0
      exact integral_arc_eq_endpoint_signs hK_cont hlt
        (fun t ht ↦ hK_arc θ hθ_exp t (hsin_arc t ht))
        (fun t ht ↦ hasDerivAt_boundaryCotSum θ e (hsin_arc t ht))
        (by rw [← hθσ k]; exact hatan_right (σ k))
        (by rw [← hθσ k1]; exact hatan_left (σ k1))
    · have hk_eq : k.1 + 1 = N := by omega
      rw [hak, show a (k.1 + 1) = emb idx0 + 2 * π by simp [a, hlast],
        show (⟨(k.1 + 1) % N, Nat.mod_lt _ (by omega)⟩ : Fin N) = idx0 by ext; simp [hk_eq, idx0]]
      have hlt : emb k < emb idx0 + 2 * π := by
        have hk_in := hθ_mem (σ k); rw [hθσ] at hk_in
        have h0_in := hθ_mem (σ idx0); rw [hθσ] at h0_in; linarith [hk_in.2, h0_in.1]
      have hsin_arc : ∀ t ∈ Ioo (emb k) (emb idx0 + 2 * π),
          ∀ i : Fin N, Real.sin ((t - θ i) / 2) ≠ 0 := by
        intro t ht i h0
        obtain ⟨m, rfl⟩ := σ.surjective i; rw [hθσ m] at h0
        have hm_le_k : emb m ≤ emb k := emb.monotone (Fin.le_iff_val_le_val.mpr (by omega))
        have h0_le_m : emb idx0 ≤ emb m := emb.monotone (Fin.le_iff_val_le_val.mpr (Nat.zero_le _))
        exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [ht.1]) (by linarith [ht.2])).ne' h0
      have hshift : Tendsto (fun t : ℝ ↦ t - 2 * π) (𝓝[<] (θ (σ idx0) + 2 * π))
          (𝓝[<] (θ (σ idx0))) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
        · have hlim := ((by fun_prop : Continuous fun t : ℝ ↦ t - 2 * π).tendsto
            (θ (σ idx0) + 2 * π)).mono_left (nhdsWithin_le_nhds (s := Iio (θ (σ idx0) + 2 * π)))
          simpa only [add_sub_cancel_right] using hlim
        · filter_upwards [self_mem_nhdsWithin] with t ht
          exact sub_lt_iff_lt_add.mpr ht
      have hper_eq : boundaryCotSum θ e = fun t ↦ boundaryCotSum θ e (t - 2 * π) :=
        funext fun t ↦ by
          have hp := periodic_boundaryCotSum θ e (t - 2 * π); rwa [sub_add_cancel] at hp
      refine integral_arc_eq_endpoint_signs hK_cont hlt
        (fun t ht ↦ hK_arc θ hθ_exp t (hsin_arc t ht))
        (fun t ht ↦ hasDerivAt_boundaryCotSum θ e (hsin_arc t ht))
        (by rw [← hθσ k]; exact hatan_right (σ k)) ?_
      rw [← hθσ idx0, hper_eq]; exact (hatan_left (σ idx0)).comp hshift
  rw [hcircle, ← Fin.sum_univ_eq_sum_range (fun k ↦ ∫ t in a k..a (k + 1), K t) N,
    Finset.sum_congr rfl fun k _ ↦ harc_val k, ← Finset.mul_sum]
  let cyc : Fin N ≃ Fin N := Equiv.ofBijective
    (fun k : Fin N ↦ (⟨(k.1 + 1) % N, Nat.mod_lt _ (by omega)⟩ : Fin N))
    (Finite.injective_iff_bijective.mp fun k₁ k₂ hk ↦ by
      have hv : (k₁.1 + 1) % N = (k₂.1 + 1) % N := congrArg Fin.val hk
      ext
      by_cases h1 : k₁.1 + 1 < N <;> by_cases h2 : k₂.1 + 1 < N
      · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hv; omega
      · have hk2 : k₂.1 + 1 = N := by omega
        rw [Nat.mod_eq_of_lt h1, hk2, Nat.mod_self] at hv; omega
      · have hk1 : k₁.1 + 1 = N := by omega
        rw [hk1, Nat.mod_self, Nat.mod_eq_of_lt h2] at hv; omega
      · omega)
  have hsum_diff :
      (∑ k : Fin N, (((-(π / 2) * sgn (σ (cyc k)) - (π / 2) * sgn (σ k)) : ℝ) : ℂ)) =
        -(π : ℂ) * ((∑ i : Fin N, sgn i : ℝ) : ℂ) := by
    rw [← Complex.ofReal_sum]
    have hreal : (∑ k : Fin N, (-(π / 2) * sgn (σ (cyc k)) - (π / 2) * sgn (σ k))) =
        -π * ∑ i : Fin N, sgn i := by
      simp_rw [sub_eq_add_neg, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [show (∑ k : Fin N, -((π / 2) * sgn (σ k))) = -(π / 2) * ∑ k : Fin N, sgn (σ k) by
          rw [Finset.sum_neg_distrib, ← Finset.mul_sum]; ring,
        Equiv.sum_comp cyc (fun i ↦ sgn (σ i)), Equiv.sum_comp σ sgn]; ring
    rw [hreal]; push_cast; ring
  have hsgn_eval : (∑ i : Fin N, sgn i) =
      ((Finset.univ.filter fun i : Fin N ↦ e i < 0).card : ℝ) -
        ((Finset.univ.filter fun i : Fin N ↦ 0 < e i).card : ℝ) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin N ↦ 0 < e i) sgn,
      show (Finset.univ.filter fun i : Fin N ↦ ¬ 0 < e i) =
        Finset.univ.filter fun i : Fin N ↦ e i < 0 by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h ↦ lt_of_le_of_ne (not_lt.mp h) (he i), fun h ↦ not_lt.mpr h.le⟩,
      Finset.sum_congr rfl fun i hi ↦ show sgn i = -1 by simp [sgn, (Finset.mem_filter.mp hi).2],
      Finset.sum_congr rfl fun i hi ↦
        show sgn i = 1 by simp [sgn, not_lt.mpr (Finset.mem_filter.mp hi).2.le]]
    simp; ring
  change (-2 * I) *
    (∑ k : Fin N, (((-(π / 2) * sgn (σ (cyc k)) - (π / 2) * sgn (σ k)) : ℝ) : ℂ)) = _
  rw [hsum_diff, hsgn_eval]; push_cast; ring

private lemma filter_neg_add_filter_pos_card {N : ℕ} (e : Fin N → ℝ) (he : ∀ i, e i ≠ 0) :
    (Finset.univ.filter fun i : Fin N ↦ e i < 0).card +
      (Finset.univ.filter fun i : Fin N ↦ 0 < e i).card = N := by
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin N)))
    (p := fun i : Fin N ↦ e i < 0)
  rwa [show (Finset.univ.filter fun i : Fin N ↦ ¬ e i < 0) =
      Finset.univ.filter fun i : Fin N ↦ 0 < e i by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h ↦ lt_of_le_of_ne (not_lt.mp h) (he i).symm, fun h ↦ not_lt.mpr h.le⟩,
    Finset.card_fin] at h

/-! ### Main Chuaqui–Duren–Osgood (2014) vertex-count theorems -/

private lemma pow_blaschke_div_analytic_and_ne (d : ℕ) (u_k u_m : Circle)
    {A_k A_m : Multiset ℂ} (hAk : Complex.IsUnitDiscBlaschkeZeros A_k)
    (hAm : Complex.IsUnitDiscBlaschkeZeros A_m) :
    AnalyticOnNhd ℂ (fun z ↦
        z ^ d * (Complex.blaschkeProduct u_k A_k z / Complex.blaschkeProduct u_m A_m z))
      (Metric.sphere (0 : ℂ) 1) ∧
    ∀ z ∈ Metric.sphere (0 : ℂ) 1,
      z ^ d * (Complex.blaschkeProduct u_k A_k z / Complex.blaschkeProduct u_m A_m z) ≠ 0 :=
  ⟨fun z hz ↦ (by fun_prop : AnalyticAt ℂ (fun y : ℂ ↦ y ^ d) z).mul
    ((Complex.analyticOnNhd_blaschkeProduct_closedBall u_k hAk z (sphere_subset_closedBall hz)).div
      (Complex.analyticOnNhd_blaschkeProduct_closedBall u_m hAm z (sphere_subset_closedBall hz))
      (norm_ne_zero_iff.mp (by
        rw [Complex.norm_blaschkeProduct_eq_one u_m hAm hz]; exact one_ne_zero))),
   fun z hz ↦ norm_ne_zero_iff.mp (by
     rw [norm_mul, norm_pow, mem_sphere_zero_iff_norm.mp hz, one_pow, one_mul, norm_div,
       Complex.norm_blaschkeProduct_eq_one u_k hAk hz,
       Complex.norm_blaschkeProduct_eq_one u_m hAm hz, div_one]
     exact one_ne_zero)⟩

/-- **Chuaqui–Duren–Osgood (2014) convex and concave vertex counts for interior polygons**:
When `w : Fin N → Circle` is injective, `e : Fin N → ℝ` satisfies `∀ i, e i ≠ 0` and
`∑ i, e i = -2`, and `B_k, B_m` are unit-disc Blaschke products with `A_k.card + A_m.card + 1 = N`
and `z * (B_k z / B_m z) = (z * ∑ e_i/(z - w_i)) / (2 + z * ∑ e_i/(z - w_i))` on
`Metric.sphere 0 1 \ range w`, `A_k.card + 1` equals the number of convex vertices
`#{i | e i < 0}` and `A_m.card` equals the number of concave vertices `#{i | 0 < e i}`. -/
theorem vertex_counts_of_interior_blaschkeQuotient {N : ℕ} (w : Fin N → Circle)
    (hw : Function.Injective w) (e : Fin N → ℝ) (he : ∀ i, e i ≠ 0)
    (hsum : ∑ i, e i = -2) {u_k u_m : Circle} {A_k A_m : Multiset ℂ}
    (hAk : Complex.IsUnitDiscBlaschkeZeros A_k) (hAm : Complex.IsUnitDiscBlaschkeZeros A_m)
    (hcard : A_k.card + A_m.card + 1 = N)
    (hsphere : ∀ z ∈ Metric.sphere (0 : ℂ) 1, (∀ i, z ≠ (w i : ℂ)) →
      z * (Complex.blaschkeProduct u_k A_k z / Complex.blaschkeProduct u_m A_m z) =
        (z * ∑ i : Fin N, (e i : ℂ) / (z - (w i : ℂ))) /
          (2 + z * ∑ i : Fin N, (e i : ℂ) / (z - (w i : ℂ)))) :
    A_k.card + 1 = (Finset.univ.filter fun i : Fin N ↦ e i < 0).card ∧
      A_m.card = (Finset.univ.filter fun i : Fin N ↦ 0 < e i).card := by
  obtain ⟨hG_an, hG_ne⟩ := pow_blaschke_div_analytic_and_ne 1 u_k u_m hAk hAm
  have h1 := circleIntegral_logDeriv_pow_blaschke_div 1 u_k u_m hAk hAm
  have h2 := circleIntegral_eq_sign_sum (by omega) w hw e he hG_an hG_ne fun θ hθ t hsin ↦ by
    have hopen : IsOpen {s : ℝ | ∀ i : Fin N, Real.sin ((s - θ i) / 2) ≠ 0} := by
      rw [Set.ofPred_forall]
      exact isOpen_iInter_of_finite fun i ↦
        isOpen_compl_singleton.preimage (Real.continuous_sin.comp (by fun_prop))
    refine angular_logDeriv_of_cayley_cot θ e hG_an hsin ?_
    filter_upwards [hopen.mem_nhds hsin] with s hs
    simp only [Function.comp_apply, pow_one]
    rw [hsphere _ (circleMap_mem_sphere 0 zero_le_one s) (circleMap_ne_of_sin_half_ne hθ hs),
      circleMap_sum_eq_boundaryCotSum w e θ hθ hs, hsum]
    push_cast; congr 1 <;> ring
  have hpi_ne : (2 * (π : ℂ) * I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
  have hint_diff : (1 + A_k.card : ℤ) - (A_m.card : ℤ) =
      ((Finset.univ.filter fun i : Fin N ↦ e i < 0).card : ℤ) -
        ((Finset.univ.filter fun i : Fin N ↦ 0 < e i).card : ℤ) := by
    exact_mod_cast mul_left_cancel₀ hpi_ne (h1.symm.trans h2)
  have hfilter_sum := filter_neg_add_filter_pos_card e he
  omega

/-- **Chuaqui–Duren–Osgood (2014) convex and concave vertex counts for exterior polygons**:
When `w : Fin N → Circle` is injective, `e : Fin N → ℝ` satisfies `∀ i, e i ≠ 0` and
`∑ i, e i = 2`, and `B_k, B_m` are unit-disc Blaschke products with `A_k.card + A_m.card + 2 = N`
and `z ^ 2 * (B_k z / B_m z) = (2 + z * (-2/z + ∑ e_i/(z - w_i))) / (z * (-2/z + ∑ e_i/(z - w_i)))`
on `Metric.sphere 0 1 \ range w`, `A_k.card + 2` equals `#{i | 0 < e i}` (the number of convex
vertices of the bounded polygon, where `e i = -e_int i > 0`) and `A_m.card` equals `#{i | e i < 0}`
(the number of concave vertices). -/
theorem vertex_counts_of_exterior_blaschkeQuotient {N : ℕ} (w : Fin N → Circle)
    (hw : Function.Injective w) (e : Fin N → ℝ) (he : ∀ i, e i ≠ 0)
    (hsum : ∑ i, e i = 2) {u_k u_m : Circle} {A_k A_m : Multiset ℂ}
    (hAk : Complex.IsUnitDiscBlaschkeZeros A_k) (hAm : Complex.IsUnitDiscBlaschkeZeros A_m)
    (hcard : A_k.card + A_m.card + 2 = N)
    (hsphere : ∀ z ∈ Metric.sphere (0 : ℂ) 1, (∀ i, z ≠ (w i : ℂ)) →
      z ^ 2 * (Complex.blaschkeProduct u_k A_k z / Complex.blaschkeProduct u_m A_m z) =
        (2 + z * (-2 / z + ∑ i : Fin N, (e i : ℂ) / (z - (w i : ℂ)))) /
          (z * (-2 / z + ∑ i : Fin N, (e i : ℂ) / (z - (w i : ℂ))))) :
    A_k.card + 2 = (Finset.univ.filter fun i : Fin N ↦ 0 < e i).card ∧
      A_m.card = (Finset.univ.filter fun i : Fin N ↦ e i < 0).card := by
  obtain ⟨hG_an, hG_ne⟩ := pow_blaschke_div_analytic_and_ne 2 u_k u_m hAk hAm
  let G : ℂ → ℂ := fun z ↦
    z ^ 2 * (Complex.blaschkeProduct u_k A_k z / Complex.blaschkeProduct u_m A_m z)
  let G_inv : ℂ → ℂ := fun z ↦ (G z)⁻¹
  have hGinv_an : AnalyticOnNhd ℂ G_inv (Metric.sphere (0 : ℂ) 1) :=
    fun z hz ↦ (hG_an z hz).inv (hG_ne z hz)
  have h1 := circleIntegral_logDeriv_pow_blaschke_div 2 u_k u_m hAk hAm
  have hlog_inv : Set.EqOn (logDeriv G_inv) (fun z ↦ -logDeriv G z) (Metric.sphere (0 : ℂ) 1) :=
    fun z hz ↦ by
      have hcomp := logDeriv_comp (f := Inv.inv) (g := G) (differentiableAt_inv (hG_ne z hz))
        (hG_an z hz).differentiableAt
      rw [show Inv.inv ∘ G = G_inv from rfl, logDeriv_inv] at hcomp
      dsimp only; rw [hcomp, logDeriv_apply]; ring
  have h_int_neg : (∮ z in C(0, 1), logDeriv G_inv z) = -(∮ z in C(0, 1), logDeriv G z) := by
    rw [circleIntegral.integral_congr zero_le_one hlog_inv]
    simp [circleIntegral, intervalIntegral.integral_neg]
  have h2 := circleIntegral_eq_sign_sum (by omega) w hw e he hGinv_an
    (fun z hz ↦ inv_ne_zero (hG_ne z hz)) fun θ hθ t hsin ↦ by
      have hopen : IsOpen {s : ℝ | ∀ i : Fin N, Real.sin ((s - θ i) / 2) ≠ 0} := by
        rw [Set.ofPred_forall]
        exact isOpen_iInter_of_finite fun i ↦
          isOpen_compl_singleton.preimage (Real.continuous_sin.comp (by fun_prop))
      refine angular_logDeriv_of_cayley_cot θ e hGinv_an hsin ?_
      filter_upwards [hopen.mem_nhds hsin] with s hs
      have hz0 : circleMap 0 1 s ≠ 0 := norm_ne_zero_iff.mp (by
        rw [mem_sphere_zero_iff_norm.mp (circleMap_mem_sphere 0 zero_le_one s)]; exact one_ne_zero)
      change (G (circleMap 0 1 s))⁻¹ = _
      dsimp [G]
      rw [hsphere _ (circleMap_mem_sphere 0 zero_le_one s) (circleMap_ne_of_sin_half_ne hθ hs),
        inv_div, mul_add, mul_div_cancel₀ _ hz0, circleMap_sum_eq_boundaryCotSum w e θ hθ hs, hsum]
      push_cast; congr 1 <;> ring
  have hpi_ne : (2 * (π : ℂ) * I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
  have heq_G : (∮ z in C(0, 1), logDeriv G z) =
      2 * (π : ℂ) * I *
        ((((Finset.univ.filter fun i : Fin N ↦ 0 < e i).card : ℕ) : ℂ) -
          (((Finset.univ.filter fun i : Fin N ↦ e i < 0).card : ℕ) : ℂ)) := by
    linear_combination -h2 + h_int_neg
  have hint_diff : (2 + A_k.card : ℤ) - (A_m.card : ℤ) =
      ((Finset.univ.filter fun i : Fin N ↦ 0 < e i).card : ℤ) -
        ((Finset.univ.filter fun i : Fin N ↦ e i < 0).card : ℤ) := by
    exact_mod_cast mul_left_cancel₀ hpi_ne (h1.symm.trans heq_G)
  have hfilter_sum := filter_neg_add_filter_pos_card e he
  omega

end PolygonalWinding

end Papers.arxiv_2510_20065
