module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ken Nagai, "Beyond the Euler--Mascheroni
   Constant: A Family of Functionals", arXiv:2509.22289 (v1), https://arxiv.org/abs/2509.22289.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Clausen
public import Papers.arxiv_2509_22289.Defs
public import Papers.arxiv_2509_22289.Generating
public import Papers.arxiv_2509_22289.Identities

import PaperLib.Analysis.SpecialFunctions.ClausenIdentities
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Odd-Weight Clausen Origin and Main Theorem Synthesis

This module formalizes:

1. **Remark 3.2 (Clausen origin, exact closed form)**: for every $m \ge 1$ and every
   $\theta \in \mathbb{R}$ with $0 < |\theta| < 2\pi$,
   $$\mathrm{Cl}_{2m+1}(\theta)
     = \sum_{r=0}^{m-1} \mathrm{Re}\,\zeta(2m + 1 - 2r)\,\frac{(-1)^r \theta^{2r}}{(2r)!}
       + \frac{(-1)^m \theta^{2m}}{(2m)!}
         \Bigl(g_{2m}\!\Bigl(\frac{|\theta|}{2\pi}\Bigr) + H_{2m} - \log|\theta|\Bigr).$$
   In `arXiv:2509.22289v1` Remark 3.2, the regularizing term is abbreviated with $+\cdots$ and
   carries the sign convention of Proposition 2.1.
2. **Theorem 1 (Main Theorem)**: unified synthesis of the properties of the regularized family
   $g_n(x)$ on $(0, 1)$ (small-$x$ normalization, integral representation, differential form,
   ladder relation and large-$n$ decay, umbral generating function, and Clausen origin).

## Main declarations

* `Papers.arxiv_2509_22289.multipleClausen_odd_eq_sum_sub_g`: exact odd-weight Clausen expansion
  in terms of $g_{2m}(|\theta|/(2\pi))$ for $0 < |\theta| < 2\pi$ (Remark 3.2).
* `Papers.arxiv_2509_22289.main_theorem`: unified synthesis of Theorem 1 of `arXiv:2509.22289v1`.

## Source correspondence

* `backup00_beyond_gamma_v1.0.tex` (`arXiv:2509.22289v1`):
  - Remark 3.2 (Clausen origin): `multipleClausen_odd_eq_sum_sub_g`.
  - Theorem 1 (Main Theorem): `main_theorem`.
-/

@[expose] public section

open Filter Finset MeasureTheory Set
open scoped Asymptotics Nat Topology

namespace Papers.arxiv_2509_22289

/-! ### Elementary Sine Moment Recurrence -/

private lemma integral_one_sub_zero_mul_sin {a : ℝ} (ha : a ≠ 0) :
    ∫ u in (0 : ℝ)..1, (1 - u) ^ 0 * Real.sin (a * u) = (1 - Real.cos a) / a := by
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ -Real.cos (a * t) / a)
        ((1 - u) ^ 0 * Real.sin (a * u)) u := by
    intro u _
    have h1 : HasDerivAt (fun t : ℝ ↦ a * t) a u := by
      simpa using (hasDerivAt_id u).const_mul a
    have h2 := ((Real.hasDerivAt_cos (a * u)).comp u h1).neg.div_const a
    refine h2.congr_deriv ?_
    simp only [pow_zero, one_mul]
    field_simp [ha]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous fun u : ℝ ↦ (1 - u) ^ 0 * Real.sin (a * u)).intervalIntegrable 0 1)]
  simp only [mul_one, mul_zero, Real.cos_zero]
  ring

private lemma integral_one_sub_even_mul_sin_succ (r : ℕ) {a : ℝ} (ha : a ≠ 0) :
    ∫ u in (0 : ℝ)..1, (1 - u) ^ (2 * (r + 1)) * Real.sin (a * u) =
      1 / a - (((2 * r + 2 : ℕ) : ℝ) * ((2 * r + 1 : ℕ) : ℝ)) / a ^ 2 *
        ∫ u in (0 : ℝ)..1, (1 - u) ^ (2 * r) * Real.sin (a * u) := by
  have hpow : 2 * (r + 1) = (2 * r + 1) + 1 := by omega
  have hf1 : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ (1 - t) ^ (2 * (r + 1)))
        (-((2 * r + 2 : ℕ) : ℝ) * (1 - u) ^ (2 * r + 1)) u := by
    intro u _
    have hsub : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) u := by
      simpa using (hasDerivAt_id u).const_sub (1 : ℝ)
    have hcomp := (hasDerivAt_pow (2 * (r + 1)) (1 - u)).comp u hsub
    refine hcomp.congr_deriv ?_
    rw [hpow, Nat.add_sub_cancel]
    push_cast
    ring
  have hg1 : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ -Real.cos (a * t) / a) (Real.sin (a * u)) u := by
    intro u _
    have h1 : HasDerivAt (fun t : ℝ ↦ a * t) a u := by
      simpa using (hasDerivAt_id u).const_mul a
    have h2 := ((Real.hasDerivAt_cos (a * u)).comp u h1).neg.div_const a
    refine h2.congr_deriv ?_
    field_simp [ha]
  have hibp1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul hf1 hg1
    ((by fun_prop : Continuous _).intervalIntegrable 0 1)
    ((by fun_prop : Continuous _).intervalIntegrable 0 1)
  have hf2 : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ (1 - t) ^ (2 * r + 1))
        (-((2 * r + 1 : ℕ) : ℝ) * (1 - u) ^ (2 * r)) u := by
    intro u _
    have hsub : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) u := by
      simpa using (hasDerivAt_id u).const_sub (1 : ℝ)
    have hcomp := (hasDerivAt_pow (2 * r + 1) (1 - u)).comp u hsub
    refine hcomp.congr_deriv ?_
    rw [Nat.add_sub_cancel]
    push_cast
    ring
  have hg2 : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ Real.sin (a * t) / a) (Real.cos (a * u)) u := by
    intro u _
    have h1 : HasDerivAt (fun t : ℝ ↦ a * t) a u := by
      simpa using (hasDerivAt_id u).const_mul a
    have h2 := ((Real.hasDerivAt_sin (a * u)).comp u h1).div_const a
    refine h2.congr_deriv ?_
    field_simp [ha]
  have hibp2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul hf2 hg2
    ((by fun_prop : Continuous _).intervalIntegrable 0 1)
    ((by fun_prop : Continuous _).intervalIntegrable 0 1)
  have h01 : (1 - (1 : ℝ)) ^ (2 * (r + 1)) = 0 := by
    rw [sub_self]
    exact zero_pow (by omega)
  have h02 : (1 - (1 : ℝ)) ^ (2 * r + 1) = 0 := by
    rw [sub_self]
    exact zero_pow (by omega)
  simp only [h01, zero_mul, sub_zero, one_pow, mul_zero, Real.cos_zero, one_mul,
    h02, Real.sin_zero] at hibp1 hibp2
  have hcongr1 :
      (∫ u in (0 : ℝ)..1,
        (-((2 * r + 2 : ℕ) : ℝ) * (1 - u) ^ (2 * r + 1)) * (-Real.cos (a * u) / a)) =
      (((2 * r + 2 : ℕ) : ℝ) / a) *
        ∫ u in (0 : ℝ)..1, (1 - u) ^ (2 * r + 1) * Real.cos (a * u) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u _ ↦ by ring
  have hcongr2 :
      (∫ u in (0 : ℝ)..1,
        (-((2 * r + 1 : ℕ) : ℝ) * (1 - u) ^ (2 * r)) * (Real.sin (a * u) / a)) =
      -(((2 * r + 1 : ℕ) : ℝ) / a) *
        ∫ u in (0 : ℝ)..1, (1 - u) ^ (2 * r) * Real.sin (a * u) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u _ ↦ by ring
  rw [hcongr1] at hibp1
  rw [hcongr2] at hibp2
  rw [hibp1, hibp2]
  field_simp [ha]
  ring

private lemma scaled_integral_one_sub_even_mul_sin (r : ℕ) {a : ℝ} (ha : a ≠ 0) :
    ((-1 : ℝ) ^ (r + 1) * a ^ (2 * r + 1) / ((2 * r).factorial : ℝ)) *
        ∫ u in (0 : ℝ)..1, (1 - u) ^ (2 * r) * Real.sin (a * u) =
      Real.cos a -
        ∑ j ∈ Finset.range (r + 1), (-1 : ℝ) ^ j * a ^ (2 * j) / ((2 * j).factorial : ℝ) := by
  induction r with
  | zero =>
    rw [integral_one_sub_zero_mul_sin ha, Finset.sum_range_one]
    simp only [mul_zero, pow_zero, Nat.factorial_zero, Nat.cast_one]
    field_simp [ha]
    ring
  | succ r ih =>
    rw [integral_one_sub_even_mul_sin_succ r ha, Finset.sum_range_succ]
    have hfac : ((2 * (r + 1)).factorial : ℝ) =
        ((2 * r + 2 : ℕ) : ℝ) * ((2 * r + 1 : ℕ) : ℝ) * ((2 * r).factorial : ℝ) := by
      have heq : 2 * (r + 1) = (2 * r + 1) + 1 := by omega
      rw [heq, Nat.factorial_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_mul]
      ring
    have hfac0 : ((2 * r).factorial : ℝ) ≠ 0 := by positivity
    have hfac1 : ((2 * r + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hfac2 : ((2 * r + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    have hsplit :
        ((-1 : ℝ) ^ (r + 1 + 1) * a ^ (2 * (r + 1) + 1) / ((2 * (r + 1)).factorial : ℝ)) *
          (1 / a - (((2 * r + 2 : ℕ) : ℝ) * ((2 * r + 1 : ℕ) : ℝ)) / a ^ 2 *
            ∫ u in (0 : ℝ)..1, (1 - u) ^ (2 * r) * Real.sin (a * u)) =
        -((-1 : ℝ) ^ (r + 1) * a ^ (2 * (r + 1)) / ((2 * (r + 1)).factorial : ℝ)) +
          ((-1 : ℝ) ^ (r + 1) * a ^ (2 * r + 1) / ((2 * r).factorial : ℝ)) *
            ∫ u in (0 : ℝ)..1, (1 - u) ^ (2 * r) * Real.sin (a * u) := by
      rw [hfac, show 2 * (r + 1) + 1 = (2 * r + 1) + 2 by omega,
        show 2 * (r + 1) = (2 * r) + 2 by omega,
        pow_succ (-1 : ℝ) (r + 1), pow_add a (2 * r + 1) 2, pow_add a (2 * r) 2]
      field_simp [ha, hfac0, hfac1, hfac2]
      ring
    rw [hsplit, ih]
    ring

/-! ### Integration by Parts Linking $\log(2\sin(\pi x u))$ and $\mathrm{Cl}_2(2\pi x u)$ -/

private lemma integral_one_sub_odd_mul_log_two_sin_eq_clausen {m : ℕ} (hm : 1 ≤ m)
    {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    ∫ u in (0 : ℝ)..1, (1 - u) ^ (2 * m - 1) * Real.log (2 * Real.sin (Real.pi * x * u)) =
      -(((2 * m - 1 : ℕ) : ℝ) / (2 * Real.pi * x)) *
        ∫ u in (0 : ℝ)..1,
          (1 - u) ^ (2 * m - 2) * Real.multipleClausen [2] (2 * Real.pi * x * u) := by
  have hint_log : IntervalIntegrable
      (fun u : ℝ ↦ (1 - u) ^ (2 * m - 1) * Real.log (2 * Real.sin (Real.pi * x * u)))
      volume 0 1 := by
    simpa using intervalIntegrable_one_sub_pow_mul_log_two_sin (2 * m) hx0 hx1
  have hcont_cl : Continuous fun u : ℝ ↦ Real.multipleClausen [2] (2 * Real.pi * x * u) :=
    (Real.continuous_multipleClausen_singleton (by decide : 2 ≤ 2)).comp (by fun_prop)
  have hint_cl : IntervalIntegrable
      (fun u : ℝ ↦ (1 - u) ^ (2 * m - 2) * Real.multipleClausen [2] (2 * Real.pi * x * u))
      volume 0 1 :=
    ((by fun_prop : Continuous fun u : ℝ ↦ (1 - u) ^ (2 * m - 2)).mul
      hcont_cl).intervalIntegrable 0 1
  have hfibp : ∀ a : ℝ, 0 < a → a < 1 →
      ∫ u in a..1, (1 - u) ^ (2 * m - 1) * Real.log (2 * Real.sin (Real.pi * x * u)) =
      ((1 - a) ^ (2 * m - 1) * Real.multipleClausen [2] (2 * Real.pi * x * a)) /
          (2 * Real.pi * x) -
        (((2 * m - 1 : ℕ) : ℝ) / (2 * Real.pi * x)) *
          ∫ u in a..1,
            (1 - u) ^ (2 * m - 2) * Real.multipleClausen [2] (2 * Real.pi * x * u) := by
    intro a ha0 ha1
    have hf : ∀ u ∈ Set.uIcc a 1,
        HasDerivAt (fun t : ℝ ↦ (1 - t) ^ (2 * m - 1))
          (-((2 * m - 1 : ℕ) : ℝ) * (1 - u) ^ (2 * m - 2)) u := by
      intro u _
      have hsub : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) u := by
        simpa using (hasDerivAt_id u).const_sub (1 : ℝ)
      have hcomp := (hasDerivAt_pow (2 * m - 1) (1 - u)).comp u hsub
      refine hcomp.congr_deriv ?_
      have heq : 2 * m - 1 - 1 = 2 * m - 2 := by omega
      rw [heq]
      ring
    have hg : ∀ u ∈ Set.uIcc a 1,
        HasDerivAt (fun t : ℝ ↦ -Real.multipleClausen [2] (2 * Real.pi * x * t) / (2 * Real.pi * x))
          (Real.log (2 * Real.sin (Real.pi * x * u))) u := by
      intro u hu
      rw [Set.uIcc_of_le ha1.le] at hu
      have hu0 : 0 < u := ha0.trans_le hu.1
      have harg0 : 0 < 2 * Real.pi * x * u := by positivity
      have harg1 : 2 * Real.pi * x * u < 2 * Real.pi := by
        calc 2 * Real.pi * x * u ≤ 2 * Real.pi * x * 1 :=
              mul_le_mul_of_nonneg_left hu.2 (by positivity)
          _ = 2 * Real.pi * x := mul_one _
          _ < 2 * Real.pi := mul_lt_of_lt_one_right (by positivity) hx1
      have h1 : HasDerivAt (fun t : ℝ ↦ 2 * Real.pi * x * t) (2 * Real.pi * x) u := by
        simpa using (hasDerivAt_id u).const_mul (2 * Real.pi * x)
      have h2 := ((Real.hasDerivAt_multipleClausen_two harg0 harg1).comp u h1).neg.div_const
        (2 * Real.pi * x)
      refine h2.congr_deriv ?_
      have hhalf : 2 * Real.pi * x * u / 2 = Real.pi * x * u := by ring
      have hne : 2 * Real.pi * x ≠ 0 := by positivity
      rw [hhalf]
      field_simp [hne]
    have hcont_log_a : ContinuousOn
        (fun u : ℝ ↦ Real.log (2 * Real.sin (Real.pi * x * u))) (Set.uIcc a 1) := by
      rw [Set.uIcc_of_le ha1.le]
      refine ContinuousOn.log (by fun_prop) fun u hu ↦ ?_
      have hu0 : 0 < u := ha0.trans_le hu.1
      have hpixu0 : 0 < Real.pi * x * u := by positivity
      have hpixu1 : Real.pi * x * u < Real.pi := by
        calc Real.pi * x * u ≤ Real.pi * x * 1 :=
              mul_le_mul_of_nonneg_left hu.2 (by positivity)
          _ = Real.pi * x := mul_one _
          _ < Real.pi := mul_lt_of_lt_one_right Real.pi_pos hx1
      exact (mul_pos two_pos (Real.sin_pos_of_pos_of_lt_pi hpixu0 hpixu1)).ne'
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hf hg
      ((by fun_prop : Continuous _).intervalIntegrable a 1)
      hcont_log_a.intervalIntegrable
    have h0 : (1 - (1 : ℝ)) ^ (2 * m - 1) = 0 := by
      rw [sub_self]
      exact zero_pow (by omega)
    simp only [h0, zero_mul, zero_sub] at hibp
    have hcongr :
        (∫ u in a..1,
          (-((2 * m - 1 : ℕ) : ℝ) * (1 - u) ^ (2 * m - 2)) *
            (-Real.multipleClausen [2] (2 * Real.pi * x * u) / (2 * Real.pi * x))) =
        (((2 * m - 1 : ℕ) : ℝ) / (2 * Real.pi * x)) *
          ∫ u in a..1,
            (1 - u) ^ (2 * m - 2) * Real.multipleClausen [2] (2 * Real.pi * x * u) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun u _ ↦ by ring
    rw [hcongr] at hibp
    rw [hibp]
    ring
  have hnhds_uIcc : 𝓝[>] (0 : ℝ) ≤ 𝓝[Set.uIcc 0 1] (0 : ℝ) := by
    rw [nhdsWithin_le_iff]
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with a ha
    rw [Set.uIcc_of_le zero_le_one]
    exact ⟨ha.1.le, ha.2.le⟩
  have h0_uIcc : (0 : ℝ) ∈ Set.uIcc 0 1 := by simp
  have hlim_lhs : Tendsto
      (fun a : ℝ ↦ ∫ u in a..1, (1 - u) ^ (2 * m - 1) * Real.log (2 * Real.sin (Real.pi * x * u)))
      (𝓝[>] 0)
      (𝓝 (∫ u in (0 : ℝ)..1,
        (1 - u) ^ (2 * m - 1) * Real.log (2 * Real.sin (Real.pi * x * u)))) := by
    have hint_uIcc : IntegrableOn
        (fun u : ℝ ↦ (1 - u) ^ (2 * m - 1) * Real.log (2 * Real.sin (Real.pi * x * u)))
        (Set.uIcc 0 1) volume := by
      rw [Set.uIcc_of_le zero_le_one, integrableOn_Icc_iff_integrableOn_Ioc]
      exact hint_log.1
    have hc := intervalIntegral.continuousOn_primitive_interval_left hint_uIcc
    exact (hc.continuousWithinAt h0_uIcc).tendsto.mono_left hnhds_uIcc
  have hlim_rhs : Tendsto
      (fun a : ℝ ↦
        ((1 - a) ^ (2 * m - 1) * Real.multipleClausen [2] (2 * Real.pi * x * a)) /
            (2 * Real.pi * x) -
          (((2 * m - 1 : ℕ) : ℝ) / (2 * Real.pi * x)) *
            ∫ u in a..1, (1 - u) ^ (2 * m - 2) * Real.multipleClausen [2] (2 * Real.pi * x * u))
      (𝓝[>] 0)
      (𝓝 (-(((2 * m - 1 : ℕ) : ℝ) / (2 * Real.pi * x)) *
        ∫ u in (0 : ℝ)..1,
          (1 - u) ^ (2 * m - 2) * Real.multipleClausen [2] (2 * Real.pi * x * u))) := by
    have hc_bdry : Continuous fun a : ℝ ↦
        ((1 - a) ^ (2 * m - 1) * Real.multipleClausen [2] (2 * Real.pi * x * a)) /
          (2 * Real.pi * x) :=
      (((by fun_prop : Continuous fun a : ℝ ↦ (1 - a) ^ (2 * m - 1)).mul hcont_cl).div_const _)
    have hbdry : Tendsto
        (fun a : ℝ ↦
          ((1 - a) ^ (2 * m - 1) * Real.multipleClausen [2] (2 * Real.pi * x * a)) /
            (2 * Real.pi * x))
        (𝓝[>] 0) (𝓝 0) := by
      have h0 := (hc_bdry.continuousAt (x := (0 : ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi 0))
      simpa [Real.multipleClausen_even_zero (by decide : Even 2)] using h0
    have hint_cl_uIcc : IntegrableOn
        (fun u : ℝ ↦ (1 - u) ^ (2 * m - 2) * Real.multipleClausen [2] (2 * Real.pi * x * u))
        (Set.uIcc 0 1) volume := by
      rw [Set.uIcc_of_le zero_le_one, integrableOn_Icc_iff_integrableOn_Ioc]
      exact hint_cl.1
    have hc_int := intervalIntegral.continuousOn_primitive_interval_left hint_cl_uIcc
    have hint_lim : Tendsto
        (fun a : ℝ ↦
          ∫ u in a..1, (1 - u) ^ (2 * m - 2) * Real.multipleClausen [2] (2 * Real.pi * x * u))
        (𝓝[>] 0)
        (𝓝 (∫ u in (0 : ℝ)..1,
          (1 - u) ^ (2 * m - 2) * Real.multipleClausen [2] (2 * Real.pi * x * u))) :=
      (hc_int.continuousWithinAt h0_uIcc).tendsto.mono_left hnhds_uIcc
    have hcomb := hbdry.sub (hint_lim.const_mul (((2 * m - 1 : ℕ) : ℝ) / (2 * Real.pi * x)))
    simpa [sub_eq_add_neg, neg_mul] using hcomb
  have hev :
      (fun a : ℝ ↦ ∫ u in a..1, (1 - u) ^ (2 * m - 1) * Real.log (2 * Real.sin (Real.pi * x * u)))
        =ᶠ[𝓝[>] 0]
      (fun a : ℝ ↦
        ((1 - a) ^ (2 * m - 1) * Real.multipleClausen [2] (2 * Real.pi * x * a)) /
            (2 * Real.pi * x) -
          (((2 * m - 1 : ℕ) : ℝ) / (2 * Real.pi * x)) *
            ∫ u in a..1,
              (1 - u) ^ (2 * m - 2) * Real.multipleClausen [2] (2 * Real.pi * x * u)) := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with a ha
    exact hfibp a ha.1 ha.2
  exact tendsto_nhds_unique (hlim_lhs.congr' hev) hlim_rhs

/-! ### Remark 3.2: Exact Odd-Weight Clausen Expansion -/

private lemma hasSum_zeta_nat_re {p : ℕ} (hp : 2 ≤ p) :
    HasSum (fun k : ℕ ↦ (1 : ℝ) / ((k + 1 : ℝ) ^ p)) (riemannZeta (p : ℝ)).re := by
  have hs : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 1 < p)
  have hsC : 1 < ((p : ℝ) : ℂ).re := by simpa using hs
  have hz := zeta_eq_tsum_one_div_nat_add_one_cpow hsC
  have hsum : Summable (fun k : ℕ ↦ (1 : ℝ) / ((k + 1 : ℝ) ^ p)) := by
    have h := (summable_nat_add_iff 1).mpr
      ((Real.summable_one_div_nat_pow (p := p)).mpr (by omega))
    exact h.congr fun k ↦ by push_cast; rfl
  have hcast : ∑' k : ℕ, (1 : ℂ) / ((k : ℂ) + 1) ^ ((p : ℝ) : ℂ) =
      ((∑' k : ℕ, (1 : ℝ) / ((k + 1 : ℝ) ^ p) : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    refine tsum_congr fun k ↦ ?_
    have hnat : ((p : ℝ) : ℂ) = (p : ℂ) := by norm_cast
    rw [hnat, Complex.cpow_natCast]
    push_cast
    rfl
  rw [hz, hcast, Complex.ofReal_re]
  exact hsum.hasSum

private lemma multipleClausen_odd_two_pi_mul_eq {m : ℕ} (hm : 1 ≤ m) {x : ℝ}
    (hx0 : 0 < x) (hx1 : x < 1) :
    Real.multipleClausen [2 * m + 1] (2 * Real.pi * x) =
      (∑ r ∈ Finset.range m,
        (riemannZeta ((2 * m + 1 - 2 * r : ℕ) : ℝ)).re *
          (-1 : ℝ) ^ r * (2 * Real.pi * x) ^ (2 * r) / ((2 * r).factorial : ℝ)) +
        ((-1 : ℝ) ^ m * (2 * Real.pi * x) ^ (2 * m) / ((2 * m).factorial : ℝ)) *
          (g (2 * m) x + (harmonic (2 * m) : ℝ) - Real.log (2 * Real.pi * x)) := by
  obtain ⟨r0, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  let μ : Measure ℝ := volume.restrict (Set.Ioc 0 1)
  let F : ℕ → ℝ → ℝ := fun k u ↦
    (1 - u) ^ (2 * r0) * (Real.sin ((k + 1 : ℝ) * (2 * Real.pi * x * u)) / ((k + 1 : ℝ) ^ 2))
  have hF_int : ∀ k : ℕ, Integrable (F k) μ := fun k ↦
    (by fun_prop : Continuous (F k)).integrableOn_Ioc
  have hF_bound : ∀ k : ℕ, ∀ u ∈ Set.Ioc (0 : ℝ) 1, ‖F k u‖ ≤ 1 / ((k + 1 : ℝ) ^ 2) := by
    intro k u hu
    have h1u_nn : 0 ≤ 1 - u := by linarith [hu.2]
    have h1u_le : (1 - u) ^ (2 * r0) ≤ 1 := pow_le_one₀ h1u_nn (by linarith [hu.1])
    dsimp [F]
    rw [abs_mul, abs_div, abs_of_nonneg (pow_nonneg h1u_nn _),
      abs_of_pos (by positivity : (0 : ℝ) < (k + 1 : ℝ) ^ 2)]
    calc (1 - u) ^ (2 * r0) * (|Real.sin ((k + 1 : ℝ) * (2 * Real.pi * x * u))| / (k + 1 : ℝ) ^ 2)
        ≤ 1 * (1 / (k + 1 : ℝ) ^ 2) := by
          gcongr
          exact Real.abs_sin_le_one _
      _ = 1 / ((k + 1 : ℝ) ^ 2) := one_mul _
  have hF_sum : Summable fun k : ℕ ↦ ∫ u, ‖F k u‖ ∂μ := by
    have hbase : Summable fun k : ℕ ↦ (1 : ℝ) / ((k + 1 : ℝ) ^ 2) := by
      have h := ((Real.summable_one_div_nat_pow (p := 2)).mpr (by decide : 1 < 2)).comp_injective
        (add_left_injective 1)
      exact h.congr fun k ↦ by simp
    refine hbase.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun k ↦ ?_
    have hle := setIntegral_mono_on (hF_int k).norm (integrableOn_const (hs := by simp))
      measurableSet_Ioc (hF_bound k)
    simpa [μ] using hle
  have htsum_eq : ∀ u ∈ Set.Ioc (0 : ℝ) 1,
      (∑' k : ℕ, F k u) =
        (1 - u) ^ (2 * r0) * Real.multipleClausen [2] (2 * Real.pi * x * u) := by
    intro u _
    rw [Real.multipleClausen_singleton (by decide : 2 ≤ 2) (2 * Real.pi * x * u),
      ite_eq_left (by decide : Even 2), ← tsum_mul_left]
  have hint_cl :
      (∫ u in (0 : ℝ)..1, (1 - u) ^ (2 * r0) * Real.multipleClausen [2] (2 * Real.pi * x * u)) =
      ∑' k : ℕ, (1 / ((k + 1 : ℝ) ^ 2)) *
        ∫ u in (0 : ℝ)..1,
          (1 - u) ^ (2 * r0) * Real.sin (((k + 1 : ℝ) * (2 * Real.pi * x)) * u) := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    have hcongr : (∫ u in Set.Ioc (0 : ℝ) 1,
        (1 - u) ^ (2 * r0) * Real.multipleClausen [2] (2 * Real.pi * x * u)) =
        ∫ u, (∑' k : ℕ, F k u) ∂μ :=
      setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ (htsum_eq u hu).symm
    rw [hcongr, ← MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_sum]
    refine tsum_congr fun k ↦ ?_
    rw [intervalIntegral.integral_of_le zero_le_one, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
    dsimp [F]
    ring_nf
  have h2m_sub :
      -(((2 * (r0 + 1) : ℕ) : ℝ) *
        ∫ u in (0 : ℝ)..1,
          (1 - u) ^ (2 * (r0 + 1) - 1) * Real.log (2 * Real.sin (Real.pi * x * u))) =
      g (2 * (r0 + 1)) x + (harmonic (2 * (r0 + 1)) : ℝ) - Real.log (2 * Real.pi * x) := by
    rw [g_eq_integral (by omega : 1 ≤ 2 * (r0 + 1)) hx0 hx1]
    ring
  have hscaled_ibp :
      ((-1 : ℝ) ^ (r0 + 1) * (2 * Real.pi * x) ^ (2 * (r0 + 1)) /
          ((2 * (r0 + 1)).factorial : ℝ)) *
        (g (2 * (r0 + 1)) x + (harmonic (2 * (r0 + 1)) : ℝ) - Real.log (2 * Real.pi * x)) =
      ∑' k : ℕ,
        (Real.cos ((k + 1 : ℝ) * (2 * Real.pi * x)) / ((k + 1 : ℝ) ^ (2 * (r0 + 1) + 1)) -
          ∑ j ∈ Finset.range (r0 + 1),
            (-1 : ℝ) ^ j * (2 * Real.pi * x) ^ (2 * j) / ((2 * j).factorial : ℝ) *
              (1 / ((k + 1 : ℝ) ^ (2 * (r0 + 1) + 1 - 2 * j)))) := by
    rw [← h2m_sub,
      integral_one_sub_odd_mul_log_two_sin_eq_clausen (by omega : 1 ≤ r0 + 1) hx0 hx1]
    have heq2 : 2 * (r0 + 1) - 2 = 2 * r0 := by omega
    have hpull :
        ((-1 : ℝ) ^ (r0 + 1) * (2 * Real.pi * x) ^ (2 * (r0 + 1)) /
            ((2 * (r0 + 1)).factorial : ℝ)) *
          (-(((2 * (r0 + 1) : ℕ) : ℝ) *
            (-(((2 * (r0 + 1) - 1 : ℕ) : ℝ) / (2 * Real.pi * x)) *
              ∑' k : ℕ, (1 / ((k + 1 : ℝ) ^ 2)) *
                ∫ u in (0 : ℝ)..1,
                  (1 - u) ^ (2 * r0) * Real.sin (((k + 1 : ℝ) * (2 * Real.pi * x)) * u)))) =
        ∑' k : ℕ,
          ((-1 : ℝ) ^ (r0 + 1) * (2 * Real.pi * x) ^ (2 * (r0 + 1)) /
              ((2 * (r0 + 1)).factorial : ℝ)) *
            (-(((2 * (r0 + 1) : ℕ) : ℝ) *
              (-(((2 * (r0 + 1) - 1 : ℕ) : ℝ) / (2 * Real.pi * x)) *
                ((1 / ((k + 1 : ℝ) ^ 2)) *
                  ∫ u in (0 : ℝ)..1,
                    (1 - u) ^ (2 * r0) * Real.sin (((k + 1 : ℝ) * (2 * Real.pi * x)) * u))))) := by
      simp only [mul_neg, neg_mul, neg_neg, tsum_mul_left]
    rw [heq2, hint_cl, hpull]
    refine tsum_congr fun k ↦ ?_
    have ha : (k + 1 : ℝ) * (2 * Real.pi * x) ≠ 0 := by positivity
    have hrec := scaled_integral_one_sub_even_mul_sin r0 ha
    have hfac2m : ((2 * (r0 + 1)).factorial : ℝ) =
        ((2 * r0 + 2 : ℕ) : ℝ) * ((2 * r0 + 1 : ℕ) : ℝ) * ((2 * r0).factorial : ℝ) := by
      have heq : 2 * (r0 + 1) = (2 * r0 + 1) + 1 := by omega
      rw [heq, Nat.factorial_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_mul]
      ring
    have h2m1 : 2 * (r0 + 1) - 1 = 2 * r0 + 1 := by omega
    have hpi_ne : 2 * Real.pi * x ≠ 0 := by positivity
    have hk1_ne : (k : ℝ) + 1 ≠ 0 := by positivity
    have hfac0_ne : ((2 * r0).factorial : ℝ) ≠ 0 := by positivity
    have h1_ne : ((2 * r0 + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have h2_ne : ((2 * r0 + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    have hpre :
        ((-1 : ℝ) ^ (r0 + 1) * (2 * Real.pi * x) ^ (2 * (r0 + 1)) /
            ((2 * (r0 + 1)).factorial : ℝ)) *
          (-(((2 * (r0 + 1) : ℕ) : ℝ) *
            (-(((2 * (r0 + 1) - 1 : ℕ) : ℝ) / (2 * Real.pi * x)) *
              ((1 / ((k + 1 : ℝ) ^ 2)) *
                ∫ u in (0 : ℝ)..1,
                  (1 - u) ^ (2 * r0) * Real.sin (((k + 1 : ℝ) * (2 * Real.pi * x)) * u))))) =
        (1 / ((k + 1 : ℝ) ^ (2 * r0 + 3))) *
          (((-1 : ℝ) ^ (r0 + 1) * ((k + 1 : ℝ) * (2 * Real.pi * x)) ^ (2 * r0 + 1) /
              ((2 * r0).factorial : ℝ)) *
            ∫ u in (0 : ℝ)..1,
              (1 - u) ^ (2 * r0) * Real.sin (((k + 1 : ℝ) * (2 * Real.pi * x)) * u)) := by
      rw [h2m1, hfac2m, show 2 * (r0 + 1) = (2 * r0 + 1) + 1 by omega,
        pow_succ (2 * Real.pi * x) (2 * r0 + 1),
        mul_pow ((k : ℝ) + 1) (2 * Real.pi * x) (2 * r0 + 1),
        show 2 * r0 + 3 = (2 * r0 + 1) + 2 by omega, pow_add ((k : ℝ) + 1) (2 * r0 + 1) 2]
      have hcast1 : (((2 * r0 + 1 + 1 : ℕ) : ℝ)) = 2 * (r0 : ℝ) + 2 := by push_cast; ring
      have hcast2 : (((2 * r0 + 1 : ℕ) : ℝ)) = 2 * (r0 : ℝ) + 1 := by push_cast; ring
      rw [hcast1, hcast2]
      field_simp [hpi_ne, hk1_ne, hfac0_ne, h1_ne, h2_ne]
    rw [hpre, hrec, mul_sub, Finset.mul_sum]
    have hcos_term :
        (1 / ((k + 1 : ℝ) ^ (2 * r0 + 3))) * Real.cos ((k + 1 : ℝ) * (2 * Real.pi * x)) =
          Real.cos ((k + 1 : ℝ) * (2 * Real.pi * x)) / ((k + 1 : ℝ) ^ (2 * (r0 + 1) + 1)) := by
      rw [show 2 * (r0 + 1) + 1 = 2 * r0 + 3 by omega]; ring
    rw [hcos_term]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_lt : j < r0 + 1 := Finset.mem_range.mp hj
    have hexp : 2 * r0 + 3 = (2 * (r0 + 1) + 1 - 2 * j) + 2 * j := by omega
    rw [mul_pow, hexp, pow_add ((k : ℝ) + 1) (2 * (r0 + 1) + 1 - 2 * j) (2 * j)]
    have hk_pow_ne : ((k + 1 : ℝ) ^ (2 * j)) ≠ 0 := by positivity
    have hk_rem_ne : ((k + 1 : ℝ) ^ (2 * (r0 + 1) + 1 - 2 * j)) ≠ 0 := by positivity
    have hfacj_ne : ((2 * j).factorial : ℝ) ≠ 0 := by positivity
    field_simp [hk_pow_ne, hk_rem_ne, hfacj_ne]
  have hcl_sum : Summable fun k : ℕ ↦
      Real.cos ((k + 1 : ℝ) * (2 * Real.pi * x)) / ((k + 1 : ℝ) ^ (2 * (r0 + 1) + 1)) := by
    have hbase : Summable fun k : ℕ ↦ (1 : ℝ) / ((k + 1 : ℝ) ^ (2 * (r0 + 1) + 1)) := by
      have h := ((Real.summable_one_div_nat_pow (p := 2 * (r0 + 1) + 1)).mpr
        (by omega : 1 < 2 * (r0 + 1) + 1)).comp_injective (add_left_injective 1)
      exact h.congr fun k ↦ by simp
    refine hbase.of_norm_bounded fun k ↦ ?_
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (k + 1 : ℝ) ^ _)]
    exact div_le_div_of_nonneg_right (Real.abs_cos_le_one _) (by positivity)
  have hzeta_term_sum : ∀ j ∈ Finset.range (r0 + 1), Summable fun k : ℕ ↦
      (-1 : ℝ) ^ j * (2 * Real.pi * x) ^ (2 * j) / ((2 * j).factorial : ℝ) *
        (1 / ((k + 1 : ℝ) ^ (2 * (r0 + 1) + 1 - 2 * j))) := by
    intro j hj
    have hj_lt : j < r0 + 1 := Finset.mem_range.mp hj
    have hbase : Summable fun k : ℕ ↦ (1 : ℝ) / ((k + 1 : ℝ) ^ (2 * (r0 + 1) + 1 - 2 * j)) := by
      have h := ((Real.summable_one_div_nat_pow (p := 2 * (r0 + 1) + 1 - 2 * j)).mpr
        (by omega : 1 < 2 * (r0 + 1) + 1 - 2 * j)).comp_injective (add_left_injective 1)
      exact h.congr fun k ↦ by simp
    exact hbase.mul_left _
  have hfin_sum : Summable fun k : ℕ ↦
      ∑ j ∈ Finset.range (r0 + 1),
        (-1 : ℝ) ^ j * (2 * Real.pi * x) ^ (2 * j) / ((2 * j).factorial : ℝ) *
          (1 / ((k + 1 : ℝ) ^ (2 * (r0 + 1) + 1 - 2 * j))) :=
    summable_sum hzeta_term_sum
  rw [hscaled_ibp, hcl_sum.tsum_sub hfin_sum,
    Summable.tsum_finsetSum hzeta_term_sum,
    Real.multipleClausen_singleton (by omega : 2 ≤ 2 * (r0 + 1) + 1) (2 * Real.pi * x),
    ite_eq_right (Nat.not_even_iff_odd.mpr (odd_two_mul_add_one (r0 + 1)))]
  have hzeta_eq :
      (∑ j ∈ Finset.range (r0 + 1),
        ∑' k : ℕ, (-1 : ℝ) ^ j * (2 * Real.pi * x) ^ (2 * j) / ((2 * j).factorial : ℝ) *
          (1 / ((k + 1 : ℝ) ^ (2 * (r0 + 1) + 1 - 2 * j)))) =
      ∑ r ∈ Finset.range (r0 + 1),
        (riemannZeta ((2 * (r0 + 1) + 1 - 2 * r : ℕ) : ℝ)).re *
          (-1 : ℝ) ^ r * (2 * Real.pi * x) ^ (2 * r) / ((2 * r).factorial : ℝ) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_lt : j < r0 + 1 := Finset.mem_range.mp hj
    rw [tsum_mul_left,
      (hasSum_zeta_nat_re (by omega : 2 ≤ 2 * (r0 + 1) + 1 - 2 * j)).tsum_eq]
    ring
  rw [hzeta_eq]
  ring

/-- Remark 3.2 of `arXiv:2509.22289v1` (exact closed form): for every $m \ge 1$ and every
$\theta \in \mathbb{R}$ with $0 < |\theta| < 2\pi$,
$$\mathrm{Cl}_{2m+1}(\theta)
  = \sum_{r=0}^{m-1} \mathrm{Re}\,\zeta(2m + 1 - 2r)\,\frac{(-1)^r \theta^{2r}}{(2r)!}
    + \frac{(-1)^m \theta^{2m}}{(2m)!}
      \Bigl(g_{2m}\!\Bigl(\frac{|\theta|}{2\pi}\Bigr) + H_{2m} - \log|\theta|\Bigr).$$ -/
theorem multipleClausen_odd_eq_sum_sub_g {m : ℕ} (hm : 1 ≤ m) {θ : ℝ}
    (hθ0 : 0 < |θ|) (hθ1 : |θ| < 2 * Real.pi) :
    Real.multipleClausen [2 * m + 1] θ =
      (∑ r ∈ Finset.range m,
        (riemannZeta ((2 * m + 1 - 2 * r : ℕ) : ℝ)).re *
          (-1 : ℝ) ^ r * θ ^ (2 * r) / ((2 * r).factorial : ℝ)) +
        ((-1 : ℝ) ^ m * θ ^ (2 * m) / ((2 * m).factorial : ℝ)) *
          (g (2 * m) (|θ| / (2 * Real.pi)) + (harmonic (2 * m) : ℝ) - Real.log |θ|) := by
  have hx0 : 0 < |θ| / (2 * Real.pi) := div_pos hθ0 (by positivity)
  have hx1 : |θ| / (2 * Real.pi) < 1 := (div_lt_one (by positivity)).mpr hθ1
  have h2pi_ne : 2 * Real.pi ≠ 0 := by positivity
  have h2pix : 2 * Real.pi * (|θ| / (2 * Real.pi)) = |θ| := mul_div_cancel₀ |θ| h2pi_ne
  have hcl_abs : Real.multipleClausen [2 * m + 1] |θ| = Real.multipleClausen [2 * m + 1] θ := by
    rcases le_or_gt 0 θ with hge | hlt
    · rw [abs_of_nonneg hge]
    · rw [abs_of_neg hlt, Real.multipleClausen_odd_neg (odd_two_mul_add_one m)]
  have hpow_abs : ∀ j : ℕ, |θ| ^ (2 * j) = θ ^ (2 * j) := fun j ↦ by
    rw [pow_mul, sq_abs, ← pow_mul]
  rw [← hcl_abs, ← h2pix, multipleClausen_odd_two_pi_mul_eq hm hx0 hx1, h2pix]
  simp only [hpow_abs]

/-! ### Theorem 1: Main Theorem Synthesis -/

/-- Theorem 1 (Main Theorem) of `arXiv:2509.22289v1` (with sign and domain corrections):
the regularized functionals $g_n(x)$ satisfy:
1. $g_n(0) = 0$ and $g_n(x) = O(x^2)$ as $x \to 0^+$ for all $n \ge 1$;
2. the integral representation
   $g_n(x) = -H_n + \log(2\pi x) - n\int_0^1 (1-u)^{n-1}\log(2\sin(\pi x u))\,du$
   for $n \ge 1$ and $0 < x < 1$;
3. the differential form $x\,g_n'(x) = 1 - n\int_0^1 (1-u)^{n-1}\pi x u \cot(\pi x u)\,du$
   for $n \ge 1$ and $0 < x < 1$;
4. the ladder relation
   $g_{n+1}(x) - g_n(x) = -\frac{1}{n+1}
   - \int_0^1 [(n+1)(1-u)^n - n(1-u)^{n-1}]\log(2\sin(\pi x u))\,du$
   and $O(1/n)$ decay as $n \to \infty$ for $0 < x < 1$;
5. the umbral generating function $\sum_{n=0}^{\infty} g_{n+1}(x)\,z^{n+1}$ on $|z| < 1$ and the
   odd-weight Clausen expansion for $0 < |\theta| < 2\pi$. -/
theorem main_theorem :
    (∀ n : ℕ, g n 0 = 0) ∧
    (∀ {n : ℕ}, 1 ≤ n → g n =O[𝓝[>] (0 : ℝ)] fun x : ℝ ↦ x ^ 2) ∧
    (∀ {n : ℕ}, 1 ≤ n → ∀ {x : ℝ}, 0 < x → x < 1 →
      g n x = -(harmonic n : ℝ) + Real.log (2 * Real.pi * x) -
        (n : ℝ) * ∫ u in (0 : ℝ)..1,
          (1 - u) ^ (n - 1) * Real.log (2 * Real.sin (Real.pi * x * u))) ∧
    (∀ {n : ℕ}, 1 ≤ n → ∀ {x : ℝ}, 0 < x → x < 1 →
      x * deriv (g n) x =
        1 - (n : ℝ) * ∫ u in (0 : ℝ)..1,
          (1 - u) ^ (n - 1) * (Real.pi * x * u * Real.cot (Real.pi * x * u))) ∧
    (∀ {n : ℕ}, 1 ≤ n → ∀ {x : ℝ}, 0 < x → x < 1 →
      g (n + 1) x - g n x =
        -(1 / ((n : ℝ) + 1)) -
          ∫ u in (0 : ℝ)..1,
            (((n + 1 : ℕ) : ℝ) * (1 - u) ^ n - (n : ℝ) * (1 - u) ^ (n - 1)) *
              Real.log (2 * Real.sin (Real.pi * x * u))) ∧
    (∀ {x : ℝ}, 0 < x → x < 1 →
      (fun n : ℕ ↦ g n x) =O[atTop] fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) ∧
    (∀ {x z : ℝ}, 0 < x → x < 1 → |z| < 1 →
      HasSum (fun n : ℕ ↦ g (n + 1) x * z ^ (n + 1))
        (z / (1 - z) * Real.log (2 * Real.pi * x) +
          Real.log (1 - z) / (1 - z) -
          ∫ u in (0 : ℝ)..1,
            Real.log (2 * Real.sin (Real.pi * x * u)) * (z / (1 - z * (1 - u)) ^ 2))) ∧
    (∀ {m : ℕ}, 1 ≤ m → ∀ {θ : ℝ}, 0 < |θ| → |θ| < 2 * Real.pi →
      Real.multipleClausen [2 * m + 1] θ =
        (∑ r ∈ Finset.range m,
          (riemannZeta ((2 * m + 1 - 2 * r : ℕ) : ℝ)).re *
            (-1 : ℝ) ^ r * θ ^ (2 * r) / ((2 * r).factorial : ℝ)) +
          ((-1 : ℝ) ^ m * θ ^ (2 * m) / ((2 * m).factorial : ℝ)) *
            (g (2 * m) (|θ| / (2 * Real.pi)) + (harmonic (2 * m) : ℝ) - Real.log |θ|)) :=
  ⟨g_zero,
   fun {n} _ ↦ g_isBigO_sq_nhdsGT_zero n,
   fun {_n} hn {_x} hx0 hx1 ↦ g_eq_integral hn hx0 hx1,
   fun {_n} hn {_x} hx0 hx1 ↦ x_mul_deriv_g_eq_integral hn hx0 hx1,
   fun {_n} hn {_x} hx0 hx1 ↦ g_succ_sub_g_integral hn hx0 hx1,
   fun {_x} hx0 hx1 ↦ g_isBigO_inv_atTop hx0 hx1,
   fun {_x _z} hx0 hx1 hz ↦ hasSum_g_mul_pow_real hx0 hx1 hz,
   fun {_m} hm {_θ} hθ0 hθ1 ↦ multipleClausen_odd_eq_sum_sub_g hm hθ0 hθ1⟩

end Papers.arxiv_2509_22289
