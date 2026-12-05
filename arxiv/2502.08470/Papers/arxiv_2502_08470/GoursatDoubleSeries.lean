module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Cass, Francesco Piatti, Jeffrey Pei,
   "Numerical Schemes for Signature Kernels", arXiv:2502.08470,
   https://arxiv.org/abs/2502.08470v1, DOI: https://doi.org/10.1137/25m1740681. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_08470.GoursatBessel
public import Papers.arxiv_2502_08470.RiemannKernel

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Trigonometric Integral and Double-Series Expansion for the Linear Goursat PDE

This module establishes the trigonometric integral representation, the Beta-trigonometric integral
identity, the monomial-kernel series evaluation, and the double-series expansions (in both
partial-sum and unconditional `tsum` forms) for `goursatRiemannSol` when the boundary profiles
admit convergent power series, under standard Lean axioms.

## Main declarations

* `goursatRiemannSol_eq_trig_integral`: trigonometric integral representation of
  `goursatRiemannSol` via $r = (s - a) \cos^2 \theta + a$ when $C > 0$, $a \le s$, $c \le t$.
* `integral_cos_odd_mul_sin_odd`: Beta-trigonometric identity
  $\int_0^{\pi/2} \cos^{2n+1}\theta \sin^{2m+1}\theta\,d\theta = \frac{n!\,m!}{2(n+m+1)!}$.
* `hasSum_monomial_goursat_term`: exact series expansion for each monomial boundary contribution
  $(s - a)^n + C (t - c) \int_a^s (r - a)^n R_1(s - r, t - c)\,dr$.
* `goursat_double_series_tendsto_one`, `goursat_double_series_tendsto_two`: partial-sum
  convergence of the two symmetric double-series expansions under uniform convergence of the
  boundary power series on $[a, b]$ and $[c, d]$.
* `goursat_double_series_eq_one`, `goursat_double_series_eq_two`: unconditional `tsum` forms of
  the two symmetric double-series expansions when the boundary series converge absolutely at $b$
  and $d$.

## Source correspondence

Formalizes Appendix A.1 (Proposition A.1) from *Numerical Schemes for Signature Kernels*
(`arXiv:2502.08470`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2502_08470

open Filter MeasureTheory Set Topology
open scoped ContDiff Interval Nat

private lemma continuous_sum_range {f : ℕ → ℝ → ℝ} (hf : ∀ n, Continuous (f n)) (N : ℕ) :
    Continuous (fun r ↦ ∑ n ∈ Finset.range N, f n r) := by
  induction N with
  | zero => simpa using continuous_const
  | succ k ih =>
    simp_rw [Finset.sum_range_succ]
    exact continuous_add.comp (ih.prodMk (hf k))

private lemma factorial_mul_factorial_le_factorial_add (n m : ℕ) :
    n ! * m ! ≤ (n + m)! := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [show n + (k + 1) = (n + k) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
    calc n ! * ((k + 1) * k !) = (k + 1) * (n ! * k !) := by ring
      _ ≤ (n + k + 1) * (n + k)! := Nat.mul_le_mul (by omega) ih

private lemma intervalIntegrable_sum_range {f : ℕ → ℝ → ℝ} {a s : ℝ}
    (hf : ∀ n, IntervalIntegrable (f n) volume a s) (N : ℕ) :
    IntervalIntegrable (fun r ↦ ∑ n ∈ Finset.range N, f n r) volume a s := by
  induction N with
  | zero => simp
  | succ k ih =>
    simp_rw [Finset.sum_range_succ]
    exact ih.add (hf k)

private lemma integral_sum_range {f : ℕ → ℝ → ℝ} {a s : ℝ}
    (hf : ∀ n, IntervalIntegrable (f n) volume a s) (N : ℕ) :
    (∫ r in a..s, ∑ n ∈ Finset.range N, f n r) = ∑ n ∈ Finset.range N, ∫ r in a..s, f n r := by
  induction N with
  | zero => simp
  | succ k ih =>
    simp_rw [Finset.sum_range_succ]
    rw [intervalIntegral.integral_add (intervalIntegrable_sum_range hf k) (hf k), ih]

private lemma integral_cos_sq_subst {a s : ℝ} (hs : a ≤ s) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a s)) :
    (∫ r in a..s, f r) =
      2 * (s - a) * ∫ θ in (0 : ℝ)..(Real.pi / 2),
        f ((s - a) * Real.cos θ ^ 2 + a) * Real.sin θ * Real.cos θ := by
  let g : ℝ → ℝ := fun θ ↦ (s - a) * Real.cos θ ^ 2 + a
  let g' : ℝ → ℝ := fun θ ↦ -(2 * (s - a) * Real.sin θ * Real.cos θ)
  have hdg : ∀ θ ∈ uIcc (0 : ℝ) (Real.pi / 2), HasDerivAt g (g' θ) θ := by
    intro θ _
    have h1 := ((Real.hasDerivAt_cos θ).pow 2).const_mul (s - a) |>.add_const a
    refine h1.congr_deriv ?_
    simp only [g']
    ring
  have hcont_g' : ContinuousOn g' (uIcc (0 : ℝ) (Real.pi / 2)) :=
    ((continuous_const.mul Real.continuous_sin).mul Real.continuous_cos).neg.continuousOn
  have hmap : MapsTo g (uIcc (0 : ℝ) (Real.pi / 2)) (Icc a s) := by
    intro θ _
    have h0 : 0 ≤ Real.cos θ ^ 2 := sq_nonneg _
    have h1 : Real.cos θ ^ 2 ≤ 1 := Real.cos_sq_le_one θ
    exact ⟨by nlinarith [sub_nonneg.mpr hs], by nlinarith [sub_nonneg.mpr hs]⟩
  have hsub := intervalIntegral.integral_comp_mul_deriv' hdg hcont_g' (hf.mono hmap.image_subset)
  have hga : g 0 = s := by simp [g]
  have hgb : g (Real.pi / 2) = a := by simp [g]
  rw [hga, hgb, intervalIntegral.integral_symm a s] at hsub
  have hrew : (∫ θ in (0 : ℝ)..(Real.pi / 2), (f ∘ g) θ * g' θ) =
      -(2 * (s - a) * ∫ θ in (0 : ℝ)..(Real.pi / 2),
        f ((s - a) * Real.cos θ ^ 2 + a) * Real.sin θ * Real.cos θ) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    simp only [Function.comp_apply, g, g']
    ring
  rw [hrew] at hsub
  linarith

private lemma integral_mul_riemannKernelDeriv_eq_trig {C a b s w : ℝ} (hC : 0 < C)
    (hs : s ∈ Icc a b) (hw : 0 ≤ w) {σ : ℝ → ℝ} (hσ : ContinuousOn σ (Icc a b)) :
    C * w * (∫ r in a..s, σ r * riemannKernelDeriv C (s - r) w) =
      2 * Real.sqrt (C * (s - a) * w) *
        (∫ θ in (0 : ℝ)..(Real.pi / 2),
          σ ((s - a) * Real.cos θ ^ 2 + a) *
            Real.besselI 1 (2 * Real.sqrt (C * (s - a) * w) * Real.sin θ) * Real.cos θ) := by
  have hnonneg : 0 ≤ C * (s - a) * w :=
    mul_nonneg (mul_nonneg hC.le (sub_nonneg.mpr hs.1)) hw
  rcases eq_or_lt_of_le (sub_nonneg.mpr hs.1) with h0 | hsp
  · have hsa : s = a := by linarith
    rw [hsa]
    simp
  rcases eq_or_lt_of_le hw with h0 | hwp
  · rw [← h0]
    simp
  have hcont : ContinuousOn (fun r ↦ σ r * riemannKernelDeriv C (s - r) w) (Icc a s) :=
    (hσ.mono (Icc_subset_Icc le_rfl hs.2)).mul
      ((contDiff_riemannKernelDeriv C).continuous.comp
        ((continuous_const.sub continuous_id).prodMk continuous_const)).continuousOn
  rw [integral_cos_sq_subst hs.1 hcont, ← mul_assoc,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr_ae ?_
  have hae : ∀ᵐ θ ∂volume, θ ∉ ({0} : Set ℝ) := by
    have h0 : volume ({0} : Set ℝ) = 0 := (Set.toFinite ({0} : Set ℝ)).measure_zero volume
    simpa only [ae_iff, not_not, Set.ofPred_mem_eq] using h0
  filter_upwards [hae] with θ _ hmem
  rw [uIoc_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2)] at hmem
  have hsin_pos : 0 < Real.sin θ :=
    Real.sin_pos_of_pos_of_lt_pi hmem.1 (by linarith [Real.pi_pos, hmem.2])
  have hsub_cos : s - ((s - a) * Real.cos θ ^ 2 + a) = (s - a) * Real.sin θ ^ 2 := by
    have := Real.sin_sq_add_cos_sq θ
    nlinarith
  have hpos : 0 < C * (s - ((s - a) * Real.cos θ ^ 2 + a)) * w := by
    rw [hsub_cos]
    positivity
  rw [riemannKernelDeriv_eq_besselI_one_of_pos hpos]
  have hsqrt_eq : Real.sqrt (C * (s - ((s - a) * Real.cos θ ^ 2 + a)) * w) =
      Real.sqrt (C * (s - a) * w) * Real.sin θ := by
    rw [hsub_cos, show C * ((s - a) * Real.sin θ ^ 2) * w = (C * (s - a) * w) * Real.sin θ ^ 2
        by ring,
      Real.sqrt_mul hnonneg, Real.sqrt_sq hsin_pos.le]
  rw [hsqrt_eq]
  have hsq_pos : 0 < Real.sqrt (C * (s - a) * w) := Real.sqrt_pos.mpr (by positivity)
  have hne1 : Real.sqrt (C * (s - a) * w) ≠ 0 := hsq_pos.ne'
  have hne2 : Real.sin θ ≠ 0 := hsin_pos.ne'
  field_simp [hne1, hne2]
  rw [Real.sq_sqrt (show 0 ≤ C * w * (s - a) by positivity)]
  ring

/-- Trigonometric integral representation of `goursatRiemannSol` when $C > 0$, $a \le s$, and
$c \le t$. -/
theorem goursatRiemannSol_eq_trig_integral {C a b c d s t : ℝ} (hC : 0 < C)
    (hab : a ≤ b) (hcd : c ≤ d) {σ τ : ℝ → ℝ}
    (hσ : ContDiffOn ℝ 1 σ (Icc a b)) (hτ : ContDiffOn ℝ 1 τ (Icc c d))
    (hmatch : σ a = τ c) (hs : s ∈ Icc a b) (ht : t ∈ Icc c d) :
    goursatRiemannSol C a c σ τ s t =
      -σ a * Real.besselI 0 (2 * Real.sqrt (C * (s - a) * (t - c))) + σ s + τ t +
        2 * Real.sqrt (C * (s - a) * (t - c)) *
          (∫ θ in (0 : ℝ)..(Real.pi / 2),
            σ ((s - a) * Real.cos θ ^ 2 + a) *
              Real.besselI 1 (2 * Real.sqrt (C * (s - a) * (t - c)) * Real.sin θ) * Real.cos θ) +
        2 * Real.sqrt (C * (s - a) * (t - c)) *
          (∫ θ in (0 : ℝ)..(Real.pi / 2),
            τ ((t - c) * Real.cos θ ^ 2 + c) *
              Real.besselI 1 (2 * Real.sqrt (C * (s - a) * (t - c)) * Real.sin θ) *
                Real.cos θ) := by
  rw [goursatRiemannSol_ibp hab hcd hσ hτ hmatch hs ht]
  have hnonneg : 0 ≤ C * (s - a) * (t - c) :=
    mul_nonneg (mul_nonneg hC.le (sub_nonneg.mpr hs.1)) (sub_nonneg.mpr ht.1)
  rw [riemannKernel_eq_besselI_of_nonneg hnonneg,
    integral_mul_riemannKernelDeriv_eq_trig hC hs (sub_nonneg.mpr ht.1) hσ.continuousOn]
  have hsym_int : (∫ r in c..t, τ r * riemannKernelDeriv C (s - a) (t - r)) =
      ∫ r in c..t, τ r * riemannKernelDeriv C (t - r) (s - a) :=
    intervalIntegral.integral_congr fun r _ ↦ by rw [riemannKernelDeriv_symm]
  rw [hsym_int, integral_mul_riemannKernelDeriv_eq_trig hC ht (sub_nonneg.mpr hs.1) hτ.continuousOn]
  have hcomm : C * (t - c) * (s - a) = C * (s - a) * (t - c) := by ring
  rw [hcomm]

/-- Beta-trigonometric integral identity:
$\int_0^{\pi/2} \cos^{2n+1}\theta \sin^{2m+1}\theta\,d\theta = \frac{n!\,m!}{2(n+m+1)!}$. -/
theorem integral_cos_odd_mul_sin_odd (n m : ℕ) :
    (∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos θ ^ (2 * n + 1) * Real.sin θ ^ (2 * m + 1)) =
      (n ! : ℝ) * (m ! : ℝ) / (2 * ((n + m + 1)! : ℝ)) := by
  induction m generalizing n with
  | zero =>
    have hd : ∀ θ ∈ uIcc (0 : ℝ) (Real.pi / 2),
        HasDerivAt (fun x ↦ -(Real.cos x ^ (2 * n + 2) / (2 * n + 2 : ℝ)))
          (Real.cos θ ^ (2 * n + 1) * Real.sin θ ^ (2 * 0 + 1)) θ := by
      intro θ _
      have h1 := (((Real.hasDerivAt_cos θ).pow (2 * n + 2)).div_const (2 * n + 2 : ℝ)).neg
      refine h1.congr_deriv ?_
      have hne : (2 * n + 2 : ℝ) ≠ 0 := by positivity
      simp only [Nat.mul_zero, Nat.zero_add, pow_one]
      push_cast
      field_simp [hne]
    have hint : IntervalIntegrable
        (fun θ ↦ Real.cos θ ^ (2 * n + 1) * Real.sin θ ^ (2 * 0 + 1)) volume 0 (Real.pi / 2) :=
      ((Real.continuous_cos.pow _).mul (Real.continuous_sin.pow _)).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
    simp only [Real.cos_pi_div_two, Real.cos_zero, zero_pow (Nat.succ_ne_zero _), one_pow,
      zero_div, neg_zero, zero_sub, neg_neg, Nat.factorial_zero, Nat.cast_one, mul_one,
      Nat.add_zero]
    rw [Nat.factorial_succ, Nat.cast_mul]
    have hne : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hne2 : (n + 1 : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp [hne, hne2]
  | succ k ih =>
    have hu : ∀ θ ∈ uIcc (0 : ℝ) (Real.pi / 2),
        HasDerivAt (fun x ↦ Real.sin x ^ (2 * k + 2))
          ((2 * k + 2 : ℝ) * Real.sin θ ^ (2 * k + 1) * Real.cos θ) θ := by
      intro θ _
      have h1 := (Real.hasDerivAt_sin θ).pow (2 * k + 2)
      refine h1.congr_deriv ?_
      push_cast
      ring
    have hv : ∀ θ ∈ uIcc (0 : ℝ) (Real.pi / 2),
        HasDerivAt (fun x ↦ -(Real.cos x ^ (2 * n + 2) / (2 * n + 2 : ℝ)))
          (Real.cos θ ^ (2 * n + 1) * Real.sin θ) θ := by
      intro θ _
      have h1 := (((Real.hasDerivAt_cos θ).pow (2 * n + 2)).div_const (2 * n + 2 : ℝ)).neg
      refine h1.congr_deriv ?_
      have hne : (2 * n + 2 : ℝ) ≠ 0 := by positivity
      push_cast
      field_simp [hne]
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv
      (((continuous_const.mul (Real.continuous_sin.pow _)).mul
        Real.continuous_cos).intervalIntegrable _ _)
      (((Real.continuous_cos.pow _).mul Real.continuous_sin).intervalIntegrable _ _)
    have hL : (∫ θ in (0 : ℝ)..(Real.pi / 2),
        Real.cos θ ^ (2 * n + 1) * Real.sin θ ^ (2 * (k + 1) + 1)) =
        ∫ θ in (0 : ℝ)..(Real.pi / 2),
          Real.sin θ ^ (2 * k + 2) * (Real.cos θ ^ (2 * n + 1) * Real.sin θ) := by
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      rw [show 2 * (k + 1) + 1 = (2 * k + 2) + 1 by omega, pow_succ]
      ring
    rw [hL, hibp]
    simp only [Real.cos_pi_div_two, Real.sin_zero, zero_pow (Nat.succ_ne_zero _), zero_div,
      neg_zero, mul_zero, zero_mul, sub_self, zero_sub]
    have hR : (∫ θ in (0 : ℝ)..(Real.pi / 2),
        ((2 * k + 2 : ℝ) * Real.sin θ ^ (2 * k + 1) * Real.cos θ) *
          -(Real.cos θ ^ (2 * n + 2) / (2 * n + 2 : ℝ))) =
        -((2 * k + 2 : ℝ) / (2 * n + 2 : ℝ)) *
          ∫ θ in (0 : ℝ)..(Real.pi / 2),
            Real.cos θ ^ (2 * (n + 1) + 1) * Real.sin θ ^ (2 * k + 1) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      rw [show 2 * (n + 1) + 1 = (2 * n + 2) + 1 by omega, pow_succ]
      ring
    rw [hR, neg_mul, neg_neg, ih (n + 1),
      show n + 1 + k + 1 = n + (k + 1) + 1 by omega,
      Nat.factorial_succ n, Nat.factorial_succ k]
    push_cast
    have hne1 : (2 * (n : ℝ) + 2) ≠ 0 := by positivity
    have hne2 : (((n + (k + 1) + 1)! : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp [hne1, hne2]

private lemma integral_pow_mul_sub_pow (a s : ℝ) (n m : ℕ) :
    (∫ r in a..s, (r - a) ^ n * (s - r) ^ m) =
      (s - a) ^ (n + m + 1) * (n ! : ℝ) * (m ! : ℝ) / ((n + m + 1)! : ℝ) := by
  induction m generalizing n with
  | zero =>
    simp only [pow_zero, mul_one, Nat.add_zero, Nat.factorial_zero, Nat.cast_one]
    rw [intervalIntegral.integral_comp_sub_right (fun u ↦ u ^ n) a, sub_self,
      integral_pow, zero_pow (Nat.succ_ne_zero n), sub_zero, Nat.factorial_succ, Nat.cast_mul]
    have hne : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hne2 : (n + 1 : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp [hne, hne2]
  | succ k ih =>
    have hu : ∀ r ∈ uIcc a s,
        HasDerivAt (fun x ↦ (s - x) ^ (k + 1)) (-((k + 1 : ℝ) * (s - r) ^ k)) r := by
      intro r _
      have h1 := ((hasDerivAt_id r).const_sub s).pow (k + 1)
      refine h1.congr_deriv ?_
      simp only [id_eq, Nat.add_sub_cancel]
      push_cast
      ring
    have hv : ∀ r ∈ uIcc a s,
        HasDerivAt (fun x ↦ (x - a) ^ (n + 1) / (n + 1 : ℝ)) ((r - a) ^ n) r := by
      intro r _
      have h1 := ((hasDerivAt_id r).sub_const a).pow (n + 1)
      refine (h1.div_const (n + 1 : ℝ)).congr_deriv ?_
      have hne : (n + 1 : ℝ) ≠ 0 := by positivity
      simp only [id_eq, Nat.add_sub_cancel]
      push_cast
      field_simp [hne]
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv
      ((continuous_const.mul ((continuous_const.sub continuous_id).pow k)).neg.intervalIntegrable
        _ _)
      (((continuous_id.sub continuous_const).pow n).intervalIntegrable _ _)
    have hcomm : (∫ r in a..s, (r - a) ^ n * (s - r) ^ (k + 1)) =
        ∫ r in a..s, (s - r) ^ (k + 1) * (r - a) ^ n :=
      intervalIntegral.integral_congr fun _ _ ↦ mul_comm _ _
    rw [hcomm, hibp]
    simp only [sub_self, zero_pow (Nat.succ_ne_zero _), zero_mul, zero_div, mul_zero, sub_self,
      zero_sub]
    have hR : (∫ r in a..s, -((k + 1 : ℝ) * (s - r) ^ k) * ((r - a) ^ (n + 1) / (n + 1 : ℝ))) =
        -((k + 1 : ℝ) / (n + 1 : ℝ)) * ∫ r in a..s, (r - a) ^ (n + 1) * (s - r) ^ k := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun r _ ↦ by ring
    rw [hR, neg_mul, neg_neg, ih (n + 1),
      show n + 1 + k + 1 = n + (k + 1) + 1 by omega,
      Nat.factorial_succ n, Nat.factorial_succ k]
    push_cast
    have hne1 : ((n : ℝ) + 1) ≠ 0 := by positivity
    have hne2 : (((n + (k + 1) + 1)! : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp [hne1, hne2]

private lemma hasSum_integral_monomial_riemannKernelDeriv (C a s t c : ℝ) (n : ℕ) :
    HasSum
      (fun m : ℕ ↦ (C * (t - c)) ^ (m + 1) * (s - a) ^ (n + m + 1) * (n ! : ℝ) /
        (((m + 1)! : ℝ) * ((n + m + 1)! : ℝ)))
      (C * (t - c) * ∫ r in a..s, (r - a) ^ n * riemannKernelDeriv C (s - r) (t - c)) := by
  let M : ℝ := |C| * |s - a| * |t - c|
  have hbound : ∀ m : ℕ, ∀ r ∈ uIcc a s,
      |(r - a) ^ n * ((C * (s - r) * (t - c)) ^ m / ((m ! : ℝ) * ((m + 1)! : ℝ)))| ≤
        |s - a| ^ n * (M ^ m / ((m ! : ℝ) * ((m + 1)! : ℝ))) := by
    intro m r hr
    have hr1 : |r - a| ≤ |s - a| := by
      rcases le_total a s with has | hsa
      · rw [uIcc_of_le has] at hr
        rw [abs_of_nonneg (sub_nonneg.mpr hr.1), abs_of_nonneg (sub_nonneg.mpr has)]
        linarith [hr.2]
      · rw [uIcc_of_ge hsa] at hr
        rw [abs_of_nonpos (sub_nonpos.mpr hr.2), abs_of_nonpos (sub_nonpos.mpr hsa)]
        linarith [hr.1]
    have hr2 : |s - r| ≤ |s - a| := by
      rcases le_total a s with has | hsa
      · rw [uIcc_of_le has] at hr
        rw [abs_of_nonneg (sub_nonneg.mpr hr.2), abs_of_nonneg (sub_nonneg.mpr has)]
        linarith [hr.1]
      · rw [uIcc_of_ge hsa] at hr
        rw [abs_of_nonpos (sub_nonpos.mpr hr.1), abs_of_nonpos (sub_nonpos.mpr hsa)]
        linarith [hr.2]
    rw [abs_mul, abs_pow, abs_div, abs_pow, abs_mul, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ (m ! : ℝ) * ((m + 1)! : ℝ))]
    have hMm : (|C| * |s - r| * |t - c|) ^ m ≤ M ^ m := by
      change _ ≤ (|C| * |s - a| * |t - c|) ^ m
      gcongr
    gcongr
  have hsum_u : Summable (fun m : ℕ ↦ |s - a| ^ n * (M ^ m / ((m ! : ℝ) * ((m + 1)! : ℝ)))) :=
    ((hasSum_riemannKernelDeriv |C| |s - a| |t - c|).summable).mul_left (|s - a| ^ n)
  have hterm_cont : ∀ m : ℕ, Continuous (fun r : ℝ ↦
      (r - a) ^ n * ((C * (s - r) * (t - c)) ^ m / ((m ! : ℝ) * ((m + 1)! : ℝ)))) :=
    fun m ↦ by fun_prop
  have htend_int : Tendsto
      (fun N : ℕ ↦ ∫ r in a..s,
        ∑ m ∈ Finset.range N,
          (r - a) ^ n * ((C * (s - r) * (t - c)) ^ m / ((m ! : ℝ) * ((m + 1)! : ℝ))))
      atTop
      (𝓝 (∫ r in a..s, (r - a) ^ n * riemannKernelDeriv C (s - r) (t - c))) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ ↦ ∑' m : ℕ, |s - a| ^ n * (M ^ m / ((m ! : ℝ) * ((m + 1)! : ℝ))))
      (Filter.Eventually.of_forall fun N ↦
        (continuous_sum_range hterm_cont N).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun N ↦ Filter.Eventually.of_forall fun r hr ↦ ?_)
      intervalIntegrable_const
      (Filter.Eventually.of_forall fun r _ ↦ ?_)
    · rw [Real.norm_eq_abs]
      calc |∑ m ∈ Finset.range N,
              (r - a) ^ n * ((C * (s - r) * (t - c)) ^ m / ((m ! : ℝ) * ((m + 1)! : ℝ)))|
          ≤ ∑ m ∈ Finset.range N,
              |(r - a) ^ n * ((C * (s - r) * (t - c)) ^ m / ((m ! : ℝ) * ((m + 1)! : ℝ)))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ m ∈ Finset.range N, |s - a| ^ n * (M ^ m / ((m ! : ℝ) * ((m + 1)! : ℝ))) :=
            Finset.sum_le_sum fun m _ ↦ hbound m r (Ioc_subset_Icc_self hr)
        _ ≤ ∑' m : ℕ, |s - a| ^ n * (M ^ m / ((m ! : ℝ) * ((m + 1)! : ℝ))) :=
            hsum_u.sum_le_tsum _ fun m _ ↦ by positivity
    · exact ((hasSum_riemannKernelDeriv C (s - r) (t - c)).mul_left ((r - a) ^ n)).tendsto_sum_nat
  have hterm : ∀ m : ℕ,
      C * (t - c) * (∫ r in a..s,
        (r - a) ^ n * ((C * (s - r) * (t - c)) ^ m / ((m ! : ℝ) * ((m + 1)! : ℝ)))) =
      (C * (t - c)) ^ (m + 1) * (s - a) ^ (n + m + 1) * (n ! : ℝ) /
        (((m + 1)! : ℝ) * ((n + m + 1)! : ℝ)) := by
    intro m
    have hrew : (∫ r in a..s,
        (r - a) ^ n * ((C * (s - r) * (t - c)) ^ m / ((m ! : ℝ) * ((m + 1)! : ℝ)))) =
        (C * (t - c)) ^ m / ((m ! : ℝ) * ((m + 1)! : ℝ)) *
          ∫ r in a..s, (r - a) ^ n * (s - r) ^ m := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun r _ ↦ ?_
      rw [show C * (s - r) * (t - c) = C * (t - c) * (s - r) by ring, mul_pow]
      ring
    rw [hrew, integral_pow_mul_sub_pow]
    have hm : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hm1 : (((m + 1)! : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hnm1 : (((n + m + 1)! : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [pow_succ']
    field_simp [hm, hm1, hnm1]
    ring
  have hs_summable : Summable (fun m : ℕ ↦
      (C * (t - c)) ^ (m + 1) * (s - a) ^ (n + m + 1) * (n ! : ℝ) /
        (((m + 1)! : ℝ) * ((n + m + 1)! : ℝ))) := by
    refine Summable.of_norm_bounded (g := fun m : ℕ ↦
        |C * (t - c)| * |s - a| ^ (n + 1) * (M ^ m / ((m ! : ℝ) * ((m + 1)! : ℝ))))
      ((hasSum_riemannKernelDeriv |C| |s - a| |t - c|).summable.mul_left _) fun m ↦ ?_
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_mul, abs_pow, abs_pow,
      abs_of_nonneg (a := (n ! : ℝ)) (Nat.cast_nonneg _),
      abs_of_nonneg (a := (((m + 1)! : ℕ) : ℝ) * (((n + m + 1)! : ℕ) : ℝ)) (by positivity)]
    have hfac : (n ! : ℝ) * (m ! : ℝ) ≤ ((n + m + 1)! : ℝ) := by
      have h1 : n ! * m ! ≤ (n + m)! := factorial_mul_factorial_le_factorial_add n m
      have h2 : (n + m)! ≤ (n + m + 1)! := Nat.factorial_le (Nat.le_succ _)
      exact_mod_cast h1.trans h2
    have h1 : (n ! : ℝ) / (((m + 1)! : ℝ) * ((n + m + 1)! : ℝ)) ≤
        1 / ((m ! : ℝ) * ((m + 1)! : ℝ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [show (0 : ℝ) < ((m + 1)! : ℝ) by positivity]
    have h2 : |C * (t - c)| ^ (m + 1) * |s - a| ^ (n + m + 1) =
        |C * (t - c)| * |s - a| ^ (n + 1) * M ^ m := by
      simp only [M]
      rw [pow_succ', show n + m + 1 = (n + 1) + m by omega, pow_add, abs_mul, mul_pow, mul_pow]
      ring
    rw [h2, mul_div_assoc]
    calc |C * (t - c)| * |s - a| ^ (n + 1) * M ^ m *
            ((n ! : ℝ) / (((m + 1)! : ℝ) * ((n + m + 1)! : ℝ)))
        ≤ |C * (t - c)| * |s - a| ^ (n + 1) * M ^ m * (1 / ((m ! : ℝ) * ((m + 1)! : ℝ))) := by
          gcongr
      _ = |C * (t - c)| * |s - a| ^ (n + 1) * (M ^ m / ((m ! : ℝ) * ((m + 1)! : ℝ))) := by ring
  refine hs_summable.hasSum_iff_tendsto_nat.mpr ?_
  have hmul := htend_int.const_mul (C * (t - c))
  refine hmul.congr fun N ↦ ?_
  rw [integral_sum_range (fun m ↦ (hterm_cont m).intervalIntegrable a s) N, Finset.mul_sum]
  exact Finset.sum_congr rfl fun m _ ↦ hterm m

/-- Exact power-series expansion of each monomial boundary contribution to the Goursat Riemann
integral solution. -/
theorem hasSum_monomial_goursat_term (C a s t c : ℝ) (n : ℕ) :
    HasSum
      (fun m : ℕ ↦ (C * (t - c)) ^ m * (s - a) ^ (n + m) * (n ! : ℝ) /
        ((m ! : ℝ) * ((n + m)! : ℝ)))
      ((s - a) ^ n +
        C * (t - c) * ∫ r in a..s, (r - a) ^ n * riemannKernelDeriv C (s - r) (t - c)) := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one, pow_zero, one_mul, add_zero, Nat.factorial_zero, Nat.cast_one]
  have h0 : (s - a) ^ n * (n ! : ℝ) / (n ! : ℝ) = (s - a) ^ n := by
    have hn : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    field_simp [hn]
  rw [h0, add_sub_cancel_left]
  refine (hasSum_integral_monomial_riemannKernelDeriv C a s t c n).congr_fun fun m ↦ ?_
  rw [Nat.add_assoc]

private lemma tendsto_integral_of_tendstoUniformlyOn {a b s : ℝ} (hs : s ∈ Icc a b)
    {p : ℕ → ℝ} {σ K : ℝ → ℝ}
    (hK : ContinuousOn K (Icc a b))
    (hunif : TendstoUniformlyOn (fun N r ↦ ∑ n ∈ Finset.range N, p n * (r - a) ^ n)
      σ atTop (Icc a b)) :
    Tendsto
      (fun N ↦ ∑ n ∈ Finset.range N, p n * ∫ r in a..s, (r - a) ^ n * K r)
      atTop (𝓝 (∫ r in a..s, σ r * K r)) := by
  have hcomp : IsCompact (Icc a b) := isCompact_Icc
  obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn hK
  set B := max M 0
  have hB0 : 0 ≤ B := le_max_right _ _
  have hsub : Icc a s ⊆ Icc a b := Icc_subset_Icc le_rfl hs.2
  have hpoly_cont : ∀ n : ℕ, Continuous (fun r : ℝ ↦ p n * (r - a) ^ n) := fun n ↦ by fun_prop
  have hσ_cont : ContinuousOn σ (Icc a b) :=
    hunif.continuousOn (Filter.Eventually.of_forall fun N ↦
      (continuous_sum_range hpoly_cont N).continuousOn).frequently
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hε' : 0 < ε / ((B + 1) * (s - a + 1)) := by
    have : 0 < s - a + 1 := by linarith [hs.1]
    positivity
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp
    (Metric.tendstoUniformlyOn_iff.mp hunif (ε / ((B + 1) * (s - a + 1))) hε')
  refine ⟨N₀, fun N hN ↦ ?_⟩
  have hsum_eq : (∑ n ∈ Finset.range N, p n * ∫ r in a..s, (r - a) ^ n * K r) =
      ∫ r in a..s, (∑ n ∈ Finset.range N, p n * (r - a) ^ n) * K r := by
    have h1 : ∀ n : ℕ, p n * (∫ r in a..s, (r - a) ^ n * K r) =
        ∫ r in a..s, p n * (r - a) ^ n * K r := fun n ↦ by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun r _ ↦ by ring
    simp_rw [h1]
    rw [← integral_sum_range (f := fun n r ↦ p n * (r - a) ^ n * K r) (fun n ↦
      (((hpoly_cont n).continuousOn.mul (hK.mono hsub)).mono
        (by rw [uIcc_of_le hs.1])).intervalIntegrable) N]
    exact intervalIntegral.integral_congr fun r _ ↦ by rw [Finset.sum_mul]
  rw [hsum_eq, Real.dist_eq]
  have hint1 : IntervalIntegrable (fun r ↦ (∑ n ∈ Finset.range N, p n * (r - a) ^ n) * K r)
      volume a s := by
    have hc : ContinuousOn
        (fun r ↦ (∑ n ∈ Finset.range N, p n * (r - a) ^ n) * K r) (Icc a s) :=
      ((continuous_sum_range hpoly_cont N).continuousOn).mul (hK.mono hsub)
    exact (hc.mono (by rw [uIcc_of_le hs.1])).intervalIntegrable
  have hint2 : IntervalIntegrable (fun r ↦ σ r * K r) volume a s :=
    (((hσ_cont.mono hsub).mul (hK.mono hsub)).mono (by rw [uIcc_of_le hs.1])).intervalIntegrable
  rw [← intervalIntegral.integral_sub hint1 hint2]
  have hle : |∫ r in a..s,
      ((∑ n ∈ Finset.range N, p n * (r - a) ^ n) * K r - σ r * K r)| ≤
      (ε / ((B + 1) * (s - a + 1)) * B) * |s - a| := by
    simpa only [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun r ↦ (∑ n ∈ Finset.range N, p n * (r - a) ^ n) * K r - σ r * K r) fun r hr ↦ by
        rw [uIoc_of_le hs.1] at hr
        have hr_ab : r ∈ Icc a b := ⟨hr.1.le, hr.2.trans hs.2⟩
        have hdiff : |(∑ n ∈ Finset.range N, p n * (r - a) ^ n) - σ r| <
            ε / ((B + 1) * (s - a + 1)) := by
          simpa [Real.dist_eq, abs_sub_comm] using hN₀ N hN r hr_ab
        have hKr : |K r| ≤ B := (hM r hr_ab).trans (le_max_left _ _)
        rw [Real.norm_eq_abs,
          show (∑ n ∈ Finset.range N, p n * (r - a) ^ n) * K r - σ r * K r =
            ((∑ n ∈ Finset.range N, p n * (r - a) ^ n) - σ r) * K r by ring, abs_mul]
        exact mul_le_mul hdiff.le hKr (abs_nonneg _) (by positivity)
  rw [abs_of_nonneg (sub_nonneg.mpr hs.1)] at hle
  have hpos1 : 0 < B + 1 := by linarith
  have hpos2 : 0 < s - a + 1 := by linarith [hs.1]
  have hlt : (ε / ((B + 1) * (s - a + 1)) * B) * (s - a) < ε := by
    have h1 : B * (s - a) < (B + 1) * (s - a + 1) := by nlinarith [hs.1]
    calc (ε / ((B + 1) * (s - a + 1)) * B) * (s - a)
        = ε / ((B + 1) * (s - a + 1)) * (B * (s - a)) := by ring
      _ < ε / ((B + 1) * (s - a + 1)) * ((B + 1) * (s - a + 1)) := by gcongr
      _ = ε := by field_simp [hpos1.ne', hpos2.ne']
  exact hle.trans_lt hlt

/-- Under uniform convergence of the boundary power series on $[a, b]$ and $[c, d]$, the partial
sums of the first double-series representation converge to `goursatRiemannSol C a c σ τ s t`. -/
theorem goursat_double_series_tendsto_one {C a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    {σ τ : ℝ → ℝ} {p q : ℕ → ℝ}
    (hσ : ContDiffOn ℝ 1 σ (Icc a b)) (hτ : ContDiffOn ℝ 1 τ (Icc c d))
    (hmatch : σ a = τ c)
    (hσ_unif : TendstoUniformlyOn (fun N r ↦ ∑ n ∈ Finset.range N, p n * (r - a) ^ n)
      σ atTop (Icc a b))
    (hτ_unif : TendstoUniformlyOn (fun N r ↦ ∑ n ∈ Finset.range N, q n * (r - c) ^ n)
      τ atTop (Icc c d))
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc c d) :
    Tendsto
      (fun N : ℕ ↦
        (∑ n ∈ Finset.range N,
          ∑' m : ℕ, p (n + 1) * ((C * (t - c)) ^ m * (s - a) ^ (n + 1 + m) / (m ! : ℝ)) *
            (((n + 1)! : ℝ) / ((n + 1 + m)! : ℝ))) +
        (∑ n ∈ Finset.range N,
          ∑' m : ℕ, q n * ((C * (s - a)) ^ m * (t - c) ^ (n + m) / (m ! : ℝ)) *
            ((n ! : ℝ) / ((n + m)! : ℝ))))
      atTop (𝓝 (goursatRiemannSol C a c σ τ s t)) := by
  have hp0 : p 0 = σ a := by
    have hpt := hσ_unif.tendsto_at (⟨le_rfl, hab⟩ : a ∈ Icc a b)
    have hconst : ∀ N ≥ 1, (∑ n ∈ Finset.range N, p n * (a - a) ^ n) = p 0 := by
      intro N hN
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hN
      rw [Finset.sum_range_succ']
      simp
    exact tendsto_nhds_unique (tendsto_const_nhds.congr' (by
      filter_upwards [eventually_ge_atTop 1] with N hN
      exact (hconst N hN).symm)) hpt
  have hK1 : ContinuousOn (fun r ↦ riemannKernelDeriv C (s - r) (t - c)) (Icc a b) :=
    ((contDiff_riemannKernelDeriv C).continuous.comp
      ((continuous_const.sub continuous_id).prodMk continuous_const)).continuousOn
  have hK2 : ContinuousOn (fun r ↦ riemannKernelDeriv C (s - a) (t - r)) (Icc c d) :=
    ((contDiff_riemannKernelDeriv C).continuous.comp
      (continuous_const.prodMk (continuous_const.sub continuous_id))).continuousOn
  have hI1 := (tendsto_integral_of_tendstoUniformlyOn hs hK1 hσ_unif).const_mul (C * (t - c))
  have hI2 := (tendsto_integral_of_tendstoUniformlyOn ht hK2 hτ_unif).const_mul (C * (s - a))
  have hσs := hσ_unif.tendsto_at hs
  have hτt := hτ_unif.tendsto_at ht
  have hcomb :=
    ((hσs.add hI1).add (hτt.add hI2)).sub_const (σ a * riemannKernel C (s - a) (t - c))
  have htarget :
      (σ s + C * (t - c) * ∫ r in a..s, σ r * riemannKernelDeriv C (s - r) (t - c)) +
      (τ t + C * (s - a) * ∫ r in c..t, τ r * riemannKernelDeriv C (s - a) (t - r)) -
      σ a * riemannKernel C (s - a) (t - c) = goursatRiemannSol C a c σ τ s t := by
    rw [goursatRiemannSol_ibp hab hcd hσ hτ hmatch hs ht]
    ring
  rw [htarget] at hcomb
  have hshift := hcomb.comp (tendsto_add_atTop_nat 1)
  have hp_term : ∀ n : ℕ,
      (∑' m : ℕ, p n * ((C * (t - c)) ^ m * (s - a) ^ (n + m) / (m ! : ℝ)) *
        ((n ! : ℝ) / ((n + m)! : ℝ))) =
      p n * ((s - a) ^ n +
        C * (t - c) * ∫ r in a..s, (r - a) ^ n * riemannKernelDeriv C (s - r) (t - c)) := by
    intro n
    have hs1 := (hasSum_monomial_goursat_term C a s t c n).mul_left (p n)
    refine (hs1.congr_fun fun m ↦ by ring).tsum_eq
  have hq_term : ∀ n : ℕ,
      (∑' m : ℕ, q n * ((C * (s - a)) ^ m * (t - c) ^ (n + m) / (m ! : ℝ)) *
        ((n ! : ℝ) / ((n + m)! : ℝ))) =
      q n * ((t - c) ^ n +
        C * (s - a) * ∫ r in c..t, (r - c) ^ n * riemannKernelDeriv C (s - a) (t - r)) := by
    intro n
    have hs1 := (hasSum_monomial_goursat_term C c t s a n).mul_left (q n)
    have hsym : (∫ r in c..t, (r - c) ^ n * riemannKernelDeriv C (t - r) (s - a)) =
        ∫ r in c..t, (r - c) ^ n * riemannKernelDeriv C (s - a) (t - r) :=
      intervalIntegral.integral_congr fun r _ ↦ by rw [riemannKernelDeriv_symm]
    rw [hsym] at hs1
    refine (hs1.congr_fun fun m ↦ by ring).tsum_eq
  have h0_p : p 0 * ((s - a) ^ 0 +
      C * (t - c) * ∫ r in a..s, (r - a) ^ 0 * riemannKernelDeriv C (s - r) (t - c)) =
      σ a * riemannKernel C (s - a) (t - c) := by
    rw [← hp_term 0, hp0]
    have h1 := (hasSum_riemannKernel C (s - a) (t - c)).mul_left (σ a)
    refine (h1.congr_fun fun m ↦ ?_).tsum_eq
    simp only [Nat.zero_add, Nat.factorial_zero, Nat.cast_one, mul_pow, sq]
    ring
  have htail : Tendsto (fun N : ℕ ↦
      ∑' m : ℕ, q N * ((C * (s - a)) ^ m * (t - c) ^ (N + m) / (m ! : ℝ)) *
        ((N ! : ℝ) / ((N + m)! : ℝ))) atTop (𝓝 0) := by
    have hdiff := (hτt.add hI2).comp (tendsto_add_atTop_nat 1) |>.sub (hτt.add hI2)
    rw [sub_self] at hdiff
    refine hdiff.congr fun N ↦ ?_
    rw [hq_term N]
    simp only [Function.comp_apply, Finset.sum_range_succ, mul_add]
    ring
  have hfinal := hshift.sub htail
  rw [sub_zero] at hfinal
  refine hfinal.congr fun N ↦ ?_
  simp only [Function.comp_apply]
  have hS1 : (∑ n ∈ Finset.range (N + 1), p n * (s - a) ^ n) +
      C * (t - c) * (∑ n ∈ Finset.range (N + 1),
        p n * ∫ r in a..s, (r - a) ^ n * riemannKernelDeriv C (s - r) (t - c)) -
      σ a * riemannKernel C (s - a) (t - c) =
      ∑ n ∈ Finset.range N,
        ∑' m : ℕ, p (n + 1) * ((C * (t - c)) ^ m * (s - a) ^ (n + 1 + m) / (m ! : ℝ)) *
          (((n + 1)! : ℝ) / ((n + 1 + m)! : ℝ)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_range_succ']
    have hrew : ∀ n : ℕ, p n * (s - a) ^ n +
        C * (t - c) *
          (p n * ∫ r in a..s, (r - a) ^ n * riemannKernelDeriv C (s - r) (t - c)) =
        p n * ((s - a) ^ n +
          C * (t - c) * ∫ r in a..s, (r - a) ^ n * riemannKernelDeriv C (s - r) (t - c)) :=
      fun n ↦ by ring
    simp_rw [hrew, h0_p, hp_term]
    ring
  have hS2 : (∑ n ∈ Finset.range (N + 1), q n * (t - c) ^ n) +
      C * (s - a) * (∑ n ∈ Finset.range (N + 1),
        q n * ∫ r in c..t, (r - c) ^ n * riemannKernelDeriv C (s - a) (t - r)) -
      (∑' m : ℕ, q N * ((C * (s - a)) ^ m * (t - c) ^ (N + m) / (m ! : ℝ)) *
        ((N ! : ℝ) / ((N + m)! : ℝ))) =
      ∑ n ∈ Finset.range N,
        ∑' m : ℕ, q n * ((C * (s - a)) ^ m * (t - c) ^ (n + m) / (m ! : ℝ)) *
          ((n ! : ℝ) / ((n + m)! : ℝ)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_range_succ]
    have hrew : ∀ n : ℕ, q n * (t - c) ^ n +
        C * (s - a) *
          (q n * ∫ r in c..t, (r - c) ^ n * riemannKernelDeriv C (s - a) (t - r)) =
        q n * ((t - c) ^ n +
          C * (s - a) * ∫ r in c..t, (r - c) ^ n * riemannKernelDeriv C (s - a) (t - r)) :=
      fun n ↦ by ring
    simp_rw [hrew, hq_term]
    ring
  linarith

/-- Symmetric partial-sum convergence of the second double-series representation for
`goursatRiemannSol C a c σ τ s t`. -/
theorem goursat_double_series_tendsto_two {C a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    {σ τ : ℝ → ℝ} {p q : ℕ → ℝ}
    (hσ : ContDiffOn ℝ 1 σ (Icc a b)) (hτ : ContDiffOn ℝ 1 τ (Icc c d))
    (hmatch : σ a = τ c)
    (hσ_unif : TendstoUniformlyOn (fun N r ↦ ∑ n ∈ Finset.range N, p n * (r - a) ^ n)
      σ atTop (Icc a b))
    (hτ_unif : TendstoUniformlyOn (fun N r ↦ ∑ n ∈ Finset.range N, q n * (r - c) ^ n)
      τ atTop (Icc c d))
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc c d) :
    Tendsto
      (fun N : ℕ ↦
        (∑ n ∈ Finset.range N,
          ∑' m : ℕ, p n * ((C * (t - c)) ^ m * (s - a) ^ (n + m) / (m ! : ℝ)) *
            ((n ! : ℝ) / ((n + m)! : ℝ))) +
        (∑ n ∈ Finset.range N,
          ∑' m : ℕ, q (n + 1) * ((C * (s - a)) ^ m * (t - c) ^ (n + 1 + m) / (m ! : ℝ)) *
            (((n + 1)! : ℝ) / ((n + 1 + m)! : ℝ))))
      atTop (𝓝 (goursatRiemannSol C a c σ τ s t)) := by
  have hsym := goursat_double_series_tendsto_one (C := C)
    hcd hab hτ hσ hmatch.symm hτ_unif hσ_unif ht hs
  rw [goursatRiemannSol_symm hmatch] at hsym
  exact hsym.congr fun _ ↦ add_comm _ _

private lemma tendstoUniformlyOn_of_summable_endpoint {a b : ℝ} (hab : a ≤ b)
    {p : ℕ → ℝ} {σ : ℝ → ℝ}
    (hsum_end : Summable (fun n : ℕ ↦ p n * (b - a) ^ n))
    (hval : ∀ r ∈ Icc a b, HasSum (fun n : ℕ ↦ p n * (r - a) ^ n) (σ r)) :
    TendstoUniformlyOn (fun N r ↦ ∑ n ∈ Finset.range N, p n * (r - a) ^ n) σ atTop (Icc a b) := by
  have h := tendstoUniformlyOn_tsum_nat (f := fun n r ↦ p n * (r - a) ^ n) (s := Icc a b)
    hsum_end.abs fun n r hr ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_pow,
        abs_of_nonneg (sub_nonneg.mpr hr.1), abs_of_nonneg (sub_nonneg.mpr hab)]
      gcongr
      · exact sub_nonneg.mpr hr.1
      · exact hr.2
  exact h.congr_right fun r hr ↦ (hval r hr).tsum_eq

private lemma summable_double_series_outer {C a b c s t : ℝ} (hab : a ≤ b)
    {p : ℕ → ℝ} (hsum_end : Summable (fun n : ℕ ↦ p n * (b - a) ^ n))
    (hs : s ∈ Icc a b) :
    Summable (fun n : ℕ ↦
      ∑' m : ℕ, p n * ((C * (t - c)) ^ m * (s - a) ^ (n + m) / (m ! : ℝ)) *
        ((n ! : ℝ) / ((n + m)! : ℝ))) := by
  set K := riemannKernel |C| (s - a) |t - c|
  have hK0 : 0 ≤ K := by
    have h := hasSum_riemannKernel |C| (s - a) |t - c|
    simp only [K]
    rw [← h.tsum_eq]
    exact tsum_nonneg fun m ↦ by
      have : 0 ≤ |C| * (s - a) * |t - c| :=
        mul_nonneg (mul_nonneg (abs_nonneg _) (sub_nonneg.mpr hs.1)) (abs_nonneg _)
      positivity
  refine Summable.of_norm_bounded (g := fun n : ℕ ↦ |p n * (b - a) ^ n| * K)
    (hsum_end.abs.mul_right K) fun n ↦ ?_
  rw [Real.norm_eq_abs]
  have hterm_le : ∀ m : ℕ,
      |p n * ((C * (t - c)) ^ m * (s - a) ^ (n + m) / (m ! : ℝ)) *
        ((n ! : ℝ) / ((n + m)! : ℝ))| ≤
      |p n| * (s - a) ^ n * ((|C| * (s - a) * |t - c|) ^ m / ((m ! : ℝ) ^ 2)) := by
    intro m
    rw [abs_mul, abs_mul, abs_div, abs_div, abs_mul, abs_pow, abs_pow, abs_mul,
      abs_of_nonneg (a := s - a) (sub_nonneg.mpr hs.1),
      abs_of_nonneg (a := (m ! : ℝ)) (Nat.cast_nonneg _),
      abs_of_nonneg (a := (n ! : ℝ)) (Nat.cast_nonneg _),
      abs_of_nonneg (a := ((n + m)! : ℝ)) (Nat.cast_nonneg _)]
    have hfac : (n ! : ℝ) * (m ! : ℝ) ≤ ((n + m)! : ℝ) := by
      exact_mod_cast factorial_mul_factorial_le_factorial_add n m
    have hdiv : (n ! : ℝ) / ((m ! : ℝ) * ((n + m)! : ℝ)) ≤ 1 / ((m ! : ℝ) ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity), sq]
      nlinarith [show (0 : ℝ) < (m ! : ℝ) by positivity]
    rw [pow_add, mul_pow, mul_pow, mul_pow]
    calc |p n| * (|C| ^ m * |t - c| ^ m * ((s - a) ^ n * (s - a) ^ m) / (m ! : ℝ)) *
          ((n ! : ℝ) / ((n + m)! : ℝ))
        = (|p n| * (s - a) ^ n) * (|C| ^ m * (s - a) ^ m * |t - c| ^ m) *
          ((n ! : ℝ) / ((m ! : ℝ) * ((n + m)! : ℝ))) := by ring
      _ ≤ (|p n| * (s - a) ^ n) * (|C| ^ m * (s - a) ^ m * |t - c| ^ m) *
          (1 / ((m ! : ℝ) ^ 2)) := by
          have : 0 ≤ (|p n| * (s - a) ^ n) * (|C| ^ m * (s - a) ^ m * |t - c| ^ m) :=
            mul_nonneg (mul_nonneg (abs_nonneg _) (pow_nonneg (sub_nonneg.mpr hs.1) n))
              (mul_nonneg (mul_nonneg (pow_nonneg (abs_nonneg _) m)
                (pow_nonneg (sub_nonneg.mpr hs.1) m)) (pow_nonneg (abs_nonneg _) m))
          gcongr
      _ = |p n| * (s - a) ^ n * ((|C| ^ m * (s - a) ^ m * |t - c| ^ m) / ((m ! : ℝ) ^ 2)) := by
          ring
  have hinner_sum : Summable (fun m : ℕ ↦
      |p n * ((C * (t - c)) ^ m * (s - a) ^ (n + m) / (m ! : ℝ)) *
        ((n ! : ℝ) / ((n + m)! : ℝ))|) :=
    Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) hterm_le
      ((hasSum_riemannKernel |C| (s - a) |t - c|).summable.mul_left (|p n| * (s - a) ^ n))
  have hnorm_sum : Summable (fun m : ℕ ↦
      ‖p n * ((C * (t - c)) ^ m * (s - a) ^ (n + m) / (m ! : ℝ)) *
        ((n ! : ℝ) / ((n + m)! : ℝ))‖) := by
    simpa only [Real.norm_eq_abs] using hinner_sum
  calc |∑' m : ℕ, p n * ((C * (t - c)) ^ m * (s - a) ^ (n + m) / (m ! : ℝ)) *
          ((n ! : ℝ) / ((n + m)! : ℝ))|
      ≤ ∑' m : ℕ, |p n * ((C * (t - c)) ^ m * (s - a) ^ (n + m) / (m ! : ℝ)) *
          ((n ! : ℝ) / ((n + m)! : ℝ))| := by
        simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ ∑' m : ℕ, |p n| * (s - a) ^ n * ((|C| * (s - a) * |t - c|) ^ m / ((m ! : ℝ) ^ 2)) :=
        hinner_sum.tsum_le_tsum hterm_le
          ((hasSum_riemannKernel |C| (s - a) |t - c|).summable.mul_left _)
    _ = |p n| * (s - a) ^ n * K := by
        rw [tsum_mul_left, (hasSum_riemannKernel |C| (s - a) |t - c|).tsum_eq]
    _ ≤ |p n * (b - a) ^ n| * K := by
        rw [abs_mul, abs_pow, abs_of_nonneg (a := b - a) (sub_nonneg.mpr hab)]
        gcongr
        · exact sub_nonneg.mpr hs.1
        · exact hs.2

/-- When the boundary power series converge absolutely at the endpoints $b$ and $d$,
`goursatRiemannSol` equals the first unconditional double-series sum. -/
theorem goursat_double_series_eq_one {C a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    {σ τ : ℝ → ℝ} {p q : ℕ → ℝ}
    (hσ : ContDiffOn ℝ 1 σ (Icc a b)) (hτ : ContDiffOn ℝ 1 τ (Icc c d))
    (hmatch : σ a = τ c)
    (hp_sum : Summable (fun n : ℕ ↦ p n * (b - a) ^ n))
    (hq_sum : Summable (fun n : ℕ ↦ q n * (d - c) ^ n))
    (hσ_eq : ∀ r ∈ Icc a b, HasSum (fun n : ℕ ↦ p n * (r - a) ^ n) (σ r))
    (hτ_eq : ∀ r ∈ Icc c d, HasSum (fun n : ℕ ↦ q n * (r - c) ^ n) (τ r))
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc c d) :
    goursatRiemannSol C a c σ τ s t =
      (∑' n : ℕ,
        ∑' m : ℕ, p (n + 1) * ((C * (t - c)) ^ m * (s - a) ^ (n + 1 + m) / (m ! : ℝ)) *
          (((n + 1)! : ℝ) / ((n + 1 + m)! : ℝ))) +
      (∑' n : ℕ,
        ∑' m : ℕ, q n * ((C * (s - a)) ^ m * (t - c) ^ (n + m) / (m ! : ℝ)) *
          ((n ! : ℝ) / ((n + m)! : ℝ))) := by
  have hσ_unif := tendstoUniformlyOn_of_summable_endpoint hab hp_sum hσ_eq
  have hτ_unif := tendstoUniformlyOn_of_summable_endpoint hcd hq_sum hτ_eq
  have ht1 := goursat_double_series_tendsto_one (C := C)
    hab hcd hσ hτ hmatch hσ_unif hτ_unif hs ht
  have hs1 : Summable (fun n : ℕ ↦
      ∑' m : ℕ, p (n + 1) * ((C * (t - c)) ^ m * (s - a) ^ (n + 1 + m) / (m ! : ℝ)) *
        (((n + 1)! : ℝ) / ((n + 1 + m)! : ℝ))) :=
    (summable_double_series_outer (C := C) (c := c) (t := t) hab hp_sum hs).comp_injective
      Nat.succ_injective
  have hs2 : Summable (fun n : ℕ ↦
      ∑' m : ℕ, q n * ((C * (s - a)) ^ m * (t - c) ^ (n + m) / (m ! : ℝ)) *
        ((n ! : ℝ) / ((n + m)! : ℝ))) :=
    summable_double_series_outer (C := C) (c := a) (t := s) hcd hq_sum ht
  have ht2 := (hs1.hasSum.tendsto_sum_nat).add (hs2.hasSum.tendsto_sum_nat)
  exact tendsto_nhds_unique ht1 ht2

/-- When the boundary power series converge absolutely at the endpoints $b$ and $d$,
`goursatRiemannSol` equals the symmetric unconditional double-series sum. -/
theorem goursat_double_series_eq_two {C a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    {σ τ : ℝ → ℝ} {p q : ℕ → ℝ}
    (hσ : ContDiffOn ℝ 1 σ (Icc a b)) (hτ : ContDiffOn ℝ 1 τ (Icc c d))
    (hmatch : σ a = τ c)
    (hp_sum : Summable (fun n : ℕ ↦ p n * (b - a) ^ n))
    (hq_sum : Summable (fun n : ℕ ↦ q n * (d - c) ^ n))
    (hσ_eq : ∀ r ∈ Icc a b, HasSum (fun n : ℕ ↦ p n * (r - a) ^ n) (σ r))
    (hτ_eq : ∀ r ∈ Icc c d, HasSum (fun n : ℕ ↦ q n * (r - c) ^ n) (τ r))
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc c d) :
    goursatRiemannSol C a c σ τ s t =
      (∑' n : ℕ,
        ∑' m : ℕ, p n * ((C * (t - c)) ^ m * (s - a) ^ (n + m) / (m ! : ℝ)) *
          ((n ! : ℝ) / ((n + m)! : ℝ))) +
      (∑' n : ℕ,
        ∑' m : ℕ, q (n + 1) * ((C * (s - a)) ^ m * (t - c) ^ (n + 1 + m) / (m ! : ℝ)) *
          (((n + 1)! : ℝ) / ((n + 1 + m)! : ℝ))) := by
  have hsym := goursat_double_series_eq_one (C := C)
    hcd hab hτ hσ hmatch.symm hq_sum hp_sum hτ_eq hσ_eq ht hs
  rw [goursatRiemannSol_symm hmatch] at hsym
  rw [hsym, add_comm]

end Papers.arxiv_2502_08470
