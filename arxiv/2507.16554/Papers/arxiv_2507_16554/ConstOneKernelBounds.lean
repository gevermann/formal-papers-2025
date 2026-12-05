module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladislav V. Kravchenko, L. Estefania
   Murcia-Lozano, Nikolaos Pallikarakis, "Neumann series of Bessel functions in direct and
   inverse spherically symmetric transmission eigenvalue problems", arXiv:2507.16554 (v1),
   https://arxiv.org/abs/2507.16554v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_16554.NsbfConvergence

import PaperLib.Analysis.Approximation.LegendreProjection
import PaperLib.Analysis.SingularSturmLiouville.GoursatKernel
import PaperLib.Analysis.SingularSturmLiouville.NeumannBesselSeries
import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.Legendre
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Papers.arxiv_2507_16554.LegendreIbpBounds

/-!
# Exact Goursat Series and NSBF Coefficient Tail Bounds for `q(x) ≡ 1`

This module evaluates the Goursat Picard iterates `goursatPicard` and Fourier–Legendre NSBF
coefficients for the constant Sturm–Liouville potential `q(x) ≡ 1` on `[0, 1]`, proving sharp
`m = 1` approximations and `m ≥ 2` tail bounds under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2507_16554.slNsbfCosCoeff_const_one_one_approx`:
  `|(g₁(x) / x).re - x³ / 24| ≤ (5 / 9) x⁴` for `x ∈ (0, 1]`.
* `Papers.arxiv_2507_16554.slNsbfSinCoeff_const_one_one_approx`:
  `|(s₁(x) / x).re - x³ / 40| ≤ (7 / 9) x⁴` for `x ∈ (0, 1]`.
* `Papers.arxiv_2507_16554.tail_cos_const_one_bound`,
  `Papers.arxiv_2507_16554.tail_sin_const_one_bound`: `∑_{m ∈ [2, N)} ‖c_m(x) / x‖ ≤ (16 / 5) x⁴`
  for `x ∈ (0, 1 / 2]`.

## Source correspondence

* `TransmissionEigenvalueProblemWithNsbf_arxiv.tex`
  (`arXiv:2507.16554v1`): quantitative `q(x) ≡ 1` estimates supporting the
  `README.md#formalization-notes`
  counterexamples for Remark `recursive` (lines 180–188) and Equation `Eqsn` (line 203).
-/

open Complex Filter MeasureTheory Set

namespace Papers.arxiv_2507_16554

public section

private lemma goursatPicard_const_one (n : ℕ) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (huv : u + v ≤ 1) :
    SingularSturmLiouville.goursatPicard (Set.indicator (Ioc (0 : ℝ) 1) (fun _ ↦ (1 : ℂ))) n
        (u, v) =
      ((1 / 2 * u ^ (n + 1) * v ^ n / ((n + 1).factorial * n.factorial : ℝ) : ℝ) : ℂ) := by
  induction n generalizing u v with
  | zero =>
    rw [SingularSturmLiouville.goursatPicard_zero]
    have hcongr : ∫ s in (0 : ℝ)..u,
        Set.indicator (Ioc (0 : ℝ) 1) (fun _ ↦ (1 : ℂ)) s = (u : ℂ) := by
      have h1 : ∫ s in (0 : ℝ)..u,
          Set.indicator (Ioc (0 : ℝ) 1) (fun _ ↦ (1 : ℂ)) s = ∫ _ in (0 : ℝ)..u, (1 : ℂ) := by
        refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun s hs ↦ ?_)
        rw [uIoc_of_le hu] at hs
        have hmem : s ∈ Ioc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans (by linarith)⟩
        simp [hmem]
      rw [h1, intervalIntegral.integral_const, Complex.real_smul, sub_zero, mul_one]
    rw [hcongr]
    simp only [Nat.zero_add, pow_one, pow_zero, mul_one, Nat.factorial_one, Nat.factorial_zero,
      Nat.cast_one, div_one]
    push_cast; ring
  | succ n ih =>
    rw [SingularSturmLiouville.goursatPicard_succ]
    have hinner : ∀ α ∈ Ioc (0 : ℝ) u,
        (∫ β in (0 : ℝ)..v, Set.indicator (Ioc (0 : ℝ) 1) (fun _ ↦ (1 : ℂ)) (α + β) *
            SingularSturmLiouville.goursatPicard
              (Set.indicator (Ioc (0 : ℝ) 1) (fun _ ↦ (1 : ℂ))) n (α, β)) =
          ((1 / 2 * α ^ (n + 1) / ((n + 1).factorial * n.factorial : ℝ) : ℝ) : ℂ) *
            ((v ^ (n + 1) / (n + 1 : ℝ) : ℝ) : ℂ) := by
      intro α hα
      have hα_nn : 0 ≤ α := hα.1.le
      have hcongr : (∫ β in (0 : ℝ)..v,
            Set.indicator (Ioc (0 : ℝ) 1) (fun _ ↦ (1 : ℂ)) (α + β) *
              SingularSturmLiouville.goursatPicard
                (Set.indicator (Ioc (0 : ℝ) 1) (fun _ ↦ (1 : ℂ))) n (α, β)) =
          ((1 / 2 * α ^ (n + 1) / ((n + 1).factorial * n.factorial : ℝ) : ℝ) : ℂ) *
            ((∫ β in (0 : ℝ)..v, β ^ n : ℝ) : ℂ) := by
        rw [← intervalIntegral.integral_ofReal, ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun β hβ ↦ ?_)
        rw [uIoc_of_le hv] at hβ
        have hmem : α + β ∈ Ioc (0 : ℝ) 1 := ⟨add_pos hα.1 hβ.1, by linarith [hα.2, hβ.2]⟩
        rw [Set.indicator_of_mem hmem, one_mul, ih hα_nn hβ.1.le (by linarith [hα.2, hβ.2])]
        push_cast; ring
      rw [hcongr, integral_pow, zero_pow (Nat.succ_ne_zero n), sub_zero]
    have houter : (∫ α in (0 : ℝ)..u,
          ∫ β in (0 : ℝ)..v, Set.indicator (Ioc (0 : ℝ) 1) (fun _ ↦ (1 : ℂ)) (α + β) *
            SingularSturmLiouville.goursatPicard
              (Set.indicator (Ioc (0 : ℝ) 1) (fun _ ↦ (1 : ℂ))) n (α, β)) =
        ((1 / 2 / ((n + 1).factorial * n.factorial : ℝ) * (v ^ (n + 1) / (n + 1 : ℝ)) : ℝ) : ℂ) *
          ((∫ α in (0 : ℝ)..u, α ^ (n + 1) : ℝ) : ℂ) := by
      rw [← intervalIntegral.integral_ofReal, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun α hα ↦ ?_)
      rw [uIoc_of_le hu] at hα
      rw [hinner α hα]
      push_cast; ring
    rw [houter, integral_pow, zero_pow (Nat.succ_ne_zero (n + 1)), sub_zero, ← Complex.ofReal_mul]
    refine congrArg Complex.ofReal ?_
    have hf1 : ((n + 1 + 1).factorial : ℝ) = ((n + 1 + 1 : ℕ) : ℝ) * ((n + 1).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_succ (n + 1)
    have hf2 : ((n + 1).factorial : ℝ) = ((n + 1 : ℕ) : ℝ) * (n.factorial : ℝ) := by
      exact_mod_cast Nat.factorial_succ n
    have hfac_ne1 : ((n + 1).factorial * n.factorial : ℝ) ≠ 0 := by positivity
    have hn1_ne : (n + 1 : ℝ) ≠ 0 := by positivity
    have hn2_ne : (n + 1 + 1 : ℝ) ≠ 0 := by positivity
    rw [hf1, hf2]
    field_simp [hfac_ne1, hn1_ne, hn2_ne]
    push_cast
    ring

private noncomputable def kernelCoef (x : ℝ) (n : ℕ) : ℝ :=
  x ^ (2 * n + 1) / (2 * ((n + 1).factorial * n.factorial : ℝ))

private noncomputable def kernelTerm (x : ℝ) (n : ℕ) (s : ℝ) : ℝ :=
  kernelCoef x n * (((1 + s) / 2) ^ (n + 1) * ((1 - s) / 2) ^ n)

private lemma continuous_kernelTerm (x : ℝ) (n : ℕ) : Continuous (kernelTerm x n) := by
  unfold kernelTerm
  fun_prop

private lemma factorial_shift_two_ge (j : ℕ) :
    (12 : ℝ) * 4 ^ j ≤ (((j + 2 + 1).factorial * (j + 2).factorial : ℕ) : ℝ) := by
  induction j with
  | zero => norm_num [Nat.factorial]
  | succ j ih =>
    have hstep : 4 * (12 * 4 ^ j : ℝ) ≤
        4 * (((j + 2 + 1).factorial * (j + 2).factorial : ℕ) : ℝ) := by nlinarith
    have hgrow : 4 * (((j + 2 + 1).factorial * (j + 2).factorial : ℕ) : ℝ) ≤
        (((j + 1 + 2 + 1).factorial * (j + 1 + 2).factorial : ℕ) : ℝ) := by
      have hnat : 4 * ((j + 2 + 1).factorial * (j + 2).factorial) ≤
          (j + 1 + 2 + 1).factorial * (j + 1 + 2).factorial := by
        rw [show j + 1 + 2 + 1 = (j + 3) + 1 by omega,
          show j + 1 + 2 = (j + 2) + 1 by omega,
          Nat.factorial_succ (j + 3), Nat.factorial_succ (j + 2),
          show j + 2 + 1 = j + 3 by omega]
        set F := (j + 2).factorial
        have hmul : 4 * ((j + 3) * F * F) = 4 * (j + 3) * (F * F) := by ring
        have hrhs : (j + 3 + 1) * ((j + 3) * F) * ((j + 3) * F) =
            ((j + 4) * (j + 3)) * (j + 3) * (F * F) := by ring
        have h4 : 4 ≤ (j + 4) * (j + 3) := by nlinarith
        have h13 : 4 * (j + 3) ≤ ((j + 4) * (j + 3)) * (j + 3) := by nlinarith
        rw [hmul, hrhs]
        exact Nat.mul_le_mul_right (F * F) h13
      exact_mod_cast hnat
    calc (12 : ℝ) * 4 ^ (j + 1) = 4 * (12 * 4 ^ j) := by ring
      _ ≤ (((j + 1 + 2 + 1).factorial * (j + 1 + 2).factorial : ℕ) : ℝ) := hstep.trans hgrow

private lemma kernelCoef_shift_two_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (j : ℕ) :
    kernelCoef x (j + 2) ≤ (x ^ 5 / 24) * (1 / 4 : ℝ) ^ j := by
  have hfac := factorial_shift_two_ge j
  have hxp : x ^ (2 * (j + 2) + 1) ≤ x ^ 5 := by
    have hpow : x ^ (2 * j) ≤ 1 := pow_le_one₀ hx0 hx1
    calc x ^ (2 * (j + 2) + 1) = x ^ 5 * x ^ (2 * j) := by ring
      _ ≤ x ^ 5 * 1 := mul_le_mul_of_nonneg_left hpow (pow_nonneg hx0 _)
      _ = x ^ 5 := mul_one _
  calc kernelCoef x (j + 2)
      = x ^ (2 * (j + 2) + 1) / (2 * ((j + 2 + 1).factorial * (j + 2).factorial : ℝ)) := rfl
    _ ≤ x ^ 5 / (2 * ((j + 2 + 1).factorial * (j + 2).factorial : ℝ)) :=
        div_le_div_of_nonneg_right hxp (by positivity)
    _ ≤ x ^ 5 / (2 * (12 * 4 ^ j)) :=
        div_le_div_of_nonneg_left (pow_nonneg hx0 _) (by positivity)
          (by exact_mod_cast mul_le_mul_of_nonneg_left hfac zero_le_two)
    _ = (x ^ 5 / 24) * (1 / 4 : ℝ) ^ j := by
        rw [one_div, inv_pow]
        ring

private lemma abs_kernelTerm_le {x : ℝ} (hx0 : 0 ≤ x) (n : ℕ) {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) :
    |kernelTerm x n s| ≤ kernelCoef x n := by
  have hu0 : 0 ≤ (1 + s) / 2 := by linarith [hs.1]
  have hu1 : (1 + s) / 2 ≤ 1 := by linarith [hs.2]
  have hv0 : 0 ≤ (1 - s) / 2 := by linarith [hs.2]
  have hv1 : (1 - s) / 2 ≤ 1 := by linarith [hs.1]
  have hprod0 : 0 ≤ ((1 + s) / 2) ^ (n + 1) * ((1 - s) / 2) ^ n :=
    mul_nonneg (pow_nonneg hu0 _) (pow_nonneg hv0 _)
  have hprod1 : ((1 + s) / 2) ^ (n + 1) * ((1 - s) / 2) ^ n ≤ 1 := by
    calc ((1 + s) / 2) ^ (n + 1) * ((1 - s) / 2) ^ n
        ≤ 1 * 1 := mul_le_mul (pow_le_one₀ hu0 hu1) (pow_le_one₀ hv0 hv1)
          (pow_nonneg hv0 _) zero_le_one
      _ = 1 := mul_one 1
  have hcoef : 0 ≤ kernelCoef x n := by unfold kernelCoef; positivity
  rw [kernelTerm, abs_of_nonneg (mul_nonneg hcoef hprod0)]
  exact mul_le_of_le_one_right hcoef hprod1

private lemma abs_kernelTerm_shift_two_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (j : ℕ) {s : ℝ}
    (hs : s ∈ Icc (-1 : ℝ) 1) :
    |kernelTerm x (j + 2) s| ≤ (x ^ 5 / 24) * (1 / 4 : ℝ) ^ j :=
  (abs_kernelTerm_le hx0 (j + 2) hs).trans (kernelCoef_shift_two_le hx0 hx1 j)

private lemma summable_kernelTerm {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) {s : ℝ}
    (hs : s ∈ Icc (-1 : ℝ) 1) : Summable (fun n : ℕ ↦ kernelTerm x n s) := by
  have hshift : Summable (fun j : ℕ ↦ (x ^ 5 / 24) * (1 / 4 : ℝ) ^ j) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  rw [← summable_nat_add_iff 2]
  refine Summable.of_norm_bounded (f := fun j ↦ kernelTerm x (j + 2) s) hshift fun j ↦ ?_
  rw [Real.norm_eq_abs]
  exact abs_kernelTerm_shift_two_le hx0 hx1 j hs

private lemma transmutationKernel_const_one_eq_tsum {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) :
    SingularSturmLiouville.transmutationKernel 1 (fun _ ↦ (1 : ℂ)) x (x * s) =
      ((∑' n : ℕ, kernelTerm x n s : ℝ) : ℂ) := by
  have hu : 0 ≤ (x + x * s) / 2 := by nlinarith [hx.1, hs.1]
  have hv : 0 ≤ (x - x * s) / 2 := by nlinarith [hx.1, hs.2]
  have huv : (x + x * s) / 2 + (x - x * s) / 2 ≤ 1 := by linarith [hx.2]
  rw [SingularSturmLiouville.transmutationKernel_apply,
    SingularSturmLiouville.transmutationGoursat_apply, Complex.ofReal_tsum]
  refine tsum_congr fun n ↦ ?_
  rw [goursatPicard_const_one n hu hv huv]
  congr 1
  rw [kernelTerm, kernelCoef, show (x + x * s) / 2 = x * ((1 + s) / 2) by ring,
    show (x - x * s) / 2 = x * ((1 - s) / 2) by ring, mul_pow, mul_pow]
  ring

private lemma kernelTerm_zero_eq (x s : ℝ) :
    kernelTerm x 0 s =
      (x / 4) * ((Polynomial.legendre 0).eval s + (Polynomial.legendre 1).eval s) := by
  simp only [kernelTerm, kernelCoef, Nat.zero_add, mul_zero, pow_one, pow_zero, mul_one,
    Nat.factorial_one, Nat.factorial_zero, Nat.cast_one, Polynomial.legendre_zero,
    Polynomial.legendre_one, Polynomial.eval_one, Polynomial.eval_X]
  ring

private lemma kernelTerm_one_eq (x s : ℝ) :
    kernelTerm x 1 s =
      (x ^ 3 / 32) * (2 / 3 * (Polynomial.legendre 0).eval s +
        2 / 5 * (Polynomial.legendre 1).eval s -
        2 / 3 * (Polynomial.legendre 2).eval s -
        2 / 5 * (Polynomial.legendre 3).eval s) := by
  rw [kernelTerm, kernelCoef, show 2 * (1 : ℕ) + 1 = 3 by norm_num,
    show (1 : ℕ) + 1 = 2 by norm_num,
    Polynomial.legendre_zero, Polynomial.legendre_one, Polynomial.legendre_two]
  simp only [Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, legendre_three_eval]
  norm_num [Nat.factorial]
  ring

private lemma integral_kernelTerm_zero_mul_legendre {k : ℕ} (hk : 2 ≤ k) (x : ℝ) :
    ∫ s in (-1 : ℝ)..1, kernelTerm x 0 s * (Polynomial.legendre k).eval s = 0 := by
  have heq : (fun s ↦ kernelTerm x 0 s * (Polynomial.legendre k).eval s) = fun s ↦
      (x / 4) * ((Polynomial.legendre 0).eval s * (Polynomial.legendre k).eval s +
        (Polynomial.legendre 1).eval s * (Polynomial.legendre k).eval s) := by
    ext s; rw [kernelTerm_zero_eq]; ring
  have hc : ∀ m : ℕ, IntervalIntegrable
      (fun s ↦ (Polynomial.legendre m).eval s * (Polynomial.legendre k).eval s) volume (-1) 1 :=
    fun m ↦ ((Polynomial.legendre m).differentiable.continuous.mul
      (Polynomial.legendre k).differentiable.continuous).intervalIntegrable (-1) 1
  rw [heq, intervalIntegral.integral_const_mul, intervalIntegral.integral_add (hc 0) (hc 1),
    Polynomial.integral_legendre_mul_legendre, Polynomial.integral_legendre_mul_legendre]
  split_ifs <;> first | omega | ring

private lemma integral_kernelTerm_one_mul_legendre {k : ℕ} (hk : 2 ≤ k) (x : ℝ) :
    ∫ s in (-1 : ℝ)..1, kernelTerm x 1 s * (Polynomial.legendre k).eval s =
      if k = 2 then -(x ^ 3 / 120) else if k = 3 then -(x ^ 3 / 280) else 0 := by
  have heq : (fun s ↦ kernelTerm x 1 s * (Polynomial.legendre k).eval s) = fun s ↦
      (x ^ 3 / 32) * (((2 / 3 : ℝ) * ((Polynomial.legendre 0).eval s *
          (Polynomial.legendre k).eval s) +
        (2 / 5 : ℝ) * ((Polynomial.legendre 1).eval s * (Polynomial.legendre k).eval s)) -
        ((2 / 3 : ℝ) * ((Polynomial.legendre 2).eval s * (Polynomial.legendre k).eval s) +
        (2 / 5 : ℝ) * ((Polynomial.legendre 3).eval s * (Polynomial.legendre k).eval s))) := by
    ext s; rw [kernelTerm_one_eq]; ring
  have hc : ∀ m : ℕ, IntervalIntegrable
      (fun s ↦ (Polynomial.legendre m).eval s * (Polynomial.legendre k).eval s) volume (-1) 1 :=
    fun m ↦ ((Polynomial.legendre m).differentiable.continuous.mul
      (Polynomial.legendre k).differentiable.continuous).intervalIntegrable (-1) 1
  rw [heq, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub
      (((hc 0).const_mul (2 / 3 : ℝ)).add ((hc 1).const_mul (2 / 5 : ℝ)))
      (((hc 2).const_mul (2 / 3 : ℝ)).add ((hc 3).const_mul (2 / 5 : ℝ))),
    intervalIntegral.integral_add ((hc 0).const_mul _) ((hc 1).const_mul _),
    intervalIntegral.integral_add ((hc 2).const_mul _) ((hc 3).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    Polynomial.integral_legendre_mul_legendre, Polynomial.integral_legendre_mul_legendre,
    Polynomial.integral_legendre_mul_legendre, Polynomial.integral_legendre_mul_legendre]
  split_ifs <;> first | omega | ring

private lemma integral_transmutationKernel_const_one_split {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    {k : ℕ} (hk : 2 ≤ k) :
    ∫ s in (-1 : ℝ)..1,
        (SingularSturmLiouville.transmutationKernel 1 (fun _ ↦ (1 : ℂ)) x (x * s)).re *
          (Polynomial.legendre k).eval s =
      (∫ s in (-1 : ℝ)..1, kernelTerm x 1 s * (Polynomial.legendre k).eval s) +
        ∫ s in (-1 : ℝ)..1,
          (∑' j : ℕ, kernelTerm x (j + 2) s) * (Polynomial.legendre k).eval s := by
  have hre : ∀ s ∈ Icc (-1 : ℝ) 1,
      (SingularSturmLiouville.transmutationKernel 1 (fun _ ↦ (1 : ℂ)) x (x * s)).re =
        kernelTerm x 0 s + kernelTerm x 1 s + ∑' j : ℕ, kernelTerm x (j + 2) s := by
    intro s hs
    rw [transmutationKernel_const_one_eq_tsum hx hs, Complex.ofReal_re]
    have hs_sum := summable_kernelTerm hx.1 hx.2 hs
    have hs_sum1 : Summable (fun j : ℕ ↦ kernelTerm x (j + 1) s) :=
      (summable_nat_add_iff 1).mpr hs_sum
    rw [hs_sum.tsum_eq_zero_add, hs_sum1.tsum_eq_zero_add]
    simp only [zero_add, add_assoc]
  have hc_ker : ContinuousOn
      (fun s : ℝ ↦ (SingularSturmLiouville.transmutationKernel 1 (fun _ ↦ (1 : ℂ)) x (x * s)).re)
      (Icc (-1 : ℝ) 1) := by
    have hk_cont := SingularSturmLiouville.continuousOn_transmutationKernel zero_le_one
      (memLp_const (1 : ℂ))
    refine Complex.continuous_re.comp_continuousOn (hk_cont.comp
      (continuous_const.prodMk (by fun_prop : Continuous fun s : ℝ ↦ x * s)).continuousOn ?_)
    intro s hs
    exact ⟨hx, ⟨by nlinarith [hx.1, hs.1], by nlinarith [hx.1, hs.2]⟩⟩
  have hsum_c : ContinuousOn (fun s : ℝ ↦ ∑' j : ℕ, kernelTerm x (j + 2) s) (Icc (-1 : ℝ) 1) := by
    have hcongr : EqOn (fun s : ℝ ↦ ∑' j : ℕ, kernelTerm x (j + 2) s)
        (fun s : ℝ ↦
          (SingularSturmLiouville.transmutationKernel 1 (fun _ ↦ (1 : ℂ)) x (x * s)).re -
            (kernelTerm x 0 s + kernelTerm x 1 s)) (Icc (-1 : ℝ) 1) := fun s hs ↦ by
      dsimp only
      rw [hre s hs]
      ring
    exact (hc_ker.sub ((continuous_kernelTerm x 0).continuousOn.add
      (continuous_kernelTerm x 1).continuousOn)).congr hcongr
  have hleg_c : Continuous fun s : ℝ ↦ (Polynomial.legendre k).eval s :=
    (Polynomial.legendre k).differentiable.continuous
  have hi0 : IntervalIntegrable (fun s ↦ kernelTerm x 0 s * (Polynomial.legendre k).eval s)
      volume (-1) 1 :=
    ((continuous_kernelTerm x 0).mul hleg_c).intervalIntegrable _ _
  have hi1 : IntervalIntegrable (fun s ↦ kernelTerm x 1 s * (Polynomial.legendre k).eval s)
      volume (-1) 1 :=
    ((continuous_kernelTerm x 1).mul hleg_c).intervalIntegrable _ _
  have hir : IntervalIntegrable
      (fun s ↦ (∑' j : ℕ, kernelTerm x (j + 2) s) * (Polynomial.legendre k).eval s)
      volume (-1) 1 :=
    (hsum_c.mul hleg_c.continuousOn).intervalIntegrable_of_Icc (by norm_num)
  have hcongr_int :
      ∫ s in (-1 : ℝ)..1,
        (SingularSturmLiouville.transmutationKernel 1 (fun _ ↦ (1 : ℂ)) x (x * s)).re *
          (Polynomial.legendre k).eval s =
      ∫ s in (-1 : ℝ)..1,
        (kernelTerm x 0 s * (Polynomial.legendre k).eval s +
          kernelTerm x 1 s * (Polynomial.legendre k).eval s +
          (∑' j : ℕ, kernelTerm x (j + 2) s) * (Polynomial.legendre k).eval s) := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hs
    rw [hre s hs]
    ring
  rw [hcongr_int, intervalIntegral.integral_add (hi0.add hi1) hir,
    intervalIntegral.integral_add hi0 hi1, integral_kernelTerm_zero_mul_legendre hk x, zero_add]

private lemma slNsbfCosCoeff_const_one_eq_real {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) (m : ℕ) :
    slNsbfCosCoeff 1 (fun _ ↦ 1) x m =
      (((-1 : ℝ) ^ m * (4 * (m : ℝ) + 1) * x *
        ∫ s in (-1 : ℝ)..1,
          (SingularSturmLiouville.transmutationKernel 1 (fun _ ↦ (1 : ℂ)) x (x * s)).re *
            (Polynomial.legendre (2 * m)).eval s : ℝ) : ℂ) := by
  have hx_icc : x ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self hx
  have hcongr : (∫ s in (-1 : ℝ)..1,
        SingularSturmLiouville.transmutationKernel 1 (fun _ ↦ (1 : ℂ)) x (x * s) *
          (((Polynomial.legendre (2 * m)).eval s : ℝ) : ℂ)) =
      ((∫ s in (-1 : ℝ)..1,
          (SingularSturmLiouville.transmutationKernel 1 (fun _ ↦ (1 : ℂ)) x (x * s)).re *
            (Polynomial.legendre (2 * m)).eval s : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hs
    rw [transmutationKernel_const_one_eq_tsum hx_icc hs, Complex.ofReal_re, ← Complex.ofReal_mul]
  rw [slNsbfCosCoeff_apply, SingularSturmLiouville.nsbfCosCoeff_def,
    SingularSturmLiouville.nsbfMomentEven_def, show (fun t : ℝ ↦ ((1 : ℝ) : ℂ)) = fun _ ↦ 1 by
      ext; simp, hcongr]
  push_cast
  ring

private lemma slNsbfSinCoeff_const_one_eq_real {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) (m : ℕ) :
    slNsbfSinCoeff 1 (fun _ ↦ 1) x m =
      (((-1 : ℝ) ^ m * (4 * (m : ℝ) + 3) * x *
        ∫ s in (-1 : ℝ)..1,
          (SingularSturmLiouville.transmutationKernel 1 (fun _ ↦ (1 : ℂ)) x (x * s)).re *
            (Polynomial.legendre (2 * m + 1)).eval s : ℝ) : ℂ) := by
  have hx_icc : x ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self hx
  have hcongr : (∫ s in (-1 : ℝ)..1,
        SingularSturmLiouville.transmutationKernel 1 (fun _ ↦ (1 : ℂ)) x (x * s) *
          (((Polynomial.legendre (2 * m + 1)).eval s : ℝ) : ℂ)) =
      ((∫ s in (-1 : ℝ)..1,
          (SingularSturmLiouville.transmutationKernel 1 (fun _ ↦ (1 : ℂ)) x (x * s)).re *
            (Polynomial.legendre (2 * m + 1)).eval s : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hs
    rw [transmutationKernel_const_one_eq_tsum hx_icc hs, Complex.ofReal_re, ← Complex.ofReal_mul]
  rw [slNsbfSinCoeff_apply, SingularSturmLiouville.nsbfSinCoeff_def,
    SingularSturmLiouville.nsbfMomentOdd_def, show (fun t : ℝ ↦ ((1 : ℝ) : ℂ)) = fun _ ↦ 1 by
      ext; simp, hcongr]
  push_cast
  ring

private lemma abs_tsum_kernelTerm_shift_two_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) {s : ℝ}
    (hs : s ∈ Icc (-1 : ℝ) 1) :
    |∑' j : ℕ, kernelTerm x (j + 2) s| ≤ x ^ 5 / 18 := by
  have hgeom0 : HasSum (fun j : ℕ ↦ (1 / 4 : ℝ) ^ j) (1 - 1 / 4)⁻¹ :=
    hasSum_geometric_of_lt_one (by norm_num) (by norm_num)
  have hgeom : HasSum (fun j : ℕ ↦ (x ^ 5 / 24) * (1 / 4 : ℝ) ^ j) (x ^ 5 / 18) := by
    convert hgeom0.mul_left (x ^ 5 / 24) using 1
    ring
  rw [← Real.norm_eq_abs]
  exact tsum_of_norm_bounded hgeom fun j ↦ by
    rw [Real.norm_eq_abs]
    exact abs_kernelTerm_shift_two_le hx0 hx1 j hs

private lemma abs_integral_tail_legendre_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (k : ℕ) :
    |∫ s in (-1 : ℝ)..1,
        (∑' j : ℕ, kernelTerm x (j + 2) s) * (Polynomial.legendre k).eval s| ≤ x ^ 5 / 9 := by
  have hbd : ∀ s ∈ Icc (-1 : ℝ) 1,
      ‖(∑' j : ℕ, kernelTerm x (j + 2) s) * (Polynomial.legendre k).eval s‖ ≤ x ^ 5 / 18 := by
    intro s hs
    rw [Real.norm_eq_abs, abs_mul]
    calc |∑' j : ℕ, kernelTerm x (j + 2) s| * |(Polynomial.legendre k).eval s|
        ≤ (x ^ 5 / 18) * 1 := mul_le_mul (abs_tsum_kernelTerm_shift_two_le hx0 hx1 hs)
          (Polynomial.abs_legendre_eval_le_one k hs) (abs_nonneg _) (by positivity)
      _ = x ^ 5 / 18 := mul_one _
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const (a := (-1 : ℝ)) (b := 1)
    (C := x ^ 5 / 18) fun s hs ↦ by
    rw [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hs
    exact hbd s (Ioc_subset_Icc_self hs)
  rw [Real.norm_eq_abs, show |(1 : ℝ) - -1| = 2 by norm_num] at hi
  linarith

/-- Sharp `m = 1` approximation for the cosine NSBF coefficient at `q(x) ≡ 1`:
`|(g₁(x) / x).re - x³ / 24| ≤ (5 / 9) x⁴` for `x ∈ (0, 1]`. -/
theorem slNsbfCosCoeff_const_one_one_approx {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) :
    |(slNsbfCosCoeff 1 (fun _ ↦ 1) x 1 / (x : ℂ)).re - x ^ 3 / 24| ≤ 5 / 9 * x ^ 4 := by
  have hx0 : 0 ≤ x := hx.1.le
  have hx_icc : x ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self hx
  have hxc : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.1.ne'
  rw [slNsbfCosCoeff_const_one_eq_real hx 1]
  have hdiv : ((((-1 : ℝ) ^ 1 * (4 * ((1 : ℕ) : ℝ) + 1) * x *
        ∫ s in (-1 : ℝ)..1,
          (SingularSturmLiouville.transmutationKernel 1 (fun _ ↦ (1 : ℂ)) x (x * s)).re *
            (Polynomial.legendre (2 * 1)).eval s : ℝ) : ℂ) / (x : ℂ)) =
      ((-5 * ∫ s in (-1 : ℝ)..1,
          (SingularSturmLiouville.transmutationKernel 1 (fun _ ↦ (1 : ℂ)) x (x * s)).re *
            (Polynomial.legendre 2).eval s : ℝ) : ℂ) := by
    push_cast; field_simp [hxc]; ring
  rw [hdiv, Complex.ofReal_re,
    integral_transmutationKernel_const_one_split hx_icc (le_refl 2),
    integral_kernelTerm_one_mul_legendre (le_refl 2) x]
  simp only [↓reduceIte]
  have htail := abs_integral_tail_legendre_le hx0 hx.2 2
  have heq : (-5 * (-(x ^ 3 / 120) + ∫ s in (-1 : ℝ)..1,
        (∑' j : ℕ, kernelTerm x (j + 2) s) * (Polynomial.legendre 2).eval s)) - x ^ 3 / 24 =
      -5 * ∫ s in (-1 : ℝ)..1,
        (∑' j : ℕ, kernelTerm x (j + 2) s) * (Polynomial.legendre 2).eval s := by ring
  rw [heq, abs_mul, show |(-5 : ℝ)| = 5 by norm_num]
  have hx5 : 5 / 9 * x ^ 5 ≤ 5 / 9 * x ^ 4 := by
    have hpow : x ^ 5 ≤ x ^ 4 := by
      calc x ^ 5 = x ^ 4 * x := by ring
        _ ≤ x ^ 4 * 1 := mul_le_mul_of_nonneg_left hx.2 (pow_nonneg hx0 _)
        _ = x ^ 4 := mul_one _
    linarith
  linarith

/-- Sharp `m = 1` approximation for the sine NSBF coefficient at `q(x) ≡ 1`:
`|(s₁(x) / x).re - x³ / 40| ≤ (7 / 9) x⁴` for `x ∈ (0, 1]`. -/
theorem slNsbfSinCoeff_const_one_one_approx {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) :
    |(slNsbfSinCoeff 1 (fun _ ↦ 1) x 1 / (x : ℂ)).re - x ^ 3 / 40| ≤ 7 / 9 * x ^ 4 := by
  have hx0 : 0 ≤ x := hx.1.le
  have hx_icc : x ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self hx
  have hxc : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.1.ne'
  rw [slNsbfSinCoeff_const_one_eq_real hx 1]
  have hdiv : ((((-1 : ℝ) ^ 1 * (4 * ((1 : ℕ) : ℝ) + 3) * x *
        ∫ s in (-1 : ℝ)..1,
          (SingularSturmLiouville.transmutationKernel 1 (fun _ ↦ (1 : ℂ)) x (x * s)).re *
            (Polynomial.legendre (2 * 1 + 1)).eval s : ℝ) : ℂ) / (x : ℂ)) =
      ((-7 * ∫ s in (-1 : ℝ)..1,
          (SingularSturmLiouville.transmutationKernel 1 (fun _ ↦ (1 : ℂ)) x (x * s)).re *
            (Polynomial.legendre 3).eval s : ℝ) : ℂ) := by
    push_cast; field_simp [hxc]; ring
  rw [hdiv, Complex.ofReal_re,
    integral_transmutationKernel_const_one_split hx_icc (by norm_num),
    integral_kernelTerm_one_mul_legendre (by norm_num) x]
  simp only [show (3 : ℕ) ≠ 2 by omega, ↓reduceIte]
  have htail := abs_integral_tail_legendre_le hx0 hx.2 3
  have heq : (-7 * (-(x ^ 3 / 280) + ∫ s in (-1 : ℝ)..1,
        (∑' j : ℕ, kernelTerm x (j + 2) s) * (Polynomial.legendre 3).eval s)) - x ^ 3 / 40 =
      -7 * ∫ s in (-1 : ℝ)..1,
        (∑' j : ℕ, kernelTerm x (j + 2) s) * (Polynomial.legendre 3).eval s := by ring
  rw [heq, abs_mul, show |(-7 : ℝ)| = 7 by norm_num]
  have hx5 : 7 / 9 * x ^ 5 ≤ 7 / 9 * x ^ 4 := by
    have hpow : x ^ 5 ≤ x ^ 4 := by
      calc x ^ 5 = x ^ 4 * x := by ring
        _ ≤ x ^ 4 * 1 := mul_le_mul_of_nonneg_left hx.2 (pow_nonneg hx0 _)
        _ = x ^ 4 := mul_one _
    linarith
  linarith

private lemma two_mul_add_one_cube_le_factorial {n : ℕ} (hn : 2 ≤ n) :
    (2 * n + 1) ^ 3 ≤ 16 * ((n + 1).factorial * n.factorial) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num [Nat.factorial]
  | succ n hn ih =>
    have hfac : (n + 1 + 1).factorial * (n + 1).factorial =
        (n + 2) * (n + 1) * ((n + 1).factorial * n.factorial) := by
      rw [Nat.factorial_succ (n + 1), Nat.factorial_succ n]
      ring
    have h12 : 12 ≤ (n + 2) * (n + 1) := by nlinarith
    have hstep : (2 * (n + 1) + 1) ^ 3 ≤ 12 * (2 * n + 1) ^ 3 := by
      have hn' : 2 ≤ n := hn
      nlinarith
    rw [hfac]
    calc (2 * (n + 1) + 1) ^ 3 ≤ 12 * (2 * n + 1) ^ 3 := hstep
      _ ≤ 12 * (16 * ((n + 1).factorial * n.factorial)) := Nat.mul_le_mul_left 12 ih
      _ ≤ ((n + 2) * (n + 1)) * (16 * ((n + 1).factorial * n.factorial)) :=
          Nat.mul_le_mul_right _ h12
      _ = 16 * ((n + 2) * (n + 1) * ((n + 1).factorial * n.factorial)) := by ring

private lemma legendre_tail_term_bound {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2)
    {k : ℕ} (hk : 4 ≤ k) :
    |(2 * (k : ℝ) + 1) * ∫ s in (-1 : ℝ)..1,
        (∑' j : ℕ, kernelTerm x (j + 2) s) * (Polynomial.legendre k).eval s| ≤
      (32 * x ^ 5) / ((2 * (k : ℝ) - 1) * (2 * (k : ℝ) - 3)) := by
  have hx1' : x ≤ 1 := hx1.trans (by norm_num)
  have hgeom : ∀ N : ℕ, ∑ j ∈ Finset.range N, (1 / 4 : ℝ) ^ j ≤ 4 / 3 := fun N ↦ by
    have hsum_eq := geom_sum_mul_neg (1 / 4 : ℝ) N
    have hnn : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ N := by positivity
    linarith
  have hbd0 : ∀ N : ℕ, ∑ j ∈ Finset.range N, |kernelCoef x (j + 2)| ≤ x ^ 5 / 18 := fun N ↦ by
    calc ∑ j ∈ Finset.range N, |kernelCoef x (j + 2)|
        = ∑ j ∈ Finset.range N, kernelCoef x (j + 2) :=
          Finset.sum_congr rfl fun j _ ↦ abs_of_nonneg (by unfold kernelCoef; positivity)
      _ ≤ ∑ j ∈ Finset.range N, (x ^ 5 / 24) * (1 / 4 : ℝ) ^ j :=
          Finset.sum_le_sum fun j _ ↦ kernelCoef_shift_two_le hx0 hx1' j
      _ = (x ^ 5 / 24) * ∑ j ∈ Finset.range N, (1 / 4 : ℝ) ^ j := (Finset.mul_sum _ _ _).symm
      _ ≤ (x ^ 5 / 24) * (4 / 3) := mul_le_mul_of_nonneg_left (hgeom N) (by positivity)
      _ = x ^ 5 / 18 := by ring
  have hbd3 : ∀ N : ℕ,
      ∑ j ∈ Finset.range N,
        |kernelCoef x (j + 2)| * (((j + 3 : ℕ) : ℝ) + (j + 2 : ℕ)) ^ 3 / 8 ≤ 2 * x ^ 5 := by
    intro N
    have hterm : ∀ j : ℕ,
        |kernelCoef x (j + 2)| * (((j + 3 : ℕ) : ℝ) + (j + 2 : ℕ)) ^ 3 / 8 ≤
          x ^ 5 * (1 / 4 : ℝ) ^ j := fun j ↦ by
      have hkc : 0 ≤ kernelCoef x (j + 2) := by unfold kernelCoef; positivity
      rw [abs_of_nonneg hkc, kernelCoef]
      have hfac : ((2 * (j + 2) + 1 : ℕ) : ℝ) ^ 3 ≤
          16 * (((j + 2 + 1).factorial * (j + 2).factorial : ℕ) : ℝ) := by
        exact_mod_cast two_mul_add_one_cube_le_factorial (by omega : 2 ≤ j + 2)
      have hsum_eq : ((j + 3 : ℕ) : ℝ) + (j + 2 : ℕ) = ((2 * (j + 2) + 1 : ℕ) : ℝ) := by
        push_cast; ring
      have hden : 0 < 16 * (((j + 2 + 1).factorial * (j + 2).factorial : ℕ) : ℝ) := by positivity
      have hxp : x ^ (2 * (j + 2) + 1) ≤ x ^ 5 * (1 / 4 : ℝ) ^ j := by
        have hsq : x ^ 2 ≤ 1 / 4 := by nlinarith
        calc x ^ (2 * (j + 2) + 1) = x ^ 5 * (x ^ 2) ^ j := by ring
          _ ≤ x ^ 5 * (1 / 4 : ℝ) ^ j :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg x) hsq j) (pow_nonneg hx0 _)
      rw [hsum_eq]
      calc (x ^ (2 * (j + 2) + 1) / (2 * ((j + 2 + 1).factorial * (j + 2).factorial : ℝ))) *
            ((2 * (j + 2) + 1 : ℕ) : ℝ) ^ 3 / 8
          = x ^ (2 * (j + 2) + 1) *
            (((2 * (j + 2) + 1 : ℕ) : ℝ) ^ 3 /
              (16 * (((j + 2 + 1).factorial * (j + 2).factorial : ℕ) : ℝ))) := by
              push_cast; ring
        _ ≤ x ^ (2 * (j + 2) + 1) * 1 :=
            mul_le_mul_of_nonneg_left ((div_le_one hden).mpr hfac) (pow_nonneg hx0 _)
        _ = x ^ (2 * (j + 2) + 1) := mul_one _
        _ ≤ x ^ 5 * (1 / 4 : ℝ) ^ j := hxp
    calc ∑ j ∈ Finset.range N,
          |kernelCoef x (j + 2)| * (((j + 3 : ℕ) : ℝ) + (j + 2 : ℕ)) ^ 3 / 8
        ≤ ∑ j ∈ Finset.range N, x ^ 5 * (1 / 4 : ℝ) ^ j :=
          Finset.sum_le_sum fun j _ ↦ hterm j
      _ = x ^ 5 * ∑ j ∈ Finset.range N, (1 / 4 : ℝ) ^ j := (Finset.mul_sum _ _ _).symm
      _ ≤ x ^ 5 * 2 := mul_le_mul_of_nonneg_left (by linarith [hgeom N]) (pow_nonneg hx0 _)
      _ = 2 * x ^ 5 := mul_comm _ _
  have hsum : ∀ s ∈ Icc (-1 : ℝ) 1,
      Summable fun j ↦
        kernelCoef x (j + 2) * (((1 + s) / 2) ^ (j + 3) * ((1 - s) / 2) ^ (j + 2)) :=
    fun s hs ↦ (summable_kernelTerm hx0 hx1' hs).comp_injective fun a b h ↦ by omega
  have hbd3' : ∀ N : ℕ,
      ∑ j ∈ Finset.range N,
          |kernelCoef x (j + 2)| * (((j + 3 : ℕ) : ℝ) + (j + 2 : ℕ)) ^ 3 / 8 =
        ∑ j ∈ Finset.range N,
          |kernelCoef x (j + 2)| * ((((j + 3 : ℕ) : ℝ) + (j + 2 : ℕ)) ^ 3 / 8) :=
    fun N ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hb := three_ibp_bernstein_series_bound (a := fun j ↦ j + 3) (b := fun j ↦ j + 2)
    (c := fun j ↦ kernelCoef x (j + 2)) (by positivity) (by positivity) hsum hbd0
    (fun N ↦ (hbd3' N).symm ▸ hbd3 N) hk
  simpa only [kernelTerm, show (16 : ℝ) * (2 * x ^ 5) = 32 * x ^ 5 by ring] using hb

private lemma abs_tail_moment_const_one_le {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) (1 / 2)) {k : ℕ}
    (hk : 4 ≤ k) :
    |(2 * (k : ℝ) + 1) * ∫ s in (-1 : ℝ)..1,
        (SingularSturmLiouville.transmutationKernel 1 (fun _ ↦ (1 : ℂ)) x (x * s)).re *
          (Polynomial.legendre k).eval s| ≤
      (32 * x ^ 4) * (1 / ((2 * (k : ℝ) - 1) * (2 * (k : ℝ) - 3))) := by
  have hx0 : 0 ≤ x := hx.1.le
  have hx1 : x ≤ 1 := hx.2.trans (by norm_num)
  rw [integral_transmutationKernel_const_one_split ⟨hx0, hx1⟩ (by omega : 2 ≤ k),
    integral_kernelTerm_one_mul_legendre (by omega : 2 ≤ k) x]
  simp only [show k ≠ 2 by omega, show k ≠ 3 by omega, ↓reduceIte, zero_add]
  have hbd := legendre_tail_term_bound hx0 hx.2 hk
  calc |(2 * (k : ℝ) + 1) *
          ∫ s in (-1 : ℝ)..1,
            (∑' j : ℕ, kernelTerm x (j + 2) s) * (Polynomial.legendre k).eval s|
      ≤ (32 * x ^ 5) / ((2 * (k : ℝ) - 1) * (2 * (k : ℝ) - 3)) := hbd
    _ ≤ (32 * x ^ 4) * (1 / ((2 * (k : ℝ) - 1) * (2 * (k : ℝ) - 3))) := by
      have hx5 : x ^ 5 ≤ x ^ 4 := by
        calc x ^ 5 = x ^ 4 * x := by ring
          _ ≤ x ^ 4 * 1 := mul_le_mul_of_nonneg_left hx1 (pow_nonneg hx0 _)
          _ = x ^ 4 := mul_one _
      have hk4' : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hden : 0 < (2 * (k : ℝ) - 1) * (2 * (k : ℝ) - 3) := by nlinarith
      rw [← mul_div_assoc, mul_one]
      exact div_le_div_of_nonneg_right (by linarith) hden.le

/-- Tail norm bound `∑_{m ∈ [2, N)} ‖g_m(x) / x‖ ≤ (16 / 5) x⁴` for `q(x) ≡ 1` and
`x ∈ (0, 1 / 2]`. -/
theorem tail_cos_const_one_bound {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) (1 / 2)) (N : ℕ) :
    ∑ m ∈ Finset.Ico 2 N, ‖slNsbfCosCoeff 1 (fun _ ↦ 1) x m / (x : ℂ)‖ ≤ 16 / 5 * x ^ 4 := by
  have hx0 : 0 ≤ x := hx.1.le
  have hx1 : x ≤ 1 := hx.2.trans (by norm_num)
  have hxc : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.1.ne'
  have hterm : ∀ m ∈ Finset.Ico 2 N,
      ‖slNsbfCosCoeff 1 (fun _ ↦ 1) x m / (x : ℂ)‖ ≤
        (32 * x ^ 4) * (1 / ((2 * ((2 * m : ℕ) : ℝ) - 1) * (2 * ((2 * m : ℕ) : ℝ) - 3))) := by
    intro m hm
    have hm2 : 2 ≤ m := (Finset.mem_Ico.mp hm).1
    have hk4 : 4 ≤ 2 * m := by omega
    rw [slNsbfCosCoeff_const_one_eq_real ⟨hx.1, hx1⟩ m]
    have hdiv : ((((-1 : ℝ) ^ m * (4 * (m : ℝ) + 1) * x *
          ∫ s in (-1 : ℝ)..1,
            (SingularSturmLiouville.transmutationKernel 1 (fun _ ↦ (1 : ℂ)) x (x * s)).re *
              (Polynomial.legendre (2 * m)).eval s : ℝ) : ℂ) / (x : ℂ)) =
        (((-1 : ℝ) ^ m * (4 * (m : ℝ) + 1) *
          ∫ s in (-1 : ℝ)..1,
            (SingularSturmLiouville.transmutationKernel 1 (fun _ ↦ (1 : ℂ)) x (x * s)).re *
              (Polynomial.legendre (2 * m)).eval s : ℝ) : ℂ) := by
      push_cast; field_simp [hxc]
    rw [hdiv, Complex.norm_real, Real.norm_eq_abs,
      show 4 * (m : ℝ) + 1 = 2 * ((2 * m : ℕ) : ℝ) + 1 by push_cast; ring,
      show (-1 : ℝ) ^ m * (2 * ((2 * m : ℕ) : ℝ) + 1) *
          ∫ s in (-1 : ℝ)..1,
            (SingularSturmLiouville.transmutationKernel 1 (fun _ ↦ (1 : ℂ)) x (x * s)).re *
              (Polynomial.legendre (2 * m)).eval s =
        (-1 : ℝ) ^ m * ((2 * ((2 * m : ℕ) : ℝ) + 1) *
          ∫ s in (-1 : ℝ)..1,
            (SingularSturmLiouville.transmutationKernel 1 (fun _ ↦ (1 : ℂ)) x (x * s)).re *
              (Polynomial.legendre (2 * m)).eval s) by ring,
      abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    exact abs_tail_moment_const_one_le hx hk4
  calc ∑ m ∈ Finset.Ico 2 N, ‖slNsbfCosCoeff 1 (fun _ ↦ 1) x m / (x : ℂ)‖
      ≤ ∑ m ∈ Finset.Ico 2 N,
          (32 * x ^ 4) *
            (1 / ((2 * ((2 * m : ℕ) : ℝ) - 1) * (2 * ((2 * m : ℕ) : ℝ) - 3))) :=
        Finset.sum_le_sum hterm
    _ = (32 * x ^ 4) * ∑ m ∈ Finset.Ico 2 N,
          (1 / ((2 * ((2 * m : ℕ) : ℝ) - 1) * (2 * ((2 * m : ℕ) : ℝ) - 3))) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ (32 * x ^ 4) * ∑ k ∈ Finset.Ico 4 (2 * N),
          (1 / ((2 * (k : ℝ) - 1) * (2 * (k : ℝ) - 3))) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hinj : ∀ m ∈ Finset.Ico 2 N, 2 * m ∈ Finset.Ico 4 (2 * N) := fun m hm ↦ by
          rw [Finset.mem_Ico] at hm ⊢; omega
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hinj)
          (fun k hk _ ↦ by
            have hk4 : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hk).1
            have h1 : 0 < 2 * (k : ℝ) - 1 := by linarith
            have h3 : 0 < 2 * (k : ℝ) - 3 := by linarith
            positivity)
          |>.trans_eq' (Finset.sum_image fun a _ b _ h ↦ by omega)
    _ ≤ (32 * x ^ 4) * (1 / 10) :=
        mul_le_mul_of_nonneg_left (sum_telescope_bound (2 * N)) (by positivity)
    _ = 16 / 5 * x ^ 4 := by ring

/-- Tail norm bound `∑_{m ∈ [2, N)} ‖s_m(x) / x‖ ≤ (16 / 5) x⁴` for `q(x) ≡ 1` and
`x ∈ (0, 1 / 2]`. -/
theorem tail_sin_const_one_bound {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) (1 / 2)) (N : ℕ) :
    ∑ m ∈ Finset.Ico 2 N, ‖slNsbfSinCoeff 1 (fun _ ↦ 1) x m / (x : ℂ)‖ ≤ 16 / 5 * x ^ 4 := by
  have hx0 : 0 ≤ x := hx.1.le
  have hx1 : x ≤ 1 := hx.2.trans (by norm_num)
  have hxc : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.1.ne'
  have hterm : ∀ m ∈ Finset.Ico 2 N,
      ‖slNsbfSinCoeff 1 (fun _ ↦ 1) x m / (x : ℂ)‖ ≤
        (32 * x ^ 4) *
          (1 / ((2 * ((2 * m + 1 : ℕ) : ℝ) - 1) * (2 * ((2 * m + 1 : ℕ) : ℝ) - 3))) := by
    intro m hm
    have hm2 : 2 ≤ m := (Finset.mem_Ico.mp hm).1
    have hk4 : 4 ≤ 2 * m + 1 := by omega
    rw [slNsbfSinCoeff_const_one_eq_real ⟨hx.1, hx1⟩ m]
    have hdiv : ((((-1 : ℝ) ^ m * (4 * (m : ℝ) + 3) * x *
          ∫ s in (-1 : ℝ)..1,
            (SingularSturmLiouville.transmutationKernel 1 (fun _ ↦ (1 : ℂ)) x (x * s)).re *
              (Polynomial.legendre (2 * m + 1)).eval s : ℝ) : ℂ) / (x : ℂ)) =
        (((-1 : ℝ) ^ m * (4 * (m : ℝ) + 3) *
          ∫ s in (-1 : ℝ)..1,
            (SingularSturmLiouville.transmutationKernel 1 (fun _ ↦ (1 : ℂ)) x (x * s)).re *
              (Polynomial.legendre (2 * m + 1)).eval s : ℝ) : ℂ) := by
      push_cast; field_simp [hxc]
    rw [hdiv, Complex.norm_real, Real.norm_eq_abs,
      show 4 * (m : ℝ) + 3 = 2 * ((2 * m + 1 : ℕ) : ℝ) + 1 by push_cast; ring,
      show (-1 : ℝ) ^ m * (2 * ((2 * m + 1 : ℕ) : ℝ) + 1) *
          ∫ s in (-1 : ℝ)..1,
            (SingularSturmLiouville.transmutationKernel 1 (fun _ ↦ (1 : ℂ)) x (x * s)).re *
              (Polynomial.legendre (2 * m + 1)).eval s =
        (-1 : ℝ) ^ m * ((2 * ((2 * m + 1 : ℕ) : ℝ) + 1) *
          ∫ s in (-1 : ℝ)..1,
            (SingularSturmLiouville.transmutationKernel 1 (fun _ ↦ (1 : ℂ)) x (x * s)).re *
              (Polynomial.legendre (2 * m + 1)).eval s) by ring,
      abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    exact abs_tail_moment_const_one_le hx hk4
  calc ∑ m ∈ Finset.Ico 2 N, ‖slNsbfSinCoeff 1 (fun _ ↦ 1) x m / (x : ℂ)‖
      ≤ ∑ m ∈ Finset.Ico 2 N,
          (32 * x ^ 4) *
            (1 / ((2 * ((2 * m + 1 : ℕ) : ℝ) - 1) * (2 * ((2 * m + 1 : ℕ) : ℝ) - 3))) :=
        Finset.sum_le_sum hterm
    _ = (32 * x ^ 4) * ∑ m ∈ Finset.Ico 2 N,
          (1 / ((2 * ((2 * m + 1 : ℕ) : ℝ) - 1) * (2 * ((2 * m + 1 : ℕ) : ℝ) - 3))) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ (32 * x ^ 4) * ∑ k ∈ Finset.Ico 4 (2 * N + 1),
          (1 / ((2 * (k : ℝ) - 1) * (2 * (k : ℝ) - 3))) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hinj : ∀ m ∈ Finset.Ico 2 N, 2 * m + 1 ∈ Finset.Ico 4 (2 * N + 1) := fun m hm ↦ by
          rw [Finset.mem_Ico] at hm ⊢; omega
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hinj)
          (fun k hk _ ↦ by
            have hk4 : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hk).1
            have h1 : 0 < 2 * (k : ℝ) - 1 := by linarith
            have h3 : 0 < 2 * (k : ℝ) - 3 := by linarith
            positivity)
          |>.trans_eq' (Finset.sum_image fun a _ b _ h ↦ by omega)
    _ ≤ (32 * x ^ 4) * (1 / 10) :=
        mul_le_mul_of_nonneg_left (sum_telescope_bound (2 * N + 1)) (by positivity)
    _ = 16 / 5 * x ^ 4 := by ring

end

end Papers.arxiv_2507_16554
