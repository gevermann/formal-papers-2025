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

public import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.Legendre
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.Approximation.LegendreProjection
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Three-Step Legendre Integration-by-Parts and Bernstein Tail Bounds

This module provides explicit Legendre evaluation and three-step integration-by-parts tail
estimates used to verify explicit lower bounds on Fourier–Legendre coefficients in Section 2
counterexamples to `arXiv:2507.16554v1`.

## Main declarations

* `Papers.arxiv_2507_16554.legendre_three_eval`: closed-form formula
  `P₃(s) = (5 s³ - 3 s) / 2`.
* `Papers.arxiv_2507_16554.ibp_legendre`,
  `Papers.arxiv_2507_16554.three_ibp_legendre_bound`: single-step and three-step Legendre
  integration-by-parts bounds for `C³` integrands.
* `Papers.arxiv_2507_16554.three_ibp_bernstein_series_bound`: uniform dominated-convergence
  Legendre tail estimate for convergent series in Bernstein basis polynomials
  `((1 + s) / 2)^a * ((1 - s) / 2)^b`.
* `Papers.arxiv_2507_16554.sum_telescope_bound`,
  `Papers.arxiv_2507_16554.diff_signed_odd_bound`: telescoping tail estimate and signed versus
  unsigned partial-sum discrepancy bound.

## Source correspondence

* `TransmissionEigenvalueProblemWithNsbf_arxiv.tex`
  (`arXiv:2507.16554v1`): analytical estimates supporting the `README.md#formalization-notes`
  counterexamples for
  Equation `Eqsn` (line 203).
-/

open Filter MeasureTheory Set
open scoped Polynomial

namespace Papers.arxiv_2507_16554

public section

/-- Closed-form expression `P₃(s) = (5 s³ - 3 s) / 2` for the degree-3 Legendre polynomial. -/
theorem legendre_three_eval (s : ℝ) :
    (Polynomial.legendre 3).eval s = (5 * s ^ 3 - 3 * s) / 2 := by
  let P : ℝ → ℝ := fun t ↦ (Polynomial.legendre 3).eval t - (5 * t ^ 3 - 3 * t) / 2
  have hP_d : ∀ t : ℝ, HasDerivAt P 0 t := fun t ↦ by
    have d1 : HasDerivAt (fun u : ℝ ↦ (Polynomial.legendre 3).eval u)
        ((Polynomial.derivative (Polynomial.legendre 3)).eval t) t :=
      (Polynomial.legendre 3).hasDerivAt t
    have d2 : HasDerivAt (fun u : ℝ ↦ (5 * u ^ 3 - 3 * u) / 2)
        ((15 * t ^ 2 - 3) / 2) t := by
      have hd := (((hasDerivAt_id' t).fun_pow 3).const_mul 5).fun_sub
        ((hasDerivAt_id' t).const_mul 3) |>.div_const 2
      refine hd.congr_deriv ?_
      ring
    have hdiff := Polynomial.derivative_legendre_succ_two_sub 1
    rw [Polynomial.legendre_two] at hdiff
    have hev := congrArg (Polynomial.eval t) hdiff
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.legendre_one, Polynomial.derivative_X, Polynomial.eval_one,
      Polynomial.eval_pow, Polynomial.eval_X] at hev
    refine (d1.fun_sub d2).congr_deriv ?_
    push_cast at hev
    linarith
  have hconst := is_const_of_deriv_eq_zero (fun t ↦ (hP_d t).differentiableAt)
    (fun t ↦ (hP_d t).deriv) s 1
  have hP1 : P 1 = 0 := by
    dsimp only [P]
    rw [Polynomial.legendre_eval_one]
    norm_num
  rw [hP1] at hconst
  dsimp only [P] at hconst
  linarith

/-- Single-step integration by parts against `Polynomial.legendre (k + 1)` using
`P_{k+2}' - P_k' = (2 k + 3) P_{k+1}` and endpoint vanishing at `s = ±1`. -/
theorem ibp_legendre {g g' : ℝ → ℝ}
    (hg : ∀ s : ℝ, HasDerivAt g (g' s) s) (hg'_c : Continuous g') (k : ℕ) :
    (2 * (k : ℝ) + 3) * ∫ s in (-1 : ℝ)..1, g s * (Polynomial.legendre (k + 1)).eval s =
      -∫ s in (-1 : ℝ)..1,
        g' s * ((Polynomial.legendre (k + 2)).eval s - (Polynomial.legendre k).eval s) := by
  let F : ℝ[X] := Polynomial.legendre (k + 2) - Polynomial.legendre k
  let D : ℝ[X] :=
    Polynomial.derivative (Polynomial.legendre (k + 2)) -
      Polynomial.derivative (Polynomial.legendre k)
  have hdiff : D = Polynomial.C (2 * (k : ℝ) + 3) * Polynomial.legendre (k + 1) :=
    Polynomial.derivative_legendre_succ_two_sub k
  have hF1 : F.eval 1 = 0 := by
    simp only [F, Polynomial.eval_sub, Polynomial.legendre_eval_one, sub_self]
  have hFm1 : F.eval (-1) = 0 := by
    simp only [F, Polynomial.eval_sub, Polynomial.legendre_eval_neg_one, pow_add, pow_two,
      neg_one_mul, neg_neg, mul_one, sub_self]
  have h1 : IntervalIntegrable (fun s ↦ g' s * F.eval s) volume (-1) 1 :=
    (hg'_c.mul F.differentiable.continuous).intervalIntegrable (-1) 1
  have h2 : IntervalIntegrable (fun s ↦ g s * D.eval s) volume (-1) 1 :=
    ((continuous_iff_continuousAt.mpr fun s ↦ (hg s).continuousAt).mul
      D.differentiable.continuous).intervalIntegrable (-1) 1
  have hibp := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (-1 : ℝ)) (b := 1)
    (f := fun s ↦ g s * F.eval s)
    (f' := fun s ↦ g' s * F.eval s + g s * D.eval s)
    (fun s _ ↦ by
      have hFd : HasDerivAt (fun t ↦ F.eval t) (D.eval s) s :=
        (F.hasDerivAt s).congr_deriv (by simp [F, D])
      exact (hg s).fun_mul hFd)
    (h1.add h2)
  rw [intervalIntegral.integral_add h1 h2, hF1, hFm1, mul_zero, mul_zero, sub_zero] at hibp
  have hD_int : ∫ s in (-1 : ℝ)..1, g s * D.eval s =
      (2 * (k : ℝ) + 3) * ∫ s in (-1 : ℝ)..1, g s * (Polynomial.legendre (k + 1)).eval s := by
    rw [hdiff, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    simp only [Polynomial.eval_mul, Polynomial.eval_C]
    ring
  rw [hD_int] at hibp
  have hF_eq : ∫ s in (-1 : ℝ)..1, g' s * F.eval s =
      ∫ s in (-1 : ℝ)..1,
        g' s * ((Polynomial.legendre (k + 2)).eval s - (Polynomial.legendre k).eval s) := by
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    simp [F]
  rw [hF_eq] at hibp
  linarith

/-- Three-step Legendre integration-by-parts bound for a `C³` integrand `g` with `|g'''| ≤ M` on
`[-1, 1]` and `k ≥ 4`: `|(2 k + 1) ∫_{-1}^1 g(s) P_k(s) ds| ≤ 16 M / ((2 k - 1)(2 k - 3))`. -/
theorem three_ibp_legendre_bound {g g' g'' g''' : ℝ → ℝ}
    (hg : ∀ s : ℝ, HasDerivAt g (g' s) s) (hg' : ∀ s : ℝ, HasDerivAt g' (g'' s) s)
    (hg'' : ∀ s : ℝ, HasDerivAt g'' (g''' s) s) (hg'''_c : Continuous g''')
    {M : ℝ} (hM : 0 ≤ M) (hbd : ∀ s ∈ Icc (-1 : ℝ) 1, |g''' s| ≤ M) {k : ℕ} (hk : 4 ≤ k) :
    |(2 * (k : ℝ) + 1) * ∫ s in (-1 : ℝ)..1, g s * (Polynomial.legendre k).eval s| ≤
      16 * M / ((2 * (k : ℝ) - 1) * (2 * (k : ℝ) - 3)) := by
  have hg'_c : Continuous g' := continuous_iff_continuousAt.mpr fun s ↦ (hg' s).continuousAt
  have hg''_c : Continuous g'' := continuous_iff_continuousAt.mpr fun s ↦ (hg'' s).continuousAt
  let I1 : ℕ → ℝ := fun j ↦ ∫ s in (-1 : ℝ)..1, g' s * (Polynomial.legendre j).eval s
  let I2 : ℕ → ℝ := fun r ↦ ∫ s in (-1 : ℝ)..1, g'' s * (Polynomial.legendre r).eval s
  let I3 : ℕ → ℝ := fun u ↦ ∫ s in (-1 : ℝ)..1, g''' s * (Polynomial.legendre u).eval s
  have hI3_bd : ∀ u : ℕ, |I3 u| ≤ 2 * M := fun u ↦ by
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := (-1 : ℝ)) (b := 1)
      (C := M) fun s hs ↦ by
        rw [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hs
        have hsm := Ioc_subset_Icc_self hs
        rw [Real.norm_eq_abs, abs_mul]
        exact (mul_le_mul (hbd s hsm) (Polynomial.abs_legendre_eval_le_one u hsm)
          (abs_nonneg _) hM).trans_eq (mul_one M)
    rw [Real.norm_eq_abs, show |(1 : ℝ) - -1| = 2 by norm_num] at hnorm
    dsimp only [I3]
    linarith
  have hI2_eq : ∀ r : ℕ, 1 ≤ r →
      |I2 r| ≤ 4 * M / (2 * (r : ℝ) + 1) := fun r hr ↦ by
    obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
    have hibp := ibp_legendre hg'' hg'''_c r'
    have hsub : ∫ s in (-1 : ℝ)..1,
          g''' s * ((Polynomial.legendre (r' + 2)).eval s - (Polynomial.legendre r').eval s) =
        I3 (r' + 2) - I3 r' := by
      have ha : IntervalIntegrable (fun s ↦ g''' s * (Polynomial.legendre (r' + 2)).eval s)
          volume (-1) 1 :=
        (hg'''_c.mul (Polynomial.legendre (r' + 2)).differentiable.continuous).intervalIntegrable
          (-1) 1
      have hb : IntervalIntegrable (fun s ↦ g''' s * (Polynomial.legendre r').eval s)
          volume (-1) 1 :=
        (hg'''_c.mul (Polynomial.legendre r').differentiable.continuous).intervalIntegrable (-1) 1
      rw [← intervalIntegral.integral_sub ha hb]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      ring
    rw [hsub] at hibp
    have hrpos : 0 < 2 * ((r' + 1 : ℕ) : ℝ) + 1 := by positivity
    have hibp' : (2 * ((r' + 1 : ℕ) : ℝ) + 1) * I2 (r' + 1) = -(I3 (r' + 2) - I3 r') := by
      push_cast at hibp ⊢
      linarith
    have hmul_bd : (2 * ((r' + 1 : ℕ) : ℝ) + 1) * |I2 (r' + 1)| ≤ 4 * M := by
      rw [← abs_of_pos hrpos, ← abs_mul, hibp', abs_neg]
      exact (abs_sub _ _).trans (by linarith [hI3_bd (r' + 2), hI3_bd r'])
    exact (le_div_iff₀' hrpos).mpr hmul_bd
  have hI1_eq : ∀ j : ℕ, 2 ≤ j →
      |I1 j| ≤ 8 * M / ((2 * (j : ℝ) + 1) * (2 * (j : ℝ) - 1)) := fun j hj ↦ by
    obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    have hibp := ibp_legendre hg' hg''_c j'
    have hsub : ∫ s in (-1 : ℝ)..1,
          g'' s * ((Polynomial.legendre (j' + 2)).eval s - (Polynomial.legendre j').eval s) =
        I2 (j' + 2) - I2 j' := by
      have ha : IntervalIntegrable (fun s ↦ g'' s * (Polynomial.legendre (j' + 2)).eval s)
          volume (-1) 1 :=
        (hg''_c.mul (Polynomial.legendre (j' + 2)).differentiable.continuous).intervalIntegrable
          (-1) 1
      have hb : IntervalIntegrable (fun s ↦ g'' s * (Polynomial.legendre j').eval s)
          volume (-1) 1 :=
        (hg''_c.mul (Polynomial.legendre j').differentiable.continuous).intervalIntegrable (-1) 1
      rw [← intervalIntegral.integral_sub ha hb]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      ring
    rw [hsub] at hibp
    have hjpos : 0 < 2 * ((j' + 1 : ℕ) : ℝ) + 1 := by positivity
    have hibp' : (2 * ((j' + 1 : ℕ) : ℝ) + 1) * I1 (j' + 1) = -(I2 (j' + 2) - I2 j') := by
      push_cast at hibp ⊢
      linarith
    have hb1 := hI2_eq (j' + 2) (by omega)
    have hb2 := hI2_eq j' (by omega)
    have hden1 : 2 * ((j' + 1 : ℕ) : ℝ) - 1 ≤ 2 * ((j' + 2 : ℕ) : ℝ) + 1 := by
      push_cast; linarith
    have hden2 : 2 * ((j' + 1 : ℕ) : ℝ) - 1 ≤ 2 * (j' : ℝ) + 1 := by
      push_cast; linarith
    have hpos_m1 : 0 < 2 * ((j' + 1 : ℕ) : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (j' + 1 : ℕ) := by exact_mod_cast hj
      linarith
    have hb1' : |I2 (j' + 2)| ≤ 4 * M / (2 * ((j' + 1 : ℕ) : ℝ) - 1) :=
      hb1.trans (div_le_div_of_nonneg_left (by positivity) hpos_m1 hden1)
    have hb2' : |I2 j'| ≤ 4 * M / (2 * ((j' + 1 : ℕ) : ℝ) - 1) :=
      hb2.trans (div_le_div_of_nonneg_left (by positivity) hpos_m1 hden2)
    have hmul_bd : (2 * ((j' + 1 : ℕ) : ℝ) + 1) * |I1 (j' + 1)| ≤
        8 * M / (2 * ((j' + 1 : ℕ) : ℝ) - 1) := by
      rw [← abs_of_pos hjpos, ← abs_mul, hibp', abs_neg]
      calc |I2 (j' + 2) - I2 j'| ≤ |I2 (j' + 2)| + |I2 j'| := abs_sub _ _
        _ ≤ 4 * M / (2 * ((j' + 1 : ℕ) : ℝ) - 1) +
            4 * M / (2 * ((j' + 1 : ℕ) : ℝ) - 1) := add_le_add hb1' hb2'
        _ = 8 * M / (2 * ((j' + 1 : ℕ) : ℝ) - 1) := by ring
    rw [le_div_iff₀ (mul_pos hjpos hpos_m1)]
    rw [le_div_iff₀ hpos_m1] at hmul_bd
    linarith
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hibp := ibp_legendre hg hg'_c k'
  have hsub : ∫ s in (-1 : ℝ)..1,
        g' s * ((Polynomial.legendre (k' + 2)).eval s - (Polynomial.legendre k').eval s) =
      I1 (k' + 2) - I1 k' := by
    have ha : IntervalIntegrable (fun s ↦ g' s * (Polynomial.legendre (k' + 2)).eval s)
        volume (-1) 1 :=
      (hg'_c.mul (Polynomial.legendre (k' + 2)).differentiable.continuous).intervalIntegrable (-1) 1
    have hb : IntervalIntegrable (fun s ↦ g' s * (Polynomial.legendre k').eval s)
        volume (-1) 1 :=
      (hg'_c.mul (Polynomial.legendre k').differentiable.continuous).intervalIntegrable (-1) 1
    rw [← intervalIntegral.integral_sub ha hb]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    ring
  rw [hsub] at hibp
  have hibp' : (2 * ((k' + 1 : ℕ) : ℝ) + 1) *
      ∫ s in (-1 : ℝ)..1, g s * (Polynomial.legendre (k' + 1)).eval s = -(I1 (k' + 2) - I1 k') := by
    push_cast at hibp ⊢
    linarith
  have hb1 := hI1_eq (k' + 2) (by omega)
  have hb2 := hI1_eq k' (by omega)
  have hk_real : (4 : ℝ) ≤ (k' + 1 : ℕ) := by exact_mod_cast hk
  have hp1 : 0 < 2 * ((k' + 1 : ℕ) : ℝ) - 1 := by linarith
  have hp3 : 0 < 2 * ((k' + 1 : ℕ) : ℝ) - 3 := by linarith
  have hden1 : (2 * ((k' + 1 : ℕ) : ℝ) - 1) * (2 * ((k' + 1 : ℕ) : ℝ) - 3) ≤
      (2 * ((k' + 2 : ℕ) : ℝ) + 1) * (2 * ((k' + 2 : ℕ) : ℝ) - 1) := by
    push_cast
    nlinarith
  have hden2 : (2 * ((k' + 1 : ℕ) : ℝ) - 1) * (2 * ((k' + 1 : ℕ) : ℝ) - 3) ≤
      (2 * (k' : ℝ) + 1) * (2 * (k' : ℝ) - 1) := by
    push_cast
    nlinarith
  have hb1' : |I1 (k' + 2)| ≤
      8 * M / ((2 * ((k' + 1 : ℕ) : ℝ) - 1) * (2 * ((k' + 1 : ℕ) : ℝ) - 3)) :=
    hb1.trans (div_le_div_of_nonneg_left (by positivity) (mul_pos hp1 hp3) hden1)
  have hb2' : |I1 k'| ≤
      8 * M / ((2 * ((k' + 1 : ℕ) : ℝ) - 1) * (2 * ((k' + 1 : ℕ) : ℝ) - 3)) :=
    hb2.trans (div_le_div_of_nonneg_left (by positivity) (mul_pos hp1 hp3) hden2)
  rw [hibp', abs_neg]
  calc |I1 (k' + 2) - I1 k'| ≤ |I1 (k' + 2)| + |I1 k'| := abs_sub _ _
    _ ≤ 8 * M / ((2 * ((k' + 1 : ℕ) : ℝ) - 1) * (2 * ((k' + 1 : ℕ) : ℝ) - 3)) +
        8 * M / ((2 * ((k' + 1 : ℕ) : ℝ) - 1) * (2 * ((k' + 1 : ℕ) : ℝ) - 3)) :=
        add_le_add hb1' hb2'
    _ = 16 * M / ((2 * ((k' + 1 : ℕ) : ℝ) - 1) * (2 * ((k' + 1 : ℕ) : ℝ) - 3)) := by ring

private noncomputable def bernBasis (a b : ℕ) (s : ℝ) : ℝ :=
  ((1 + s) / 2) ^ a * ((1 - s) / 2) ^ b

private noncomputable def bernDeriv1 (a b : ℕ) (s : ℝ) : ℝ :=
  ((a : ℝ) / 2) * bernBasis (a - 1) b s - ((b : ℝ) / 2) * bernBasis a (b - 1) s

private noncomputable def bernDeriv2 (a b : ℕ) (s : ℝ) : ℝ :=
  ((a : ℝ) / 2) * bernDeriv1 (a - 1) b s - ((b : ℝ) / 2) * bernDeriv1 a (b - 1) s

private noncomputable def bernDeriv3 (a b : ℕ) (s : ℝ) : ℝ :=
  ((a : ℝ) / 2) * bernDeriv2 (a - 1) b s - ((b : ℝ) / 2) * bernDeriv2 a (b - 1) s

private lemma hasDerivAt_bernBasis (a b : ℕ) (s : ℝ) :
    HasDerivAt (bernBasis a b) (bernDeriv1 a b s) s := by
  have ha : HasDerivAt (fun t : ℝ ↦ ((1 + t) / 2) ^ a)
      (((a : ℝ) / 2) * ((1 + s) / 2) ^ (a - 1)) s := by
    have hlin : HasDerivAt (fun t : ℝ ↦ (1 + t) / 2) (1 / 2) s := by
      have hd := ((hasDerivAt_const s (1 : ℝ)).fun_add (hasDerivAt_id' s)).div_const 2
      refine hd.congr_deriv ?_; ring
    refine (hlin.fun_pow a).congr_deriv ?_
    ring
  have hb : HasDerivAt (fun t : ℝ ↦ ((1 - t) / 2) ^ b)
      (-((b : ℝ) / 2) * ((1 - s) / 2) ^ (b - 1)) s := by
    have hlin : HasDerivAt (fun t : ℝ ↦ (1 - t) / 2) (-(1 / 2)) s := by
      have hd := ((hasDerivAt_const s (1 : ℝ)).fun_sub (hasDerivAt_id' s)).div_const 2
      refine hd.congr_deriv ?_; ring
    refine (hlin.fun_pow b).congr_deriv ?_
    ring
  refine (ha.fun_mul hb).congr_deriv ?_
  dsimp only [bernDeriv1, bernBasis]
  ring

private lemma hasDerivAt_bernDeriv1 (a b : ℕ) (s : ℝ) :
    HasDerivAt (bernDeriv1 a b) (bernDeriv2 a b s) s :=
  ((hasDerivAt_bernBasis (a - 1) b s).const_mul ((a : ℝ) / 2)).fun_sub
    ((hasDerivAt_bernBasis a (b - 1) s).const_mul ((b : ℝ) / 2))

private lemma hasDerivAt_bernDeriv2 (a b : ℕ) (s : ℝ) :
    HasDerivAt (bernDeriv2 a b) (bernDeriv3 a b s) s :=
  ((hasDerivAt_bernDeriv1 (a - 1) b s).const_mul ((a : ℝ) / 2)).fun_sub
    ((hasDerivAt_bernDeriv1 a (b - 1) s).const_mul ((b : ℝ) / 2))

private lemma continuous_bernDeriv3 (a b : ℕ) : Continuous (bernDeriv3 a b) :=
  continuous_iff_continuousAt.mpr fun s ↦
    ((hasDerivAt_bernDeriv2 (a - 1) b s).const_mul ((a : ℝ) / 2)).fun_sub
      ((hasDerivAt_bernDeriv2 a (b - 1) s).const_mul ((b : ℝ) / 2)) |>.continuousAt

private lemma abs_bernBasis_le_one (a b : ℕ) {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) :
    |bernBasis a b s| ≤ 1 := by
  have hu0 : 0 ≤ (1 + s) / 2 := by linarith [hs.1]
  have hu1 : (1 + s) / 2 ≤ 1 := by linarith [hs.2]
  have hv0 : 0 ≤ (1 - s) / 2 := by linarith [hs.2]
  have hv1 : (1 - s) / 2 ≤ 1 := by linarith [hs.1]
  rw [bernBasis, abs_of_nonneg (mul_nonneg (pow_nonneg hu0 a) (pow_nonneg hv0 b))]
  exact (mul_le_mul (pow_le_one₀ hu0 hu1) (pow_le_one₀ hv0 hv1) (pow_nonneg hv0 b) zero_le_one
    ).trans_eq (mul_one 1)

private lemma abs_bernDeriv1_le (a b : ℕ) {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) :
    |bernDeriv1 a b s| ≤ ((a : ℝ) + b) / 2 := by
  have ha_nn : (0 : ℝ) ≤ (a : ℝ) / 2 := by positivity
  have hb_nn : (0 : ℝ) ≤ (b : ℝ) / 2 := by positivity
  rw [bernDeriv1]
  calc |((a : ℝ) / 2) * bernBasis (a - 1) b s - ((b : ℝ) / 2) * bernBasis a (b - 1) s|
      ≤ |((a : ℝ) / 2) * bernBasis (a - 1) b s| + |((b : ℝ) / 2) * bernBasis a (b - 1) s| :=
        abs_sub _ _
    _ = ((a : ℝ) / 2) * |bernBasis (a - 1) b s| + ((b : ℝ) / 2) * |bernBasis a (b - 1) s| := by
        rw [abs_mul, abs_mul, abs_of_nonneg ha_nn, abs_of_nonneg hb_nn]
    _ ≤ ((a : ℝ) / 2) * 1 + ((b : ℝ) / 2) * 1 :=
        add_le_add (mul_le_mul_of_nonneg_left (abs_bernBasis_le_one _ _ hs) ha_nn)
          (mul_le_mul_of_nonneg_left (abs_bernBasis_le_one _ _ hs) hb_nn)
    _ = ((a : ℝ) + b) / 2 := by ring

private lemma abs_bernDeriv2_le (a b : ℕ) {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) :
    |bernDeriv2 a b s| ≤ ((a : ℝ) + b) ^ 2 / 4 := by
  have ha_nn : (0 : ℝ) ≤ (a : ℝ) / 2 := by positivity
  have hb_nn : (0 : ℝ) ≤ (b : ℝ) / 2 := by positivity
  have ha1 : ((a - 1 : ℕ) : ℝ) + b ≤ (a : ℝ) + b := by
    exact_mod_cast Nat.add_le_add_right (Nat.sub_le a 1) b
  have hb1 : (a : ℝ) + ((b - 1 : ℕ) : ℝ) ≤ (a : ℝ) + b := by
    exact_mod_cast Nat.add_le_add_left (Nat.sub_le b 1) a
  rw [bernDeriv2]
  calc |((a : ℝ) / 2) * bernDeriv1 (a - 1) b s - ((b : ℝ) / 2) * bernDeriv1 a (b - 1) s|
      ≤ ((a : ℝ) / 2) * |bernDeriv1 (a - 1) b s| + ((b : ℝ) / 2) * |bernDeriv1 a (b - 1) s| := by
        refine (abs_sub _ _).trans_eq ?_
        rw [abs_mul, abs_mul, abs_of_nonneg ha_nn, abs_of_nonneg hb_nn]
    _ ≤ ((a : ℝ) / 2) * (((a : ℝ) + b) / 2) + ((b : ℝ) / 2) * (((a : ℝ) + b) / 2) :=
        add_le_add (mul_le_mul_of_nonneg_left
            ((abs_bernDeriv1_le (a - 1) b hs).trans (div_le_div_of_nonneg_right ha1 zero_le_two))
            ha_nn)
          (mul_le_mul_of_nonneg_left
            ((abs_bernDeriv1_le a (b - 1) hs).trans (div_le_div_of_nonneg_right hb1 zero_le_two))
            hb_nn)
    _ = ((a : ℝ) + b) ^ 2 / 4 := by ring

private lemma abs_bernDeriv3_le (a b : ℕ) {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) :
    |bernDeriv3 a b s| ≤ ((a : ℝ) + b) ^ 3 / 8 := by
  have ha_nn : (0 : ℝ) ≤ (a : ℝ) / 2 := by positivity
  have hb_nn : (0 : ℝ) ≤ (b : ℝ) / 2 := by positivity
  have ha1 : ((a - 1 : ℕ) : ℝ) + b ≤ (a : ℝ) + b := by
    exact_mod_cast Nat.add_le_add_right (Nat.sub_le a 1) b
  have hb1 : (a : ℝ) + ((b - 1 : ℕ) : ℝ) ≤ (a : ℝ) + b := by
    exact_mod_cast Nat.add_le_add_left (Nat.sub_le b 1) a
  rw [bernDeriv3]
  calc |((a : ℝ) / 2) * bernDeriv2 (a - 1) b s - ((b : ℝ) / 2) * bernDeriv2 a (b - 1) s|
      ≤ ((a : ℝ) / 2) * |bernDeriv2 (a - 1) b s| + ((b : ℝ) / 2) * |bernDeriv2 a (b - 1) s| := by
        refine (abs_sub _ _).trans_eq ?_
        rw [abs_mul, abs_mul, abs_of_nonneg ha_nn, abs_of_nonneg hb_nn]
    _ ≤ ((a : ℝ) / 2) * (((a : ℝ) + b) ^ 2 / 4) + ((b : ℝ) / 2) * (((a : ℝ) + b) ^ 2 / 4) :=
        add_le_add (mul_le_mul_of_nonneg_left
            ((abs_bernDeriv2_le (a - 1) b hs).trans
              (div_le_div_of_nonneg_right (sq_le_sq' (by linarith) ha1) (by norm_num)))
            ha_nn)
          (mul_le_mul_of_nonneg_left
            ((abs_bernDeriv2_le a (b - 1) hs).trans
              (div_le_div_of_nonneg_right (sq_le_sq' (by linarith) hb1) (by norm_num)))
            hb_nn)
    _ = ((a : ℝ) + b) ^ 3 / 8 := by ring

private lemma continuous_sum_range (N : ℕ) (f : ℕ → ℝ → ℝ) (hf : ∀ j : ℕ, Continuous (f j)) :
    Continuous (fun s : ℝ ↦ ∑ j ∈ Finset.range N, f j s) := by
  induction N with
  | zero => simpa using continuous_const
  | succ N ih =>
    simp_rw [Finset.sum_range_succ]
    exact ih.add (hf N)

/-- Three-step Legendre IBP tail bound for a pointwise-convergent Bernstein-polynomial series
`∑' j, c j * ((1 + s) / 2)^(a j) * ((1 - s) / 2)^(b j)` on `[-1, 1]`. -/
theorem three_ibp_bernstein_series_bound {a b : ℕ → ℕ} {c : ℕ → ℝ} {M₀ M₃ : ℝ}
    (hM₀ : 0 ≤ M₀) (hM₃ : 0 ≤ M₃)
    (hsum : ∀ s ∈ Icc (-1 : ℝ) 1,
      Summable fun j ↦ c j * (((1 + s) / 2) ^ a j * ((1 - s) / 2) ^ b j))
    (hbd0 : ∀ N : ℕ, ∑ j ∈ Finset.range N, |c j| ≤ M₀)
    (hbd3 : ∀ N : ℕ, ∑ j ∈ Finset.range N, |c j| * (((a j : ℝ) + b j) ^ 3 / 8) ≤ M₃)
    {k : ℕ} (hk : 4 ≤ k) :
    |(2 * (k : ℝ) + 1) * ∫ s in (-1 : ℝ)..1,
        (∑' j : ℕ, c j * (((1 + s) / 2) ^ a j * ((1 - s) / 2) ^ b j)) *
          (Polynomial.legendre k).eval s| ≤
      16 * M₃ / ((2 * (k : ℝ) - 1) * (2 * (k : ℝ) - 3)) := by
  let S : ℕ → ℝ → ℝ := fun N s ↦ ∑ j ∈ Finset.range N, c j * bernBasis (a j) (b j) s
  let S1 : ℕ → ℝ → ℝ := fun N s ↦ ∑ j ∈ Finset.range N, c j * bernDeriv1 (a j) (b j) s
  let S2 : ℕ → ℝ → ℝ := fun N s ↦ ∑ j ∈ Finset.range N, c j * bernDeriv2 (a j) (b j) s
  let S3 : ℕ → ℝ → ℝ := fun N s ↦ ∑ j ∈ Finset.range N, c j * bernDeriv3 (a j) (b j) s
  have hS_bd : ∀ N : ℕ,
      |(2 * (k : ℝ) + 1) * ∫ s in (-1 : ℝ)..1, S N s * (Polynomial.legendre k).eval s| ≤
        16 * M₃ / ((2 * (k : ℝ) - 1) * (2 * (k : ℝ) - 3)) := fun N ↦ by
    have hd : ∀ s : ℝ, HasDerivAt (S N) (S1 N s) s := fun s ↦ by
      dsimp only [S, S1]
      exact HasDerivAt.fun_sum fun j _ ↦ (hasDerivAt_bernBasis (a j) (b j) s).const_mul (c j)
    have hd1 : ∀ s : ℝ, HasDerivAt (S1 N) (S2 N s) s := fun s ↦ by
      dsimp only [S1, S2]
      exact HasDerivAt.fun_sum fun j _ ↦ (hasDerivAt_bernDeriv1 (a j) (b j) s).const_mul (c j)
    have hd2 : ∀ s : ℝ, HasDerivAt (S2 N) (S3 N s) s := fun s ↦ by
      dsimp only [S2, S3]
      exact HasDerivAt.fun_sum fun j _ ↦ (hasDerivAt_bernDeriv2 (a j) (b j) s).const_mul (c j)
    have hc3 : Continuous (S3 N) :=
      continuous_sum_range N _ fun j ↦ continuous_const.mul (continuous_bernDeriv3 (a j) (b j))
    have hM3_N : ∀ s ∈ Icc (-1 : ℝ) 1, |S3 N s| ≤ M₃ := fun s hs ↦ by
      calc |S3 N s|
          ≤ ∑ j ∈ Finset.range N, |c j * bernDeriv3 (a j) (b j) s| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j ∈ Finset.range N, |c j| * |bernDeriv3 (a j) (b j) s| := by
            refine Finset.sum_congr rfl fun j _ ↦ abs_mul _ _
        _ ≤ ∑ j ∈ Finset.range N, |c j| * (((a j : ℝ) + b j) ^ 3 / 8) :=
            Finset.sum_le_sum fun j _ ↦
              mul_le_mul_of_nonneg_left (abs_bernDeriv3_le (a j) (b j) hs) (abs_nonneg _)
        _ ≤ M₃ := hbd3 N
    exact three_ibp_legendre_bound hd hd1 hd2 hc3 hM₃ hM3_N hk
  have htend : Tendsto
      (fun N ↦ (2 * (k : ℝ) + 1) * ∫ s in (-1 : ℝ)..1, S N s * (Polynomial.legendre k).eval s)
      atTop
      (nhds ((2 * (k : ℝ) + 1) * ∫ s in (-1 : ℝ)..1,
        (∑' j : ℕ, c j * (((1 + s) / 2) ^ a j * ((1 - s) / 2) ^ b j)) *
          (Polynomial.legendre k).eval s)) := by
    refine Tendsto.const_mul _ ?_
    simp_rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    have hfin : IsFiniteMeasure (volume.restrict (Ioc (-1 : ℝ) 1)) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
    refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ ↦ M₀)
      (fun N ↦ ((continuous_sum_range N _ fun j ↦
          continuous_const.mul (by unfold bernBasis; fun_prop)).mul
        (Polynomial.legendre k).differentiable.continuous).aestronglyMeasurable)
      (integrable_const M₀) ?_ ?_
    · intro N
      rw [ae_restrict_iff' measurableSet_Ioc]
      refine Eventually.of_forall fun s hs ↦ ?_
      have hsm := Ioc_subset_Icc_self hs
      rw [Real.norm_eq_abs, abs_mul]
      have hS_le : |S N s| ≤ M₀ := by
        calc |S N s| ≤ ∑ j ∈ Finset.range N, |c j * bernBasis (a j) (b j) s| :=
              Finset.abs_sum_le_sum_abs _ _
          _ = ∑ j ∈ Finset.range N, |c j| * |bernBasis (a j) (b j) s| := by
              refine Finset.sum_congr rfl fun j _ ↦ abs_mul _ _
          _ ≤ ∑ j ∈ Finset.range N, |c j| * 1 :=
              Finset.sum_le_sum fun j _ ↦
                mul_le_mul_of_nonneg_left (abs_bernBasis_le_one (a j) (b j) hsm) (abs_nonneg _)
          _ = ∑ j ∈ Finset.range N, |c j| := by simp
          _ ≤ M₀ := hbd0 N
      exact (mul_le_mul hS_le (Polynomial.abs_legendre_eval_le_one k hsm) (abs_nonneg _) hM₀
        ).trans_eq (mul_one M₀)
    · rw [ae_restrict_iff' measurableSet_Ioc]
      refine Eventually.of_forall fun s hs ↦ ?_
      exact (hsum s (Ioc_subset_Icc_self hs)).hasSum.tendsto_sum_nat.mul_const _
  exact le_of_tendsto htend.abs (Eventually.of_forall hS_bd)

/-- Telescoping bound `∑_{k ∈ [4, K)} 1 / ((2 k - 1)(2 k - 3)) ≤ 1 / 10`. -/
theorem sum_telescope_bound (K : ℕ) :
    ∑ k ∈ Finset.Ico 4 K, (1 : ℝ) / ((2 * (k : ℝ) - 1) * (2 * (k : ℝ) - 3)) ≤ 1 / 10 := by
  have hterm : ∀ k ∈ Finset.Ico 4 K,
      (1 : ℝ) / ((2 * (k : ℝ) - 1) * (2 * (k : ℝ) - 3)) =
        (1 / 2) * (1 / (2 * (k : ℝ) - 3) - 1 / (2 * ((k + 1 : ℕ) : ℝ) - 3)) := by
    intro k hk
    have hk4 : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hk).1
    have h1 : 2 * (k : ℝ) - 1 ≠ 0 := by linarith
    have h3 : 2 * (k : ℝ) - 3 ≠ 0 := by linarith
    rw [show 2 * ((k + 1 : ℕ) : ℝ) - 3 = 2 * (k : ℝ) - 1 by push_cast; ring]
    field_simp [h1, h3]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  rcases le_or_gt K 4 with hK | hK
  · rw [Finset.Ico_eq_empty_of_le hK, Finset.sum_empty, mul_zero]; norm_num
  · rw [Finset.sum_Ico_eq_sum_range]
    have hshift : ∀ j : ℕ,
        (1 / (2 * ((4 + j : ℕ) : ℝ) - 3) - 1 / (2 * ((4 + j + 1 : ℕ) : ℝ) - 3)) =
          (1 / (2 * ((4 + j : ℕ) : ℝ) - 3) - 1 / (2 * ((4 + (j + 1) : ℕ) : ℝ) - 3)) := by
      intro j; ring_nf
    rw [Finset.sum_congr rfl fun j _ ↦ hshift j,
      Finset.sum_range_sub' (fun j ↦ (1 : ℝ) / (2 * ((4 + j : ℕ) : ℝ) - 3)) (K - 4)]
    have hnn : (0 : ℝ) ≤ 1 / (2 * ((4 + (K - 4) : ℕ) : ℝ) - 3) := by
      have : (4 : ℝ) ≤ (4 + (K - 4) : ℕ) := by exact_mod_cast Nat.le_add_right 4 (K - 4)
      have : 0 < 2 * ((4 + (K - 4) : ℕ) : ℝ) - 3 := by linarith
      exact div_nonneg zero_le_one this.le
    have h0 : (1 : ℝ) / (2 * ((4 + 0 : ℕ) : ℝ) - 3) = 1 / 5 := by norm_num
    rw [h0]
    linarith

/-- Odd-index discrepancy bound comparing `∑_{m < 2K} a_m` and `∑_{m < 2K} (-1)^m a_m`. -/
theorem diff_signed_odd_bound (a : ℕ → ℂ) {c ε : ℝ}
    (ha1 : |((a 1).re) - c| ≤ ε) (htail : ∀ N : ℕ, ∑ m ∈ Finset.Ico 2 N, ‖a m‖ ≤ ε)
    {K : ℕ} (hK : 1 ≤ K) :
    2 * c - 4 * ε ≤
      ((∑ m ∈ Finset.range (2 * K), a m) -
        ∑ m ∈ Finset.range (2 * K), (-1 : ℂ) ^ m * a m).re := by
  have hsplit : (∑ m ∈ Finset.range (2 * K), a m) -
      ∑ m ∈ Finset.range (2 * K), (-1 : ℂ) ^ m * a m =
      2 * a 1 + ∑ j ∈ Finset.Ico 1 K, 2 * a (2 * j + 1) := by
    rw [← Finset.sum_sub_distrib]
    have hpair : ∀ N : ℕ,
        (∑ m ∈ Finset.range (2 * N), (a m - (-1 : ℂ) ^ m * a m)) =
          ∑ j ∈ Finset.range N, 2 * a (2 * j + 1) := fun N ↦ by
      induction N with
      | zero => simp
      | succ N ih =>
        rw [show 2 * (N + 1) = (2 * N + 1) + 1 by omega, Finset.sum_range_succ,
          Finset.sum_range_succ, Finset.sum_range_succ, ih]
        have heven : (-1 : ℂ) ^ (2 * N) = 1 := by simp [pow_mul]
        have hodd : (-1 : ℂ) ^ (2 * N + 1) = -1 := by simp [pow_add, pow_mul]
        rw [heven, hodd]
        ring
    rw [hpair K, ← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot hK, Nat.mul_zero, zero_add]
  have hsum_tail : ‖∑ j ∈ Finset.Ico 1 K, a (2 * j + 1)‖ ≤ ε := by
    calc ‖∑ j ∈ Finset.Ico 1 K, a (2 * j + 1)‖
        ≤ ∑ j ∈ Finset.Ico 1 K, ‖a (2 * j + 1)‖ := norm_sum_le _ _
      _ ≤ ∑ m ∈ Finset.Ico 2 (2 * K), ‖a m‖ := by
          have hinj : ∀ j ∈ Finset.Ico 1 K, 2 * j + 1 ∈ Finset.Ico 2 (2 * K) := fun j hj ↦ by
            rw [Finset.mem_Ico] at hj ⊢; omega
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hinj)
            (fun m _ _ ↦ norm_nonneg _)
            |>.trans_eq' (Finset.sum_image fun x _ y _ h ↦ by omega)
      _ ≤ ε := htail (2 * K)
  have hre_tail : |(∑ j ∈ Finset.Ico 1 K, a (2 * j + 1)).re| ≤ ε :=
    (Complex.abs_re_le_norm _).trans hsum_tail
  rw [hsplit, Complex.add_re, ← Finset.mul_sum]
  have h2a1 : 2 * (a 1).re = (2 * a 1).re := by simp
  have h2sum : 2 * (∑ j ∈ Finset.Ico 1 K, a (2 * j + 1)).re =
      (2 * ∑ j ∈ Finset.Ico 1 K, a (2 * j + 1)).re := by simp
  rw [← h2a1, ← h2sum]
  linarith [(abs_le.mp ha1).1, (abs_le.mp hre_tail).1]

end

end Papers.arxiv_2507_16554
