module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Baeza, Pep Mulet, David Zorío,
   "High Order Weighted Extrapolation for Boundary Conditions for Finite Difference Methods on
   Complex Domains with Cartesian Meshes", arXiv:2501.17106 (arXiv:2501.17106v1),
   https://arxiv.org/abs/2501.17106, DOI: https://doi.org/10.1007/s10915-016-0188-7. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2501_17106.WeightDefs

import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Unique Weight, Tuned $\lambda$-UW, and Global Average Weight Extrapolation

Formalization of the unique weight (`UW`), tuned weight ($\lambda$-UW), and global average
weight (`GAW`) extrapolation analyses in Section 4.5 (`\label{newsi}`, Property 2) of
`arXiv:2501.17106v1` (Baeza–Mulet–Zorío), under standard Lean
axioms.

## Main declarations

- **Unique weight (`UW`)**: `one_sub_uwWeight_le`, `uwWeight_le_of_le`,
  `uwLocalExtrap_weight_mem_Icc`, `uwLocalExtrap_mem_Icc`, `uniformGrid_sq_localSubSmoothInd`,
  `erratum4a_avgLocalSmoothInd`, `erratum4a_minSubSmoothInd`,
  `erratum4a_avgLocalSmoothInd_lt_minSubSmoothInd`, `erratum4a_uwWeight_gt_one`,
  `erratum4b_uwLocalExtrap_err`, `erratum4b_uwExtrap_err`, `uwLocalExtrap_smooth_order_k1`,
  `localSubSmoothInd_uniformGrid_lipschitz_expansion`,
  `localSubSmoothInd_uniformGrid_contDiff_expansion`, `one_sub_uwRatio_le_of_contDiff`.
- **Tuned weight ($\lambda$-UW)**: `contDiff_tunedWeight_lam`, `strictAnti_tunedWeight_lam`,
  `tendsto_tunedWeight_atTop`, `tendsto_tunedWeight_atBot`, `tunedWeight_one_sub`,
  `abs_one_sub_tunedWeight_one_sub_le`.
- **Global average weight (`GAW` & Property 2)**: `sum_mul_sum_inv_eq_card_sq_add`,
  `card_sq_le_sum_mul_sum_inv`, `gawRho_discont_le`, `gawWeight_le_of_le`, `gawWeight_discont_le`,
  `erratum5a_gawRho_sq`, `erratum5b_gawRho_linear_sq`, `one_sub_gawRho_smooth_le`,
  `one_sub_gawWeight_le`, `one_sub_gawWeight_smooth_le`, `one_sub_gawWeight_contDiff_le`.

## Formalization Notes

- **Section 4.5 (`weights_open.tex:953-962`, global `IS_{r_0}` vs `I_r^*`)**: Pairing
  `minSubSmoothInd` ($IS_{r_0}$) with `avgLocalSmoothInd` ($I_r^*$) allows $IS_{r_0} > I_r^*$
  and $\omega > 1$: on $x_j = j h$ ($h > 0$), $u_j = x_j^2$, $r = 4, r_0 = 2, \varepsilon = 0$,
  $I_4^* = 24 h^4 < \frac{76}{3} h^4 = IS_2$ and $\omega = \frac{361}{324} > 1$ at
  $s_1 = 2, s_2 = 1$. `uwLocalExtrap` repairs this via `minLocalSmoothInd` ($\omega \in [0, 1]$).
- **Section 4.5 (`weights_open.tex:964-967`, `UW` smooth order for `k_0 \ge 2`)**: On $u(x) = x^2$
  ($r = 4, r_0 = 2, x_* = -h, \varepsilon = 0, s_1 = 1, s_2 = 4$), both `uwLocalExtrap` and
  `uwExtrap` exhibit $\Theta(h^2)$ error rather than $\mathcal{O}(h^5)$; sharp order
  $\mathcal{O}(h^{\min(s_2 + 1, r + 1)})$ holds at $k_0 = 1$ ($u'(x_0) \neq 0$).
- **Section 4.5.2 (`weights_open.tex:1047-1132`, Property 2 smooth exponent)**: Shifted local
  intervals $[x_j, x_{j+r_0}]$ give $1 - \rho \ge \frac{16}{675} h^2$ on $u(x) = x + x^2$
  ($s = 0$, refuting $\mathcal{O}(h^4)$) and $\rho = \frac{1736}{2475}$ on $u(x) = x^2$ ($s = 1$,
  refuting $1 - \mathcal{O}(h^2)$); repaired rates at $u'(x_0) \neq 0$ are
  $1 - \rho \le \mathcal{O}(h^2)$ and $1 - \omega \le \mathcal{O}(h^{2 s_1})$.
-/

public section

open Filter Set
open scoped Polynomial Topology

namespace Papers.arxiv_2501_17106

/-! ### 1. Unique Weight Extrapolation (`UW`) -/

section UniqueWeight

private lemma bern_one_sub {t : ℝ} (ht : t ≤ 2) (n : ℕ) : 1 - (n : ℝ) * t ≤ (1 - t) ^ n := by
  simpa [sub_eq_add_neg, mul_neg] using one_add_mul_le_pow (a := -t) (by linarith) n

/-- Smooth-regime upper bound on `1 - uwWeight`: when `0 ≤ q ≤ 1`, `δ ≤ 1`, and `1 - q ≤ δ`
for `q = (ISr0 + ε) / (IrStar + ε)`, `1 - uwWeight ISr0 IrStar ε s₁ s₂ ≤ (s₁ * δ) ^ s₂`. -/
theorem one_sub_uwWeight_le {ISr0 IrStar ε δ : ℝ} (hδ1 : δ ≤ 1)
    (hq0 : 0 ≤ (ISr0 + ε) / (IrStar + ε)) (hq1 : (ISr0 + ε) / (IrStar + ε) ≤ 1)
    (hdiff : 1 - (ISr0 + ε) / (IrStar + ε) ≤ δ) (s₁ s₂ : ℕ) :
    1 - uwWeight ISr0 IrStar ε s₁ s₂ ≤ ((s₁ : ℝ) * δ) ^ s₂ := by
  let q := (ISr0 + ε) / (IrStar + ε)
  have h1mq : (1 - δ) ^ s₁ ≤ q ^ s₁ := pow_le_pow_left₀ (sub_nonneg.mpr hδ1) (by linarith) s₁
  have hbern := bern_one_sub (by linarith : δ ≤ 2) s₁
  rw [uwWeight_def, sub_sub_cancel]
  exact pow_le_pow_left₀ (sub_nonneg.mpr (pow_le_one₀ hq0 hq1)) (by linarith) s₂

/-- Discontinuous-regime upper bound on `uwWeight`: for `0 ≤ q ≤ 1` with
`q = (ISr0 + ε) / (IrStar + ε)`, `uwWeight ISr0 IrStar ε s₁ s₂ ≤ s₂ * q ^ s₁`. -/
theorem uwWeight_le_of_le {ISr0 IrStar ε : ℝ} (hq0 : 0 ≤ (ISr0 + ε) / (IrStar + ε))
    (hq1 : (ISr0 + ε) / (IrStar + ε) ≤ 1) (s₁ s₂ : ℕ) :
    uwWeight ISr0 IrStar ε s₁ s₂ ≤ (s₂ : ℝ) * ((ISr0 + ε) / (IrStar + ε)) ^ s₁ := by
  let q := (ISr0 + ε) / (IrStar + ε)
  have hqpow : q ^ s₁ ≤ 1 := pow_le_one₀ hq0 hq1
  have hbern := bern_one_sub (by linarith : q ^ s₁ ≤ 2) s₂
  rw [uwWeight_def]; linarith

/-- Unconditional unit-interval bound for the repaired local `UW` weight. -/
theorem uwLocalExtrap_weight_mem_Icc {x : ℕ → ℝ} (u : ℕ → ℝ) (r r0 : ℕ) {ε : ℝ}
    (hx : Monotone x) (hε : 0 ≤ ε) (hpos : 0 < avgLocalSmoothInd x u r r0 + ε) (s₁ s₂ : ℕ) :
    uwWeight (minLocalSmoothInd x u r r0) (avgLocalSmoothInd x u r r0) ε s₁ s₂ ∈
      Set.Icc 0 1 :=
  uwWeight_mem_Icc (add_nonneg (minLocalSmoothInd_nonneg u r r0 hx) hε)
    (by linarith [minLocalSmoothInd_le_avgLocalSmoothInd x u r r0]) hpos s₁ s₂

/-- Repaired local `UW` extrapolation lies unconditionally inside `[min u_i₀ p_r, max u_i₀ p_r]`. -/
theorem uwLocalExtrap_mem_Icc {x : ℕ → ℝ} (u : ℕ → ℝ) (r r0 : ℕ) (xStar : ℝ) {ε : ℝ}
    (hx : Monotone x) (hε : 0 ≤ ε) (hpos : 0 < avgLocalSmoothInd x u r r0 + ε) (s₁ s₂ : ℕ) :
    uwLocalExtrap x u r r0 xStar ε s₁ s₂ ∈
      Set.Icc (min (u (greedyLeft x r xStar 0))
          ((extrapPoly x u (greedyLeft x r xStar r) r).eval xStar))
        (max (u (greedyLeft x r xStar 0))
          ((extrapPoly x u (greedyLeft x r xStar r) r).eval xStar)) := by
  rw [uwLocalExtrap_def]
  set ω := uwWeight (minLocalSmoothInd x u r r0) (avgLocalSmoothInd x u r r0) ε s₁ s₂
  have hω : ω ∈ Set.Icc 0 1 := uwLocalExtrap_weight_mem_Icc u r r0 hx hε hpos s₁ s₂
  have h1 : 0 ≤ 1 - ω := sub_nonneg.mpr hω.2
  set a := u (greedyLeft x r xStar 0)
  set b := (extrapPoly x u (greedyLeft x r xStar r) r).eval xStar
  refine ⟨?_, ?_⟩
  · calc min a b = (1 - ω) * min a b + ω * min a b := by ring
      _ ≤ (1 - ω) * a + ω * b := add_le_add (mul_le_mul_of_nonneg_left (min_le_left a b) h1)
          (mul_le_mul_of_nonneg_left (min_le_right a b) hω.1)
  · calc (1 - ω) * a + ω * b ≤ (1 - ω) * max a b + ω * max a b :=
        add_le_add (mul_le_mul_of_nonneg_left (le_max_left a b) h1)
          (mul_le_mul_of_nonneg_left (le_max_right a b) hω.1)
      _ = max a b := by ring

private lemma uniformGrid_injOn {x₀ h : ℝ} (hh : h ≠ 0) (s : Set ℕ) :
    Set.InjOn (fun k : ℕ ↦ x₀ + (k : ℝ) * h) s := fun _ _ _ _ hab ↦
  Nat.cast_injective (mul_right_cancel₀ hh (by linarith))

private lemma extrapPoly_uniform_quad (b c h : ℝ) (hh : 0 < h) (j k : ℕ) :
    extrapPoly (fun n : ℕ ↦ (n : ℝ) * h)
      (fun n : ℕ ↦ b * ((n : ℝ) * h) + c * ((n : ℝ) * h) ^ 2) j (k + 2) =
      Polynomial.C b * Polynomial.X + Polynomial.C c * Polynomial.X ^ 2 := by
  let P : ℝ[X] := Polynomial.C b * Polynomial.X + Polynomial.C c * Polynomial.X ^ 2
  have hx : Set.InjOn (fun n : ℕ ↦ (n : ℝ) * h) (Finset.Icc j (j + (k + 2))) := by
    simpa using uniformGrid_injOn (x₀ := 0) hh.ne' (Finset.Icc j (j + (k + 2)) : Set ℕ)
  have hdeg : P.natDegree ≤ k + 2 := (Polynomial.natDegree_add_le _ _).trans (max_le
    ((Polynomial.natDegree_C_mul_le _ _).trans (by simp))
    ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)))
  have heq : (fun n : ℕ ↦ b * ((n : ℝ) * h) + c * ((n : ℝ) * h) ^ 2) =
      fun n : ℕ ↦ P.eval ((n : ℝ) * h) := by ext n; simp [P]
  rw [heq]; exact extrapPoly_eq_of_natDegree_le hx hdeg

private lemma jiangShuInd_quad (r : ℕ) (u v h b c : ℝ) :
    jiangShuInd r u v h (Polynomial.C b * Polynomial.X + Polynomial.C c * Polynomial.X ^ 2) 2 =
      (1 / (r : ℝ)) * (h * (b ^ 2 * (v - u) + b * (2 * c) * (v ^ 2 - u ^ 2) +
          (2 * c) ^ 2 * (v ^ 3 - u ^ 3) / 3) + h ^ 3 * ((2 * c) ^ 2 * (v - u))) := by
  let P : ℝ[X] := Polynomial.C b * Polynomial.X + Polynomial.C c * Polynomial.X ^ 2
  have hd1 : Polynomial.derivative^[1] P =
      Polynomial.C b + Polynomial.C (2 * c) * Polynomial.X := by
    simp only [Function.iterate_one, P, Polynomial.derivative_add, Polynomial.derivative_C_mul_X,
      Polynomial.derivative_C_mul_X_sq, mul_comm c 2]
  have hd2 : Polynomial.derivative^[2] P = Polynomial.C (2 * c) := by
    change Polynomial.derivative (Polynomial.derivative^[1] P) = Polynomial.C (2 * c)
    rw [hd1]; simp
  have hfn : (fun t : ℝ ↦ (b + (2 * c) * t) ^ 2) =
      fun t ↦ b ^ 2 + (2 * b * (2 * c)) * t + (2 * c) ^ 2 * t ^ 2 := by ext t; ring
  have h1 : IntervalIntegrable (fun _ : ℝ ↦ b ^ 2) MeasureTheory.volume u v :=
    continuous_const.intervalIntegrable u v
  have h2 : IntervalIntegrable (fun t : ℝ ↦ (2 * b * (2 * c)) * t) MeasureTheory.volume u v :=
    (continuous_const.mul continuous_id).intervalIntegrable u v
  have h3 : IntervalIntegrable (fun t : ℝ ↦ (2 * c) ^ 2 * t ^ 2) MeasureTheory.volume u v :=
    (continuous_const.mul (continuous_pow 2)).intervalIntegrable u v
  have hint : ∫ t in u..v, (b + (2 * c) * t) ^ 2 = b ^ 2 * (v - u) +
      b * (2 * c) * (v ^ 2 - u ^ 2) + (2 * c) ^ 2 * (v ^ 3 - u ^ 3) / 3 := by
    rw [hfn, intervalIntegral.integral_add (h1.add h2) h3, intervalIntegral.integral_add h1 h2,
      intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, show (fun x : ℝ ↦ x) = fun x ↦ x ^ 1 by ext; simp,
      integral_pow, integral_pow]
    norm_num; ring
  rw [jiangShuInd_def, show Finset.Icc 1 2 = ({1, 2} : Finset ℕ) by decide,
    Finset.sum_pair (by norm_num), hd1, hd2]
  simp only [pow_one, Nat.reduceMul, Nat.add_one_sub_one, Polynomial.eval_add, Polynomial.eval_C,
    Polynomial.eval_mul, Polynomial.eval_X, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, smul_eq_mul]
  rw [hint]; ring

private lemma uniformGrid_quad_localSubSmoothInd (b c : ℝ) {h : ℝ} (hh : 0 < h) (j : ℕ) :
    localSubSmoothInd (fun n : ℕ ↦ (n : ℝ) * h)
        (fun n : ℕ ↦ b * ((n : ℝ) * h) + c * ((n : ℝ) * h) ^ 2) 2 j =
      b ^ 2 * h ^ 2 + (4 * (j : ℝ) + 4) * b * c * h ^ 3 +
        c ^ 2 * (4 * (j : ℝ) ^ 2 + 8 * (j : ℝ) + 28 / 3) * h ^ 4 := by
  rw [localSubSmoothInd_def, extrapPoly_uniform_quad b c h hh j 0,
    show ((1 : ℕ) : ℝ) * h - ((0 : ℕ) : ℝ) * h = h by simp,
    jiangShuInd_quad 2 ((j : ℝ) * h) (((j + 2 : ℕ) : ℝ) * h) h b c]
  push_cast; ring

/-- Exact formula for `localSubSmoothInd` on `x j = j * h` (`0 < h`), `u j = (x j)^2`, `r0 = 2`. -/
theorem uniformGrid_sq_localSubSmoothInd {h : ℝ} (hh : 0 < h) (j : ℕ) :
    localSubSmoothInd (fun n : ℕ ↦ (n : ℝ) * h) (fun n : ℕ ↦ ((n : ℝ) * h) ^ 2) 2 j =
      (4 * (j : ℝ) ^ 2 + 8 * (j : ℝ) + 28 / 3) * h ^ 4 := by
  simpa using uniformGrid_quad_localSubSmoothInd 0 1 hh j

/-- Average local smoothness indicator `avgLocalSmoothInd` on `x j = j * h`, `u j = (x j)^2`
at `r = 4, r0 = 2`. -/
theorem erratum4a_avgLocalSmoothInd {h : ℝ} (hh : 0 < h) :
    avgLocalSmoothInd (fun n : ℕ ↦ (n : ℝ) * h) (fun n : ℕ ↦ ((n : ℝ) * h) ^ 2) 4 2 =
      24 * h ^ 4 := by
  rw [avgLocalSmoothInd_def]
  split_ifs with _hr
  · rw [show Finset.Icc 0 (4 - 2) = ({0, 1, 2} : Finset ℕ) by decide]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, zero_ne_one,
      OfNat.zero_ne_ofNat, or_self, not_false_eq_true, OfNat.one_ne_ofNat,
      Finset.sum_singleton]
    rw [uniformGrid_sq_localSubSmoothInd hh 0, uniformGrid_sq_localSubSmoothInd hh 1,
      uniformGrid_sq_localSubSmoothInd hh 2]
    norm_num; ring
  · exact absurd (by decide) _hr

/-- Global-interval minimum substencil indicator `minSubSmoothInd` on `x j = j * h`,
`u j = (x j)^2` at `r = 4, r0 = 2`. -/
theorem erratum4a_minSubSmoothInd {h : ℝ} (hh : 0 < h) :
    minSubSmoothInd (fun n : ℕ ↦ (n : ℝ) * h) (fun n : ℕ ↦ ((n : ℝ) * h) ^ 2) 4 2 2 =
      (76 / 3 : ℝ) * h ^ 4 := by
  let x : ℕ → ℝ := fun n ↦ (n : ℝ) * h
  let u : ℕ → ℝ := fun n ↦ (x n) ^ 2
  have hsub : ∀ j : ℕ, subSmoothInd x u 4 2 2 j = (76 / 3 : ℝ) * h ^ 4 := fun j ↦ by
    rw [subSmoothInd_def]
    have hp : extrapPoly x u j 2 =
        Polynomial.C 0 * Polynomial.X + Polynomial.C 1 * Polynomial.X ^ 2 := by
      convert extrapPoly_uniform_quad 0 1 h hh j 0 using 2; ext n; simp [u, x]
    rw [hp, show x 1 - x 0 = h by simp [x], show x 0 = 0 by simp [x],
      show x 4 = 4 * h by simp [x], jiangShuInd_quad 4 0 (4 * h) h 0 1]
    ring
  exact le_antisymm ((minSubSmoothInd_le x u (by decide) (Nat.zero_le _)).trans_eq (hsub 0))
    (le_minSubSmoothInd (by decide) fun j _ ↦ (hsub j).ge)

/-- `minSubSmoothInd` strictly exceeds `avgLocalSmoothInd` on `u(x) = x^2` at `r = 4, r0 = 2`. -/
theorem erratum4a_avgLocalSmoothInd_lt_minSubSmoothInd {h : ℝ} (hh : 0 < h) :
    avgLocalSmoothInd (fun n : ℕ ↦ (n : ℝ) * h) (fun n : ℕ ↦ ((n : ℝ) * h) ^ 2) 4 2 <
      minSubSmoothInd (fun n : ℕ ↦ (n : ℝ) * h) (fun n : ℕ ↦ ((n : ℝ) * h) ^ 2) 4 2 2 := by
  rw [erratum4a_avgLocalSmoothInd hh, erratum4a_minSubSmoothInd hh]; linarith [pow_pos hh 4]

/-- Pairing global `minSubSmoothInd` with local `avgLocalSmoothInd` violates `ω ≤ 1`. -/
theorem erratum4a_uwWeight_gt_one {h : ℝ} (hh : 0 < h) :
    let x := fun n : ℕ ↦ (n : ℝ) * h
    let u := fun n : ℕ ↦ (x n) ^ 2
    uwWeight (minSubSmoothInd x u 4 2 2) (avgLocalSmoothInd x u 4 2) 0 2 1 = 361 / 324 ∧
      1 < uwWeight (minSubSmoothInd x u 4 2 2) (avgLocalSmoothInd x u 4 2) 0 2 1 := by
  dsimp only
  rw [erratum4a_minSubSmoothInd hh, erratum4a_avgLocalSmoothInd hh, uwWeight_def]
  have hq : ((76 / 3 : ℝ) * h ^ 4 + 0) / (24 * h ^ 4 + 0) = 19 / 18 := by
    simp only [add_zero]; rw [mul_div_mul_right _ _ (pow_pos hh 4).ne']; norm_num
  have hcalc : 1 - (1 - (((76 / 3 : ℝ) * h ^ 4 + 0) / (24 * h ^ 4 + 0)) ^ 2) ^ 1 = 361 / 324 := by
    rw [hq]; norm_num
  exact ⟨hcalc, by rw [hcalc]; norm_num⟩

private lemma greedyLeft_uniform_neg {h : ℝ} (hh : 0 < h) (r k : ℕ) :
    greedyLeft (fun n : ℕ ↦ (n : ℝ) * h) r (-h) k = 0 := by
  let x := fun n : ℕ ↦ (n : ℝ) * h
  have h0_mem : greedyNextIdx x (-h) (Finset.Icc 0 r) = 0 := by
    have hdist := greedyNextIdx_dist_le (x := x) (xStar := -h)
      ⟨0, Finset.left_mem_Icc.mpr (Nat.zero_le r)⟩ (Finset.left_mem_Icc.mpr (Nat.zero_le r))
    let g := greedyNextIdx x (-h) (Finset.Icc 0 r)
    have hpos1 : 0 < ((g : ℝ) + 1) * h := mul_pos (by positivity) hh
    rw [show |x g - -h| = ((g : ℝ) + 1) * h by rw [abs_of_pos (by dsimp [x]; linarith)]; ring,
      show |x 0 - -h| = 1 * h by simp [x, abs_of_pos hh]] at hdist
    have hle : (g : ℝ) + 1 ≤ 1 := le_of_mul_le_mul_right hdist hh
    have hgz : (g : ℝ) = 0 := le_antisymm (by linarith) (Nat.cast_nonneg g)
    exact Nat.cast_eq_zero.mp hgz
  have hsub : ∀ m : ℕ, 0 ∈ greedyStencil x r (-h) m := fun m ↦ by
    induction m with
    | zero => rw [greedyStencil_zero, Finset.mem_singleton]; exact h0_mem.symm
    | succ m ih => rw [greedyStencil_succ]; exact Finset.mem_insert_of_mem ih
  rw [greedyLeft_eq_min']
  exact Nat.eq_zero_of_le_zero (Finset.min'_le _ 0 (hsub k))

private lemma extrapPoly_uniform_sq_eval {h : ℝ} (hh : 0 < h) (xStar : ℝ) :
    (extrapPoly (fun n : ℕ ↦ (n : ℝ) * h) (fun n : ℕ ↦ ((n : ℝ) * h) ^ 2) 0 4).eval xStar =
      xStar ^ 2 := by
  have hp := extrapPoly_uniform_quad 0 1 h hh 0 2
  simp only [Polynomial.C_0, zero_mul, zero_add, Polynomial.C_1, one_mul] at hp
  rw [hp]; simp

/-- Disproof of the claimed `O(h^5)` smooth order when `k_0 = 2`: on `u(x) = x^2` with
`r = 4, r0 = 2, x_* = -h, \varepsilon = 0, s_1 = 1, s_2 = 4`, `uwLocalExtrap` has exact error
`(11 / 18)^4 h^2 = \Theta(h^2)`. -/
theorem erratum4b_uwLocalExtrap_err {h : ℝ} (hh : 0 < h) :
    let x := fun n : ℕ ↦ (n : ℝ) * h
    let u := fun n : ℕ ↦ (x n) ^ 2
    |uwLocalExtrap x u 4 2 (-h) 0 1 4 - (-h) ^ 2| = (11 / 18 : ℝ) ^ 4 * h ^ 2 := by
  let x := fun n : ℕ ↦ (n : ℝ) * h
  let u := fun n : ℕ ↦ (x n) ^ 2
  have hmin : minLocalSmoothInd x u 4 2 = (28 / 3 : ℝ) * h ^ 4 := by
    refine le_antisymm ((minLocalSmoothInd_le x u (by decide) (Nat.zero_le _)).trans_eq
      (by simpa [x, u] using uniformGrid_sq_localSubSmoothInd hh 0)) ?_
    rw [minLocalSmoothInd_def]
    split_ifs with _hr
    · refine Finset.le_inf' _ _ fun j _ ↦ ?_
      have hj' := uniformGrid_sq_localSubSmoothInd hh j
      have hnonneg : (0 : ℝ) ≤ 4 * (j : ℝ) ^ 2 + 8 * (j : ℝ) := by positivity
      have hle : (28 / 3 : ℝ) * h ^ 4 ≤ (4 * (j : ℝ) ^ 2 + 8 * (j : ℝ) + 28 / 3) * h ^ 4 := by
        nlinarith [pow_pos hh 4]
      exact hle.trans_eq (by simpa [x, u] using hj'.symm)
    · exact absurd (by decide) _hr
  have hq : ((28 / 3 : ℝ) * h ^ 4 + 0) / (24 * h ^ 4 + 0) = 7 / 18 := by
    simp only [add_zero]; rw [mul_div_mul_right _ _ (pow_pos hh 4).ne']; norm_num
  have hω : uwWeight (minLocalSmoothInd x u 4 2) (avgLocalSmoothInd x u 4 2) 0 1 4 =
      1 - (11 / 18 : ℝ) ^ 4 := by
    rw [hmin, erratum4a_avgLocalSmoothInd hh, uwWeight_def, hq]; norm_num
  dsimp only; rw [uwLocalExtrap_def]; dsimp only
  rw [hω, greedyLeft_uniform_neg hh 4 0, greedyLeft_uniform_neg hh 4 4,
    extrapPoly_uniform_sq_eval hh (-h)]
  rw [show ((0 : ℕ) : ℝ) * h = 0 by simp,
    show (1 - (1 - (11 / 18 : ℝ) ^ 4)) * (0 : ℝ) ^ 2 + (1 - (11 / 18 : ℝ) ^ 4) * (-h) ^ 2 -
      (-h) ^ 2 = -((11 / 18 : ℝ) ^ 4 * h ^ 2) by ring, abs_neg, abs_of_nonneg (by positivity)]

/-- Disproof of the claimed `O(h^5)` smooth order for literal `uwExtrap` when `k_0 = 2`. -/
theorem erratum4b_uwExtrap_err {h : ℝ} (hh : 0 < h) :
    let x := fun n : ℕ ↦ (n : ℝ) * h
    let u := fun n : ℕ ↦ (x n) ^ 2
    |uwExtrap x u 4 2 (-h) 0 1 4 - (-h) ^ 2| = (1 / 18 : ℝ) ^ 4 * h ^ 2 := by
  let x := fun n : ℕ ↦ (n : ℝ) * h
  let u := fun n : ℕ ↦ (x n) ^ 2
  have hq : ((76 / 3 : ℝ) * h ^ 4 + 0) / (24 * h ^ 4 + 0) = 19 / 18 := by
    simp only [add_zero]; rw [mul_div_mul_right _ _ (pow_pos hh 4).ne']; norm_num
  have hω : uwWeight (minSubSmoothInd x u 4 2 2) (avgLocalSmoothInd x u 4 2) 0 1 4 =
      1 - (-1 / 18 : ℝ) ^ 4 := by
    rw [erratum4a_minSubSmoothInd hh, erratum4a_avgLocalSmoothInd hh, uwWeight_def, hq]; norm_num
  dsimp only; rw [uwExtrap_def]; dsimp only
  rw [hω, greedyLeft_uniform_neg hh 4 0, greedyLeft_uniform_neg hh 4 4,
    extrapPoly_uniform_sq_eval hh (-h)]
  rw [show ((0 : ℕ) : ℝ) * h = 0 by simp,
    show (1 - (1 - (-1 / 18 : ℝ) ^ 4)) * (0 : ℝ) ^ 2 + (1 - (-1 / 18 : ℝ) ^ 4) * (-h) ^ 2 -
      (-h) ^ 2 = -((1 / 18 : ℝ) ^ 4 * h ^ 2) by ring, abs_neg, abs_of_nonneg (by positivity)]

/-- Sharp smooth-order theorem for `uwLocalExtrap` when `k_0 = 1`. -/
theorem uwLocalExtrap_smooth_order_k1 {x u : ℕ → ℝ} {f : ℝ → ℝ} {r r0 : ℕ}
    {xStar ε h C₁ C₀ C_r : ℝ} (hh0 : 0 < h) (hh1 : h ≤ 1)
    (hmin0 : 0 ≤ minLocalSmoothInd x u r r0 + ε)
    (hle : minLocalSmoothInd x u r r0 + ε ≤ avgLocalSmoothInd x u r r0 + ε)
    (hpos : 0 < avgLocalSmoothInd x u r r0 + ε)
    (hratio : 1 - (minLocalSmoothInd x u r r0 + ε) / (avgLocalSmoothInd x u r r0 + ε) ≤ C₁ * h)
    (herr0 : |u (greedyLeft x r xStar 0) - f xStar| ≤ C₀ * h)
    (herrR : |(extrapPoly x u (greedyLeft x r xStar r) r).eval xStar - f xStar| ≤
      C_r * h ^ (r + 1)) (s₁ s₂ : ℕ) :
    |uwLocalExtrap x u r r0 xStar ε s₁ s₂ - f xStar| ≤
      ((s₁ * C₁) ^ s₂ * (C₀ + C_r) + C_r) * h ^ min (s₂ + 1) (r + 1) := by
  let q := (minLocalSmoothInd x u r r0 + ε) / (avgLocalSmoothInd x u r r0 + ε)
  have hq0 : 0 ≤ q := div_nonneg hmin0 hpos.le
  have hq1 : q ≤ 1 := (div_le_one hpos).mpr hle
  have hC₁ : 0 ≤ C₁ := nonneg_of_mul_nonneg_left ((sub_nonneg.mpr hq1).trans hratio) hh0
  have hC₀ : 0 ≤ C₀ := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans herr0) hh0
  have hCr : 0 ≤ C_r := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans herrR) (pow_pos hh0 _)
  let ω := uwWeight (minLocalSmoothInd x u r r0) (avgLocalSmoothInd x u r r0) ε s₁ s₂
  have hω : ω ∈ Set.Icc 0 1 := uwWeight_mem_Icc hmin0 hle hpos s₁ s₂
  have h1mω : 1 - ω ≤ (s₁ * C₁ * h) ^ s₂ := by
    by_cases hδ : C₁ * h ≤ 1
    · simpa [ω, mul_assoc] using one_sub_uwWeight_le hδ hq0 hq1 hratio s₁ s₂
    · have hC₁h : 1 ≤ C₁ * h := le_of_not_ge hδ
      by_cases hs₁ : s₁ = 0
      · subst hs₁; dsimp [ω]; rw [uwWeight_def]; simp
      · have hs₁' : (1 : ℝ) ≤ s₁ := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hs₁)
        exact (sub_le_self 1 hω.1).trans (one_le_pow₀ (by nlinarith))
  let p₀ := u (greedyLeft x r xStar 0)
  let p_r := (extrapPoly x u (greedyLeft x r xStar r) r).eval xStar
  have hp_r_h : |p_r - f xStar| ≤ C_r * h := herrR.trans (mul_le_mul_of_nonneg_left
    (by simpa using pow_le_pow_of_le_one hh0.le hh1 (Nat.le_add_left 1 r)) hCr)
  have hdiff : |p₀ - p_r| ≤ (C₀ + C_r) * h := by
    calc |p₀ - p_r| = |(p₀ - f xStar) - (p_r - f xStar)| := by ring_nf
      _ ≤ |p₀ - f xStar| + |p_r - f xStar| := abs_sub _ _
      _ ≤ (C₀ + C_r) * h := by linarith
  have hpow1 := pow_le_pow_of_le_one hh0.le hh1 (min_le_left (s₂ + 1) (r + 1))
  have hpow2 := pow_le_pow_of_le_one hh0.le hh1 (min_le_right (s₂ + 1) (r + 1))
  rw [show uwLocalExtrap x u r r0 xStar ε s₁ s₂ - f xStar = (1 - ω) * (p₀ - p_r) + (p_r - f xStar)
    by rw [uwLocalExtrap_def]; dsimp only; ring]
  calc |(1 - ω) * (p₀ - p_r) + (p_r - f xStar)|
      ≤ (1 - ω) * |p₀ - p_r| + |p_r - f xStar| := by
        simpa [abs_mul, abs_of_nonneg (sub_nonneg.mpr hω.2)] using
          abs_add_le ((1 - ω) * (p₀ - p_r)) (p_r - f xStar)
    _ ≤ (s₁ * C₁ * h) ^ s₂ * ((C₀ + C_r) * h) + C_r * h ^ (r + 1) :=
        add_le_add (mul_le_mul h1mω hdiff (abs_nonneg _) (by positivity)) herrR
    _ = (s₁ * C₁) ^ s₂ * (C₀ + C_r) * h ^ (s₂ + 1) + C_r * h ^ (r + 1) := by
        rw [mul_pow, pow_succ]; ring
    _ ≤ (s₁ * C₁) ^ s₂ * (C₀ + C_r) * h ^ min (s₂ + 1) (r + 1) +
          C_r * h ^ min (s₂ + 1) (r + 1) :=
        add_le_add (mul_le_mul_of_nonneg_left hpow1 (by positivity))
          (mul_le_mul_of_nonneg_left hpow2 hCr)
    _ = ((s₁ * C₁) ^ s₂ * (C₀ + C_r) + C_r) * h ^ min (s₂ + 1) (r + 1) := by ring

private lemma iterate_derivative_add (ℓ : ℕ) (p q : ℝ[X]) :
    Polynomial.derivative^[ℓ] (p + q) =
      Polynomial.derivative^[ℓ] p + Polynomial.derivative^[ℓ] q := by
  induction ℓ with
  | zero => simp
  | succ k ih =>
      rw [Function.iterate_succ_apply', ih, Polynomial.derivative_add, Function.iterate_succ_apply',
        Function.iterate_succ_apply']

private lemma uniform_interp_deriv_bound (r0 j ℓ : ℕ) (hℓ : 1 ≤ ℓ) (hℓr : ℓ ≤ r0)
    {x₀ h M : ℝ} (hh : 0 < h) (hM : 0 ≤ M) {R : ℕ → ℝ}
    (hR : ∀ i ∈ Finset.Icc j (j + r0), |R i| ≤ M * h ^ 2) :
    let x := fun k : ℕ ↦ x₀ + (k : ℝ) * h
    ∀ t ∈ Set.Icc (x j) (x (j + r0)),
      |(Polynomial.derivative^[ℓ] (extrapPoly x R j r0)).eval t| ≤
        (ℓ.factorial : ℝ) * ((r0 + 1 : ℕ) : ℝ) * (r0.choose (r0 - ℓ) : ℝ) *
          (r0 : ℝ) ^ (r0 - ℓ) * M * h ^ 2 * h ^ (r0 - ℓ) / h ^ r0 := by
  intro x t ht
  let s := Finset.Icc j (j + r0)
  have hxs : Set.InjOn x s := uniformGrid_injOn hh.ne' s
  have hcard : s.card = r0 + 1 := by simp [s, Nat.card_Icc]; omega
  have hder := Lagrange.iterate_derivative_interpolate (s := s) (v := x) R hxs
    (by rw [hcard]; exact Nat.lt_succ_of_le hℓr)
  rw [extrapPoly_def, hder, Polynomial.eval_mul, Polynomial.eval_natCast, Polynomial.eval_finsetSum,
    abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
  have hterm : ∀ i ∈ s,
      |Polynomial.eval t (Polynomial.C (R i / ∏ k ∈ s.erase i, (x i - x k)) *
        ∑ u ∈ (s.erase i).powersetCard (s.card - (ℓ + 1)),
          ∏ a ∈ u, (Polynomial.X - Polynomial.C (x a)))| ≤
        M * h ^ 2 / h ^ r0 * ((r0.choose (r0 - ℓ) : ℝ) * ((r0 : ℝ) * h) ^ (r0 - ℓ)) := by
    intro i hi
    rw [Polynomial.eval_mul, Polynomial.eval_C, abs_mul, abs_div]
    have hden_ge : h ^ r0 ≤ |∏ k ∈ s.erase i, (x i - x k)| := by
      rw [Finset.abs_prod]
      have hfac : ∀ k ∈ s.erase i, h ≤ |x i - x k| := fun k hk ↦ by
        have h1 : (1 : ℝ) ≤ |(i : ℝ) - (k : ℝ)| := by
          rcases Nat.lt_trichotomy i k with hlt | rfl | hgt
          · have : (i : ℝ) + 1 ≤ k := by exact_mod_cast hlt
            rw [abs_of_neg (by linarith)]; linarith
          · exact absurd rfl (Finset.ne_of_mem_erase hk).symm
          · have : (k : ℝ) + 1 ≤ i := by exact_mod_cast hgt
            rw [abs_of_pos (by linarith)]; linarith
        rw [show x i - x k = ((i : ℝ) - (k : ℝ)) * h by dsimp [x]; ring, abs_mul, abs_of_pos hh]
        exact le_mul_of_one_le_left hh.le h1
      have hprod := Finset.prod_le_prod₀ (fun _ _ ↦ hh.le) hfac
      rwa [Finset.prod_const, Finset.card_erase_of_mem hi, hcard, Nat.add_sub_cancel] at hprod
    have hsub_card : s.card - (ℓ + 1) = r0 - ℓ := by rw [hcard]; omega
    have hpoly_le : |Polynomial.eval t (∑ u ∈ (s.erase i).powersetCard (s.card - (ℓ + 1)),
        ∏ a ∈ u, (Polynomial.X - Polynomial.C (x a)))| ≤
        (r0.choose (r0 - ℓ) : ℝ) * ((r0 : ℝ) * h) ^ (r0 - ℓ) := by
      rw [Polynomial.eval_finsetSum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hterm_u : ∀ u ∈ (s.erase i).powersetCard (s.card - (ℓ + 1)),
          |Polynomial.eval t (∏ a ∈ u, (Polynomial.X - Polynomial.C (x a)))| ≤
            ((r0 : ℝ) * h) ^ (r0 - ℓ) := fun u hu ↦ by
        rw [Polynomial.eval_prod, Finset.abs_prod]
        have hmem := Finset.mem_powersetCard.mp hu
        have hfac : ∀ a ∈ u, |Polynomial.eval t (Polynomial.X - Polynomial.C (x a))| ≤
            (r0 : ℝ) * h := fun a ha ↦ by
          have hb := Finset.mem_Icc.mp (Finset.erase_subset i s (hmem.1 ha))
          have hlo : x j ≤ x a := add_le_add_right
            (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hb.1) hh.le) x₀
          have hhi : x a ≤ x (j + r0) := add_le_add_right
            (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hb.2) hh.le) x₀
          have hlen : x (j + r0) - x j = (r0 : ℝ) * h := by dsimp [x]; push_cast; ring
          simpa [Polynomial.eval_sub] using
            abs_le.mpr ⟨by linarith [ht.1, hhi], by linarith [ht.2, hlo]⟩
        have hprod := Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) hfac
        rwa [Finset.prod_const, hmem.2, hsub_card] at hprod
      have hsum_u := Finset.sum_le_sum hterm_u
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard, Finset.card_erase_of_mem hi,
        hsub_card, hcard, Nat.add_sub_cancel] at hsum_u
      rw [hsub_card]; exact hsum_u
    exact mul_le_mul (div_le_div₀ (by positivity) (hR i hi) (pow_pos hh r0) hden_ge) hpoly_le
      (abs_nonneg _) (by positivity)
  have hsum_bd := (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hterm).trans_eq
    (by rw [Finset.sum_const, hcard, nsmul_eq_mul]))
  exact (mul_le_mul_of_nonneg_left hsum_bd (Nat.cast_nonneg _)).trans_eq (by rw [mul_pow]; ring)

private lemma mvt_affine_remainder_bound {f : ℝ → ℝ} {x₀ L h : ℝ} (r : ℕ) (hL : 0 ≤ L)
    (hh0 : 0 < h) (hf_diff : ∀ y ∈ Set.Icc x₀ (x₀ + (r : ℝ) * h), DifferentiableAt ℝ f y)
    (hf_lip : ∀ y ∈ Set.Icc x₀ (x₀ + (r : ℝ) * h), |deriv f y - deriv f x₀| ≤ L * |y - x₀|) :
    ∀ y ∈ Set.Icc x₀ (x₀ + (r : ℝ) * h),
      |f y - (f x₀ + deriv f x₀ * (y - x₀))| ≤ L * (r : ℝ) ^ 2 * h ^ 2 := by
  intro y hy
  let Rfn : ℝ → ℝ := fun t ↦ f t - (f x₀ + deriv f x₀ * (t - x₀))
  have hdiff_R : ∀ z ∈ Set.Icc x₀ (x₀ + (r : ℝ) * h), DifferentiableAt ℝ Rfn z := fun z hz ↦
    (hf_diff z hz).sub ((differentiableAt_const _).add
      ((differentiableAt_const _).mul ((differentiableAt_id).sub (differentiableAt_const _))))
  have hderiv_R : ∀ z ∈ Set.Icc x₀ (x₀ + (r : ℝ) * h), ‖deriv Rfn z‖ ≤ L * ((r : ℝ) * h) :=
    fun z hz ↦ by
      have hAz : HasDerivAt (fun t ↦ f x₀ + deriv f x₀ * (t - x₀)) (deriv f x₀) z := by
        simpa using (((hasDerivAt_id z).sub_const x₀).const_mul (deriv f x₀)).const_add (f x₀)
      have hRfz : deriv Rfn z = deriv f z - deriv f x₀ :=
        ((hf_diff z hz).hasDerivAt.sub hAz).deriv
      rw [Real.norm_eq_abs, hRfz]
      refine (hf_lip z hz).trans (mul_le_mul_of_nonneg_left ?_ hL)
      rw [abs_of_nonneg (sub_nonneg.mpr hz.1)]; linarith [hz.2]
  have hmvt := (convex_Icc x₀ (x₀ + (r : ℝ) * h)).norm_image_sub_le_of_norm_deriv_le
    hdiff_R hderiv_R ⟨le_rfl, by linarith [mul_nonneg (Nat.cast_nonneg r) hh0.le]⟩ hy
  rw [show Rfn x₀ = 0 by simp [Rfn], sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
  have hyx₀ : |y - x₀| ≤ (r : ℝ) * h := by rw [abs_of_nonneg (sub_nonneg.mpr hy.1)]; linarith [hy.2]
  calc |Rfn y| ≤ L * ((r : ℝ) * h) * |y - x₀| := hmvt
    _ ≤ L * ((r : ℝ) * h) * ((r : ℝ) * h) := mul_le_mul_of_nonneg_left hyx₀ (by positivity)
    _ = L * (r : ℝ) ^ 2 * h ^ 2 := by ring

/-- Uniform-grid `localSubSmoothInd` smooth expansion for `f` with Lipschitz derivative around
`x₀`: `localSubSmoothInd x (f ∘ x) r0 j = (deriv f x₀)^2 * h^2 + O(h^3)` uniformly in `j`. -/
theorem localSubSmoothInd_uniformGrid_lipschitz_expansion {f : ℝ → ℝ} {x₀ L : ℝ} (hL : 0 ≤ L)
    (r r0 : ℕ) (hr0 : 1 ≤ r0) (hr : r0 ≤ r) :
    ∃ K ≥ 0, ∀ {h : ℝ}, 0 < h → h ≤ 1 →
      (∀ y ∈ Set.Icc x₀ (x₀ + (r : ℝ) * h), DifferentiableAt ℝ f y) →
      (∀ y ∈ Set.Icc x₀ (x₀ + (r : ℝ) * h), |deriv f y - deriv f x₀| ≤ L * |y - x₀|) →
      ∀ j ≤ r - r0,
        |localSubSmoothInd (fun k : ℕ ↦ x₀ + (k : ℝ) * h)
            (fun k : ℕ ↦ f (x₀ + (k : ℝ) * h)) r0 j - (deriv f x₀) ^ 2 * h ^ 2| ≤
          K * h ^ 3 := by
  let B : ℕ → ℝ := fun ℓ ↦ (ℓ.factorial : ℝ) * ((r0 + 1 : ℕ) : ℝ) *
    (r0.choose (r0 - ℓ) : ℝ) * (r0 : ℝ) ^ (r0 - ℓ) * (L * (r : ℝ) ^ 2)
  let K : ℝ := 2 * |deriv f x₀| * B 1 + (B 1) ^ 2 + ∑ ℓ ∈ Finset.Icc 2 r0, (B ℓ) ^ 2
  refine ⟨K, by positivity, fun {h} hh0 hh1 hf_diff hf_lip j hj ↦ ?_⟩
  let x : ℕ → ℝ := fun k ↦ x₀ + (k : ℝ) * h
  let A : ℝ[X] :=
    Polynomial.C (f x₀) + Polynomial.C (deriv f x₀) * (Polynomial.X - Polynomial.C x₀)
  let Rfn : ℝ → ℝ := fun y ↦ f y - A.eval y
  have hR_ind : ∀ i ∈ Finset.Icc j (j + r0), |Rfn (x i)| ≤ L * (r : ℝ) ^ 2 * h ^ 2 := fun i hi ↦ by
    have hi_le : i ≤ r := by have := (Finset.mem_Icc.mp hi).2; omega
    simpa [Rfn, A] using mvt_affine_remainder_bound r hL hh0 hf_diff hf_lip (x i)
      ⟨by dsimp [x]; linarith [mul_nonneg (Nat.cast_nonneg i) hh0.le],
        by dsimp [x]; linarith [mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi_le) hh0.le]⟩
  have hA_deg : A.natDegree ≤ 1 := (Polynomial.natDegree_add_le _ _).trans (max_le (by simp)
    ((Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_sub_le _ _).trans (by simp))))
  let Q := extrapPoly x (fun k ↦ Rfn (x k)) j r0
  have hsplit : extrapPoly x (fun k ↦ f (x k)) j r0 = A + Q := by
    have hadd : extrapPoly x (fun k ↦ f (x k)) j r0 =
        extrapPoly x (fun k ↦ A.eval (x k)) j r0 + Q := by
      dsimp [Q]; rw [extrapPoly_def, extrapPoly_def, extrapPoly_def, ← map_add]
      congr 1; ext k; simp [Rfn]
    rw [hadd, extrapPoly_eq_of_natDegree_le (uniformGrid_injOn hh0.ne' _) (hA_deg.trans hr0)]
  have hQ_pow : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ r0 → ∀ t ∈ Set.Icc (x j) (x (j + r0)),
      h ^ (2 * ℓ - 1) * ((Polynomial.derivative^[ℓ] Q).eval t) ^ 2 ≤ (B ℓ) ^ 2 * h ^ 3 := by
    intro ℓ hℓ hℓr t ht
    have h1 := uniform_interp_deriv_bound r0 j ℓ hℓ hℓr hh0 (by positivity) hR_ind t ht
    have hsq : ((Polynomial.derivative^[ℓ] Q).eval t) ^ 2 ≤
        (B ℓ * h ^ 2 * h ^ (r0 - ℓ) / h ^ r0) ^ 2 := by
      rw [← sq_abs ((Polynomial.derivative^[ℓ] Q).eval t)]
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    have h2ℓ : h ^ (2 * ℓ - 1) * h = h ^ (2 * ℓ) := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    have hsum_r0 : h ^ (r0 - ℓ) * h ^ ℓ = h ^ r0 := by rw [← pow_add, Nat.sub_add_cancel hℓr]
    have hpow_eq : h ^ (2 * ℓ - 1) * (B ℓ * h ^ 2 * h ^ (r0 - ℓ) / h ^ r0) ^ 2 =
        (B ℓ) ^ 2 * h ^ 3 := by
      calc h ^ (2 * ℓ - 1) * (B ℓ * h ^ 2 * h ^ (r0 - ℓ) / h ^ r0) ^ 2
          = (B ℓ) ^ 2 * h ^ 3 * ((h ^ (2 * ℓ - 1) * h * (h ^ (r0 - ℓ)) ^ 2) / (h ^ r0) ^ 2) := by
            ring
        _ = (B ℓ) ^ 2 * h ^ 3 * ((h ^ (r0 - ℓ) * h ^ ℓ) ^ 2 / (h ^ r0) ^ 2) := by
            rw [h2ℓ, pow_mul', mul_pow]; ring
        _ = (B ℓ) ^ 2 * h ^ 3 := by
            rw [hsum_r0, div_self (pow_ne_zero 2 (pow_ne_zero r0 hh0.ne')), mul_one]
    exact (mul_le_mul_of_nonneg_left hsq (pow_nonneg hh0.le _)).trans_eq hpow_eq
  have hQ1_bd : ∀ t ∈ Set.Icc (x j) (x (j + r0)),
      |h * (Polynomial.derivative Q).eval t| ≤ B 1 * h ^ 2 := fun t ht ↦ by
    have h1 := uniform_interp_deriv_bound r0 j 1 le_rfl hr0 hh0 (by positivity) hR_ind t ht
    rw [Function.iterate_one] at h1
    have hsum_r0 : h ^ (r0 - 1) * h = h ^ r0 := by rw [← pow_succ, Nat.sub_add_cancel hr0]
    rw [abs_mul, abs_of_pos hh0]
    calc h * |(Polynomial.derivative Q).eval t|
        ≤ h * (B 1 * h ^ 2 * h ^ (r0 - 1) / h ^ r0) := mul_le_mul_of_nonneg_left h1 hh0.le
      _ = B 1 * h ^ 2 := by
          have : h * (B 1 * h ^ 2 * h ^ (r0 - 1) / h ^ r0) =
              B 1 * h ^ 2 * (h ^ (r0 - 1) * h / h ^ r0) := by ring
          rw [this, hsum_r0, div_self (pow_ne_zero r0 hh0.ne'), mul_one]
  have hxj_le : x j ≤ x (j + r0) := by
    dsimp [x]
    linarith [mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_add_right j r0)) hh0.le]
  have hlen : x (j + r0) - x j = (r0 : ℝ) * h := by dsimp [x]; push_cast; ring
  have hA1 : Polynomial.derivative A = Polynomial.C (deriv f x₀) := by simp [A]
  have hA_hi : ∀ ℓ, 2 ≤ ℓ → Polynomial.derivative^[ℓ] A = 0 := fun ℓ hℓ ↦
    Polynomial.iterate_derivative_eq_zero (by omega)
  have hr0pos : (0 : ℝ) < r0 := Nat.cast_pos.mpr hr0
  let d0 := (deriv f x₀) ^ 2
  let I1 := ∫ t in x j..x (j + r0),
    h ^ (2 * 1 - 1) * ((Polynomial.derivative^[1] (A + Q)).eval t) ^ 2
  let Ihi := ∑ ℓ ∈ Finset.Icc 2 r0,
    ∫ t in x j..x (j + r0), h ^ (2 * ℓ - 1) * ((Polynomial.derivative^[ℓ] (A + Q)).eval t) ^ 2
  have hmain_1 : |I1 - (r0 : ℝ) * d0 * h ^ 2| ≤
      (r0 : ℝ) * (2 * |deriv f x₀| * B 1 + (B 1) ^ 2) * h ^ 3 := by
    have hconst : ∫ _ in x j..x (j + r0), h * d0 = (r0 : ℝ) * d0 * h ^ 2 := by
      rw [intervalIntegral.integral_const, smul_eq_mul, hlen]; ring
    have hlhs := (intervalIntegral.integral_sub (μ := MeasureTheory.volume)
      (a := x j) (b := x (j + r0))
      (f := fun t ↦ h ^ 1 * ((Polynomial.derivative (A + Q)).eval t) ^ 2)
      (g := fun _ ↦ h * d0)
      ((by fun_prop : Continuous fun t : ℝ ↦
        h ^ 1 * ((Polynomial.derivative (A + Q)).eval t) ^ 2).intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _)).symm
    have hsub : I1 - (r0 : ℝ) * d0 * h ^ 2 = ∫ t in x j..x (j + r0),
        (2 * deriv f x₀ * (h * (Polynomial.derivative Q).eval t) +
          h * ((Polynomial.derivative Q).eval t) ^ 2) := by
      dsimp [I1]; rw [← hconst, hlhs]; congr 1; ext t
      rw [Polynomial.derivative_add, Polynomial.eval_add, hA1, Polynomial.eval_C]
      simp only [d0, pow_one]; ring
    rw [hsub]
    refine (intervalIntegral.abs_integral_le_integral_abs hxj_le).trans ?_
    have hpt : ∀ t ∈ Set.Icc (x j) (x (j + r0)),
        |2 * deriv f x₀ * (h * (Polynomial.derivative Q).eval t) +
          h * ((Polynomial.derivative Q).eval t) ^ 2| ≤
          (2 * |deriv f x₀| * B 1 + (B 1) ^ 2) * h ^ 2 := fun t ht ↦ by
      have h2 := hQ_pow 1 le_rfl hr0 t ht
      simp only [Nat.mul_one, Nat.add_one_sub_one, pow_one] at h2
      have h3 : h * ((Polynomial.derivative Q).eval t) ^ 2 ≤ (B 1) ^ 2 * h ^ 2 :=
        h2.trans (mul_le_mul_of_nonneg_left (by
          calc h ^ 3 = h ^ 2 * h := by ring
            _ ≤ h ^ 2 * 1 := mul_le_mul_of_nonneg_left hh1 (sq_nonneg h)
            _ = h ^ 2 := mul_one _) (sq_nonneg _))
      calc |2 * deriv f x₀ * (h * (Polynomial.derivative Q).eval t) +
              h * ((Polynomial.derivative Q).eval t) ^ 2|
          ≤ 2 * |deriv f x₀| * |h * (Polynomial.derivative Q).eval t| +
              h * ((Polynomial.derivative Q).eval t) ^ 2 := by
            have habs := abs_add_le
              (2 * deriv f x₀ * (h * (Polynomial.derivative Q).eval t))
              (h * ((Polynomial.derivative Q).eval t) ^ 2)
            rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
              abs_of_nonneg (mul_nonneg hh0.le (sq_nonneg _))] at habs
            exact habs
        _ ≤ 2 * |deriv f x₀| * (B 1 * h ^ 2) + (B 1) ^ 2 * h ^ 2 :=
            add_le_add (mul_le_mul_of_nonneg_left (hQ1_bd t ht) (by positivity)) h3
        _ = (2 * |deriv f x₀| * B 1 + (B 1) ^ 2) * h ^ 2 := by ring
    have hint_le := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hxj_le
      (((continuous_const.mul (continuous_const.mul (Polynomial.continuous _))).add
        (continuous_const.mul ((Polynomial.continuous _).pow 2))).abs.intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _) hpt
    rw [intervalIntegral.integral_const, smul_eq_mul, hlen] at hint_le
    exact hint_le.trans_eq (by ring)
  have hmain_hi : Ihi ≤ (r0 : ℝ) * (∑ ℓ ∈ Finset.Icc 2 r0, (B ℓ) ^ 2) * h ^ 3 := by
    have hterm : ∀ ℓ ∈ Finset.Icc 2 r0,
        ∫ t in x j..x (j + r0), h ^ (2 * ℓ - 1) * ((Polynomial.derivative^[ℓ] (A + Q)).eval t) ^ 2 ≤
          (r0 : ℝ) * (B ℓ) ^ 2 * h ^ 3 := fun ℓ hℓ ↦ by
      have hℓm := Finset.mem_Icc.mp hℓ
      have hpt : ∀ t ∈ Set.Icc (x j) (x (j + r0)),
          h ^ (2 * ℓ - 1) * ((Polynomial.derivative^[ℓ] (A + Q)).eval t) ^ 2 ≤ (B ℓ) ^ 2 * h ^ 3 :=
        fun t ht ↦ by
          rw [iterate_derivative_add, Polynomial.eval_add, hA_hi ℓ hℓm.1, Polynomial.eval_zero,
            zero_add]
          exact hQ_pow ℓ (by omega) hℓm.2 t ht
      have hcont_ℓ : Continuous fun t : ℝ ↦
          h ^ (2 * ℓ - 1) * ((Polynomial.derivative^[ℓ] (A + Q)).eval t) ^ 2 := by fun_prop
      have hint_le := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hxj_le
        (hcont_ℓ.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _) hpt
      rw [intervalIntegral.integral_const, smul_eq_mul, hlen] at hint_le
      have hh4 : h ^ 3 * h ≤ h ^ 3 := mul_le_of_le_one_right (pow_nonneg hh0.le 3) hh1
      have hmul : (r0 : ℝ) * h * ((B ℓ) ^ 2 * h ^ 3) ≤ (r0 : ℝ) * (B ℓ) ^ 2 * h ^ 3 := by
        rw [show (r0 : ℝ) * h * ((B ℓ) ^ 2 * h ^ 3) =
          (r0 : ℝ) * (B ℓ) ^ 2 * (h ^ 3 * h) by ring]
        exact mul_le_mul_of_nonneg_left hh4 (by positivity)
      exact hint_le.trans hmul
    exact (Finset.sum_le_sum hterm).trans_eq (by rw [← Finset.sum_mul, ← Finset.mul_sum])
  have hhi_nn : 0 ≤ Ihi := Finset.sum_nonneg fun ℓ _ ↦
    intervalIntegral.integral_nonneg hxj_le fun _ _ ↦ mul_nonneg (pow_nonneg hh0.le _) (sq_nonneg _)
  have hfull : (1 / (r0 : ℝ)) * (I1 + Ihi) - d0 * h ^ 2 =
      (1 / (r0 : ℝ)) * ((I1 - (r0 : ℝ) * d0 * h ^ 2) + Ihi) := by field_simp [hr0pos.ne']; ring
  have hIcc_split : Finset.Icc 1 r0 = insert 1 (Finset.Icc 2 r0) := by
    ext ℓ; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [localSubSmoothInd_def, jiangShuInd_def, hsplit, show x 1 - x 0 = h by simp [x],
    hIcc_split, Finset.sum_insert (by simp)]
  change |(1 / (r0 : ℝ)) * (I1 + Ihi) - d0 * h ^ 2| ≤ K * h ^ 3
  rw [hfull, abs_mul, abs_of_pos (div_pos one_pos hr0pos)]
  calc (1 / (r0 : ℝ)) * |(I1 - (r0 : ℝ) * d0 * h ^ 2) + Ihi|
      ≤ (1 / (r0 : ℝ)) * (|I1 - (r0 : ℝ) * d0 * h ^ 2| + |Ihi|) :=
        mul_le_mul_of_nonneg_left (abs_add_le _ _) (div_nonneg zero_le_one hr0pos.le)
    _ ≤ (1 / (r0 : ℝ)) * ((r0 : ℝ) * (2 * |deriv f x₀| * B 1 + (B 1) ^ 2) * h ^ 3 +
          (r0 : ℝ) * (∑ ℓ ∈ Finset.Icc 2 r0, (B ℓ) ^ 2) * h ^ 3) := by
        rw [abs_of_nonneg hhi_nn]
        exact mul_le_mul_of_nonneg_left (add_le_add hmain_1 hmain_hi)
          (div_nonneg zero_le_one hr0pos.le)
    _ = K * h ^ 3 := by field_simp [hr0pos.ne']; dsimp [K]; ring

/-- Concrete `C^2` uniform-grid expansion for `localSubSmoothInd`. -/
theorem localSubSmoothInd_uniformGrid_contDiff_expansion {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (x₀ : ℝ) (r r0 : ℕ) (hr0 : 1 ≤ r0) (hr : r0 ≤ r) :
    ∃ K ≥ 0, ∀ {h : ℝ}, 0 < h → h ≤ 1 → ∀ j ≤ r - r0,
      |localSubSmoothInd (fun k : ℕ ↦ x₀ + (k : ℝ) * h)
          (fun k : ℕ ↦ f (x₀ + (k : ℝ) * h)) r0 j - (deriv f x₀) ^ 2 * h ^ 2| ≤
        K * h ^ 3 := by
  have hf1 : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hf' : ContDiff ℝ 1 (deriv f) := by
    have h2 : ((1 + 1 : ℕ) : WithTop ℕ∞) = (2 : WithTop ℕ∞) := by norm_num
    rw [← h2] at hf; exact (contDiff_succ_iff_deriv.mp hf).2.2
  have hf'd : Differentiable ℝ (deriv f) := hf'.differentiable (by norm_num)
  have hcont : ContinuousOn (deriv (deriv f)) (Set.Icc x₀ (x₀ + (r : ℝ))) :=
    (hf'.continuous_deriv le_rfl).continuousOn
  obtain ⟨L, hL⟩ :=
    (isCompact_Icc : IsCompact (Set.Icc x₀ (x₀ + (r : ℝ)))).exists_bound_of_continuousOn hcont
  have hx₀r : x₀ ≤ x₀ + (r : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) r]
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL x₀ ⟨le_rfl, hx₀r⟩)
  obtain ⟨K, hK0, hK⟩ := localSubSmoothInd_uniformGrid_lipschitz_expansion hL0 r r0 hr0 hr
  refine ⟨K, hK0, fun {h} hh0 hh1 j hj ↦ hK hh0 hh1 (fun _ _ ↦ hf1.differentiableAt) ?_ j hj⟩
  intro y hy
  exact (convex_Icc x₀ (x₀ + (r : ℝ))).norm_image_sub_le_of_norm_deriv_le
    (fun _ _ ↦ hf'd.differentiableAt) (fun z hz ↦ hL z hz) ⟨le_rfl, hx₀r⟩
    ⟨hy.1, hy.2.trans (add_le_add_right (mul_le_of_le_one_right (Nat.cast_nonneg r) hh1) x₀)⟩

/-- Discharge of `1 - (IS_{r_0}^{loc} + ε)/(I_r^* + ε) ≤ C₁ h` for `C^2` `f` with
`deriv f x₀ ≠ 0`. -/
theorem one_sub_uwRatio_le_of_contDiff {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) {x₀ : ℝ}
    (hfd : deriv f x₀ ≠ 0) (r r0 : ℕ) (hr0 : 1 ≤ r0) (hr : r0 ≤ r) :
    ∃ C₁ ≥ 0, ∃ h₀ > 0, h₀ ≤ 1 ∧ ∀ {h : ℝ}, 0 < h → h ≤ h₀ → ∀ {ε : ℝ}, 0 ≤ ε →
      let x := fun k : ℕ ↦ x₀ + (k : ℝ) * h
      let u := fun k : ℕ ↦ f (x k)
      0 ≤ minLocalSmoothInd x u r r0 + ε ∧
        minLocalSmoothInd x u r r0 + ε ≤ avgLocalSmoothInd x u r r0 + ε ∧
        0 < avgLocalSmoothInd x u r r0 + ε ∧
        1 - (minLocalSmoothInd x u r r0 + ε) / (avgLocalSmoothInd x u r r0 + ε) ≤ C₁ * h := by
  obtain ⟨K, hK0, hK⟩ := localSubSmoothInd_uniformGrid_contDiff_expansion hf x₀ r r0 hr0 hr
  let d := (deriv f x₀) ^ 2
  have hd : 0 < d := sq_pos_of_ne_zero hfd
  let h₀ := min 1 (d / (2 * K + 1))
  have hh₀ : 0 < h₀ := lt_min one_pos (div_pos hd (by linarith))
  refine ⟨4 * K / d, by positivity, h₀, hh₀, min_le_left _ _, fun {h} hh0 hhh0 {ε} hε ↦ ?_⟩
  have hh1 : h ≤ 1 := hhh0.trans (min_le_left _ _)
  have hKh : K * h ≤ d / 2 := (mul_le_mul_of_nonneg_left (hhh0.trans (min_le_right _ _)) hK0).trans
    (by rw [mul_div_assoc', div_le_div_iff₀ (by linarith) two_pos]; nlinarith)
  let x := fun k : ℕ ↦ x₀ + (k : ℝ) * h
  let u := fun k : ℕ ↦ f (x k)
  have hmin_lo' : d * h ^ 2 - K * h ^ 3 ≤ minLocalSmoothInd x u r r0 := by
    rw [minLocalSmoothInd_def]; split_ifs
    exact Finset.le_inf' _ _ fun j hj ↦ by
      linarith [(abs_sub_le_iff.mp (hK hh0 hh1 j (Finset.mem_Icc.mp hj).2)).2]
  have hmin_lo : (d / 2) * h ^ 2 ≤ minLocalSmoothInd x u r r0 := by
    have hKh3 : K * h ^ 3 ≤ (d / 2) * h ^ 2 := by nlinarith [sq_nonneg h]
    linarith
  have havg_hi : avgLocalSmoothInd x u r r0 ≤ d * h ^ 2 + K * h ^ 3 := by
    rw [avgLocalSmoothInd_def]; split_ifs
    have hpt : ∀ j ∈ Finset.Icc 0 (r - r0), localSubSmoothInd x u r0 j ≤ d * h ^ 2 + K * h ^ 3 :=
      fun j hj ↦ by linarith [(abs_sub_le_iff.mp (hK hh0 hh1 j (Finset.mem_Icc.mp hj).2)).1]
    have hsum := (Finset.sum_le_sum hpt).trans_eq
      (by rw [Finset.sum_const, Nat.card_Icc, Nat.sub_zero, nsmul_eq_mul])
    have hN : (0 : ℝ) < ((r - r0 + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
    exact (mul_le_mul_of_nonneg_left hsum (div_nonneg zero_le_one hN.le)).trans_eq
      (by field_simp [hN.ne'])
  have havg_pos : (d / 2) * h ^ 2 ≤ avgLocalSmoothInd x u r r0 :=
    hmin_lo.trans (minLocalSmoothInd_le_avgLocalSmoothInd x u r r0)
  have havg_eps : 0 < avgLocalSmoothInd x u r r0 + ε :=
    lt_of_lt_of_le (mul_pos (half_pos hd) (sq_pos_of_pos hh0)) (by linarith)
  refine ⟨add_nonneg ((mul_nonneg (half_pos hd).le (sq_nonneg h)).trans hmin_lo) hε,
    by linarith [minLocalSmoothInd_le_avgLocalSmoothInd x u r r0], havg_eps, ?_⟩
  rw [one_sub_div havg_eps.ne']
  calc (avgLocalSmoothInd x u r r0 + ε - (minLocalSmoothInd x u r r0 + ε)) /
        (avgLocalSmoothInd x u r r0 + ε)
      ≤ (2 * K * h ^ 3) / ((d / 2) * h ^ 2) :=
        div_le_div₀ (by positivity) (by linarith) (mul_pos (half_pos hd) (sq_pos_of_pos hh0))
          (by linarith)
    _ = (4 * K / d) * h := by field_simp [hh0.ne', hd.ne']; ring

end UniqueWeight

/-! ### 2. Tuned Weight (`λ`-UW) -/

section TunedWeight

private lemma dslope_exp_pos (z : ℝ) : 0 < dslope Real.exp 0 z := by
  rcases lt_trichotomy z 0 with hz | rfl | hz
  · rw [dslope_of_ne _ hz.ne, slope, sub_zero, Real.exp_zero, vsub_eq_sub, smul_eq_mul,
      ← div_eq_inv_mul]
    exact div_pos_of_neg_of_neg (sub_neg.mpr (Real.exp_lt_one_iff.mpr hz)) hz
  · rw [dslope_same, Real.deriv_exp, Real.exp_zero]; exact one_pos
  · rw [dslope_of_ne _ hz.ne', slope, sub_zero, Real.exp_zero, vsub_eq_sub, smul_eq_mul,
      ← div_eq_inv_mul]
    exact div_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr hz)) hz

private lemma tunedWeight_eq_dslope (lam ω : ℝ) :
    tunedWeight lam ω = ω * dslope Real.exp 0 (lam * ω) / dslope Real.exp 0 lam := by
  by_cases hlam : lam = 0
  · subst hlam; simp [dslope_same, Real.deriv_exp]
  · rw [tunedWeight_of_ne_zero hlam]
    by_cases hω : ω = 0
    · subst hω; simp
    · rw [dslope_of_ne _ (mul_ne_zero hlam hω), dslope_of_ne _ hlam, slope, slope, sub_zero,
        sub_zero, Real.exp_zero, vsub_eq_sub, vsub_eq_sub, smul_eq_mul, smul_eq_mul]
      field_simp [hlam, hω]

/-- Global $C^\infty$ smoothness of `lam ↦ tunedWeight lam ω` on `ℝ` for every `ω : ℝ`. -/
theorem contDiff_tunedWeight_lam (ω : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun lam ↦ tunedWeight lam ω) := by
  have hd : ContDiff ℝ (⊤ : ℕ∞) (dslope Real.exp 0) :=
    ((analyticOnNhd_rexp (u := Set.univ)).dslope 0).contDiff
  rw [show (fun lam ↦ tunedWeight lam ω) = fun lam ↦ ω * dslope Real.exp 0 (lam * ω) /
      dslope Real.exp 0 lam from funext fun l ↦ tunedWeight_eq_dslope l ω]
  exact (contDiff_const.mul (hd.comp (contDiff_id.mul contDiff_const))).div hd
    (fun l ↦ (dslope_exp_pos l).ne')

/-- Strict monotonicity (decreasing) of `lam ↦ tunedWeight lam ω` for `ω ∈ (0, 1)`. -/
theorem strictAnti_tunedWeight_lam {ω : ℝ} (hω : ω ∈ Set.Ioo 0 1) :
    StrictAnti (fun lam ↦ tunedWeight lam ω) := by
  let g : ℝ → ℝ := fun lam ↦ tunedWeight lam ω
  have hcont : Continuous g := (contDiff_tunedWeight_lam ω).continuous
  have hderiv_neg : ∀ lam : ℝ, lam ≠ 0 → deriv g lam < 0 := by
    intro lam hlam
    let f₁ : ℝ → ℝ := fun l ↦ Real.exp (l * ω) - 1
    let f₂ : ℝ → ℝ := fun l ↦ Real.exp l - 1
    have hf₁ : HasDerivAt f₁ (ω * Real.exp (lam * ω)) lam := by
      simpa [f₁, mul_comm] using ((hasDerivAt_id' lam).mul_const ω).exp.sub_const 1
    have hf₂_ne : f₂ lam ≠ 0 := sub_ne_zero.mpr (by simp [hlam])
    have hg_d : HasDerivAt g
        ((ω * Real.exp (lam * ω) * f₂ lam - f₁ lam * Real.exp lam) / (f₂ lam) ^ 2) lam := by
      refine (hf₁.div ((Real.hasDerivAt_exp lam).sub_const 1) hf₂_ne).congr_of_eventuallyEq ?_
      filter_upwards [eventually_ne_nhds hlam] with l hl; exact tunedWeight_of_ne_zero hl ω
    rw [hg_d.deriv]
    have hconv := strictConvexOn_exp.2 (Set.mem_univ lam) (Set.mem_univ 0) hlam
      (sub_pos.mpr hω.2) hω.1 (by ring)
    simp only [smul_eq_mul, mul_zero, add_zero, Real.exp_zero] at hconv
    have hmul := mul_lt_mul_of_pos_left hconv (Real.exp_pos (lam * ω))
    have hlhs : Real.exp (lam * ω) * Real.exp ((1 - ω) * lam) = Real.exp lam := by
      rw [← Real.exp_add]; congr 1; ring
    have hrhs : Real.exp (lam * ω) * ((1 - ω) * Real.exp lam + ω * 1) =
        Real.exp (lam * ω) * Real.exp lam - ω * Real.exp (lam * ω) * Real.exp lam +
          ω * Real.exp (lam * ω) := by ring
    rw [hlhs, hrhs] at hmul
    exact div_neg_of_neg_of_pos (by dsimp [f₁, f₂]; linarith) (sq_pos_of_ne_zero hf₂_ne)
  have hIci := strictAntiOn_of_deriv_neg (convex_Ici 0) hcont.continuousOn
    (fun x hx ↦ hderiv_neg x (by rw [interior_Ici] at hx; exact hx.ne'))
  have hIic := strictAntiOn_of_deriv_neg (convex_Iic 0) hcont.continuousOn
    (fun x hx ↦ hderiv_neg x (by rw [interior_Iic] at hx; exact hx.ne))
  intro a b hab
  rcases le_or_gt 0 a with ha | ha
  · exact hIci ha (ha.trans hab.le) hab
  · rcases le_or_gt b 0 with hb | hb
    · exact hIic ha.le hb hab
    · exact (hIci le_rfl hb.le hb).trans (hIic ha.le le_rfl ha)

/-- Magnetizing limit `tunedWeight lam ω → 0` as `λ → +∞` for `ω ∈ (0, 1)`. -/
theorem tendsto_tunedWeight_atTop {ω : ℝ} (hω : ω ∈ Set.Ioo 0 1) :
    Tendsto (fun lam ↦ tunedWeight lam ω) atTop (𝓝 0) := by
  have heq : (fun lam ↦ tunedWeight lam ω) =ᶠ[atTop]
      fun lam ↦ (Real.exp ((ω - 1) * lam) - Real.exp (-lam)) / (1 - Real.exp (-lam)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
    rw [tunedWeight_of_ne_zero hlam.ne',
      show Real.exp ((ω - 1) * lam) = Real.exp (lam * ω) / Real.exp lam by
        rw [← Real.exp_sub]; congr 1; ring,
      show Real.exp (-lam) = 1 / Real.exp lam by rw [Real.exp_neg, one_div]]
    field_simp [(Real.exp_pos lam).ne']
  have h1 := Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (sub_neg.mpr hω.2))
  have h2 := Real.tendsto_exp_atBot.comp Filter.tendsto_neg_atTop_atBot
  have hdiv : Tendsto (fun lam ↦ (Real.exp ((ω - 1) * lam) - Real.exp (-lam)) /
      (1 - Real.exp (-lam))) atTop (𝓝 ((0 - 0) / (1 - 0))) :=
    (h1.sub h2).div (tendsto_const_nhds.sub h2) (by norm_num)
  rw [sub_zero, sub_zero, zero_div] at hdiv
  exact hdiv.congr' heq.symm

/-- Magnetizing limit `tunedWeight lam ω → 1` as `λ → -∞` for `ω ∈ (0, 1)`. -/
theorem tendsto_tunedWeight_atBot {ω : ℝ} (hω : ω ∈ Set.Ioo 0 1) :
    Tendsto (fun lam ↦ tunedWeight lam ω) atBot (𝓝 1) := by
  have heq : (fun lam ↦ tunedWeight lam ω) =ᶠ[atBot]
      fun lam ↦ (Real.exp (lam * ω) - 1) / (Real.exp lam - 1) := by
    filter_upwards [eventually_lt_atBot (0 : ℝ)] with lam hlam
    exact tunedWeight_of_ne_zero hlam.ne ω
  have h1 := Real.tendsto_exp_atBot.comp (Filter.Tendsto.atBot_mul_const hω.1 tendsto_id)
  have hdiv : Tendsto (fun lam ↦ (Real.exp (lam * ω) - 1) / (Real.exp lam - 1))
      atBot (𝓝 ((0 - 1) / (0 - 1))) :=
    (h1.sub tendsto_const_nhds).div (Real.tendsto_exp_atBot.sub tendsto_const_nhds) (by norm_num)
  rw [zero_sub, div_self (by norm_num)] at hdiv
  exact hdiv.congr' heq.symm

/-- Algebraic decomposition of `tunedWeight lam (1 - δ)` for `lam ≠ 0`. -/
theorem tunedWeight_one_sub {lam : ℝ} (hlam : lam ≠ 0) (δ : ℝ) :
    tunedWeight lam (1 - δ) =
      1 + (Real.exp lam / (Real.exp lam - 1)) * (Real.exp (-lam * δ) - 1) := by
  rw [tunedWeight_of_ne_zero hlam,
    show Real.exp (lam * (1 - δ)) = Real.exp lam * Real.exp (-lam * δ) by
      rw [← Real.exp_add]; congr 1; ring]
  have hden : Real.exp lam - 1 ≠ 0 := sub_ne_zero.mpr (by simp [hlam])
  field_simp [hden]; ring

/-- Accuracy-preservation bound: `|1 - tunedWeight lam (1 - δ)| ≤ C(lam) * |δ|` for `δ ∈ [0, 1]`. -/
theorem abs_one_sub_tunedWeight_one_sub_le {lam δ : ℝ} (hlam : lam ≠ 0) (hδ : δ ∈ Set.Icc 0 1) :
    |1 - tunedWeight lam (1 - δ)| ≤ (|lam| * Real.exp |lam| / |Real.exp lam - 1|) * |δ| := by
  have h1 : 1 - tunedWeight lam (1 - δ) =
      (Real.exp lam - Real.exp (lam * (1 - δ))) / (Real.exp lam - 1) := by
    rw [tunedWeight_of_ne_zero hlam]
    have hden : Real.exp lam - 1 ≠ 0 := sub_ne_zero.mpr (by simp [hlam])
    field_simp [hden]; ring
  have h1d : |1 - δ| ≤ 1 := abs_le.mpr ⟨by linarith [hδ.2], by linarith [hδ.1]⟩
  have hmem : lam * (1 - δ) ∈ Set.Icc (-|lam|) |lam| := abs_le.mp (by
    rw [abs_mul]; exact (mul_le_mul_of_nonneg_left h1d (abs_nonneg _)).trans_eq (mul_one _))
  have hmvt := (convex_Icc (-|lam|) |lam|).norm_image_sub_le_of_norm_deriv_le (f := Real.exp)
    (C := Real.exp |lam|) (fun _ _ ↦ Real.differentiableAt_exp)
    (fun y hy ↦ by
      rw [Real.deriv_exp, Real.norm_eq_abs, abs_of_pos (Real.exp_pos y)]
      exact Real.exp_le_exp.mpr hy.2)
    ⟨neg_abs_le lam, le_abs_self lam⟩ hmem
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_sub_comm,
    show lam * (1 - δ) - lam = -(lam * δ) by ring, abs_neg, abs_mul] at hmvt
  rw [h1, abs_div]
  exact (div_le_div_of_nonneg_right hmvt (abs_nonneg _)).trans_eq (by ring)

end TunedWeight

/-! ### 3. Global Average Weight (`GAW`) and Property 2 -/

section GlobalAverageWeight

/-- Pairwise-squares identity for the harmonic-to-arithmetic ratio denominator. -/
theorem sum_mul_sum_inv_eq_card_sq_add {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (ha : ∀ i ∈ s, a i ≠ 0) :
    (∑ i ∈ s, a i) * (∑ j ∈ s, 1 / a j) =
      (s.card : ℝ) ^ 2 +
        (1 / 2 : ℝ) * ∑ i ∈ s, ∑ j ∈ s, (a i - a j) ^ 2 / (a i * a j) := by
  have hterm : ∀ i ∈ s, ∀ j ∈ s, (a i - a j) ^ 2 / (a i * a j) =
      a i / a j + a j / a i - 2 := fun i hi j hj ↦ by
    have hai := ha i hi; have haj := ha j hj; field_simp [hai, haj]; ring
  have hs1 : ∑ i ∈ s, ∑ j ∈ s, a i / a j = (∑ i ∈ s, a i) * (∑ j ∈ s, 1 / a j) := by
    rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ (mul_one_div _ _).symm
  have hs2 : ∑ i ∈ s, ∑ j ∈ s, a j / a i = (∑ i ∈ s, a i) * (∑ j ∈ s, 1 / a j) := by
    rw [Finset.sum_comm]; exact hs1
  have hsum : ∑ i ∈ s, ∑ j ∈ s, (a i - a j) ^ 2 / (a i * a j) =
      2 * ((∑ i ∈ s, a i) * (∑ j ∈ s, 1 / a j)) - 2 * (s.card : ℝ) ^ 2 := by
    rw [Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ hterm i hi j hj]
    simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [hs1, hs2]; simp [Finset.sum_const, nsmul_eq_mul]; ring
  rw [hsum]; ring

/-- Cauchy–Schwarz / AM–HM bound `(s.card : ℝ)^2 ≤ (∑ i ∈ s, a i) * (∑ j ∈ s, 1 / a j)`. -/
theorem card_sq_le_sum_mul_sum_inv {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (ha : ∀ i ∈ s, 0 < a i) :
    (s.card : ℝ) ^ 2 ≤ (∑ i ∈ s, a i) * (∑ j ∈ s, 1 / a j) := by
  rw [sum_mul_sum_inv_eq_card_sq_add s a fun i hi ↦ (ha i hi).ne']
  have hnn : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (a i - a j) ^ 2 / (a i * a j) :=
    Finset.sum_nonneg fun i hi ↦ Finset.sum_nonneg fun j hj ↦
      div_nonneg (sq_nonneg _) (mul_pos (ha i hi) (ha j hj)).le
  linarith

/-- Discontinuous-stencil bound for `gawRho`. -/
theorem gawRho_discont_le {x u : ℕ → ℝ} {r r0 m : ℕ} {ε A B : ℝ} (hr : r0 ≤ r)
    (hpos : ∀ j ∈ Finset.Icc 0 (r - r0), 0 < localSubSmoothInd x u r0 j + ε)
    {i₀ j₀ : ℕ} (hi₀ : i₀ ∈ Finset.Icc 0 (r - r0)) (hA : localSubSmoothInd x u r0 i₀ + ε ≤ A)
    (hj₀ : j₀ ∈ Finset.Icc 0 (r - r0)) (hB : B ≤ localSubSmoothInd x u r0 j₀ + ε) (hB0 : 0 < B) :
    gawRho x u r r0 m ε ≤ ((r - r0 + 1 : ℕ) : ℝ) ^ 2 * (A / B) ^ m := by
  have hpow_pos : ∀ j ∈ Finset.Icc 0 (r - r0), 0 < (localSubSmoothInd x u r0 j + ε) ^ m :=
    fun j hj ↦ pow_pos (hpos j hj) m
  rw [gawRho_eq_of_pos hr hpow_pos]
  let S := Finset.Icc 0 (r - r0)
  have hsum_ge : B ^ m ≤ ∑ j ∈ S, (localSubSmoothInd x u r0 j + ε) ^ m :=
    (pow_le_pow_left₀ hB0.le hB m).trans
      (Finset.single_le_sum (fun j hj ↦ (hpow_pos j hj).le) hj₀)
  have hinv_ge : 1 / A ^ m ≤ ∑ j ∈ S, 1 / (localSubSmoothInd x u r0 j + ε) ^ m :=
    (one_div_le_one_div_of_le (pow_pos (hpos i₀ hi₀) m)
      (pow_le_pow_left₀ (hpos i₀ hi₀).le hA m)).trans
      (Finset.single_le_sum (fun j hj ↦ div_nonneg zero_le_one (hpow_pos j hj).le) hi₀)
  have hA0 : 0 < A := (hpos i₀ hi₀).trans_le hA
  have hprod_ge : B ^ m / A ^ m ≤
      (∑ j ∈ S, (localSubSmoothInd x u r0 j + ε) ^ m) *
        (∑ j ∈ S, 1 / (localSubSmoothInd x u r0 j + ε) ^ m) :=
    (div_eq_mul_one_div _ _).le.trans (mul_le_mul hsum_ge hinv_ge
      (div_nonneg zero_le_one (pow_pos hA0 m).le) (Finset.sum_nonneg fun j hj ↦ (hpow_pos j hj).le))
  exact (div_le_div_of_nonneg_left (sq_nonneg _) (div_pos (pow_pos hB0 m) (pow_pos hA0 m))
    hprod_ge).trans_eq (by rw [div_div_eq_mul_div, mul_div_assoc, div_pow])

/-- Algebraic bound `gawWeight ρ s₁ s₂ ≤ (s₁ * ρ) ^ s₂` for `ρ ∈ [0, 1]`. -/
theorem gawWeight_le_of_le {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (s₁ s₂ : ℕ) :
    gawWeight ρ s₁ s₂ ≤ ((s₁ : ℝ) * ρ) ^ s₂ := by
  have hbern := bern_one_sub (by linarith : ρ ≤ 2) s₁
  rw [gawWeight_def]
  exact pow_le_pow_left₀ (sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr hρ1) (sub_le_self 1 hρ0)))
    (by linarith) s₂

/-- Discontinuous-stencil bound for `gawWeight`. -/
theorem gawWeight_discont_le {x u : ℕ → ℝ} {r r0 m : ℕ} {ε A B : ℝ} (hr : r0 ≤ r)
    (hpos : ∀ j ∈ Finset.Icc 0 (r - r0), 0 < localSubSmoothInd x u r0 j + ε)
    {i₀ j₀ : ℕ} (hi₀ : i₀ ∈ Finset.Icc 0 (r - r0)) (hA : localSubSmoothInd x u r0 i₀ + ε ≤ A)
    (hj₀ : j₀ ∈ Finset.Icc 0 (r - r0)) (hB : B ≤ localSubSmoothInd x u r0 j₀ + ε) (hB0 : 0 < B)
    (s₁ s₂ : ℕ) :
    gawWeight (gawRho x u r r0 m ε) s₁ s₂ ≤
      ((s₁ : ℝ) * (((r - r0 + 1 : ℕ) : ℝ) ^ 2 * (A / B) ^ m)) ^ s₂ := by
  have hρ := gawRho_mem_Icc x u r r0 m ε
  exact (gawWeight_le_of_le hρ.1 hρ.2 s₁ s₂).trans (pow_le_pow_left₀
    (mul_nonneg (Nat.cast_nonneg s₁) hρ.1)
    (mul_le_mul_of_nonneg_left (gawRho_discont_le hr hpos hi₀ hA hj₀ hB hB0)
      (Nat.cast_nonneg s₁)) s₂)

/-- Counterexample at `s = 1` (`c₁ = 1`): on `u(x) = x^2` with `r = 4, r0 = 2, m = 1, ε = 0`,
`gawRho = 1736 / 2475` is a constant strictly below `1`, refuting `1 - ρ = O(h^2)`. -/
theorem erratum5a_gawRho_sq {h : ℝ} (hh : 0 < h) :
    let x := fun n : ℕ ↦ (n : ℝ) * h
    let u := fun n : ℕ ↦ (x n) ^ 2
    gawRho x u 4 2 1 0 = 1736 / 2475 ∧ 1 - gawRho x u 4 2 1 0 = 739 / 2475 := by
  let x := fun n : ℕ ↦ (n : ℝ) * h
  let u := fun n : ℕ ↦ (x n) ^ 2
  have hpos : ∀ j ∈ Finset.Icc 0 (4 - 2), 0 < (localSubSmoothInd x u 2 j + 0) ^ 1 := fun j _ ↦ by
    rw [pow_one, add_zero]
    have hj := uniformGrid_sq_localSubSmoothInd hh j
    have h0 : 0 < (4 * (j : ℝ) ^ 2 + 8 * (j : ℝ) + 28 / 3) * h ^ 4 := by positivity
    simpa [x, u, hj] using h0
  have hrho : gawRho x u 4 2 1 0 = 1736 / 2475 := by
    rw [gawRho_eq_of_pos (by decide) hpos, show Finset.Icc 0 (4 - 2) = ({0, 1, 2} : Finset ℕ) by
      decide]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, zero_ne_one,
      OfNat.zero_ne_ofNat, or_self, not_false_eq_true, OfNat.one_ne_ofNat, Finset.sum_singleton,
      pow_one, add_zero]
    dsimp only [x, u]
    rw [uniformGrid_sq_localSubSmoothInd hh 0, uniformGrid_sq_localSubSmoothInd hh 1,
      uniformGrid_sq_localSubSmoothInd hh 2]
    field_simp [(pow_pos hh 4).ne']; norm_num
  exact ⟨hrho, by rw [hrho]; norm_num⟩

/-- Counterexample at `s = 0` (`c₀ = 2`): on `u(x) = x + x^2` (`r = 4, r0 = 2, m = 1, ε = 0`),
`1 - gawRho` has exact `Ω(h^2)` lower bound `(16 / 675) * h^2`, refuting `O(h^4)`. -/
theorem erratum5b_gawRho_linear_sq :
    ∃ c > 0, ∀ h ∈ Set.Ioo (0 : ℝ) (1 / 4),
      c * h ^ 2 ≤
        1 - gawRho (fun n : ℕ ↦ (n : ℝ) * h) (fun n : ℕ ↦ (n : ℝ) * h + ((n : ℝ) * h) ^ 2)
          4 2 1 0 := by
  refine ⟨16 / 675, by norm_num, fun h hh ↦ ?_⟩
  let x := fun n : ℕ ↦ (n : ℝ) * h
  let u := fun n : ℕ ↦ (n : ℝ) * h + ((n : ℝ) * h) ^ 2
  have hh0 : 0 < h := hh.1
  have hh1 : h < 1 / 4 := hh.2
  let a : ℕ → ℝ := fun j ↦ localSubSmoothInd x u 2 j
  have hlocal : ∀ j : ℕ, a j =
      h ^ 2 + (4 * (j : ℝ) + 4) * h ^ 3 + (4 * (j : ℝ) ^ 2 + 8 * (j : ℝ) + 28 / 3) * h ^ 4 :=
    fun j ↦ by simpa [a, x, u] using uniformGrid_quad_localSubSmoothInd 1 1 hh0 j
  have ha0 : a 0 = h ^ 2 + 4 * h ^ 3 + (28 / 3 : ℝ) * h ^ 4 := by rw [hlocal 0]; norm_num
  have ha1 : a 1 = h ^ 2 + 8 * h ^ 3 + (64 / 3 : ℝ) * h ^ 4 := by rw [hlocal 1]; norm_num
  have ha2 : a 2 = h ^ 2 + 12 * h ^ 3 + (124 / 3 : ℝ) * h ^ 4 := by rw [hlocal 2]; norm_num
  have ha_pos : ∀ j : ℕ, 0 < a j := fun j ↦ by rw [hlocal j]; positivity
  have ha_lo : ∀ j : ℕ, h ^ 2 ≤ a j := fun j ↦ by
    rw [hlocal j]; linarith [show 0 ≤ (4 * (j : ℝ) + 4) * h ^ 3 +
      (4 * (j : ℝ) ^ 2 + 8 * (j : ℝ) + 28 / 3) * h ^ 4 by positivity]
  have hh3 : h ^ 3 ≤ (1 / 4 : ℝ) * h ^ 2 := by
    calc h ^ 3 = h * h ^ 2 := by ring
      _ ≤ (1 / 4 : ℝ) * h ^ 2 := mul_le_mul_of_nonneg_right hh1.le (sq_nonneg h)
  have hh4 : h ^ 4 ≤ (1 / 16 : ℝ) * h ^ 2 := by
    calc h ^ 4 = h * h ^ 3 := by ring
      _ ≤ (1 / 4 : ℝ) * ((1 / 4 : ℝ) * h ^ 2) := mul_le_mul hh1.le hh3 (by positivity) (by norm_num)
      _ = (1 / 16 : ℝ) * h ^ 2 := by ring
  have ha0_hi : a 0 ≤ 3 * h ^ 2 := by rw [ha0]; linarith [sq_nonneg h]
  have ha1_hi : a 1 ≤ 5 * h ^ 2 := by rw [ha1]; linarith [sq_nonneg h]
  have ha2_hi : a 2 ≤ 7 * h ^ 2 := by rw [ha2]; linarith [sq_nonneg h]
  let S := Finset.Icc 0 (4 - 2)
  have hS : S = ({0, 1, 2} : Finset ℕ) := by decide
  have hpos' : ∀ j ∈ S, 0 < (localSubSmoothInd x u 2 j + 0) ^ 1 := fun j _ ↦ by
    rw [pow_one, add_zero]; exact ha_pos j
  rw [gawRho_eq_of_pos (by decide) hpos']
  let P := (∑ j ∈ S, a j) * (∑ j ∈ S, 1 / a j)
  have hP_id : P = 9 + (1 / 2 : ℝ) * ∑ i ∈ S, ∑ j ∈ S, (a i - a j) ^ 2 / (a i * a j) := by
    have hcard : ((S.card : ℝ) ^ 2) = 9 := by simp [S, Nat.card_Icc]; norm_num
    simpa [P, hcard] using sum_mul_sum_inv_eq_card_sq_add S a fun i _ ↦ (ha_pos i).ne'
  have hP_ge : 9 + (16 / 15 : ℝ) * h ^ 2 ≤ P := by
    have hsub1 := Finset.single_le_sum (f := fun j ↦ (a 1 - a j) ^ 2 / (a 1 * a j))
      (fun j _ ↦ div_nonneg (sq_nonneg _) (mul_pos (ha_pos 1) (ha_pos j)).le)
      (Finset.mem_Icc.mpr (by omega) : (0 : ℕ) ∈ S)
    have hsub0 := Finset.single_le_sum (f := fun j ↦ (a 0 - a j) ^ 2 / (a 0 * a j))
      (fun j _ ↦ div_nonneg (sq_nonneg _) (mul_pos (ha_pos 0) (ha_pos j)).le)
      (Finset.mem_Icc.mpr (by omega) : (1 : ℕ) ∈ S)
    have hsum_split : ∑ i ∈ S, ∑ j ∈ S, (a i - a j) ^ 2 / (a i * a j) =
        (∑ j ∈ S, (a 0 - a j) ^ 2 / (a 0 * a j)) +
          ((∑ j ∈ S, (a 1 - a j) ^ 2 / (a 1 * a j)) +
            ∑ j ∈ S, (a 2 - a j) ^ 2 / (a 2 * a j)) := by
      rw [hS]; simp [Finset.sum_insert]
    have h2nn : 0 ≤ ∑ j ∈ S, (a 2 - a j) ^ 2 / (a 2 * a j) :=
      Finset.sum_nonneg fun j _ ↦ div_nonneg (sq_nonneg _) (mul_pos (ha_pos 2) (ha_pos j)).le
    have hterm_ge : (16 / 15 : ℝ) * h ^ 2 ≤ (a 1 - a 0) ^ 2 / (a 1 * a 0) := by
      have hnum : (4 * h ^ 3) ^ 2 ≤ (a 1 - a 0) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by rw [ha1, ha0]; linarith [pow_pos hh0 4]) 2
      have hden : a 1 * a 0 ≤ (5 * h ^ 2) * (3 * h ^ 2) :=
        mul_le_mul ha1_hi ha0_hi (ha_pos 0).le (by positivity)
      calc (16 / 15 : ℝ) * h ^ 2 = (4 * h ^ 3) ^ 2 / ((5 * h ^ 2) * (3 * h ^ 2)) := by
            field_simp [hh0.ne']; ring
        _ ≤ (a 1 - a 0) ^ 2 / (a 1 * a 0) :=
            div_le_div₀ (by positivity) hnum (mul_pos (ha_pos 1) (ha_pos 0)) hden
    have ht01 : (a 0 - a 1) ^ 2 / (a 0 * a 1) = (a 1 - a 0) ^ 2 / (a 1 * a 0) := by ring
    linarith
  have hP_le : P ≤ 45 := by
    have hsum_le : ∑ j ∈ S, a j ≤ 15 * h ^ 2 := by
      rw [hS]; simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, zero_ne_one,
        OfNat.zero_ne_ofNat, or_self, not_false_eq_true, OfNat.one_ne_ofNat, Finset.sum_singleton]
      linarith
    have hinv_le : ∑ j ∈ S, 1 / a j ≤ 3 / h ^ 2 := by
      rw [hS]; simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, zero_ne_one,
        OfNat.zero_ne_ofNat, or_self, not_false_eq_true, OfNat.one_ne_ofNat, Finset.sum_singleton]
      have h3 : 1 / h ^ 2 + (1 / h ^ 2 + 1 / h ^ 2) = 3 / h ^ 2 := by ring
      linarith [one_div_le_one_div_of_le (sq_pos_of_pos hh0) (ha_lo 0),
        one_div_le_one_div_of_le (sq_pos_of_pos hh0) (ha_lo 1),
        one_div_le_one_div_of_le (sq_pos_of_pos hh0) (ha_lo 2)]
    calc P ≤ (15 * h ^ 2) * (3 / h ^ 2) := mul_le_mul hsum_le hinv_le
          (Finset.sum_nonneg fun j _ ↦ div_nonneg zero_le_one (ha_pos j).le) (by positivity)
      _ = 45 := by field_simp [hh0.ne']; norm_num
  have hP_pos : 0 < P := lt_of_lt_of_le (by positivity) hP_ge
  have hrho_eq : ((4 - 2 + 1 : ℕ) : ℝ) ^ 2 /
      ((∑ j ∈ S, (localSubSmoothInd x u 2 j + 0) ^ 1) *
        (∑ j ∈ S, 1 / (localSubSmoothInd x u 2 j + 0) ^ 1)) = 9 / P := by
    simp only [pow_one, add_zero]
    rw [show ((4 - 2 + 1 : ℕ) : ℝ) ^ 2 = 9 by norm_num]
  rw [hrho_eq, one_sub_div hP_pos.ne']
  have hnum_ge : (16 / 15 : ℝ) * h ^ 2 ≤ P - 9 := by linarith
  calc (16 / 675 : ℝ) * h ^ 2 = ((16 / 15 : ℝ) * h ^ 2) / 45 := by ring
    _ ≤ (P - 9) / P := div_le_div₀ (by linarith [sq_nonneg h]) hnum_ge hP_pos hP_le

/-- Smooth-regime bound for `1 - gawRho`: when all `a_j = I_{r_0, j} + ε` satisfy
`c₀ (1 - K h) ≤ a_j ≤ c₀ (1 + K h)` with `0 < c₀` and `K h ≤ 1/2`, we have
`1 - gawRho ≤ 2 m^2 9^m K^2 h^2`. -/
theorem one_sub_gawRho_smooth_le {x u : ℕ → ℝ} {r r0 m : ℕ} {ε c₀ K h : ℝ} (hr : r0 ≤ r)
    (hc₀ : 0 < c₀) (hKh1 : K * h ≤ 1 / 2)
    (hbound : ∀ j ∈ Finset.Icc 0 (r - r0),
      c₀ * (1 - K * h) ≤ localSubSmoothInd x u r0 j + ε ∧
        localSubSmoothInd x u r0 j + ε ≤ c₀ * (1 + K * h)) :
    1 - gawRho x u r r0 m ε ≤ 2 * (m : ℝ) ^ 2 * (9 : ℝ) ^ m * K ^ 2 * h ^ 2 := by
  let S := Finset.Icc 0 (r - r0)
  let N : ℝ := ((r - r0 + 1 : ℕ) : ℝ)
  have hN_card : (S.card : ℝ) = N := by simp [S, N, Nat.card_Icc]
  have hN_pos : 0 < N := Nat.cast_pos.mpr (Nat.succ_pos _)
  let z : ℕ → ℝ := fun j ↦ (localSubSmoothInd x u r0 j + ε) / c₀
  have hz1 : ∀ j ∈ S, 1 - K * h ≤ z j ∧ z j ≤ 1 + K * h := fun j hj ↦
    ⟨(le_div_iff₀ hc₀).mpr (by linarith [(hbound j hj).1]),
      (div_le_iff₀ hc₀).mpr (by linarith [(hbound j hj).2])⟩
  have hz_bnd : ∀ j ∈ S, 1 / 2 ≤ z j ∧ z j ≤ 3 / 2 := fun j hj ↦
    ⟨by linarith [(hz1 j hj).1], by linarith [(hz1 j hj).2]⟩
  have hpos : ∀ j ∈ S, 0 < (localSubSmoothInd x u r0 j + ε) ^ m := fun j hj ↦
    pow_pos (by have := (hz_bnd j hj).1; rw [le_div_iff₀ hc₀] at this; linarith) m
  rw [gawRho_eq_of_pos hr hpos]
  let a : ℕ → ℝ := fun j ↦ (localSubSmoothInd x u r0 j + ε) ^ m
  let P := (∑ j ∈ S, a j) * (∑ j ∈ S, 1 / a j)
  have hP_id : P = N ^ 2 + (1 / 2 : ℝ) * ∑ i ∈ S, ∑ j ∈ S, (a i - a j) ^ 2 / (a i * a j) := by
    rw [← hN_card]; exact sum_mul_sum_inv_eq_card_sq_add S a fun i hi ↦ (hpos i hi).ne'
  have hP_ge : N ^ 2 ≤ P := by
    rw [hP_id]
    have hnn : 0 ≤ ∑ i ∈ S, ∑ j ∈ S, (a i - a j) ^ 2 / (a i * a j) :=
      Finset.sum_nonneg fun i hi ↦ Finset.sum_nonneg fun j hj ↦
        div_nonneg (sq_nonneg _) (mul_pos (hpos i hi) (hpos j hj)).le
    linarith
  have hP_pos : 0 < P := lt_of_lt_of_le (sq_pos_of_pos hN_pos) hP_ge
  have hterm : ∀ i ∈ S, ∀ j ∈ S,
      (a i - a j) ^ 2 / (a i * a j) ≤ 4 * (m : ℝ) ^ 2 * (9 : ℝ) ^ m * K ^ 2 * h ^ 2 := by
    intro i hi j hj
    have hscaled : (a i - a j) ^ 2 / (a i * a j) = ((z i) ^ m - (z j) ^ m) ^ 2 /
        ((z i) ^ m * (z j) ^ m) := by
      have hzi : a i = c₀ ^ m * (z i) ^ m := by
        dsimp [a, z]; rw [← mul_pow]; congr 1; field_simp [hc₀.ne']
      have hzj : a j = c₀ ^ m * (z j) ^ m := by
        dsimp [a, z]; rw [← mul_pow]; congr 1; field_simp [hc₀.ne']
      rw [hzi, hzj]; field_simp [pow_ne_zero m hc₀.ne']
    rw [hscaled]
    have hdiff_z : |z i - z j| ≤ 2 * (K * h) :=
      abs_le.mpr ⟨by linarith [(hz1 i hi).1, (hz1 j hj).2],
        by linarith [(hz1 i hi).2, (hz1 j hj).1]⟩
    have hsum_le : |∑ k ∈ Finset.range m, (z i) ^ k * (z j) ^ (m - 1 - k)| ≤
        (m : ℝ) * (3 / 2 : ℝ) ^ m := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hk_le : ∀ k ∈ Finset.range m, |(z i) ^ k * (z j) ^ (m - 1 - k)| ≤ (3 / 2 : ℝ) ^ m := by
        intro k hk
        have hk' : k + (m - 1 - k) ≤ m := by have := Finset.mem_range.mp hk; omega
        rw [abs_of_nonneg (mul_nonneg (pow_nonneg (by linarith [(hz_bnd i hi).1]) _)
          (pow_nonneg (by linarith [(hz_bnd j hj).1]) _))]
        calc (z i) ^ k * (z j) ^ (m - 1 - k)
            ≤ (3 / 2 : ℝ) ^ k * (3 / 2 : ℝ) ^ (m - 1 - k) :=
              mul_le_mul (pow_le_pow_left₀ (by linarith [(hz_bnd i hi).1]) (hz_bnd i hi).2 k)
                (pow_le_pow_left₀ (by linarith [(hz_bnd j hj).1]) (hz_bnd j hj).2 (m - 1 - k))
                (pow_nonneg (by linarith [(hz_bnd j hj).1]) _) (by positivity)
          _ = (3 / 2 : ℝ) ^ (k + (m - 1 - k)) := (pow_add _ _ _).symm
          _ ≤ (3 / 2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hk'
      exact (Finset.sum_le_sum hk_le).trans_eq
        (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])
    have hnum_bd : |(z i) ^ m - (z j) ^ m| ≤ 2 * (m : ℝ) * (3 / 2 : ℝ) ^ m * (K * h) := by
      rw [← geom_sum₂_mul (z i) (z j) m, abs_mul]
      exact (mul_le_mul hsum_le hdiff_z (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have hnum_sq : ((z i) ^ m - (z j) ^ m) ^ 2 ≤ (2 * (m : ℝ) * (3 / 2 : ℝ) ^ m * (K * h)) ^ 2 := by
      rw [← sq_abs ((z i) ^ m - (z j) ^ m)]; exact pow_le_pow_left₀ (abs_nonneg _) hnum_bd 2
    have hden_ge : (1 / 4 : ℝ) ^ m ≤ (z i) ^ m * (z j) ^ m := by
      have hq : (1 / 4 : ℝ) ^ m = (1 / 2 : ℝ) ^ m * (1 / 2 : ℝ) ^ m := by
        rw [← mul_pow]; norm_num
      have hmul : (1 / 2 : ℝ) ^ m * (1 / 2 : ℝ) ^ m ≤ (z i) ^ m * (z j) ^ m :=
        mul_le_mul (pow_le_pow_left₀ (by norm_num) (hz_bnd i hi).1 m)
          (pow_le_pow_left₀ (by norm_num) (hz_bnd j hj).1 m) (by positivity)
          (pow_nonneg (by linarith [(hz_bnd i hi).1]) m)
      exact hq.trans_le hmul
    calc ((z i) ^ m - (z j) ^ m) ^ 2 / ((z i) ^ m * (z j) ^ m)
        ≤ (2 * (m : ℝ) * (3 / 2 : ℝ) ^ m * (K * h)) ^ 2 / (1 / 4 : ℝ) ^ m :=
          div_le_div₀ (by positivity) hnum_sq (by positivity) hden_ge
      _ = 4 * (m : ℝ) ^ 2 * ((9 / 4 : ℝ) ^ m / (1 / 4 : ℝ) ^ m) * K ^ 2 * h ^ 2 := by
          rw [mul_pow, mul_pow, mul_pow, mul_pow, pow_right_comm (3 / 2 : ℝ) m 2]; norm_num; ring
      _ = 4 * (m : ℝ) ^ 2 * (9 : ℝ) ^ m * K ^ 2 * h ^ 2 := by rw [← div_pow]; norm_num
  have hsum_le : ∑ i ∈ S, ∑ j ∈ S, (a i - a j) ^ 2 / (a i * a j) ≤
      N ^ 2 * (4 * (m : ℝ) ^ 2 * (9 : ℝ) ^ m * K ^ 2 * h ^ 2) :=
    (Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun j hj ↦ hterm i hi j hj).trans_eq
      (by simp [Finset.sum_const, nsmul_eq_mul, hN_card]; ring)
  have hP_sub : P - N ^ 2 ≤ N ^ 2 * (2 * (m : ℝ) ^ 2 * (9 : ℝ) ^ m * K ^ 2 * h ^ 2) := by
    rw [hP_id, add_sub_cancel_left]
    exact (mul_le_mul_of_nonneg_left hsum_le (by norm_num)).trans_eq (by ring)
  change 1 - N ^ 2 / P ≤ _
  rw [one_sub_div hP_pos.ne']
  calc (P - N ^ 2) / P ≤ (P - N ^ 2) / N ^ 2 :=
        div_le_div_of_nonneg_left (sub_nonneg.mpr hP_ge) (sq_pos_of_pos hN_pos) hP_ge
    _ ≤ (N ^ 2 * (2 * (m : ℝ) ^ 2 * (9 : ℝ) ^ m * K ^ 2 * h ^ 2)) / N ^ 2 :=
        div_le_div_of_nonneg_right hP_sub (sq_nonneg N)
    _ = 2 * (m : ℝ) ^ 2 * (9 : ℝ) ^ m * K ^ 2 * h ^ 2 :=
        mul_div_cancel_left₀ _ (sq_pos_of_pos hN_pos).ne'

/-- Algebraic smooth-regime bound for `gawWeight`: `1 - gawWeight ρ s₁ s₂ ≤ s₂ * (1 - ρ) ^ s₁`. -/
theorem one_sub_gawWeight_le {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (s₁ s₂ : ℕ) :
    1 - gawWeight ρ s₁ s₂ ≤ (s₂ : ℝ) * (1 - ρ) ^ s₁ := by
  have hpow : (1 - ρ) ^ s₁ ≤ 1 := pow_le_one₀ (sub_nonneg.mpr hρ1) (sub_le_self 1 hρ0)
  have hbern := bern_one_sub (by linarith : (1 - ρ) ^ s₁ ≤ 2) s₂
  rw [gawWeight_def]; linarith

/-- Smooth-regime bound for `gawWeight` under multiplicative substencil variation bounds. -/
theorem one_sub_gawWeight_smooth_le {x u : ℕ → ℝ} {r r0 m : ℕ} {ε c₀ K h : ℝ} (hr : r0 ≤ r)
    (hc₀ : 0 < c₀) (hKh1 : K * h ≤ 1 / 2)
    (hbound : ∀ j ∈ Finset.Icc 0 (r - r0),
      c₀ * (1 - K * h) ≤ localSubSmoothInd x u r0 j + ε ∧
        localSubSmoothInd x u r0 j + ε ≤ c₀ * (1 + K * h))
    (s₁ s₂ : ℕ) :
    1 - gawWeight (gawRho x u r r0 m ε) s₁ s₂ ≤
      (s₂ : ℝ) * (2 * (m : ℝ) ^ 2 * (9 : ℝ) ^ m * K ^ 2 * h ^ 2) ^ s₁ := by
  have hρ := gawRho_mem_Icc x u r r0 m ε
  exact (one_sub_gawWeight_le hρ.1 hρ.2 s₁ s₂).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (sub_nonneg.mpr hρ.2) (one_sub_gawRho_smooth_le hr hc₀ hKh1 hbound) s₁)
    (Nat.cast_nonneg s₂))

/-- Discharge of the repaired smooth `GAW` rates `1 - ρ ≤ O(h^2)` and `1 - ω ≤ O(h^{2 s₁})`
for any `C^2` function with `deriv f x₀ ≠ 0` and any `ε ≥ 0`. -/
theorem one_sub_gawWeight_contDiff_le {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) {x₀ : ℝ}
    (hfd : deriv f x₀ ≠ 0) (r r0 m s₁ s₂ : ℕ) (hr0 : 1 ≤ r0) (hr : r0 ≤ r) :
    ∃ C_ρ ≥ 0, ∃ h₀ > 0, h₀ ≤ 1 ∧ ∀ {h : ℝ}, 0 < h → h ≤ h₀ → ∀ {ε : ℝ}, 0 ≤ ε →
      let x := fun k : ℕ ↦ x₀ + (k : ℝ) * h
      let u := fun k : ℕ ↦ f (x k)
      1 - gawRho x u r r0 m ε ≤ C_ρ * h ^ 2 ∧
        1 - gawWeight (gawRho x u r r0 m ε) s₁ s₂ ≤ (s₂ : ℝ) * (C_ρ * h ^ 2) ^ s₁ := by
  obtain ⟨K, hK0, hK⟩ := localSubSmoothInd_uniformGrid_contDiff_expansion hf x₀ r r0 hr0 hr
  let d := (deriv f x₀) ^ 2
  have hd : 0 < d := sq_pos_of_ne_zero hfd
  let K₁ := K / d
  have hK₁ : 0 ≤ K₁ := div_nonneg hK0 hd.le
  let h₀ := min 1 ((1 / 2 : ℝ) / (K₁ + 1))
  have hh₀ : 0 < h₀ := lt_min one_pos (div_pos (by norm_num) (by linarith))
  refine ⟨2 * (m : ℝ) ^ 2 * (9 : ℝ) ^ m * K₁ ^ 2, by positivity, h₀, hh₀, min_le_left _ _,
    fun {h} hh0 hhh0 {ε} hε ↦ ?_⟩
  have hh1 : h ≤ 1 := hhh0.trans (min_le_left _ _)
  have hKh1 : K₁ * h ≤ 1 / 2 := by
    calc K₁ * h ≤ K₁ * ((1 / 2 : ℝ) / (K₁ + 1)) :=
          mul_le_mul_of_nonneg_left (hhh0.trans (min_le_right _ _)) hK₁
      _ ≤ (K₁ + 1) * ((1 / 2 : ℝ) / (K₁ + 1)) := by gcongr; linarith
      _ = 1 / 2 := by field_simp [show K₁ + 1 ≠ 0 by linarith]
  let x := fun k : ℕ ↦ x₀ + (k : ℝ) * h
  let u := fun k : ℕ ↦ f (x k)
  let c₀ := d * h ^ 2 + ε
  have hc₀ : 0 < c₀ := lt_of_lt_of_le (mul_pos hd (sq_pos_of_pos hh0)) (by linarith)
  have hbound : ∀ j ∈ Finset.Icc 0 (r - r0),
      c₀ * (1 - K₁ * h) ≤ localSubSmoothInd x u r0 j + ε ∧
        localSubSmoothInd x u r0 j + ε ≤ c₀ * (1 + K₁ * h) := fun j hj ↦ by
    have hKj := abs_sub_le_iff.mp (hK hh0 hh1 j (Finset.mem_Icc.mp hj).2)
    have hKh3 : K * h ^ 3 ≤ c₀ * (K₁ * h) := by
      have h1 : K * h ^ 3 = (K₁ * h) * (d * h ^ 2) := by dsimp [K₁]; field_simp [hd.ne']
      have h2 : (K₁ * h) * (d * h ^ 2) ≤ (K₁ * h) * (d * h ^ 2 + ε) :=
        mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hK₁ hh0.le)
      linarith
    exact ⟨by linarith [hKj.2], by linarith [hKj.1]⟩
  exact ⟨one_sub_gawRho_smooth_le hr hc₀ hKh1 hbound,
    one_sub_gawWeight_smooth_le hr hc₀ hKh1 hbound s₁ s₂⟩

end GlobalAverageWeight

end Papers.arxiv_2501_17106
