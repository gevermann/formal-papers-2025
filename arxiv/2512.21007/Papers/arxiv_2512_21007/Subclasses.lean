module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milutin Obradović, Nikola Tuneski,
   "Toeplitz and symmetric Toeplitz determinants for inverse functions of certain classes of
   univalent functions", arXiv:2512.21007 (v1), https://arxiv.org/abs/2512.21007v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Papers.arxiv_2512_21007.GeneralClass
public import Papers.arxiv_2512_21007.ProkhorovSzynal

import PaperLib.Analysis.UnivalentFunctions.SchwarzCoeff
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Inverse Symmetric Toeplitz Determinants on $\mathcal{R}$, $\mathcal{S}^\star$, and $\mathcal{C}$

This module formalizes the sharp inverse Taylor coefficient bounds and symmetric Toeplitz
determinant estimates for the bounded-turning subclass $\mathcal{R}$
(`Complex.IsNoshiroWarschawski`), the starlike subclass $\mathcal{S}^\star$
(`Complex.IsStarlikeUnivalent`), and the convex subclass $\mathcal{C}$
(`Complex.IsConvexAnalytic`) under standard Lean axioms for Milutin Obradović and Nikola Tuneski,
*"Toeplitz and symmetric Toeplitz determinants for inverse functions of certain classes of univalent
functions"* (`arXiv:2512.21007v1`, Section 3), working directly on `Complex.taylorCoeffZero`,
`Complex.taylorSymmToeplitzDet`, and `Function.invFunOn f (Metric.ball 0 1)`:

* **Bounded-turning subclass $\mathcal{R}$**: sharp inverse Taylor coefficient bounds
  $|A_2| \le 1$, $|A_3| \le 4/3$, and $|A_4| \le 13/6$; sharp symmetric Toeplitz determinant
  bounds $|T^s_{2,2}(f^{-1})| \le 25/9$, $|T^s_{2,3}(f^{-1})| \le 233/36$,
  $|T^s_{3,2}(f^{-1})| \le 817/108$, and $|T^s_{3,1}(f^{-1})| \le 35/9$; and simultaneous
  sharpness on the extremal function $f(z) = -z + 2 i \log(1 - i z)$ (`extremalBoundedTurning`)
  satisfying $f'(z) = (1 + i z) / (1 - i z)$.
* **Starlike subclass $\mathcal{S}^\star$**: sharp inverse Taylor coefficient bounds $|A_2| \le 2$,
  $|A_3| \le 5$, and $|A_4| \le 14$ proved directly from the Prokhorov–Szynal Schwarz-function
  inequality under standard Lean axioms; sharp symmetric Toeplitz determinant bounds
  $|T^s_{2,2}(f^{-1})| \le 29$, $|T^s_{2,3}(f^{-1})| \le 221$, $|T^s_{3,2}(f^{-1})| \le 416$, and
  $|T^s_{3,1}(f^{-1})| \le 24$; and simultaneous sharpness on $f_2(z) = z / (1 - i z)^2$
  (`extremalF2`).
* **Convex subclass $\mathcal{C}$**: sharp inverse Taylor coefficient bounds $|A_2| \le 1$,
  $|A_3| \le 1$, and $|A_4| \le 1$; sharp symmetric Toeplitz determinant bounds
  $|T^s_{2,2}(f^{-1})| \le 2$, $|T^s_{2,3}(f^{-1})| \le 2$, $|T^s_{3,2}(f^{-1})| \le 4$, and
  $|T^s_{3,1}(f^{-1})| \le 4$; and simultaneous sharpness on $f(z) = z / (1 - i z)$
  (`extremalConvex`).

## Main declarations

All declarations below reside in `namespace Papers.arxiv_2512_21007`:

* `norm_taylorCoeffZero_invFunOn_two_le_of_isNoshiroWarschawski`,
  `norm_taylorCoeffZero_invFunOn_three_le_of_isNoshiroWarschawski`,
  `norm_taylorCoeffZero_invFunOn_four_le_of_isNoshiroWarschawski`,
  `theorem3_symmToeplitzDet_invFunOn_of_isNoshiroWarschawski`,
  `norm_taylorSymmToeplitzDet_three_one_invFunOn_le_of_isNoshiroWarschawski`: inverse coefficient
  and symmetric Toeplitz bounds on $\mathcal{R}$.
* `extremalBoundedTurning`, `deriv_extremalBoundedTurning`,
  `isNoshiroWarschawski_extremalBoundedTurning`,
  `extremalBoundedTurning_symmToeplitzDet_invFunOn_sharp`,
  `extremalBoundedTurning_symmToeplitzDet_three_one_gt`,
  `extremalBoundedTurning_symmToeplitzDet_three_two_gt`: extremal witness on $\mathcal{R}$ and
  simultaneous sharpness equalities.
* `norm_taylorCoeffZero_invFunOn_two_le_of_isStarlikeUnivalent`,
  `norm_taylorCoeffZero_invFunOn_three_le_of_isStarlikeUnivalent`,
  `norm_taylorCoeffZero_invFunOn_four_le_of_isStarlikeUnivalent`,
  `theorem4_symmToeplitzDet_invFunOn_of_isStarlikeUnivalent`,
  `norm_taylorSymmToeplitzDet_three_one_invFunOn_le_of_isStarlikeUnivalent`,
  `isStarlikeUnivalent_extremalF2`, `norm_taylorSymmToeplitzDet_three_two_invFunOn_extremalF2`:
  inverse coefficient bounds, symmetric Toeplitz bounds, and sharpness on $\mathcal{S}^\star$.
* `norm_taylorCoeffZero_invFunOn_two_le_of_isConvexAnalytic`,
  `norm_taylorCoeffZero_invFunOn_three_le_of_isConvexAnalytic`,
  `norm_taylorCoeffZero_invFunOn_four_le_of_isConvexAnalytic`,
  `theorem5_symmToeplitzDet_invFunOn_of_isConvexAnalytic`,
  `norm_taylorSymmToeplitzDet_three_one_invFunOn_le_of_isConvexAnalytic`, `extremalConvex`,
  `isConvexAnalytic_extremalConvex`, `extremalConvex_symmToeplitzDet_invFunOn_sharp`: inverse
  coefficient bounds, symmetric Toeplitz bounds, and extremal witness on $\mathcal{C}$.

## Source correspondence

In `MONT-2025-6-v1.tex` (Section 3, lines 415–669):

* Remark on `(c)` cases in Theorems C, D, and E (lines 420, 432, 444, 451):
  `norm_taylorSymmToeplitzDet_three_one_invFunOn_le_of_isNoshiroWarschawski`,
  `extremalBoundedTurning_symmToeplitzDet_three_one_gt`,
  `norm_taylorSymmToeplitzDet_three_one_invFunOn_le_of_isStarlikeUnivalent`,
  `norm_taylorSymmToeplitzDet_three_one_invFunOn_le_of_isConvexAnalytic`.
* Theorem 3 and `\label{eq-10}` (lines 458–534):
  `norm_taylorCoeffZero_invFunOn_two_le_of_isNoshiroWarschawski`,
  `norm_taylorCoeffZero_invFunOn_three_le_of_isNoshiroWarschawski`,
  `norm_taylorCoeffZero_invFunOn_four_le_of_isNoshiroWarschawski`,
  `norm_taylorSymmToeplitzDet_two_two_invFunOn_le_of_isNoshiroWarschawski`,
  `norm_taylorSymmToeplitzDet_two_three_invFunOn_le_of_isNoshiroWarschawski`,
  `norm_taylorSymmToeplitzDet_three_two_invFunOn_le_of_isNoshiroWarschawski`,
  `theorem3_symmToeplitzDet_invFunOn_of_isNoshiroWarschawski`, `extremalBoundedTurning`,
  `deriv_extremalBoundedTurning`, `isNoshiroWarschawski_extremalBoundedTurning`,
  `extremalBoundedTurning_symmToeplitzDet_invFunOn_sharp`.
* Theorem 4 and `\label{eq-13}` (lines 540–606):
  `norm_taylorCoeffZero_invFunOn_two_le_of_isStarlikeUnivalent`,
  `norm_taylorCoeffZero_invFunOn_three_le_of_isStarlikeUnivalent`,
  `norm_taylorCoeffZero_invFunOn_four_le_of_isStarlikeUnivalent`,
  `norm_taylorCoeffZero_invFunOn_extremalF2_two`,
  `norm_taylorCoeffZero_invFunOn_extremalF2_three`,
  `norm_taylorCoeffZero_invFunOn_extremalF2_four`,
  `norm_taylorSymmToeplitzDet_two_two_invFunOn_le_of_isStarlikeUnivalent`,
  `norm_taylorSymmToeplitzDet_two_three_invFunOn_le_of_isStarlikeUnivalent`,
  `norm_taylorSymmToeplitzDet_three_two_invFunOn_le_of_isStarlikeUnivalent`,
  `theorem4_symmToeplitzDet_invFunOn_of_isStarlikeUnivalent`, `isStarlikeUnivalent_extremalF2`,
  `norm_taylorSymmToeplitzDet_three_two_invFunOn_extremalF2`,
  `extremalF2_symmToeplitzDet_invFunOn_sharp`.
* Theorem 5 and `\label{eq-16}` (lines 612–668):
  `norm_taylorCoeffZero_invFunOn_two_le_of_isConvexAnalytic`,
  `norm_taylorCoeffZero_invFunOn_three_le_of_isConvexAnalytic`,
  `norm_taylorCoeffZero_invFunOn_four_le_of_isConvexAnalytic`,
  `norm_taylorSymmToeplitzDet_two_two_invFunOn_le_of_isConvexAnalytic`,
  `norm_taylorSymmToeplitzDet_two_three_invFunOn_le_of_isConvexAnalytic`,
  `norm_taylorSymmToeplitzDet_three_two_invFunOn_le_of_isConvexAnalytic`,
  `theorem5_symmToeplitzDet_invFunOn_of_isConvexAnalytic`, `extremalConvex`,
  `deriv_extremalConvex`, `isConvexAnalytic_extremalConvex`,
  `extremalConvex_symmToeplitzDet_invFunOn_sharp`.

## Formalization Notes

* **`arXiv:2512.21007v1`, Section 3, Theorem C(c) remark (lines 420 and 451)**: Line 451 remarks
  that cases `(c)` in Theorems C, D, and E hold; in Theorem C(c) (line 420), the decimal `3.88` is
  a two-decimal downward truncation of the sharp rational bound $\frac{35}{9} = 3.888\ldots$ on
  $\mathcal{R}$ (`norm_taylorSymmToeplitzDet_three_one_invFunOn_le_of_isNoshiroWarschawski`,
  `extremalBoundedTurning_symmToeplitzDet_three_one_gt`), whereas `24` on $\mathcal{S}^\star$ and
  `4` on $\mathcal{C}$ are exact.
* **`arXiv:2512.21007v1`, Section 3, Theorem 3(iii) (`\label{25-th-3}`, line 463)**: The exact
  rational bound $|T^s_{3,2}(f^{-1})| \le \frac{817}{108}$ derived on line 529 holds and is sharp
  (`norm_taylorSymmToeplitzDet_three_two_invFunOn_le_of_isNoshiroWarschawski`,
  `norm_taylorSymmToeplitzDet_three_two_invFunOn_extremalBoundedTurning`), whereas the
  parenthetical decimal expansion `= 7.5448...` printed on line 463 is a typographical digit
  transposition for `7.5648...` (since $\frac{817}{108} = 7.5648148\ldots > 7.55$; see
  `extremalBoundedTurning_symmToeplitzDet_three_two_gt`).
* **`arXiv:2512.21007v1`, Section 3, proof of Theorem 4 (`\label{25-th-4}`, lines 568 and 591)**:
  The intermediate Schwarz-coefficient formulas print $-\frac{10}{3} c_1 c_2$ in $A_4$ (line 568)
  and $+\frac{35}{3} c_1 c_2$ in $A_2^2 - 2 A_3^2 + A_2 A_4$ (line 591) in place of the exact
  coefficients $-10 c_1 c_2$ and $+5 c_1 c_2$ (`exists_starlike_eq12_counterexample` in
  `ProkhorovSzynal.lean` and `exists_starlike_symmToeplitz_factor_counterexample` below). With the
  exact coefficients, $(-10, 21) \in D_6$ (rather than $D_7$) and $(5, -33/2) \in D_4$, so the
  Prokhorov–Szynal estimate yields the same bounds $|A_4| \le 14$ and
  $|A_2^2 - 2 A_3^2 + A_2 A_4| \le 26$, and all stated bounds in Theorem 4 (`29`, `221`, and `416`)
  hold unchanged and are sharp.
-/

public section

open Complex Filter Function Metric PaperLib Set
open scoped Topology

namespace Papers.arxiv_2512_21007

/-! ### Shared norm, Cayley, and Schwarz helpers -/

private lemma norm_sq_sub_sq_le {a b : ℂ} {A B C : ℝ} (ha : ‖a‖ ≤ A) (hb : ‖b‖ ≤ B)
    (hC : A ^ 2 + B ^ 2 ≤ C) : ‖a ^ 2 - b ^ 2‖ ≤ C := by
  calc
    ‖a ^ 2 - b ^ 2‖ ≤ ‖a ^ 2‖ + ‖b ^ 2‖ := norm_sub_le _ _
    _ = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by rw [norm_pow, norm_pow]
    _ ≤ C := by nlinarith [norm_nonneg a, norm_nonneg b]

private lemma norm_symmToeplitzDet_three_two_le_of_schwarz_D4 {g ω : ℂ → ℂ}
    {B₂ B₄ α β γ μ ν K M : ℝ} (hω : Complex.IsSchwarzMap ω)
    (h2 : ‖Complex.taylorCoeffZero g 2‖ ≤ B₂) (h4 : ‖Complex.taylorCoeffZero g 4‖ ≤ B₄)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hD4 : prokhorovRegionD4 μ ν)
    (hquad_eq :
      Complex.taylorCoeffZero g 2 ^ 2 - 2 * Complex.taylorCoeffZero g 3 ^ 2 +
          Complex.taylorCoeffZero g 2 * Complex.taylorCoeffZero g 4 =
        ((α : ℂ) * Complex.taylorCoeffZero ω 1 ^ 2 -
            (β : ℂ) * Complex.taylorCoeffZero ω 2 ^ 2) +
          (γ : ℂ) * Complex.taylorCoeffZero ω 1 *
            (Complex.taylorCoeffZero ω 3 +
              (μ : ℂ) * Complex.taylorCoeffZero ω 1 * Complex.taylorCoeffZero ω 2 +
              (ν : ℂ) * Complex.taylorCoeffZero ω 1 ^ 3))
    (hK : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → α * t + β * (1 - t) ^ 2 ≤ K)
    (hM : (B₂ + B₄) * (K + γ * |ν|) ≤ M) :
    ‖Complex.taylorSymmToeplitzDet g 3 2‖ ≤ M := by
  rw [taylorSymmToeplitzDet_three_two, norm_mul]
  let c₁ : ℂ := Complex.taylorCoeffZero ω 1
  let c₂ : ℂ := Complex.taylorCoeffZero ω 2
  let c₃ : ℂ := Complex.taylorCoeffZero ω 3
  have hc1 : ‖c₁‖ ≤ 1 := hω.norm_taylorCoeffZero_le_one 1
  have hc2 : ‖c₂‖ ≤ 1 - ‖c₁‖ ^ 2 := norm_taylorCoeffZero_two_le_of_isSchwarzMap hω
  have hps := norm_prokhorovSzynal_le hω (Or.inl hD4)
  have hsum : ‖Complex.taylorCoeffZero g 2 - Complex.taylorCoeffZero g 4‖ ≤ B₂ + B₄ :=
    (norm_sub_le _ _).trans (add_le_add h2 h4)
  have hB_nn : 0 ≤ B₂ + B₄ := (norm_nonneg _).trans hsum
  have h1 : ‖(α : ℂ) * c₁ ^ 2 - (β : ℂ) * c₂ ^ 2‖ ≤ K := by
    calc
      ‖(α : ℂ) * c₁ ^ 2 - (β : ℂ) * c₂ ^ 2‖
          ≤ ‖(α : ℂ) * c₁ ^ 2‖ + ‖(β : ℂ) * c₂ ^ 2‖ := norm_sub_le _ _
      _ = α * ‖c₁‖ ^ 2 + β * ‖c₂‖ ^ 2 := by
            rw [norm_mul, norm_pow, norm_mul, norm_pow, Complex.norm_real,
              Real.norm_of_nonneg hα, Complex.norm_real, Real.norm_of_nonneg hβ]
      _ ≤ α * ‖c₁‖ ^ 2 + β * (1 - ‖c₁‖ ^ 2) ^ 2 := by gcongr
      _ ≤ K := hK (‖c₁‖ ^ 2) (sq_nonneg _) (by nlinarith [norm_nonneg c₁])
  have h2_cub : ‖(γ : ℂ) * c₁ * (c₃ + (μ : ℂ) * c₁ * c₂ + (ν : ℂ) * c₁ ^ 3)‖ ≤ γ * |ν| := by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hγ]
    calc
      γ * ‖c₁‖ * ‖c₃ + (μ : ℂ) * c₁ * c₂ + (ν : ℂ) * c₁ ^ 3‖
          ≤ γ * (1 * |ν|) := by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul hc1 hps (norm_nonneg _) zero_le_one) hγ
      _ = γ * |ν| := by ring
  have hquad_le :
      ‖Complex.taylorCoeffZero g 2 ^ 2 - 2 * Complex.taylorCoeffZero g 3 ^ 2 +
          Complex.taylorCoeffZero g 2 * Complex.taylorCoeffZero g 4‖ ≤
        K + γ * |ν| := by
    rw [hquad_eq]
    exact (norm_add_le _ _).trans (add_le_add h1 h2_cub)
  exact (mul_le_mul hsum hquad_le (norm_nonneg _) hB_nn).trans hM

private lemma one_sub_mul_I_re_pos {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    0 < (1 - I * z).re := by
  have hz_lt : ‖I * z‖ < 1 := by
    rw [norm_mul, Complex.norm_I, one_mul]
    exact mem_ball_zero_iff.mp hz
  have hre : (I * z).re < 1 := (Complex.re_le_norm (I * z)).trans_lt hz_lt
  rw [Complex.sub_re, Complex.one_re]
  linarith

private lemma one_sub_mul_I_mem_slitPlane {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    1 - I * z ∈ Complex.slitPlane :=
  Complex.mem_slitPlane_iff.mpr (Or.inl (one_sub_mul_I_re_pos hz))

private lemma one_sub_mul_I_ne_zero {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    1 - I * z ≠ 0 :=
  Complex.slitPlane_ne_zero (one_sub_mul_I_mem_slitPlane hz)

private lemma re_cayley_mul_I_pos {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    0 < ((1 + I * z) / (1 - I * z)).re := by
  let w : ℂ := I * z
  have hw_lt : ‖w‖ < 1 := by
    dsimp [w]; rw [norm_mul, Complex.norm_I, one_mul]; exact mem_ball_zero_iff.mp hz
  have hw_sq : w.re ^ 2 + w.im ^ 2 < 1 := by
    have hsq : ‖w‖ ^ 2 < 1 := by nlinarith [norm_nonneg w]
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at hsq
    nlinarith
  have hden_ne : 1 - w ≠ 0 := one_sub_mul_I_ne_zero hz
  have hdiv : (1 + w) / (1 - w) =
      ((1 + w) * starRingEnd ℂ (1 - w)) / (Complex.normSq (1 - w) : ℂ) := by
    rw [div_eq_mul_inv, Complex.inv_def]; push_cast; ring
  change 0 < ((1 + w) / (1 - w)).re
  rw [hdiv, Complex.div_ofReal_re]
  have hnum : ((1 + w) * starRingEnd ℂ (1 - w)).re = 1 - (w.re ^ 2 + w.im ^ 2) := by
    simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.conj_re, Complex.conj_im, Complex.one_re, Complex.one_im]
    ring
  rw [hnum]
  exact div_pos (by linarith) (Complex.normSq_pos.mpr hden_ne)

private lemma isSchwarzMap_mul_I : Complex.IsSchwarzMap (fun z : ℂ ↦ I * z) :=
  Complex.isSchwarzMap_id.comp_mul (u := I) (by simp)

private lemma taylorCoeffZero_mul_I (n : ℕ) :
    Complex.taylorCoeffZero (fun z : ℂ ↦ I * z) n = if n = 1 then I else 0 := by
  refine Complex.taylorCoeffZero_eq_of_hasSum_on_ball (a := fun k : ℕ ↦ if k = 1 then I else 0)
    (fun z _ ↦ ?_) n
  have hfun : (fun k : ℕ ↦ (if k = 1 then I else 0) * z ^ k) =
      fun k : ℕ ↦ if k = 1 then I * z else 0 := by
    ext k; split_ifs with hk
    · subst hk; simp
    · simp
  rw [hfun]
  exact hasSum_ite_eq 1 (I * z)

/-! ### Part 1: Bounded-turning subclass $\mathcal{R}$ — inverse coefficients and determinants -/

/-- Sharp bound $|A_2| \le 1$ for the second inverse Taylor coefficient of $f \in \mathcal{R}$,
proved under standard Lean axioms. -/
theorem norm_taylorCoeffZero_invFunOn_two_le_of_isNoshiroWarschawski {f : ℂ → ℂ}
    (hf : Complex.IsNoshiroWarschawski f) :
    ‖Complex.taylorCoeffZero (Function.invFunOn f (Metric.ball 0 1)) 2‖ ≤ 1 := by
  obtain ⟨ω, hω, hrep⟩ := exists_isSchwarzMap_of_isNoshiroWarschawski hf
  obtain ⟨-, -, -, hA2, -, -⟩ := taylorCoeffZero_of_isNoshiroWarschawski_schwarz hf hω hrep
  rw [hA2, norm_neg]
  exact hω.norm_taylorCoeffZero_le_one 1

/-- Sharp bound $|A_3| \le 4 / 3$ for the third inverse Taylor coefficient of
$f \in \mathcal{R}$, proved under standard Lean axioms. -/
theorem norm_taylorCoeffZero_invFunOn_three_le_of_isNoshiroWarschawski {f : ℂ → ℂ}
    (hf : Complex.IsNoshiroWarschawski f) :
    ‖Complex.taylorCoeffZero (Function.invFunOn f (Metric.ball 0 1)) 3‖ ≤ 4 / 3 := by
  obtain ⟨ω, hω, hrep⟩ := exists_isSchwarzMap_of_isNoshiroWarschawski hf
  obtain ⟨-, -, -, -, hA3, -⟩ := taylorCoeffZero_of_isNoshiroWarschawski_schwarz hf hω hrep
  have hc1 := hω.norm_taylorCoeffZero_le_one 1
  have hc2 := norm_taylorCoeffZero_two_le_of_isSchwarzMap hω
  rw [hA3]
  calc
    ‖-(2 / 3 : ℂ) * Complex.taylorCoeffZero ω 2 +
          (4 / 3 : ℂ) * Complex.taylorCoeffZero ω 1 ^ 2‖
        ≤ ‖-(2 / 3 : ℂ) * Complex.taylorCoeffZero ω 2‖ +
            ‖(4 / 3 : ℂ) * Complex.taylorCoeffZero ω 1 ^ 2‖ := norm_add_le _ _
    _ = (2 / 3 : ℝ) * ‖Complex.taylorCoeffZero ω 2‖ +
          (4 / 3 : ℝ) * ‖Complex.taylorCoeffZero ω 1‖ ^ 2 := by
          rw [norm_mul, norm_mul, norm_pow]; norm_num
    _ ≤ (2 / 3 : ℝ) * (1 - ‖Complex.taylorCoeffZero ω 1‖ ^ 2) +
          (4 / 3 : ℝ) * ‖Complex.taylorCoeffZero ω 1‖ ^ 2 := by gcongr
    _ ≤ 4 / 3 := by nlinarith [norm_nonneg (Complex.taylorCoeffZero ω 1)]

/-- Sharp bound $|A_4| \le 13 / 6$ for the fourth inverse Taylor coefficient of
$f \in \mathcal{R}$, proved under standard Lean axioms via the Prokhorov–Szynal parameter
$(-14 / 3, 13 / 3) \in D_6$. -/
theorem norm_taylorCoeffZero_invFunOn_four_le_of_isNoshiroWarschawski {f : ℂ → ℂ}
    (hf : Complex.IsNoshiroWarschawski f) :
    ‖Complex.taylorCoeffZero (Function.invFunOn f (Metric.ball 0 1)) 4‖ ≤ 13 / 6 := by
  obtain ⟨ω, hω, hrep⟩ := exists_isSchwarzMap_of_isNoshiroWarschawski hf
  obtain ⟨-, -, -, -, -, hA4⟩ := taylorCoeffZero_of_isNoshiroWarschawski_schwarz hf hω hrep
  have hD6 : prokhorovRegionD6 (-14 / 3) (13 / 3) := by rw [prokhorovRegionD6_iff]; norm_num
  have hps := norm_prokhorovSzynal_le hω (Or.inr (Or.inl hD6))
  have hrew : Complex.taylorCoeffZero ω 3 -
        (14 / 3 : ℂ) * Complex.taylorCoeffZero ω 1 * Complex.taylorCoeffZero ω 2 +
        (13 / 3 : ℂ) * Complex.taylorCoeffZero ω 1 ^ 3 =
      Complex.taylorCoeffZero ω 3 +
        ((-14 / 3 : ℝ) : ℂ) * Complex.taylorCoeffZero ω 1 * Complex.taylorCoeffZero ω 2 +
        ((13 / 3 : ℝ) : ℂ) * Complex.taylorCoeffZero ω 1 ^ 3 := by push_cast; ring
  rw [hA4, hrew, norm_mul, show ‖-(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]
  rw [show |(13 / 3 : ℝ)| = 13 / 3 by norm_num] at hps
  linarith

/-- Sharp bound $|T^s_{2,2}(f^{-1})| \le 25 / 9$ for $f \in \mathcal{R}$, proved under standard Lean
axioms. -/
theorem norm_taylorSymmToeplitzDet_two_two_invFunOn_le_of_isNoshiroWarschawski {f : ℂ → ℂ}
    (hf : Complex.IsNoshiroWarschawski f) :
    ‖Complex.taylorSymmToeplitzDet (Function.invFunOn f (Metric.ball 0 1)) 2 2‖ ≤ 25 / 9 := by
  rw [taylorSymmToeplitzDet_two_two]
  exact norm_sq_sub_sq_le (norm_taylorCoeffZero_invFunOn_two_le_of_isNoshiroWarschawski hf)
    (norm_taylorCoeffZero_invFunOn_three_le_of_isNoshiroWarschawski hf) (by norm_num)

/-- Sharp bound $|T^s_{2,3}(f^{-1})| \le 233 / 36$ for $f \in \mathcal{R}$, proved under standard
Lean axioms. -/
theorem norm_taylorSymmToeplitzDet_two_three_invFunOn_le_of_isNoshiroWarschawski {f : ℂ → ℂ}
    (hf : Complex.IsNoshiroWarschawski f) :
    ‖Complex.taylorSymmToeplitzDet (Function.invFunOn f (Metric.ball 0 1)) 2 3‖ ≤ 233 / 36 := by
  rw [taylorSymmToeplitzDet_two_three]
  exact norm_sq_sub_sq_le (norm_taylorCoeffZero_invFunOn_three_le_of_isNoshiroWarschawski hf)
    (norm_taylorCoeffZero_invFunOn_four_le_of_isNoshiroWarschawski hf) (by norm_num)

/-- Sharp bound $|T^s_{3,2}(f^{-1})| \le 817 / 108$ for $f \in \mathcal{R}$, proved under standard
Lean axioms via the Prokhorov–Szynal parameter $(22 / 9, -25 / 9) \in D_4$. -/
theorem norm_taylorSymmToeplitzDet_three_two_invFunOn_le_of_isNoshiroWarschawski {f : ℂ → ℂ}
    (hf : Complex.IsNoshiroWarschawski f) :
    ‖Complex.taylorSymmToeplitzDet (Function.invFunOn f (Metric.ball 0 1)) 3 2‖ ≤ 817 / 108 := by
  obtain ⟨ω, hω, hrep⟩ := exists_isSchwarzMap_of_isNoshiroWarschawski hf
  obtain ⟨-, -, -, hA2, hA3, hA4⟩ := taylorCoeffZero_of_isNoshiroWarschawski_schwarz hf hω hrep
  refine norm_symmToeplitzDet_three_two_le_of_schwarz_D4
    (α := 1) (β := 8 / 9) (γ := 1 / 2) (μ := 22 / 9) (ν := -25 / 9) (K := 1)
    hω (norm_taylorCoeffZero_invFunOn_two_le_of_isNoshiroWarschawski hf)
    (norm_taylorCoeffZero_invFunOn_four_le_of_isNoshiroWarschawski hf)
    (by norm_num) (by norm_num) (by norm_num)
    (by rw [prokhorovRegionD4_iff]; norm_num)
    (by rw [hA2, hA3, hA4]; push_cast; ring)
    (fun t ht0 ht1 ↦ by
      have hid : 1 * t + (8 / 9 : ℝ) * (1 - t) ^ 2 =
          1 - (1 / 9 : ℝ) * (1 - t) * (1 + 8 * t) := by ring
      nlinarith)
    (by norm_num)

/-- Combined sharp symmetric Toeplitz determinant bounds for inverse functions on $\mathcal{R}$:
$|T^s_{2,2}(f^{-1})| \le 25 / 9$, $|T^s_{2,3}(f^{-1})| \le 233 / 36$, and
$|T^s_{3,2}(f^{-1})| \le 817 / 108$, proved under standard Lean axioms. -/
theorem theorem3_symmToeplitzDet_invFunOn_of_isNoshiroWarschawski {f : ℂ → ℂ}
    (hf : Complex.IsNoshiroWarschawski f) :
    ‖Complex.taylorSymmToeplitzDet (Function.invFunOn f (Metric.ball 0 1)) 2 2‖ ≤ 25 / 9 ∧
      ‖Complex.taylorSymmToeplitzDet (Function.invFunOn f (Metric.ball 0 1)) 2 3‖ ≤ 233 / 36 ∧
      ‖Complex.taylorSymmToeplitzDet (Function.invFunOn f (Metric.ball 0 1)) 3 2‖ ≤ 817 / 108 :=
  ⟨norm_taylorSymmToeplitzDet_two_two_invFunOn_le_of_isNoshiroWarschawski hf,
    norm_taylorSymmToeplitzDet_two_three_invFunOn_le_of_isNoshiroWarschawski hf,
    norm_taylorSymmToeplitzDet_three_two_invFunOn_le_of_isNoshiroWarschawski hf⟩

/-- Sharp bound $|T^s_{3,1}(f^{-1})| \le 35 / 9$ for $f \in \mathcal{R}$, proved under standard Lean
axioms via the Schwarz-coefficient expansion
$T^s_{3,1}(f^{-1}) = 1 - 2 c_1^2 + \frac{8}{9} c_1^4 + \frac{4}{9} c_1^2 c_2 - \frac{4}{9} c_2^2$.
-/
theorem norm_taylorSymmToeplitzDet_three_one_invFunOn_le_of_isNoshiroWarschawski {f : ℂ → ℂ}
    (hf : Complex.IsNoshiroWarschawski f) :
    ‖Complex.taylorSymmToeplitzDet (Function.invFunOn f (Metric.ball 0 1)) 3 1‖ ≤ 35 / 9 := by
  obtain ⟨hnorm, _⟩ := Complex.isNoshiroWarschawski_iff_deriv_re_pos.mp hf
  obtain ⟨ω, hω, hrep⟩ := exists_isSchwarzMap_of_isNoshiroWarschawski hf
  obtain ⟨ha2, ha3, -, -, -, -⟩ := taylorCoeffZero_of_isNoshiroWarschawski_schwarz hf hω hrep
  rw [taylorSymmToeplitzDet_three_one_invFunOn hf.isSchlicht,
    taylorSymmToeplitzDet_three_one_of_one hnorm.taylorCoeffZero_eq_one, ha2, ha3]
  let c₁ : ℂ := Complex.taylorCoeffZero ω 1
  let c₂ : ℂ := Complex.taylorCoeffZero ω 2
  have hexp :
      1 - 2 * c₁ ^ 2 + 2 * c₁ ^ 2 * ((2 / 3 : ℂ) * (c₂ + c₁ ^ 2)) -
          ((2 / 3 : ℂ) * (c₂ + c₁ ^ 2)) ^ 2 =
        ((1 - 2 * c₁ ^ 2 + (8 / 9 : ℂ) * c₁ ^ 4) + (4 / 9 : ℂ) * c₁ ^ 2 * c₂) -
          (4 / 9 : ℂ) * c₂ ^ 2 := by ring
  change ‖1 - 2 * c₁ ^ 2 + 2 * c₁ ^ 2 * ((2 / 3 : ℂ) * (c₂ + c₁ ^ 2)) -
      ((2 / 3 : ℂ) * (c₂ + c₁ ^ 2)) ^ 2‖ ≤ 35 / 9
  rw [hexp]
  have hc1 : ‖c₁‖ ≤ 1 := hω.norm_taylorCoeffZero_le_one 1
  have hc2 : ‖c₂‖ ≤ 1 - ‖c₁‖ ^ 2 := norm_taylorCoeffZero_two_le_of_isSchwarzMap hω
  have h1 : ‖1 - 2 * c₁ ^ 2 + (8 / 9 : ℂ) * c₁ ^ 4‖ ≤
      1 + 2 * ‖c₁‖ ^ 2 + (8 / 9 : ℝ) * ‖c₁‖ ^ 4 := by
    calc
      ‖1 - 2 * c₁ ^ 2 + (8 / 9 : ℂ) * c₁ ^ 4‖
          ≤ (‖(1 : ℂ)‖ + ‖2 * c₁ ^ 2‖) + ‖(8 / 9 : ℂ) * c₁ ^ 4‖ :=
            (norm_add_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
      _ = 1 + 2 * ‖c₁‖ ^ 2 + (8 / 9 : ℝ) * ‖c₁‖ ^ 4 := by
            rw [norm_one, norm_mul, norm_pow, norm_mul, norm_pow]; norm_num
  have h2 : ‖(4 / 9 : ℂ) * c₁ ^ 2 * c₂‖ ≤ (4 / 9 : ℝ) * ‖c₁‖ ^ 2 * (1 - ‖c₁‖ ^ 2) := by
    rw [norm_mul, norm_mul, norm_pow, show ‖(4 / 9 : ℂ)‖ = (4 / 9 : ℝ) by norm_num]; gcongr
  have h3 : ‖(4 / 9 : ℂ) * c₂ ^ 2‖ ≤ (4 / 9 : ℝ) * (1 - ‖c₁‖ ^ 2) ^ 2 := by
    rw [norm_mul, norm_pow, show ‖(4 / 9 : ℂ)‖ = (4 / 9 : ℝ) by norm_num]; gcongr
  have ht_le : ‖c₁‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg c₁]
  have ht_nn : 0 ≤ ‖c₁‖ ^ 2 := sq_nonneg ‖c₁‖
  have htri1 := norm_sub_le ((1 - 2 * c₁ ^ 2 + (8 / 9 : ℂ) * c₁ ^ 4) + (4 / 9 : ℂ) * c₁ ^ 2 * c₂)
    ((4 / 9 : ℂ) * c₂ ^ 2)
  have htri2 := norm_add_le (1 - 2 * c₁ ^ 2 + (8 / 9 : ℂ) * c₁ ^ 4) ((4 / 9 : ℂ) * c₁ ^ 2 * c₂)
  have hpoly : (1 + 2 * ‖c₁‖ ^ 2 + (8 / 9 : ℝ) * ‖c₁‖ ^ 4) +
      (4 / 9 : ℝ) * ‖c₁‖ ^ 2 * (1 - ‖c₁‖ ^ 2) + (4 / 9 : ℝ) * (1 - ‖c₁‖ ^ 2) ^ 2 =
      (13 / 9 : ℝ) + (14 / 9 : ℝ) * ‖c₁‖ ^ 2 + (8 / 9 : ℝ) * (‖c₁‖ ^ 2) ^ 2 := by ring
  nlinarith

/-! ### Extremal witness `extremalBoundedTurning` on $\mathcal{R}$ -/

/-- The extremal bounded-turning map $f(z) = -z + 2 i \log(1 - i z)$ on $\mathbb{D}$, whose
derivative is the rotated Cayley map $(1 + i z) / (1 - i z)$. -/
noncomputable def extremalBoundedTurning (z : ℂ) : ℂ :=
  -z + 2 * I * Complex.log (1 - I * z)

/-- Definitional formula for `extremalBoundedTurning`. -/
theorem extremalBoundedTurning_def :
    extremalBoundedTurning = fun z : ℂ ↦ -z + 2 * I * Complex.log (1 - I * z) := by
  rfl

/-- Pointwise evaluation formula for `extremalBoundedTurning`. -/
@[simp, grind =] theorem extremalBoundedTurning_apply (z : ℂ) :
    extremalBoundedTurning z = -z + 2 * I * Complex.log (1 - I * z) := by
  rfl

private lemma hasDerivAt_extremalBoundedTurning {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasDerivAt extremalBoundedTurning ((1 + I * z) / (1 - I * z)) z := by
  rw [extremalBoundedTurning_def]
  have hlin : HasDerivAt (fun w : ℂ ↦ 1 - I * w) (-I) z := by
    simpa using ((hasDerivAt_id z).const_mul I).const_sub (1 : ℂ)
  have hlog : HasDerivAt (fun w : ℂ ↦ Complex.log (1 - I * w)) (-I / (1 - I * z)) z :=
    hlin.clog (one_sub_mul_I_mem_slitPlane hz)
  have hsum : HasDerivAt (fun w : ℂ ↦ -w + 2 * I * Complex.log (1 - I * w))
      (-1 + 2 * I * (-I / (1 - I * z))) z :=
    (hasDerivAt_id z).neg.add (hlog.const_mul (2 * I))
  refine hsum.congr_deriv ?_
  have hne := one_sub_mul_I_ne_zero hz
  calc
    -1 + 2 * I * (-I / (1 - I * z))
        = (-1 * (1 - I * z) - 2 * I ^ 2) / (1 - I * z) := by field_simp [hne]; ring
    _ = (1 + I * z) / (1 - I * z) := by rw [Complex.I_sq]; ring

/-- On the open unit disc $\mathbb{D}$, `extremalBoundedTurning` has derivative
$(1 + i z) / (1 - i z)$. -/
theorem deriv_extremalBoundedTurning {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    deriv extremalBoundedTurning z = (1 + I * z) / (1 - I * z) :=
  (hasDerivAt_extremalBoundedTurning hz).deriv

/-- `extremalBoundedTurning` belongs to the bounded-turning subclass $\mathcal{R}$. -/
theorem isNoshiroWarschawski_extremalBoundedTurning :
    Complex.IsNoshiroWarschawski extremalBoundedTurning := by
  refine Complex.isNoshiroWarschawski_iff_deriv_re_pos.mpr
    ⟨Complex.isNormalizedAnalytic_iff.mpr ⟨fun z hz ↦
        (hasDerivAt_extremalBoundedTurning hz).differentiableAt.differentiableWithinAt,
      by simp, ?_⟩, fun z hz ↦ ?_⟩
  · rw [deriv_extremalBoundedTurning (mem_ball_self one_pos)]; simp
  · rw [deriv_extremalBoundedTurning hz]; exact re_cayley_mul_I_pos hz

private lemma extremalBoundedTurning_coeffs :
    Complex.taylorCoeffZero extremalBoundedTurning 2 = I ∧
      Complex.taylorCoeffZero extremalBoundedTurning 3 = -(2 / 3 : ℂ) ∧
      Complex.taylorCoeffZero extremalBoundedTurning 4 = -(1 / 2 : ℂ) * I ∧
      Complex.taylorCoeffZero
          (Function.invFunOn extremalBoundedTurning (Metric.ball 0 1)) 2 = -I ∧
      Complex.taylorCoeffZero
          (Function.invFunOn extremalBoundedTurning (Metric.ball 0 1)) 3 = -(4 / 3 : ℂ) ∧
      Complex.taylorCoeffZero
          (Function.invFunOn extremalBoundedTurning (Metric.ball 0 1)) 4 = (13 / 6 : ℂ) * I := by
  obtain ⟨ha2, ha3, ha4, hA2, hA3, hA4⟩ := taylorCoeffZero_of_isNoshiroWarschawski_schwarz
    isNoshiroWarschawski_extremalBoundedTurning isSchwarzMap_mul_I
    (fun _ hz ↦ deriv_extremalBoundedTurning hz)
  have hc1 : Complex.taylorCoeffZero (fun z : ℂ ↦ I * z) 1 = I := by simp
  have hc2 : Complex.taylorCoeffZero (fun z : ℂ ↦ I * z) 2 = 0 := by simp [taylorCoeffZero_mul_I]
  have hc3 : Complex.taylorCoeffZero (fun z : ℂ ↦ I * z) 3 = 0 := by simp [taylorCoeffZero_mul_I]
  rw [hc1, hc2] at ha3 hA3
  rw [hc1, hc2, hc3] at ha4 hA4
  rw [hc1] at ha2 hA2
  have hI3 : I ^ 3 = -I := by
    calc
      I ^ 3 = I ^ 2 * I := by ring
      _ = -I := by rw [Complex.I_sq]; ring
  refine ⟨ha2, ?_, ?_, hA2, ?_, ?_⟩
  · rw [ha3, zero_add, Complex.I_sq]; ring
  · rw [ha4, hI3]; ring
  · rw [hA3, mul_zero, zero_add, Complex.I_sq]; ring
  · rw [hA4, hI3]; ring

/-- Second Taylor coefficient $a_2 = i$ of `extremalBoundedTurning`. -/
theorem taylorCoeffZero_extremalBoundedTurning_two :
    Complex.taylorCoeffZero extremalBoundedTurning 2 = I :=
  extremalBoundedTurning_coeffs.1

/-- Third Taylor coefficient $a_3 = -2 / 3$ of `extremalBoundedTurning`. -/
theorem taylorCoeffZero_extremalBoundedTurning_three :
    Complex.taylorCoeffZero extremalBoundedTurning 3 = -(2 / 3 : ℂ) :=
  extremalBoundedTurning_coeffs.2.1

/-- Fourth Taylor coefficient $a_4 = -(1 / 2) i$ of `extremalBoundedTurning`. -/
theorem taylorCoeffZero_extremalBoundedTurning_four :
    Complex.taylorCoeffZero extremalBoundedTurning 4 = -(1 / 2 : ℂ) * I :=
  extremalBoundedTurning_coeffs.2.2.1

/-- Second inverse Taylor coefficient $A_2 = -i$ of
`Function.invFunOn extremalBoundedTurning (Metric.ball 0 1)`. -/
theorem taylorCoeffZero_invFunOn_extremalBoundedTurning_two :
    Complex.taylorCoeffZero (Function.invFunOn extremalBoundedTurning (Metric.ball 0 1)) 2 = -I :=
  extremalBoundedTurning_coeffs.2.2.2.1

/-- Third inverse Taylor coefficient $A_3 = -4 / 3$ of
`Function.invFunOn extremalBoundedTurning (Metric.ball 0 1)`. -/
theorem taylorCoeffZero_invFunOn_extremalBoundedTurning_three :
    Complex.taylorCoeffZero (Function.invFunOn extremalBoundedTurning (Metric.ball 0 1)) 3 =
      -(4 / 3 : ℂ) :=
  extremalBoundedTurning_coeffs.2.2.2.2.1

/-- Fourth inverse Taylor coefficient $A_4 = (13 / 6) i$ of
`Function.invFunOn extremalBoundedTurning (Metric.ball 0 1)`. -/
theorem taylorCoeffZero_invFunOn_extremalBoundedTurning_four :
    Complex.taylorCoeffZero (Function.invFunOn extremalBoundedTurning (Metric.ball 0 1)) 4 =
      (13 / 6 : ℂ) * I :=
  extremalBoundedTurning_coeffs.2.2.2.2.2

/-- Sharpness of $|A_2| \le 1$ on $\mathcal{R}$ at `extremalBoundedTurning`. -/
theorem norm_taylorCoeffZero_invFunOn_extremalBoundedTurning_two :
    ‖Complex.taylorCoeffZero
      (Function.invFunOn extremalBoundedTurning (Metric.ball 0 1)) 2‖ = 1 := by
  rw [taylorCoeffZero_invFunOn_extremalBoundedTurning_two]; simp

/-- Sharpness of $|A_3| \le 4 / 3$ on $\mathcal{R}$ at `extremalBoundedTurning`. -/
theorem norm_taylorCoeffZero_invFunOn_extremalBoundedTurning_three :
    ‖Complex.taylorCoeffZero
      (Function.invFunOn extremalBoundedTurning (Metric.ball 0 1)) 3‖ = 4 / 3 := by
  rw [taylorCoeffZero_invFunOn_extremalBoundedTurning_three]; norm_num

/-- Sharpness of $|A_4| \le 13 / 6$ on $\mathcal{R}$ at `extremalBoundedTurning`. -/
theorem norm_taylorCoeffZero_invFunOn_extremalBoundedTurning_four :
    ‖Complex.taylorCoeffZero
      (Function.invFunOn extremalBoundedTurning (Metric.ball 0 1)) 4‖ = 13 / 6 := by
  rw [taylorCoeffZero_invFunOn_extremalBoundedTurning_four, norm_mul, Complex.norm_I]; norm_num

/-- Sharpness of $|T^s_{2,2}(f^{-1})| \le 25 / 9$ on $\mathcal{R}$ at `extremalBoundedTurning`. -/
theorem norm_taylorSymmToeplitzDet_two_two_invFunOn_extremalBoundedTurning :
    ‖Complex.taylorSymmToeplitzDet
      (Function.invFunOn extremalBoundedTurning (Metric.ball 0 1)) 2 2‖ = 25 / 9 := by
  rw [taylorSymmToeplitzDet_two_two, taylorCoeffZero_invFunOn_extremalBoundedTurning_two,
    taylorCoeffZero_invFunOn_extremalBoundedTurning_three]
  have hval : (-I) ^ 2 - (-(4 / 3 : ℂ)) ^ 2 = -(25 / 9 : ℂ) := by
    rw [neg_sq, Complex.I_sq]; norm_num
  rw [hval]; norm_num

/-- Sharpness of $|T^s_{2,3}(f^{-1})| \le 233 / 36$ on $\mathcal{R}$ at
`extremalBoundedTurning`. -/
theorem norm_taylorSymmToeplitzDet_two_three_invFunOn_extremalBoundedTurning :
    ‖Complex.taylorSymmToeplitzDet
      (Function.invFunOn extremalBoundedTurning (Metric.ball 0 1)) 2 3‖ = 233 / 36 := by
  rw [taylorSymmToeplitzDet_two_three, taylorCoeffZero_invFunOn_extremalBoundedTurning_three,
    taylorCoeffZero_invFunOn_extremalBoundedTurning_four]
  have hval : (-(4 / 3 : ℂ)) ^ 2 - ((13 / 6 : ℂ) * I) ^ 2 = (233 / 36 : ℂ) := by
    calc
      (-(4 / 3 : ℂ)) ^ 2 - ((13 / 6 : ℂ) * I) ^ 2
          = (16 / 9 : ℂ) - (169 / 36 : ℂ) * I ^ 2 := by ring
      _ = 233 / 36 := by rw [Complex.I_sq]; norm_num
  rw [hval]; norm_num

/-- Sharpness of $|T^s_{3,2}(f^{-1})| \le 817 / 108$ on $\mathcal{R}$ at
`extremalBoundedTurning`. -/
theorem norm_taylorSymmToeplitzDet_three_two_invFunOn_extremalBoundedTurning :
    ‖Complex.taylorSymmToeplitzDet
      (Function.invFunOn extremalBoundedTurning (Metric.ball 0 1)) 3 2‖ = 817 / 108 := by
  rw [taylorSymmToeplitzDet_three_two, taylorCoeffZero_invFunOn_extremalBoundedTurning_two,
    taylorCoeffZero_invFunOn_extremalBoundedTurning_three,
    taylorCoeffZero_invFunOn_extremalBoundedTurning_four]
  have hval :
      (-I - (13 / 6 : ℂ) * I) *
          ((-I) ^ 2 - 2 * (-(4 / 3 : ℂ)) ^ 2 + (-I) * ((13 / 6 : ℂ) * I)) =
        (817 / 108 : ℂ) * I := by
    calc
      (-I - (13 / 6 : ℂ) * I) *
            ((-I) ^ 2 - 2 * (-(4 / 3 : ℂ)) ^ 2 + (-I) * ((13 / 6 : ℂ) * I))
          = (-(19 / 6 : ℂ) * I) * (-(32 / 9 : ℂ) - (7 / 6 : ℂ) * I ^ 2) := by ring
      _ = (817 / 108 : ℂ) * I := by rw [Complex.I_sq]; ring
  rw [hval, norm_mul, Complex.norm_I]; norm_num

/-- Sharpness of $|T^s_{3,1}(f^{-1})| \le 35 / 9$ on $\mathcal{R}$ at `extremalBoundedTurning`. -/
theorem norm_taylorSymmToeplitzDet_three_one_invFunOn_extremalBoundedTurning :
    ‖Complex.taylorSymmToeplitzDet
      (Function.invFunOn extremalBoundedTurning (Metric.ball 0 1)) 3 1‖ = 35 / 9 := by
  rw [taylorSymmToeplitzDet_three_one_of_one
    (taylorCoeffZero_invFunOn_one isNoshiroWarschawski_extremalBoundedTurning.isSchlicht),
    taylorCoeffZero_invFunOn_extremalBoundedTurning_two,
    taylorCoeffZero_invFunOn_extremalBoundedTurning_three]
  have hval :
      1 - 2 * (-I) ^ 2 + 2 * (-I) ^ 2 * (-(4 / 3 : ℂ)) - (-(4 / 3 : ℂ)) ^ 2 =
        (35 / 9 : ℂ) := by
    rw [neg_sq, Complex.I_sq]; norm_num
  rw [hval]; norm_num

/-- Simultaneous sharpness of all four symmetric Toeplitz bounds on $\mathcal{R}$ at
`extremalBoundedTurning`. -/
theorem extremalBoundedTurning_symmToeplitzDet_invFunOn_sharp :
    Complex.IsNoshiroWarschawski extremalBoundedTurning ∧
      ‖Complex.taylorSymmToeplitzDet
        (Function.invFunOn extremalBoundedTurning (Metric.ball 0 1)) 2 2‖ = 25 / 9 ∧
      ‖Complex.taylorSymmToeplitzDet
        (Function.invFunOn extremalBoundedTurning (Metric.ball 0 1)) 2 3‖ = 233 / 36 ∧
      ‖Complex.taylorSymmToeplitzDet
        (Function.invFunOn extremalBoundedTurning (Metric.ball 0 1)) 3 2‖ = 817 / 108 ∧
      ‖Complex.taylorSymmToeplitzDet
        (Function.invFunOn extremalBoundedTurning (Metric.ball 0 1)) 3 1‖ = 35 / 9 :=
  ⟨isNoshiroWarschawski_extremalBoundedTurning,
    norm_taylorSymmToeplitzDet_two_two_invFunOn_extremalBoundedTurning,
    norm_taylorSymmToeplitzDet_two_three_invFunOn_extremalBoundedTurning,
    norm_taylorSymmToeplitzDet_three_two_invFunOn_extremalBoundedTurning,
    norm_taylorSymmToeplitzDet_three_one_invFunOn_extremalBoundedTurning⟩

/-- Lower-bound witness showing $|T^s_{3,1}(f^{-1})| = 35 / 9 > 3.88$ at `extremalBoundedTurning`
(confirming that $35 / 9 = 3.888\ldots$ exceeds the two-decimal truncation `3.88`). -/
theorem extremalBoundedTurning_symmToeplitzDet_three_one_gt :
    (388 / 100 : ℝ) <
      ‖Complex.taylorSymmToeplitzDet
        (Function.invFunOn extremalBoundedTurning (Metric.ball 0 1)) 3 1‖ := by
  rw [norm_taylorSymmToeplitzDet_three_one_invFunOn_extremalBoundedTurning]; norm_num

/-- Lower-bound witness showing $|T^s_{3,2}(f^{-1})| = 817 / 108 > 7.55$ at
`extremalBoundedTurning` (confirming that $817 / 108 = 7.5648\ldots$ exceeds `7.55`). -/
theorem extremalBoundedTurning_symmToeplitzDet_three_two_gt :
    (755 / 100 : ℝ) <
      ‖Complex.taylorSymmToeplitzDet
        (Function.invFunOn extremalBoundedTurning (Metric.ball 0 1)) 3 2‖ := by
  rw [norm_taylorSymmToeplitzDet_three_two_invFunOn_extremalBoundedTurning]; norm_num

/-! ### Part 2: Starlike subclass $\mathcal{S}^\star$ — inverse coefficients and determinants -/

/-- Sharp bound $|A_2| \le 2$ for the second inverse Taylor coefficient of
$f \in \mathcal{S}^\star$, proved under standard Lean axioms. -/
theorem norm_taylorCoeffZero_invFunOn_two_le_of_isStarlikeUnivalent {f : ℂ → ℂ}
    (hf : Complex.IsStarlikeUnivalent f) :
    ‖Complex.taylorCoeffZero (Function.invFunOn f (Metric.ball 0 1)) 2‖ ≤ 2 := by
  obtain ⟨ω, hω, hrep⟩ := exists_isSchwarzMap_of_isStarlikeUnivalent hf
  obtain ⟨-, -, -, hA2, -, -⟩ := taylorCoeffZero_of_isStarlikeUnivalent_schwarz hf hω hrep
  have hc1 := hω.norm_taylorCoeffZero_le_one 1
  rw [hA2, norm_mul, show ‖(-2 : ℂ)‖ = (2 : ℝ) by norm_num]
  linarith

/-- Sharp bound $|A_3| \le 5$ for the third inverse Taylor coefficient of
$f \in \mathcal{S}^\star$, proved under standard Lean axioms. -/
theorem norm_taylorCoeffZero_invFunOn_three_le_of_isStarlikeUnivalent {f : ℂ → ℂ}
    (hf : Complex.IsStarlikeUnivalent f) :
    ‖Complex.taylorCoeffZero (Function.invFunOn f (Metric.ball 0 1)) 3‖ ≤ 5 := by
  obtain ⟨ω, hω, hrep⟩ := exists_isSchwarzMap_of_isStarlikeUnivalent hf
  obtain ⟨-, -, -, -, hA3, -⟩ := taylorCoeffZero_of_isStarlikeUnivalent_schwarz hf hω hrep
  have hc1 := hω.norm_taylorCoeffZero_le_one 1
  have hc2 := norm_taylorCoeffZero_two_le_of_isSchwarzMap hω
  rw [hA3]
  calc
    ‖-Complex.taylorCoeffZero ω 2 + 5 * Complex.taylorCoeffZero ω 1 ^ 2‖
        ≤ ‖-Complex.taylorCoeffZero ω 2‖ + ‖5 * Complex.taylorCoeffZero ω 1 ^ 2‖ :=
          norm_add_le _ _
    _ = ‖Complex.taylorCoeffZero ω 2‖ + 5 * ‖Complex.taylorCoeffZero ω 1‖ ^ 2 := by
          rw [norm_neg, norm_mul, norm_pow, Complex.norm_ofNat]
    _ ≤ (1 - ‖Complex.taylorCoeffZero ω 1‖ ^ 2) + 5 * ‖Complex.taylorCoeffZero ω 1‖ ^ 2 := by
          gcongr
    _ ≤ 5 := by nlinarith [norm_nonneg (Complex.taylorCoeffZero ω 1)]

/-- Sharp bound $|A_4| \le 14$ for the fourth inverse Taylor coefficient of
$f \in \mathcal{S}^\star$, proved under standard Lean axioms via the Prokhorov–Szynal parameter
$(-10, 21) \in D_6$. -/
theorem norm_taylorCoeffZero_invFunOn_four_le_of_isStarlikeUnivalent {f : ℂ → ℂ}
    (hf : Complex.IsStarlikeUnivalent f) :
    ‖Complex.taylorCoeffZero (Function.invFunOn f (Metric.ball 0 1)) 4‖ ≤ 14 := by
  obtain ⟨ω, hω, hrep⟩ := exists_isSchwarzMap_of_isStarlikeUnivalent hf
  obtain ⟨-, -, -, -, -, hA4⟩ := taylorCoeffZero_of_isStarlikeUnivalent_schwarz hf hω hrep
  have hD6 : prokhorovRegionD6 (-10) 21 := by rw [prokhorovRegionD6_iff]; norm_num
  have hps := norm_prokhorovSzynal_le hω (Or.inr (Or.inl hD6))
  have hrew : Complex.taylorCoeffZero ω 3 -
        10 * Complex.taylorCoeffZero ω 1 * Complex.taylorCoeffZero ω 2 +
        21 * Complex.taylorCoeffZero ω 1 ^ 3 =
      Complex.taylorCoeffZero ω 3 +
        ((-10 : ℝ) : ℂ) * Complex.taylorCoeffZero ω 1 * Complex.taylorCoeffZero ω 2 +
        ((21 : ℝ) : ℂ) * Complex.taylorCoeffZero ω 1 ^ 3 := by push_cast; ring
  rw [hA4, hrew, norm_mul, show ‖-(2 / 3 : ℂ)‖ = (2 / 3 : ℝ) by norm_num]
  rw [show |(21 : ℝ)| = 21 by norm_num] at hps
  linarith

/-- Sharp bound $|T^s_{2,2}(f^{-1})| \le 29$ for $f \in \mathcal{S}^\star$, proved under standard
Lean axioms. -/
theorem norm_taylorSymmToeplitzDet_two_two_invFunOn_le_of_isStarlikeUnivalent {f : ℂ → ℂ}
    (hf : Complex.IsStarlikeUnivalent f) :
    ‖Complex.taylorSymmToeplitzDet (Function.invFunOn f (Metric.ball 0 1)) 2 2‖ ≤ 29 := by
  rw [taylorSymmToeplitzDet_two_two]
  exact norm_sq_sub_sq_le (norm_taylorCoeffZero_invFunOn_two_le_of_isStarlikeUnivalent hf)
    (norm_taylorCoeffZero_invFunOn_three_le_of_isStarlikeUnivalent hf) (by norm_num)

/-- Sharp bound $|T^s_{2,3}(f^{-1})| \le 221$ for $f \in \mathcal{S}^\star$, proved under standard
Lean axioms. -/
theorem norm_taylorSymmToeplitzDet_two_three_invFunOn_le_of_isStarlikeUnivalent {f : ℂ → ℂ}
    (hf : Complex.IsStarlikeUnivalent f) :
    ‖Complex.taylorSymmToeplitzDet (Function.invFunOn f (Metric.ball 0 1)) 2 3‖ ≤ 221 := by
  rw [taylorSymmToeplitzDet_two_three]
  exact norm_sq_sub_sq_le (norm_taylorCoeffZero_invFunOn_three_le_of_isStarlikeUnivalent hf)
    (norm_taylorCoeffZero_invFunOn_four_le_of_isStarlikeUnivalent hf) (by norm_num)

/-- Sharp bound $|T^s_{3,2}(f^{-1})| \le 416$ for $f \in \mathcal{S}^\star$, proved under standard
Lean axioms via the exact Schwarz decomposition
$A_2^2 - 2 A_3^2 + A_2 A_4 = 4 c_1^2 - 2 c_2^2 +
\frac{4}{3} c_1 (c_3 + 5 c_1 c_2 - \frac{33}{2} c_1^3)$ and $(5, -33 / 2) \in D_4$. -/
theorem norm_taylorSymmToeplitzDet_three_two_invFunOn_le_of_isStarlikeUnivalent {f : ℂ → ℂ}
    (hf : Complex.IsStarlikeUnivalent f) :
    ‖Complex.taylorSymmToeplitzDet (Function.invFunOn f (Metric.ball 0 1)) 3 2‖ ≤ 416 := by
  obtain ⟨ω, hω, hrep⟩ := exists_isSchwarzMap_of_isStarlikeUnivalent hf
  obtain ⟨-, -, -, hA2, hA3, hA4⟩ := taylorCoeffZero_of_isStarlikeUnivalent_schwarz hf hω hrep
  refine norm_symmToeplitzDet_three_two_le_of_schwarz_D4
    (α := 4) (β := 2) (γ := 4 / 3) (μ := 5) (ν := -33 / 2) (K := 4)
    hω (norm_taylorCoeffZero_invFunOn_two_le_of_isStarlikeUnivalent hf)
    (norm_taylorCoeffZero_invFunOn_four_le_of_isStarlikeUnivalent hf)
    (by norm_num) (by norm_num) (by norm_num)
    (by rw [prokhorovRegionD4_iff]; norm_num)
    (by rw [hA2, hA3, hA4]; push_cast; ring)
    (fun t ht0 ht1 ↦ by nlinarith)
    (by norm_num)

/-- Combined sharp symmetric Toeplitz determinant bounds for inverse functions on
$\mathcal{S}^\star$: $|T^s_{2,2}(f^{-1})| \le 29$, $|T^s_{2,3}(f^{-1})| \le 221$, and
$|T^s_{3,2}(f^{-1})| \le 416$, proved under standard Lean axioms. -/
theorem theorem4_symmToeplitzDet_invFunOn_of_isStarlikeUnivalent {f : ℂ → ℂ}
    (hf : Complex.IsStarlikeUnivalent f) :
    ‖Complex.taylorSymmToeplitzDet (Function.invFunOn f (Metric.ball 0 1)) 2 2‖ ≤ 29 ∧
      ‖Complex.taylorSymmToeplitzDet (Function.invFunOn f (Metric.ball 0 1)) 2 3‖ ≤ 221 ∧
      ‖Complex.taylorSymmToeplitzDet (Function.invFunOn f (Metric.ball 0 1)) 3 2‖ ≤ 416 :=
  ⟨norm_taylorSymmToeplitzDet_two_two_invFunOn_le_of_isStarlikeUnivalent hf,
    norm_taylorSymmToeplitzDet_two_three_invFunOn_le_of_isStarlikeUnivalent hf,
    norm_taylorSymmToeplitzDet_three_two_invFunOn_le_of_isStarlikeUnivalent hf⟩

/-- Sharp bound $|T^s_{3,1}(f^{-1})| \le 24$ for $f \in \mathcal{S}^\star$, proved under standard
Lean axioms via the Schwarz-coefficient expansion
$T^s_{3,1}(f^{-1}) = 1 - 8 c_1^2 + 15 c_1^4 + 2 c_1^2 c_2 - c_2^2$. -/
theorem norm_taylorSymmToeplitzDet_three_one_invFunOn_le_of_isStarlikeUnivalent {f : ℂ → ℂ}
    (hf : Complex.IsStarlikeUnivalent f) :
    ‖Complex.taylorSymmToeplitzDet (Function.invFunOn f (Metric.ball 0 1)) 3 1‖ ≤ 24 := by
  obtain ⟨ω, hω, hrep⟩ := exists_isSchwarzMap_of_isStarlikeUnivalent hf
  obtain ⟨ha2, ha3, -, -, -, -⟩ := taylorCoeffZero_of_isStarlikeUnivalent_schwarz hf hω hrep
  rw [taylorSymmToeplitzDet_three_one_invFunOn hf.isSchlicht,
    taylorSymmToeplitzDet_three_one_of_one hf.isNormalizedAnalytic.taylorCoeffZero_eq_one,
    ha2, ha3]
  let c₁ : ℂ := Complex.taylorCoeffZero ω 1
  let c₂ : ℂ := Complex.taylorCoeffZero ω 2
  have hexp :
      1 - 2 * (2 * c₁) ^ 2 + 2 * (2 * c₁) ^ 2 * (c₂ + 3 * c₁ ^ 2) - (c₂ + 3 * c₁ ^ 2) ^ 2 =
        ((1 - 8 * c₁ ^ 2 + 15 * c₁ ^ 4) + 2 * c₁ ^ 2 * c₂) - c₂ ^ 2 := by ring
  change ‖1 - 2 * (2 * c₁) ^ 2 + 2 * (2 * c₁) ^ 2 * (c₂ + 3 * c₁ ^ 2) -
      (c₂ + 3 * c₁ ^ 2) ^ 2‖ ≤ 24
  rw [hexp]
  have hc1 : ‖c₁‖ ≤ 1 := hω.norm_taylorCoeffZero_le_one 1
  have hc2 : ‖c₂‖ ≤ 1 - ‖c₁‖ ^ 2 := norm_taylorCoeffZero_two_le_of_isSchwarzMap hω
  have h1 : ‖1 - 8 * c₁ ^ 2 + 15 * c₁ ^ 4‖ ≤ 1 + 8 * ‖c₁‖ ^ 2 + 15 * ‖c₁‖ ^ 4 := by
    calc
      ‖1 - 8 * c₁ ^ 2 + 15 * c₁ ^ 4‖
          ≤ (‖(1 : ℂ)‖ + ‖8 * c₁ ^ 2‖) + ‖15 * c₁ ^ 4‖ :=
            (norm_add_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
      _ = 1 + 8 * ‖c₁‖ ^ 2 + 15 * ‖c₁‖ ^ 4 := by
            rw [norm_one, norm_mul, norm_pow, norm_mul, norm_pow]; norm_num
  have h2 : ‖2 * c₁ ^ 2 * c₂‖ ≤ 2 * ‖c₁‖ ^ 2 * (1 - ‖c₁‖ ^ 2) := by
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_ofNat]; gcongr
  have h3 : ‖c₂ ^ 2‖ ≤ (1 - ‖c₁‖ ^ 2) ^ 2 := by rw [norm_pow]; gcongr
  have ht_le : ‖c₁‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg c₁]
  have ht_nn : 0 ≤ ‖c₁‖ ^ 2 := sq_nonneg ‖c₁‖
  have htri1 := norm_sub_le ((1 - 8 * c₁ ^ 2 + 15 * c₁ ^ 4) + 2 * c₁ ^ 2 * c₂) (c₂ ^ 2)
  have htri2 := norm_add_le (1 - 8 * c₁ ^ 2 + 15 * c₁ ^ 4) (2 * c₁ ^ 2 * c₂)
  have hpoly : (1 + 8 * ‖c₁‖ ^ 2 + 15 * ‖c₁‖ ^ 4) + 2 * ‖c₁‖ ^ 2 * (1 - ‖c₁‖ ^ 2) +
      (1 - ‖c₁‖ ^ 2) ^ 2 = 2 + 8 * ‖c₁‖ ^ 2 + 14 * (‖c₁‖ ^ 2) ^ 2 := by ring
  nlinarith

/-! ### Sharpness on `extremalF2` and counterexample on `extremalF1` for $\mathcal{S}^\star$ -/

private lemma hasDerivAt_extremalF2 {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasDerivAt extremalF2 ((1 + I * z) / (1 - I * z) ^ 3) z := by
  rw [extremalF2_def]
  have hne := one_sub_mul_I_ne_zero hz
  have hid : HasDerivAt (fun w : ℂ ↦ w) 1 z := hasDerivAt_id z
  have hlin : HasDerivAt (fun w : ℂ ↦ 1 - I * w) (-I) z := by
    simpa using (hid.const_mul I).const_sub (1 : ℂ)
  have hden : HasDerivAt (fun w : ℂ ↦ (1 - I * w) ^ 2) (2 * (1 - I * z) ^ 1 * (-I)) z :=
    hlin.pow 2
  refine (hid.div hden (pow_ne_zero 2 hne)).congr_deriv ?_
  field_simp [hne]
  ring

/-- The rotated Koebe map `extremalF2` ($z \mapsto z / (1 - i z)^2$) belongs to the starlike
subclass $\mathcal{S}^\star$. -/
theorem isStarlikeUnivalent_extremalF2 : Complex.IsStarlikeUnivalent extremalF2 := by
  refine isStarlikeUnivalent_iff_re_pos.mpr
    ⟨isSchlicht_extremalF2.isNormalizedAnalytic, fun z hz hz0 ↦ ?_⟩
  have hne := one_sub_mul_I_ne_zero hz
  have hratio : z * deriv extremalF2 z / extremalF2 z = (1 + I * z) / (1 - I * z) := by
    rw [(hasDerivAt_extremalF2 hz).deriv, extremalF2_apply]
    field_simp [hz0, hne]
  rw [hratio]
  exact re_cayley_mul_I_pos hz

/-- Sharpness of $|A_2| \le 2$ on $\mathcal{S}^\star$ at `extremalF2`. -/
theorem norm_taylorCoeffZero_invFunOn_extremalF2_two :
    ‖Complex.taylorCoeffZero (Function.invFunOn extremalF2 (Metric.ball 0 1)) 2‖ = 2 := by
  rw [taylorCoeffZero_invFunOn_extremalF2_two, norm_mul, Complex.norm_I]; norm_num

/-- Sharpness of $|A_3| \le 5$ on $\mathcal{S}^\star$ at `extremalF2`. -/
theorem norm_taylorCoeffZero_invFunOn_extremalF2_three :
    ‖Complex.taylorCoeffZero (Function.invFunOn extremalF2 (Metric.ball 0 1)) 3‖ = 5 := by
  rw [taylorCoeffZero_invFunOn_extremalF2_three]; norm_num

/-- Sharpness of $|A_4| \le 14$ on $\mathcal{S}^\star$ at `extremalF2`. -/
theorem norm_taylorCoeffZero_invFunOn_extremalF2_four :
    ‖Complex.taylorCoeffZero (Function.invFunOn extremalF2 (Metric.ball 0 1)) 4‖ = 14 := by
  rw [taylorCoeffZero_invFunOn_extremalF2_four, norm_mul, Complex.norm_I]; norm_num

/-- Sharpness of $|T^s_{3,2}(f^{-1})| \le 416$ on $\mathcal{S}^\star$ at `extremalF2`
($f_2(z) = z / (1 - i z)^2$). -/
theorem norm_taylorSymmToeplitzDet_three_two_invFunOn_extremalF2 :
    ‖Complex.taylorSymmToeplitzDet (Function.invFunOn extremalF2 (Metric.ball 0 1)) 3 2‖ = 416 := by
  rw [taylorSymmToeplitzDet_three_two, taylorCoeffZero_invFunOn_extremalF2_two,
    taylorCoeffZero_invFunOn_extremalF2_three, taylorCoeffZero_invFunOn_extremalF2_four]
  have hval :
      (-2 * I - 14 * I) *
          ((-2 * I) ^ 2 - 2 * (-5 : ℂ) ^ 2 + (-2 * I) * (14 * I)) = 416 * I := by
    calc
      (-2 * I - 14 * I) * ((-2 * I) ^ 2 - 2 * (-5 : ℂ) ^ 2 + (-2 * I) * (14 * I))
          = (-16 * I) * (-50 - 24 * I ^ 2) := by ring
      _ = 416 * I := by rw [Complex.I_sq]; ring
  rw [hval, norm_mul, Complex.norm_I]; norm_num

/-- Simultaneous sharpness of all four symmetric Toeplitz bounds on $\mathcal{S}^\star$ at
`extremalF2`. -/
theorem extremalF2_symmToeplitzDet_invFunOn_sharp :
    Complex.IsStarlikeUnivalent extremalF2 ∧
      ‖Complex.taylorSymmToeplitzDet
        (Function.invFunOn extremalF2 (Metric.ball 0 1)) 2 2‖ = 29 ∧
      ‖Complex.taylorSymmToeplitzDet
        (Function.invFunOn extremalF2 (Metric.ball 0 1)) 2 3‖ = 221 ∧
      ‖Complex.taylorSymmToeplitzDet
        (Function.invFunOn extremalF2 (Metric.ball 0 1)) 3 2‖ = 416 ∧
      ‖Complex.taylorSymmToeplitzDet
        (Function.invFunOn extremalF2 (Metric.ball 0 1)) 3 1‖ = 24 :=
  ⟨isStarlikeUnivalent_extremalF2,
    norm_taylorSymmToeplitzDet_two_two_invFunOn_extremalF2,
    norm_taylorSymmToeplitzDet_two_three_invFunOn_extremalF2,
    norm_taylorSymmToeplitzDet_three_two_invFunOn_extremalF2,
    norm_taylorSymmToeplitzDet_three_one_invFunOn_extremalF2⟩

/-- The rational function `extremalF1` ($z \mapsto z / (1 - z + z^2)$) belongs to the starlike
subclass $\mathcal{S}^\star$. -/
theorem isStarlikeUnivalent_extremalF1 : Complex.IsStarlikeUnivalent extremalF1 := by
  refine isStarlikeUnivalent_iff_re_pos.mpr
    ⟨isSchlicht_extremalF1.isNormalizedAnalytic, fun z hz hz0 ↦ ?_⟩
  have hden : 1 - z + z ^ 2 ≠ 0 := by
    intro h0
    have hcube : 1 + z ^ 3 = 0 := by linear_combination (1 + z) * h0
    have hnorm : ‖z‖ ^ 3 = 1 := by
      rw [← norm_pow, show z ^ 3 = -1 by linear_combination hcube, norm_neg, norm_one]
    nlinarith [mem_ball_zero_iff.mp hz, norm_nonneg z, sq_nonneg ‖z‖]
  have hid : HasDerivAt (fun w : ℂ ↦ w) 1 z := hasDerivAt_id z
  have hd : HasDerivAt extremalF1 ((1 - z ^ 2) / (1 - z + z ^ 2) ^ 2) z := by
    rw [extremalF1_def]
    have hd_den : HasDerivAt (fun w : ℂ ↦ 1 - w + w ^ 2) (-1 + 2 * z) z := by
      simpa using (hid.const_sub 1).fun_add (hasDerivAt_pow 2 z)
    exact (hid.div hd_den hden).congr_deriv (by ring)
  have hratio : z * deriv extremalF1 z / extremalF1 z = (1 - z ^ 2) / (1 - z + z ^ 2) := by
    rw [hd.deriv, extremalF1_apply]; field_simp [hz0, hden]
  rw [hratio]
  have hdiv : (1 - z ^ 2) / (1 - z + z ^ 2) =
      ((1 - z ^ 2) * starRingEnd ℂ (1 - z + z ^ 2)) /
        (Complex.normSq (1 - z + z ^ 2) : ℂ) := by
    rw [div_eq_mul_inv, Complex.inv_def]; push_cast; ring
  rw [hdiv, Complex.div_ofReal_re]
  have hnum : ((1 - z ^ 2) * starRingEnd ℂ (1 - z + z ^ 2)).re =
      (1 - (z.re ^ 2 + z.im ^ 2)) * (1 + (z.re ^ 2 + z.im ^ 2) - z.re) := by
    simp only [sq, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im,
      Complex.one_re, Complex.one_im]
    ring
  rw [hnum]
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hr2 : z.re ^ 2 + z.im ^ 2 < 1 := by
    have hsq : ‖z‖ ^ 2 < 1 := by nlinarith [norm_nonneg z]
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at hsq
    nlinarith
  have hfac2 : 0 < 1 + (z.re ^ 2 + z.im ^ 2) - z.re := by
    nlinarith [sq_nonneg (z.re - 1 / 2), sq_nonneg z.im]
  exact div_pos (mul_pos (by linarith) hfac2) (Complex.normSq_pos.mpr hden)

/-- Explicit starlike counterexample to the printed `35 / 3` intermediate coefficient in
$A_2^2 - 2 A_3^2 + A_2 A_4$: on `extremalF1` ($z \mapsto z / (1 - z + z^2) \in \mathcal{S}^\star$),
$A_2^2 - 2 A_3^2 + A_2 A_4 = -3$, whereas replacing $+5 c_1 c_2$ by $+\frac{35}{3} c_1 c_2$ yields
$-14 / 3 \neq -3$. -/
theorem exists_starlike_symmToeplitz_factor_counterexample :
    ∃ f ω : ℂ → ℂ, Complex.IsStarlikeUnivalent f ∧ Complex.IsSchwarzMap ω ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 → z * deriv f z / f z = (1 + ω z) / (1 - ω z)) ∧
      Complex.taylorCoeffZero (Function.invFunOn f (Metric.ball 0 1)) 2 ^ 2 -
          2 * Complex.taylorCoeffZero (Function.invFunOn f (Metric.ball 0 1)) 3 ^ 2 +
          Complex.taylorCoeffZero (Function.invFunOn f (Metric.ball 0 1)) 2 *
            Complex.taylorCoeffZero (Function.invFunOn f (Metric.ball 0 1)) 4 ≠
        4 * Complex.taylorCoeffZero ω 1 ^ 2 - 2 * Complex.taylorCoeffZero ω 2 ^ 2 +
          (4 / 3 : ℂ) * Complex.taylorCoeffZero ω 1 *
            (Complex.taylorCoeffZero ω 3 +
              (35 / 3 : ℂ) * Complex.taylorCoeffZero ω 1 * Complex.taylorCoeffZero ω 2 -
              (33 / 2 : ℂ) * Complex.taylorCoeffZero ω 1 ^ 3) := by
  have hf : Complex.IsStarlikeUnivalent extremalF1 := isStarlikeUnivalent_extremalF1
  obtain ⟨ω, hω, hrep⟩ := exists_isSchwarzMap_of_isStarlikeUnivalent hf
  obtain ⟨ha2, ha3, ha4, -, -, -⟩ := taylorCoeffZero_of_isStarlikeUnivalent_schwarz hf hω hrep
  rw [taylorCoeffZero_extremalF1_two] at ha2
  rw [taylorCoeffZero_extremalF1_three] at ha3
  rw [taylorCoeffZero_extremalF1_four] at ha4
  have hc1 : Complex.taylorCoeffZero ω 1 = 1 / 2 := by linear_combination -ha2 / 2
  have hc2 : Complex.taylorCoeffZero ω 2 = -(3 / 4 : ℂ) := by
    rw [hc1] at ha3; linear_combination -ha3
  have hc3 : Complex.taylorCoeffZero ω 3 = -(3 / 8 : ℂ) := by
    rw [hc1, hc2] at ha4; linear_combination -3 / 2 * ha4
  refine ⟨extremalF1, ω, hf, hω, hrep, ?_⟩
  rw [taylorCoeffZero_invFunOn_extremalF1_two, taylorCoeffZero_invFunOn_extremalF1_three,
    taylorCoeffZero_invFunOn_extremalF1_four, hc1, hc2, hc3]
  norm_num

/-! ### Part 3: Convex subclass $\mathcal{C}$ — inverse coefficients and determinants -/

/-- Sharp bound $|A_2| \le 1$ for the second inverse Taylor coefficient of $f \in \mathcal{C}$,
proved under standard Lean axioms. -/
theorem norm_taylorCoeffZero_invFunOn_two_le_of_isConvexAnalytic {f : ℂ → ℂ}
    (hf : Complex.IsConvexAnalytic f) :
    ‖Complex.taylorCoeffZero (Function.invFunOn f (Metric.ball 0 1)) 2‖ ≤ 1 := by
  obtain ⟨ω, hω, hrep⟩ := exists_isSchwarzMap_of_isConvexAnalytic hf
  obtain ⟨-, -, -, hA2, -, -⟩ := taylorCoeffZero_of_isConvexAnalytic_schwarz hf hω hrep
  rw [hA2, norm_neg]
  exact hω.norm_taylorCoeffZero_le_one 1

/-- Sharp bound $|A_3| \le 1$ for the third inverse Taylor coefficient of $f \in \mathcal{C}$,
proved under standard Lean axioms. -/
theorem norm_taylorCoeffZero_invFunOn_three_le_of_isConvexAnalytic {f : ℂ → ℂ}
    (hf : Complex.IsConvexAnalytic f) :
    ‖Complex.taylorCoeffZero (Function.invFunOn f (Metric.ball 0 1)) 3‖ ≤ 1 := by
  obtain ⟨ω, hω, hrep⟩ := exists_isSchwarzMap_of_isConvexAnalytic hf
  obtain ⟨-, -, -, -, hA3, -⟩ := taylorCoeffZero_of_isConvexAnalytic_schwarz hf hω hrep
  have hc1 := hω.norm_taylorCoeffZero_le_one 1
  have hc2 := norm_taylorCoeffZero_two_le_of_isSchwarzMap hω
  rw [hA3, norm_mul, show ‖-(1 / 3 : ℂ)‖ = (1 / 3 : ℝ) by norm_num]
  calc
    (1 / 3 : ℝ) * ‖Complex.taylorCoeffZero ω 2 - 3 * Complex.taylorCoeffZero ω 1 ^ 2‖
        ≤ (1 / 3 : ℝ) *
            (‖Complex.taylorCoeffZero ω 2‖ + ‖3 * Complex.taylorCoeffZero ω 1 ^ 2‖) := by
          gcongr; exact norm_sub_le _ _
    _ = (1 / 3 : ℝ) *
          (‖Complex.taylorCoeffZero ω 2‖ + 3 * ‖Complex.taylorCoeffZero ω 1‖ ^ 2) := by
          rw [norm_mul, norm_pow, Complex.norm_ofNat]
    _ ≤ (1 / 3 : ℝ) *
          ((1 - ‖Complex.taylorCoeffZero ω 1‖ ^ 2) +
            3 * ‖Complex.taylorCoeffZero ω 1‖ ^ 2) := by gcongr
    _ ≤ 1 := by nlinarith [norm_nonneg (Complex.taylorCoeffZero ω 1)]

/-- Sharp bound $|A_4| \le 1$ for the fourth inverse Taylor coefficient of $f \in \mathcal{C}$,
proved under standard Lean axioms via the Prokhorov–Szynal parameter $(-5, 6) \in D_6$. -/
theorem norm_taylorCoeffZero_invFunOn_four_le_of_isConvexAnalytic {f : ℂ → ℂ}
    (hf : Complex.IsConvexAnalytic f) :
    ‖Complex.taylorCoeffZero (Function.invFunOn f (Metric.ball 0 1)) 4‖ ≤ 1 := by
  obtain ⟨ω, hω, hrep⟩ := exists_isSchwarzMap_of_isConvexAnalytic hf
  obtain ⟨-, -, -, -, -, hA4⟩ := taylorCoeffZero_of_isConvexAnalytic_schwarz hf hω hrep
  have hD6 : prokhorovRegionD6 (-5) 6 := by rw [prokhorovRegionD6_iff]; norm_num
  have hps := norm_prokhorovSzynal_le hω (Or.inr (Or.inl hD6))
  have hrew : Complex.taylorCoeffZero ω 3 -
        5 * Complex.taylorCoeffZero ω 1 * Complex.taylorCoeffZero ω 2 +
        6 * Complex.taylorCoeffZero ω 1 ^ 3 =
      Complex.taylorCoeffZero ω 3 +
        ((-5 : ℝ) : ℂ) * Complex.taylorCoeffZero ω 1 * Complex.taylorCoeffZero ω 2 +
        ((6 : ℝ) : ℂ) * Complex.taylorCoeffZero ω 1 ^ 3 := by push_cast; ring
  rw [hA4, hrew, norm_mul, show ‖-(1 / 6 : ℂ)‖ = (1 / 6 : ℝ) by norm_num]
  rw [show |(6 : ℝ)| = 6 by norm_num] at hps
  linarith

/-- Sharp bound $|T^s_{2,2}(f^{-1})| \le 2$ for $f \in \mathcal{C}$, proved under standard Lean
axioms. -/
theorem norm_taylorSymmToeplitzDet_two_two_invFunOn_le_of_isConvexAnalytic {f : ℂ → ℂ}
    (hf : Complex.IsConvexAnalytic f) :
    ‖Complex.taylorSymmToeplitzDet (Function.invFunOn f (Metric.ball 0 1)) 2 2‖ ≤ 2 := by
  rw [taylorSymmToeplitzDet_two_two]
  exact norm_sq_sub_sq_le (norm_taylorCoeffZero_invFunOn_two_le_of_isConvexAnalytic hf)
    (norm_taylorCoeffZero_invFunOn_three_le_of_isConvexAnalytic hf) (by norm_num)

/-- Sharp bound $|T^s_{2,3}(f^{-1})| \le 2$ for $f \in \mathcal{C}$, proved under standard Lean
axioms. -/
theorem norm_taylorSymmToeplitzDet_two_three_invFunOn_le_of_isConvexAnalytic {f : ℂ → ℂ}
    (hf : Complex.IsConvexAnalytic f) :
    ‖Complex.taylorSymmToeplitzDet (Function.invFunOn f (Metric.ball 0 1)) 2 3‖ ≤ 2 := by
  rw [taylorSymmToeplitzDet_two_three]
  exact norm_sq_sub_sq_le (norm_taylorCoeffZero_invFunOn_three_le_of_isConvexAnalytic hf)
    (norm_taylorCoeffZero_invFunOn_four_le_of_isConvexAnalytic hf) (by norm_num)

/-- Sharp bound $|T^s_{3,2}(f^{-1})| \le 4$ for $f \in \mathcal{C}$, proved under standard Lean
axioms via the Prokhorov–Szynal parameter $(3, -6) \in D_4$. -/
theorem norm_taylorSymmToeplitzDet_three_two_invFunOn_le_of_isConvexAnalytic {f : ℂ → ℂ}
    (hf : Complex.IsConvexAnalytic f) :
    ‖Complex.taylorSymmToeplitzDet (Function.invFunOn f (Metric.ball 0 1)) 3 2‖ ≤ 4 := by
  obtain ⟨ω, hω, hrep⟩ := exists_isSchwarzMap_of_isConvexAnalytic hf
  obtain ⟨-, -, -, hA2, hA3, hA4⟩ := taylorCoeffZero_of_isConvexAnalytic_schwarz hf hω hrep
  refine norm_symmToeplitzDet_three_two_le_of_schwarz_D4
    (α := 1) (β := 2 / 9) (γ := 1 / 6) (μ := 3) (ν := -6) (K := 1)
    hω (norm_taylorCoeffZero_invFunOn_two_le_of_isConvexAnalytic hf)
    (norm_taylorCoeffZero_invFunOn_four_le_of_isConvexAnalytic hf)
    (by norm_num) (by norm_num) (by norm_num)
    (by rw [prokhorovRegionD4_iff]; norm_num)
    (by rw [hA2, hA3, hA4]; push_cast; ring)
    (fun t ht0 ht1 ↦ by
      have hid : 1 * t + (2 / 9 : ℝ) * (1 - t) ^ 2 =
          1 - (1 / 9 : ℝ) * (1 - t) * (7 + 2 * t) := by ring
      nlinarith)
    (by norm_num)

/-- Combined sharp symmetric Toeplitz determinant bounds for inverse functions on $\mathcal{C}$:
$|T^s_{2,2}(f^{-1})| \le 2$, $|T^s_{2,3}(f^{-1})| \le 2$, and $|T^s_{3,2}(f^{-1})| \le 4$,
proved under standard Lean axioms. -/
theorem theorem5_symmToeplitzDet_invFunOn_of_isConvexAnalytic {f : ℂ → ℂ}
    (hf : Complex.IsConvexAnalytic f) :
    ‖Complex.taylorSymmToeplitzDet (Function.invFunOn f (Metric.ball 0 1)) 2 2‖ ≤ 2 ∧
      ‖Complex.taylorSymmToeplitzDet (Function.invFunOn f (Metric.ball 0 1)) 2 3‖ ≤ 2 ∧
      ‖Complex.taylorSymmToeplitzDet (Function.invFunOn f (Metric.ball 0 1)) 3 2‖ ≤ 4 :=
  ⟨norm_taylorSymmToeplitzDet_two_two_invFunOn_le_of_isConvexAnalytic hf,
    norm_taylorSymmToeplitzDet_two_three_invFunOn_le_of_isConvexAnalytic hf,
    norm_taylorSymmToeplitzDet_three_two_invFunOn_le_of_isConvexAnalytic hf⟩

/-- Sharp bound $|T^s_{3,1}(f^{-1})| \le 4$ for $f \in \mathcal{C}$, proved under standard Lean
axioms via the exact Schwarz identity $T^s_{3,1}(f^{-1}) = (1 - c_1^2)^2 - \frac{1}{9} c_2^2$. -/
theorem norm_taylorSymmToeplitzDet_three_one_invFunOn_le_of_isConvexAnalytic {f : ℂ → ℂ}
    (hf : Complex.IsConvexAnalytic f) :
    ‖Complex.taylorSymmToeplitzDet (Function.invFunOn f (Metric.ball 0 1)) 3 1‖ ≤ 4 := by
  obtain ⟨ω, hω, hrep⟩ := exists_isSchwarzMap_of_isConvexAnalytic hf
  obtain ⟨ha2, ha3, -, -, -, -⟩ := taylorCoeffZero_of_isConvexAnalytic_schwarz hf hω hrep
  rw [taylorSymmToeplitzDet_three_one_invFunOn hf.isSchlicht,
    taylorSymmToeplitzDet_three_one_of_one hf.isNormalizedAnalytic.taylorCoeffZero_eq_one,
    ha2, ha3]
  let c₁ : ℂ := Complex.taylorCoeffZero ω 1
  let c₂ : ℂ := Complex.taylorCoeffZero ω 2
  have hexp :
      1 - 2 * c₁ ^ 2 + 2 * c₁ ^ 2 * ((1 / 3 : ℂ) * (c₂ + 3 * c₁ ^ 2)) -
          ((1 / 3 : ℂ) * (c₂ + 3 * c₁ ^ 2)) ^ 2 =
        (1 - c₁ ^ 2) ^ 2 - (1 / 9 : ℂ) * c₂ ^ 2 := by ring
  change ‖1 - 2 * c₁ ^ 2 + 2 * c₁ ^ 2 * ((1 / 3 : ℂ) * (c₂ + 3 * c₁ ^ 2)) -
      ((1 / 3 : ℂ) * (c₂ + 3 * c₁ ^ 2)) ^ 2‖ ≤ 4
  rw [hexp]
  have hc1 : ‖c₁‖ ≤ 1 := hω.norm_taylorCoeffZero_le_one 1
  have hc2 : ‖c₂‖ ≤ 1 - ‖c₁‖ ^ 2 := norm_taylorCoeffZero_two_le_of_isSchwarzMap hω
  have h1 : ‖(1 - c₁ ^ 2) ^ 2‖ ≤ (1 + ‖c₁‖ ^ 2) ^ 2 := by
    rw [norm_pow]
    have hsub : ‖1 - c₁ ^ 2‖ ≤ 1 + ‖c₁‖ ^ 2 :=
      (norm_sub_le 1 (c₁ ^ 2)).trans (by rw [norm_one, norm_pow])
    gcongr
  have h2 : ‖(1 / 9 : ℂ) * c₂ ^ 2‖ ≤ (1 / 9 : ℝ) * (1 - ‖c₁‖ ^ 2) ^ 2 := by
    rw [norm_mul, norm_pow, show ‖(1 / 9 : ℂ)‖ = (1 / 9 : ℝ) by norm_num]; gcongr
  have ht_le : ‖c₁‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg c₁]
  have ht_nn : 0 ≤ ‖c₁‖ ^ 2 := sq_nonneg ‖c₁‖
  have htri := norm_sub_le ((1 - c₁ ^ 2) ^ 2) ((1 / 9 : ℂ) * c₂ ^ 2)
  have hpoly : (1 + ‖c₁‖ ^ 2) ^ 2 + (1 / 9 : ℝ) * (1 - ‖c₁‖ ^ 2) ^ 2 =
      (10 / 9 : ℝ) + (16 / 9 : ℝ) * ‖c₁‖ ^ 2 + (10 / 9 : ℝ) * (‖c₁‖ ^ 2) ^ 2 := by ring
  nlinarith

/-! ### Extremal witness `extremalConvex` on $\mathcal{C}$ -/

/-- The extremal convex univalent Möbius map $f(z) = z / (1 - i z)$ mapping $\mathbb{D}$ onto the
half-plane $\{w \in \mathbb{C} : \mathrm{Im}\,w > -1 / 2\}$. -/
noncomputable def extremalConvex (z : ℂ) : ℂ :=
  z / (1 - I * z)

/-- Definitional formula for `extremalConvex`. -/
theorem extremalConvex_def : extremalConvex = fun z : ℂ ↦ z / (1 - I * z) := by
  rfl

/-- Pointwise evaluation formula for `extremalConvex`. -/
@[simp, grind =] theorem extremalConvex_apply (z : ℂ) :
    extremalConvex z = z / (1 - I * z) := by
  rfl

private lemma hasDerivAt_extremalConvex {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasDerivAt extremalConvex (1 / (1 - I * z) ^ 2) z := by
  rw [extremalConvex_def]
  have hne := one_sub_mul_I_ne_zero hz
  have hid : HasDerivAt (fun w : ℂ ↦ w) 1 z := hasDerivAt_id z
  have hlin : HasDerivAt (fun w : ℂ ↦ 1 - I * w) (-I) z := by
    simpa using (hid.const_mul I).const_sub (1 : ℂ)
  refine (hid.div hlin hne).congr_deriv ?_
  field_simp [hne]
  ring

/-- On the open unit disc $\mathbb{D}$, `extremalConvex` has derivative $1 / (1 - i z)^2$. -/
theorem deriv_extremalConvex {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    deriv extremalConvex z = 1 / (1 - I * z) ^ 2 :=
  (hasDerivAt_extremalConvex hz).deriv

private lemma deriv_deriv_extremalConvex {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    deriv (deriv extremalConvex) z = 2 * I / (1 - I * z) ^ 3 := by
  have hev : deriv extremalConvex =ᶠ[𝓝 z] fun w : ℂ ↦ ((1 - I * w) ^ 2)⁻¹ := by
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    rw [deriv_extremalConvex hw, one_div]
  rw [hev.deriv_eq]
  have hne := one_sub_mul_I_ne_zero hz
  have hlin : HasDerivAt (fun w : ℂ ↦ 1 - I * w) (-I) z := by
    simpa using ((hasDerivAt_id z).const_mul I).const_sub (1 : ℂ)
  have hsq : HasDerivAt (fun w : ℂ ↦ (1 - I * w) ^ 2) (2 * (1 - I * z) ^ 1 * (-I)) z :=
    hlin.pow 2
  refine (hsq.inv (pow_ne_zero 2 hne)).deriv.trans ?_
  field_simp [hne]

private lemma convex_cayley_extremalConvex {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    1 + z * deriv (deriv extremalConvex) z / deriv extremalConvex z =
      (1 + I * z) / (1 - I * z) := by
  set u : ℂ := 1 - I * z
  have hu : u ≠ 0 := one_sub_mul_I_ne_zero hz
  have hIz : I * z = 1 - u := by dsimp [u]; ring
  rw [deriv_extremalConvex hz, deriv_deriv_extremalConvex hz]
  change 1 + z * (2 * I / u ^ 3) / (1 / u ^ 2) = (1 + I * z) / u
  have hmul : z * (2 * I / u ^ 3) / (1 / u ^ 2) = 2 * (I * z) / u := by
    field_simp [hu]
  rw [hmul, one_add_div hu, hIz]
  ring

/-- `extremalConvex` ($z \mapsto z / (1 - i z)$) belongs to the convex subclass $\mathcal{C}$. -/
theorem isConvexAnalytic_extremalConvex : Complex.IsConvexAnalytic extremalConvex := by
  refine isConvexAnalytic_iff_re_pos.mpr ⟨Complex.isNormalizedAnalytic_iff.mpr ⟨fun z hz ↦
      (hasDerivAt_extremalConvex hz).differentiableAt.differentiableWithinAt,
      by simp, ?_⟩, fun z hz ↦ ?_⟩
  · rw [deriv_extremalConvex (mem_ball_self one_pos)]; simp
  · rw [convex_cayley_extremalConvex hz]; exact re_cayley_mul_I_pos hz

private lemma extremalConvex_coeffs :
    Complex.taylorCoeffZero extremalConvex 2 = I ∧
      Complex.taylorCoeffZero extremalConvex 3 = -1 ∧
      Complex.taylorCoeffZero extremalConvex 4 = -I ∧
      Complex.taylorCoeffZero (Function.invFunOn extremalConvex (Metric.ball 0 1)) 2 = -I ∧
      Complex.taylorCoeffZero (Function.invFunOn extremalConvex (Metric.ball 0 1)) 3 = -1 ∧
      Complex.taylorCoeffZero (Function.invFunOn extremalConvex (Metric.ball 0 1)) 4 = I := by
  obtain ⟨ha2, ha3, ha4, hA2, hA3, hA4⟩ := taylorCoeffZero_of_isConvexAnalytic_schwarz
    isConvexAnalytic_extremalConvex isSchwarzMap_mul_I
    (fun _ hz ↦ convex_cayley_extremalConvex hz)
  have hc1 : Complex.taylorCoeffZero (fun z : ℂ ↦ I * z) 1 = I := by simp
  have hc2 : Complex.taylorCoeffZero (fun z : ℂ ↦ I * z) 2 = 0 := by simp [taylorCoeffZero_mul_I]
  have hc3 : Complex.taylorCoeffZero (fun z : ℂ ↦ I * z) 3 = 0 := by simp [taylorCoeffZero_mul_I]
  rw [hc1, hc2] at ha3 hA3
  rw [hc1, hc2, hc3] at ha4 hA4
  rw [hc1] at ha2 hA2
  have hI3 : I ^ 3 = -I := by
    calc
      I ^ 3 = I ^ 2 * I := by ring
      _ = -I := by rw [Complex.I_sq]; ring
  refine ⟨ha2, ?_, ?_, hA2, ?_, ?_⟩
  · rw [ha3, zero_add, Complex.I_sq]; ring
  · rw [ha4, hI3]; ring
  · rw [hA3, zero_sub, Complex.I_sq]; ring
  · rw [hA4, hI3]; ring

/-- Second Taylor coefficient $a_2 = i$ of `extremalConvex`. -/
theorem taylorCoeffZero_extremalConvex_two : Complex.taylorCoeffZero extremalConvex 2 = I :=
  extremalConvex_coeffs.1

/-- Third Taylor coefficient $a_3 = -1$ of `extremalConvex`. -/
theorem taylorCoeffZero_extremalConvex_three : Complex.taylorCoeffZero extremalConvex 3 = -1 :=
  extremalConvex_coeffs.2.1

/-- Fourth Taylor coefficient $a_4 = -i$ of `extremalConvex`. -/
theorem taylorCoeffZero_extremalConvex_four : Complex.taylorCoeffZero extremalConvex 4 = -I :=
  extremalConvex_coeffs.2.2.1

/-- Second inverse Taylor coefficient $A_2 = -i$ of
`Function.invFunOn extremalConvex (Metric.ball 0 1)`. -/
theorem taylorCoeffZero_invFunOn_extremalConvex_two :
    Complex.taylorCoeffZero (Function.invFunOn extremalConvex (Metric.ball 0 1)) 2 = -I :=
  extremalConvex_coeffs.2.2.2.1

/-- Third inverse Taylor coefficient $A_3 = -1$ of
`Function.invFunOn extremalConvex (Metric.ball 0 1)`. -/
theorem taylorCoeffZero_invFunOn_extremalConvex_three :
    Complex.taylorCoeffZero (Function.invFunOn extremalConvex (Metric.ball 0 1)) 3 = -1 :=
  extremalConvex_coeffs.2.2.2.2.1

/-- Fourth inverse Taylor coefficient $A_4 = i$ of
`Function.invFunOn extremalConvex (Metric.ball 0 1)`. -/
theorem taylorCoeffZero_invFunOn_extremalConvex_four :
    Complex.taylorCoeffZero (Function.invFunOn extremalConvex (Metric.ball 0 1)) 4 = I :=
  extremalConvex_coeffs.2.2.2.2.2

/-- Sharpness of $|A_2| \le 1$ on $\mathcal{C}$ at `extremalConvex`. -/
theorem norm_taylorCoeffZero_invFunOn_extremalConvex_two :
    ‖Complex.taylorCoeffZero (Function.invFunOn extremalConvex (Metric.ball 0 1)) 2‖ = 1 := by
  rw [taylorCoeffZero_invFunOn_extremalConvex_two]; simp

/-- Sharpness of $|A_3| \le 1$ on $\mathcal{C}$ at `extremalConvex`. -/
theorem norm_taylorCoeffZero_invFunOn_extremalConvex_three :
    ‖Complex.taylorCoeffZero (Function.invFunOn extremalConvex (Metric.ball 0 1)) 3‖ = 1 := by
  rw [taylorCoeffZero_invFunOn_extremalConvex_three]; norm_num

/-- Sharpness of $|A_4| \le 1$ on $\mathcal{C}$ at `extremalConvex`. -/
theorem norm_taylorCoeffZero_invFunOn_extremalConvex_four :
    ‖Complex.taylorCoeffZero (Function.invFunOn extremalConvex (Metric.ball 0 1)) 4‖ = 1 := by
  rw [taylorCoeffZero_invFunOn_extremalConvex_four]; simp

/-- Sharpness of $|T^s_{2,2}(f^{-1})| \le 2$ on $\mathcal{C}$ at `extremalConvex`. -/
theorem norm_taylorSymmToeplitzDet_two_two_invFunOn_extremalConvex :
    ‖Complex.taylorSymmToeplitzDet
      (Function.invFunOn extremalConvex (Metric.ball 0 1)) 2 2‖ = 2 := by
  rw [taylorSymmToeplitzDet_two_two, taylorCoeffZero_invFunOn_extremalConvex_two,
    taylorCoeffZero_invFunOn_extremalConvex_three]
  have hval : (-I) ^ 2 - (-1 : ℂ) ^ 2 = -2 := by rw [neg_sq, Complex.I_sq]; norm_num
  rw [hval]; norm_num

/-- Sharpness of $|T^s_{2,3}(f^{-1})| \le 2$ on $\mathcal{C}$ at `extremalConvex`. -/
theorem norm_taylorSymmToeplitzDet_two_three_invFunOn_extremalConvex :
    ‖Complex.taylorSymmToeplitzDet
      (Function.invFunOn extremalConvex (Metric.ball 0 1)) 2 3‖ = 2 := by
  rw [taylorSymmToeplitzDet_two_three, taylorCoeffZero_invFunOn_extremalConvex_three,
    taylorCoeffZero_invFunOn_extremalConvex_four]
  have hval : (-1 : ℂ) ^ 2 - I ^ 2 = 2 := by rw [Complex.I_sq]; norm_num
  rw [hval]; norm_num

/-- Sharpness of $|T^s_{3,2}(f^{-1})| \le 4$ on $\mathcal{C}$ at `extremalConvex`. -/
theorem norm_taylorSymmToeplitzDet_three_two_invFunOn_extremalConvex :
    ‖Complex.taylorSymmToeplitzDet
      (Function.invFunOn extremalConvex (Metric.ball 0 1)) 3 2‖ = 4 := by
  rw [taylorSymmToeplitzDet_three_two, taylorCoeffZero_invFunOn_extremalConvex_two,
    taylorCoeffZero_invFunOn_extremalConvex_three, taylorCoeffZero_invFunOn_extremalConvex_four]
  have hval : (-I - I) * ((-I) ^ 2 - 2 * (-1 : ℂ) ^ 2 + (-I) * I) = 4 * I := by ring
  rw [hval, norm_mul, Complex.norm_I]; norm_num

/-- Sharpness of $|T^s_{3,1}(f^{-1})| \le 4$ on $\mathcal{C}$ at `extremalConvex`. -/
theorem norm_taylorSymmToeplitzDet_three_one_invFunOn_extremalConvex :
    ‖Complex.taylorSymmToeplitzDet
      (Function.invFunOn extremalConvex (Metric.ball 0 1)) 3 1‖ = 4 := by
  rw [taylorSymmToeplitzDet_three_one_of_one
    (taylorCoeffZero_invFunOn_one isConvexAnalytic_extremalConvex.isSchlicht),
    taylorCoeffZero_invFunOn_extremalConvex_two, taylorCoeffZero_invFunOn_extremalConvex_three]
  have hval : 1 - 2 * (-I) ^ 2 + 2 * (-I) ^ 2 * (-1 : ℂ) - (-1 : ℂ) ^ 2 = 4 := by
    rw [neg_sq, Complex.I_sq]; norm_num
  rw [hval]; norm_num

/-- Simultaneous sharpness of all four symmetric Toeplitz bounds on $\mathcal{C}$ at
`extremalConvex`. -/
theorem extremalConvex_symmToeplitzDet_invFunOn_sharp :
    Complex.IsConvexAnalytic extremalConvex ∧
      ‖Complex.taylorSymmToeplitzDet
        (Function.invFunOn extremalConvex (Metric.ball 0 1)) 2 2‖ = 2 ∧
      ‖Complex.taylorSymmToeplitzDet
        (Function.invFunOn extremalConvex (Metric.ball 0 1)) 2 3‖ = 2 ∧
      ‖Complex.taylorSymmToeplitzDet
        (Function.invFunOn extremalConvex (Metric.ball 0 1)) 3 2‖ = 4 ∧
      ‖Complex.taylorSymmToeplitzDet
        (Function.invFunOn extremalConvex (Metric.ball 0 1)) 3 1‖ = 4 :=
  ⟨isConvexAnalytic_extremalConvex,
    norm_taylorSymmToeplitzDet_two_two_invFunOn_extremalConvex,
    norm_taylorSymmToeplitzDet_two_three_invFunOn_extremalConvex,
    norm_taylorSymmToeplitzDet_three_two_invFunOn_extremalConvex,
    norm_taylorSymmToeplitzDet_three_one_invFunOn_extremalConvex⟩

end Papers.arxiv_2512_21007
