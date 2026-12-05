module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryokichi Tanaka, "Cutoff for congestion
   dynamics and related generalized exclusion processes", arXiv:2502.06071,
   https://arxiv.org/abs/2502.06071v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Peres–Tanaka–Zhai Smoothed Euclidean Norm

This module formalizes the smoothed Euclidean norm
$\varphi_n(x) = \|x\| + \frac{1}{\sqrt{n}} e^{-\sqrt{n}\|x\|} - \frac{1}{\sqrt{n}}$
on `EuclideanSpace ℝ (Fin Q)`, establishing convexity, $1$-Lipschitz subadditivity, the quadratic
Taylor upper bound (Peres–Tanaka–Zhai Lemma 3.6), and global Fréchet differentiability under
standard Lean axioms.

## Main declarations

* `smoothedNorm`, `smoothedNormGrad`, `convexOn_smoothedNorm`, `smoothedNorm_add_le_add_norm`,
  `smoothedNorm_smul_add_le`, `smoothedNorm_add_le`, `hasFDerivAt_smoothedNorm`.

## Source correspondence

`20250207congestion.tex` (`arXiv:2502.06071`):
* `\label{Lem:load_matrix_square_root}` (lines 1374–1393).

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators Topology RealInnerProductSpace
open Filter Finset

namespace Papers.arxiv_2502_06071

/-! ### 5. Peres–Tanaka–Zhai Smoothed Norm -/

/-- Smoothed Euclidean norm $\varphi_n(x) = \|x\| + \frac{1}{\sqrt{n}} e^{-\sqrt{n}\|x\|} -
\frac{1}{\sqrt{n}}$ on `EuclideanSpace ℝ (Fin Q)`. -/
noncomputable def smoothedNorm {Q : ℕ} (n : ℕ) (x : EuclideanSpace ℝ (Fin Q)) : ℝ :=
  ‖x‖ + Real.exp (-Real.sqrt (n : ℝ) * ‖x‖) / Real.sqrt (n : ℝ) - 1 / Real.sqrt (n : ℝ)
/-- Definitional equality for `smoothedNorm`. -/
lemma smoothedNorm_def {Q : ℕ} (n : ℕ) (x : EuclideanSpace ℝ (Fin Q)) :
    smoothedNorm n x =
      ‖x‖ + Real.exp (-Real.sqrt (n : ℝ) * ‖x‖) / Real.sqrt (n : ℝ) - 1 / Real.sqrt (n : ℝ) := rfl
/-- Evaluation formula for `smoothedNorm`. -/
lemma smoothedNorm_apply {Q : ℕ} (n : ℕ) (x : EuclideanSpace ℝ (Fin Q)) :
    smoothedNorm n x =
      ‖x‖ + Real.exp (-Real.sqrt (n : ℝ) * ‖x‖) / Real.sqrt (n : ℝ) - 1 / Real.sqrt (n : ℝ) := rfl

/-- Gradient vector $\nabla \varphi_n(x) = \frac{1 - e^{-\sqrt{n}\|x\|}}{\|x\|} x$ (equal to $0$ at
$x = 0$) of `smoothedNorm`. -/
noncomputable def smoothedNormGrad {Q : ℕ} (n : ℕ) (x : EuclideanSpace ℝ (Fin Q)) :
    EuclideanSpace ℝ (Fin Q) :=
  if x = 0 then 0 else ((1 - Real.exp (-Real.sqrt (n : ℝ) * ‖x‖)) / ‖x‖) • x
/-- Definitional equality for `smoothedNormGrad`. -/
lemma smoothedNormGrad_def {Q : ℕ} (n : ℕ) (x : EuclideanSpace ℝ (Fin Q)) :
    smoothedNormGrad n x =
      if x = 0 then 0 else ((1 - Real.exp (-Real.sqrt (n : ℝ) * ‖x‖)) / ‖x‖) • x := rfl

/-- At $x = 0$, `smoothedNorm n 0 = 0`. -/
@[simp, grind =]
lemma smoothedNorm_zero {Q : ℕ} (n : ℕ) : smoothedNorm (Q := Q) n 0 = 0 := by
  simp [smoothedNorm_apply]

/-- At $x = 0$, `smoothedNormGrad n 0 = 0`. -/
@[simp, grind =]
lemma smoothedNormGrad_zero {Q : ℕ} (n : ℕ) : smoothedNormGrad (Q := Q) n 0 = 0 := by
  simp [smoothedNormGrad_def]

/-- Nonnegativity of `smoothedNorm n x` for all $n$ and $x$. -/
theorem smoothedNorm_nonneg {Q : ℕ} (n : ℕ) (x : EuclideanSpace ℝ (Fin Q)) :
    0 ≤ smoothedNorm n x := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [smoothedNorm_apply]
  · have ha : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
    have hexp := Real.add_one_le_exp (-Real.sqrt (n : ℝ) * ‖x‖)
    have hnum : 0 ≤ Real.sqrt (n : ℝ) * ‖x‖ + Real.exp (-Real.sqrt (n : ℝ) * ‖x‖) - 1 := by
      linarith
    have heq : smoothedNorm n x =
        (Real.sqrt (n : ℝ) * ‖x‖ + Real.exp (-Real.sqrt (n : ℝ) * ‖x‖) - 1) /
          Real.sqrt (n : ℝ) := by
      rw [smoothedNorm_apply]; field_simp [ha.ne']
    rw [heq]; exact div_nonneg hnum ha.le

/-- Upper norm comparison: `smoothedNorm n x ≤ ‖x‖`. -/
theorem smoothedNorm_le_norm {Q : ℕ} (n : ℕ) (x : EuclideanSpace ℝ (Fin Q)) :
    smoothedNorm n x ≤ ‖x‖ := by
  rw [smoothedNorm_apply]
  have hexp : Real.exp (-Real.sqrt (n : ℝ) * ‖x‖) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [Real.sqrt_nonneg (n : ℝ), norm_nonneg x])
  have hdiv : Real.exp (-Real.sqrt (n : ℝ) * ‖x‖) / Real.sqrt (n : ℝ) ≤ 1 / Real.sqrt (n : ℝ) :=
    div_le_div_of_nonneg_right hexp (Real.sqrt_nonneg _)
  linarith

/-- Lower norm comparison: `‖x‖ - 1 / √n ≤ smoothedNorm n x`. -/
theorem norm_sub_inv_sqrt_le_smoothedNorm {Q : ℕ} (n : ℕ) (x : EuclideanSpace ℝ (Fin Q)) :
    ‖x‖ - 1 / Real.sqrt (n : ℝ) ≤ smoothedNorm n x := by
  rw [smoothedNorm_apply]
  have : 0 ≤ Real.exp (-Real.sqrt (n : ℝ) * ‖x‖) / Real.sqrt (n : ℝ) := by positivity
  linarith

/-- Gradient norm bound `‖smoothedNormGrad n x‖ ≤ 1`. -/
theorem norm_smoothedNormGrad_le_one {Q : ℕ} (n : ℕ) (x : EuclideanSpace ℝ (Fin Q)) :
    ‖smoothedNormGrad n x‖ ≤ 1 := by
  rw [smoothedNormGrad_def]
  by_cases hx : x = 0
  · simp [hx]
  · rw [ite_eq_right hx, norm_smul, Real.norm_eq_abs]
    have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hexp_le : Real.exp (-Real.sqrt (n : ℝ) * ‖x‖) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [Real.sqrt_nonneg (n : ℝ), hnorm_pos])
    have hexp_pos : 0 < Real.exp (-Real.sqrt (n : ℝ) * ‖x‖) := Real.exp_pos _
    rw [abs_of_nonneg (div_nonneg (by linarith) hnorm_pos.le), div_mul_cancel₀ _ hnorm_pos.ne']
    linarith

/-- Supporting hyperplane inequality: for $n > 0$,
`smoothedNorm n x + ⟪smoothedNormGrad n x, h⟫ ≤ smoothedNorm n (x + h)`. -/
theorem smoothedNorm_ge_add_inner_grad {Q : ℕ} {n : ℕ} (hn : 0 < n)
    (x h : EuclideanSpace ℝ (Fin Q)) :
    smoothedNorm n x + inner ℝ (smoothedNormGrad n x) h ≤ smoothedNorm n (x + h) := by
  have ha : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  let u₀ := Real.sqrt (n : ℝ) * ‖x‖
  let u₁ := Real.sqrt (n : ℝ) * ‖x + h‖
  have hinner_le : inner ℝ (smoothedNormGrad n x) h ≤
      (1 - Real.exp (-u₀)) * (‖x + h‖ - ‖x‖) := by
    rw [smoothedNormGrad_def]
    by_cases hx : x = 0
    · subst hx; simp [u₀]
    · rw [ite_eq_right hx, real_inner_smul_left]
      have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have hcs : inner ℝ x (x + h) ≤ ‖x‖ * ‖x + h‖ := real_inner_le_norm x (x + h)
      have hxh : inner ℝ x h ≤ ‖x‖ * (‖x + h‖ - ‖x‖) := by
        have hid : inner ℝ x (x + h) = ‖x‖ ^ 2 + inner ℝ x h := by
          rw [inner_add_right, real_inner_self_eq_norm_sq]
        nlinarith
      have h1m_nn : 0 ≤ 1 - Real.exp (-u₀) :=
        sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by dsimp only [u₀]; nlinarith))
      rw [neg_mul]
      calc ((1 - Real.exp (-u₀)) / ‖x‖) * inner ℝ x h
          ≤ ((1 - Real.exp (-u₀)) / ‖x‖) * (‖x‖ * (‖x + h‖ - ‖x‖)) :=
            mul_le_mul_of_nonneg_left hxh (div_nonneg h1m_nn hr.le)
        _ = (1 - Real.exp (-u₀)) * (‖x + h‖ - ‖x‖) := by field_simp [hr.ne']
  have hexp_ineq : Real.exp (-u₀) * (1 - (u₁ - u₀)) ≤ Real.exp (-u₁) := by
    have h2 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-(u₁ - u₀))) (Real.exp_pos (-u₀)).le
    rw [← Real.exp_add, show -u₀ + -(u₁ - u₀) = -u₁ by ring] at h2
    linarith
  have h1d : (u₀ + Real.exp (-u₀) - 1) + (1 - Real.exp (-u₀)) * (u₁ - u₀) ≤
      u₁ + Real.exp (-u₁) - 1 := by linarith
  have hdiv := div_le_div_of_nonneg_right h1d ha.le
  have hlhs : ((u₀ + Real.exp (-u₀) - 1) + (1 - Real.exp (-u₀)) * (u₁ - u₀)) / Real.sqrt (n : ℝ) =
      smoothedNorm n x + (1 - Real.exp (-u₀)) * (‖x + h‖ - ‖x‖) := by
    dsimp only [u₀, u₁]; rw [smoothedNorm_apply, neg_mul]; field_simp [ha.ne']
  have hrhs : (u₁ + Real.exp (-u₁) - 1) / Real.sqrt (n : ℝ) = smoothedNorm n (x + h) := by
    dsimp only [u₁]; rw [smoothedNorm_apply, neg_mul]; field_simp [ha.ne']
  linarith

/-- Convexity of `smoothedNorm n` on `EuclideanSpace ℝ (Fin Q)`. -/
theorem convexOn_smoothedNorm {Q : ℕ} (n : ℕ) :
    ConvexOn ℝ Set.univ (smoothedNorm (Q := Q) n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have heq : smoothedNorm (Q := Q) 0 = norm := by ext x; simp [smoothedNorm_def]
    rw [heq]; exact convexOn_univ_norm
  · refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    let z := a • x + b • y
    have hx := smoothedNorm_ge_add_inner_grad hn z (x - z)
    have hy := smoothedNorm_ge_add_inner_grad hn z (y - z)
    have hzx : z + (x - z) = x := add_sub_cancel z x
    have hzy : z + (y - z) = y := add_sub_cancel z y
    rw [hzx] at hx; rw [hzy] at hy
    have hcomb := add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
    have hlin : a * inner ℝ (smoothedNormGrad n z) (x - z) +
        b * inner ℝ (smoothedNormGrad n z) (y - z) = 0 := by
      rw [← real_inner_smul_right, ← real_inner_smul_right, ← inner_add_right]
      have hz0 : a • (x - z) + b • (y - z) = 0 := by
        ext i; simp only [z, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.zero_apply,
          smul_eq_mul]
        linear_combination (-(x i) * a - y i * b) * hab
      rw [hz0, inner_zero_right]
    have hsum : a * smoothedNorm n z + b * smoothedNorm n z = smoothedNorm n z := by
      rw [← add_mul, hab, one_mul]
    simp only [smul_eq_mul]; change smoothedNorm n z ≤ _; linarith

/-- $1$-Lipschitz subadditivity of `smoothedNorm`:
`smoothedNorm n (x + y) ≤ smoothedNorm n x + ‖y‖`. -/
theorem smoothedNorm_add_le_add_norm {Q : ℕ} (n : ℕ) (x y : EuclideanSpace ℝ (Fin Q)) :
    smoothedNorm n (x + y) ≤ smoothedNorm n x + ‖y‖ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa [smoothedNorm_apply] using norm_add_le x y
  · have hsup := smoothedNorm_ge_add_inner_grad hn (x + y) (-y)
    rw [add_neg_cancel_right, inner_neg_right] at hsup
    have hcs : |inner ℝ (smoothedNormGrad n (x + y)) y| ≤ ‖y‖ := by
      calc |inner ℝ (smoothedNormGrad n (x + y)) y|
          ≤ ‖smoothedNormGrad n (x + y)‖ * ‖y‖ := abs_real_inner_le_norm _ _
        _ ≤ 1 * ‖y‖ := mul_le_mul_of_nonneg_right (norm_smoothedNormGrad_le_one n (x + y))
            (norm_nonneg y)
        _ = ‖y‖ := one_mul _
    linarith [(abs_le.mp hcs).2]

/-- Contractive-scaling inequality: for $\theta \in [0, 1]$,
`smoothedNorm n (θ • x + y) ≤ θ * smoothedNorm n x + ‖y‖`. -/
theorem smoothedNorm_smul_add_le {Q : ℕ} (n : ℕ) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (x y : EuclideanSpace ℝ (Fin Q)) :
    smoothedNorm n (θ • x + y) ≤ θ * smoothedNorm n x + ‖y‖ := by
  have hconv := (convexOn_smoothedNorm (Q := Q) n).2 (Set.mem_univ x) (Set.mem_univ 0)
    hθ0 (sub_nonneg.mpr hθ1) (add_sub_cancel θ 1)
  simp only [smul_zero, add_zero, smoothedNorm_zero, smul_eq_mul, mul_zero] at hconv
  have hlip := smoothedNorm_add_le_add_norm n (θ • x) y
  linarith

private lemma exp_neg_quad_bound {u₀ u₁ : ℝ} (hu₀ : 0 ≤ u₀) (hu₁ : 0 ≤ u₁) :
    Real.exp (-u₁) - Real.exp (-u₀) + Real.exp (-u₀) * (u₁ - u₀) ≤ (u₁ - u₀) ^ 2 / 2 := by
  by_cases hle : u₀ ≤ u₁
  · let d := u₁ - u₀
    have hd : 0 ≤ d := sub_nonneg.mpr hle
    let f₁ : ℝ → ℝ := fun t ↦ t ^ 2 / 2 - t + 1 - Real.exp (-t)
    have hf₁_mono : Monotone f₁ := monotone_of_hasDerivAt_nonneg
      (f' := fun t ↦ t - 1 + Real.exp (-t))
      (fun t ↦ by
        have h : HasDerivAt f₁
            (((2 : ℕ) : ℝ) * t ^ (2 - 1) * 1 / 2 - 1 + 0 - Real.exp (-t) * (-1)) t :=
          (((((hasDerivAt_id t).pow 2).div_const 2).sub (hasDerivAt_id t)).add
            (hasDerivAt_const t 1)).sub (hasDerivAt_id t).neg.exp
        exact h.congr_deriv (by norm_num))
      (fun t ↦ show 0 ≤ t - 1 + Real.exp (-t) by linarith [Real.add_one_le_exp (-t)])
    have hf₁_d : 0 ≤ f₁ d := by simpa [f₁] using hf₁_mono hd
    have hfactor : Real.exp (-u₁) - Real.exp (-u₀) + Real.exp (-u₀) * d =
        Real.exp (-u₀) * (Real.exp (-d) - 1 + d) := by
      have : -u₁ = -u₀ + -d := by dsimp only [d]; ring
      rw [this, Real.exp_add]; ring
    have hexp_le1 : Real.exp (-u₀) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hpos_term : 0 ≤ Real.exp (-d) - 1 + d := by linarith [Real.add_one_le_exp (-d)]
    change Real.exp (-u₁) - Real.exp (-u₀) + Real.exp (-u₀) * d ≤ d ^ 2 / 2
    rw [hfactor]
    calc Real.exp (-u₀) * (Real.exp (-d) - 1 + d)
        ≤ 1 * (Real.exp (-d) - 1 + d) := mul_le_mul_of_nonneg_right hexp_le1 hpos_term
      _ ≤ d ^ 2 / 2 := by dsimp only [f₁] at hf₁_d; linarith
  · push Not at hle
    let δ := u₀ - u₁
    have hδ : 0 ≤ δ := sub_nonneg.mpr hle.le
    let f₂ : ℝ → ℝ := fun t ↦ t ^ 2 / 2 - 1 + (1 + t) * Real.exp (-t)
    have hf₂_mono : Monotone f₂ := monotone_of_hasDerivAt_nonneg
      (f' := fun t ↦ t * (1 - Real.exp (-t)))
      (fun t ↦ by
        have h : HasDerivAt f₂
            (((2 : ℕ) : ℝ) * t ^ (2 - 1) * 1 / 2 - 0 +
              ((0 + 1) * Real.exp (-t) + (1 + t) * (Real.exp (-t) * (-1)))) t :=
          ((((hasDerivAt_id t).pow 2).div_const 2).sub (hasDerivAt_const t 1)).add
            (((hasDerivAt_const t 1).add (hasDerivAt_id t)).mul (hasDerivAt_id t).neg.exp)
        exact h.congr_deriv (by norm_num; ring))
      (fun t ↦ by
        rcases le_or_gt 0 t with ht | ht
        · exact mul_nonneg ht (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith)))
        · exact mul_nonneg_of_nonpos_of_nonpos ht.le
            (sub_nonpos.mpr (Real.one_le_exp (by linarith))))
    have hf₂_δ : 0 ≤ f₂ δ := by simpa [f₂] using hf₂_mono hδ
    have hfactor : Real.exp (-u₁) - Real.exp (-u₀) + Real.exp (-u₀) * (u₁ - u₀) =
        Real.exp (-u₁) * (1 - (1 + δ) * Real.exp (-δ)) := by
      have : -u₀ = -u₁ + -δ := by dsimp only [δ]; ring
      rw [this, Real.exp_add]; dsimp only [δ]; ring
    have hexp_le1 : Real.exp (-u₁) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hpos_term : 0 ≤ 1 - (1 + δ) * Real.exp (-δ) := by
      have hmul := mul_le_mul_of_nonneg_right (Real.add_one_le_exp δ) (Real.exp_pos (-δ)).le
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul; linarith
    rw [hfactor, show (u₁ - u₀) ^ 2 = δ ^ 2 by dsimp only [δ]; ring]
    calc Real.exp (-u₁) * (1 - (1 + δ) * Real.exp (-δ))
        ≤ 1 * (1 - (1 + δ) * Real.exp (-δ)) := mul_le_mul_of_nonneg_right hexp_le1 hpos_term
      _ ≤ δ ^ 2 / 2 := by dsimp only [f₂] at hf₂_δ; linarith

/-- Quadratic Taylor upper bound for `smoothedNorm` (Peres–Tanaka–Zhai Lemma 3.6): for every
$n > 0$ and $x, h \in \mathbb{R}^Q$,
$\varphi_n(x + h) \le \varphi_n(x) + \langle \nabla \varphi_n(x), h \rangle +
\frac{\sqrt{n}}{2} \|h\|^2$. -/
theorem smoothedNorm_add_le {Q : ℕ} {n : ℕ} (hn : 0 < n) (x h : EuclideanSpace ℝ (Fin Q)) :
    smoothedNorm n (x + h) ≤
      smoothedNorm n x + inner ℝ (smoothedNormGrad n x) h + (Real.sqrt (n : ℝ) / 2) * ‖h‖ ^ 2 := by
  let a := Real.sqrt (n : ℝ)
  have ha : 0 < a := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  let r := ‖x‖
  let s := ‖x + h‖
  let u₀ := a * r
  let u₁ := a * s
  have hu₀ : 0 ≤ u₀ := mul_nonneg ha.le (norm_nonneg x)
  have hu₁ : 0 ≤ u₁ := mul_nonneg ha.le (norm_nonneg (x + h))
  have hquad := exp_neg_quad_bound hu₀ hu₁
  by_cases hx : x = 0
  · subst hx
    have hu₀0 : u₀ = 0 := by simp [u₀, r]
    rw [hu₀0, neg_zero, Real.exp_zero, sub_zero, one_mul] at hquad
    have hdiv := div_le_div_of_nonneg_right hquad ha.le
    simp only [smoothedNorm_zero, smoothedNormGrad_zero, inner_zero_left, zero_add]
    rw [smoothedNorm_apply]
    have heq1 : (Real.exp (-u₁) - 1 + u₁) / a =
        ‖h‖ + Real.exp (-Real.sqrt (n : ℝ) * ‖h‖) / Real.sqrt (n : ℝ) -
          1 / Real.sqrt (n : ℝ) := by
      dsimp only [u₁, s, a]; rw [zero_add, neg_mul]; field_simp [ha.ne']; ring
    have heq2 : u₁ ^ 2 / 2 / a = (Real.sqrt (n : ℝ) / 2) * ‖h‖ ^ 2 := by
      dsimp only [u₁, s, a]; rw [zero_add]; field_simp [ha.ne']
    linarith
  · have hr : 0 < r := norm_pos_iff.mpr hx
    have hsr_le : |s - r| ≤ ‖h‖ := by
      dsimp only [s, r]
      have h1 : ‖x + h‖ - ‖x‖ ≤ ‖h‖ := by linarith [norm_add_le x h]
      have h2 : ‖x‖ - ‖x + h‖ ≤ ‖h‖ := by
        have := norm_add_le (x + h) (-h); rw [add_neg_cancel_right, norm_neg] at this; linarith
      exact abs_sub_le_iff.mpr ⟨h1, h2⟩
    have hsq_diff_nn : 0 ≤ ‖h‖ ^ 2 - (s - r) ^ 2 := by
      have := sq_le_sq.mpr (hsr_le.trans_eq (abs_of_nonneg (norm_nonneg h)).symm)
      linarith
    have hinner_id : 2 * inner ℝ x h = 2 * r * (s - r) - (‖h‖ ^ 2 - (s - r) ^ 2) := by
      have hnorm_sq : s ^ 2 = r ^ 2 + 2 * inner ℝ x h + ‖h‖ ^ 2 := by
        dsimp only [s, r]; rw [norm_add_sq_real]
      linarith
    have hcoef_le : (1 - Real.exp (-u₀)) / (2 * r) ≤ a / 2 := by
      rw [div_le_div_iff₀ (by positivity) two_pos]
      have h1 : 1 - Real.exp (-u₀) ≤ u₀ := by linarith [Real.add_one_le_exp (-u₀)]
      dsimp only [u₀] at h1; linarith
    have hgrad_eq : -inner ℝ (smoothedNormGrad n x) h =
        -(1 - Real.exp (-u₀)) * (s - r) +
          ((1 - Real.exp (-u₀)) / (2 * r)) * (‖h‖ ^ 2 - (s - r) ^ 2) := by
      rw [smoothedNormGrad_def, ite_eq_right hx, real_inner_smul_left]
      have : inner ℝ x h = r * (s - r) - (‖h‖ ^ 2 - (s - r) ^ 2) / 2 := by linarith
      rw [this, neg_mul]; dsimp only [r, u₀, a]; field_simp [hr.ne']; ring
    have hdiff_le : smoothedNorm n (x + h) - smoothedNorm n x - inner ℝ (smoothedNormGrad n x) h ≤
        (Real.exp (-u₁) - Real.exp (-u₀) + Real.exp (-u₀) * (u₁ - u₀)) / a +
          (a / 2) * (‖h‖ ^ 2 - (s - r) ^ 2) := by
      have halg : smoothedNorm n (x + h) - smoothedNorm n x + (-(1 - Real.exp (-u₀)) * (s - r)) =
          (Real.exp (-u₁) - Real.exp (-u₀) + Real.exp (-u₀) * (u₁ - u₀)) / a := by
        rw [smoothedNorm_apply, smoothedNorm_apply, neg_mul, neg_mul]
        dsimp only [a, r, s, u₀, u₁] at ha ⊢
        field_simp [ha.ne']; ring
      have hmul_le := mul_le_mul_of_nonneg_right hcoef_le hsq_diff_nn
      linarith [hgrad_eq]
    have hquad_div : (Real.exp (-u₁) - Real.exp (-u₀) + Real.exp (-u₀) * (u₁ - u₀)) / a ≤
        (a / 2) * (s - r) ^ 2 := by
      calc (Real.exp (-u₁) - Real.exp (-u₀) + Real.exp (-u₀) * (u₁ - u₀)) / a
          ≤ ((u₁ - u₀) ^ 2 / 2) / a := div_le_div_of_nonneg_right hquad ha.le
        _ = (a / 2) * (s - r) ^ 2 := by dsimp only [u₁, u₀]; field_simp [ha.ne']
    dsimp only [a] at hdiff_le hquad_div
    linarith

/-- Fréchet differentiability of `smoothedNorm n` everywhere on `EuclideanSpace ℝ (Fin Q)`
(including at $x = 0$) for $n > 0$, with derivative $h \mapsto \langle \nabla \varphi_n(x), h
\rangle$. -/
theorem hasFDerivAt_smoothedNorm {Q : ℕ} {n : ℕ} (hn : 0 < n) (x : EuclideanSpace ℝ (Fin Q)) :
    HasFDerivAt (smoothedNorm n) (innerSL ℝ (smoothedNormGrad n x)) x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  have ha : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  let δ : ℝ := 2 * c / Real.sqrt (n : ℝ)
  have hδ : 0 < δ := by positivity
  filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin Q)) hδ] with h hh
  rw [Metric.mem_ball, dist_zero_right] at hh
  have hlow := smoothedNorm_ge_add_inner_grad hn x h
  have hhigh := smoothedNorm_add_le hn x h
  simp only [innerSL_apply_apply]
  have hnn : 0 ≤ smoothedNorm n (x + h) - smoothedNorm n x - inner ℝ (smoothedNormGrad n x) h := by
    linarith
  rw [Real.norm_of_nonneg hnn]
  have hle_quad : smoothedNorm n (x + h) - smoothedNorm n x - inner ℝ (smoothedNormGrad n x) h ≤
      (Real.sqrt (n : ℝ) / 2) * ‖h‖ ^ 2 := by linarith
  have hcoef : (Real.sqrt (n : ℝ) / 2) * ‖h‖ ≤ c := by
    have := mul_le_mul_of_nonneg_left hh.le (div_nonneg ha.le two_pos.le)
    have heq : (Real.sqrt (n : ℝ) / 2) * δ = c := by dsimp only [δ]; field_simp [ha.ne']
    linarith
  calc smoothedNorm n (x + h) - smoothedNorm n x - inner ℝ (smoothedNormGrad n x) h
      ≤ (Real.sqrt (n : ℝ) / 2) * ‖h‖ ^ 2 := hle_quad
    _ = ((Real.sqrt (n : ℝ) / 2) * ‖h‖) * ‖h‖ := by ring
    _ ≤ c * ‖h‖ := mul_le_mul_of_nonneg_right hcoef (norm_nonneg h)


end Papers.arxiv_2502_06071
