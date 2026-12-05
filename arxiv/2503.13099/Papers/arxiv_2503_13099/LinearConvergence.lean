/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shima Shabani, Michael Breuß,
   "Semi-Monotone Goldstein Line Search Strategy with Application in Sparse Recovery",
   arXiv:2503.13099, https://arxiv.org/abs/2503.13099. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_13099.Defs
public import Papers.arxiv_2503_13099.ProximalProperties
public import Papers.arxiv_2503_13099.GlobalConvergence
public import Mathlib.Analysis.Convex.Strong

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Deriv

/-!
# R-Linear Local Convergence of the Semi-Monotone Goldstein Line Search Strategy

Formalization of Section 4.3 of Shabani and Breuß (`arXiv:2503.13099`), establishing the strong
convexity gradient equivalence (Remark 2), the proximal residual error bound (Lemma 2), the
quadratic step-decrease lower bound (Remark 3), and local R-linear convergence (Theorem 4).

## Main declarations

* `Papers.arxiv_2503_13099.hasStrongConvexGrad_of_strongConvexOn`,
  `Papers.arxiv_2503_13099.strongConvexOn_of_hasStrongConvexGrad`: equivalence between
  `StrongConvexOn univ L' f` and gradient strong monotonicity `HasStrongConvexGrad g L'`
  (Remark 2).
* `Papers.arxiv_2503_13099.norm_sub_stationary_le_of_strongConvex`,
  `Papers.arxiv_2503_13099.norm_sub_stationary_le_uniform`: proximal residual error bound
  `‖x - xStar‖ ≤ ((1 + τ * L) / (τ * L')) * ‖proxDir c g μ τ x‖` (Lemma 2).
* `Papers.arxiv_2503_13099.obj_sub_div_norm_proxDir_sq_ge`,
  `Papers.arxiv_2503_13099.obj_sub_ge_mul_norm_proxDir_sq`,
  `Papers.arxiv_2503_13099.compositeObj_sub_ge_mul_norm_proxDir_sq`: uniform quadratic decrease
  bound `(F_k - F_{k+1}) / ‖d_k‖ ^ 2 ≥ θ / (2 * L * τMax ^ 2)` (Remark 3).
* `Papers.arxiv_2503_13099.rLinear_local_convergence_of_quadBound`,
  `Papers.arxiv_2503_13099.rLinear_local_convergence_of_smooth_reg`,
  `Papers.arxiv_2503_13099.rLinear_local_convergence_euclidean`: R-linear local convergence rates
  `F_k - F(x^*) ≤ ξ₁ q^{2k}`, `‖x_k - x^*‖ ≤ ξ₂ q^k`, and `‖d_k‖ ≤ ξ₃ q^k` (Theorem 4).
* `Papers.arxiv_2503_13099.eventually_compositeObj_sub_le_linear_norm_proxDir`,
  `Papers.arxiv_2503_13099.not_eventually_compositeObj_sub_le_quad_abs_witness`: unconditional
  linear residual bound `F_k - F(x^*) ≤ C₁ ‖d_k‖` under local Lipschitz continuity of `c`, and
  explicit 1D nonsmooth kink witness showing `F_k - F(x^*) ≤ C₂ ‖d_k‖ ^ 2` can fail when
  `∇f(x^*) ≠ 0`.

## Source correspondence

Read against `SSVM2025-Submitted.tex` (`arXiv:2503.13099`):

* Remark 2, `\label{e:strcon}` (lines 491–496):
  `hasStrongConvexGrad_of_strongConvexOn`, `strongConvexOn_of_hasStrongConvexGrad`,
  `strongConvexOn_iff_hasStrongConvexGrad`, `tangent_quad_le_of_hasStrongConvexGrad`.
* Lemma 2, `\label{e:stcon}` (lines 497–548):
  `norm_sub_stationary_le_of_strongConvex`, `norm_sub_stationary_le_uniform`.
* Remark 3, `\label{e:strinf}` (lines 549–556):
  `obj_sub_div_norm_proxDir_sq_ge`, `obj_sub_ge_mul_norm_proxDir_sq`,
  `compositeObj_sub_ge_mul_norm_proxDir_sq`.
* Theorem 4, `\label{e:th42}` (lines 557–568):
  `rLinear_local_convergence_of_quadBound`, `rLinear_local_convergence_of_smooth_reg`,
  `rLinear_local_convergence_smooth`, `rLinear_local_convergence_euclidean`,
  `eventually_compositeObj_sub_le_linear_norm_proxDir`,
  `not_eventually_compositeObj_sub_le_quad_abs_witness`.

## Formalization Notes

* Section 4.3, Theorem 4 (`\label{thm:4}`, lines 557–568): proving
  `F_k - F(x^*) ≤ ξ₁ q^{2k}` via `(F_k - F_{k+1}) / ‖d_k‖^2 ≥ γ₀ > 0` requires a quadratic
  objective-to-residual bound `F_k - F(x^*) ≤ C₂ ‖d_k‖^2` near `x^*` (which holds automatically
  when `c` is smooth or zero). For general nonsmooth convex `c` with `∇f(x^*) ≠ 0`, `F_k - F(x^*)`
  is only `O(‖d_k‖)`: on `f(x) = (1/2)(x - 1)^2`, `c(x) = |x|`, `μ = 1`, `x^* = 0`, and
  `x_k = -2^{-k}/100` (`τ_k = 1/2`), `‖d_k‖ = 2^{-k}/100` whereas
  `F(x_k) - F(0) = 2 · 2^{-k}/100 + (1/2) · 4^{-k}/10^4` decays only linearly in `‖d_k‖`.
-/

public section

noncomputable section

open Filter Set Topology
open scoped NNReal RealInnerProductSpace

namespace Papers.arxiv_2503_13099

section StrongConvexityCharacterization

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private def shiftedLineObj (f : H → ℝ) (L' : ℝ) (x y : H) (t : ℝ) : ℝ :=
  f (x + t • (y - x)) - L' / 2 * ‖x + t • (y - x)‖ ^ 2

private def shiftedLineGrad (g : H → H) (L' : ℝ) (x y : H) (t : ℝ) : ℝ :=
  ⟪g (x + t • (y - x)), y - x⟫ - L' * (⟪x, y - x⟫ + t * ‖y - x‖ ^ 2)

private lemma hasDerivAt_shiftedLineObj {f : H → ℝ} {g : H → H} (L' : ℝ)
    (hf_deriv : ∀ z : H, HasFDerivAt f (innerSL ℝ (g z)) z) (x y : H) (t : ℝ) :
    HasDerivAt (shiftedLineObj f L' x y) (shiftedLineGrad g L' x y t) t := by
  have hline : HasDerivAt (fun s : ℝ ↦ x + s • (y - x)) (y - x) t := by
    convert ((hasDerivAt_id t).smul_const (y - x)).const_add x using 1
    · rfl
    · exact (one_smul ℝ (y - x)).symm
  have hf1 : HasDerivAt (fun s : ℝ ↦ f (x + s • (y - x)))
      (⟪g (x + t • (y - x)), y - x⟫) t := by
    simpa only [Function.comp_def, innerSL_apply_apply] using
      (hf_deriv (x + t • (y - x))).comp_hasDerivAt t hline
  have hnorm_eq : (fun s : ℝ ↦ L' / 2 * ‖x + s • (y - x)‖ ^ 2) =
      fun s : ℝ ↦ L' / 2 * ‖x‖ ^ 2 + (L' * ⟪x, y - x⟫) * s + (L' / 2 * ‖y - x‖ ^ 2) * s ^ 2 := by
    ext s
    rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have hnorm_deriv : HasDerivAt (fun s : ℝ ↦ L' / 2 * ‖x + s • (y - x)‖ ^ 2)
      (L' * (⟪x, y - x⟫ + t * ‖y - x‖ ^ 2)) t := by
    rw [hnorm_eq]
    have hd1 : HasDerivAt (fun s : ℝ ↦ (L' * ⟪x, y - x⟫) * s) (L' * ⟪x, y - x⟫) t := by
      convert (hasDerivAt_id t).const_mul (L' * ⟪x, y - x⟫) using 1
      · rfl
      · ring
    have hd2 : HasDerivAt (fun s : ℝ ↦ (L' / 2 * ‖y - x‖ ^ 2) * s ^ 2)
        ((L' / 2 * ‖y - x‖ ^ 2) * (2 * t)) t := by
      have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
        convert (hasDerivAt_id t).mul (hasDerivAt_id t) using 1
        · ext s; simp only [id_eq, Pi.mul_apply, sq]
        · simp only [id_eq]; ring
      exact hsq.const_mul (L' / 2 * ‖y - x‖ ^ 2)
    convert (hd1.const_add (L' / 2 * ‖x‖ ^ 2)).add hd2 using 1
    ring
  exact hf1.sub hnorm_deriv

private lemma tangent_quad_le_of_strongConvexOn {f : H → ℝ} {g : H → H} {L' : ℝ}
    (hf_sc : StrongConvexOn univ L' f)
    (hf_deriv : ∀ z : H, HasFDerivAt f (innerSL ℝ (g z)) z) (x y : H) :
    f x + ⟪g x, y - x⟫ + L' / 2 * ‖y - x‖ ^ 2 ≤ f y := by
  have hconv_shift : ConvexOn ℝ univ (fun z : H ↦ f z - L' / 2 * ‖z‖ ^ 2) :=
    strongConvexOn_iff_convex.1 hf_sc
  have hconv_line : ConvexOn ℝ univ (shiftedLineObj f L' x y) := by
    refine ⟨convex_univ, fun s _ t _ a b ha hb hab ↦ ?_⟩
    have hcomb : x + (a * s + b * t) • (y - x) =
        a • (x + s • (y - x)) + b • (x + t • (y - x)) := by
      calc x + (a * s + b * t) • (y - x)
          = (a + b) • x + (a * s + b * t) • (y - x) := by rw [hab, one_smul]
        _ = a • (x + s • (y - x)) + b • (x + t • (y - x)) := by module
    dsimp only [shiftedLineObj]
    simp only [smul_eq_mul] at hcomb ⊢
    rw [hcomb]
    exact hconv_shift.2 (mem_univ _) (mem_univ _) ha hb hab
  have hsl := hconv_line.le_slope_of_hasDerivAt (mem_univ (0 : ℝ)) (mem_univ (1 : ℝ)) zero_lt_one
    (hasDerivAt_shiftedLineObj L' hf_deriv x y 0)
  rw [slope_def_field] at hsl
  simp only [shiftedLineGrad, shiftedLineObj, zero_smul, add_zero, zero_mul,
    one_smul, add_sub_cancel, sub_zero, div_one] at hsl
  have hnorm_sub : ‖y - x‖ ^ 2 = ‖y‖ ^ 2 - 2 * ⟪x, y⟫ + ‖x‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_comm y x]
  have hinner_sub : ⟪x, y - x⟫ = ⟪x, y⟫ - ‖x‖ ^ 2 := by
    rw [inner_sub_right, real_inner_self_eq_norm_sq]
  rw [hinner_sub] at hsl
  rw [hnorm_sub]
  ring_nf at hsl ⊢
  linarith

/-- Strong convexity of `f` on `Set.univ` with modulus `L' > 0` and Fréchet gradient `g` implies
`HasStrongConvexGrad g L'` (`Remark 2`). -/
theorem hasStrongConvexGrad_of_strongConvexOn {f : H → ℝ} {g : H → H} {L' : ℝ}
    (hL' : 0 < L') (hf_sc : StrongConvexOn univ L' f)
    (hf_deriv : ∀ x : H, HasFDerivAt f (innerSL ℝ (g x)) x) :
    HasStrongConvexGrad g L' := by
  rw [hasStrongConvexGrad_iff]
  refine ⟨hL', fun x y ↦ ?_⟩
  have h1 := tangent_quad_le_of_strongConvexOn hf_sc hf_deriv x y
  have h2 := tangent_quad_le_of_strongConvexOn hf_sc hf_deriv y x
  have hnorm : ‖y - x‖ ^ 2 = ‖x - y‖ ^ 2 := by rw [norm_sub_rev]
  have hinner : ⟪g y, x - y⟫ = -⟪g y, y - x⟫ := by
    rw [show x - y = -(y - x) by abel, inner_neg_right]
  have hinner2 : ⟪g x - g y, x - y⟫ = -⟪g x, y - x⟫ + ⟪g y, y - x⟫ := by
    rw [inner_sub_left, show x - y = -(y - x) by abel, inner_neg_right, inner_neg_right]
    ring
  rw [hnorm] at h1
  linarith

/-- Converse of `hasStrongConvexGrad_of_strongConvexOn`: if `f` has Fréchet gradient `g`
everywhere and `HasStrongConvexGrad g L'`, then `StrongConvexOn univ L' f`. -/
theorem strongConvexOn_of_hasStrongConvexGrad {f : H → ℝ} {g : H → H} {L' : ℝ}
    (hf_deriv : ∀ x : H, HasFDerivAt f (innerSL ℝ (g x)) x)
    (hg_sc : HasStrongConvexGrad g L') :
    StrongConvexOn univ L' f := by
  obtain ⟨_, hmono⟩ := hasStrongConvexGrad_iff.1 hg_sc
  rw [strongConvexOn_iff_convex]
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hmono_line : Monotone (shiftedLineGrad g L' x y) := by
    intro s t hst
    rcases eq_or_lt_of_le hst with rfl | hlt
    · exact le_rfl
    · have hts : 0 < t - s := sub_pos.2 hlt
      set u := x + s • (y - x)
      set v := x + t • (y - x)
      have hvu : v - u = (t - s) • (y - x) := by
        dsimp only [u, v]
        module
      have hm := hmono v u
      rw [hvu, norm_smul, Real.norm_of_nonneg hts.le, mul_pow, inner_smul_right,
        inner_sub_left] at hm
      have hdiff : shiftedLineGrad g L' x y t - shiftedLineGrad g L' x y s =
          (⟪g v, y - x⟫ - ⟪g u, y - x⟫) - L' * ((t - s) * ‖y - x‖ ^ 2) := by
        dsimp only [shiftedLineGrad, u, v]
        ring
      have hprod : 0 ≤ (t - s) * (shiftedLineGrad g L' x y t - shiftedLineGrad g L' x y s) := by
        rw [hdiff]
        linarith
      exact sub_nonneg.1 (nonneg_of_mul_nonneg_right hprod hts)
  have hmono_deriv : Monotone (deriv (shiftedLineObj f L' x y)) := by
    intro s t hst
    rw [(hasDerivAt_shiftedLineObj L' hf_deriv x y s).deriv,
      (hasDerivAt_shiftedLineObj L' hf_deriv x y t).deriv]
    exact hmono_line hst
  have hconv_line : ConvexOn ℝ univ (shiftedLineObj f L' x y) :=
    hmono_deriv.convexOn_univ_of_deriv
      (fun t ↦ (hasDerivAt_shiftedLineObj L' hf_deriv x y t).differentiableAt)
  have hline_eval := hconv_line.2 (mem_univ (0 : ℝ)) (mem_univ (1 : ℝ)) ha hb hab
  have hcomb : x + (a * 0 + b * 1) • (y - x) = a • x + b • y := by
    calc x + (a * 0 + b * 1) • (y - x)
        = (a + b) • x + b • (y - x) := by rw [hab, one_smul]; ring_nf
      _ = a • x + b • y := by module
  simpa only [shiftedLineObj, smul_eq_mul, hcomb, zero_smul, add_zero, one_smul,
    add_sub_cancel] using hline_eval

/-- Characterization of `StrongConvexOn univ L' f` via `HasStrongConvexGrad g L'` for `0 < L'`. -/
theorem strongConvexOn_iff_hasStrongConvexGrad {f : H → ℝ} {g : H → H} {L' : ℝ}
    (hL' : 0 < L') (hf_deriv : ∀ x : H, HasFDerivAt f (innerSL ℝ (g x)) x) :
    StrongConvexOn univ L' f ↔ HasStrongConvexGrad g L' :=
  ⟨fun hf_sc ↦ hasStrongConvexGrad_of_strongConvexOn hL' hf_sc hf_deriv,
    strongConvexOn_of_hasStrongConvexGrad hf_deriv⟩

/-- Quadratic tangent lower bound from `HasStrongConvexGrad g L'`:
`f x + ⟪g x, y - x⟫ + (L' / 2) * ‖y - x‖ ^ 2 ≤ f y`. -/
theorem tangent_quad_le_of_hasStrongConvexGrad {f : H → ℝ} {g : H → H} {L' : ℝ}
    (hf_deriv : ∀ x : H, HasFDerivAt f (innerSL ℝ (g x)) x)
    (hg_sc : HasStrongConvexGrad g L') (x y : H) :
    f x + ⟪g x, y - x⟫ + L' / 2 * ‖y - x‖ ^ 2 ≤ f y :=
  tangent_quad_le_of_strongConvexOn (strongConvexOn_of_hasStrongConvexGrad hf_deriv hg_sc)
    hf_deriv x y

end StrongConvexityCharacterization

section ErrorBound

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Proximal residual error bound (`Lemma 2`): at a stationary
point `xStar` of `f + μ c`, when `g` is `L'`-strongly monotone (`0 < L'`) and `L`-Lipschitz
(`0 < L`), `‖x - xStar‖ ≤ ((1 + τ * L) / (τ * L')) * ‖proxDir c g μ τ x‖` for all `x : H`. -/
theorem norm_sub_stationary_le_of_strongConvex {g : H → H} {c : H → ℝ} {μ τ L L' : ℝ} {xStar : H}
    (hstat : IsStationary g c μ xStar)
    (hg_sc : HasStrongConvexGrad g L')
    (hL : 0 < L) (hg_lip : ∀ u v : H, ‖g u - g v‖ ≤ L * ‖u - v‖)
    (hc_conv : ConvexOn ℝ univ c) (hc_cont : Continuous c)
    (hμ : 0 < μ) (hτ : 0 < τ) (x : H) :
    ‖x - xStar‖ ≤ ((1 + τ * L) / (τ * L')) * ‖proxDir c g μ τ x‖ := by
  obtain ⟨hL', hmono⟩ := hasStrongConvexGrad_iff.1 hg_sc
  set xPlus := proxStep c g μ τ x
  set d := proxDir c g μ τ x
  have hd_def : d = xPlus - x := proxDir_def c g μ τ x
  have hxPlus_def : xPlus = proxOp c (μ * τ) (x - τ • g x) := proxStep_def c g μ τ x
  have hxd : x + d = xPlus := add_proxDir_eq_proxStep c g μ τ x
  have hp1 := proxOp_variational_ineq hc_conv hc_cont (mul_pos hμ hτ)
    (x - τ • g x) xStar (c xStar) (mem_epigraphSet_iff.2 le_rfl)
  rw [← hxPlus_def] at hp1
  have hsub1 : xPlus - (x - τ • g x) = d + τ • g x := by
    rw [hd_def]
    abel
  rw [hsub1, inner_add_left, real_inner_smul_left] at hp1
  have hopt := isStationary_iff.1 hstat (xPlus, c xPlus) (mem_epigraphSet_iff.2 le_rfl)
  have hopt_mul := mul_le_mul_of_nonneg_left hopt hτ.le
  have hneg_star : ⟪g xStar, xPlus - xStar⟫ = -⟪g xStar, xStar - xPlus⟫ := by
    rw [show xPlus - xStar = -(xStar - xPlus) by abel, inner_neg_right]
  rw [hneg_star] at hopt_mul
  have hcomb : 0 ≤ ⟪d, xStar - xPlus⟫ + τ * ⟪g x - g xStar, xStar - xPlus⟫ := by
    rw [inner_sub_left]
    linarith [show τ * (μ * (c xPlus - c xStar)) = μ * τ * (c xPlus - c xStar) by ring]
  have hsplit : xStar - xPlus = (xStar - x) - d := by
    rw [← hxd]
    abel
  have hinner1 : ⟪d, xStar - xPlus⟫ = ⟪d, xStar - x⟫ - ‖d‖ ^ 2 := by
    rw [hsplit, inner_sub_right, real_inner_self_eq_norm_sq]
  have hinner2 : ⟪g x - g xStar, xStar - xPlus⟫ =
      -⟪g x - g xStar, x - xStar⟫ + ⟪g xStar - g x, d⟫ := by
    rw [hsplit, inner_sub_right,
      show xStar - x = -(x - xStar) by abel, inner_neg_right,
      show g x - g xStar = -(g xStar - g x) by abel, inner_neg_left, inner_neg_left]
    ring
  rw [hinner1, hinner2] at hcomb
  have hsq_nonneg : 0 ≤ ‖d‖ ^ 2 := sq_nonneg _
  have htau_mono : τ * (L' * ‖x - xStar‖ ^ 2) ≤ τ * ⟪g x - g xStar, x - xStar⟫ :=
    mul_le_mul_of_nonneg_left (hmono x xStar) hτ.le
  have hcs1 : ⟪d, xStar - x⟫ ≤ ‖d‖ * ‖x - xStar‖ := by
    simpa only [norm_sub_rev] using real_inner_le_norm d (xStar - x)
  have hcs2 : ⟪g xStar - g x, d⟫ ≤ L * ‖x - xStar‖ * ‖d‖ := by
    calc ⟪g xStar - g x, d⟫ ≤ ‖g xStar - g x‖ * ‖d‖ := real_inner_le_norm _ _
      _ ≤ (L * ‖xStar - x‖) * ‖d‖ :=
          mul_le_mul_of_nonneg_right (hg_lip xStar x) (norm_nonneg d)
      _ = L * ‖x - xStar‖ * ‖d‖ := by rw [norm_sub_rev]
  have hquad :
      (τ * L') * ‖x - xStar‖ ^ 2 ≤ ((1 + τ * L) * ‖d‖) * ‖x - xStar‖ := by
    have h1 : τ * ⟪g x - g xStar, x - xStar⟫ ≤ ⟪d, xStar - x⟫ + τ * ⟪g xStar - g x, d⟫ := by
      linarith
    have h2 : τ * ⟪g x - g xStar, x - xStar⟫ ≤ (1 + τ * L) * ‖d‖ * ‖x - xStar‖ := by
      nlinarith
    linarith [show (τ * L') * ‖x - xStar‖ ^ 2 = τ * (L' * ‖x - xStar‖ ^ 2) by ring]
  by_cases hx0 : ‖x - xStar‖ = 0
  · rw [hx0]
    exact mul_nonneg (div_nonneg (by positivity) (mul_pos hτ hL').le) (norm_nonneg d)
  · have hx_pos : 0 < ‖x - xStar‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hx0)
    have hlin : (τ * L') * ‖x - xStar‖ ≤ (1 + τ * L) * ‖d‖ := by
      refine le_of_mul_le_mul_right ?_ hx_pos
      simpa only [sq, mul_assoc] using hquad
    rw [div_mul_eq_mul_div, le_div_iff₀' (mul_pos hτ hL')]
    exact hlin

/-- Uniform error bound over step sizes `τ ∈ [τMin, τMax]` (`0 < τMin`):
`‖x - xStar‖ ≤ ((1 + τMax * L) / (τMin * L')) * ‖proxDir c g μ τ x‖`. -/
theorem norm_sub_stationary_le_uniform {g : H → H} {c : H → ℝ} {μ τ τMin τMax L L' : ℝ}
    {xStar : H}
    (hstat : IsStationary g c μ xStar)
    (hg_sc : HasStrongConvexGrad g L')
    (hL : 0 < L) (hg_lip : ∀ u v : H, ‖g u - g v‖ ≤ L * ‖u - v‖)
    (hc_conv : ConvexOn ℝ univ c) (hc_cont : Continuous c)
    (hμ : 0 < μ) (hτMin : 0 < τMin) (hτ_lo : τMin ≤ τ) (hτ_hi : τ ≤ τMax) (x : H) :
    ‖x - xStar‖ ≤ ((1 + τMax * L) / (τMin * L')) * ‖proxDir c g μ τ x‖ := by
  obtain ⟨hL', _⟩ := hasStrongConvexGrad_iff.1 hg_sc
  have hτ : 0 < τ := lt_of_lt_of_le hτMin hτ_lo
  have hbase := norm_sub_stationary_le_of_strongConvex hstat hg_sc hL hg_lip hc_conv hc_cont
    hμ hτ x
  have hτMax : 0 < τMax := lt_of_lt_of_le hτ hτ_hi
  have hnum_nonneg : 0 ≤ 1 + τMax * L := add_nonneg zero_le_one (mul_nonneg hτMax.le hL.le)
  have hcoeff : (1 + τ * L) / (τ * L') ≤ (1 + τMax * L) / (τMin * L') :=
    div_le_div₀ hnum_nonneg (by nlinarith) (mul_pos hτMin hL')
      (mul_le_mul_of_nonneg_right hτ_lo hL'.le)
  exact hbase.trans (mul_le_mul_of_nonneg_right hcoeff (norm_nonneg _))

end ErrorBound

section StepDecreaseLowerBound

/-- Uniform decrease-to-direction ratio (`Remark 3`):
when `0 < L`, `0 < θ`, `0 < τ ≤ τMax`, `d ≠ 0`, `Δ ≤ -(1 / (2 * τ)) * ‖d‖ ^ 2`, and
`2 * θ / L ≤ (F_k - F_next) * (‖d‖ ^ 2 / Δ ^ 2)`, we have
`θ / (2 * L * τMax ^ 2) ≤ (F_k - F_next) / ‖d‖ ^ 2`. -/
theorem obj_sub_div_norm_proxDir_sq_ge {H : Type*} [NormedAddCommGroup H]
    {d : H} {Δ F_k F_next L θ τ τMax : ℝ}
    (hL : 0 < L) (hθ : 0 < θ) (hτ : 0 < τ) (hτMax : τ ≤ τMax)
    (hd : d ≠ 0) (hΔ : Δ ≤ -(1 / (2 * τ)) * ‖d‖ ^ 2)
    (hgain : 2 * θ / L ≤ (F_k - F_next) * (‖d‖ ^ 2 / Δ ^ 2)) :
    θ / (2 * L * τMax ^ 2) ≤ (F_k - F_next) / ‖d‖ ^ 2 := by
  have hτMax_pos : 0 < τMax := lt_of_lt_of_le hτ hτMax
  have hd_pos : 0 < ‖d‖ := norm_pos_iff.2 hd
  have hΔ_neg : Δ < 0 := by
    have : 0 < (1 / (2 * τ)) * ‖d‖ ^ 2 := by positivity
    linarith
  have hΔ_ne : Δ ≠ 0 := hΔ_neg.ne
  have hratio_le : ‖d‖ ^ 4 / Δ ^ 2 ≤ 4 * τMax ^ 2 := by
    simpa only [sq_abs] using norm_proxDir_pow_four_div_sq_le hτ hτMax hΔ_ne hΔ
  have hratio_pos : 0 < ‖d‖ ^ 4 / Δ ^ 2 := by positivity
  have hgain_pos : 0 < 2 * θ / L := by positivity
  have hstep1 : θ / (2 * L * τMax ^ 2) ≤ (2 * θ / L) / (‖d‖ ^ 4 / Δ ^ 2) := by
    have heq : θ / (2 * L * τMax ^ 2) = (2 * θ / L) / (4 * τMax ^ 2) := by
      field_simp
      ring
    rw [heq]
    exact div_le_div_of_nonneg_left hgain_pos.le hratio_pos hratio_le
  have hstep2 :
      (2 * θ / L) / (‖d‖ ^ 4 / Δ ^ 2) ≤
        ((F_k - F_next) * (‖d‖ ^ 2 / Δ ^ 2)) / (‖d‖ ^ 4 / Δ ^ 2) :=
    div_le_div_of_nonneg_right hgain hratio_pos.le
  have hstep3 :
      ((F_k - F_next) * (‖d‖ ^ 2 / Δ ^ 2)) / (‖d‖ ^ 4 / Δ ^ 2) =
        (F_k - F_next) / ‖d‖ ^ 2 := by
    have hd_ne : ‖d‖ ≠ 0 := hd_pos.ne'
    field_simp
  exact hstep1.trans (hstep2.trans_eq hstep3)

/-- Product form of `obj_sub_div_norm_proxDir_sq_ge`:
`(θ / (2 * L * τMax ^ 2)) * ‖d‖ ^ 2 ≤ F_k - F_next`. -/
theorem obj_sub_ge_mul_norm_proxDir_sq {H : Type*} [NormedAddCommGroup H]
    {d : H} {Δ F_k F_next L θ τ τMax : ℝ}
    (hL : 0 < L) (hθ : 0 < θ) (hτ : 0 < τ) (hτMax : τ ≤ τMax)
    (hd : d ≠ 0) (hΔ : Δ ≤ -(1 / (2 * τ)) * ‖d‖ ^ 2)
    (hgain : 2 * θ / L ≤ (F_k - F_next) * (‖d‖ ^ 2 / Δ ^ 2)) :
    (θ / (2 * L * τMax ^ 2)) * ‖d‖ ^ 2 ≤ F_k - F_next := by
  have hd_pos : 0 < ‖d‖ := norm_pos_iff.2 hd
  have hdiv := obj_sub_div_norm_proxDir_sq_ge hL hθ hτ hτMax hd hΔ hgain
  exact (le_div_iff₀ (sq_pos_of_pos hd_pos)).1 hdiv

/-- Single-step quadratic decrease for a semi-monotone Goldstein proximal gradient iterate
`x_next = x + α • proxDir c g μ τ x`, covering both active steps (`d ≠ 0`) and stationary
steps (`d = 0 → α = 0`). -/
theorem compositeObj_sub_ge_mul_norm_proxDir_sq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f c : H → ℝ} {g : H → H}
    {L μ θ τ τMax R α : ℝ} {x x_next : H}
    (hL : 0 < L)
    (hf_deriv : ∀ z : H, HasFDerivAt f (innerSL ℝ (g z)) z)
    (hg_lip : ∀ u v : H, ‖g u - g v‖ ≤ L * ‖u - v‖)
    (hc_conv : ConvexOn ℝ univ c) (hc_cont : Continuous c)
    (hμ : 0 < μ) (hθ : 0 < θ) (hτ : 0 < τ) (hτMax : τ ≤ τMax)
    (hstep : x_next = x + α • proxDir c g μ τ x)
    (hactive : proxDir c g μ τ x ≠ 0 →
      0 < α ∧ α ≤ 1 ∧ compositeObj f c μ x ≤ R ∧
      IsSemiMonotoneSufficientDescent (compositeObj f c μ) R x (proxDir c g μ τ x)
        (descentMeasure g c μ x (proxDir c g μ τ x)) θ α ∧
      IsSemiMonotoneCurvatureBound (compositeObj f c μ) R x (proxDir c g μ τ x)
        (descentMeasure g c μ x (proxDir c g μ τ x)) L α)
    (hstop : proxDir c g μ τ x = 0 → α = 0) :
    (θ / (2 * L * τMax ^ 2)) * ‖proxDir c g μ τ x‖ ^ 2 ≤
      compositeObj f c μ x - compositeObj f c μ x_next := by
  set d := proxDir c g μ τ x
  by_cases hd : d = 0
  · have hα0 : α = 0 := hstop hd
    have hx_eq : x_next = x := by simp [hstep, hα0]
    simp [hd, hx_eq]
  · obtain ⟨hα_pos, hα_le, hR, hsuf, hcurv⟩ := hactive hd
    have hΔ_neg := descentMeasure_proxDir_neg_of_ne_zero g hc_conv hc_cont hμ hτ x hd
    have hΔ_le := descentMeasure_proxDir_le g hc_conv hc_cont hμ hτ x
    have hgain := bounded_gain_self hL hf_deriv hg_lip hc_conv hμ.le hθ hΔ_neg
      hα_pos hα_le hR hsuf hcurv
    rw [hstep]
    exact obj_sub_ge_mul_norm_proxDir_sq hL hθ hτ hτMax hd hΔ_le hgain

end StepDecreaseLowerBound

section RLinearConvergence

private lemma exists_local_lipschitz_ball_of_convexOn {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] [FiniteDimensional ℝ H] {c : H → ℝ} (hc_conv : ConvexOn ℝ univ c)
    (xStar : H) :
    ∃ δ > 0, ∃ Lc ≥ 0, ∀ u v : H,
      dist u xStar < δ → dist v xStar < δ → |c u - c v| ≤ Lc * ‖u - v‖ := by
  obtain ⟨K, U, hU, hLip⟩ := hc_conv.locallyLipschitz xStar
  obtain ⟨δ, hδ, hball⟩ := Metric.nhds_basis_ball.mem_iff.1 hU
  refine ⟨δ, hδ, (K : ℝ), K.coe_nonneg, fun u v hu hv ↦ ?_⟩
  have hdist := hLip.dist_le_mul u (hball hu) v (hball hv)
  simpa only [Real.dist_eq, dist_eq_norm, Real.norm_eq_abs] using hdist

private lemma antitone_compositeObj_of_step_decrease {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f c : H → ℝ} {g : H → H}
    {L μ θ τMin τMax : ℝ} {x : ℕ → H} {τ α R : ℕ → ℝ}
    (hL : 0 < L)
    (hf_deriv : ∀ z : H, HasFDerivAt f (innerSL ℝ (g z)) z)
    (hg_lip : ∀ u v : H, ‖g u - g v‖ ≤ L * ‖u - v‖)
    (hc_conv : ConvexOn ℝ univ c) (hc_cont : Continuous c)
    (hμ : 0 < μ) (hθ : 0 < θ) (hτMin : 0 < τMin)
    (hτ : ∀ k : ℕ, τMin ≤ τ k ∧ τ k ≤ τMax)
    (hstep : ∀ k : ℕ, x (k + 1) = x k + α k • proxDir c g μ (τ k) (x k))
    (hactive : ∀ k : ℕ, proxDir c g μ (τ k) (x k) ≠ 0 →
      0 < α k ∧ α k ≤ 1 ∧ compositeObj f c μ (x k) ≤ R k ∧
      IsSemiMonotoneSufficientDescent (compositeObj f c μ) (R k) (x k)
        (proxDir c g μ (τ k) (x k))
        (descentMeasure g c μ (x k) (proxDir c g μ (τ k) (x k))) θ (α k) ∧
      IsSemiMonotoneCurvatureBound (compositeObj f c μ) (R k) (x k)
        (proxDir c g μ (τ k) (x k))
        (descentMeasure g c μ (x k) (proxDir c g μ (τ k) (x k))) L (α k))
    (hstop : ∀ k : ℕ, proxDir c g μ (τ k) (x k) = 0 → α k = 0) :
    (∀ k : ℕ, (θ / (2 * L * τMax ^ 2)) * ‖proxDir c g μ (τ k) (x k)‖ ^ 2 ≤
      compositeObj f c μ (x k) - compositeObj f c μ (x (k + 1))) ∧
      Antitone (fun k : ℕ ↦ compositeObj f c μ (x k)) := by
  have hτMax : 0 < τMax := lt_of_lt_of_le hτMin ((hτ 0).1.trans (hτ 0).2)
  have hγ₀ : 0 < θ / (2 * L * τMax ^ 2) := by positivity
  have hdec : ∀ k : ℕ, (θ / (2 * L * τMax ^ 2)) * ‖proxDir c g μ (τ k) (x k)‖ ^ 2 ≤
      compositeObj f c μ (x k) - compositeObj f c μ (x (k + 1)) := fun k ↦
    compositeObj_sub_ge_mul_norm_proxDir_sq hL hf_deriv hg_lip hc_conv hc_cont hμ hθ
      (lt_of_lt_of_le hτMin (hτ k).1) (hτ k).2 (hstep k) (hactive k) (hstop k)
  refine ⟨hdec, antitone_nat_of_succ_le fun k ↦ ?_⟩
  have hnonneg : 0 ≤ (θ / (2 * L * τMax ^ 2)) * ‖proxDir c g μ (τ k) (x k)‖ ^ 2 := by
    positivity
  linarith [hdec k]

private lemma limit_le_compositeObj_of_tendsto {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {f c : H → ℝ} {g : H → H} {μ : ℝ} {x : ℕ → H} {xStar : H}
    (hf_deriv : ∀ z : H, HasFDerivAt f (innerSL ℝ (g z)) z)
    (hc_cont : Continuous c)
    (hant : Antitone (fun k : ℕ ↦ compositeObj f c μ (x k)))
    (hx_lim : Filter.Tendsto x Filter.atTop (nhds xStar)) (k : ℕ) :
    compositeObj f c μ xStar ≤ compositeObj f c μ (x k) := by
  have hf_cont : Continuous f :=
    continuous_iff_continuousAt.2 fun z ↦ (hf_deriv z).differentiableAt.continuousAt
  have hF_eq : compositeObj f c μ = fun z ↦ f z + μ * c z := funext (compositeObj_def f c μ)
  have hF_cont : Continuous (compositeObj f c μ) := by
    rw [hF_eq]
    exact hf_cont.add (continuous_const.mul hc_cont)
  have hF_lim : Filter.Tendsto (fun n : ℕ ↦ compositeObj f c μ (x n)) Filter.atTop
      (nhds (compositeObj f c μ xStar)) :=
    (hF_cont.tendsto xStar).comp hx_lim
  exact le_of_tendsto hF_lim (Filter.eventually_atTop.2 ⟨k, fun n hkn ↦ hant hkn⟩)

/-- Unconditional linear objective-to-residual bound when `c` is locally Lipschitz around `xStar`:
`∃ C₁ > 0, ∀ᶠ k in atTop, compositeObj f c μ (x k) - compositeObj f c μ xStar ≤`
`C₁ * ‖proxDir c g μ (τ k) (x k)‖`. -/
theorem eventually_compositeObj_sub_le_linear_norm_proxDir {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f c : H → ℝ} {g : H → H}
    {μ L L' τMin τMax : ℝ} {xStar : H} {x : ℕ → H} {τ : ℕ → ℝ}
    (hf_deriv : ∀ z : H, HasFDerivAt f (innerSL ℝ (g z)) z)
    (hL : 0 < L) (hg_lip : ∀ u v : H, ‖g u - g v‖ ≤ L * ‖u - v‖)
    (hg_sc : HasStrongConvexGrad g L')
    (hc_conv : ConvexOn ℝ univ c) (hc_cont : Continuous c)
    (hc_locLip : ∃ δ > 0, ∃ Lc ≥ 0, ∀ u v : H,
      dist u xStar < δ → dist v xStar < δ → |c u - c v| ≤ Lc * ‖u - v‖)
    (hstat : IsStationary g c μ xStar)
    (hμ : 0 < μ) (hτMin : 0 < τMin)
    (hτ : ∀ k : ℕ, τMin ≤ τ k ∧ τ k ≤ τMax)
    (hx_lim : Filter.Tendsto x Filter.atTop (nhds xStar)) :
    ∃ C₁ > 0, ∀ᶠ k in Filter.atTop,
      compositeObj f c μ (x k) - compositeObj f c μ xStar ≤
        C₁ * ‖proxDir c g μ (τ k) (x k)‖ := by
  obtain ⟨hL', _⟩ := hasStrongConvexGrad_iff.1 hg_sc
  obtain ⟨δ, hδ, Lc, hLc, hlip⟩ := hc_locLip
  have hτMax : 0 < τMax := lt_of_lt_of_le hτMin ((hτ 0).1.trans (hτ 0).2)
  set C_err := (1 + τMax * L) / (τMin * L')
  have hC_err : 0 < C_err := by positivity
  set C_obj := ‖g xStar‖ + L / 2 + μ * Lc + 1
  have hC_obj : 0 < C_obj := by positivity
  refine ⟨C_obj * C_err, mul_pos hC_obj hC_err, ?_⟩
  have hev_ball : ∀ᶠ k in Filter.atTop, dist (x k) xStar < δ :=
    Metric.tendsto_nhds.1 hx_lim δ hδ
  have hev_one : ∀ᶠ k in Filter.atTop, dist (x k) xStar < 1 :=
    Metric.tendsto_nhds.1 hx_lim 1 zero_lt_one
  filter_upwards [hev_ball, hev_one] with k hkδ hk1
  have hnorm_le_one : ‖x k - xStar‖ ≤ 1 := by
    simpa only [dist_eq_norm] using hk1.le
  have hf_sub : f (x k) - f xStar ≤ (‖g xStar‖ + L / 2) * ‖x k - xStar‖ := by
    have hsm := smooth_descent_le hf_deriv hg_lip xStar (x k)
    have hcs := real_inner_le_norm (g xStar) (x k - xStar)
    have hsq : ‖x k - xStar‖ ^ 2 ≤ ‖x k - xStar‖ := by nlinarith [norm_nonneg (x k - xStar)]
    nlinarith
  have hc_sub : μ * (c (x k) - c xStar) ≤ μ * Lc * ‖x k - xStar‖ := by
    have hc_abs : c (x k) - c xStar ≤ Lc * ‖x k - xStar‖ :=
      (le_abs_self _).trans (hlip (x k) xStar hkδ (by simp [hδ]))
    nlinarith
  have hF_sub : compositeObj f c μ (x k) - compositeObj f c μ xStar ≤ C_obj * ‖x k - xStar‖ := by
    rw [compositeObj_sub]
    have hnonneg : 0 ≤ ‖x k - xStar‖ := norm_nonneg _
    dsimp only [C_obj]
    nlinarith
  have herr := norm_sub_stationary_le_uniform hstat hg_sc hL hg_lip hc_conv hc_cont
    hμ hτMin (hτ k).1 (hτ k).2 (x k)
  calc compositeObj f c μ (x k) - compositeObj f c μ xStar
      ≤ C_obj * ‖x k - xStar‖ := hF_sub
    _ ≤ C_obj * (C_err * ‖proxDir c g μ (τ k) (x k)‖) :=
        mul_le_mul_of_nonneg_left herr hC_obj.le
    _ = (C_obj * C_err) * ‖proxDir c g μ (τ k) (x k)‖ := by ring

/-- Specialization of `eventually_compositeObj_sub_le_linear_norm_proxDir` to
`EuclideanSpace ℝ (Fin n)`, deriving continuity and local Lipschitz continuity of `c`
automatically from `ConvexOn ℝ univ c`. -/
theorem eventually_compositeObj_sub_le_linear_norm_proxDir_euclidean {n : ℕ}
    {f c : EuclideanSpace ℝ (Fin n) → ℝ} {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {μ L L' τMin τMax : ℝ} {xStar : EuclideanSpace ℝ (Fin n)}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {τ : ℕ → ℝ}
    (hf_deriv : ∀ z, HasFDerivAt f (innerSL ℝ (g z)) z)
    (hL : 0 < L) (hg_lip : ∀ u v, ‖g u - g v‖ ≤ L * ‖u - v‖)
    (hg_sc : HasStrongConvexGrad g L')
    (hc_conv : ConvexOn ℝ univ c)
    (hstat : IsStationary g c μ xStar)
    (hμ : 0 < μ) (hτMin : 0 < τMin)
    (hτ : ∀ k : ℕ, τMin ≤ τ k ∧ τ k ≤ τMax)
    (hx_lim : Filter.Tendsto x Filter.atTop (nhds xStar)) :
    ∃ C₁ > 0, ∀ᶠ k in Filter.atTop,
      compositeObj f c μ (x k) - compositeObj f c μ xStar ≤
        C₁ * ‖proxDir c g μ (τ k) (x k)‖ :=
  eventually_compositeObj_sub_le_linear_norm_proxDir hf_deriv hL hg_lip hg_sc hc_conv
    hc_conv.locallyLipschitz.continuous (exists_local_lipschitz_ball_of_convexOn hc_conv xStar)
    hstat hμ hτMin hτ hx_lim

/-- Quadratic objective-to-residual bound when `c` has an `Lc`-Lipschitz gradient `gc`:
first-order stationarity cancels `⟪g xStar + μ • gc xStar, z - xStar⟫ = 0`, giving
`compositeObj f c μ z - compositeObj f c μ xStar ≤ C₂ * ‖proxDir c g μ τ z‖ ^ 2`. -/
theorem compositeObj_sub_le_sq_norm_proxDir_of_smooth_reg {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f c : H → ℝ} {g gc : H → H}
    {μ L L' Lc τMin τMax : ℝ} {xStar : H}
    (hf_deriv : ∀ z : H, HasFDerivAt f (innerSL ℝ (g z)) z)
    (hL : 0 < L) (hg_lip : ∀ u v : H, ‖g u - g v‖ ≤ L * ‖u - v‖)
    (hg_sc : HasStrongConvexGrad g L')
    (hc_conv : ConvexOn ℝ univ c)
    (hc_deriv : ∀ z : H, HasFDerivAt c (innerSL ℝ (gc z)) z)
    (hLc : 0 ≤ Lc) (hgc_lip : ∀ u v : H, ‖gc u - gc v‖ ≤ Lc * ‖u - v‖)
    (hstat : IsStationary g c μ xStar)
    (hμ : 0 < μ) (hτMin : 0 < τMin) :
    ∃ C₂ > 0, ∀ {τ : ℝ}, τMin ≤ τ → τ ≤ τMax → ∀ z : H,
      compositeObj f c μ z - compositeObj f c μ xStar ≤
        C₂ * ‖proxDir c g μ τ z‖ ^ 2 := by
  obtain ⟨hL', _⟩ := hasStrongConvexGrad_iff.1 hg_sc
  have hc_cont : Continuous c :=
    continuous_iff_continuousAt.2 fun z ↦ (hc_deriv z).differentiableAt.continuousAt
  have hgrad_zero : g xStar + μ • gc xStar = 0 := by
    by_contra hne
    have hnorm_pos : 0 < ‖g xStar + μ • gc xStar‖ := norm_pos_iff.2 hne
    set w := -(g xStar + μ • gc xStar)
    have hcoeff_nonneg : 0 ≤ μ * Lc / 2 := by positivity
    set t := (1 : ℝ) / (μ * Lc / 2 + 1)
    have ht_pos : 0 < t := by positivity
    have hopt_t := (isStationary_iff_forall_le hμ xStar).1 hstat (xStar + t • w)
    have hc_bound_t := smooth_descent_le hc_deriv hgc_lip xStar (xStar + t • w)
    rw [add_sub_cancel_left, inner_smul_right] at hopt_t hc_bound_t
    rw [norm_smul, Real.norm_of_nonneg ht_pos.le, mul_pow] at hc_bound_t
    have hinner_w : ⟪g xStar + μ • gc xStar, w⟫ = -‖w‖ ^ 2 := by
      dsimp only [w]
      rw [inner_neg_right, real_inner_self_eq_norm_sq, norm_neg]
    have hlin_t : t * ⟪g xStar, w⟫ + μ * (t * ⟪gc xStar, w⟫) = -t * ‖w‖ ^ 2 := by
      have h1 : ⟪g xStar + μ • gc xStar, w⟫ = ⟪g xStar, w⟫ + μ * ⟪gc xStar, w⟫ := by
        rw [inner_add_left, real_inner_smul_left]
      calc t * ⟪g xStar, w⟫ + μ * (t * ⟪gc xStar, w⟫)
          = t * (⟪g xStar, w⟫ + μ * ⟪gc xStar, w⟫) := by ring
        _ = t * (-‖w‖ ^ 2) := by rw [← h1, hinner_w]
        _ = -t * ‖w‖ ^ 2 := by ring
    have hw_pos : 0 < ‖w‖ ^ 2 := by
      have : 0 < ‖w‖ := by simpa only [w, norm_neg] using hnorm_pos
      positivity
    have ht_lt : t * (μ * Lc / 2) < 1 := by
      dsimp only [t]
      rw [one_div_mul_eq_div, div_lt_one (by linarith)]
      linarith
    have hc_mul : μ * (c (xStar + t • w) - c xStar) ≤
        μ * (t * ⟪gc xStar, w⟫ + Lc / 2 * (t ^ 2 * ‖w‖ ^ 2)) :=
      mul_le_mul_of_nonneg_left (by linarith [hc_bound_t]) hμ.le
    have hle1 : t * ‖w‖ ^ 2 ≤ μ * (Lc / 2 * (t ^ 2 * ‖w‖ ^ 2)) := by linarith
    have hfac : μ * (Lc / 2 * (t ^ 2 * ‖w‖ ^ 2)) = (t * (μ * Lc / 2)) * (t * ‖w‖ ^ 2) := by ring
    have htw_pos : 0 < t * ‖w‖ ^ 2 := mul_pos ht_pos hw_pos
    have hlt_strict : μ * (Lc / 2 * (t ^ 2 * ‖w‖ ^ 2)) < t * ‖w‖ ^ 2 := by
      rw [hfac]
      simpa only [one_mul] using mul_lt_mul_of_pos_right ht_lt htw_pos
    linarith
  set C_quad := (L + μ * Lc) / 2 + 1
  have hC_quad : 0 < C_quad := by positivity
  set C_err := (1 + max τMax τMin * L) / (τMin * L')
  have hC_err : 0 < C_err :=
    div_pos (add_pos_of_pos_of_nonneg zero_lt_one
      (mul_nonneg ((lt_of_lt_of_le hτMin (le_max_right _ _)).le) hL.le)) (mul_pos hτMin hL')
  refine ⟨C_quad * C_err ^ 2, mul_pos hC_quad (sq_pos_of_pos hC_err),
    fun {τ} hτ_lo hτ_hi z ↦ ?_⟩
  have hf_sub := smooth_descent_le hf_deriv hg_lip xStar z
  have hc_sub := smooth_descent_le hc_deriv hgc_lip xStar z
  have hcancel : ⟪g xStar, z - xStar⟫ + μ * ⟪gc xStar, z - xStar⟫ = 0 := by
    have h0 : ⟪g xStar + μ • gc xStar, z - xStar⟫ = 0 := by simp [hgrad_zero]
    rw [inner_add_left, real_inner_smul_left] at h0
    exact h0
  have hF_sub : compositeObj f c μ z - compositeObj f c μ xStar ≤ C_quad * ‖z - xStar‖ ^ 2 := by
    rw [compositeObj_sub]
    have hsq_nonneg : 0 ≤ ‖z - xStar‖ ^ 2 := sq_nonneg _
    dsimp only [C_quad]
    nlinarith
  have herr := norm_sub_stationary_le_uniform hstat hg_sc hL hg_lip hc_conv hc_cont
    hμ hτMin hτ_lo (hτ_hi.trans (le_max_left τMax τMin)) z
  have herr_sq : ‖z - xStar‖ ^ 2 ≤ C_err ^ 2 * ‖proxDir c g μ τ z‖ ^ 2 := by
    have hpow := pow_le_pow_left₀ (norm_nonneg _) herr 2
    linarith [show (C_err * ‖proxDir c g μ τ z‖) ^ 2 = C_err ^ 2 * ‖proxDir c g μ τ z‖ ^ 2 by ring]
  calc compositeObj f c μ z - compositeObj f c μ xStar
      ≤ C_quad * ‖z - xStar‖ ^ 2 := hF_sub
    _ ≤ C_quad * (C_err ^ 2 * ‖proxDir c g μ τ z‖ ^ 2) :=
        mul_le_mul_of_nonneg_left herr_sq hC_quad.le
    _ = (C_quad * C_err ^ 2) * ‖proxDir c g μ τ z‖ ^ 2 := by ring

/-- Local R-linear convergence (`Theorem 4`): on a complete
real inner product space `H`, for a sequence `x (k + 1) = x k + α k • proxDir c g μ (τ k) (x k)`
converging to a stationary point `xStar` under `L'`-strong convexity of `f`, `L`-Lipschitz
gradient `g`, semi-monotone Goldstein acceptance, and the local quadratic objective-to-residual
bound `compositeObj f c μ (x k) - compositeObj f c μ xStar ≤ C₂ * ‖proxDir c g μ (τ k) (x k)‖ ^ 2`,
there exist `q ∈ (0, 1)` and `ξ₁, ξ₂, ξ₃ > 0` such that for all `k : ℕ`:
`F(x k) - F(xStar) ≤ ξ₁ * q ^ (2 * k)`, `‖x k - xStar‖ ≤ ξ₂ * q ^ k`, and
`‖proxDir c g μ (τ k) (x k)‖ ≤ ξ₃ * q ^ k`. -/
theorem rLinear_local_convergence_of_quadBound {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f c : H → ℝ} {g : H → H}
    {μ θ L L' τMin τMax : ℝ} {xStar : H} {x : ℕ → H} {τ α R : ℕ → ℝ}
    (hL : 0 < L)
    (hf_deriv : ∀ z : H, HasFDerivAt f (innerSL ℝ (g z)) z)
    (hg_lip : ∀ u v : H, ‖g u - g v‖ ≤ L * ‖u - v‖)
    (hg_sc : HasStrongConvexGrad g L')
    (hc_conv : ConvexOn ℝ univ c) (hc_cont : Continuous c)
    (hstat : IsStationary g c μ xStar)
    (hμ : 0 < μ) (hθ : 0 < θ) (hτMin : 0 < τMin)
    (hτ : ∀ k : ℕ, τMin ≤ τ k ∧ τ k ≤ τMax)
    (hstep : ∀ k : ℕ, x (k + 1) = x k + α k • proxDir c g μ (τ k) (x k))
    (hactive : ∀ k : ℕ, proxDir c g μ (τ k) (x k) ≠ 0 →
      0 < α k ∧ α k ≤ 1 ∧ compositeObj f c μ (x k) ≤ R k ∧
      IsSemiMonotoneSufficientDescent (compositeObj f c μ) (R k) (x k)
        (proxDir c g μ (τ k) (x k))
        (descentMeasure g c μ (x k) (proxDir c g μ (τ k) (x k))) θ (α k) ∧
      IsSemiMonotoneCurvatureBound (compositeObj f c μ) (R k) (x k)
        (proxDir c g μ (τ k) (x k))
        (descentMeasure g c μ (x k) (proxDir c g μ (τ k) (x k))) L (α k))
    (hstop : ∀ k : ℕ, proxDir c g μ (τ k) (x k) = 0 → α k = 0)
    (hx_lim : Filter.Tendsto x Filter.atTop (nhds xStar))
    (hquad : ∃ C₂ > 0, ∀ᶠ k in Filter.atTop,
      compositeObj f c μ (x k) - compositeObj f c μ xStar ≤
        C₂ * ‖proxDir c g μ (τ k) (x k)‖ ^ 2) :
    ∃ q ξ₁ ξ₂ ξ₃ : ℝ,
      0 < q ∧ q < 1 ∧ 0 < ξ₁ ∧ 0 < ξ₂ ∧ 0 < ξ₃ ∧
      ∀ k : ℕ,
        compositeObj f c μ (x k) - compositeObj f c μ xStar ≤ ξ₁ * q ^ (2 * k) ∧
        ‖x k - xStar‖ ≤ ξ₂ * q ^ k ∧
        ‖proxDir c g μ (τ k) (x k)‖ ≤ ξ₃ * q ^ k := by
  obtain ⟨hL', _⟩ := hasStrongConvexGrad_iff.1 hg_sc
  have hτMax : 0 < τMax := lt_of_lt_of_le hτMin ((hτ 0).1.trans (hτ 0).2)
  set γ₀ := θ / (2 * L * τMax ^ 2)
  have hγ₀ : 0 < γ₀ := by positivity
  obtain ⟨hdec, hant⟩ := antitone_compositeObj_of_step_decrease hL hf_deriv hg_lip hc_conv hc_cont
    hμ hθ hτMin hτ hstep hactive hstop
  have hge_star : ∀ k : ℕ, compositeObj f c μ xStar ≤ compositeObj f c μ (x k) :=
    limit_le_compositeObj_of_tendsto hf_deriv hc_cont hant hx_lim
  obtain ⟨C₂, hC₂, hev_quad⟩ := hquad
  rw [Filter.eventually_atTop] at hev_quad
  obtain ⟨K₀, hK₀⟩ := hev_quad
  set M₂ := max C₂ (2 * γ₀)
  have hM₂_pos : 0 < M₂ := lt_of_lt_of_le hC₂ (le_max_left _ _)
  have hγ₀_lt_M₂ : γ₀ < M₂ := by
    have : 2 * γ₀ ≤ M₂ := le_max_right _ _
    linarith
  set r := 1 - γ₀ / M₂
  have hr_pos : 0 < r := by
    dsimp only [r]
    rw [sub_pos, div_lt_one hM₂_pos]
    exact hγ₀_lt_M₂
  have hr_lt_one : r < 1 := by
    dsimp only [r]
    linarith [div_pos hγ₀ hM₂_pos]
  have hstep_r : ∀ k : ℕ, K₀ ≤ k →
      compositeObj f c μ (x (k + 1)) - compositeObj f c μ xStar ≤
        r * (compositeObj f c μ (x k) - compositeObj f c μ xStar) := by
    intro k hk
    have hq1 : compositeObj f c μ (x k) - compositeObj f c μ xStar ≤
        M₂ * ‖proxDir c g μ (τ k) (x k)‖ ^ 2 :=
      (hK₀ k hk).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
    have hq2 : M₂ * ‖proxDir c g μ (τ k) (x k)‖ ^ 2 ≤
        (M₂ / γ₀) * (compositeObj f c μ (x k) - compositeObj f c μ (x (k + 1))) := by
      have hmul := mul_le_mul_of_nonneg_left (hdec k) (div_nonneg hM₂_pos.le hγ₀.le)
      have heq : (M₂ / γ₀) * (γ₀ * ‖proxDir c g μ (τ k) (x k)‖ ^ 2) =
          M₂ * ‖proxDir c g μ (τ k) (x k)‖ ^ 2 := by
        field_simp [hγ₀.ne']
      linarith
    have hq3 := hq1.trans hq2
    have hmul_r := mul_le_mul_of_nonneg_left hq3 (div_nonneg hγ₀.le hM₂_pos.le)
    have hcancel : (γ₀ / M₂) * ((M₂ / γ₀) *
        (compositeObj f c μ (x k) - compositeObj f c μ (x (k + 1)))) =
        compositeObj f c μ (x k) - compositeObj f c μ (x (k + 1)) := by
      field_simp [hγ₀.ne', hM₂_pos.ne']
    rw [hcancel] at hmul_r
    dsimp only [r]
    linarith [show (1 - γ₀ / M₂) * (compositeObj f c μ (x k) - compositeObj f c μ xStar) =
      (compositeObj f c μ (x k) - compositeObj f c μ xStar) -
      (γ₀ / M₂) * (compositeObj f c μ (x k) - compositeObj f c μ xStar) by ring]
  have hgeom_tail : ∀ j : ℕ,
      compositeObj f c μ (x (K₀ + j)) - compositeObj f c μ xStar ≤
        r ^ j * (compositeObj f c μ (x K₀) - compositeObj f c μ xStar) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have hk := hstep_r (K₀ + j) (Nat.le_add_right K₀ j)
      have hidx : K₀ + (j + 1) = K₀ + j + 1 := Nat.add_assoc K₀ j 1
      rw [hidx]
      calc compositeObj f c μ (x (K₀ + j + 1)) - compositeObj f c μ xStar
          ≤ r * (compositeObj f c μ (x (K₀ + j)) - compositeObj f c μ xStar) := hk
        _ ≤ r * (r ^ j * (compositeObj f c μ (x K₀) - compositeObj f c μ xStar)) :=
            mul_le_mul_of_nonneg_left ih hr_pos.le
        _ = r ^ (j + 1) * (compositeObj f c μ (x K₀) - compositeObj f c μ xStar) := by
            rw [pow_succ']
            ring
  set q := Real.sqrt r
  have hq_pos : 0 < q := Real.sqrt_pos.2 hr_pos
  have hq_lt_one : q < 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt hr_pos.le hr_lt_one
  have hq_sq : q ^ 2 = r := Real.sq_sqrt hr_pos.le
  set B₀ := compositeObj f c μ (x 0) - compositeObj f c μ xStar + 1
  have hB₀ : 0 < B₀ := by linarith [hge_star 0]
  have hq_pow_pos : 0 < q ^ (2 * K₀) := pow_pos hq_pos (2 * K₀)
  set ξ₁ := B₀ / q ^ (2 * K₀)
  have hξ₁ : 0 < ξ₁ := div_pos hB₀ hq_pow_pos
  set ξ₃ := Real.sqrt (ξ₁ / γ₀)
  have hξ₃ : 0 < ξ₃ := Real.sqrt_pos.2 (div_pos hξ₁ hγ₀)
  set C_err := (1 + τMax * L) / (τMin * L')
  have hC_err : 0 < C_err := by positivity
  set ξ₂ := C_err * ξ₃
  have hξ₂ : 0 < ξ₂ := mul_pos hC_err hξ₃
  refine ⟨q, ξ₁, ξ₂, ξ₃, hq_pos, hq_lt_one, hξ₁, hξ₂, hξ₃, fun k ↦ ?_⟩
  have hF_bound : compositeObj f c μ (x k) - compositeObj f c μ xStar ≤ ξ₁ * q ^ (2 * k) := by
    have hant_k : compositeObj f c μ (x k) - compositeObj f c μ xStar ≤ B₀ := by
      have h0 : compositeObj f c μ (x k) ≤ compositeObj f c μ (x 0) := hant (Nat.zero_le k)
      dsimp only [B₀]
      linarith
    by_cases hk : k ≤ K₀
    · have hpow_le : q ^ (2 * K₀) ≤ q ^ (2 * k) :=
        pow_le_pow_of_le_one hq_pos.le hq_lt_one.le (by omega)
      have hfac : 1 ≤ q ^ (2 * k) / q ^ (2 * K₀) := (one_le_div hq_pow_pos).2 hpow_le
      calc compositeObj f c μ (x k) - compositeObj f c μ xStar
          ≤ B₀ := hant_k
        _ ≤ B₀ * (q ^ (2 * k) / q ^ (2 * K₀)) :=
            le_mul_of_one_le_right hB₀.le hfac
        _ = ξ₁ * q ^ (2 * k) := by
            dsimp only [ξ₁]
            ring
    · have hK₀_le : K₀ ≤ k := Nat.le_of_not_ge hk
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hK₀_le
      have hant_K₀ : compositeObj f c μ (x K₀) - compositeObj f c μ xStar ≤ B₀ := by
        have h0 : compositeObj f c μ (x K₀) ≤ compositeObj f c μ (x 0) := hant (Nat.zero_le K₀)
        dsimp only [B₀]
        linarith
      have hrj : r ^ j = q ^ (2 * (K₀ + j)) / q ^ (2 * K₀) := by
        rw [← hq_sq, ← pow_mul, show 2 * (K₀ + j) = 2 * K₀ + 2 * j by ring, pow_add]
        field_simp [hq_pow_pos.ne']
      calc compositeObj f c μ (x (K₀ + j)) - compositeObj f c μ xStar
          ≤ r ^ j * (compositeObj f c μ (x K₀) - compositeObj f c μ xStar) := hgeom_tail j
        _ ≤ r ^ j * B₀ := mul_le_mul_of_nonneg_left hant_K₀ (pow_nonneg hr_pos.le j)
        _ = (q ^ (2 * (K₀ + j)) / q ^ (2 * K₀)) * B₀ := by rw [hrj]
        _ = ξ₁ * q ^ (2 * (K₀ + j)) := by
            dsimp only [ξ₁]
            ring
  have hd_bound : ‖proxDir c g μ (τ k) (x k)‖ ≤ ξ₃ * q ^ k := by
    have hsq1 : γ₀ * ‖proxDir c g μ (τ k) (x k)‖ ^ 2 ≤
        compositeObj f c μ (x k) - compositeObj f c μ xStar := by
      linarith [hdec k, hge_star (k + 1)]
    have hsq2 : ‖proxDir c g μ (τ k) (x k)‖ ^ 2 ≤ (ξ₃ * q ^ k) ^ 2 := by
      have hdiv : ‖proxDir c g μ (τ k) (x k)‖ ^ 2 ≤ (ξ₁ * q ^ (2 * k)) / γ₀ :=
        (le_div_iff₀' hγ₀).2 (hsq1.trans hF_bound)
      have heq : (ξ₃ * q ^ k) ^ 2 = (ξ₁ * q ^ (2 * k)) / γ₀ := by
        dsimp only [ξ₃]
        rw [mul_pow, Real.sq_sqrt (div_nonneg hξ₁.le hγ₀.le), ← pow_mul, mul_comm k 2]
        ring
      rwa [heq]
    have hsqrt := Real.sqrt_le_sqrt hsq2
    simpa only [Real.sqrt_sq (norm_nonneg _),
      Real.sqrt_sq (mul_nonneg hξ₃.le (pow_nonneg hq_pos.le k))] using hsqrt
  have hx_bound : ‖x k - xStar‖ ≤ ξ₂ * q ^ k := by
    have herr := norm_sub_stationary_le_uniform hstat hg_sc hL hg_lip hc_conv hc_cont
      hμ hτMin (hτ k).1 (hτ k).2 (x k)
    calc ‖x k - xStar‖
        ≤ C_err * ‖proxDir c g μ (τ k) (x k)‖ := herr
      _ ≤ C_err * (ξ₃ * q ^ k) := mul_le_mul_of_nonneg_left hd_bound hC_err.le
      _ = ξ₂ * q ^ k := by
          dsimp only [ξ₂]
          ring
  exact ⟨hF_bound, hx_bound, hd_bound⟩

/-- Unconditional R-linear convergence when the convex regularizer `c` has an `Lc`-Lipschitz
gradient `gc` (`Theorem 4` in the smooth-regularizer regime). -/
theorem rLinear_local_convergence_of_smooth_reg {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f c : H → ℝ} {g gc : H → H}
    {μ θ L L' Lc τMin τMax : ℝ} {xStar : H} {x : ℕ → H} {τ α R : ℕ → ℝ}
    (hL : 0 < L)
    (hf_deriv : ∀ z : H, HasFDerivAt f (innerSL ℝ (g z)) z)
    (hg_lip : ∀ u v : H, ‖g u - g v‖ ≤ L * ‖u - v‖)
    (hg_sc : HasStrongConvexGrad g L')
    (hc_conv : ConvexOn ℝ univ c)
    (hc_deriv : ∀ z : H, HasFDerivAt c (innerSL ℝ (gc z)) z)
    (hLc : 0 ≤ Lc) (hgc_lip : ∀ u v : H, ‖gc u - gc v‖ ≤ Lc * ‖u - v‖)
    (hstat : IsStationary g c μ xStar)
    (hμ : 0 < μ) (hθ : 0 < θ) (hτMin : 0 < τMin)
    (hτ : ∀ k : ℕ, τMin ≤ τ k ∧ τ k ≤ τMax)
    (hstep : ∀ k : ℕ, x (k + 1) = x k + α k • proxDir c g μ (τ k) (x k))
    (hactive : ∀ k : ℕ, proxDir c g μ (τ k) (x k) ≠ 0 →
      0 < α k ∧ α k ≤ 1 ∧ compositeObj f c μ (x k) ≤ R k ∧
      IsSemiMonotoneSufficientDescent (compositeObj f c μ) (R k) (x k)
        (proxDir c g μ (τ k) (x k))
        (descentMeasure g c μ (x k) (proxDir c g μ (τ k) (x k))) θ (α k) ∧
      IsSemiMonotoneCurvatureBound (compositeObj f c μ) (R k) (x k)
        (proxDir c g μ (τ k) (x k))
        (descentMeasure g c μ (x k) (proxDir c g μ (τ k) (x k))) L (α k))
    (hstop : ∀ k : ℕ, proxDir c g μ (τ k) (x k) = 0 → α k = 0)
    (hx_lim : Filter.Tendsto x Filter.atTop (nhds xStar)) :
    ∃ q ξ₁ ξ₂ ξ₃ : ℝ,
      0 < q ∧ q < 1 ∧ 0 < ξ₁ ∧ 0 < ξ₂ ∧ 0 < ξ₃ ∧
      ∀ k : ℕ,
        compositeObj f c μ (x k) - compositeObj f c μ xStar ≤ ξ₁ * q ^ (2 * k) ∧
        ‖x k - xStar‖ ≤ ξ₂ * q ^ k ∧
        ‖proxDir c g μ (τ k) (x k)‖ ≤ ξ₃ * q ^ k := by
  have hc_cont : Continuous c :=
    continuous_iff_continuousAt.2 fun z ↦ (hc_deriv z).differentiableAt.continuousAt
  obtain ⟨C₂, hC₂, hquad_all⟩ := compositeObj_sub_le_sq_norm_proxDir_of_smooth_reg
    hf_deriv hL hg_lip hg_sc hc_conv hc_deriv hLc hgc_lip hstat hμ hτMin
  exact rLinear_local_convergence_of_quadBound hL hf_deriv hg_lip hg_sc hc_conv hc_cont
    hstat hμ hθ hτMin hτ hstep hactive hstop hx_lim
    ⟨C₂, hC₂, Filter.Eventually.of_forall fun k ↦ hquad_all (hτ k).1 (hτ k).2 (x k)⟩

/-- Unconditional R-linear convergence in the purely smooth case `c = 0`. -/
theorem rLinear_local_convergence_smooth {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f : H → ℝ} {g : H → H}
    {μ θ L L' τMin τMax : ℝ} {xStar : H} {x : ℕ → H} {τ α R : ℕ → ℝ}
    (hL : 0 < L)
    (hf_deriv : ∀ z : H, HasFDerivAt f (innerSL ℝ (g z)) z)
    (hg_lip : ∀ u v : H, ‖g u - g v‖ ≤ L * ‖u - v‖)
    (hg_sc : HasStrongConvexGrad g L')
    (hstat : IsStationary g (fun _ ↦ 0) μ xStar)
    (hμ : 0 < μ) (hθ : 0 < θ) (hτMin : 0 < τMin)
    (hτ : ∀ k : ℕ, τMin ≤ τ k ∧ τ k ≤ τMax)
    (hstep : ∀ k : ℕ, x (k + 1) = x k + α k • proxDir (fun _ ↦ 0) g μ (τ k) (x k))
    (hactive : ∀ k : ℕ, proxDir (fun _ ↦ 0) g μ (τ k) (x k) ≠ 0 →
      0 < α k ∧ α k ≤ 1 ∧ compositeObj f (fun _ ↦ 0) μ (x k) ≤ R k ∧
      IsSemiMonotoneSufficientDescent (compositeObj f (fun _ ↦ 0) μ) (R k) (x k)
        (proxDir (fun _ ↦ 0) g μ (τ k) (x k))
        (descentMeasure g (fun _ ↦ 0) μ (x k) (proxDir (fun _ ↦ 0) g μ (τ k) (x k))) θ (α k) ∧
      IsSemiMonotoneCurvatureBound (compositeObj f (fun _ ↦ 0) μ) (R k) (x k)
        (proxDir (fun _ ↦ 0) g μ (τ k) (x k))
        (descentMeasure g (fun _ ↦ 0) μ (x k) (proxDir (fun _ ↦ 0) g μ (τ k) (x k))) L (α k))
    (hstop : ∀ k : ℕ, proxDir (fun _ ↦ 0) g μ (τ k) (x k) = 0 → α k = 0)
    (hx_lim : Filter.Tendsto x Filter.atTop (nhds xStar)) :
    ∃ q ξ₁ ξ₂ ξ₃ : ℝ,
      0 < q ∧ q < 1 ∧ 0 < ξ₁ ∧ 0 < ξ₂ ∧ 0 < ξ₃ ∧
      ∀ k : ℕ,
        compositeObj f (fun _ ↦ 0) μ (x k) - compositeObj f (fun _ ↦ 0) μ xStar ≤
          ξ₁ * q ^ (2 * k) ∧
        ‖x k - xStar‖ ≤ ξ₂ * q ^ k ∧
        ‖proxDir (fun _ ↦ 0) g μ (τ k) (x k)‖ ≤ ξ₃ * q ^ k :=
  rLinear_local_convergence_of_smooth_reg (gc := fun _ ↦ (0 : H)) hL hf_deriv hg_lip hg_sc
    (convexOn_const 0 convex_univ)
    (fun z ↦ by
      have h0 : innerSL ℝ (0 : H) = 0 := by ext v; simp
      rw [h0]
      exact hasFDerivAt_const (0 : ℝ) z)
    le_rfl (fun u v ↦ by simp) hstat hμ hθ hτMin hτ hstep hactive hstop hx_lim

/-- Specialization of `rLinear_local_convergence_of_quadBound` to `EuclideanSpace ℝ (Fin n)`,
deriving continuity of the convex regularizer `c` automatically from `ConvexOn ℝ univ c`. -/
theorem rLinear_local_convergence_euclidean {n : ℕ}
    {f c : EuclideanSpace ℝ (Fin n) → ℝ} {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {μ θ L L' τMin τMax : ℝ} {xStar : EuclideanSpace ℝ (Fin n)}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {τ α R : ℕ → ℝ}
    (hL : 0 < L)
    (hf_deriv : ∀ z, HasFDerivAt f (innerSL ℝ (g z)) z)
    (hg_lip : ∀ u v, ‖g u - g v‖ ≤ L * ‖u - v‖)
    (hg_sc : HasStrongConvexGrad g L')
    (hc_conv : ConvexOn ℝ univ c)
    (hstat : IsStationary g c μ xStar)
    (hμ : 0 < μ) (hθ : 0 < θ) (hτMin : 0 < τMin)
    (hτ : ∀ k : ℕ, τMin ≤ τ k ∧ τ k ≤ τMax)
    (hstep : ∀ k : ℕ, x (k + 1) = x k + α k • proxDir c g μ (τ k) (x k))
    (hactive : ∀ k : ℕ, proxDir c g μ (τ k) (x k) ≠ 0 →
      0 < α k ∧ α k ≤ 1 ∧ compositeObj f c μ (x k) ≤ R k ∧
      IsSemiMonotoneSufficientDescent (compositeObj f c μ) (R k) (x k)
        (proxDir c g μ (τ k) (x k))
        (descentMeasure g c μ (x k) (proxDir c g μ (τ k) (x k))) θ (α k) ∧
      IsSemiMonotoneCurvatureBound (compositeObj f c μ) (R k) (x k)
        (proxDir c g μ (τ k) (x k))
        (descentMeasure g c μ (x k) (proxDir c g μ (τ k) (x k))) L (α k))
    (hstop : ∀ k : ℕ, proxDir c g μ (τ k) (x k) = 0 → α k = 0)
    (hx_lim : Filter.Tendsto x Filter.atTop (nhds xStar))
    (hquad : ∃ C₂ > 0, ∀ᶠ k in Filter.atTop,
      compositeObj f c μ (x k) - compositeObj f c μ xStar ≤
        C₂ * ‖proxDir c g μ (τ k) (x k)‖ ^ 2) :
    ∃ q ξ₁ ξ₂ ξ₃ : ℝ,
      0 < q ∧ q < 1 ∧ 0 < ξ₁ ∧ 0 < ξ₂ ∧ 0 < ξ₃ ∧
      ∀ k : ℕ,
        compositeObj f c μ (x k) - compositeObj f c μ xStar ≤ ξ₁ * q ^ (2 * k) ∧
        ‖x k - xStar‖ ≤ ξ₂ * q ^ k ∧
        ‖proxDir c g μ (τ k) (x k)‖ ≤ ξ₃ * q ^ k :=
  rLinear_local_convergence_of_quadBound hL hf_deriv hg_lip hg_sc hc_conv
    hc_conv.locallyLipschitz.continuous hstat hμ hθ hτMin hτ hstep hactive hstop hx_lim hquad

/-- Nonsmooth kink witness showing `F(x k) - F(xStar) ≤ C₂ * ‖proxDir c g μ (τ k) (x k)‖ ^ 2`
fails in general when `∇f(xStar) ≠ 0`: for `f(x) = (1 / 2) * (x - 1) ^ 2`, `c(x) = |x|`, `μ = 1`,
`xStar = 0`, `τ k = 1 / 2`, and `x k = -(1 / 2) ^ k / 100`, `xStar` is stationary, `x k → 0`,
`proxDir c g 1 (1 / 2) (x k) = -x k`, and `F(x k) - F(0) = 2 * |x k| + (1 / 2) * |x k| ^ 2`. -/
theorem not_eventually_compositeObj_sub_le_quad_abs_witness :
    let f : ℝ → ℝ := fun z ↦ (1 / 2) * (z - 1) ^ 2
    let g : ℝ → ℝ := fun z ↦ z - 1
    let c : ℝ → ℝ := fun z ↦ |z|
    let x : ℕ → ℝ := fun k ↦ -((1 / 2 : ℝ) ^ k / 100)
    IsStationary g c 1 0 ∧
      HasStrongConvexGrad g 1 ∧
      Filter.Tendsto x Filter.atTop (nhds 0) ∧
      (∀ k : ℕ, proxDir c g 1 (1 / 2) (x k) = -x k) ∧
      ¬ ∃ C₂ : ℝ, ∀ᶠ k in Filter.atTop,
        compositeObj f c 1 (x k) - compositeObj f c 1 0 ≤
          C₂ * ‖proxDir c g 1 (1 / 2) (x k)‖ ^ 2 := by
  intro f g c x
  have hstat : IsStationary g c 1 0 := by
    rw [isStationary_iff]
    rintro ⟨x₀, ζ₀⟩ hp
    have habs : |x₀| ≤ ζ₀ := mem_epigraphSet_iff.1 hp
    have hx₀_le : x₀ ≤ ζ₀ := (le_abs_self x₀).trans habs
    have h2 : 0 ≤ -x₀ + ζ₀ :=
      (neg_add_cancel x₀).symm.trans_le (add_le_add_right hx₀_le (-x₀))
    simpa only [g, c, sub_zero, zero_sub, mul_neg_one, abs_zero, one_mul, RCLike.inner_apply,
      conj_trivial] using h2
  have hg_sc : HasStrongConvexGrad g 1 := by
    rw [hasStrongConvexGrad_iff]
    refine ⟨zero_lt_one, fun u v ↦ ?_⟩
    simp only [g, RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs, one_mul]
    nlinarith
  have hx_lim : Filter.Tendsto x Filter.atTop (nhds 0) := by
    have hpow : Filter.Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa only [x, zero_div, neg_zero] using (hpow.div_const 100).neg
  have hc_conv : ConvexOn ℝ univ c := by
    refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
    dsimp only [c]
    rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    calc |a * u + b * v| ≤ |a * u| + |b * v| := abs_add_le _ _
      _ = |a| * |u| + |b| * |v| := by rw [abs_mul, abs_mul]
      _ = a * |u| + b * |v| := by rw [abs_of_nonneg ha, abs_of_nonneg hb]
  have hprox : ∀ k : ℕ, proxDir c g 1 (1 / 2) (x k) = -x k := by
    intro k
    have hx_nonpos : x k ≤ 0 := by
      dsimp only [x]
      have : 0 ≤ (1 / 2 : ℝ) ^ k / 100 := by positivity
      linarith
    have hx_ge : -(1 / 100 : ℝ) ≤ x k := by
      dsimp only [x]
      have hpow_le : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      linarith
    have hstep0 : proxStep c g 1 (1 / 2) (x k) = 0 := by
      symm
      rw [proxStep_def, proxOp_eq_iff_isMinOn hc_conv continuous_abs (by norm_num),
        isMinOn_univ_iff]
      intro y
      set u := x k - (1 / 2 : ℝ) * g (x k)
      have hu_nonneg : 0 ≤ u := by
        dsimp only [u, g]
        linarith
      have hu_le : u ≤ 1 / 2 := by
        dsimp only [u, g]
        linarith
      simp only [c, abs_zero, mul_zero, one_mul, zero_add, sub_zero, Real.norm_eq_abs, sq_abs,
        smul_eq_mul]
      have hprod : u * y ≤ (1 / 2 : ℝ) * |y| := by
        calc u * y ≤ |u * y| := le_abs_self _
          _ = |u| * |y| := abs_mul u y
          _ = u * |y| := by rw [abs_of_nonneg hu_nonneg]
          _ ≤ (1 / 2 : ℝ) * |y| := mul_le_mul_of_nonneg_right hu_le (abs_nonneg y)
      change (1 / 2 : ℝ) * u ^ 2 ≤ (1 / 2 : ℝ) * |y| + (1 / 2 : ℝ) * (u - y) ^ 2
      nlinarith [sq_nonneg y]
    rw [proxDir_def, hstep0, zero_sub]
  refine ⟨hstat, hg_sc, hx_lim, hprox, ?_⟩
  rintro ⟨C₂, hev⟩
  rw [Filter.eventually_atTop] at hev
  obtain ⟨K, hK⟩ := hev
  have hpow_lim : Filter.Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hpos_eps : (0 : ℝ) < 100 / (|C₂| + 1) := by positivity
  obtain ⟨k, hsmall, hkK⟩ := ((Metric.tendsto_nhds.1 hpow_lim (100 / (|C₂| + 1)) hpos_eps).and
    (Filter.eventually_ge_atTop K)).exists
  have hxk_neg : x k < 0 := by
    dsimp only [x]
    have : 0 < (1 / 2 : ℝ) ^ k / 100 := by positivity
    linarith
  have hF_diff : compositeObj f c 1 (x k) - compositeObj f c 1 0 =
      (1 / 2) * (x k) ^ 2 - 2 * x k := by
    simp only [compositeObj_def, f, c, abs_of_neg hxk_neg, abs_zero]
    ring
  have hnorm_d : ‖proxDir c g 1 (1 / 2) (x k)‖ ^ 2 = (x k) ^ 2 := by
    rw [hprox k, norm_neg, Real.norm_eq_abs, sq_abs]
  have hk_ineq := hK k hkK
  rw [hF_diff, hnorm_d] at hk_ineq
  have hC₂_le : C₂ ≤ |C₂| := le_abs_self C₂
  have hpow_pos : 0 < (1 / 2 : ℝ) ^ k := by positivity
  have hpow_lt : (1 / 2 : ℝ) ^ k < 100 / (|C₂| + 1) := by
    simpa only [Real.dist_eq, sub_zero, abs_of_pos hpow_pos] using hsmall
  have hmul_lt : (|C₂| + 1) * ((1 / 2 : ℝ) ^ k) < 100 := by
    have := (lt_div_iff₀' (by positivity : (0 : ℝ) < |C₂| + 1)).1 hpow_lt
    linarith
  have hx_sq : (x k) ^ 2 = ((1 / 2 : ℝ) ^ k) ^ 2 / 10000 := by
    dsimp only [x]
    ring
  have hneg_x : -x k = (1 / 2 : ℝ) ^ k / 100 := by
    dsimp only [x]
    ring
  have h_abs_nonneg : 0 ≤ |C₂| := abs_nonneg C₂
  nlinarith [sq_nonneg (x k)]

end RLinearConvergence

end Papers.arxiv_2503_13099
