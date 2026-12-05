/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Boetius, Abdelrahman Abdelnaby, Ashok
   Kumar, Stefan Leue, Abdalla Swikir, Fares J. Abu-Dakka, "Stable Robot Motions on Manifolds:
   Learning Lyapunov-Constrained Neural Manifold ODEs", arXiv:2510.05707 (v1),
   https://arxiv.org/abs/2510.05707. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Papers.arxiv_2510_05707.LyapunovStability

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Geometry.Manifold.IntegralCurve.Transform
import TauCeti.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Geometry.Manifold.IntegralCurve.Basic
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace

/-!
# Counterexamples for Theorems 1 and 2 of Boetius et al.

This module provides compiling genuine-carrier counterexamples on `M = ℝ` and `WithLp 2 (ℝ × ℝ)`
demonstrating the three mathematical clarifications in `root.tex`
(`arXiv:2510.05707v1`) documented in `Papers/arxiv_2510_05707/README.md` (`## Formalization Notes`),
under standard Lean axioms using canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers.

## Main declarations

* `Papers.arxiv_2510_05707.erratum_exp_rate_counterexample`: for `V(x) = x^2` (`p = 2`),
  `h(x) = -x`, and `α = 2`, all hypotheses of Theorems 1 and 2 hold with `L_f V = -2 V`, yet
  `IsAlphaExpStable 𝓘(ℝ) f 0 2` fails while the sharp repaired rate `α / p = 1` holds.
* `Papers.arxiv_2510_05707.erratum_grad_vanish_and_stability_counterexample`: for a compactly
  supported `C^∞` Lipschitz network `H_net` and the smooth `1`-Lipschitz strictly convex function
  `C(y) = √(1 + ‖y‖^2) - 1`, `V` is identically `19 / 2` on `[1, 2]`, so `∇ V = 0`,
  `L_f V = 0 > -1 * V` on `[1, 2]`, and `IsAlphaExpStable 𝓘(ℝ) f 0 1` fails.
* `Papers.arxiv_2510_05707.erratum_convex_nonlipschitz_counterexample`: when `C` is smooth and
  convex without a global Lipschitz bound (`C(y) = y.2^4`), `V(x) / dist(x, 0)^2` is unbounded.

## Source correspondence

* `root.tex` (`arXiv:2510.05707v1`):
  * Theorem 1, Theorem 2, and Section 4.1
    (`\label{sec:nmode-arch}`, `root.tex:764`, `root.tex:796`, `root.tex:804`).
-/

public section

noncomputable section

open Bundle Filter Manifold Metric Set Topology
open scoped ContDiff InnerProductSpace Manifold NNReal

namespace Papers.arxiv_2510_05707

/-! ### 1. Real-Line Manifold and Integral-Curve Helpers -/

section RealHelpers

private lemma mvfderiv_id_real_apply (x : ℝ) (v : TangentSpace 𝓘(ℝ) x) :
    mvfderiv 𝓘(ℝ) (id : ℝ → ℝ) x v = NormedSpace.fromTangentSpace x v := by
  rw [mvfderiv_eq_fderiv, ContinuousLinearMap.comp_apply, fderiv_id,
    ContinuousLinearMap.id_apply]
  rfl

private lemma ambientTangentProj_id_real
    (hι : ∀ x : ℝ, Function.Injective (mvfderiv 𝓘(ℝ) (id : ℝ → ℝ) x)) (x w : ℝ) :
    ambientTangentProj 𝓘(ℝ) id hι x w = (NormedSpace.fromTangentSpace x).symm w := by
  have hw : w = mvfderiv 𝓘(ℝ) (id : ℝ → ℝ) x ((NormedSpace.fromTangentSpace x).symm w) := by
    rw [mvfderiv_id_real_apply, ContinuousLinearEquiv.apply_symm_apply]
  conv_lhs => rw [hw]
  exact ambientTangentProj_mvfderiv hι x _

private lemma baseVectorField_id_real
    (hι : ∀ x : ℝ, Function.Injective (mvfderiv 𝓘(ℝ) (id : ℝ → ℝ) x))
    (h : ℝ → ℝ) (x_e x : ℝ) :
    baseVectorField 𝓘(ℝ) id hι h x_e x =
      (NormedSpace.fromTangentSpace x).symm (h x - h x_e) := by
  rw [baseVectorField_def, ambientTangentProj_id_real, id_eq, id_eq]

private lemma mgradient_real_eq_deriv (V : ℝ → ℝ) (x : ℝ) :
    TauCeti.Manifold.mgradient 𝓘(ℝ) V x =
      (NormedSpace.fromTangentSpace x).symm (deriv V x) := by
  rw [TauCeti.Manifold.mgradient_eq_gradient_of_eq rfl V x, gradient_eq_deriv']
  rfl

private lemma isMIntegralCurveOn_of_hasDerivAt {ξ : ℝ → ℝ}
    {f : (x : ℝ) → TangentSpace 𝓘(ℝ) x} {s : Set ℝ}
    (hξ : ∀ t ∈ s, HasDerivAt ξ (NormedSpace.fromTangentSpace (ξ t) (f (ξ t))) t) :
    IsMIntegralCurveOn ξ f s := by
  rw [TauCeti.isMIntegralCurveOn_iff_isIntegralCurveOn]
  intro t ht
  exact (hξ t ht).hasDerivWithinAt

private lemma exists_log_exp_counter_time {β : ℝ} (hβ : 0 < β) :
    ∃ t : ℝ, 0 ≤ t ∧ β * Real.exp (-2 * t) < Real.exp (-t) := by
  refine ⟨Real.log (β + 1), (Real.log_pos (by linarith)).le, ?_⟩
  have hbp : 0 < β + 1 := by linarith
  have hexp : Real.exp (-Real.log (β + 1)) = (β + 1)⁻¹ := by
    rw [Real.exp_neg, Real.exp_log hbp]
  have hexp2 : Real.exp (-2 * Real.log (β + 1)) =
      Real.exp (-Real.log (β + 1)) * Real.exp (-Real.log (β + 1)) := by
    rw [← Real.exp_add]
    ring_nf
  have hlt : β * Real.exp (-Real.log (β + 1)) < 1 := by
    rw [hexp, ← div_eq_mul_inv, div_lt_one hbp]
    linarith
  rw [hexp2, ← mul_assoc]
  simpa using mul_lt_mul_of_pos_right hlt (Real.exp_pos (-Real.log (β + 1)))

private lemma exists_log_exp_unit_counter_time {β : ℝ} (hβ : 0 < β) :
    ∃ t : ℝ, 0 ≤ t ∧ β * Real.exp (-1 * t) < 1 := by
  refine ⟨Real.log (β + 1), (Real.log_pos (by linarith)).le, ?_⟩
  have hbp : 0 < β + 1 := by linarith
  have hexp : Real.exp (-1 * Real.log (β + 1)) = (β + 1)⁻¹ := by
    rw [neg_one_mul, Real.exp_neg, Real.exp_log hbp]
  rw [hexp, ← div_eq_mul_inv, div_lt_one hbp]
  linarith

end RealHelpers

/-! ### 2. Counterexample 1: Exponential Decay Rate (`α` vs `α / p`) -/

section ExpRateCounterexample

/-- On `M = ℝ` with `x_e = 0`, `V(x) = x^2` (`p = 2`, `c₁ = c₂ = 1`), `h(x) = -x`, `α = 2`,
and `E_sing = ∅`, every hypothesis of the manifold Lyapunov and sNMODE stability theorems holds
with `f = g`, `f(x) = -x`, and `L_f V(x) = -2 V(x)`, yet `IsAlphaExpStable 𝓘(ℝ) f 0 2` fails
(while the repaired rate `α / 2 = 1` holds). -/
theorem erratum_exp_rate_counterexample :
    let V : ℝ → ℝ :=
      lyapunovCandidate id (featureLift (fun _ : ℝ ↦ (0 : ℝ))) (fun _ ↦ 0) 1 0
    let g : (x : ℝ) → TangentSpace 𝓘(ℝ) x :=
      baseVectorField 𝓘(ℝ) id
        (by
          intro x u v huv
          apply (NormedSpace.fromTangentSpace x).injective
          simpa only [mvfderiv_eq_fderiv, ContinuousLinearMap.comp_apply, fderiv_id,
            ContinuousLinearMap.id_apply, ContinuousLinearEquiv.coe_coe] using huv)
        (fun x ↦ -x) 0
    let f : (x : ℝ) → TangentSpace 𝓘(ℝ) x := stableVectorField 𝓘(ℝ) g V 2 ∅
    MDifferentiable 𝓘(ℝ) 𝓘(ℝ) V ∧
      V 0 = 0 ∧
      (∀ x : ℝ, 1 * dist x 0 ^ 2 ≤ V x) ∧
      (∀ x : ℝ, V x ≤ 1 * dist x 0 ^ 2) ∧
      f = g ∧
      (∀ x : ℝ, NormedSpace.fromTangentSpace x (f x) = -x) ∧
      IsEquilibriumPoint 𝓘(ℝ) f 0 ∧
      (∀ x : ℝ, lieDeriv 𝓘(ℝ) f V x = -2 * V x) ∧
      IsMIntegralCurveOn (fun t : ℝ ↦ Real.exp (-t)) f (Ici 0) ∧
      ¬ IsAlphaExpStable 𝓘(ℝ) f 0 2 ∧
      IsAlphaExpStable 𝓘(ℝ) f 0 1 := by
  intro V g f
  have hV_eq : ∀ x : ℝ, V x = x ^ 2 := by
    intro x
    simp [V, lyapunovCandidate_def]
  have hV_fun : V = fun x : ℝ ↦ x ^ 2 := funext hV_eq
  have hV_diff : MDifferentiable 𝓘(ℝ) 𝓘(ℝ) V := by
    rw [hV_fun]
    exact (differentiable_pow 2).mdifferentiable
  have hV_zero : V 0 = 0 := lyapunovCandidate_self _ _ _ _ _
  have hV_low : ∀ x : ℝ, 1 * dist x 0 ^ 2 ≤ V x := by
    intro x
    rw [hV_eq, Real.dist_eq, sub_zero, sq_abs, one_mul]
  have hV_up : ∀ x : ℝ, V x ≤ 1 * dist x 0 ^ 2 := by
    intro x
    rw [hV_eq, Real.dist_eq, sub_zero, sq_abs, one_mul]
  have hg_eq : ∀ x : ℝ, g x = (NormedSpace.fromTangentSpace x).symm (-x) := by
    intro x
    dsimp only [g]
    rw [baseVectorField_id_real]
    congr 1
    ring
  have hgradV : ∀ x : ℝ,
      TauCeti.Manifold.mgradient 𝓘(ℝ) V x = (NormedSpace.fromTangentSpace x).symm (2 * x) := by
    intro x
    rw [mgradient_real_eq_deriv, hV_fun]
    have hd : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * x) x := by
      simpa using hasDerivAt_pow 2 x
    rw [hd.deriv]
  have hlie_g : ∀ x : ℝ, lieDeriv 𝓘(ℝ) g V x = -2 * V x := by
    intro x
    rw [lieDeriv_apply, hgradV, hg_eq, hV_eq,
      TauCeti.Manifold.inner_tangentSpace_vectorSpace,
      ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply]
    simp only [inner, RCLike.re_to_real, mul_comm, star_trivial]
    ring
  have hfg : f = g := by
    funext x
    dsimp only [f]
    rw [stableVectorField_of_notMem (Set.notMem_empty x), hlie_g]
    have hzero : (-2 * V x + 2 * V x) = 0 := by ring
    rw [hzero, max_self, zero_div, zero_smul, sub_zero]
  have hf_eq : ∀ x : ℝ, NormedSpace.fromTangentSpace x (f x) = -x := fun x ↦ by
    rw [hfg, hg_eq, ContinuousLinearEquiv.apply_symm_apply]
  have heq : IsEquilibriumPoint 𝓘(ℝ) f 0 := by
    rw [isEquilibriumPoint_iff]
    apply (NormedSpace.fromTangentSpace (0 : ℝ)).injective
    rw [hf_eq 0, neg_zero, map_zero]
  have hlie_f : ∀ x : ℝ, lieDeriv 𝓘(ℝ) f V x = -2 * V x := by
    intro x
    rw [hfg, hlie_g]
  have hcurve : IsMIntegralCurveOn (fun t : ℝ ↦ Real.exp (-t)) f (Ici 0) := by
    refine isMIntegralCurveOn_of_hasDerivAt fun t _ ↦ ?_
    rw [hf_eq]
    have hd := (hasDerivAt_neg t).exp
    simpa [mul_neg, mul_one] using hd
  have hnot_two : ¬ IsAlphaExpStable 𝓘(ℝ) f 0 2 := by
    intro hstab
    rcases isAlphaExpStable_iff.mp hstab with ⟨_, E_set, β, hwith⟩
    rw [isQuasiGloballyStableWith_def] at hwith
    rcases hwith with ⟨_, hE_fin, _, hβ_pos, hdecay⟩
    obtain ⟨x₀, hx₀_pos, hx₀_notMem⟩ := ((Set.Ioi_infinite (0 : ℝ)).sdiff hE_fin).nonempty
    let ξ : ℝ → ℝ := fun t ↦ x₀ * Real.exp (-t)
    have hξ0 : ξ 0 = x₀ := by simp [ξ]
    have hξ_curve : IsMIntegralCurveOn ξ f (Ici 0) := by
      refine isMIntegralCurveOn_of_hasDerivAt fun t _ ↦ ?_
      rw [hf_eq]
      have hd := (hasDerivAt_neg t).exp.const_mul x₀
      simpa [ξ, mul_neg] using hd
    obtain ⟨t, ht0, ht_lt⟩ := exists_log_exp_counter_time hβ_pos
    have hbound := hdecay x₀ hx₀_notMem ξ hξ0 hξ_curve t ht0
    have hdist_t : dist (ξ t) 0 = x₀ * Real.exp (-t) := by
      rw [Real.dist_eq, sub_zero, abs_of_pos (mul_pos hx₀_pos (Real.exp_pos _))]
    have hdist_0 : dist x₀ 0 = x₀ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hx₀_pos]
    rw [hdist_t, hdist_0] at hbound
    have hstrict : β * Real.exp (-2 * t) * x₀ < x₀ * Real.exp (-t) := by
      simpa [mul_comm, mul_left_comm, mul_assoc] using mul_lt_mul_of_pos_right ht_lt hx₀_pos
    linarith
  have hone : IsAlphaExpStable 𝓘(ℝ) f 0 1 := by
    have hlow_rpow : ∀ x : ℝ, 1 * dist x 0 ^ (2 : ℝ) ≤ V x := fun x ↦ by
      simpa using hV_low x
    have hup_rpow : ∀ x : ℝ, V x ≤ 1 * dist x 0 ^ (2 : ℝ) := fun x ↦ by
      simpa using hV_up x
    have hstab := lyapunov_isAlphaExpStable (I := 𝓘(ℝ)) (M := ℝ) (f := f) (V := V) (x_e := 0)
      (α := 2) (c₁ := 1) (c₂ := 1) (p := 2) heq hV_diff (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hlow_rpow hup_rpow (fun x ↦ (hlie_f x).le)
    simpa [show (2 : ℝ) / 2 = 1 by norm_num] using hstab
  exact ⟨hV_diff, hV_zero, hV_low, hV_up, hfg, hf_eq, heq, hlie_f, hcurve, hnot_two, hone⟩

end ExpRateCounterexample

/-! ### 3. Counterexample 2: Vanishing Gradient and Stability Failure -/

section GradVanishCounterexample

private lemma contDiff_plateau_hnet {ψ : ℝ → ℝ}
    (hψ_cd : ContDiff ℝ ∞ ψ) (hψ_out : ∀ r ∉ Ioo (1 / 2 : ℝ) (5 / 2), ψ r = 0) :
    ContDiff ℝ ∞ (fun x : ℝ ↦ ψ x * Real.sqrt ((11 - (1 / 4 : ℝ) * x ^ 2) ^ 2 - 1 - x ^ 2)) := by
  let Q : ℝ → ℝ := fun x ↦ (11 - (1 / 4 : ℝ) * x ^ 2) ^ 2 - 1 - x ^ 2
  have hQ_cd : ContDiff ℝ ∞ Q := by fun_prop
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ Ioo (0 : ℝ) 3
  · have hxsq : x ^ 2 < 9 := by nlinarith [hx.1, hx.2]
    have hQ_pos : 0 < Q x := by
      dsimp [Q]
      nlinarith
    have hsqrt_at : ContDiffAt ℝ ∞ (fun y : ℝ ↦ Real.sqrt (Q y)) x :=
      (Real.contDiffAt_sqrt hQ_pos.ne').comp x hQ_cd.contDiffAt
    exact hψ_cd.contDiffAt.mul hsqrt_at
  · have hev : (fun y : ℝ ↦ ψ y * Real.sqrt (Q y)) =ᶠ[𝓝 x] 0 := by
      refine Metric.eventually_nhds_iff.mpr ⟨1 / 2, by norm_num, fun y hy ↦ ?_⟩
      rw [Real.dist_eq, abs_lt] at hy
      have hy_out : y ∉ Ioo (1 / 2 : ℝ) (5 / 2) := by
        rw [mem_Ioo] at hx ⊢
        push Not at hx ⊢
        intro hy_gt
        have hx3 : 3 ≤ x := hx (by linarith)
        linarith
      simp [hψ_out y hy_out]
    exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq hev

private lemma exists_lipschitz_of_contDiff_plateau {H_net : ℝ → ℝ}
    (hH_cd : ContDiff ℝ ∞ H_net) (hH_zero : ∀ x ∉ Icc (0 : ℝ) 3, H_net x = 0) :
    ∃ L_H : ℝ≥0, LipschitzWith L_H H_net := by
  have hH_diff : Differentiable ℝ H_net := hH_cd.differentiable (by simp)
  have hderiv_cont : Continuous (fun x : ℝ ↦ ‖deriv H_net x‖₊) :=
    continuous_nnNorm.comp (hH_cd.continuous_deriv (by simp))
  obtain ⟨x₀, _, hx₀_max⟩ :=
    (isCompact_Icc (a := (0 : ℝ)) (b := 3)).exists_isMaxOn
      ⟨(0 : ℝ), ⟨by norm_num, by norm_num⟩⟩ hderiv_cont.continuousOn
  refine ⟨‖deriv H_net x₀‖₊, lipschitzWith_of_nnNorm_deriv_le hH_diff fun x ↦ ?_⟩
  by_cases hx : x ∈ Icc (0 : ℝ) 3
  · exact hx₀_max hx
  · have h_open : IsOpen ((Icc (0 : ℝ) 3)ᶜ) := isClosed_Icc.isOpen_compl
    have hev : H_net =ᶠ[𝓝 x] 0 :=
      Filter.Eventually.mono (h_open.mem_nhds hx) fun y hy ↦ hH_zero y hy
    have hd0 : deriv H_net x = 0 := by
      rw [hev.deriv_eq]
      simp
    simp [hd0]

private lemma contDiff_sqrt_one_add_norm_sq :
    ContDiff ℝ ∞ (fun y : WithLp 2 (ℝ × ℝ) ↦ Real.sqrt (1 + ‖y‖ ^ 2) - 1) := by
  have hnorm : ContDiff ℝ ∞ (fun y : WithLp 2 (ℝ × ℝ) ↦ 1 + ‖y‖ ^ 2) :=
    contDiff_const.add (contDiff_norm_sq ℝ)
  rw [contDiff_iff_contDiffAt]
  intro y
  have hpos : 0 < 1 + ‖y‖ ^ 2 := by positivity
  exact ((Real.contDiffAt_sqrt hpos.ne').comp y hnorm.contDiffAt).sub contDiffAt_const

private lemma lipschitzWith_sqrt_one_add_norm_sq :
    LipschitzWith 1 (fun y : WithLp 2 (ℝ × ℝ) ↦ Real.sqrt (1 + ‖y‖ ^ 2) - 1) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro u v
  rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm]
  set a : ℝ := Real.sqrt (1 + ‖u‖ ^ 2)
  set b : ℝ := Real.sqrt (1 + ‖v‖ ^ 2)
  have ha1 : 1 ≤ a := Real.one_le_sqrt.mpr (by linarith [sq_nonneg ‖u‖])
  have hb1 : 1 ≤ b := Real.one_le_sqrt.mpr (by linarith [sq_nonneg ‖v‖])
  have hab_pos : 0 < a + b := by linarith
  have ha_sq : a ^ 2 = 1 + ‖u‖ ^ 2 := Real.sq_sqrt (by positivity)
  have hb_sq : b ^ 2 = 1 + ‖v‖ ^ 2 := Real.sq_sqrt (by positivity)
  have hua : ‖u‖ ≤ a := by
    rw [← Real.sqrt_sq (norm_nonneg u)]
    exact Real.sqrt_le_sqrt (by linarith)
  have hvb : ‖v‖ ≤ b := by
    rw [← Real.sqrt_sq (norm_nonneg v)]
    exact Real.sqrt_le_sqrt (by linarith)
  have hprod : |a - b| * (a + b) ≤ ‖u - v‖ * (a + b) := by
    have hdiff : |a - b| * (a + b) = |a ^ 2 - b ^ 2| := by
      rw [← abs_of_pos hab_pos, ← abs_mul]
      congr 1
      ring
    have hnorm_diff : |a ^ 2 - b ^ 2| = |‖u‖ - ‖v‖| * (‖u‖ + ‖v‖) := by
      rw [ha_sq, hb_sq]
      have hsum_nn : 0 ≤ ‖u‖ + ‖v‖ := by positivity
      rw [← abs_of_nonneg hsum_nn, ← abs_mul]
      congr 1
      ring
    rw [hdiff, hnorm_diff]
    exact mul_le_mul (abs_norm_sub_norm_le u v) (add_le_add hua hvb) (by positivity)
      (norm_nonneg _)
  have hle : |a - b| ≤ ‖u - v‖ := le_of_mul_le_mul_right hprod hab_pos
  simpa [a, b] using hle

private lemma strictConvexOn_sqrt_one_add_norm_sq :
    StrictConvexOn ℝ Set.univ (fun y : WithLp 2 (ℝ × ℝ) ↦ Real.sqrt (1 + ‖y‖ ^ 2) - 1) := by
  refine ⟨convex_univ, fun u _ v _ huv a b ha hb hab ↦ ?_⟩
  let p : WithLp 2 (ℝ × WithLp 2 (ℝ × ℝ)) := WithLp.toLp 2 (1, u)
  let q : WithLp 2 (ℝ × WithLp 2 (ℝ × ℝ)) := WithLp.toLp 2 (1, v)
  have hp_norm : ‖p‖ = Real.sqrt (1 + ‖u‖ ^ 2) := by
    simp [p, WithLp.prod_norm_eq_of_L2]
  have hq_norm : ‖q‖ = Real.sqrt (1 + ‖v‖ ^ 2) := by
    simp [q, WithLp.prod_norm_eq_of_L2]
  have hp_pos : 0 < ‖p‖ := by
    rw [hp_norm]
    positivity
  have hcombo : a • p + b • q = WithLp.toLp 2 (1, a • u + b • v) := by
    apply (WithLp.equiv 2 (ℝ × WithLp 2 (ℝ × ℝ))).injective
    ext <;> simp [p, q, hab]
  have hcombo_norm : ‖a • p + b • q‖ = Real.sqrt (1 + ‖a • u + b • v‖ ^ 2) := by
    rw [hcombo]
    simp [WithLp.prod_norm_eq_of_L2]
  have hinner_lt : ⟪p, q⟫_ℝ < ‖p‖ * ‖q‖ := by
    by_contra hge
    push Not at hge
    have hid : ‖‖q‖ • p - ‖p‖ • q‖ ^ 2 =
        2 * ‖p‖ * ‖q‖ * (‖p‖ * ‖q‖ - ⟪p, q⟫_ℝ) := by
      rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg (norm_nonneg q),
        Real.norm_of_nonneg (norm_nonneg p), real_inner_smul_left, real_inner_smul_right]
      ring
    have hnonpos : ‖‖q‖ • p - ‖p‖ • q‖ ^ 2 ≤ 0 := by
      rw [hid]
      have h1 : 0 ≤ 2 * ‖p‖ * ‖q‖ := by positivity
      have h2 : ‖p‖ * ‖q‖ - ⟪p, q⟫_ℝ ≤ 0 := sub_nonpos.mpr hge
      exact mul_nonpos_of_nonneg_of_nonpos h1 h2
    have hzero : ‖‖q‖ • p - ‖p‖ • q‖ = 0 :=
      sq_eq_zero_iff.mp (le_antisymm hnonpos (sq_nonneg _))
    have heq_vec : ‖q‖ • p = ‖p‖ • q := sub_eq_zero.mp (norm_eq_zero.mp hzero)
    have hfst : ‖q‖ = ‖p‖ := by
      have h := congrArg (fun z : WithLp 2 (ℝ × WithLp 2 (ℝ × ℝ)) ↦ z.fst) heq_vec
      simpa [p, q] using h
    have hsnd : ‖p‖ • u = ‖p‖ • v := by
      have h := congrArg (fun z : WithLp 2 (ℝ × WithLp 2 (ℝ × ℝ)) ↦ z.snd) heq_vec
      simpa [p, q, hfst] using h
    exact huv (smul_right_injective (WithLp 2 (ℝ × ℝ)) hp_pos.ne' hsnd)
  have hsq_lt : ‖a • p + b • q‖ ^ 2 < (a * ‖p‖ + b * ‖q‖) ^ 2 := by
    have h1 : ‖a • p + b • q‖ ^ 2 =
        a ^ 2 * ‖p‖ ^ 2 + 2 * a * b * ⟪p, q⟫_ℝ + b ^ 2 * ‖q‖ ^ 2 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg ha.le,
        Real.norm_of_nonneg hb.le, real_inner_smul_left, real_inner_smul_right]
      ring
    have h2 : (a * ‖p‖ + b * ‖q‖) ^ 2 =
        a ^ 2 * ‖p‖ ^ 2 + 2 * a * b * (‖p‖ * ‖q‖) + b ^ 2 * ‖q‖ ^ 2 := by ring
    rw [h1, h2]
    linarith [mul_lt_mul_of_pos_left hinner_lt (by positivity : 0 < 2 * a * b)]
  have hnorm_lt : ‖a • p + b • q‖ < a * ‖p‖ + b * ‖q‖ := by
    nlinarith [norm_nonneg (a • p + b • q), mul_nonneg ha.le (norm_nonneg p),
      mul_nonneg hb.le (norm_nonneg q)]
  rw [hcombo_norm, hp_norm, hq_norm] at hnorm_lt
  dsimp only
  rw [smul_eq_mul, smul_eq_mul]
  linarith [hab]

/-- There exists a smooth, compactly supported, globally Lipschitz network `H_net : ℝ → ℝ` with
`H_net 0 = 0` such that `F = featureLift H_net` is smooth, injective, and Lipschitz, and
`C(y) = √(1 + ‖y‖^2) - 1` is smooth, `1`-Lipschitz, and strictly convex with `C(F 0) = 0`, yet
the resulting Lyapunov candidate `V` (`ε = 1 / 4`, `x_e = 0`) is constant `19 / 2` on `[1, 2]`:
its Riemannian gradient vanishes throughout `[1, 2]`, `L_f V = 0 > -V` on `[1, 2]`, and
`IsAlphaExpStable 𝓘(ℝ) f 0 1` fails. -/
theorem erratum_grad_vanish_and_stability_counterexample :
    ∃ H_net : ℝ → ℝ,
      let F : ℝ → WithLp 2 (ℝ × ℝ) := featureLift H_net
      let C : WithLp 2 (ℝ × ℝ) → ℝ := fun y ↦ Real.sqrt (1 + ‖y‖ ^ 2) - 1
      let V : ℝ → ℝ := lyapunovCandidate id F C (1 / 4) 0
      let g : (x : ℝ) → TangentSpace 𝓘(ℝ) x :=
        baseVectorField 𝓘(ℝ) id
          (by
            intro x u v huv
            apply (NormedSpace.fromTangentSpace x).injective
            simpa only [mvfderiv_eq_fderiv, ContinuousLinearMap.comp_apply, fderiv_id,
              ContinuousLinearMap.id_apply, ContinuousLinearEquiv.coe_coe] using huv)
          (fun _ ↦ 0) 0
      let f : (x : ℝ) → TangentSpace 𝓘(ℝ) x := stableVectorField 𝓘(ℝ) g V 1 ∅
      ContDiff ℝ ∞ H_net ∧
        (∃ L_H : ℝ≥0, LipschitzWith L_H H_net) ∧
        H_net 0 = 0 ∧
        ContDiff ℝ ∞ F ∧
        Function.Injective F ∧
        (∃ L_F : ℝ≥0, LipschitzWith L_F F) ∧
        ContDiff ℝ ∞ C ∧
        LipschitzWith 1 C ∧
        StrictConvexOn ℝ Set.univ C ∧
        (∀ y : WithLp 2 (ℝ × ℝ), y ≠ 0 → C 0 < C y) ∧
        C (F 0) = 0 ∧
        MDifferentiable 𝓘(ℝ) 𝓘(ℝ) V ∧
        V 0 = 0 ∧
        (∀ x : ℝ, (1 / 4 : ℝ) * dist x 0 ^ 2 ≤ V x) ∧
        (∃ c₂ : ℝ, 0 < c₂ ∧ ∀ x : ℝ, V x ≤ c₂ * dist x 0 ^ 2) ∧
        IsEquilibriumPoint 𝓘(ℝ) f 0 ∧
        (∀ x ∈ Icc (1 : ℝ) 2, V x = (19 / 2 : ℝ)) ∧
        (∀ x ∈ Icc (1 : ℝ) 2, TauCeti.Manifold.mgradient 𝓘(ℝ) V x = 0) ∧
        (∀ x ∈ Icc (1 : ℝ) 2,
          lieDeriv 𝓘(ℝ) f V x = 0 ∧ -1 * V x < lieDeriv 𝓘(ℝ) f V x) ∧
        ¬ IsAlphaExpStable 𝓘(ℝ) f 0 1 := by
  obtain ⟨ψ, hψ_cd, _, _, hψ_out, hψ_in, _⟩ :=
    TauCeti.exists_contDiff_plateau (a := 1 / 2) (b := 5 / 2) (δ := 1 / 2) (by norm_num)
  let Q : ℝ → ℝ := fun x ↦ (11 - (1 / 4 : ℝ) * x ^ 2) ^ 2 - 1 - x ^ 2
  let H_net : ℝ → ℝ := fun x ↦ ψ x * Real.sqrt (Q x)
  refine ⟨H_net, ?_⟩
  intro F C V g f
  have hH_cd : ContDiff ℝ ∞ H_net := contDiff_plateau_hnet hψ_cd hψ_out
  have hH_out : ∀ x ∉ Icc (0 : ℝ) 3, H_net x = 0 := by
    intro x hx
    have hx_oo : x ∉ Ioo (1 / 2 : ℝ) (5 / 2) := fun hx' ↦
      hx ⟨by linarith [hx'.1], by linarith [hx'.2]⟩
    simp [H_net, hψ_out x hx_oo]
  obtain ⟨L_H, hH_lip⟩ := exists_lipschitz_of_contDiff_plateau hH_cd hH_out
  have hH0 : H_net 0 = 0 := by
    have h0 : (0 : ℝ) ∉ Ioo (1 / 2 : ℝ) (5 / 2) := by
      rw [mem_Ioo]
      norm_num
    simp [H_net, hψ_out 0 h0]
  have hF_cd : ContDiff ℝ ∞ F := by
    have hpair : ContDiff ℝ ∞ (fun x : ℝ ↦ (H_net x, x)) := hH_cd.prodMk contDiff_id
    have hF_fun : F = fun x : ℝ ↦ WithLp.toLp 2 (H_net x, x) :=
      funext fun x ↦ featureLift_def H_net x
    rw [hF_fun]
    exact (WithLp.contDiff_toLp (p := 2) (𝕜 := ℝ) (E := ℝ) (F := ℝ)).comp hpair
  have hF_inj : Function.Injective F := injective_featureLift H_net
  have hF_lip : ∃ L_F : ℝ≥0, LipschitzWith L_F F := ⟨_, lipschitzWith_featureLift hH_lip⟩
  obtain ⟨L_F, hLF⟩ := hF_lip
  have hC_cd : ContDiff ℝ ∞ C := contDiff_sqrt_one_add_norm_sq
  have hC_lip : LipschitzWith 1 C := lipschitzWith_sqrt_one_add_norm_sq
  have hC_scvx : StrictConvexOn ℝ Set.univ C := strictConvexOn_sqrt_one_add_norm_sq
  have hC_min : ∀ y : WithLp 2 (ℝ × ℝ), y ≠ 0 → C 0 < C y := by
    intro y hy
    have hC0 : C 0 = 0 := by simp [C]
    have hnorm_pos : 0 < ‖y‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hy)
    have hsqrt : 1 < Real.sqrt (1 + ‖y‖ ^ 2) :=
      Real.lt_sqrt_of_sq_lt (by linarith)
    rw [hC0]
    dsimp [C]
    linarith
  have hCF0 : C (F 0) = 0 := by
    have hF0 : F 0 = 0 := by
      apply (WithLp.equiv 2 (ℝ × ℝ)).injective
      simp [F, featureLift_def, hH0]
    rw [hF0]
    simp [C]
  have hV_diff : MDifferentiable 𝓘(ℝ) 𝓘(ℝ) V := by
    have hV_fun : V = fun x : ℝ ↦
        smoothedRelu (C (F x) - C (F 0)) + (1 / 4 : ℝ) * x ^ 2 := by
      funext x
      simp [V, lyapunovCandidate_def]
    rw [hV_fun]
    have hdiff_cf : Differentiable ℝ (fun x : ℝ ↦ C (F x) - C (F 0)) :=
      ((hC_cd.differentiable (by simp)).comp (hF_cd.differentiable (by simp))).sub_const _
    have hdiff_real : Differentiable ℝ
        (fun x : ℝ ↦ smoothedRelu (C (F x) - C (F 0)) + (1 / 4 : ℝ) * x ^ 2) :=
      (differentiable_smoothedRelu.comp hdiff_cf).add
        ((differentiable_pow 2).const_mul (1 / 4 : ℝ))
    exact hdiff_real.mdifferentiable
  have hV0 : V 0 = 0 := lyapunovCandidate_self _ _ _ _ _
  have hV_low : ∀ x : ℝ, (1 / 4 : ℝ) * dist x 0 ^ 2 ≤ V x :=
    fun x ↦ mul_dist_sq_le_lyapunovCandidate _ _ _ _ _ x
  have hV_up : ∃ c₂ : ℝ, 0 < c₂ ∧ ∀ x : ℝ, V x ≤ c₂ * dist x 0 ^ 2 := by
    refine ⟨(1 / 2 : ℝ) * ((1 : ℝ≥0) * L_F * 1) ^ 2 + 1 / 4, by positivity, ?_⟩
    intro x
    exact lyapunovCandidate_le_mul_dist_sq LipschitzWith.id hLF hC_lip (1 / 4) 0 x
  have hg_zero : ∀ x : ℝ, g x = 0 := by
    intro x
    dsimp only [g]
    rw [baseVectorField_id_real]
    simp
  have hf_eq : IsEquilibriumPoint 𝓘(ℝ) f 0 := by
    rw [isEquilibriumPoint_iff]
    dsimp only [f]
    rw [stableVectorField_of_notMem (Set.notMem_empty 0), hg_zero 0, lieDeriv_apply, hg_zero 0,
      inner_zero_right, hV0, mul_zero, add_zero, max_self, zero_div, zero_smul, sub_zero]
  have hV_const : ∀ x ∈ Icc (1 : ℝ) 2, V x = (19 / 2 : ℝ) := by
    intro x hx
    have hx_in : x ∈ Icc ((1 / 2 : ℝ) + 1 / 2) ((5 / 2 : ℝ) - 1 / 2) := by
      constructor <;> linarith [hx.1, hx.2]
    have hψ_one : ψ x = 1 := hψ_in x hx_in
    have hxsq_le : x ^ 2 ≤ 4 := by nlinarith [hx.1, hx.2]
    have hQ_nn : 0 ≤ Q x := by
      dsimp [Q]
      nlinarith
    have hA_nn : 0 ≤ 11 - (1 / 4 : ℝ) * x ^ 2 := by linarith
    have hH_sq : (H_net x) ^ 2 = (11 - (1 / 4 : ℝ) * x ^ 2) ^ 2 - 1 - x ^ 2 := by
      dsimp [H_net]
      rw [hψ_one, one_mul, Real.sq_sqrt hQ_nn]
    have hF_norm_sq : 1 + ‖F x‖ ^ 2 = (11 - (1 / 4 : ℝ) * x ^ 2) ^ 2 := by
      have hfn : ‖F x‖ ^ 2 = (H_net x) ^ 2 + x ^ 2 := by
        simp [F, featureLift_def, WithLp.prod_norm_sq_eq_of_L2]
      rw [hfn, hH_sq]
      ring
    have hCFx : C (F x) = 10 - (1 / 4 : ℝ) * x ^ 2 := by
      dsimp [C]
      rw [hF_norm_sq, Real.sqrt_sq hA_nn]
      ring
    have hge1 : 1 ≤ C (F x) - C (F 0) := by
      rw [hCFx, hCF0]
      linarith
    dsimp only [V]
    rw [lyapunovCandidate_def, id_eq, id_eq, smoothedRelu_of_one_le hge1, hCFx, hCF0,
      Real.dist_eq, sub_zero, sq_abs]
    ring
  have hgrad_zero : ∀ x ∈ Icc (1 : ℝ) 2, TauCeti.Manifold.mgradient 𝓘(ℝ) V x = 0 := by
    intro x hx
    rw [mgradient_real_eq_deriv]
    have hdw_const : HasDerivWithinAt V 0 (Icc (1 : ℝ) 2) x :=
      (hasDerivWithinAt_const x (Icc (1 : ℝ) 2) (19 / 2 : ℝ)).congr hV_const (hV_const x hx)
    have hd0 : deriv V x = 0 :=
      hdw_const.deriv_eq_zero (uniqueDiffOn_Icc (by norm_num : (1 : ℝ) < 2) x hx)
    rw [hd0, map_zero]
  have hlie_fail : ∀ x ∈ Icc (1 : ℝ) 2,
      lieDeriv 𝓘(ℝ) f V x = 0 ∧ -1 * V x < lieDeriv 𝓘(ℝ) f V x := by
    intro x hx
    have hlie0 : lieDeriv 𝓘(ℝ) f V x = 0 := by
      rw [lieDeriv_apply, hgrad_zero x hx, inner_zero_left]
    refine ⟨hlie0, ?_⟩
    rw [hlie0, hV_const x hx]
    norm_num
  have hnot_exp : ¬ IsAlphaExpStable 𝓘(ℝ) f 0 1 := by
    intro hstab
    rcases isAlphaExpStable_iff.mp hstab with ⟨_, E_set, β, hwith⟩
    rw [isQuasiGloballyStableWith_def] at hwith
    rcases hwith with ⟨_, hE_fin, _, hβ_pos, hdecay⟩
    obtain ⟨x₀, hx₀_icc, hx₀_notMem⟩ :=
      ((Set.Icc_infinite (by norm_num : (1 : ℝ) < 2)).sdiff hE_fin).nonempty
    have hf_x₀ : f x₀ = 0 := by
      dsimp only [f]
      rw [stableVectorField_of_notMem (Set.notMem_empty x₀), hg_zero x₀,
        hgrad_zero x₀ hx₀_icc, smul_zero, sub_zero]
    let ξ : ℝ → ℝ := fun _ ↦ x₀
    have hξ_curve : IsMIntegralCurveOn ξ f (Ici 0) :=
      (isMIntegralCurve_const hf_x₀).isMIntegralCurveOn (Ici 0)
    obtain ⟨t, ht0, ht_lt⟩ := exists_log_exp_unit_counter_time hβ_pos
    have hbound := hdecay x₀ hx₀_notMem ξ rfl hξ_curve t ht0
    have hx₀_pos : 0 < x₀ := by linarith [hx₀_icc.1]
    have hdist : dist x₀ 0 = x₀ := by rw [Real.dist_eq, sub_zero, abs_of_pos hx₀_pos]
    change dist x₀ 0 ≤ β * Real.exp (-1 * t) * dist x₀ 0 at hbound
    rw [hdist] at hbound
    have hstrict : β * Real.exp (-1 * t) * x₀ < x₀ := by
      simpa using mul_lt_mul_of_pos_right ht_lt hx₀_pos
    linarith
  exact ⟨hH_cd, ⟨L_H, hH_lip⟩, hH0, hF_cd, hF_inj, ⟨L_F, hLF⟩, hC_cd, hC_lip, hC_scvx,
    hC_min, hCF0, hV_diff, hV0, hV_low, hV_up, hf_eq, hV_const, hgrad_zero, hlie_fail,
    hnot_exp⟩

end GradVanishCounterexample

/-! ### 4. Counterexample 3: Unbounded Quadratic Ratio Without Global Lipschitz `C` -/

section ConvexNonLipschitzCounterexample

/-- On `M = ℝ` with `x_e = 0` and `ε = 1`, taking `F(x) = (0, x)` (smooth, injective,
`1`-Lipschitz) and `C(y) = y.2^4` (smooth, globally convex, strictly convex in `y.2`, with
`C(F 0) = 0`) without a global Lipschitz bound on `C` yields `V(x) = σ(x^4) + x^2`, for which no
global quadratic upper bound `V(x) ≤ c₂ * dist x 0 ^ 2` holds. -/
theorem erratum_convex_nonlipschitz_counterexample :
    let F : ℝ → WithLp 2 (ℝ × ℝ) := featureLift (fun _ : ℝ ↦ (0 : ℝ))
    let C : WithLp 2 (ℝ × ℝ) → ℝ := fun y ↦ (y.ofLp.2) ^ 4
    ContDiff ℝ ∞ F ∧
      Function.Injective F ∧
      LipschitzWith 1 F ∧
      ContDiff ℝ ∞ C ∧
      ConvexOn ℝ Set.univ C ∧
      StrictConvexOn ℝ Set.univ (fun t : ℝ ↦ t ^ 4) ∧
      (∀ x y : WithLp 2 (ℝ × ℝ), x.ofLp.2 ≠ y.ofLp.2 →
        ∀ a b : ℝ, 0 < a → 0 < b → a + b = 1 → C (a • x + b • y) < a * C x + b * C y) ∧
      C (F 0) = 0 ∧
      ¬ ∃ c₂ : ℝ, ∀ x : ℝ, lyapunovCandidate id F C 1 0 x ≤ c₂ * dist x 0 ^ 2 := by
  intro F C
  have hF_cd : ContDiff ℝ ∞ F := by
    have hpair : ContDiff ℝ ∞ (fun x : ℝ ↦ ((0 : ℝ), x)) := contDiff_const.prodMk contDiff_id
    have hF_fun : F = fun x : ℝ ↦ WithLp.toLp 2 ((0 : ℝ), x) :=
      funext fun x ↦ featureLift_def _ x
    rw [hF_fun]
    exact (WithLp.contDiff_toLp (p := 2) (𝕜 := ℝ) (E := ℝ) (F := ℝ)).comp hpair
  have hF_inj : Function.Injective F := injective_featureLift _
  have hF_lip : LipschitzWith 1 F := by
    have h := lipschitzWith_featureLift (LipschitzWith.const (α := ℝ) (0 : ℝ))
    simpa using h
  have hC_cd : ContDiff ℝ ∞ C := by
    have hsnd : ContDiff ℝ ∞ (fun y : WithLp 2 (ℝ × ℝ) ↦ y.ofLp.2) :=
      contDiff_snd.comp (WithLp.contDiff_ofLp (p := 2) (𝕜 := ℝ) (E := ℝ) (F := ℝ))
    exact hsnd.pow 4
  have h_scvx4 : StrictConvexOn ℝ Set.univ (fun t : ℝ ↦ t ^ 4) :=
    Even.strictConvexOn_pow (by decide) (by norm_num)
  have hC_cvx : ConvexOn ℝ Set.univ C := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    have hcvx := h_scvx4.convexOn.2 (Set.mem_univ x.ofLp.2) (Set.mem_univ y.ofLp.2) ha hb hab
    simpa [C, smul_eq_mul] using hcvx
  have hC_scvx2 : ∀ x y : WithLp 2 (ℝ × ℝ), x.ofLp.2 ≠ y.ofLp.2 →
      ∀ a b : ℝ, 0 < a → 0 < b → a + b = 1 → C (a • x + b • y) < a * C x + b * C y := by
    intro x y hxy a b ha hb hab
    have hlt := h_scvx4.2 (Set.mem_univ x.ofLp.2) (Set.mem_univ y.ofLp.2) hxy ha hb hab
    simpa [C, smul_eq_mul] using hlt
  have hCF0 : C (F 0) = 0 := by
    simp [C, F, featureLift_def]
  have h_unbdd : ¬ ∃ c₂ : ℝ, ∀ x : ℝ,
      lyapunovCandidate id F C 1 0 x ≤ c₂ * dist x 0 ^ 2 := by
    rintro ⟨c₂, hc₂⟩
    let x : ℝ := max 1 (|c₂| + 2)
    have hx1 : 1 ≤ x := le_max_left _ _
    have hx_abs : |c₂| + 2 ≤ x := le_max_right _ _
    have hC_Fx : C (F x) = x ^ 4 := by simp [C, F, featureLift_def]
    have hx4 : 1 ≤ x ^ 4 := one_le_pow₀ hx1
    have hV_x : lyapunovCandidate id F C 1 0 x = x ^ 4 - 1 / 2 + x ^ 2 := by
      rw [lyapunovCandidate_def, id_eq, id_eq, hC_Fx, hCF0, sub_zero, smoothedRelu_of_one_le hx4,
        Real.dist_eq, sub_zero, sq_abs, one_mul]
    have hdist_x : dist x 0 ^ 2 = x ^ 2 := by
      rw [Real.dist_eq, sub_zero, sq_abs]
    have hle := hc₂ x
    rw [hV_x, hdist_x] at hle
    have hx_c2 : c₂ + 2 ≤ x ^ 2 := by
      have hc2_le : c₂ + 2 ≤ |c₂| + 2 := add_le_add (le_abs_self c₂) le_rfl
      have hx_le_sq : x ≤ x ^ 2 := by nlinarith
      linarith
    have hx4_ge : (c₂ + 2) * x ^ 2 ≤ x ^ 4 := by
      have hcalc : (c₂ + 2) * x ^ 2 ≤ x ^ 2 * x ^ 2 :=
        mul_le_mul_of_nonneg_right hx_c2 (sq_nonneg x)
      nlinarith
    have hx2_gt : (1 / 2 : ℝ) < x ^ 2 := by nlinarith
    linarith
  exact ⟨hF_cd, hF_inj, hF_lip, hC_cd, hC_cvx, h_scvx4, hC_scvx2, hCF0, h_unbdd⟩

end ConvexNonLipschitzCounterexample

end Papers.arxiv_2510_05707
