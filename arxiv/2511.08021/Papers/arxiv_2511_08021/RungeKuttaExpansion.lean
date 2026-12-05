module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josselin Garnier, Laurent Mertz, "A control
   variate method based on polynomial approximation of Brownian path", arXiv:2511.08021,
   https://arxiv.org/abs/2511.08021v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_08021.IteratedIntegrals

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Perturbative ODE Expansions for the Parabolic Runge-Kutta Solver

Asymptotic integral expansions up to $O(h^2)$ for the parabolic-driven ODE
$\dot{z}(u) = h b(z(u)) + h^{1/2} P(u) \sigma(z(u))$ from Appendix C (`app:solvesde`,
`lem:rk`) of Garnier and Mertz (`arXiv:2511.08021v1`).

## Main declarations

- `rkOp2_sub_norm_le`: global Lipschitz bound for the second-order iterated operator `rkOp2`.
- `rkIterFtcFirstOrder`: first-order Fundamental Theorem of Calculus splitting along `z`.
- `rkIterFtcSecondOrder`: uniform $O(h^{3/2})$ expansion of `f(z(u))`.
- `rkDriftIntegralExp`: $O(h^2)$ expansion of `h ∫₀¹ b(z(u)) du`.
- `rkDiffIntegralExp`: $O(h^2)$ expansion of `√h ∫₀¹ P(u) σ(z(u)) du`.

## Source correspondence

- Appendix C (`app:solvesde`, `lem:rk`, lines 2094--2142): asymptotic expansion of $f(z(u))$,
  $\int_0^1 b(z(u)) \dd u$, $\int_0^1 \sigma(z(u)) P(u) \dd u$, and `eq:formula_zeta`.

## Formalization Notes

None in this module (see `RungeKuttaSolver.lean` for Section 4.1 and Appendix C errata).
-/

@[expose] public section

open MeasureTheory Set Filter Real
open scoped Topology BigOperators

namespace Papers.arxiv_2511_08021

/-- Global Lipschitz bound for `rkOp2 f g` under uniform `C³`/`C²` derivative bounds. -/
theorem rkOp2_sub_norm_le {p : ℕ}
    {f g : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)} {M : ℝ} (hM : 0 ≤ M)
    (hf : ContDiff ℝ 3 f) (hf'_bd : ∀ x, ‖fderiv ℝ f x‖ ≤ M)
    (hf''_bd : ∀ x, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ M)
    (hf'''_bd : ∀ x, ‖fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x‖ ≤ M)
    (hg : ContDiff ℝ 2 g) (hg_bd : ∀ x, ‖g x‖ ≤ M) (hg'_bd : ∀ x, ‖fderiv ℝ g x‖ ≤ M)
    (hg''_bd : ∀ x, ‖fderiv ℝ (fderiv ℝ g) x‖ ≤ M) (x y : EuclideanSpace ℝ (Fin p)) :
    ‖rkOp2 f g x - rkOp2 f g y‖ ≤ (6 * M ^ 3) * ‖x - y‖ := by
  let f₁ := fderiv ℝ f
  let f₂ := fderiv ℝ f₁
  let g₁ := fderiv ℝ g
  have hf1_diff : Differentiable ℝ f₁ :=
    (hf.fderiv_right (m := 1) (by decide)).differentiable (by decide)
  have hf2_diff : Differentiable ℝ f₂ :=
    ((hf.fderiv_right (m := 2) (by decide)).fderiv_right (m := 1) (by decide)).differentiable
      (by decide)
  have hg_diff : Differentiable ℝ g := hg.differentiable (by decide)
  have hg1_diff : Differentiable ℝ g₁ :=
    (hg.fderiv_right (m := 1) (by decide)).differentiable (by decide)
  have hf1_lip : ‖f₁ x - f₁ y‖ ≤ M * ‖x - y‖ :=
    convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun z _ ↦ hf1_diff z)
      (fun z _ ↦ hf''_bd z) (mem_univ y) (mem_univ x)
  have hf2_lip : ‖f₂ x - f₂ y‖ ≤ M * ‖x - y‖ :=
    convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun z _ ↦ hf2_diff z)
      (fun z _ ↦ hf'''_bd z) (mem_univ y) (mem_univ x)
  have hg_lip : ‖g x - g y‖ ≤ M * ‖x - y‖ :=
    convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun z _ ↦ hg_diff z)
      (fun z _ ↦ hg'_bd z) (mem_univ y) (mem_univ x)
  have hg1_lip : ‖g₁ x - g₁ y‖ ≤ M * ‖x - y‖ :=
    convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun z _ ↦ hg1_diff z)
      (fun z _ ↦ hg''_bd z) (mem_univ y) (mem_univ x)
  have hterm1 : ‖f₂ x (g x) (g x) - f₂ y (g y) (g y)‖ ≤ (3 * M ^ 3) * ‖x - y‖ := by
    have hsplit : f₂ x (g x) (g x) - f₂ y (g y) (g y) =
        (f₂ x - f₂ y) (g x) (g x) + f₂ y (g x - g y) (g x) + f₂ y (g y) (g x - g y) := by
      simp only [sub_apply, map_sub]
      abel
    rw [hsplit]
    have h1 : ‖(f₂ x - f₂ y) (g x) (g x)‖ ≤ M ^ 3 * ‖x - y‖ := by
      calc ‖(f₂ x - f₂ y) (g x) (g x)‖
          ≤ ‖(f₂ x - f₂ y) (g x)‖ * ‖g x‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (‖f₂ x - f₂ y‖ * ‖g x‖) * ‖g x‖ := by
            gcongr
            exact ContinuousLinearMap.le_opNorm _ _
        _ ≤ ((M * ‖x - y‖) * M) * M := by
            gcongr
            · exact hg_bd x
            · exact hg_bd x
        _ = M ^ 3 * ‖x - y‖ := by ring
    have h2 : ‖f₂ y (g x - g y) (g x)‖ ≤ M ^ 3 * ‖x - y‖ := by
      calc ‖f₂ y (g x - g y) (g x)‖
          ≤ ‖f₂ y (g x - g y)‖ * ‖g x‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (‖f₂ y‖ * ‖g x - g y‖) * ‖g x‖ := by
            gcongr
            exact ContinuousLinearMap.le_opNorm _ _
        _ ≤ (M * (M * ‖x - y‖)) * M := by
            gcongr
            · exact hf''_bd y
            · exact hg_bd x
        _ = M ^ 3 * ‖x - y‖ := by ring
    have h3 : ‖f₂ y (g y) (g x - g y)‖ ≤ M ^ 3 * ‖x - y‖ := by
      calc ‖f₂ y (g y) (g x - g y)‖
          ≤ ‖f₂ y (g y)‖ * ‖g x - g y‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (‖f₂ y‖ * ‖g y‖) * ‖g x - g y‖ := by
            gcongr
            exact ContinuousLinearMap.le_opNorm _ _
        _ ≤ (M * M) * (M * ‖x - y‖) := by
            gcongr
            · exact hf''_bd y
            · exact hg_bd y
        _ = M ^ 3 * ‖x - y‖ := by ring
    calc ‖(f₂ x - f₂ y) (g x) (g x) + f₂ y (g x - g y) (g x) + f₂ y (g y) (g x - g y)‖
        ≤ ‖(f₂ x - f₂ y) (g x) (g x) + f₂ y (g x - g y) (g x)‖ + ‖f₂ y (g y) (g x - g y)‖ :=
          norm_add_le _ _
      _ ≤ ‖(f₂ x - f₂ y) (g x) (g x)‖ + ‖f₂ y (g x - g y) (g x)‖ + ‖f₂ y (g y) (g x - g y)‖ := by
          gcongr; exact norm_add_le _ _
      _ ≤ M ^ 3 * ‖x - y‖ + M ^ 3 * ‖x - y‖ + M ^ 3 * ‖x - y‖ := by gcongr
      _ = (3 * M ^ 3) * ‖x - y‖ := by ring
  have hterm2 : ‖f₁ x (g₁ x (g x)) - f₁ y (g₁ y (g y))‖ ≤ (3 * M ^ 3) * ‖x - y‖ := by
    have hsplit : f₁ x (g₁ x (g x)) - f₁ y (g₁ y (g y)) =
        (f₁ x - f₁ y) (g₁ x (g x)) + f₁ y ((g₁ x - g₁ y) (g x)) + f₁ y (g₁ y (g x - g y)) := by
      simp only [sub_apply, map_sub]
      abel
    rw [hsplit]
    have h1 : ‖(f₁ x - f₁ y) (g₁ x (g x))‖ ≤ M ^ 3 * ‖x - y‖ := by
      calc ‖(f₁ x - f₁ y) (g₁ x (g x))‖
          ≤ ‖f₁ x - f₁ y‖ * ‖g₁ x (g x)‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ ‖f₁ x - f₁ y‖ * (‖g₁ x‖ * ‖g x‖) := by
            gcongr
            exact ContinuousLinearMap.le_opNorm _ _
        _ ≤ (M * ‖x - y‖) * (M * M) := by
            gcongr
            · exact hg'_bd x
            · exact hg_bd x
        _ = M ^ 3 * ‖x - y‖ := by ring
    have h2 : ‖f₁ y ((g₁ x - g₁ y) (g x))‖ ≤ M ^ 3 * ‖x - y‖ := by
      calc ‖f₁ y ((g₁ x - g₁ y) (g x))‖
          ≤ ‖f₁ y‖ * ‖(g₁ x - g₁ y) (g x)‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ ‖f₁ y‖ * (‖g₁ x - g₁ y‖ * ‖g x‖) := by
            gcongr
            exact ContinuousLinearMap.le_opNorm _ _
        _ ≤ M * ((M * ‖x - y‖) * M) := by
            gcongr
            · exact hf'_bd y
            · exact hg_bd x
        _ = M ^ 3 * ‖x - y‖ := by ring
    have h3 : ‖f₁ y (g₁ y (g x - g y))‖ ≤ M ^ 3 * ‖x - y‖ := by
      calc ‖f₁ y (g₁ y (g x - g y))‖
          ≤ ‖f₁ y‖ * ‖g₁ y (g x - g y)‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ ‖f₁ y‖ * (‖g₁ y‖ * ‖g x - g y‖) := by
            gcongr
            exact ContinuousLinearMap.le_opNorm _ _
        _ ≤ M * (M * (M * ‖x - y‖)) := by
            gcongr
            · exact hf'_bd y
            · exact hg'_bd y
        _ = M ^ 3 * ‖x - y‖ := by ring
    calc ‖(f₁ x - f₁ y) (g₁ x (g x)) + f₁ y ((g₁ x - g₁ y) (g x)) + f₁ y (g₁ y (g x - g y))‖
        ≤ ‖(f₁ x - f₁ y) (g₁ x (g x)) + f₁ y ((g₁ x - g₁ y) (g x))‖ +
            ‖f₁ y (g₁ y (g x - g y))‖ := norm_add_le _ _
      _ ≤ ‖(f₁ x - f₁ y) (g₁ x (g x))‖ + ‖f₁ y ((g₁ x - g₁ y) (g x))‖ +
            ‖f₁ y (g₁ y (g x - g y))‖ := by gcongr; exact norm_add_le _ _
      _ ≤ M ^ 3 * ‖x - y‖ + M ^ 3 * ‖x - y‖ + M ^ 3 * ‖x - y‖ := by gcongr
      _ = (3 * M ^ 3) * ‖x - y‖ := by ring
  have hdiff_split : rkOp2 f g x - rkOp2 f g y =
      (f₂ x (g x) (g x) - f₂ y (g y) (g y)) + (f₁ x (g₁ x (g x)) - f₁ y (g₁ y (g y))) := by
    rw [rkOp2_apply, rkOp2_apply]
    change f₂ x (g x) (g x) + f₁ x (g₁ x (g x)) - (f₂ y (g y) (g y) + f₁ y (g₁ y (g y))) = _
    abel
  rw [hdiff_split]
  calc ‖(f₂ x (g x) (g x) - f₂ y (g y) (g y)) + (f₁ x (g₁ x (g x)) - f₁ y (g₁ y (g y)))‖
      ≤ ‖f₂ x (g x) (g x) - f₂ y (g y) (g y)‖ + ‖f₁ x (g₁ x (g x)) - f₁ y (g₁ y (g y))‖ :=
        norm_add_le _ _
    _ ≤ (3 * M ^ 3) * ‖x - y‖ + (3 * M ^ 3) * ‖x - y‖ := add_le_add hterm1 hterm2
    _ = (6 * M ^ 3) * ‖x - y‖ := by ring

/-- First-order Fundamental Theorem of Calculus identity for `f (z u) - f (z 0)` along an ODE
solution `ż(u) = h b(z(u)) + √h P(u) σ(z(u))`. -/
theorem rkIterFtcFirstOrder {p : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {f : EuclideanSpace ℝ (Fin p) → F} (hf : ContDiff ℝ 1 f)
    {b σ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    (hb_cont : Continuous b) (hσ_cont : Continuous σ) {P : ℝ → ℝ} (hP : Continuous P)
    {h : ℝ} {z : ℝ → EuclideanSpace ℝ (Fin p)}
    (hz : ∀ u ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt z (h • b (z u) + Real.sqrt h • (P u • σ (z u))) (Icc 0 1) u)
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    f (z u) - f (z 0) =
      h • (∫ s in (0 : ℝ)..u, fderiv ℝ f (z s) (b (z s))) +
      Real.sqrt h • (∫ s in (0 : ℝ)..u, P s • fderiv ℝ f (z s) (σ (z s))) := by
  have hz_cont : ContinuousOn z (Icc 0 1) := fun t ht ↦ (hz t ht).continuousWithinAt
  have hcomp_deriv : ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun t ↦ f (z t))
        (h • fderiv ℝ f (z s) (b (z s)) + Real.sqrt h • (P s • fderiv ℝ f (z s) (σ (z s))))
        (Icc 0 1) s := by
    intro s hs
    have hf_at : HasFDerivAt f (fderiv ℝ f (z s)) (z s) :=
      (hf.differentiable (by decide) _).hasFDerivAt
    have hcomp := hf_at.comp_hasDerivWithinAt s (hz s hs)
    convert hcomp using 1
    · ext t; rfl
    · rw [map_add, map_smul, map_smul, map_smul]
  have hsub_Icc : Icc (0 : ℝ) u ⊆ Icc 0 1 := Icc_subset_Icc_right hu.2
  have h_integrable_b : IntervalIntegrable (fun s ↦ fderiv ℝ f (z s) (b (z s))) volume 0 u := by
    have hc : ContinuousOn (fun s ↦ fderiv ℝ f (z s) (b (z s))) (Icc 0 u) := by
      have hfd : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by decide)
      exact ((hfd.comp_continuousOn (hz_cont.mono hsub_Icc)).clm_apply
        (hb_cont.comp_continuousOn (hz_cont.mono hsub_Icc)))
    exact hc.intervalIntegrable_of_Icc hu.1
  have h_integrable_σ :
      IntervalIntegrable (fun s ↦ P s • fderiv ℝ f (z s) (σ (z s))) volume 0 u := by
    have hc : ContinuousOn (fun s ↦ P s • fderiv ℝ f (z s) (σ (z s))) (Icc 0 u) := by
      have hfd : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by decide)
      exact hP.continuousOn.smul ((hfd.comp_continuousOn (hz_cont.mono hsub_Icc)).clm_apply
        (hσ_cont.comp_continuousOn (hz_cont.mono hsub_Icc)))
    exact hc.intervalIntegrable_of_Icc hu.1
  have h_integrable_hb :
      IntervalIntegrable (fun s ↦ h • fderiv ℝ f (z s) (b (z s))) volume 0 u :=
    IntervalIntegrable.smul h_integrable_b h
  have h_integrable_hσ :
      IntervalIntegrable (fun s ↦ Real.sqrt h • (P s • fderiv ℝ f (z s) (σ (z s)))) volume 0 u :=
    IntervalIntegrable.smul h_integrable_σ (Real.sqrt h)
  have h_deriv_Icc0u : ∀ s ∈ Icc (0 : ℝ) u,
      HasDerivWithinAt (fun t ↦ f (z t))
        (h • fderiv ℝ f (z s) (b (z s)) + Real.sqrt h • (P s • fderiv ℝ f (z s) (σ (z s))))
        (Icc 0 u) s :=
    fun s hs ↦ (hcomp_deriv s (hsub_Icc hs)).mono hsub_Icc
  have h_cont_0u : ContinuousOn (fun t ↦ f (z t)) (Icc 0 u) :=
    hf.continuous.comp_continuousOn (hz_cont.mono hsub_Icc)
  have hftc : ∫ s in (0 : ℝ)..u,
      (h • fderiv ℝ f (z s) (b (z s)) + Real.sqrt h • (P s • fderiv ℝ f (z s) (σ (z s)))) =
      f (z u) - f (z 0) := by
    refine intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hu.1 h_cont_0u ?_ ?_
    · intro s hs
      have hmem : Icc (0 : ℝ) u ∈ 𝓝[>] s := Icc_mem_nhdsGT_of_mem ⟨hs.1.le, hs.2⟩
      exact ((h_deriv_Icc0u s (Ioo_subset_Icc_self hs)).mono_of_mem_nhdsWithin hmem)
    · exact h_integrable_hb.add h_integrable_hσ
  rw [← hftc, intervalIntegral.integral_add h_integrable_hb h_integrable_hσ,
    intervalIntegral.integral_smul, intervalIntegral.integral_smul]

/-- Uniform $O(h^{3/2})$ expansion of `f (z u)` for `u ∈ [0, 1]` along the parabolic-driven ODE.
-/
theorem rkIterFtcSecondOrder {p : ℕ}
    {b σ f : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)} {M : ℝ} (hM : 0 ≤ M)
    (hb : ContDiff ℝ 1 b) (hb_bd : ∀ x, ‖b x‖ ≤ M) (hb'_bd : ∀ x, ‖fderiv ℝ b x‖ ≤ M)
    (hσ : ContDiff ℝ 2 σ) (hσ_bd : ∀ x, ‖σ x‖ ≤ M) (hσ'_bd : ∀ x, ‖fderiv ℝ σ x‖ ≤ M)
    (hσ''_bd : ∀ x, ‖fderiv ℝ (fderiv ℝ σ) x‖ ≤ M)
    (hf : ContDiff ℝ 3 f) (hf'_bd : ∀ x, ‖fderiv ℝ f x‖ ≤ M)
    (hf''_bd : ∀ x, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ M)
    (hf'''_bd : ∀ x, ‖fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x‖ ≤ M)
    {P : ℝ → ℝ} (hP : Continuous P) {C_P : ℝ} (hP_bd : ∀ u ∈ Icc (0 : ℝ) 1, |P u| ≤ C_P)
    {z₀ : EuclideanSpace ℝ (Fin p)} {h : ℝ} (hh : h ∈ Ioc (0 : ℝ) 1)
    {z : ℝ → EuclideanSpace ℝ (Fin p)} (hz0 : z 0 = z₀)
    (hz : ∀ u ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt z (h • b (z u) + Real.sqrt h • (P u • σ (z u))) (Icc 0 1) u) :
    ∀ u ∈ Icc (0 : ℝ) 1,
      ‖f (z u) - (f z₀ + Real.sqrt h • ((∫ u1 in (0 : ℝ)..u, P u1) • fderiv ℝ f z₀ (σ z₀)) +
        h • (u • fderiv ℝ f z₀ (b z₀) +
          (∫ u1 in (0 : ℝ)..u, (∫ u2 in (0 : ℝ)..u1, P u2) * P u1) • rkOp2 f σ z₀))‖ ≤
        ((2 * M ^ 2 * (M + M * C_P) +
          C_P * (M ^ 2 + M ^ 2) * M +
          C_P ^ 2 * (6 * M ^ 3) * (M + M * C_P))) * h ^ (3 / 2 : ℝ) := by
  intro u hu
  have hdisp := rkSolDisplacementBound hM hb_bd hσ_bd hP_bd hh hz0 hz
  have hz_cont : ContinuousOn z (Icc 0 1) := fun t ht ↦ (hz t ht).continuousWithinAt
  have hCP_nn : 0 ≤ C_P := (abs_nonneg (P 0)).trans (hP_bd 0 ⟨le_rfl, zero_le_one⟩)
  let D : ℝ := M + M * C_P
  have hD_nn : 0 ≤ D := by positivity
  have hsqrt_nonneg : 0 ≤ Real.sqrt h := Real.sqrt_nonneg h
  have h_le_sqrt : h ≤ Real.sqrt h := by
    have hs := Real.sqrt_le_sqrt hh.2
    rw [Real.sqrt_one] at hs
    calc h = Real.sqrt h * Real.sqrt h := (Real.mul_self_sqrt hh.1.le).symm
      _ ≤ 1 * Real.sqrt h := by gcongr
      _ = Real.sqrt h := one_mul _
  have h_pow32 : h * Real.sqrt h = h ^ (3 / 2 : ℝ) := rkMulSqrtEqRpow hh.1
  have h_sqrt_cubed : (Real.sqrt h) ^ 3 = h ^ (3 / 2 : ℝ) := by
    calc (Real.sqrt h) ^ 3 = (Real.sqrt h * Real.sqrt h) * Real.sqrt h := by ring
      _ = h * Real.sqrt h := by rw [Real.mul_self_sqrt hh.1.le]
      _ = h ^ (3 / 2 : ℝ) := h_pow32
  have h_hsq_le : h ^ 2 ≤ h ^ (3 / 2 : ℝ) := by
    rw [← h_pow32, sq]
    exact mul_le_mul_of_nonneg_left h_le_sqrt hh.1.le
  have hftc1 := rkIterFtcFirstOrder (hf.of_le (by decide)) hb.continuous hσ.continuous hP hz hu
  rw [hz0] at hftc1
  let g : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p) := fun y ↦ fderiv ℝ f y (σ y)
  have hg_cd : ContDiff ℝ 2 g := (hf.fderiv_right (m := 2) (by decide)).clm_apply hσ
  have hfd_f_diff : Differentiable ℝ (fderiv ℝ f) :=
    ((hf.fderiv_right (m := 1) (by decide)).differentiable (by decide))
  have hσ_diff : Differentiable ℝ σ := hσ.differentiable (by decide)
  have hg_deriv_eq : ∀ y, fderiv ℝ g y =
      (fderiv ℝ f y).comp (fderiv ℝ σ y) + (fderiv ℝ (fderiv ℝ f) y).flip (σ y) := by
    intro y
    exact ((hfd_f_diff y).hasFDerivAt.clm_apply (hσ_diff y).hasFDerivAt).fderiv
  have hg_b_bd : ∀ y, ‖fderiv ℝ g y (b y)‖ ≤ (M ^ 2 + M ^ 2) * M := by
    intro y
    rw [hg_deriv_eq y, add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply]
    refine (norm_add_le _ _).trans ?_
    have h1 : ‖fderiv ℝ f y (fderiv ℝ σ y (b y))‖ ≤ M ^ 2 * M := by
      calc ‖fderiv ℝ f y (fderiv ℝ σ y (b y))‖
          ≤ ‖fderiv ℝ f y‖ * ‖fderiv ℝ σ y (b y)‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ ‖fderiv ℝ f y‖ * (‖fderiv ℝ σ y‖ * ‖b y‖) := by
            gcongr; exact ContinuousLinearMap.le_opNorm _ _
        _ ≤ M * (M * M) := by
            gcongr
            · exact hf'_bd y
            · exact hσ'_bd y
            · exact hb_bd y
        _ = M ^ 2 * M := by ring
    have h2 : ‖fderiv ℝ (fderiv ℝ f) y (b y) (σ y)‖ ≤ M ^ 2 * M := by
      calc ‖fderiv ℝ (fderiv ℝ f) y (b y) (σ y)‖
          ≤ ‖fderiv ℝ (fderiv ℝ f) y (b y)‖ * ‖σ y‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (‖fderiv ℝ (fderiv ℝ f) y‖ * ‖b y‖) * ‖σ y‖ := by
            gcongr; exact ContinuousLinearMap.le_opNorm _ _
        _ ≤ (M * M) * M := by
            gcongr
            · exact hf''_bd y
            · exact hb_bd y
            · exact hσ_bd y
        _ = M ^ 2 * M := by ring
    linarith
  have hg_σ_eq : ∀ y, fderiv ℝ g y (σ y) = rkOp2 f σ y := by
    intro y
    rw [hg_deriv_eq y, add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply, rkOp2_apply]
    abel
  have hsub_Icc : Icc (0 : ℝ) u ⊆ Icc 0 1 := Icc_subset_Icc_right hu.2
  have hftc_g : ∀ s ∈ Icc (0 : ℝ) u,
      g (z s) - g z₀ =
        h • (∫ r in (0 : ℝ)..s, fderiv ℝ g (z r) (b (z r))) +
        Real.sqrt h • (∫ r in (0 : ℝ)..s, P r • rkOp2 f σ (z r)) := by
    intro s hs
    have h1 := rkIterFtcFirstOrder (hg_cd.of_le (by decide)) hb.continuous hσ.continuous hP hz
      (hsub_Icc hs)
    rw [hz0] at h1
    simpa only [hg_σ_eq] using h1
  let fb : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p) := fun y ↦ fderiv ℝ f y (b y)
  have hfb_lip : ∀ x y, ‖fb x - fb y‖ ≤ (2 * M ^ 2) * ‖x - y‖ := by
    intro x y
    have hsplit : fb x - fb y =
        (fderiv ℝ f x - fderiv ℝ f y) (b x) + fderiv ℝ f y (b x - b y) := by
      simp only [fb, sub_apply, map_sub]
      abel
    rw [hsplit]
    have h1 : ‖(fderiv ℝ f x - fderiv ℝ f y) (b x)‖ ≤ M ^ 2 * ‖x - y‖ := by
      have hmv := convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun w _ ↦ hfd_f_diff w)
        (fun w _ ↦ hf''_bd w) (mem_univ y) (mem_univ x)
      calc ‖(fderiv ℝ f x - fderiv ℝ f y) (b x)‖
          ≤ ‖fderiv ℝ f x - fderiv ℝ f y‖ * ‖b x‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (M * ‖x - y‖) * M := by gcongr; exact hb_bd x
        _ = M ^ 2 * ‖x - y‖ := by ring
    have h2 : ‖fderiv ℝ f y (b x - b y)‖ ≤ M ^ 2 * ‖x - y‖ := by
      have hmv := convex_univ.norm_image_sub_le_of_norm_fderiv_le
        (fun w _ ↦ hb.differentiable (by decide) w) (fun w _ ↦ hb'_bd w) (mem_univ y) (mem_univ x)
      calc ‖fderiv ℝ f y (b x - b y)‖
          ≤ ‖fderiv ℝ f y‖ * ‖b x - b y‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ M * (M * ‖x - y‖) := by gcongr; exact hf'_bd y
        _ = M ^ 2 * ‖x - y‖ := by ring
    calc ‖(fderiv ℝ f x - fderiv ℝ f y) (b x) + fderiv ℝ f y (b x - b y)‖
        ≤ ‖(fderiv ℝ f x - fderiv ℝ f y) (b x)‖ + ‖fderiv ℝ f y (b x - b y)‖ := norm_add_le _ _
      _ ≤ M ^ 2 * ‖x - y‖ + M ^ 2 * ‖x - y‖ := add_le_add h1 h2
      _ = (2 * M ^ 2) * ‖x - y‖ := by ring
  have hb_int_err :
      ‖h • (∫ s in (0 : ℝ)..u, fb (z s)) - h • (u • fb z₀)‖ ≤
        (2 * M ^ 2 * D) * h ^ (3 / 2 : ℝ) := by
    have h_u_smul : u • fb z₀ = ∫ _ in (0 : ℝ)..u, fb z₀ := by
      rw [intervalIntegral.integral_const, sub_zero]
    rw [h_u_smul, ← smul_sub]
    have hc1 : ContinuousOn (fun s ↦ fb (z s)) (Icc 0 u) :=
      ((hf.continuous_fderiv (by decide)).comp_continuousOn (hz_cont.mono hsub_Icc)).clm_apply
        (hb.continuous.comp_continuousOn (hz_cont.mono hsub_Icc))
    rw [← intervalIntegral.integral_sub (hc1.intervalIntegrable_of_Icc hu.1)
      (continuousOn_const.intervalIntegrable_of_Icc hu.1)]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hh.1.le]
    have hint := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := u)
      (C := (2 * M ^ 2) * (D * Real.sqrt h)) fun s hs ↦ by
        rw [Set.uIoc_of_le hu.1] at hs
        have hsIcc : s ∈ Icc (0 : ℝ) 1 := hsub_Icc ⟨hs.1.le, hs.2⟩
        exact (hfb_lip (z s) z₀).trans (by gcongr; exact hdisp s hsIcc)
    have h_abs_u : |u - 0| = u := by rw [sub_zero, abs_of_nonneg hu.1]
    rw [h_abs_u] at hint
    have h_nn1 : 0 ≤ 2 * M ^ 2 * (D * Real.sqrt h) := by positivity
    calc h * ‖∫ s in (0 : ℝ)..u, fb (z s) - fb z₀‖
        ≤ h * ((2 * M ^ 2) * (D * Real.sqrt h) * u) :=
          mul_le_mul_of_nonneg_left hint hh.1.le
      _ ≤ h * ((2 * M ^ 2) * (D * Real.sqrt h) * 1) := by
          gcongr
          · exact hh.1.le
          · exact hu.2
      _ = (2 * M ^ 2 * D) * (h * Real.sqrt h) := by ring
      _ = (2 * M ^ 2 * D) * h ^ (3 / 2 : ℝ) := by rw [h_pow32]
  let Rσ : ℝ → EuclideanSpace ℝ (Fin p) := fun s ↦
    g (z s) - g z₀ - Real.sqrt h • ((∫ r in (0 : ℝ)..s, P r) • rkOp2 f σ z₀)
  have hRσ_bd : ∀ s ∈ Icc (0 : ℝ) u,
      ‖Rσ s‖ ≤ (M ^ 2 + M ^ 2) * M * h + C_P * (6 * M ^ 3) * D * h := by
    intro s hs
    have hsIcc : s ∈ Icc (0 : ℝ) 1 := hsub_Icc hs
    have hsplit : Rσ s =
        h • (∫ r in (0 : ℝ)..s, fderiv ℝ g (z r) (b (z r))) +
        Real.sqrt h • (∫ r in (0 : ℝ)..s, P r • (rkOp2 f σ (z r) - rkOp2 f σ z₀)) := by
      have hconst : (∫ r in (0 : ℝ)..s, P r) • rkOp2 f σ z₀ =
          ∫ r in (0 : ℝ)..s, P r • rkOp2 f σ z₀ := by
        rw [← intervalIntegral.integral_smul_const]
      have h_int1 : IntervalIntegrable (fun r ↦ P r • rkOp2 f σ (z r)) volume 0 s := by
        have hc : ContinuousOn (fun r ↦ P r • rkOp2 f σ (z r)) (Icc 0 s) := by
          refine hP.continuousOn.smul ?_
          have h_op2_cont : Continuous (rkOp2 f σ) := by
            have hfd1 : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by decide)
            have hfd2 : Continuous (fderiv ℝ (fderiv ℝ f)) :=
              (hf.fderiv_right (m := 2) (by decide)).continuous_fderiv (by decide)
            have hσ1 : Continuous (fderiv ℝ σ) := hσ.continuous_fderiv (by decide)
            have heq : rkOp2 f σ = fun x ↦
                fderiv ℝ (fderiv ℝ f) x (σ x) (σ x) + fderiv ℝ f x (fderiv ℝ σ x (σ x)) := by
              funext x; exact rkOp2_apply f σ x
            rw [heq]
            exact ((hfd2.clm_apply hσ.continuous).clm_apply hσ.continuous).add
              (hfd1.clm_apply (hσ1.clm_apply hσ.continuous))
          exact h_op2_cont.comp_continuousOn (hz_cont.mono (Icc_subset_Icc_right hsIcc.2))
        exact hc.intervalIntegrable_of_Icc hs.1
      have h_int2 : IntervalIntegrable (fun r ↦ P r • rkOp2 f σ z₀) volume 0 s :=
        (hP.continuousOn.smul continuousOn_const).intervalIntegrable_of_Icc hs.1
      dsimp only [Rσ]
      rw [hftc_g s hs, hconst, add_sub_assoc, ← smul_sub,
        ← intervalIntegral.integral_sub h_int1 h_int2]
      congr 2
      refine intervalIntegral.integral_congr fun r _ ↦ ?_
      simp [smul_sub]
    rw [hsplit]
    have h1 : ‖h • (∫ r in (0 : ℝ)..s, fderiv ℝ g (z r) (b (z r)))‖ ≤
        (M ^ 2 + M ^ 2) * M * h := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hh.1.le]
      have hi := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := s)
        (C := (M ^ 2 + M ^ 2) * M) fun r _ ↦ hg_b_bd (z r)
      rw [sub_zero, abs_of_nonneg hs.1] at hi
      have h_nn2 : 0 ≤ (M ^ 2 + M ^ 2) * M := by positivity
      calc h * ‖∫ r in (0 : ℝ)..s, fderiv ℝ g (z r) (b (z r))‖
          ≤ h * ((M ^ 2 + M ^ 2) * M * s) := mul_le_mul_of_nonneg_left hi hh.1.le
        _ ≤ h * ((M ^ 2 + M ^ 2) * M * 1) := by
            gcongr
            · exact hh.1.le
            · exact hsIcc.2
        _ = (M ^ 2 + M ^ 2) * M * h := by ring
    have h2 : ‖Real.sqrt h • (∫ r in (0 : ℝ)..s, P r • (rkOp2 f σ (z r) - rkOp2 f σ z₀))‖ ≤
        C_P * (6 * M ^ 3) * D * h := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hsqrt_nonneg]
      have hi := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := s)
        (C := C_P * (6 * M ^ 3 * (D * Real.sqrt h)))
        (f := fun r ↦ P r • (rkOp2 f σ (z r) - rkOp2 f σ z₀)) fun r hr ↦ by
          rw [Set.uIoc_of_le hs.1] at hr
          have hrIcc : r ∈ Icc (0 : ℝ) 1 := (Icc_subset_Icc_right hsIcc.2) ⟨hr.1.le, hr.2⟩
          rw [norm_smul, Real.norm_eq_abs]
          have hPr : |P r| ≤ C_P := hP_bd r hrIcc
          have hop_lip := rkOp2_sub_norm_le hM hf hf'_bd hf''_bd hf'''_bd hσ hσ_bd hσ'_bd hσ''_bd
            (z r) z₀
          have hop_bd : ‖rkOp2 f σ (z r) - rkOp2 f σ z₀‖ ≤ 6 * M ^ 3 * (D * Real.sqrt h) :=
            hop_lip.trans (mul_le_mul_of_nonneg_left (hdisp r hrIcc) (by positivity))
          exact mul_le_mul hPr hop_bd (norm_nonneg _) hCP_nn
      rw [sub_zero, abs_of_nonneg hs.1] at hi
      have h_nn3 : 0 ≤ C_P * (6 * M ^ 3 * (D * Real.sqrt h)) := by positivity
      calc Real.sqrt h * ‖∫ r in (0 : ℝ)..s, P r • (rkOp2 f σ (z r) - rkOp2 f σ z₀)‖
          ≤ Real.sqrt h * (C_P * (6 * M ^ 3 * (D * Real.sqrt h)) * s) :=
            mul_le_mul_of_nonneg_left hi hsqrt_nonneg
        _ ≤ Real.sqrt h * (C_P * (6 * M ^ 3 * (D * Real.sqrt h)) * 1) := by
            gcongr; exact hsIcc.2
        _ = C_P * (6 * M ^ 3) * D * (Real.sqrt h * Real.sqrt h) := by ring
        _ = C_P * (6 * M ^ 3) * D * h := by rw [Real.mul_self_sqrt hh.1.le]
    exact (norm_add_le _ _).trans (add_le_add h1 h2)
  have h_sig_err :
      ‖Real.sqrt h • (∫ s in (0 : ℝ)..u, P s • g (z s)) -
        (Real.sqrt h • ((∫ u1 in (0 : ℝ)..u, P u1) • g z₀) +
         h • ((∫ u1 in (0 : ℝ)..u, (∫ u2 in (0 : ℝ)..u1, P u2) * P u1) • rkOp2 f σ z₀))‖ ≤
        (C_P * ((M ^ 2 + M ^ 2) * M + C_P * (6 * M ^ 3) * D)) * h ^ (3 / 2 : ℝ) := by
    have h_int_const : (∫ u1 in (0 : ℝ)..u, P u1) • g z₀ =
        ∫ s in (0 : ℝ)..u, P s • g z₀ := (intervalIntegral.integral_smul_const _ _).symm
    have h_int_op2 :
        Real.sqrt h • (∫ s in (0 : ℝ)..u,
            P s • (Real.sqrt h • ((∫ r in (0 : ℝ)..s, P r) • rkOp2 f σ z₀))) =
          h • ((∫ u1 in (0 : ℝ)..u, (∫ u2 in (0 : ℝ)..u1, P u2) * P u1) • rkOp2 f σ z₀) := by
      have hinner_eq : ∀ s : ℝ,
          P s • (Real.sqrt h • ((∫ r in (0 : ℝ)..s, P r) • rkOp2 f σ z₀)) =
            Real.sqrt h • (((∫ r in (0 : ℝ)..s, P r) * P s) • rkOp2 f σ z₀) := by
        intro s
        rw [smul_smul, smul_smul, smul_smul]
        congr 1
        ring
      have h_int_eq : (∫ s in (0 : ℝ)..u,
          P s • (Real.sqrt h • ((∫ r in (0 : ℝ)..s, P r) • rkOp2 f σ z₀))) =
          ∫ s in (0 : ℝ)..u, Real.sqrt h • (((∫ r in (0 : ℝ)..s, P r) * P s) • rkOp2 f σ z₀) :=
        intervalIntegral.integral_congr fun s _ ↦ hinner_eq s
      rw [h_int_eq, intervalIntegral.integral_smul, smul_smul,
        Real.mul_self_sqrt hh.1.le, ← intervalIntegral.integral_smul_const]
    have h_int1 : IntervalIntegrable (fun s ↦ P s • g (z s)) volume 0 u := by
      have hc : ContinuousOn (fun s ↦ P s • g (z s)) (Icc 0 u) :=
        hP.continuousOn.smul (hg_cd.continuous.comp_continuousOn (hz_cont.mono hsub_Icc))
      exact hc.intervalIntegrable_of_Icc hu.1
    have h_int2 : IntervalIntegrable (fun s ↦ P s • g z₀) volume 0 u :=
      (hP.continuousOn.smul continuousOn_const).intervalIntegrable_of_Icc hu.1
    have h_int3 : IntervalIntegrable
        (fun s ↦ P s • (Real.sqrt h • ((∫ r in (0 : ℝ)..s, P r) • rkOp2 f σ z₀))) volume 0 u := by
      have hF_cont : Continuous fun s : ℝ ↦ ∫ r in (0 : ℝ)..s, P r :=
        continuous_iff_continuousAt.mpr fun s ↦
          (intervalIntegral.integral_hasDerivAt_right (hP.intervalIntegrable 0 s)
            (hP.stronglyMeasurableAtFilter _ _) hP.continuousAt).continuousAt
      have hc : Continuous fun s : ℝ ↦
          P s • (Real.sqrt h • ((∫ r in (0 : ℝ)..s, P r) • rkOp2 f σ z₀)) := by
        refine hP.smul ?_
        exact Continuous.smul (f := fun _ ↦ Real.sqrt h) continuous_const
          (hF_cont.smul continuous_const)
      exact hc.intervalIntegrable 0 u
    have h_diff_int :
        Real.sqrt h • (∫ s in (0 : ℝ)..u, P s • g (z s)) -
          (Real.sqrt h • ((∫ u1 in (0 : ℝ)..u, P u1) • g z₀) +
           h • ((∫ u1 in (0 : ℝ)..u, (∫ u2 in (0 : ℝ)..u1, P u2) * P u1) • rkOp2 f σ z₀)) =
          Real.sqrt h • (∫ s in (0 : ℝ)..u, P s • Rσ s) := by
      rw [h_int_const, ← h_int_op2, sub_add_eq_sub_sub, ← smul_sub, ← smul_sub,
        ← intervalIntegral.integral_sub h_int1 h_int2,
        ← intervalIntegral.integral_sub (h_int1.sub h_int2) h_int3]
      congr 1
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      change P s • g (z s) - P s • g z₀ -
          P s • (Real.sqrt h • ((∫ r in (0 : ℝ)..s, P r) • rkOp2 f σ z₀)) =
        P s • (g (z s) - g z₀ - Real.sqrt h • ((∫ r in (0 : ℝ)..s, P r) • rkOp2 f σ z₀))
      rw [smul_sub, smul_sub]
    rw [h_diff_int, norm_smul, Real.norm_eq_abs, abs_of_nonneg hsqrt_nonneg]
    have hi := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := u)
      (C := C_P * ((M ^ 2 + M ^ 2) * M * h + C_P * (6 * M ^ 3) * D * h))
      (f := fun s ↦ P s • Rσ s) fun s hs ↦ by
        rw [Set.uIoc_of_le hu.1] at hs
        have hs_u : s ∈ Icc (0 : ℝ) u := ⟨hs.1.le, hs.2⟩
        have hsIcc : s ∈ Icc (0 : ℝ) 1 := hsub_Icc hs_u
        rw [norm_smul, Real.norm_eq_abs]
        have hPr : |P s| ≤ C_P := hP_bd s hsIcc
        have hRs := hRσ_bd s hs_u
        exact mul_le_mul hPr hRs (norm_nonneg _) hCP_nn
    rw [sub_zero, abs_of_nonneg hu.1] at hi
    have hcoeff_nn : 0 ≤ C_P * ((M ^ 2 + M ^ 2) * M * h + C_P * (6 * M ^ 3) * D * h) := by
      have hh0 : 0 ≤ h := hh.1.le
      positivity
    calc Real.sqrt h * ‖∫ s in (0 : ℝ)..u, P s • Rσ s‖
        ≤ Real.sqrt h * (C_P * ((M ^ 2 + M ^ 2) * M * h + C_P * (6 * M ^ 3) * D * h) * u) :=
          mul_le_mul_of_nonneg_left hi hsqrt_nonneg
      _ ≤ Real.sqrt h * (C_P * ((M ^ 2 + M ^ 2) * M * h + C_P * (6 * M ^ 3) * D * h) * 1) := by
          gcongr
          exact hu.2
      _ = (C_P * ((M ^ 2 + M ^ 2) * M + C_P * (6 * M ^ 3) * D)) * (h * Real.sqrt h) := by ring
      _ = (C_P * ((M ^ 2 + M ^ 2) * M + C_P * (6 * M ^ 3) * D)) * h ^ (3 / 2 : ℝ) := by
          rw [h_pow32]
  have htotal :
      f (z u) - (f z₀ + Real.sqrt h • ((∫ u1 in (0 : ℝ)..u, P u1) • fderiv ℝ f z₀ (σ z₀)) +
        h • (u • fderiv ℝ f z₀ (b z₀) +
          (∫ u1 in (0 : ℝ)..u, (∫ u2 in (0 : ℝ)..u1, P u2) * P u1) • rkOp2 f σ z₀)) =
        (h • (∫ s in (0 : ℝ)..u, fb (z s)) - h • (u • fb z₀)) +
        (Real.sqrt h • (∫ s in (0 : ℝ)..u, P s • g (z s)) -
          (Real.sqrt h • ((∫ u1 in (0 : ℝ)..u, P u1) • g z₀) +
           h • ((∫ u1 in (0 : ℝ)..u, (∫ u2 in (0 : ℝ)..u1, P u2) * P u1) • rkOp2 f σ z₀))) := by
    have hsub : f (z u) - f z₀ =
        h • (∫ s in (0 : ℝ)..u, fb (z s)) + Real.sqrt h • (∫ s in (0 : ℝ)..u, P s • g (z s)) :=
      hftc1
    have hsplit2 : f (z u) =
        f z₀ + (h • (∫ s in (0 : ℝ)..u, fb (z s)) +
          Real.sqrt h • (∫ s in (0 : ℝ)..u, P s • g (z s))) := by
      rw [← hsub]; abel
    rw [hsplit2, smul_add]
    change _ = _
    simp only [fb, g]
    abel
  rw [htotal]
  refine (norm_add_le _ _).trans ?_
  calc ‖h • (∫ s in (0 : ℝ)..u, fb (z s)) - h • (u • fb z₀)‖ +
      ‖Real.sqrt h • (∫ s in (0 : ℝ)..u, P s • g (z s)) -
        (Real.sqrt h • ((∫ u1 in (0 : ℝ)..u, P u1) • g z₀) +
         h • ((∫ u1 in (0 : ℝ)..u, (∫ u2 in (0 : ℝ)..u1, P u2) * P u1) • rkOp2 f σ z₀))‖
      ≤ (2 * M ^ 2 * D) * h ^ (3 / 2 : ℝ) +
        (C_P * ((M ^ 2 + M ^ 2) * M + C_P * (6 * M ^ 3) * D)) * h ^ (3 / 2 : ℝ) :=
        add_le_add hb_int_err h_sig_err
    _ = ((2 * M ^ 2 * (M + M * C_P) +
          C_P * (M ^ 2 + M ^ 2) * M +
          C_P ^ 2 * (6 * M ^ 3) * (M + M * C_P))) * h ^ (3 / 2 : ℝ) := by
        dsimp only [D]
        ring

/-- $O(h^2)$ expansion of `h • ∫₀¹ b(z(u)) du` along the parabolic-driven ODE. -/
theorem rkDriftIntegralExp {p : ℕ}
    {b σ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)} {M : ℝ} (hM : 0 ≤ M)
    (hb : ContDiff ℝ 2 b) (hb_bd : ∀ x, ‖b x‖ ≤ M) (hb'_bd : ∀ x, ‖fderiv ℝ b x‖ ≤ M)
    (hb''_bd : ∀ x, ‖fderiv ℝ (fderiv ℝ b) x‖ ≤ M)
    (hσ : ContDiff ℝ 2 σ) (hσ_bd : ∀ x, ‖σ x‖ ≤ M) (hσ'_bd : ∀ x, ‖fderiv ℝ σ x‖ ≤ M)
    {P : ℝ → ℝ} (hP : Continuous P) {C_P : ℝ} (hP_bd : ∀ u ∈ Icc (0 : ℝ) 1, |P u| ≤ C_P)
    {z₀ : EuclideanSpace ℝ (Fin p)} {h : ℝ} (hh : h ∈ Ioc (0 : ℝ) 1)
    {z : ℝ → EuclideanSpace ℝ (Fin p)} (hz0 : z 0 = z₀)
    (hz : ∀ u ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt z (h • b (z u) + Real.sqrt h • (P u • σ (z u))) (Icc 0 1) u) :
    ‖h • (∫ u in (0 : ℝ)..1, b (z u)) -
        (h • b z₀ + (h * Real.sqrt h * rkI3 P) • (fderiv ℝ b z₀ (σ z₀)))‖ ≤
      (M ^ 2 + 2 * M ^ 2 * C_P * (M + M * C_P)) * h ^ 2 := by
  have hh0 : 0 ≤ h := hh.1.le
  have hsqrt0 : 0 ≤ Real.sqrt h := Real.sqrt_nonneg h
  have hCP_nn : 0 ≤ C_P := (abs_nonneg (P 0)).trans (hP_bd 0 ⟨le_rfl, zero_le_one⟩)
  have hz_cont : ContinuousOn z (Icc 0 1) := fun t ht ↦ (hz t ht).continuousWithinAt
  have hdisp := rkSolDisplacementBound hM hb_bd hσ_bd hP_bd hh hz0 hz
  let D : ℝ := M + M * C_P
  let gb : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p) := fun y ↦ fderiv ℝ b y (σ y)
  have hgb_lip : ∀ x y, ‖gb x - gb y‖ ≤ (2 * M ^ 2) * ‖x - y‖ := by
    intro x y
    have hfb_diff : Differentiable ℝ (fderiv ℝ b) :=
      (hb.fderiv_right (m := 1) (by decide)).differentiable (by decide)
    have hσ_diff : Differentiable ℝ σ := hσ.differentiable (by decide)
    have hsplit : gb x - gb y =
        (fderiv ℝ b x - fderiv ℝ b y) (σ x) + fderiv ℝ b y (σ x - σ y) := by
      simp only [gb, sub_apply, map_sub]; abel
    rw [hsplit]
    have h1 : ‖(fderiv ℝ b x - fderiv ℝ b y) (σ x)‖ ≤ M ^ 2 * ‖x - y‖ := by
      have hmv := convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun w _ ↦ hfb_diff w)
        (fun w _ ↦ hb''_bd w) (mem_univ y) (mem_univ x)
      calc ‖(fderiv ℝ b x - fderiv ℝ b y) (σ x)‖
          ≤ ‖fderiv ℝ b x - fderiv ℝ b y‖ * ‖σ x‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (M * ‖x - y‖) * M := by gcongr; exact hσ_bd x
        _ = M ^ 2 * ‖x - y‖ := by ring
    have h2 : ‖fderiv ℝ b y (σ x - σ y)‖ ≤ M ^ 2 * ‖x - y‖ := by
      have hmv := convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun w _ ↦ hσ_diff w)
        (fun w _ ↦ hσ'_bd w) (mem_univ y) (mem_univ x)
      calc ‖fderiv ℝ b y (σ x - σ y)‖
          ≤ ‖fderiv ℝ b y‖ * ‖σ x - σ y‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ M * (M * ‖x - y‖) := by gcongr; exact hb'_bd y
        _ = M ^ 2 * ‖x - y‖ := by ring
    calc ‖(fderiv ℝ b x - fderiv ℝ b y) (σ x) + fderiv ℝ b y (σ x - σ y)‖
        ≤ ‖(fderiv ℝ b x - fderiv ℝ b y) (σ x)‖ + ‖fderiv ℝ b y (σ x - σ y)‖ := norm_add_le _ _
      _ ≤ M ^ 2 * ‖x - y‖ + M ^ 2 * ‖x - y‖ := add_le_add h1 h2
      _ = (2 * M ^ 2) * ‖x - y‖ := by ring
  have hb_u_err : ∀ u ∈ Icc (0 : ℝ) 1,
      ‖b (z u) - b z₀ - Real.sqrt h • ((∫ u1 in (0 : ℝ)..u, P u1) • gb z₀)‖ ≤
        (M ^ 2 + 2 * M ^ 2 * C_P * D) * h := by
    intro u hu
    have hsub_Icc : Icc (0 : ℝ) u ⊆ Icc 0 1 := Icc_subset_Icc_right hu.2
    have hftc_b := rkIterFtcFirstOrder (hb.of_le (by decide)) hb.continuous hσ.continuous hP hz hu
    rw [hz0] at hftc_b
    have hconst : (∫ u1 in (0 : ℝ)..u, P u1) • gb z₀ =
        ∫ s in (0 : ℝ)..u, P s • gb z₀ := (intervalIntegral.integral_smul_const _ _).symm
    have h_int1 : IntervalIntegrable (fun s ↦ P s • gb (z s)) volume 0 u := by
      have hc : ContinuousOn (fun s ↦ P s • gb (z s)) (Icc 0 u) :=
        hP.continuousOn.smul (((hb.continuous_fderiv (by decide)).comp_continuousOn
          (hz_cont.mono hsub_Icc)).clm_apply (hσ.continuous.comp_continuousOn
            (hz_cont.mono hsub_Icc)))
      exact hc.intervalIntegrable_of_Icc hu.1
    have h_int2 : IntervalIntegrable (fun s ↦ P s • gb z₀) volume 0 u :=
      (hP.continuousOn.smul continuousOn_const).intervalIntegrable_of_Icc hu.1
    have hsplit : b (z u) - b z₀ - Real.sqrt h • ((∫ u1 in (0 : ℝ)..u, P u1) • gb z₀) =
        h • (∫ s in (0 : ℝ)..u, fderiv ℝ b (z s) (b (z s))) +
        Real.sqrt h • (∫ s in (0 : ℝ)..u, P s • (gb (z s) - gb z₀)) := by
      rw [hftc_b, hconst, add_sub_assoc, ← smul_sub, ← intervalIntegral.integral_sub h_int1 h_int2]
      congr 2
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      simp [gb, smul_sub]
    rw [hsplit]
    have h1 : ‖h • (∫ s in (0 : ℝ)..u, fderiv ℝ b (z s) (b (z s)))‖ ≤ M ^ 2 * h := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hh0]
      have hi := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := u)
        (C := M ^ 2) fun s _ ↦ by
          calc ‖fderiv ℝ b (z s) (b (z s))‖
              ≤ ‖fderiv ℝ b (z s)‖ * ‖b (z s)‖ := ContinuousLinearMap.le_opNorm _ _
            _ ≤ M * M := mul_le_mul (hb'_bd _) (hb_bd _) (norm_nonneg _) hM
            _ = M ^ 2 := (sq M).symm
      rw [sub_zero, abs_of_nonneg hu.1] at hi
      calc h * ‖∫ s in (0 : ℝ)..u, fderiv ℝ b (z s) (b (z s))‖
          ≤ h * (M ^ 2 * u) := mul_le_mul_of_nonneg_left hi hh0
        _ ≤ h * (M ^ 2 * 1) := by gcongr; exact hu.2
        _ = M ^ 2 * h := by ring
    have h2 : ‖Real.sqrt h • (∫ s in (0 : ℝ)..u, P s • (gb (z s) - gb z₀))‖ ≤
        (2 * M ^ 2 * C_P * D) * h := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hsqrt0]
      have hi := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := u)
        (C := C_P * (2 * M ^ 2 * (D * Real.sqrt h)))
        (f := fun s ↦ P s • (gb (z s) - gb z₀)) fun s hs ↦ by
          rw [Set.uIoc_of_le hu.1] at hs
          have hsIcc : s ∈ Icc (0 : ℝ) 1 := hsub_Icc ⟨hs.1.le, hs.2⟩
          rw [norm_smul, Real.norm_eq_abs]
          have hgb := (hgb_lip (z s) z₀).trans
            (mul_le_mul_of_nonneg_left (hdisp s hsIcc) (by positivity))
          exact mul_le_mul (hP_bd s hsIcc) hgb (norm_nonneg _) hCP_nn
      rw [sub_zero, abs_of_nonneg hu.1] at hi
      have hnn : 0 ≤ C_P * (2 * M ^ 2 * (D * Real.sqrt h)) := by positivity
      calc Real.sqrt h * ‖∫ s in (0 : ℝ)..u, P s • (gb (z s) - gb z₀)‖
          ≤ Real.sqrt h * (C_P * (2 * M ^ 2 * (D * Real.sqrt h)) * u) :=
            mul_le_mul_of_nonneg_left hi hsqrt0
        _ ≤ Real.sqrt h * (C_P * (2 * M ^ 2 * (D * Real.sqrt h)) * 1) := by
            gcongr; exact hu.2
        _ = (2 * M ^ 2 * C_P * D) * (Real.sqrt h * Real.sqrt h) := by ring
        _ = (2 * M ^ 2 * C_P * D) * h := by rw [Real.mul_self_sqrt hh0]
    exact ((norm_add_le _ _).trans (add_le_add h1 h2)).trans_eq (by ring)
  have h_int_b : IntervalIntegrable (fun u ↦ b (z u)) volume 0 1 :=
    (hb.continuous.comp_continuousOn hz_cont).intervalIntegrable_of_Icc zero_le_one
  have h_int_b0 : IntervalIntegrable (fun _ : ℝ ↦ b z₀) volume 0 1 := intervalIntegrable_const
  have h_int_gb : IntervalIntegrable
      (fun u ↦ Real.sqrt h • ((∫ u1 in (0 : ℝ)..u, P u1) • gb z₀)) volume 0 1 := by
    have hF_cont : Continuous fun u : ℝ ↦ ∫ u1 in (0 : ℝ)..u, P u1 :=
      continuous_iff_continuousAt.mpr fun u ↦
        (intervalIntegral.integral_hasDerivAt_right (hP.intervalIntegrable 0 u)
          (hP.stronglyMeasurableAtFilter _ _) hP.continuousAt).continuousAt
    exact (Continuous.smul (f := fun _ ↦ Real.sqrt h) continuous_const
      (hF_cont.smul continuous_const)).intervalIntegrable 0 1
  have h_int_b0_eq : ∫ _ in (0 : ℝ)..(1 : ℝ), b z₀ = b z₀ := by simp
  have h_int_gb_eq :
      ∫ u in (0 : ℝ)..1, Real.sqrt h • ((∫ u1 in (0 : ℝ)..u, P u1) • gb z₀) =
        (Real.sqrt h * rkI3 P) • gb z₀ := by
    rw [intervalIntegral.integral_smul]
    have hc : ∫ u in (0 : ℝ)..1, (∫ u1 in (0 : ℝ)..u, P u1) • gb z₀ =
        (∫ u in (0 : ℝ)..1, ∫ u1 in (0 : ℝ)..u, P u1) • gb z₀ :=
      intervalIntegral.integral_smul_const _ _
    rw [hc, smul_smul, ← rkI3_def P]
  have h_diff_eq :
      h • (∫ u in (0 : ℝ)..1, b (z u)) - (h • b z₀ + (h * Real.sqrt h * rkI3 P) • gb z₀) =
        h • ∫ u in (0 : ℝ)..1,
          (b (z u) - b z₀ - Real.sqrt h • ((∫ u1 in (0 : ℝ)..u, P u1) • gb z₀)) := by
    have h_sub1 : ∫ u in (0 : ℝ)..1,
          (b (z u) - b z₀ - Real.sqrt h • ((∫ u1 in (0 : ℝ)..u, P u1) • gb z₀)) =
        (∫ u in (0 : ℝ)..1, b (z u)) - b z₀ - (Real.sqrt h * rkI3 P) • gb z₀ := by
      rw [intervalIntegral.integral_sub (h_int_b.sub h_int_b0) h_int_gb,
        intervalIntegral.integral_sub h_int_b h_int_b0, h_int_b0_eq, h_int_gb_eq]
    rw [h_sub1, smul_sub, smul_sub, smul_smul, mul_assoc h (Real.sqrt h) (rkI3 P)]
    abel
  rw [show fderiv ℝ b z₀ (σ z₀) = gb z₀ from rfl, h_diff_eq, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg hh0]
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (C := (M ^ 2 + 2 * M ^ 2 * C_P * D) * h)
    (f := fun u ↦ b (z u) - b z₀ - Real.sqrt h • ((∫ u1 in (0 : ℝ)..u, P u1) • gb z₀))
    fun u hu ↦ by
      rw [Set.uIoc_of_le zero_le_one] at hu
      exact hb_u_err u ⟨hu.1.le, hu.2⟩
  rw [sub_zero, abs_one, mul_one] at hi
  calc h * ‖∫ u in (0 : ℝ)..1,
          (b (z u) - b z₀ - Real.sqrt h • ((∫ u1 in (0 : ℝ)..u, P u1) • gb z₀))‖
      ≤ h * ((M ^ 2 + 2 * M ^ 2 * C_P * D) * h) := mul_le_mul_of_nonneg_left hi hh0
    _ = (M ^ 2 + 2 * M ^ 2 * C_P * D) * h ^ 2 := by ring

/-- $O(h^2)$ expansion of `√h • ∫₀¹ P(u) σ(z(u)) du` along the parabolic-driven ODE. -/
theorem rkDiffIntegralExp {p : ℕ}
    {b σ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)} {M : ℝ} (hM : 0 ≤ M)
    (hb : ContDiff ℝ 1 b) (hb_bd : ∀ x, ‖b x‖ ≤ M) (hb'_bd : ∀ x, ‖fderiv ℝ b x‖ ≤ M)
    (hσ : ContDiff ℝ 3 σ) (hσ_bd : ∀ x, ‖σ x‖ ≤ M) (hσ'_bd : ∀ x, ‖fderiv ℝ σ x‖ ≤ M)
    (hσ''_bd : ∀ x, ‖fderiv ℝ (fderiv ℝ σ) x‖ ≤ M)
    (hσ'''_bd : ∀ x, ‖fderiv ℝ (fderiv ℝ (fderiv ℝ σ)) x‖ ≤ M)
    {P : ℝ → ℝ} (hP : Continuous P) {C_P : ℝ} (hP_bd : ∀ u ∈ Icc (0 : ℝ) 1, |P u| ≤ C_P)
    {z₀ : EuclideanSpace ℝ (Fin p)} {h : ℝ} (hh : h ∈ Ioc (0 : ℝ) 1)
    {z : ℝ → EuclideanSpace ℝ (Fin p)} (hz0 : z 0 = z₀)
    (hz : ∀ u ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt z (h • b (z u) + Real.sqrt h • (P u • σ (z u))) (Icc 0 1) u) :
    ‖Real.sqrt h • (∫ u in (0 : ℝ)..1, P u • σ (z u)) -
        (Real.sqrt h * rkI1 P) • σ z₀ -
        (h * rkI2 P) • (fderiv ℝ σ z₀ (σ z₀)) -
        (h * Real.sqrt h * rkI4 P) • (fderiv ℝ σ z₀ (b z₀)) -
        (h * Real.sqrt h * rkI5 P) • rkOp2 σ σ z₀‖ ≤
      (C_P * (2 * M ^ 2 * (M + M * C_P) + C_P * (M ^ 2 + M ^ 2) * M +
        C_P ^ 2 * (6 * M ^ 3) * (M + M * C_P))) * h ^ 2 := by
  have hh0 : 0 ≤ h := hh.1.le
  have hsqrt0 : 0 ≤ Real.sqrt h := Real.sqrt_nonneg h
  have hCP_nn : 0 ≤ C_P := (abs_nonneg (P 0)).trans (hP_bd 0 ⟨le_rfl, zero_le_one⟩)
  have hz_cont : ContinuousOn z (Icc 0 1) := fun t ht ↦ (hz t ht).continuousWithinAt
  have h_pow32 : h * Real.sqrt h = h ^ (3 / 2 : ℝ) := rkMulSqrtEqRpow hh.1
  have h_h32_sqrt : Real.sqrt h * h ^ (3 / 2 : ℝ) = h ^ 2 := by
    rw [← h_pow32]
    calc Real.sqrt h * (h * Real.sqrt h) = h * (Real.sqrt h * Real.sqrt h) := by ring
      _ = h * h := by rw [Real.mul_self_sqrt hh0]
      _ = h ^ 2 := (sq h).symm
  let K_σ : ℝ := 2 * M ^ 2 * (M + M * C_P) + C_P * (M ^ 2 + M ^ 2) * M +
    C_P ^ 2 * (6 * M ^ 3) * (M + M * C_P)
  have hσ_exp_u := rkIterFtcSecondOrder hM hb hb_bd hb'_bd
    (hσ.of_le (by decide)) hσ_bd hσ'_bd hσ''_bd hσ hσ'_bd hσ''_bd hσ'''_bd hP hP_bd hh hz0 hz
  let S_exp : ℝ → EuclideanSpace ℝ (Fin p) := fun u ↦
    σ z₀ + Real.sqrt h • ((∫ u1 in (0 : ℝ)..u, P u1) • fderiv ℝ σ z₀ (σ z₀)) +
    h • (u • fderiv ℝ σ z₀ (b z₀) +
      (∫ u1 in (0 : ℝ)..u, (∫ u2 in (0 : ℝ)..u1, P u2) * P u1) • rkOp2 σ σ z₀)
  have h_int_σ : IntervalIntegrable (fun u ↦ P u • σ (z u)) volume 0 1 :=
    (hP.continuousOn.smul (hσ.continuous.comp_continuousOn hz_cont)).intervalIntegrable_of_Icc
      zero_le_one
  have hF1_cont : Continuous fun u : ℝ ↦ ∫ u1 in (0 : ℝ)..u, P u1 :=
    continuous_iff_continuousAt.mpr fun u ↦
      (intervalIntegral.integral_hasDerivAt_right (hP.intervalIntegrable 0 u)
        (hP.stronglyMeasurableAtFilter _ _) hP.continuousAt).continuousAt
  have hF2_cont : Continuous fun u : ℝ ↦
      ∫ u1 in (0 : ℝ)..u, (∫ u2 in (0 : ℝ)..u1, P u2) * P u1 :=
    continuous_iff_continuousAt.mpr fun u ↦
      (intervalIntegral.integral_hasDerivAt_right
        ((hF1_cont.mul hP).intervalIntegrable 0 u)
        ((hF1_cont.mul hP).stronglyMeasurableAtFilter _ _)
        (hF1_cont.mul hP).continuousAt).continuousAt
  have h0 : IntervalIntegrable (fun u ↦ P u • σ z₀) volume 0 1 :=
    (hP.smul continuous_const).intervalIntegrable 0 1
  have h1 : IntervalIntegrable
      (fun u ↦ P u • (Real.sqrt h • ((∫ u1 in (0 : ℝ)..u, P u1) •
        fderiv ℝ σ z₀ (σ z₀)))) volume 0 1 := by
    have ht1 : Continuous fun u : ℝ ↦ (∫ u1 in (0 : ℝ)..u, P u1) • fderiv ℝ σ z₀ (σ z₀) :=
      hF1_cont.smul continuous_const
    have ht2 : Continuous fun u : ℝ ↦
        Real.sqrt h • ((∫ u1 in (0 : ℝ)..u, P u1) • fderiv ℝ σ z₀ (σ z₀)) :=
      Continuous.smul (f := fun _ ↦ Real.sqrt h) continuous_const ht1
    exact (hP.smul ht2).intervalIntegrable 0 1
  have h2 : IntervalIntegrable
      (fun u ↦ P u • (h • (u • fderiv ℝ σ z₀ (b z₀)))) volume 0 1 := by
    have ht1 : Continuous fun u : ℝ ↦ u • fderiv ℝ σ z₀ (b z₀) :=
      continuous_id.smul continuous_const
    have ht2 : Continuous fun u : ℝ ↦ h • (u • fderiv ℝ σ z₀ (b z₀)) :=
      Continuous.smul (f := fun _ ↦ h) continuous_const ht1
    exact (hP.smul ht2).intervalIntegrable 0 1
  have h3 : IntervalIntegrable
      (fun u ↦ P u • (h • ((∫ u1 in (0 : ℝ)..u, (∫ u2 in (0 : ℝ)..u1, P u2) * P u1) •
        rkOp2 σ σ z₀))) volume 0 1 := by
    have ht1 : Continuous fun u : ℝ ↦
        (∫ u1 in (0 : ℝ)..u, (∫ u2 in (0 : ℝ)..u1, P u2) * P u1) • rkOp2 σ σ z₀ :=
      hF2_cont.smul continuous_const
    have ht2 : Continuous fun u : ℝ ↦
        h • ((∫ u1 in (0 : ℝ)..u, (∫ u2 in (0 : ℝ)..u1, P u2) * P u1) • rkOp2 σ σ z₀) :=
      Continuous.smul (f := fun _ ↦ h) continuous_const ht1
    exact (hP.smul ht2).intervalIntegrable 0 1
  have h_PS_fun : (fun u ↦ P u • S_exp u) = fun u ↦
      (P u • σ z₀ + P u • (Real.sqrt h • ((∫ u1 in (0 : ℝ)..u, P u1) •
        fderiv ℝ σ z₀ (σ z₀)))) +
      (P u • (h • (u • fderiv ℝ σ z₀ (b z₀))) +
       P u • (h • ((∫ u1 in (0 : ℝ)..u, (∫ u2 in (0 : ℝ)..u1, P u2) * P u1) •
         rkOp2 σ σ z₀))) := by
    ext u
    simp only [S_exp, smul_add]
  have h_int_PS : IntervalIntegrable (fun u ↦ P u • S_exp u) volume 0 1 := by
    rw [h_PS_fun]
    exact (h0.add h1).add (h2.add h3)
  have h_PS_eq :
      Real.sqrt h • (∫ u in (0 : ℝ)..1, P u • S_exp u) =
        (Real.sqrt h * rkI1 P) • σ z₀ +
        (h * rkI2 P) • (fderiv ℝ σ z₀ (σ z₀)) +
        (h * Real.sqrt h * rkI4 P) • (fderiv ℝ σ z₀ (b z₀)) +
        (h * Real.sqrt h * rkI5 P) • rkOp2 σ σ z₀ := by
    have hcongr : ∫ u in (0 : ℝ)..1, P u • S_exp u =
        (∫ u in (0 : ℝ)..1, P u • σ z₀) +
        (∫ u in (0 : ℝ)..1, P u • (Real.sqrt h • ((∫ u1 in (0 : ℝ)..u, P u1) •
          fderiv ℝ σ z₀ (σ z₀)))) +
        ((∫ u in (0 : ℝ)..1, P u • (h • (u • fderiv ℝ σ z₀ (b z₀)))) +
         (∫ u in (0 : ℝ)..1, P u • (h • ((∫ u1 in (0 : ℝ)..u,
           (∫ u2 in (0 : ℝ)..u1, P u2) * P u1) • rkOp2 σ σ z₀)))) := by
      rw [h_PS_fun, intervalIntegral.integral_add (h0.add h1) (h2.add h3),
        intervalIntegral.integral_add h0 h1, intervalIntegral.integral_add h2 h3]
    have hi0 : ∫ u in (0 : ℝ)..1, P u • σ z₀ = rkI1 P • σ z₀ := by
      rw [intervalIntegral.integral_smul_const, ← rkI1_def P]
    have hi1 : ∫ u in (0 : ℝ)..1, P u • (Real.sqrt h • ((∫ u1 in (0 : ℝ)..u, P u1) •
        fderiv ℝ σ z₀ (σ z₀))) = (Real.sqrt h * rkI2 P) • fderiv ℝ σ z₀ (σ z₀) := by
      have heq : (fun u ↦ P u • (Real.sqrt h • ((∫ u1 in (0 : ℝ)..u, P u1) •
          fderiv ℝ σ z₀ (σ z₀)))) = fun u ↦
          Real.sqrt h • (((∫ u1 in (0 : ℝ)..u, P u1) * P u) • fderiv ℝ σ z₀ (σ z₀)) := by
        funext u
        simp only [smul_smul]
        congr 1
        ring
      rw [heq, intervalIntegral.integral_smul, intervalIntegral.integral_smul_const, smul_smul,
        ← rkI2_def P]
    have hi2 : ∫ u in (0 : ℝ)..1, P u • (h • (u • fderiv ℝ σ z₀ (b z₀))) =
        (h * rkI4 P) • fderiv ℝ σ z₀ (b z₀) := by
      have heq : (fun u ↦ P u • (h • (u • fderiv ℝ σ z₀ (b z₀)))) = fun u ↦
          h • ((u * P u) • fderiv ℝ σ z₀ (b z₀)) := by
        funext u
        simp only [smul_smul]
        congr 1
        ring
      rw [heq, intervalIntegral.integral_smul, intervalIntegral.integral_smul_const, smul_smul,
        ← rkI4_def P]
    have hi3 : ∫ u in (0 : ℝ)..1, P u • (h • ((∫ u1 in (0 : ℝ)..u,
        (∫ u2 in (0 : ℝ)..u1, P u2) * P u1) • rkOp2 σ σ z₀)) =
        (h * rkI5 P) • rkOp2 σ σ z₀ := by
      have heq : (fun u ↦ P u • (h • ((∫ u1 in (0 : ℝ)..u,
          (∫ u2 in (0 : ℝ)..u1, P u2) * P u1) • rkOp2 σ σ z₀))) = fun u ↦
          h • (((∫ u1 in (0 : ℝ)..u, (∫ u2 in (0 : ℝ)..u1, P u2) * P u1) * P u) •
            rkOp2 σ σ z₀) := by
        funext u
        simp only [smul_smul]
        congr 1
        ring
      rw [heq, intervalIntegral.integral_smul, intervalIntegral.integral_smul_const, smul_smul,
        ← rkI5_def P]
    rw [hcongr, hi0, hi1, hi2, hi3, smul_add, smul_add, smul_add,
      smul_smul, smul_smul, smul_smul, smul_smul]
    have hs2 : Real.sqrt h * (Real.sqrt h * rkI2 P) = h * rkI2 P := by
      rw [← mul_assoc, Real.mul_self_sqrt hh0]
    have hs3 : Real.sqrt h * (h * rkI4 P) = h * Real.sqrt h * rkI4 P := by ring
    have hs4 : Real.sqrt h * (h * rkI5 P) = h * Real.sqrt h * rkI5 P := by ring
    rw [hs2, hs3, hs4]
    abel
  have h_diff_eq :
      Real.sqrt h • (∫ u in (0 : ℝ)..1, P u • σ (z u)) -
        (Real.sqrt h * rkI1 P) • σ z₀ -
        (h * rkI2 P) • (fderiv ℝ σ z₀ (σ z₀)) -
        (h * Real.sqrt h * rkI4 P) • (fderiv ℝ σ z₀ (b z₀)) -
        (h * Real.sqrt h * rkI5 P) • rkOp2 σ σ z₀ =
        Real.sqrt h • (∫ u in (0 : ℝ)..1, P u • (σ (z u) - S_exp u)) := by
    have hsub1 : Real.sqrt h • (∫ u in (0 : ℝ)..1, P u • σ (z u)) -
        (Real.sqrt h * rkI1 P) • σ z₀ -
        (h * rkI2 P) • (fderiv ℝ σ z₀ (σ z₀)) -
        (h * Real.sqrt h * rkI4 P) • (fderiv ℝ σ z₀ (b z₀)) -
        (h * Real.sqrt h * rkI5 P) • rkOp2 σ σ z₀ =
        Real.sqrt h • (∫ u in (0 : ℝ)..1, P u • σ (z u)) -
          Real.sqrt h • (∫ u in (0 : ℝ)..1, P u • S_exp u) := by
      rw [h_PS_eq]
      abel
    rw [hsub1, ← smul_sub, ← intervalIntegral.integral_sub h_int_σ h_int_PS]
    congr 1
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    rw [smul_sub]
  rw [h_diff_eq, norm_smul, Real.norm_eq_abs, abs_of_nonneg hsqrt0]
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (C := C_P * (K_σ * h ^ (3 / 2 : ℝ)))
    (f := fun u ↦ P u • (σ (z u) - S_exp u)) fun u hu ↦ by
      rw [Set.uIoc_of_le zero_le_one] at hu
      have huIcc : u ∈ Icc (0 : ℝ) 1 := ⟨hu.1.le, hu.2⟩
      rw [norm_smul, Real.norm_eq_abs]
      have hu_err : ‖σ (z u) - S_exp u‖ ≤ K_σ * h ^ (3 / 2 : ℝ) := hσ_exp_u u huIcc
      exact mul_le_mul (hP_bd u huIcc) hu_err (norm_nonneg _) hCP_nn
  rw [sub_zero, abs_one, mul_one] at hi
  calc Real.sqrt h * ‖∫ u in (0 : ℝ)..1, P u • (σ (z u) - S_exp u)‖
      ≤ Real.sqrt h * (C_P * (K_σ * h ^ (3 / 2 : ℝ))) :=
        mul_le_mul_of_nonneg_left hi hsqrt0
    _ = (C_P * K_σ) * (Real.sqrt h * h ^ (3 / 2 : ℝ)) := by ring
    _ = (C_P * K_σ) * h ^ 2 := by rw [h_h32_sqrt]

end Papers.arxiv_2511_08021
