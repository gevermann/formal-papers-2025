module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guillermo Federico Umbricht, Diana Rubio,
   Domingo Alberto Tarzia, "Theoretical analysis of a two-dimensional bilayer
   convection-diffusion-reaction-source problem", arXiv:2511.07453 (v1),
   https://arxiv.org/abs/2511.07453, DOI: https://doi.org/10.1016/j.ijthermalsci.2025.110381.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2511_07453.BilayerProblem

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Exponential Moving-Frame Equivalence and Erratum 1 Counterexample

Proves the equivalence between the dimensionless bilayer CDRS problem (`\eqref{SisT_adimen}`) and
the advection-eliminated shifted system (`\eqref{Sist_w1}`–`\eqref{Aux1}`) using the corrected
interface scaling factor `ξ = exp (x̄₁ * (χ₁^x̄ - χ₂^x̄))`, and provides a counterexample to the
misstated factor `ξ = exp ((1 / 2) * x̄₁ * (χ₁^x̄ - χ₂^x̄))` printed in `\eqref{Aux1}`.

## Main declarations

* `Papers.arxiv_2511_07453.isShiftedBilayerSolution_iff`: full equivalence theorem linking
  `IsShiftedBilayerSolution` and `IsDimlessBilayerSolution` with the repaired `ξ`.
* `Papers.arxiv_2511_07453.erratum_xi_paper_counterexample`: counterexample on genuine physical
  parameters refuting the `\eqref{Aux1}` formula `ξ = exp ((1 / 2) * x̄₁ * (χ₁^x̄ - χ₂^x̄))`.

## Source correspondence

- `Paper_GUDRDT_5NOV2025.tex`, Section 3 (`\label{Def_w}`–`\label{Aux1}`).

## Formalization Notes

- In `\eqref{Aux1}` (`Paper_GUDRDT_5NOV2025.tex:476`), `ξ = exp ((1/2) * x̄₁ * (χ₁^x̄ - χ₂^x̄))`
  has an erroneous factor `1/2`, refuted by `erratum_xi_paper_counterexample`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2511_07453

open Filter InnerProductSpace Laplacian Set TopologicalSpace
open scoped Gradient RealInnerProductSpace

/-! ### 1. Exponential Calculus Helpers -/

private theorem contDiff_exp_inner (χ : EuclideanSpace ℝ (Fin 2)) :
    ContDiff ℝ 2 (fun q ↦ Real.exp ⟪χ, q⟫_ℝ) :=
  (Real.contDiff_exp.comp (innerSL ℝ χ).contDiff).of_le le_top

private theorem hasFDerivAt_exp_inner (χ p : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun q ↦ Real.exp ⟪χ, q⟫_ℝ) (Real.exp ⟪χ, p⟫_ℝ • innerSL ℝ χ) p := by
  have h := (Real.hasDerivAt_exp ⟪χ, p⟫_ℝ).comp_hasFDerivAt p (innerSL ℝ χ).hasFDerivAt
  simpa [Function.comp_def, smul_eq_mul, mul_comm] using h

private theorem gradient_exp_inner (χ p : EuclideanSpace ℝ (Fin 2)) :
    ∇ (fun q ↦ Real.exp ⟪χ, q⟫_ℝ) p = Real.exp ⟪χ, p⟫_ℝ • χ := by
  apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).injective
  rw [toDual_gradient, (hasFDerivAt_exp_inner χ p).fderiv, map_smul]
  ext v
  simp [toDual_apply_apply]

private theorem partialDeriv_exp_inner (χ : EuclideanSpace ℝ (Fin 2)) (i : Fin 2)
    (p : EuclideanSpace ℝ (Fin 2)) :
    PaperLib.Analysis.PDE.partialDeriv i (fun q ↦ Real.exp ⟪χ, q⟫_ℝ) p =
      Real.exp ⟪χ, p⟫_ℝ * χ i := by
  simp [PaperLib.Analysis.PDE.partialDeriv_apply, (hasFDerivAt_exp_inner χ p).fderiv,
    EuclideanSpace.inner_single_right, mul_comm]

private theorem norm_sq_finTwo (χ : EuclideanSpace ℝ (Fin 2)) :
    ‖χ‖ ^ 2 = χ 0 ^ 2 + χ 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Fin.sum_univ_two, sq]

private theorem laplacian_exp_inner (χ p : EuclideanSpace ℝ (Fin 2)) :
    Δ (fun q ↦ Real.exp ⟪χ, q⟫_ℝ) p = ‖χ‖ ^ 2 * Real.exp ⟪χ, p⟫_ℝ := by
  have hcd : ContDiffAt ℝ 2 (fun q ↦ Real.exp ⟪χ, q⟫_ℝ) p :=
    (contDiff_exp_inner χ).contDiffAt
  rw [PaperLib.Analysis.PDE.laplacian_eq_sum_partialDeriv_of_contDiffAt (d := 2) hcd,
    Fin.sum_univ_two]
  have h0 :
      PaperLib.Analysis.PDE.partialDeriv 0
          (PaperLib.Analysis.PDE.partialDeriv 0 (fun q ↦ Real.exp ⟪χ, q⟫_ℝ)) p =
        Real.exp ⟪χ, p⟫_ℝ * χ 0 ^ 2 := by
    have hfun : PaperLib.Analysis.PDE.partialDeriv 0 (fun q ↦ Real.exp ⟪χ, q⟫_ℝ) =
        fun q ↦ χ 0 • Real.exp ⟪χ, q⟫_ℝ := by
      ext q; rw [partialDeriv_exp_inner, smul_eq_mul, mul_comm]
    rw [hfun, PaperLib.Analysis.PDE.partialDeriv_const_smul 0 (χ 0)
      (((contDiff_exp_inner χ).differentiable (by simp)) p)]
    rw [partialDeriv_exp_inner, smul_eq_mul]
    ring
  have h1 :
      PaperLib.Analysis.PDE.partialDeriv 1
          (PaperLib.Analysis.PDE.partialDeriv 1 (fun q ↦ Real.exp ⟪χ, q⟫_ℝ)) p =
        Real.exp ⟪χ, p⟫_ℝ * χ 1 ^ 2 := by
    have hfun : PaperLib.Analysis.PDE.partialDeriv 1 (fun q ↦ Real.exp ⟪χ, q⟫_ℝ) =
        fun q ↦ χ 1 • Real.exp ⟪χ, q⟫_ℝ := by
      ext q; rw [partialDeriv_exp_inner, smul_eq_mul, mul_comm]
    rw [hfun, PaperLib.Analysis.PDE.partialDeriv_const_smul 1 (χ 1)
      (((contDiff_exp_inner χ).differentiable (by simp)) p)]
    rw [partialDeriv_exp_inner, smul_eq_mul]
    ring
  rw [h0, h1, norm_sq_finTwo]
  ring

private theorem gradient_exp_inner_mul {χ : EuclideanSpace ℝ (Fin 2)}
    {g : EuclideanSpace ℝ (Fin 2) → ℝ} {p : EuclideanSpace ℝ (Fin 2)}
    (hg : DifferentiableAt ℝ g p) :
    ∇ (fun q ↦ Real.exp ⟪χ, q⟫_ℝ * g q) p =
      Real.exp ⟪χ, p⟫_ℝ • (∇ g p + g p • χ) := by
  have he : DifferentiableAt ℝ (fun q ↦ Real.exp ⟪χ, q⟫_ℝ) p :=
    (hasFDerivAt_exp_inner χ p).differentiableAt
  apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).injective
  rw [toDual_gradient, fderiv_fun_mul he hg, map_smul, map_add, map_smul, toDual_gradient,
    (hasFDerivAt_exp_inner χ p).fderiv]
  ext v
  simp [add_apply, smul_apply, toDual_apply_apply]
  ring

private theorem cdrsOp_exp_inner_mul {α ν : ℝ} {pe χ : EuclideanSpace ℝ (Fin 2)}
    (hpe : pe = (2 * α) • χ) {Θ : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ}
    {p : EuclideanSpace ℝ (Fin 2)} {tau : ℝ}
    (hΘ : ContDiffAt ℝ 2 (fun q ↦ Θ (q, tau)) p) :
    cdrsOp α pe ν (shiftedField χ Θ) p tau =
      Real.exp ⟪χ, p⟫_ℝ *
        (α * Δ (fun q ↦ Θ (q, tau)) p + (ν - α * ‖χ‖ ^ 2) * Θ (p, tau)) := by
  have he : ContDiffAt ℝ 2 (fun q ↦ Real.exp ⟪χ, q⟫_ℝ) p :=
    (contDiff_exp_inner χ).contDiffAt
  have hΘd : DifferentiableAt ℝ (fun q ↦ Θ (q, tau)) p := hΘ.differentiableAt (by simp)
  simp only [cdrsOp_apply, shiftedField_apply]
  rw [show Δ (fun q ↦ Real.exp ⟪χ, q⟫_ℝ * Θ (q, tau)) p =
      Real.exp ⟪χ, p⟫_ℝ * Δ (fun q ↦ Θ (q, tau)) p +
        2 * ⟪∇ (fun q ↦ Real.exp ⟪χ, q⟫_ℝ) p, ∇ (fun q ↦ Θ (q, tau)) p⟫_ℝ +
        Θ (p, tau) * Δ (fun q ↦ Real.exp ⟪χ, q⟫_ℝ) p
      from he.laplacian_fun_mul hΘ]
  rw [gradient_exp_inner, laplacian_exp_inner, gradient_exp_inner_mul hΘd, hpe]
  rw [real_inner_smul_left, real_inner_smul_left, real_inner_smul_right, inner_add_right,
    real_inner_smul_right, real_inner_self_eq_norm_sq]
  ring

private theorem contDiffOn_exp_inner_mul {s : Set (EuclideanSpace ℝ (Fin 2))}
    (χ : EuclideanSpace ℝ (Fin 2)) (f : EuclideanSpace ℝ (Fin 2) → ℝ) :
    ContDiffOn ℝ 2 (fun q ↦ Real.exp ⟪χ, q⟫_ℝ * f q) s ↔ ContDiffOn ℝ 2 f s := by
  have he : ContDiffOn ℝ 2 (fun q ↦ Real.exp ⟪χ, q⟫_ℝ) s :=
    (contDiff_exp_inner χ).contDiffOn
  have he_neg : ContDiffOn ℝ 2 (fun q ↦ Real.exp (-⟪χ, q⟫_ℝ)) s :=
    ((Real.contDiff_exp.comp (innerSL ℝ χ).contDiff.neg).of_le le_top).contDiffOn
  constructor
  · intro hf
    refine (he_neg.mul hf).congr fun q _ ↦ ?_
    simp [← mul_assoc, ← Real.exp_add]
  · intro hf
    exact he.mul hf

private theorem differentiableWithinAt_Icc_exp_mul_x {χ : EuclideanSpace ℝ (Fin 2)}
    {y a b x : ℝ} (f : ℝ → ℝ) :
    DifferentiableWithinAt ℝ (fun ξ ↦ Real.exp (χ 0 * ξ + χ 1 * y) * f ξ) (Set.Icc a b) x ↔
      DifferentiableWithinAt ℝ f (Set.Icc a b) x := by
  have he : DifferentiableWithinAt ℝ (fun ξ ↦ Real.exp (χ 0 * ξ + χ 1 * y)) (Set.Icc a b) x :=
    (((differentiableAt_id.const_mul (χ 0)).add_const (χ 1 * y)).exp).differentiableWithinAt
  have he_neg :
      DifferentiableWithinAt ℝ (fun ξ ↦ Real.exp (-(χ 0 * ξ + χ 1 * y))) (Set.Icc a b) x :=
    ((((differentiableAt_id.const_mul (χ 0)).add_const (χ 1 * y)).neg).exp).differentiableWithinAt
  constructor
  · intro hf
    refine (he_neg.mul hf).congr (fun ξ _ ↦ ?_) ?_
    · simp [← mul_assoc, ← Real.exp_add]
    · simp [← mul_assoc, ← Real.exp_add]
  · intro hf
    exact he.mul hf

private theorem derivWithin_Icc_exp_mul_x {χ : EuclideanSpace ℝ (Fin 2)}
    {y a b x : ℝ} (hab : a < b) (hx : x ∈ Set.Icc a b) {f : ℝ → ℝ}
    (hf : DifferentiableWithinAt ℝ f (Set.Icc a b) x) :
    derivWithin (fun ξ ↦ Real.exp (χ 0 * ξ + χ 1 * y) * f ξ) (Set.Icc a b) x =
      Real.exp (χ 0 * x + χ 1 * y) * (derivWithin f (Set.Icc a b) x + χ 0 * f x) := by
  have he : HasDerivWithinAt (fun ξ ↦ Real.exp (χ 0 * ξ + χ 1 * y))
      (Real.exp (χ 0 * x + χ 1 * y) * χ 0) (Set.Icc a b) x := by
    have hd : HasDerivAt (fun ξ ↦ χ 0 * ξ + χ 1 * y) (χ 0) x := by
      simpa using ((hasDerivAt_id x).const_mul (χ 0)).add_const (χ 1 * y)
    exact hd.exp.hasDerivWithinAt
  have hmul := he.fun_mul hf.hasDerivWithinAt
  rw [hmul.derivWithin (uniqueDiffOn_Icc hab x hx)]
  ring

private theorem differentiableWithinAt_Icc_exp_mul_y {χ : EuclideanSpace ℝ (Fin 2)}
    {x a b y : ℝ} (f : ℝ → ℝ) :
    DifferentiableWithinAt ℝ (fun η ↦ Real.exp (χ 0 * x + χ 1 * η) * f η) (Set.Icc a b) y ↔
      DifferentiableWithinAt ℝ f (Set.Icc a b) y := by
  have he : DifferentiableWithinAt ℝ (fun η ↦ Real.exp (χ 0 * x + χ 1 * η)) (Set.Icc a b) y :=
    (((differentiableAt_id.const_mul (χ 1)).const_add (χ 0 * x)).exp).differentiableWithinAt
  have he_neg :
      DifferentiableWithinAt ℝ (fun η ↦ Real.exp (-(χ 0 * x + χ 1 * η))) (Set.Icc a b) y :=
    ((((differentiableAt_id.const_mul (χ 1)).const_add (χ 0 * x)).neg).exp).differentiableWithinAt
  constructor
  · intro hf
    refine (he_neg.mul hf).congr (fun η _ ↦ ?_) ?_
    · simp [← mul_assoc, ← Real.exp_add]
    · simp [← mul_assoc, ← Real.exp_add]
  · intro hf
    exact he.mul hf

private theorem derivWithin_Icc_exp_mul_y {χ : EuclideanSpace ℝ (Fin 2)}
    {x a b y : ℝ} (hab : a < b) (hy : y ∈ Set.Icc a b) {f : ℝ → ℝ}
    (hf : DifferentiableWithinAt ℝ f (Set.Icc a b) y) :
    derivWithin (fun η ↦ Real.exp (χ 0 * x + χ 1 * η) * f η) (Set.Icc a b) y =
      Real.exp (χ 0 * x + χ 1 * y) * (derivWithin f (Set.Icc a b) y + χ 1 * f y) := by
  have he : HasDerivWithinAt (fun η ↦ Real.exp (χ 0 * x + χ 1 * η))
      (Real.exp (χ 0 * x + χ 1 * y) * χ 1) (Set.Icc a b) y := by
    have hd : HasDerivAt (fun η ↦ χ 0 * x + χ 1 * η) (χ 1) y := by
      simpa using ((hasDerivAt_id y).const_mul (χ 1)).const_add (χ 0 * x)
    exact hd.exp.hasDerivWithinAt
  have hmul := he.fun_mul hf.hasDerivWithinAt
  rw [hmul.derivWithin (uniqueDiffOn_Icc hab y hy)]
  ring

private theorem isRegularLayerField_shiftedField_iff (χ : EuclideanSpace ℝ (Fin 2))
    {xL xR w : ℝ} (Θ : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ) :
    IsRegularLayerField xL xR w (shiftedField χ Θ) ↔ IsRegularLayerField xL xR w Θ := by
  rw [isRegularLayerField_iff, isRegularLayerField_iff]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨fun t ht ↦ (contDiffOn_exp_inner_mul χ _).mp (h1 t ht), fun p hp ↦ ?_,
      fun y hy t ht ↦ ?_, fun x hx t ht ↦ ?_⟩
    · have h2p : ContDiffOn ℝ 1 (fun s ↦ Real.exp (-⟪χ, p⟫_ℝ) * shiftedField χ Θ (p, s))
          (Set.Ioi 0) := contDiffOn_const.mul (h2 p hp)
      refine h2p.congr fun s _ ↦ ?_
      simp [← mul_assoc, ← Real.exp_add]
    · obtain ⟨hL, hR⟩ := h3 y hy t ht
      have hL' : DifferentiableWithinAt ℝ
          (fun ξ ↦ Real.exp (χ 0 * ξ + χ 1 * y) * Θ (pt ξ y, t)) (Set.Icc xL xR) xL := by
        simpa [shiftedField_apply, inner_pt] using hL
      have hR' : DifferentiableWithinAt ℝ
          (fun ξ ↦ Real.exp (χ 0 * ξ + χ 1 * y) * Θ (pt ξ y, t)) (Set.Icc xL xR) xR := by
        simpa [shiftedField_apply, inner_pt] using hR
      exact ⟨(differentiableWithinAt_Icc_exp_mul_x _).mp hL',
        (differentiableWithinAt_Icc_exp_mul_x _).mp hR'⟩
    · obtain ⟨h0, hw⟩ := h4 x hx t ht
      have h0' : DifferentiableWithinAt ℝ
          (fun η ↦ Real.exp (χ 0 * x + χ 1 * η) * Θ (pt x η, t)) (Set.Icc 0 w) 0 := by
        simpa [shiftedField_apply, inner_pt] using h0
      have hw' : DifferentiableWithinAt ℝ
          (fun η ↦ Real.exp (χ 0 * x + χ 1 * η) * Θ (pt x η, t)) (Set.Icc 0 w) w := by
        simpa [shiftedField_apply, inner_pt] using hw
      exact ⟨(differentiableWithinAt_Icc_exp_mul_y _).mp h0',
        (differentiableWithinAt_Icc_exp_mul_y _).mp hw'⟩
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨fun t ht ↦ (contDiffOn_exp_inner_mul χ _).mpr (h1 t ht), fun p hp ↦ ?_,
      fun y hy t ht ↦ ?_, fun x hx t ht ↦ ?_⟩
    · change ContDiffOn ℝ 1 (fun s ↦ Real.exp ⟪χ, p⟫_ℝ * Θ (p, s)) (Set.Ioi 0)
      exact contDiffOn_const.mul (h2 p hp)
    · obtain ⟨hL, hR⟩ := h3 y hy t ht
      have hL' := (differentiableWithinAt_Icc_exp_mul_x (χ := χ) (y := y)
        (fun ξ ↦ Θ (pt ξ y, t))).mpr hL
      have hR' := (differentiableWithinAt_Icc_exp_mul_x (χ := χ) (y := y)
        (fun ξ ↦ Θ (pt ξ y, t))).mpr hR
      exact ⟨by simpa [shiftedField_apply, inner_pt] using hL',
        by simpa [shiftedField_apply, inner_pt] using hR'⟩
    · obtain ⟨h0, hw⟩ := h4 x hx t ht
      have h0' := (differentiableWithinAt_Icc_exp_mul_y (χ := χ) (x := x)
        (fun η ↦ Θ (pt x η, t))).mpr h0
      have hw' := (differentiableWithinAt_Icc_exp_mul_y (χ := χ) (x := x)
        (fun η ↦ Θ (pt x η, t))).mpr hw
      exact ⟨by simpa [shiftedField_apply, inner_pt] using h0',
        by simpa [shiftedField_apply, inner_pt] using hw'⟩

private theorem robin_x_shifted_iff {χ : EuclideanSpace ℝ (Fin 2)}
    {xL xR x y tau c : ℝ} (hxLR : xL < xR) (hx : x ∈ Set.Icc xL xR)
    {Θ : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ}
    (hdf : DifferentiableWithinAt ℝ (fun ξ ↦ Θ (pt ξ y, tau)) (Set.Icc xL xR) x) :
    derivWithin (fun ξ ↦ shiftedField χ Θ (pt ξ y, tau)) (Set.Icc xL xR) x =
        (c + χ 0) * shiftedField χ Θ (pt x y, tau) ↔
      derivWithin (fun ξ ↦ Θ (pt ξ y, tau)) (Set.Icc xL xR) x = c * Θ (pt x y, tau) := by
  have hd := derivWithin_Icc_exp_mul_x (χ := χ) (y := y) hxLR hx hdf
  have hfn : (fun ξ ↦ shiftedField χ Θ (pt ξ y, tau)) =
      fun ξ ↦ Real.exp (χ 0 * ξ + χ 1 * y) * Θ (pt ξ y, tau) := by
    ext ξ; simp [shiftedField_apply, inner_pt]
  rw [hfn, hd, shiftedField_apply, inner_pt]
  have hexp : Real.exp (χ 0 * x + χ 1 * y) ≠ 0 := Real.exp_ne_zero _
  constructor <;> intro h
  · apply mul_left_cancel₀ hexp
    linarith
  · rw [h]
    ring

private theorem robin_y_shifted_iff {χ : EuclideanSpace ℝ (Fin 2)}
    {w x y tau c : ℝ} (hw : 0 < w) (hy : y ∈ Set.Icc 0 w)
    {Θ : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ}
    (hdf : DifferentiableWithinAt ℝ (fun η ↦ Θ (pt x η, tau)) (Set.Icc 0 w) y) :
    derivWithin (fun η ↦ shiftedField χ Θ (pt x η, tau)) (Set.Icc 0 w) y =
        (c + χ 1) * shiftedField χ Θ (pt x y, tau) ↔
      derivWithin (fun η ↦ Θ (pt x η, tau)) (Set.Icc 0 w) y = c * Θ (pt x y, tau) := by
  have hd := derivWithin_Icc_exp_mul_y (χ := χ) (x := x) hw hy hdf
  have hfn : (fun η ↦ shiftedField χ Θ (pt x η, tau)) =
      fun η ↦ Real.exp (χ 0 * x + χ 1 * η) * Θ (pt x η, tau) := by
    ext η; simp [shiftedField_apply, inner_pt]
  rw [hfn, hd, shiftedField_apply, inner_pt]
  have hexp : Real.exp (χ 0 * x + χ 1 * y) ≠ 0 := Real.exp_ne_zero _
  constructor <;> intro h
  · apply mul_left_cancel₀ hexp
    linarith
  · rw [h]
    ring

/-! ### 2. Exponential Shift Equivalence Theorem -/

/-- **Exponential Shift Equivalence Theorem** (`\eqref{Def_w}`–`\eqref{Aux1}`, repaired `ξ`):
The shifted fields `(Θ₁, Θ₂)` solve the advection-free dimensionless bilayer system
(`\eqref{Sist_w1}`–`\eqref{Aux1}`) if and only if `(θ₁, θ₂)` solve `\eqref{SisT_adimen}`. -/
theorem isShiftedBilayerSolution_iff (d : DimlessCoefficients)
    (s1Bar s2Bar : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ)
    (theta10 theta20 : EuclideanSpace ℝ (Fin 2) → ℝ)
    (theta1 theta2 : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ) :
    IsShiftedBilayerSolution d (mkShiftedCoefficients d)
        (shiftedSource (mkShiftedCoefficients d).chi1 s1Bar)
        (shiftedSource (mkShiftedCoefficients d).chi2 s2Bar)
        (shiftedInit (mkShiftedCoefficients d).chi1 theta10)
        (shiftedInit (mkShiftedCoefficients d).chi2 theta20)
        (unshiftedField (mkShiftedCoefficients d).chi1 theta1)
        (unshiftedField (mkShiftedCoefficients d).chi2 theta2) ↔
      IsDimlessBilayerSolution d s1Bar s2Bar theta10 theta20 theta1 theta2 := by
  set sp := mkShiftedCoefficients d
  set Theta1 := unshiftedField sp.chi1 theta1
  set Theta2 := unshiftedField sp.chi2 theta2
  have htheta1 : theta1 = shiftedField sp.chi1 Theta1 :=
    (shiftedField_unshiftedField sp.chi1 theta1).symm
  have htheta2 : theta2 = shiftedField sp.chi2 Theta2 :=
    (shiftedField_unshiftedField sp.chi2 theta2).symm
  have hpe1_eq : d.pe1 = (2 * d.alphaBar) • sp.chi1 := by
    ext i
    simp only [sp, mkShiftedCoefficients_chi1, PiLp.smul_apply, smul_eq_mul]
    field_simp [d.alphaBar_pos.ne']
  have hpe2_eq : d.pe2 = (2 * (1 : ℝ)) • sp.chi2 := by
    ext i
    simp only [sp, mkShiftedCoefficients_chi2, PiLp.smul_apply, smul_eq_mul]
    ring
  have hchi_y : d.pe1 1 = d.alphaBar * d.pe2 1 → sp.chi1 1 = sp.chi2 1 := by
    intro h
    simp only [sp, mkShiftedCoefficients_chi1, mkShiftedCoefficients_chi2,
      PiLp.smul_apply, smul_eq_mul]
    rw [h]
    field_simp [d.alphaBar_pos.ne']
  have hr1 :=
    isRegularLayerField_shiftedField_iff sp.chi1 (xL := 0) (xR := d.x1Bar) (w := d.wBar) Theta1
  have hr2 :=
    isRegularLayerField_shiftedField_iff sp.chi2 (xL := d.x1Bar) (xR := 1) (w := d.wBar) Theta2
  rw [← htheta1] at hr1
  rw [← htheta2] at hr2
  have hexp_ratio : ∀ yBar : ℝ, sp.chi1 1 = sp.chi2 1 →
      Real.exp (sp.chi1 0 * d.x1Bar + sp.chi1 1 * yBar) =
        sp.xi * Real.exp (sp.chi2 0 * d.x1Bar + sp.chi2 1 * yBar) := by
    intro yBar hy
    simp only [sp, mkShiftedCoefficients_xi]
    rw [hy, ← Real.exp_add]
    congr 1
    ring
  rw [isShiftedBilayerSolution_spec_iff, isDimlessBilayerSolution_spec_iff]
  constructor
  · rintro ⟨hr1T, hr2T, hpde1, hpde2, hbcA, hbcB, hbc10, hbc1w, hbc20, hbc2w,
      hif1, hif2, hpe_y, hic1, hic2⟩
    have hcy := hchi_y hpe_y
    refine ⟨hr1.mpr hr1T, hr2.mpr hr2T, fun pBar hpBar tau htau ↦ ?_,
      fun pBar hpBar tau htau ↦ ?_, fun yBar hyBar tau htau ↦ ?_,
      fun yBar hyBar tau htau ↦ ?_, fun xBar hxBar tau htau ↦ ?_,
      fun xBar hxBar tau htau ↦ ?_, fun xBar hxBar tau htau ↦ ?_,
      fun xBar hxBar tau htau ↦ ?_, fun yBar hyBar tau htau ↦ ?_,
      fun yBar hyBar tau htau ↦ ?_, hpe_y, fun xBar hxBar yBar hyBar ↦ ?_,
      fun xBar hxBar yBar hyBar ↦ ?_⟩
    · have hcd : ContDiffAt ℝ 2 (fun q ↦ Theta1 (q, tau)) pBar :=
        (((isRegularLayerField_iff _ _ _ _).mp hr1T).1 tau htau).contDiffAt
          ((layer1Box d.x1Bar d.wBar).isOpen.mem_nhds hpBar)
      rw [htheta1, cdrsOp_exp_inner_mul hpe1_eq hcd]
      simp only [shiftedField_apply]
      rw [deriv_const_mul_field, hpde1 pBar hpBar tau htau]
      simp only [shiftedSource_apply, sp, mkShiftedCoefficients_psi1]
      rw [mul_add, mul_add,
        mul_left_comm (Real.exp ⟪sp.chi1, pBar⟫_ℝ) _ (Real.exp (-⟪sp.chi1, pBar⟫_ℝ)),
        ← Real.exp_add]
      simp
    · have hcd : ContDiffAt ℝ 2 (fun q ↦ Theta2 (q, tau)) pBar :=
        (((isRegularLayerField_iff _ _ _ _).mp hr2T).1 tau htau).contDiffAt
          ((layer2Box d.x1Bar 1 d.wBar).isOpen.mem_nhds hpBar)
      rw [htheta2, cdrsOp_exp_inner_mul hpe2_eq hcd]
      simp only [shiftedField_apply]
      rw [deriv_const_mul_field, hpde2 pBar hpBar tau htau]
      simp only [shiftedSource_apply, sp, mkShiftedCoefficients_psi2]
      rw [mul_add, mul_add,
        mul_left_comm (Real.exp ⟪sp.chi2, pBar⟫_ℝ) _ (Real.exp (-⟪sp.chi2, pBar⟫_ℝ)),
        ← Real.exp_add]
      simp
      ring
    · have hdf := (((isRegularLayerField_iff _ _ _ _).mp hr1T).2.2.1 yBar hyBar tau htau).1
      rw [htheta1, show d.biAStar = sp.biABar + sp.chi1 0 by
        simp [sp, mkShiftedCoefficients_biABar]]
      exact (robin_x_shifted_iff d.x1Bar_pos (left_mem_Icc.2 d.x1Bar_pos.le) hdf).mpr
        (hbcA yBar hyBar tau htau)
    · have hdf := (((isRegularLayerField_iff _ _ _ _).mp hr2T).2.2.1 yBar hyBar tau htau).2
      rw [htheta2, show d.biBStar = sp.biBBar + sp.chi2 0 by
        simp [sp, mkShiftedCoefficients_biBBar]]
      exact (robin_x_shifted_iff d.x1Bar_lt_one (right_mem_Icc.2 d.x1Bar_lt_one.le) hdf).mpr
        (hbcB yBar hyBar tau htau)
    · have hdf := (((isRegularLayerField_iff _ _ _ _).mp hr1T).2.2.2 xBar hxBar tau htau).1
      rw [htheta1, show d.bi10Star = sp.bi10Bar + sp.chi1 1 by
        simp [sp, mkShiftedCoefficients_bi10Bar]]
      exact (robin_y_shifted_iff d.wBar_pos (left_mem_Icc.2 d.wBar_pos.le) hdf).mpr
        (hbc10 xBar hxBar tau htau)
    · have hdf := (((isRegularLayerField_iff _ _ _ _).mp hr1T).2.2.2 xBar hxBar tau htau).2
      rw [htheta1, show d.bi1wStar = sp.bi1wBar + sp.chi1 1 by
        simp [sp, mkShiftedCoefficients_bi1wBar]]
      exact (robin_y_shifted_iff d.wBar_pos (right_mem_Icc.2 d.wBar_pos.le) hdf).mpr
        (hbc1w xBar hxBar tau htau)
    · have hdf := (((isRegularLayerField_iff _ _ _ _).mp hr2T).2.2.2 xBar hxBar tau htau).1
      rw [htheta2, show d.bi20Star = sp.bi20Bar + sp.chi2 1 by
        simp [sp, mkShiftedCoefficients_bi20Bar]]
      exact (robin_y_shifted_iff d.wBar_pos (left_mem_Icc.2 d.wBar_pos.le) hdf).mpr
        (hbc20 xBar hxBar tau htau)
    · have hdf := (((isRegularLayerField_iff _ _ _ _).mp hr2T).2.2.2 xBar hxBar tau htau).2
      rw [htheta2, show d.bi2wStar = sp.bi2wBar + sp.chi2 1 by
        simp [sp, mkShiftedCoefficients_bi2wBar]]
      exact (robin_y_shifted_iff d.wBar_pos (right_mem_Icc.2 d.wBar_pos.le) hdf).mpr
        (hbc2w xBar hxBar tau htau)
    · have hdf1 := (((isRegularLayerField_iff _ _ _ _).mp hr1T).2.2.1 yBar hyBar tau htau).2
      have hd1 := derivWithin_Icc_exp_mul_x (χ := sp.chi1) (y := yBar) d.x1Bar_pos
        (right_mem_Icc.2 d.x1Bar_pos.le) hdf1
      have hfn1 : (fun ξ ↦ theta1 (pt ξ yBar, tau)) =
          fun ξ ↦ Real.exp (sp.chi1 0 * ξ + sp.chi1 1 * yBar) * Theta1 (pt ξ yBar, tau) := by
        ext ξ; rw [htheta1, shiftedField_apply, inner_pt]
      rw [hfn1, hd1]
      nth_rw 1 [htheta2]
      nth_rw 1 [htheta1]
      rw [shiftedField_apply, shiftedField_apply, hif1 yBar hyBar tau htau]
      simp only [inner_pt, hexp_ratio yBar hcy, mkShiftedCoefficients_phi,
        mkShiftedCoefficients_mu, mkShiftedCoefficients_delta, sp]
      ring
    · have hdf1 := (((isRegularLayerField_iff _ _ _ _).mp hr1T).2.2.1 yBar hyBar tau htau).2
      have hd1 := derivWithin_Icc_exp_mul_x (χ := sp.chi1) (y := yBar) d.x1Bar_pos
        (right_mem_Icc.2 d.x1Bar_pos.le) hdf1
      have hdf2 := (((isRegularLayerField_iff _ _ _ _).mp hr2T).2.2.1 yBar hyBar tau htau).1
      have hd2 := derivWithin_Icc_exp_mul_x (χ := sp.chi2) (y := yBar) d.x1Bar_lt_one
        (left_mem_Icc.2 d.x1Bar_lt_one.le) hdf2
      have hfn1 : (fun ξ ↦ theta1 (pt ξ yBar, tau)) =
          fun ξ ↦ Real.exp (sp.chi1 0 * ξ + sp.chi1 1 * yBar) * Theta1 (pt ξ yBar, tau) := by
        ext ξ; rw [htheta1, shiftedField_apply, inner_pt]
      have hfn2 : (fun ξ ↦ theta2 (pt ξ yBar, tau)) =
          fun ξ ↦ Real.exp (sp.chi2 0 * ξ + sp.chi2 1 * yBar) * Theta2 (pt ξ yBar, tau) := by
        ext ξ; rw [htheta2, shiftedField_apply, inner_pt]
      rw [hfn1, hfn2, hd1, hd2, hif1 yBar hyBar tau htau, hif2 yBar hyBar tau htau]
      nth_rw 1 [htheta1]
      rw [shiftedField_apply]
      simp only [inner_pt, hexp_ratio yBar hcy, mkShiftedCoefficients_phi,
        mkShiftedCoefficients_mu, mkShiftedCoefficients_eta, mkShiftedCoefficients_varphi,
        mkShiftedCoefficients_delta, sp]
      ring
    · have h := hic1 xBar hxBar yBar hyBar
      simp only [Theta1, unshiftedField_apply, shiftedInit_apply] at h
      have he := Real.exp_ne_zero (-⟪sp.chi1, pt xBar yBar⟫_ℝ)
      exact mul_left_cancel₀ he (by linarith)
    · have h := hic2 xBar hxBar yBar hyBar
      simp only [Theta2, unshiftedField_apply, shiftedInit_apply] at h
      have he := Real.exp_ne_zero (-⟪sp.chi2, pt xBar yBar⟫_ℝ)
      exact mul_left_cancel₀ he (by linarith)
  · rintro ⟨hr1d, hr2d, hpde1, hpde2, hbcA, hbcB, hbc10, hbc1w, hbc20, hbc2w,
      hif1, hif2, hpe_y, hic1, hic2⟩
    have hr1T : IsRegularLayerField 0 d.x1Bar d.wBar Theta1 := hr1.mp hr1d
    have hr2T : IsRegularLayerField d.x1Bar 1 d.wBar Theta2 := hr2.mp hr2d
    have hcy := hchi_y hpe_y
    refine ⟨hr1T, hr2T, fun pBar hpBar tau htau ↦ ?_, fun pBar hpBar tau htau ↦ ?_,
      fun yBar hyBar tau htau ↦ ?_, fun yBar hyBar tau htau ↦ ?_,
      fun xBar hxBar tau htau ↦ ?_, fun xBar hxBar tau htau ↦ ?_,
      fun xBar hxBar tau htau ↦ ?_, fun xBar hxBar tau htau ↦ ?_,
      fun yBar hyBar tau htau ↦ ?_, fun yBar hyBar tau htau ↦ ?_,
      hpe_y, fun xBar hxBar yBar hyBar ↦ ?_, fun xBar hxBar yBar hyBar ↦ ?_⟩
    · have hcd : ContDiffAt ℝ 2 (fun q ↦ Theta1 (q, tau)) pBar :=
        (((isRegularLayerField_iff _ _ _ _).mp hr1T).1 tau htau).contDiffAt
          ((layer1Box d.x1Bar d.wBar).isOpen.mem_nhds hpBar)
      have hp := hpde1 pBar hpBar tau htau
      rw [htheta1, cdrsOp_exp_inner_mul hpe1_eq hcd] at hp
      simp only [shiftedField_apply] at hp
      rw [deriv_const_mul_field] at hp
      have hexp := Real.exp_ne_zero ⟪sp.chi1, pBar⟫_ℝ
      have heq : Real.exp ⟪sp.chi1, pBar⟫_ℝ * deriv (fun s ↦ Theta1 (pBar, s)) tau =
          Real.exp ⟪sp.chi1, pBar⟫_ℝ *
            (d.alphaBar * Δ (fun q ↦ Theta1 (q, tau)) pBar + sp.psi1 * Theta1 (pBar, tau) +
              shiftedSource sp.chi1 s1Bar (pBar, tau)) := by
        rw [hp]
        simp only [shiftedSource_apply]
        rw [mul_add, mul_add,
          mul_left_comm (Real.exp ⟪sp.chi1, pBar⟫_ℝ) _ (Real.exp (-⟪sp.chi1, pBar⟫_ℝ)),
          ← Real.exp_add]
        simp [sp, mkShiftedCoefficients_psi1]
        ring
      exact mul_left_cancel₀ hexp heq
    · have hcd : ContDiffAt ℝ 2 (fun q ↦ Theta2 (q, tau)) pBar :=
        (((isRegularLayerField_iff _ _ _ _).mp hr2T).1 tau htau).contDiffAt
          ((layer2Box d.x1Bar 1 d.wBar).isOpen.mem_nhds hpBar)
      have hp := hpde2 pBar hpBar tau htau
      rw [htheta2, cdrsOp_exp_inner_mul hpe2_eq hcd] at hp
      simp only [shiftedField_apply] at hp
      rw [deriv_const_mul_field] at hp
      have hexp := Real.exp_ne_zero ⟪sp.chi2, pBar⟫_ℝ
      have heq : Real.exp ⟪sp.chi2, pBar⟫_ℝ * deriv (fun s ↦ Theta2 (pBar, s)) tau =
          Real.exp ⟪sp.chi2, pBar⟫_ℝ *
            (Δ (fun q ↦ Theta2 (q, tau)) pBar + sp.psi2 * Theta2 (pBar, tau) +
              shiftedSource sp.chi2 s2Bar (pBar, tau)) := by
        rw [hp]
        simp only [shiftedSource_apply]
        rw [mul_add, mul_add,
          mul_left_comm (Real.exp ⟪sp.chi2, pBar⟫_ℝ) _ (Real.exp (-⟪sp.chi2, pBar⟫_ℝ)),
          ← Real.exp_add]
        simp [sp, mkShiftedCoefficients_psi2]
        ring
      exact mul_left_cancel₀ hexp heq
    · have hdf := (((isRegularLayerField_iff _ _ _ _).mp hr1T).2.2.1 yBar hyBar tau htau).1
      have h := hbcA yBar hyBar tau htau
      rw [htheta1, show d.biAStar = sp.biABar + sp.chi1 0 by
        simp [sp, mkShiftedCoefficients_biABar]] at h
      exact (robin_x_shifted_iff d.x1Bar_pos (left_mem_Icc.2 d.x1Bar_pos.le) hdf).mp h
    · have hdf := (((isRegularLayerField_iff _ _ _ _).mp hr2T).2.2.1 yBar hyBar tau htau).2
      have h := hbcB yBar hyBar tau htau
      rw [htheta2, show d.biBStar = sp.biBBar + sp.chi2 0 by
        simp [sp, mkShiftedCoefficients_biBBar]] at h
      exact (robin_x_shifted_iff d.x1Bar_lt_one (right_mem_Icc.2 d.x1Bar_lt_one.le) hdf).mp h
    · have hdf := (((isRegularLayerField_iff _ _ _ _).mp hr1T).2.2.2 xBar hxBar tau htau).1
      have h := hbc10 xBar hxBar tau htau
      rw [htheta1, show d.bi10Star = sp.bi10Bar + sp.chi1 1 by
        simp [sp, mkShiftedCoefficients_bi10Bar]] at h
      exact (robin_y_shifted_iff d.wBar_pos (left_mem_Icc.2 d.wBar_pos.le) hdf).mp h
    · have hdf := (((isRegularLayerField_iff _ _ _ _).mp hr1T).2.2.2 xBar hxBar tau htau).2
      have h := hbc1w xBar hxBar tau htau
      rw [htheta1, show d.bi1wStar = sp.bi1wBar + sp.chi1 1 by
        simp [sp, mkShiftedCoefficients_bi1wBar]] at h
      exact (robin_y_shifted_iff d.wBar_pos (right_mem_Icc.2 d.wBar_pos.le) hdf).mp h
    · have hdf := (((isRegularLayerField_iff _ _ _ _).mp hr2T).2.2.2 xBar hxBar tau htau).1
      have h := hbc20 xBar hxBar tau htau
      rw [htheta2, show d.bi20Star = sp.bi20Bar + sp.chi2 1 by
        simp [sp, mkShiftedCoefficients_bi20Bar]] at h
      exact (robin_y_shifted_iff d.wBar_pos (left_mem_Icc.2 d.wBar_pos.le) hdf).mp h
    · have hdf := (((isRegularLayerField_iff _ _ _ _).mp hr2T).2.2.2 xBar hxBar tau htau).2
      have h := hbc2w xBar hxBar tau htau
      rw [htheta2, show d.bi2wStar = sp.bi2wBar + sp.chi2 1 by
        simp [sp, mkShiftedCoefficients_bi2wBar]] at h
      exact (robin_y_shifted_iff d.wBar_pos (right_mem_Icc.2 d.wBar_pos.le) hdf).mp h
    · have hdf1 := (((isRegularLayerField_iff _ _ _ _).mp hr1T).2.2.1 yBar hyBar tau htau).2
      have hd1 := derivWithin_Icc_exp_mul_x (χ := sp.chi1) (y := yBar) d.x1Bar_pos
        (right_mem_Icc.2 d.x1Bar_pos.le) hdf1
      have hfn1 : (fun ξ ↦ theta1 (pt ξ yBar, tau)) =
          fun ξ ↦ Real.exp (sp.chi1 0 * ξ + sp.chi1 1 * yBar) * Theta1 (pt ξ yBar, tau) := by
        ext ξ; rw [htheta1, shiftedField_apply, inner_pt]
      have h := hif1 yBar hyBar tau htau
      rw [hfn1, hd1] at h
      nth_rw 1 [htheta2] at h
      nth_rw 1 [htheta1] at h
      rw [shiftedField_apply, shiftedField_apply] at h
      simp only [inner_pt, hexp_ratio yBar hcy] at h
      apply mul_left_cancel₀ (Real.exp_ne_zero (sp.chi2 0 * d.x1Bar + sp.chi2 1 * yBar))
      simp only [mkShiftedCoefficients_phi, mkShiftedCoefficients_mu,
        mkShiftedCoefficients_delta, sp] at h ⊢
      linarith
    · have hdf1 := (((isRegularLayerField_iff _ _ _ _).mp hr1T).2.2.1 yBar hyBar tau htau).2
      have hd1 := derivWithin_Icc_exp_mul_x (χ := sp.chi1) (y := yBar) d.x1Bar_pos
        (right_mem_Icc.2 d.x1Bar_pos.le) hdf1
      have hdf2 := (((isRegularLayerField_iff _ _ _ _).mp hr2T).2.2.1 yBar hyBar tau htau).1
      have hd2 := derivWithin_Icc_exp_mul_x (χ := sp.chi2) (y := yBar) d.x1Bar_lt_one
        (left_mem_Icc.2 d.x1Bar_lt_one.le) hdf2
      have hfn1 : (fun ξ ↦ theta1 (pt ξ yBar, tau)) =
          fun ξ ↦ Real.exp (sp.chi1 0 * ξ + sp.chi1 1 * yBar) * Theta1 (pt ξ yBar, tau) := by
        ext ξ; rw [htheta1, shiftedField_apply, inner_pt]
      have hfn2 : (fun ξ ↦ theta2 (pt ξ yBar, tau)) =
          fun ξ ↦ Real.exp (sp.chi2 0 * ξ + sp.chi2 1 * yBar) * Theta2 (pt ξ yBar, tau) := by
        ext ξ; rw [htheta2, shiftedField_apply, inner_pt]
      have h1 := hif1 yBar hyBar tau htau
      have h2 := hif2 yBar hyBar tau htau
      rw [hfn1, hd1] at h1
      rw [hfn1, hfn2, hd1, hd2] at h2
      nth_rw 1 [htheta2] at h1
      nth_rw 1 [htheta1] at h1
      nth_rw 1 [htheta1] at h2
      rw [shiftedField_apply, shiftedField_apply] at h1
      rw [shiftedField_apply] at h2
      simp only [inner_pt, hexp_ratio yBar hcy] at h1 h2
      have hexp := Real.exp_ne_zero (sp.chi2 0 * d.x1Bar + sp.chi2 1 * yBar)
      have h1' : Theta2 (pt d.x1Bar yBar, tau) =
          sp.phi * Theta1 (pt d.x1Bar yBar, tau) +
            sp.mu *
              derivWithin (fun ξ ↦ Theta1 (pt ξ yBar, tau)) (Set.Icc 0 d.x1Bar) d.x1Bar := by
        apply mul_left_cancel₀ hexp
        simp only [mkShiftedCoefficients_phi, mkShiftedCoefficients_mu,
          mkShiftedCoefficients_delta, sp] at h1 ⊢
        linarith
      rw [h1'] at h2
      apply mul_left_cancel₀ hexp
      simp only [mkShiftedCoefficients_eta, mkShiftedCoefficients_varphi,
        mkShiftedCoefficients_phi, mkShiftedCoefficients_mu, mkShiftedCoefficients_delta, sp]
        at h2 ⊢
      linarith
    · simp [Theta1, hic1 xBar hxBar yBar hyBar, mul_comm]
    · simp [Theta2, hic2 xBar hxBar yBar hyBar, mul_comm]

/-! ### 3. Erratum 1 Counterexample (`ξ` in `\eqref{Aux1}`) -/

/-- Explicit counterexample showing that the paper's formula
`ξ = exp ((1 / 2) * x̄₁ * (χ₁^x̄ - χ₂^x̄))` in `\eqref{Aux1}` falsifies the transformed interface
jump relation `Θ₂ = δ ξ Θ₁ + R̄ ξ ∂_{x̄} Θ₁` on a genuine dimensionless CDRS solution induced by
physical parameters (`x₁ = 1/2`, `x₂ = 1`, `w = 1`, `β₁ = (2, 0)`, `β₂ = (0, 0)`, `R = 0`). -/
theorem erratum_xi_paper_counterexample :
    ∃ (g : BilayerGeometry) (L1 L2 : ThermalLayer) (bc : BilayerConvection)
      (theta10 theta20 : EuclideanSpace ℝ (Fin 2) → ℝ)
      (theta1 theta2 : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ),
      let d := mkDimlessCoefficients g L1 L2 bc
      let sp := mkShiftedCoefficients d
      let Theta1 := unshiftedField sp.chi1 theta1
      let Theta2 := unshiftedField sp.chi2 theta2
      IsDimlessBilayerSolution d 0 0 theta10 theta20 theta1 theta2 ∧
      1 / 2 ∈ Set.Ioo 0 d.wBar ∧
      0 ≤ bc.hA ∧ 0 ≤ bc.hB ∧ 0 ≤ bc.h1 ∧ 0 ≤ bc.h2 ∧ 0 ≤ bc.R ∧
      Theta2 (pt d.x1Bar (1 / 2), 1) ≠
        (sp.delta * sp.xiPaper) * Theta1 (pt d.x1Bar (1 / 2), 1) +
          (d.rBar * sp.xiPaper) *
            derivWithin (fun ξ ↦ Theta1 (pt ξ (1 / 2), 1)) (Set.Icc 0 d.x1Bar) d.x1Bar := by
  let g : BilayerGeometry :=
    { x1 := 1 / 2
      x2 := 1
      w := 1
      x1_pos := by norm_num
      x1_lt_x2 := by norm_num
      w_pos := by norm_num }
  let L1 : ThermalLayer :=
    { alpha := 1, kappa := 1, rho := 1, cHeat := 1, nu := 0, beta := pt 2 0
      alpha_pos := by norm_num, kappa_pos := by norm_num
      rho_pos := by norm_num, cHeat_pos := by norm_num
      diffusivity_eq := by norm_num }
  let L2 : ThermalLayer :=
    { alpha := 1, kappa := 1, rho := 1, cHeat := 1, nu := 0, beta := pt 0 0
      alpha_pos := by norm_num, kappa_pos := by norm_num
      rho_pos := by norm_num, cHeat_pos := by norm_num
      diffusivity_eq := by norm_num }
  let bc : BilayerConvection := { hA := 0, hB := 0, h1 := 0, h2 := 0, R := 0 }
  let d := mkDimlessCoefficients g L1 L2 bc
  let theta10 : EuclideanSpace ℝ (Fin 2) → ℝ := fun p ↦ Real.exp (2 * p 0)
  let theta20 : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ Real.exp 1
  let theta1 : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ := fun q ↦ Real.exp (2 * q.1 0)
  let theta2 : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ := fun _ ↦ Real.exp 1
  refine ⟨g, L1, L2, bc, theta10, theta20, theta1, theta2, ?_,
    by norm_num [d, mkDimlessCoefficients_wBar, g],
    by norm_num [bc], by norm_num [bc], by norm_num [bc], by norm_num [bc], by norm_num [bc], ?_⟩
  · have hfun : (fun q : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (2 * q 0)) =
        fun q ↦ Real.exp ⟪pt 2 0, q⟫_ℝ := by
      ext q; simp
    have hproj :
        ContDiff ℝ 2 (fun q : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (2 * q 0)) :=
      hfun ▸ contDiff_exp_inner (pt 2 0)
    have hpde_exp : ∀ p : EuclideanSpace ℝ (Fin 2),
        Δ (fun q : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (2 * q 0)) p = 4 * Real.exp (2 * p 0) ∧
          ⟪pt 2 0, ∇ (fun q : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (2 * q 0)) p⟫_ℝ =
            4 * Real.exp (2 * p 0) := by
      intro p
      rw [hfun, laplacian_exp_inner, gradient_exp_inner, norm_sq_finTwo, real_inner_smul_right,
        real_inner_self_eq_norm_sq, norm_sq_finTwo, inner_pt_left]
      simp only [pt_zero, pt_one, zero_mul, add_zero]
      constructor <;> ring
    have hreg1 : IsRegularLayerField 0 d.x1Bar d.wBar theta1 := by
      rw [isRegularLayerField_iff]
      refine ⟨fun _ _ ↦ hproj.contDiffOn,
        fun p _ ↦ contDiffOn_const (c := Real.exp (2 * p 0)),
        fun _ _ _ _ ↦ ?_, fun x _ _ _ ↦ ?_⟩
      · constructor <;> exact (differentiableAt_id.const_mul 2).exp.differentiableWithinAt
      · constructor <;> exact differentiableWithinAt_const (Real.exp (2 * x))
    have hreg2 : IsRegularLayerField d.x1Bar 1 d.wBar theta2 := by
      rw [isRegularLayerField_iff]
      refine ⟨fun _ _ ↦ contDiffOn_const, fun _ _ ↦ contDiffOn_const,
        fun _ _ _ _ ↦ ⟨differentiableWithinAt_const _, differentiableWithinAt_const _⟩,
        fun _ _ _ _ ↦ ⟨differentiableWithinAt_const _, differentiableWithinAt_const _⟩⟩
    rw [isDimlessBilayerSolution_spec_iff]
    refine ⟨hreg1, hreg2, fun p _ _ _ ↦ ?_, fun p _ _ _ ↦ ?_, fun y _ _ _ ↦ ?_,
      fun y _ _ _ ↦ ?_, fun x _ _ _ ↦ ?_, fun x _ _ _ ↦ ?_, fun x _ _ _ ↦ ?_,
      fun x _ _ _ ↦ ?_, fun y _ _ _ ↦ ?_, fun y _ _ _ ↦ ?_, ?_,
      fun _ _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl⟩
    · have h := hpde_exp p
      simp [theta1, mkDimlessCoefficients_alphaBar, mkDimlessCoefficients_pe1,
        mkDimlessCoefficients_nu1Bar, cdrsOp_apply, h.1, h.2, g, L1, L2]
    · simp [theta2, mkDimlessCoefficients_pe2, mkDimlessCoefficients_nu2Bar,
        cdrsOp_apply, L2]
    · have hd : derivWithin (fun ξ ↦ Real.exp (2 * ξ)) (Set.Icc 0 (1 / 2)) 0 = 2 := by
        have hda : HasDerivAt (fun ξ ↦ Real.exp (2 * ξ)) (Real.exp (2 * 0) * 2) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).const_mul 2).exp
        rw [hda.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc (by norm_num) 0 (by norm_num))]
        norm_num
      simpa [theta1, d, DimlessCoefficients.biAStar_eq, mkDimlessCoefficients_x1Bar,
        mkDimlessCoefficients_pe1, mkDimlessCoefficients_alphaBar, mkDimlessCoefficients_biA,
        mkDimlessCoefficients_kappaBar, g, L1, L2, bc] using hd
    · simp [theta2, DimlessCoefficients.biBStar_eq, mkDimlessCoefficients_pe2,
        mkDimlessCoefficients_biB, L2, bc]
    · simp [theta1, DimlessCoefficients.bi10Star_eq, mkDimlessCoefficients_wBar,
        mkDimlessCoefficients_pe1, mkDimlessCoefficients_alphaBar, mkDimlessCoefficients_bi1,
        mkDimlessCoefficients_kappaBar, g, L1, L2, bc]
    · simp [theta1, DimlessCoefficients.bi1wStar_eq, mkDimlessCoefficients_wBar,
        mkDimlessCoefficients_pe1, mkDimlessCoefficients_alphaBar, mkDimlessCoefficients_bi1,
        mkDimlessCoefficients_kappaBar, g, L1, L2, bc]
    · simp [theta2, DimlessCoefficients.bi20Star_eq, mkDimlessCoefficients_wBar,
        mkDimlessCoefficients_pe2, mkDimlessCoefficients_bi2, g, L2, bc]
    · simp [theta2, DimlessCoefficients.bi2wStar_eq, mkDimlessCoefficients_wBar,
        mkDimlessCoefficients_pe2, mkDimlessCoefficients_bi2, g, L2, bc]
    · norm_num [theta1, theta2, d, mkDimlessCoefficients_x1Bar, mkDimlessCoefficients_rBar, g, bc]
    · have hd1 : derivWithin (fun ξ ↦ Real.exp (2 * ξ)) (Set.Icc 0 (1 / 2)) (1 / 2) =
          2 * Real.exp 1 := by
        have hda : HasDerivAt (fun ξ ↦ Real.exp (2 * ξ))
            (Real.exp (2 * (1 / 2)) * 2) (1 / 2) := by
          simpa using ((hasDerivAt_id (1 / 2 : ℝ)).const_mul 2).exp
        rw [hda.hasDerivWithinAt.derivWithin
          (uniqueDiffOn_Icc (by norm_num) (1 / 2) (by norm_num))]
        norm_num [mul_comm]
      simp only [theta1, theta2, mkDimlessCoefficients_x1Bar, g, pt_zero] at hd1 ⊢
      norm_num at hd1 ⊢
      rw [hd1]
      simp only [DimlessCoefficients.gamma_eq, DimlessCoefficients.sigma_eq,
        mkDimlessCoefficients_pe1, mkDimlessCoefficients_pe2, mkDimlessCoefficients_kappaBar,
        mkDimlessCoefficients_alphaBar, mkDimlessCoefficients_rBar, L1, L2, bc]
      norm_num
    · simp [mkDimlessCoefficients_pe1, mkDimlessCoefficients_pe2,
        mkDimlessCoefficients_alphaBar, L1, L2]
  · simp only [unshiftedField_apply, mkShiftedCoefficients_chi1, mkShiftedCoefficients_chi2,
      mkShiftedCoefficients_delta, mkShiftedCoefficients_xiPaper, theta1, theta2,
      mkDimlessCoefficients_x1Bar, mkDimlessCoefficients_rBar, mkDimlessCoefficients_pe1,
      mkDimlessCoefficients_pe2, mkDimlessCoefficients_alphaBar, g, L1, L2, bc, pt_zero,
      inner_pt]
    norm_num [Real.exp_ne_zero]
    intro h
    have hexp : Real.exp (1 : ℝ) = Real.exp (3 / 4 : ℝ) := by
      calc
        Real.exp (1 : ℝ) = Real.exp (1 / 4 : ℝ) * Real.exp (-(1 / 2 : ℝ) + 1) := by
          simpa [Real.exp_add] using h
        _ = Real.exp (1 / 4 + (-(1 / 2) + 1)) := by rw [← Real.exp_add]
        _ = Real.exp (3 / 4 : ℝ) := by norm_num
    have hne : (1 : ℝ) ≠ 3 / 4 := by norm_num
    exact hne (Real.exp_injective hexp)

end Papers.arxiv_2511_07453
