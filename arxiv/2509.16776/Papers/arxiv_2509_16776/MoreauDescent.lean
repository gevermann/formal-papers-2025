module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hassaan Hashmi, Spyridon Pougkakiotis,
   Dionysis Kalogerias, "Data-Driven Two-Stage IRS-Aided Sumrate Maximization with Inexact
   Precoding", arXiv:2509.16776 (v1), https://arxiv.org/abs/2509.16776v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.NonsmoothOptimization.WeakConvexity
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Papers.arxiv_2509_16776.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Topology.MetricSpace.HausdorffDistance
import TauCeti.Analysis.InnerProductSpace.CompleteSquare

/-!
# Weak Convexity of the Two-Stage Objective, Moreau Envelope Gradient, and One-Step Descent

Weak convexity/concavity inheritance for the second-stage optimal sumrate value and expected
first-stage objective, well-posedness and gradient identity for the composite Moreau envelope
$\phi^{1/(2\rho)}$ with $\phi = -f + \delta_\Theta$, deterministic projected ascent bound, and
variational proximal inner-product inequality for `arXiv:2509.16776v1`.

## Main declarations

- `isWeaklyConvex_secondStageVal`, `isWeaklyConvex_neg_secondStageVal`: weak convexity of
  the second-stage optimal sumrate value and weak convexity of its negation under Lipschitz
  optimal precoder gradient selection.
- `isWeaklyConvex_neg_firstStageObj`, `isWeaklyConvexOn_neg_firstStageObj`: expectation over
  channel realizations preserves global and on-$\Theta$ weak concavity of the first-stage
  objective $f(\boldsymbol{\theta})$.
- `existsUnique_proximal_compositeObj`: existence, uniqueness, feasibility, attainment, and
  variational upper bound for $\mathrm{prox}_{(1/(2\rho))\phi}(\mathbf{u})$ and
  $\phi^{1/(2\rho)}(\mathbf{u})$.
- `hasGradientAt_moreauObj`, `norm_gradient_moreauObj_sq`: Fréchet differentiability and squared
  gradient norm identity
  $\|\nabla \phi^{1/(2\rho)}(\mathbf{u})\|^2 = 4\rho^2 \|\mathbf{u} - \hat{\mathbf{u}}\|^2$.
- `moreauObj_step_le`: deterministic one-step projected ascent bound along
  $\boldsymbol{\theta}_{\mathrm{next}} =
  \mathrm{proj}_\Theta(\boldsymbol{\theta} + \eta \mathbf{d})$.
- `inner_exact_grad_sub_prox_le`: variational inner-product inequality
  $\langle \mathbb{E}[\nabla_{\boldsymbol{\theta}} F(\mathbf{W}^*, \mathbf{H})],
  \boldsymbol{\theta} - \hat{\boldsymbol{\theta}} \rangle \le
  -\frac{\rho}{2} \|\boldsymbol{\theta} - \hat{\boldsymbol{\theta}}\|^2$.

## Source correspondence

- `izosga_icassp.tex` (`sec:conv_anal`, `eqn: two-stage problem`, `eqn: second-stage problem`):
  weak convexity of $\phi = -f + \delta_\Theta$, Moreau envelope $\phi^{1/(2\rho)}$ smoothness,
  and deterministic proximal descent bounds supporting Theorem 1 (`thm: convergence analysis`).

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal RealInnerProductSpace Gradient

namespace Papers.arxiv_2509_16776

/-! ### Weak Convexity of Negative Second-Stage and First-Stage Objectives -/

section WeakConvexity

private lemma sub_le_inner_add_half_norm_sq_of_lipschitz_grad {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : E → ℝ} {g : E → E} {rho : ℝ}
    (hgrad : ∀ z, HasGradientAt f (g z) z)
    (hlip : ∀ z₁ z₂, ‖g z₁ - g z₂‖ ≤ rho * ‖z₁ - z₂‖)
    (x y : E) :
    ⟪g x, x - y⟫ ≤ f x - f y + (rho / 2) * ‖x - y‖ ^ 2 := by
  let φ : ℝ → ℝ := fun t ↦
    -f (x - t • (x - y)) - t * ⟪g x, x - y⟫ + (rho / 2) * t ^ 2 * ‖x - y‖ ^ 2
  have hderiv : ∀ t : ℝ, HasDerivAt φ
      (⟪g (x - t • (x - y)) - g x, x - y⟫ + rho * t * ‖x - y‖ ^ 2) t := fun t ↦ by
    set z := x - t • (x - y)
    have hline : HasDerivAt (fun s : ℝ ↦ x - s • (x - y)) (-(x - y)) t := by
      simpa using ((hasDerivAt_id t |>.smul_const (x - y)).const_sub x)
    have h1 := ((hgrad z).hasFDerivAt.comp_hasDerivAt t hline).neg
    have h2 : HasDerivAt (fun s : ℝ ↦ s * ⟪g x, x - y⟫) (⟪g x, x - y⟫) t := by
      simpa using (hasDerivAt_id t).mul_const (⟪g x, x - y⟫)
    have hpow : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
      simpa using hasDerivAt_pow 2 t
    have h3 : HasDerivAt (fun s : ℝ ↦ (rho / 2) * s ^ 2 * ‖x - y‖ ^ 2)
        (rho * t * ‖x - y‖ ^ 2) t := by
      convert (hpow.const_mul (rho / 2)).mul_const (‖x - y‖ ^ 2) using 1
      ring
    convert (h1.sub h2).add h3 using 1
    · rfl
    · simp only [InnerProductSpace.toDual_apply_apply, inner_neg_right, neg_neg, inner_sub_left]
  have hmono : MonotoneOn φ (Set.Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (fun t _ ↦ (hderiv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hderiv t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
    rw [interior_Icc] at ht
    rw [(hderiv t).deriv]
    have hcs : -⟪g (x - t • (x - y)) - g x, x - y⟫ ≤
        ‖g (x - t • (x - y)) - g x‖ * ‖x - y‖ := by
      rw [← inner_neg_left]
      exact (real_inner_le_norm _ _).trans_eq (by rw [norm_neg])
    have hstep : ‖g (x - t • (x - y)) - g x‖ ≤ rho * (t * ‖x - y‖) := by
      have hlip' := hlip (x - t • (x - y)) x
      rwa [sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg ht.1.le] at hlip'
    linarith [mul_le_mul_of_nonneg_right hstep (norm_nonneg (x - y)),
      show rho * (t * ‖x - y‖) * ‖x - y‖ = rho * t * ‖x - y‖ ^ 2 by ring]
  have h01 := hmono (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) zero_le_one
  simp only [φ, zero_smul, sub_zero, zero_mul, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, mul_zero, add_zero, one_smul, sub_sub_cancel, one_mul,
    one_pow] at h01
  linarith [show rho / 2 * 1 * ‖x - y‖ ^ 2 = rho / 2 * ‖x - y‖ ^ 2 by ring]

private lemma secondStageVal_eq_of_isMaxOn {M K : ℕ} {alpha sigmaSq : Fin K → ℝ} {P : ℝ}
    {H : PrecoderSpace M K} {W₀ : PrecoderSpace M K}
    (hW₀_mem : W₀ ∈ feasiblePrecoders M K P)
    (hW₀_max : IsMaxOn (fun W' ↦ weightedSumrate alpha sigmaSq W' H)
      (feasiblePrecoders M K P) W₀) :
    secondStageVal alpha sigmaSq P H = weightedSumrate alpha sigmaSq W₀ H := by
  rw [secondStageVal_def]
  refine le_antisymm ?_ (le_csSup ⟨weightedSumrate alpha sigmaSq W₀ H, ?_⟩ ⟨W₀, hW₀_mem, rfl⟩)
  · refine csSup_le ⟨weightedSumrate alpha sigmaSq W₀ H, ⟨W₀, hW₀_mem, rfl⟩⟩ ?_
    rintro _ ⟨W, hW_mem, rfl⟩
    exact hW₀_max hW_mem
  · rintro _ ⟨W, hW_mem, rfl⟩
    exact hW₀_max hW_mem

private lemma weightedSumrate_le_secondStageVal {M K : ℕ} {alpha sigmaSq : Fin K → ℝ} {P : ℝ}
    {H : PrecoderSpace M K}
    (hatt : ∃ W ∈ feasiblePrecoders M K P,
      IsMaxOn (fun W' ↦ weightedSumrate alpha sigmaSq W' H) (feasiblePrecoders M K P) W)
    {W : PrecoderSpace M K} (hW : W ∈ feasiblePrecoders M K P) :
    weightedSumrate alpha sigmaSq W H ≤ secondStageVal alpha sigmaSq P H := by
  obtain ⟨W₀, hW₀_mem, hW₀_max⟩ := hatt
  rw [secondStageVal_eq_of_isMaxOn hW₀_mem hW₀_max]
  exact hW₀_max hW

/-- For each realization `omega`, if every feasible precoder `W ∈ feasiblePrecoders M K P` gives a
differentiable function `theta ↦ weightedSumrate alpha sigmaSq W (H theta omega)` with
`L1`-Lipschitz derivative and the second-stage maximum is attained everywhere, then
`theta ↦ secondStageVal alpha sigmaSq P (H theta omega)` is `L1`-weakly convex (equivalently,
`-secondStageVal` is `L1`-weakly concave). -/
theorem isWeaklyConvex_secondStageVal {M K S : ℕ} {Ω : Type*}
    {alpha sigmaSq : Fin K → ℝ} {P L1 : ℝ}
    {H : EuclideanSpace ℝ (Fin S) → Ω → PrecoderSpace M K} (omega : Ω)
    (hatt : ∀ H' : PrecoderSpace M K, ∃ W ∈ feasiblePrecoders M K P,
      IsMaxOn (fun W' ↦ weightedSumrate alpha sigmaSq W' H') (feasiblePrecoders M K P) W)
    (hdiff : ∀ W ∈ feasiblePrecoders M K P,
      Differentiable ℝ (fun theta ↦ weightedSumrate alpha sigmaSq W (H theta omega)))
    (hlip : ∀ W ∈ feasiblePrecoders M K P, ∀ theta₁ theta₂ : EuclideanSpace ℝ (Fin S),
      ‖fderiv ℝ (fun theta ↦ weightedSumrate alpha sigmaSq W (H theta omega)) theta₁ -
        fderiv ℝ (fun theta ↦ weightedSumrate alpha sigmaSq W (H theta omega)) theta₂‖ ≤
          L1 * ‖theta₁ - theta₂‖) :
    NonsmoothOptimization.IsWeaklyConvex L1
      (fun theta ↦ secondStageVal alpha sigmaSq P (H theta omega)) := by
  rw [NonsmoothOptimization.isWeaklyConvex_iff]
  refine ⟨convex_univ, fun theta₁ _ theta₂ _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  set theta : EuclideanSpace ℝ (Fin S) := a • theta₁ + b • theta₂
  obtain ⟨W₀, hW₀_mem, hW₀_max⟩ := hatt (H theta omega)
  let g : EuclideanSpace ℝ (Fin S) → EuclideanSpace ℝ (Fin S) := fun z ↦
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin S))).symm
      (fderiv ℝ (fun y ↦ weightedSumrate alpha sigmaSq W₀ (H y omega)) z)
  have hgrad : ∀ z, HasGradientAt
      (fun y ↦ weightedSumrate alpha sigmaSq W₀ (H y omega)) (g z) z := fun z ↦ by
    rw [hasGradientAt_iff_hasFDerivAt, LinearIsometryEquiv.apply_symm_apply]
    exact (hdiff W₀ hW₀_mem z).hasFDerivAt
  have hglip : ∀ z₁ z₂, ‖g z₁ - g z₂‖ ≤ L1 * ‖z₁ - z₂‖ := fun z₁ z₂ ↦ by
    dsimp [g]
    rw [← map_sub, LinearIsometryEquiv.norm_map]
    exact hlip W₀ hW₀_mem z₁ z₂
  have hconvW₀ : ConvexOn ℝ Set.univ
      (fun z ↦ weightedSumrate alpha sigmaSq W₀ (H z omega) + (L1 / 2) * ‖z‖ ^ 2) :=
    NonsmoothOptimization.isWeaklyConvex_iff.1
      (NonsmoothOptimization.isWeaklyConvex_of_lipschitz_grad hgrad hglip)
  have hc := hconvW₀.2 (mem_univ theta₁) (mem_univ theta₂) ha hb hab
  simp only [smul_eq_mul] at hc
  have heq : secondStageVal alpha sigmaSq P (H theta omega) =
      weightedSumrate alpha sigmaSq W₀ (H theta omega) :=
    secondStageVal_eq_of_isMaxOn hW₀_mem hW₀_max
  have hle₁ : weightedSumrate alpha sigmaSq W₀ (H theta₁ omega) ≤
      secondStageVal alpha sigmaSq P (H theta₁ omega) :=
    weightedSumrate_le_secondStageVal (hatt (H theta₁ omega)) hW₀_mem
  have hle₂ : weightedSumrate alpha sigmaSq W₀ (H theta₂ omega) ≤
      secondStageVal alpha sigmaSq P (H theta₂ omega) :=
    weightedSumrate_le_secondStageVal (hatt (H theta₂ omega)) hW₀_mem
  have h1 : a * (weightedSumrate alpha sigmaSq W₀ (H theta₁ omega) + (L1 / 2) * ‖theta₁‖ ^ 2) ≤
      a * (secondStageVal alpha sigmaSq P (H theta₁ omega) + (L1 / 2) * ‖theta₁‖ ^ 2) :=
    mul_le_mul_of_nonneg_left (add_le_add_left hle₁ _) ha
  have h2 : b * (weightedSumrate alpha sigmaSq W₀ (H theta₂ omega) + (L1 / 2) * ‖theta₂‖ ^ 2) ≤
      b * (secondStageVal alpha sigmaSq P (H theta₂ omega) + (L1 / 2) * ‖theta₂‖ ^ 2) :=
    mul_le_mul_of_nonneg_left (add_le_add_left hle₂ _) hb
  dsimp only [theta] at heq ⊢
  linarith

/-- If an optimal second-stage precoder selection `Wstar : EuclideanSpace ℝ (Fin S) →
PrecoderSpace M K` has `Lsel`-Lipschitz second-stage gradient along `theta ↦ H theta omega` and
each `theta ↦ weightedSumrate alpha sigmaSq W (H theta omega)` has `L1`-Lipschitz gradient, then
`theta ↦ -secondStageVal alpha sigmaSq P (H theta omega)` is `(L1 + 2 * Lsel)`-weakly convex. -/
theorem isWeaklyConvex_neg_secondStageVal {M K S : ℕ} {Ω : Type*}
    {alpha sigmaSq : Fin K → ℝ} {P L1 Lsel : ℝ}
    {H : EuclideanSpace ℝ (Fin S) → Ω → PrecoderSpace M K} (omega : Ω)
    (hatt : ∀ H' : PrecoderSpace M K, ∃ W ∈ feasiblePrecoders M K P,
      IsMaxOn (fun W' ↦ weightedSumrate alpha sigmaSq W' H') (feasiblePrecoders M K P) W)
    (hdiff : ∀ W ∈ feasiblePrecoders M K P,
      Differentiable ℝ (fun theta ↦ weightedSumrate alpha sigmaSq W (H theta omega)))
    (hlip : ∀ W ∈ feasiblePrecoders M K P, ∀ theta₁ theta₂ : EuclideanSpace ℝ (Fin S),
      ‖fderiv ℝ (fun theta ↦ weightedSumrate alpha sigmaSq W (H theta omega)) theta₁ -
        fderiv ℝ (fun theta ↦ weightedSumrate alpha sigmaSq W (H theta omega)) theta₂‖ ≤
          L1 * ‖theta₁ - theta₂‖)
    {Wstar : EuclideanSpace ℝ (Fin S) → PrecoderSpace M K}
    (hWstar_mem : ∀ theta, Wstar theta ∈ feasiblePrecoders M K P)
    (hWstar_max : ∀ theta, IsMaxOn (fun W' ↦ weightedSumrate alpha sigmaSq W' (H theta omega))
      (feasiblePrecoders M K P) (Wstar theta))
    (hWstar_grad_lip : ∀ theta₁ theta₂ : EuclideanSpace ℝ (Fin S),
      ‖fderiv ℝ (fun theta ↦ weightedSumrate alpha sigmaSq (Wstar theta₁) (H theta omega))
          theta₁ -
        fderiv ℝ (fun theta ↦ weightedSumrate alpha sigmaSq (Wstar theta₂) (H theta omega))
          theta₂‖ ≤ Lsel * ‖theta₁ - theta₂‖) :
    NonsmoothOptimization.IsWeaklyConvex (L1 + 2 * Lsel)
      (fun theta ↦ -secondStageVal alpha sigmaSq P (H theta omega)) := by
  rw [NonsmoothOptimization.isWeaklyConvex_iff_secant]
  intro theta₁ theta₂ a b ha hb hab
  set theta : EuclideanSpace ℝ (Fin S) := a • theta₁ + b • theta₂
  let e := InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin S))
  have hsmooth : ∀ (W : PrecoderSpace M K) (hW : W ∈ feasiblePrecoders M K P)
      (x y : EuclideanSpace ℝ (Fin S)),
      weightedSumrate alpha sigmaSq W (H x omega) -
          weightedSumrate alpha sigmaSq W (H y omega) -
          (fderiv ℝ (fun z ↦ weightedSumrate alpha sigmaSq W (H z omega)) x) (x - y) ≤
        (L1 / 2) * ‖x - y‖ ^ 2 := fun W hW x y ↦ by
    let g : EuclideanSpace ℝ (Fin S) → EuclideanSpace ℝ (Fin S) :=
      fun z ↦ e.symm (fderiv ℝ (fun u ↦ weightedSumrate alpha sigmaSq W (H u omega)) z)
    have hgrad : ∀ z, HasGradientAt
        (fun u ↦ -weightedSumrate alpha sigmaSq W (H u omega)) (-g z) z := fun z ↦ by
      rw [hasGradientAt_iff_hasFDerivAt, map_neg, LinearIsometryEquiv.apply_symm_apply]
      exact (hdiff W hW z).hasFDerivAt.neg
    have hglip : ∀ z₁ z₂, ‖-g z₁ - -g z₂‖ ≤ L1 * ‖z₁ - z₂‖ := fun z₁ z₂ ↦ by
      rw [show -g z₁ - -g z₂ = -(g z₁ - g z₂) by abel, norm_neg]
      dsimp [g]
      rw [← map_sub, LinearIsometryEquiv.norm_map]
      exact hlip W hW z₁ z₂
    have h1 := sub_le_inner_add_half_norm_sq_of_lipschitz_grad hgrad hglip x y
    have hg_eq : ⟪-g x, x - y⟫ =
        -((fderiv ℝ (fun u ↦ weightedSumrate alpha sigmaSq W (H u omega)) x) (x - y)) := by
      dsimp [g]
      rw [inner_neg_left, ← InnerProductSpace.toDual_apply_apply,
        LinearIsometryEquiv.apply_symm_apply]
    linarith
  have h1 := hsmooth (Wstar theta₁) (hWstar_mem theta₁) theta₁ theta
  have h2 := hsmooth (Wstar theta₂) (hWstar_mem theta₂) theta₂ theta
  have hval₁ : secondStageVal alpha sigmaSq P (H theta₁ omega) =
      weightedSumrate alpha sigmaSq (Wstar theta₁) (H theta₁ omega) :=
    secondStageVal_eq_of_isMaxOn (hWstar_mem theta₁) (hWstar_max theta₁)
  have hval₂ : secondStageVal alpha sigmaSq P (H theta₂ omega) =
      weightedSumrate alpha sigmaSq (Wstar theta₂) (H theta₂ omega) :=
    secondStageVal_eq_of_isMaxOn (hWstar_mem theta₂) (hWstar_max theta₂)
  have hle₁ : weightedSumrate alpha sigmaSq (Wstar theta₁) (H theta omega) ≤
      secondStageVal alpha sigmaSq P (H theta omega) :=
    weightedSumrate_le_secondStageVal (hatt (H theta omega)) (hWstar_mem theta₁)
  have hle₂ : weightedSumrate alpha sigmaSq (Wstar theta₂) (H theta omega) ≤
      secondStageVal alpha sigmaSq P (H theta omega) :=
    weightedSumrate_le_secondStageVal (hatt (H theta omega)) (hWstar_mem theta₂)
  have hdiff₁ : theta₁ - theta = b • (theta₁ - theta₂) := by
    calc theta₁ - theta = (a + b) • theta₁ - (a • theta₁ + b • theta₂) := by rw [hab, one_smul]
      _ = b • (theta₁ - theta₂) := by module
  have hdiff₂ : theta₂ - theta = (-a) • (theta₁ - theta₂) := by
    calc theta₂ - theta = (a + b) • theta₂ - (a • theta₁ + b • theta₂) := by rw [hab, one_smul]
      _ = (-a) • (theta₁ - theta₂) := by module
  set D₁ := fderiv ℝ (fun z ↦ weightedSumrate alpha sigmaSq (Wstar theta₁) (H z omega)) theta₁
  set D₂ := fderiv ℝ (fun z ↦ weightedSumrate alpha sigmaSq (Wstar theta₂) (H z omega)) theta₂
  have hlin : a * D₁ (theta₁ - theta) + b * D₂ (theta₂ - theta) =
      (a * b) * (D₁ - D₂) (theta₁ - theta₂) := by
    rw [hdiff₁, hdiff₂, map_smul, map_smul, sub_apply, smul_eq_mul, smul_eq_mul]
    ring
  have hnorm_lin : (D₁ - D₂) (theta₁ - theta₂) ≤ Lsel * ‖theta₁ - theta₂‖ ^ 2 := by
    calc (D₁ - D₂) (theta₁ - theta₂)
        ≤ ‖(D₁ - D₂) (theta₁ - theta₂)‖ := Real.le_norm_self _
      _ ≤ ‖D₁ - D₂‖ * ‖theta₁ - theta₂‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (Lsel * ‖theta₁ - theta₂‖) * ‖theta₁ - theta₂‖ :=
          mul_le_mul_of_nonneg_right (hWstar_grad_lip theta₁ theta₂) (norm_nonneg _)
      _ = Lsel * ‖theta₁ - theta₂‖ ^ 2 := by ring
  have hsq₁ : ‖theta₁ - theta‖ ^ 2 = b ^ 2 * ‖theta₁ - theta₂‖ ^ 2 := by
    rw [hdiff₁, norm_smul, Real.norm_of_nonneg hb, mul_pow]
  have hsq₂ : ‖theta₂ - theta‖ ^ 2 = a ^ 2 * ‖theta₁ - theta₂‖ ^ 2 := by
    rw [hdiff₂, norm_smul, norm_neg, Real.norm_of_nonneg ha, mul_pow]
  rw [hsq₁] at h1
  rw [hsq₂] at h2
  have ha1 := mul_le_mul_of_nonneg_left h1 ha
  have hb2 := mul_le_mul_of_nonneg_left h2 hb
  have hab_quad : a * ((L1 / 2) * (b ^ 2 * ‖theta₁ - theta₂‖ ^ 2)) +
      b * ((L1 / 2) * (a ^ 2 * ‖theta₁ - theta₂‖ ^ 2)) =
      (L1 / 2) * a * b * ‖theta₁ - theta₂‖ ^ 2 := by
    calc a * ((L1 / 2) * (b ^ 2 * ‖theta₁ - theta₂‖ ^ 2)) +
          b * ((L1 / 2) * (a ^ 2 * ‖theta₁ - theta₂‖ ^ 2))
        = (L1 / 2) * a * b * (a + b) * ‖theta₁ - theta₂‖ ^ 2 := by ring
      _ = (L1 / 2) * a * b * 1 * ‖theta₁ - theta₂‖ ^ 2 := by rw [hab]
      _ = (L1 / 2) * a * b * ‖theta₁ - theta₂‖ ^ 2 := by ring
  have hab_lin := mul_le_mul_of_nonneg_left hnorm_lin (mul_nonneg ha hb)
  have hsum_val : a * secondStageVal alpha sigmaSq P (H theta omega) +
      b * secondStageVal alpha sigmaSq P (H theta omega) =
      secondStageVal alpha sigmaSq P (H theta omega) := by
    rw [← add_mul, hab, one_mul]
  have ha_le := mul_le_mul_of_nonneg_left hle₁ ha
  have hb_le := mul_le_mul_of_nonneg_left hle₂ hb
  dsimp only [theta] at hsum_val ha_le hb_le ha1 hb2 hlin ⊢
  rw [hval₁, hval₂]
  linarith [show ((L1 + 2 * Lsel) / 2) * a * b * ‖theta₁ - theta₂‖ ^ 2 =
    (L1 / 2) * a * b * ‖theta₁ - theta₂‖ ^ 2 + (a * b) * (Lsel * ‖theta₁ - theta₂‖ ^ 2) by ring]

/-- Taking expectations over a probability space preserves `rho`-weak convexity of the negative
objective `-firstStageObj alpha sigmaSq P H`. -/
theorem isWeaklyConvex_neg_firstStageObj {M K S : ℕ} {Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (volume : Measure Ω)]
    {alpha sigmaSq : Fin K → ℝ} {P rho : ℝ}
    {H : EuclideanSpace ℝ (Fin S) → Ω → PrecoderSpace M K}
    (hwc : ∀ᵐ omega, NonsmoothOptimization.IsWeaklyConvex rho
      (fun theta ↦ -secondStageVal alpha sigmaSq P (H theta omega)))
    (hint : ∀ theta, Integrable (fun omega ↦ secondStageVal alpha sigmaSq P (H theta omega))) :
    NonsmoothOptimization.IsWeaklyConvex rho
      (fun theta ↦ -firstStageObj alpha sigmaSq P H theta) := by
  rw [NonsmoothOptimization.isWeaklyConvex_iff_secant]
  intro theta₁ theta₂ a b ha hb hab
  set theta : EuclideanSpace ℝ (Fin S) := a • theta₁ + b • theta₂
  set c : ℝ := (rho / 2) * a * b * ‖theta₁ - theta₂‖ ^ 2
  have hae : ∀ᵐ omega,
      a * secondStageVal alpha sigmaSq P (H theta₁ omega) +
        b * secondStageVal alpha sigmaSq P (H theta₂ omega) - c ≤
      secondStageVal alpha sigmaSq P (H theta omega) := by
    filter_upwards [hwc] with omega hω
    have hsec := (NonsmoothOptimization.isWeaklyConvex_iff_secant.1 hω)
      theta₁ theta₂ ha hb hab
    dsimp only [theta, c] at hsec ⊢
    linarith
  have hint_ab : Integrable (fun omega ↦
      a * secondStageVal alpha sigmaSq P (H theta₁ omega) +
        b * secondStageVal alpha sigmaSq P (H theta₂ omega)) :=
    ((hint theta₁).const_mul a).add ((hint theta₂).const_mul b)
  have hint_le := integral_mono_ae (hint_ab.sub (integrable_const c)) (hint theta) hae
  dsimp only [Pi.sub_apply, Pi.add_apply] at hint_le
  rw [integral_sub hint_ab (integrable_const c),
    integral_add ((hint theta₁).const_mul a) ((hint theta₂).const_mul b),
    integral_const_mul, integral_const_mul, integral_const, probReal_univ, one_smul,
    ← firstStageObj_def, ← firstStageObj_def, ← firstStageObj_def] at hint_le
  dsimp only [theta, c] at hint_le ⊢
  linarith

/-- Taking expectations over a probability space preserves `rho`-weak convexity on `Theta` of
the negative objective `-firstStageObj alpha sigmaSq P H`. -/
theorem isWeaklyConvexOn_neg_firstStageObj {M K S : ℕ} {Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (volume : Measure Ω)]
    {alpha sigmaSq : Fin K → ℝ} {P rho : ℝ}
    {H : EuclideanSpace ℝ (Fin S) → Ω → PrecoderSpace M K}
    {Theta : Set (EuclideanSpace ℝ (Fin S))} (hconv : Convex ℝ Theta)
    (hwc : ∀ᵐ omega, NonsmoothOptimization.IsWeaklyConvexOn rho Theta
      (fun theta ↦ -secondStageVal alpha sigmaSq P (H theta omega)))
    (hint : ∀ theta ∈ Theta,
      Integrable (fun omega ↦ secondStageVal alpha sigmaSq P (H theta omega))) :
    NonsmoothOptimization.IsWeaklyConvexOn rho Theta
      (fun theta ↦ -firstStageObj alpha sigmaSq P H theta) := by
  rw [NonsmoothOptimization.isWeaklyConvexOn_iff]
  refine ⟨hconv, fun theta₁ htheta₁ theta₂ htheta₂ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  set theta : EuclideanSpace ℝ (Fin S) := a • theta₁ + b • theta₂
  have htheta : theta ∈ Theta := hconv htheta₁ htheta₂ ha hb hab
  set c : ℝ :=
    a * ((rho / 2) * ‖theta₁‖ ^ 2) + b * ((rho / 2) * ‖theta₂‖ ^ 2) - (rho / 2) * ‖theta‖ ^ 2
  have hae : ∀ᵐ omega,
      a * secondStageVal alpha sigmaSq P (H theta₁ omega) +
        b * secondStageVal alpha sigmaSq P (H theta₂ omega) - c ≤
      secondStageVal alpha sigmaSq P (H theta omega) := by
    filter_upwards [hwc] with omega hω
    have hconv_om := (NonsmoothOptimization.isWeaklyConvexOn_iff.1 hω).2
      htheta₁ htheta₂ ha hb hab
    simp only [smul_eq_mul] at hconv_om
    dsimp only [theta, c] at hconv_om ⊢
    linarith
  have hint_ab : Integrable (fun omega ↦
      a * secondStageVal alpha sigmaSq P (H theta₁ omega) +
        b * secondStageVal alpha sigmaSq P (H theta₂ omega)) :=
    ((hint theta₁ htheta₁).const_mul a).add ((hint theta₂ htheta₂).const_mul b)
  have hint_le := integral_mono_ae (hint_ab.sub (integrable_const c)) (hint theta htheta) hae
  dsimp only [Pi.sub_apply, Pi.add_apply] at hint_le
  rw [integral_sub hint_ab (integrable_const c),
    integral_add ((hint theta₁ htheta₁).const_mul a) ((hint theta₂ htheta₂).const_mul b),
    integral_const_mul, integral_const_mul, integral_const, probReal_univ, one_smul,
    ← firstStageObj_def, ← firstStageObj_def, ← firstStageObj_def] at hint_le
  dsimp only [theta, c] at hint_le ⊢
  linarith

end WeakConvexity

/-! ### Composite Objective Proximal Operator and Moreau Envelope -/

section CompositeMoreau

private lemma gamma_pos_and_one_sub_mul_eq {rho : ℝ} (hrho : 0 < rho) :
    let gamma : ℝ≥0 := Real.toNNReal (1 / (2 * rho))
    0 < gamma ∧ (gamma : ℝ) = 1 / (2 * rho) ∧ 1 - rho * (gamma : ℝ) = 1 / 2 := by
  intro gamma
  have hpos : 0 < 1 / (2 * rho) := by positivity
  have hgamma : 0 < gamma := Real.toNNReal_pos.2 hpos
  have hcoe : (gamma : ℝ) = 1 / (2 * rho) := Real.coe_toNNReal _ hpos.le
  refine ⟨hgamma, hcoe, ?_⟩
  rw [hcoe]
  field_simp
  ring

private lemma compositeObj_isProper {M K S : ℕ} {Ω : Type*} [MeasureSpace Ω]
    {alpha sigmaSq : Fin K → ℝ} {P : ℝ}
    {H : EuclideanSpace ℝ (Fin S) → Ω → PrecoderSpace M K}
    {Theta : Set (EuclideanSpace ℝ (Fin S))} (hne : Theta.Nonempty) :
    TauCeti.IsProper (compositeObj alpha sigmaSq P H Theta) := by
  rw [TauCeti.isProper_iff]
  refine ⟨fun z ↦ ?_, ?_⟩
  · by_cases hz : z ∈ Theta <;> simp [compositeObj_def, hz]
  · obtain ⟨z₀, hz₀⟩ := hne
    refine ⟨z₀, ?_⟩
    rw [compositeObj_def, VariationalAnalysis.charIndicator_of_mem hz₀, add_zero]
    exact EReal.coe_ne_top _

private lemma compositeObj_lowerSemicontinuous {M K S : ℕ} {Ω : Type*} [MeasureSpace Ω]
    {alpha sigmaSq : Fin K → ℝ} {P : ℝ}
    {H : EuclideanSpace ℝ (Fin S) → Ω → PrecoderSpace M K}
    {Theta : Set (EuclideanSpace ℝ (Fin S))} (hclosed : IsClosed Theta)
    (hcont : Continuous (firstStageObj alpha sigmaSq P H)) :
    LowerSemicontinuous (compositeObj alpha sigmaSq P H Theta) := by
  have h1 : LowerSemicontinuous
      (fun z : EuclideanSpace ℝ (Fin S) ↦ ((-firstStageObj alpha sigmaSq P H z : ℝ) : EReal)) :=
    (continuous_coe_real_ereal.comp hcont.neg).lowerSemicontinuous
  have h2 : LowerSemicontinuous (VariationalAnalysis.charIndicator Theta) :=
    VariationalAnalysis.lowerSemicontinuous_charIndicator_iff.2 hclosed
  rw [show compositeObj alpha sigmaSq P H Theta =
      (fun z ↦ ((-firstStageObj alpha sigmaSq P H z : ℝ) : EReal)) +
        VariationalAnalysis.charIndicator Theta from
      funext (compositeObj_def alpha sigmaSq P H Theta)]
  exact h1.add' h2 fun z ↦
    EReal.continuousAt_add (Or.inl (EReal.coe_ne_top (-firstStageObj alpha sigmaSq P H z)))
      (Or.inl (EReal.coe_ne_bot (-firstStageObj alpha sigmaSq P H z)))

private lemma compositeObj_geodesicallyConvex {M K S : ℕ} {Ω : Type*} [MeasureSpace Ω]
    {alpha sigmaSq : Fin K → ℝ} {P rho : ℝ}
    {H : EuclideanSpace ℝ (Fin S) → Ω → PrecoderSpace M K}
    {Theta : Set (EuclideanSpace ℝ (Fin S))} (hne : Theta.Nonempty) (hconv : Convex ℝ Theta)
    (hwc : NonsmoothOptimization.IsWeaklyConvexOn rho Theta
      (fun theta ↦ -firstStageObj alpha sigmaSq P H theta)) :
    TauCeti.GeodesicallyConvex (-rho) (compositeObj alpha sigmaSq P H Theta) := by
  rw [TauCeti.geodesicallyConvex_iff_convex_epigraph_sub (compositeObj_isProper hne).ne_bot]
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  simp only [mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
    smul_eq_mul, compositeObj_def] at hp₁ hp₂ ⊢
  have hp₁_mem : p₁.1 ∈ Theta := by
    by_contra hnot
    rw [VariationalAnalysis.charIndicator_of_notMem hnot, EReal.coe_add_top,
      EReal.top_sub_coe, top_le_iff] at hp₁
    exact EReal.coe_ne_top p₁.2 hp₁
  have hp₂_mem : p₂.1 ∈ Theta := by
    by_contra hnot
    rw [VariationalAnalysis.charIndicator_of_notMem hnot, EReal.coe_add_top,
      EReal.top_sub_coe, top_le_iff] at hp₂
    exact EReal.coe_ne_top p₂.2 hp₂
  have hcomb_mem : a • p₁.1 + b • p₂.1 ∈ Theta := hconv hp₁_mem hp₂_mem ha hb hab
  rw [VariationalAnalysis.charIndicator_of_mem hp₁_mem, add_zero, ← EReal.coe_sub,
    EReal.coe_le_coe_iff] at hp₁
  rw [VariationalAnalysis.charIndicator_of_mem hp₂_mem, add_zero, ← EReal.coe_sub,
    EReal.coe_le_coe_iff] at hp₂
  rw [VariationalAnalysis.charIndicator_of_mem hcomb_mem, add_zero, ← EReal.coe_sub,
    EReal.coe_le_coe_iff]
  have hc := (NonsmoothOptimization.isWeaklyConvexOn_iff.1 hwc).2
    hp₁_mem hp₂_mem ha hb hab
  simp only [smul_eq_mul] at hc
  rw [show ∀ x : EuclideanSpace ℝ (Fin S),
      -firstStageObj alpha sigmaSq P H x - -rho / 2 * ‖x‖ ^ 2 =
        -firstStageObj alpha sigmaSq P H x + (rho / 2) * ‖x‖ ^ 2 from fun _ ↦ by ring]
    at hp₁ hp₂ ⊢
  nlinarith [mul_le_mul_of_nonneg_left hp₁ ha, mul_le_mul_of_nonneg_left hp₂ hb]

/-- Existence, uniqueness, feasibility in `Theta`, attainment identity, and variational upper
bound for the proximal operator and Moreau envelope of `compositeObj` at penalty `2 * rho`. -/
theorem existsUnique_proximal_compositeObj {M K S : ℕ} {Ω : Type*} [MeasureSpace Ω]
    {alpha sigmaSq : Fin K → ℝ} {P rho : ℝ}
    {H : EuclideanSpace ℝ (Fin S) → Ω → PrecoderSpace M K}
    {Theta : Set (EuclideanSpace ℝ (Fin S))}
    (hne : Theta.Nonempty) (hclosed : IsClosed Theta) (hconv : Convex ℝ Theta)
    (hcont : Continuous (firstStageObj alpha sigmaSq P H))
    (hwc : NonsmoothOptimization.IsWeaklyConvexOn rho Theta
      (fun theta ↦ -firstStageObj alpha sigmaSq P H theta))
    (hrho : 0 < rho) (u : EuclideanSpace ℝ (Fin S)) :
    let gamma : ℝ≥0 := Real.toNNReal (1 / (2 * rho))
    let p : EuclideanSpace ℝ (Fin S) :=
      TauCeti.proximalMap (compositeObj alpha sigmaSq P H Theta) gamma u
    0 < gamma ∧
      0 < 1 - rho * (gamma : ℝ) ∧
      (∃! q, q ∈ TauCeti.moreauYosidaResolvent (compositeObj alpha sigmaSq P H Theta) gamma u) ∧
      p ∈ Theta ∧
      moreauObj alpha sigmaSq P H Theta (2 * rho) u =
        -firstStageObj alpha sigmaSq P H p + rho * ‖u - p‖ ^ 2 ∧
      ∀ z ∈ Theta,
        moreauObj alpha sigmaSq P H Theta (2 * rho) u ≤
          -firstStageObj alpha sigmaSq P H z + rho * ‖u - z‖ ^ 2 := by
  intro gamma p
  obtain ⟨hgamma, hgamma_coe, hsub_eq⟩ := gamma_pos_and_one_sub_mul_eq hrho
  have hργ : 0 < 1 - rho * (gamma : ℝ) := by linarith
  have huniq : ∃! q,
      q ∈ TauCeti.moreauYosidaResolvent (compositeObj alpha sigmaSq P H Theta) gamma u :=
    TauCeti.existsUnique_mem_moreauYosidaResolvent_of_geodesicallyConvex
      (compositeObj_isProper hne) (compositeObj_lowerSemicontinuous hclosed hcont)
      (compositeObj_geodesicallyConvex hne hconv hwc) hgamma (by linarith) u
  have hp_mem : p ∈ TauCeti.moreauYosidaResolvent (compositeObj alpha sigmaSq P H Theta) gamma u :=
    TauCeti.proximalMap_mem_of_nonempty huniq.exists
  have hp_theta : p ∈ Theta := by
    obtain ⟨z₀, hz₀⟩ := hne
    have heq_my := (TauCeti.mem_moreauYosidaResolvent_iff_eq_moreauYosida.1 hp_mem).2
    have hle_my := TauCeti.moreauYosida_le (compositeObj alpha sigmaSq P H Theta) gamma
      (edist_ne_top u z₀)
    rw [← heq_my, compositeObj_def, compositeObj_def,
      VariationalAnalysis.charIndicator_of_mem hz₀, add_zero,
      TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hgamma,
      TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hgamma, ← EReal.coe_add] at hle_my
    by_contra hp_not
    rw [VariationalAnalysis.charIndicator_of_notMem hp_not,
      EReal.coe_add_top, EReal.top_add_coe, top_le_iff] at hle_my
    exact EReal.coe_ne_top _ hle_my
  have hdiv_eq : ∀ x : EuclideanSpace ℝ (Fin S),
      dist u x ^ 2 / (2 * (gamma : ℝ)) = rho * ‖u - x‖ ^ 2 := fun x ↦ by
    rw [dist_eq_norm, hgamma_coe]
    field_simp
  have hmoreau_eq : moreauObj alpha sigmaSq P H Theta (2 * rho) u =
      -firstStageObj alpha sigmaSq P H p + rho * ‖u - p‖ ^ 2 := by
    have heq_my := (TauCeti.mem_moreauYosidaResolvent_iff_eq_moreauYosida.1 hp_mem).2
    rw [compositeObj_def, VariationalAnalysis.charIndicator_of_mem hp_theta, add_zero,
      TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hgamma, ← EReal.coe_add] at heq_my
    rw [moreauObj_def, TauCeti.moreauEnvelope_def, ← heq_my, EReal.toReal_coe, hdiv_eq]
  refine ⟨hgamma, hργ, huniq, hp_theta, hmoreau_eq, fun z hz ↦ ?_⟩
  have hle := TauCeti.apply_add_le_apply_add_of_mem_moreauYosidaResolvent hgamma hp_mem z
  rw [compositeObj_def, compositeObj_def, VariationalAnalysis.charIndicator_of_mem hp_theta,
    VariationalAnalysis.charIndicator_of_mem hz, add_zero, add_zero, ← EReal.coe_add,
    ← EReal.coe_add, EReal.coe_le_coe_iff, hdiv_eq p, hdiv_eq z] at hle
  rwa [hmoreau_eq]

end CompositeMoreau

/-! ### Moreau Envelope Differentiability and Gradient Formula -/

section MoreauGradient

private noncomputable def shiftedCompositeObj {M K S : ℕ} {Ω : Type*} [MeasureSpace Ω]
    (alpha sigmaSq : Fin K → ℝ) (P rho : ℝ)
    (H : EuclideanSpace ℝ (Fin S) → Ω → PrecoderSpace M K)
    (Theta : Set (EuclideanSpace ℝ (Fin S)))
    (z : EuclideanSpace ℝ (Fin S)) : EReal :=
  ((-firstStageObj alpha sigmaSq P H z + (rho / 2) * ‖z‖ ^ 2 : ℝ) : EReal) +
    VariationalAnalysis.charIndicator Theta z

private lemma shiftedCompositeObj_isProper {M K S : ℕ} {Ω : Type*} [MeasureSpace Ω]
    {alpha sigmaSq : Fin K → ℝ} {P rho : ℝ}
    {H : EuclideanSpace ℝ (Fin S) → Ω → PrecoderSpace M K}
    {Theta : Set (EuclideanSpace ℝ (Fin S))} (hne : Theta.Nonempty) :
    TauCeti.IsProper (shiftedCompositeObj alpha sigmaSq P rho H Theta) := by
  rw [TauCeti.isProper_iff]
  refine ⟨fun z ↦ ?_, ?_⟩
  · rw [shiftedCompositeObj]
    by_cases hz : z ∈ Theta
    · rw [VariationalAnalysis.charIndicator_of_mem hz, add_zero]
      exact EReal.coe_ne_bot _
    · rw [VariationalAnalysis.charIndicator_of_notMem hz, EReal.coe_add_top]
      exact top_ne_bot
  · obtain ⟨z₀, hz₀⟩ := hne
    refine ⟨z₀, ?_⟩
    rw [shiftedCompositeObj, VariationalAnalysis.charIndicator_of_mem hz₀, add_zero]
    exact EReal.coe_ne_top _

private lemma shiftedCompositeObj_convexEpigraph {M K S : ℕ} {Ω : Type*} [MeasureSpace Ω]
    {alpha sigmaSq : Fin K → ℝ} {P rho : ℝ}
    {H : EuclideanSpace ℝ (Fin S) → Ω → PrecoderSpace M K}
    {Theta : Set (EuclideanSpace ℝ (Fin S))} (hconv : Convex ℝ Theta)
    (hwc : NonsmoothOptimization.IsWeaklyConvexOn rho Theta
      (fun theta ↦ -firstStageObj alpha sigmaSq P H theta)) :
    Convex ℝ {p : EuclideanSpace ℝ (Fin S) × ℝ |
      shiftedCompositeObj alpha sigmaSq P rho H Theta p.1 ≤ p.2} := by
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  simp only [mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
    smul_eq_mul, shiftedCompositeObj] at hp₁ hp₂ ⊢
  have hp₁_mem : p₁.1 ∈ Theta := by
    by_contra hnot
    rw [VariationalAnalysis.charIndicator_of_notMem hnot, EReal.coe_add_top, top_le_iff] at hp₁
    exact EReal.coe_ne_top p₁.2 hp₁
  have hp₂_mem : p₂.1 ∈ Theta := by
    by_contra hnot
    rw [VariationalAnalysis.charIndicator_of_notMem hnot, EReal.coe_add_top, top_le_iff] at hp₂
    exact EReal.coe_ne_top p₂.2 hp₂
  have hcomb_mem : a • p₁.1 + b • p₂.1 ∈ Theta := hconv hp₁_mem hp₂_mem ha hb hab
  rw [VariationalAnalysis.charIndicator_of_mem hp₁_mem, add_zero, EReal.coe_le_coe_iff] at hp₁
  rw [VariationalAnalysis.charIndicator_of_mem hp₂_mem, add_zero, EReal.coe_le_coe_iff] at hp₂
  rw [VariationalAnalysis.charIndicator_of_mem hcomb_mem, add_zero, EReal.coe_le_coe_iff]
  have hc := (NonsmoothOptimization.isWeaklyConvexOn_iff.1 hwc).2
    hp₁_mem hp₂_mem ha hb hab
  simp only [smul_eq_mul] at hc
  nlinarith [mul_le_mul_of_nonneg_left hp₁ ha, mul_le_mul_of_nonneg_left hp₂ hb]

private lemma shiftedCompositeObj_lowerSemicontinuous {M K S : ℕ} {Ω : Type*} [MeasureSpace Ω]
    {alpha sigmaSq : Fin K → ℝ} {P rho : ℝ}
    {H : EuclideanSpace ℝ (Fin S) → Ω → PrecoderSpace M K}
    {Theta : Set (EuclideanSpace ℝ (Fin S))} (hclosed : IsClosed Theta)
    (hcont : Continuous (firstStageObj alpha sigmaSq P H)) :
    LowerSemicontinuous (shiftedCompositeObj alpha sigmaSq P rho H Theta) := by
  have h1 : LowerSemicontinuous (fun z : EuclideanSpace ℝ (Fin S) ↦
      ((-firstStageObj alpha sigmaSq P H z + (rho / 2) * ‖z‖ ^ 2 : ℝ) : EReal)) :=
    (continuous_coe_real_ereal.comp
      (hcont.neg.add (continuous_const.mul (continuous_norm.pow 2)))).lowerSemicontinuous
  have h2 : LowerSemicontinuous (VariationalAnalysis.charIndicator Theta) :=
    VariationalAnalysis.lowerSemicontinuous_charIndicator_iff.2 hclosed
  exact h1.add' h2 fun z ↦
    EReal.continuousAt_add
      (Or.inl (EReal.coe_ne_top (-firstStageObj alpha sigmaSq P H z + (rho / 2) * ‖z‖ ^ 2)))
      (Or.inl (EReal.coe_ne_bot (-firstStageObj alpha sigmaSq P H z + (rho / 2) * ‖z‖ ^ 2)))

private lemma compositeObj_penalized_eq_shifted {M K S : ℕ} {Ω : Type*} [MeasureSpace Ω]
    {alpha sigmaSq : Fin K → ℝ} {P rho : ℝ}
    {H : EuclideanSpace ℝ (Fin S) → Ω → PrecoderSpace M K}
    {Theta : Set (EuclideanSpace ℝ (Fin S))} (hrho : 0 < rho)
    (x z : EuclideanSpace ℝ (Fin S)) :
    compositeObj alpha sigmaSq P H Theta z +
        (edist x z ^ 2 / (2 * (Real.toNNReal (1 / (2 * rho)) : ℝ≥0∞)) : ℝ≥0∞) =
      shiftedCompositeObj alpha sigmaSq P rho H Theta z +
        (edist ((2 : ℝ) • x) z ^ 2 /
          (2 * (Real.toNNReal (1 / rho) : ℝ≥0∞)) : ℝ≥0∞) -
        ((rho * ‖x‖ ^ 2 : ℝ) : EReal) := by
  obtain ⟨hgamma, hgamma_coe, _⟩ := gamma_pos_and_one_sub_mul_eq hrho
  set sigma : ℝ≥0 := Real.toNNReal (1 / rho)
  have hsigma : 0 < sigma := Real.toNNReal_pos.2 (by positivity)
  have hsigma_coe : (sigma : ℝ) = 1 / rho := Real.coe_toNNReal _ (by positivity)
  rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hgamma,
    TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hsigma, dist_eq_norm, dist_eq_norm]
  by_cases hz : z ∈ Theta
  · simp only [compositeObj_def, shiftedCompositeObj, VariationalAnalysis.charIndicator_of_mem hz,
      add_zero, ← EReal.coe_add, ← EReal.coe_sub, EReal.coe_eq_coe_iff]
    rw [hgamma_coe, hsigma_coe]
    have hnorm : ‖(2 : ℝ) • x - z‖ ^ 2 = 4 * ‖x‖ ^ 2 - 4 * ⟪x, z⟫ + ‖z‖ ^ 2 := by
      rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg (by norm_num), real_inner_smul_left]
      ring
    rw [norm_sub_sq_real, hnorm]
    field_simp
    ring
  · rw [compositeObj_def, shiftedCompositeObj, VariationalAnalysis.charIndicator_of_notMem hz,
      EReal.coe_add_top, EReal.top_add_coe, EReal.coe_add_top, EReal.top_add_coe,
      EReal.top_sub_coe]

private lemma moreauObj_eq_shifted_envelope {M K S : ℕ} {Ω : Type*} [MeasureSpace Ω]
    {alpha sigmaSq : Fin K → ℝ} {P rho : ℝ}
    {H : EuclideanSpace ℝ (Fin S) → Ω → PrecoderSpace M K}
    {Theta : Set (EuclideanSpace ℝ (Fin S))}
    (hne : Theta.Nonempty) (hclosed : IsClosed Theta) (hconv : Convex ℝ Theta)
    (hcont : Continuous (firstStageObj alpha sigmaSq P H))
    (hwc : NonsmoothOptimization.IsWeaklyConvexOn rho Theta
      (fun theta ↦ -firstStageObj alpha sigmaSq P H theta))
    (hrho : 0 < rho) (x : EuclideanSpace ℝ (Fin S)) :
    moreauObj alpha sigmaSq P H Theta (2 * rho) x =
      TauCeti.moreauEnvelope (shiftedCompositeObj alpha sigmaSq P rho H Theta)
        (Real.toNNReal (1 / rho)) ((2 : ℝ) • x) - rho * ‖x‖ ^ 2 := by
  set ψ := shiftedCompositeObj alpha sigmaSq P rho H Theta
  set sigma : ℝ≥0 := Real.toNNReal (1 / rho)
  set c : ℝ := rho * ‖x‖ ^ 2
  have hsigma : 0 < sigma := Real.toNNReal_pos.2 (by positivity)
  have hmy : TauCeti.moreauYosida (compositeObj alpha sigmaSq P H Theta)
      (Real.toNNReal (1 / (2 * rho))) x =
      TauCeti.moreauYosida ψ sigma ((2 : ℝ) • x) - (c : EReal) := by
    rw [TauCeti.moreauYosida_eq_iInf, TauCeti.moreauYosida_eq_iInf]
    refine le_antisymm ?_ (le_iInf fun z ↦ ?_)
    · have hle_iInf : (⨅ w, compositeObj alpha sigmaSq P H Theta w +
          (edist x w ^ 2 / (2 * (Real.toNNReal (1 / (2 * rho)) : ℝ≥0∞)) : ℝ≥0∞)) + (c : EReal) ≤
          ⨅ w, ψ w + (edist ((2 : ℝ) • x) w ^ 2 / (2 * (sigma : ℝ≥0∞)) : ℝ≥0∞) := by
        refine le_iInf fun z ↦ ?_
        have hle := iInf_le (fun w ↦ compositeObj alpha sigmaSq P H Theta w +
          (edist x w ^ 2 / (2 * (Real.toNNReal (1 / (2 * rho)) : ℝ≥0∞)) : ℝ≥0∞)) z
        rw [compositeObj_penalized_eq_shifted hrho x z] at hle
        exact (add_le_add_left hle (c : EReal)).trans_eq EReal.sub_add_cancel
      have hsub := EReal.sub_le_sub hle_iInf (le_refl (c : EReal))
      rwa [show ∀ a : EReal, a + (c : EReal) - (c : EReal) = a from fun a ↦ by
        rw [sub_eq_add_neg, add_assoc, ← EReal.coe_neg, ← EReal.coe_add, add_neg_cancel,
          EReal.coe_zero, add_zero]] at hsub
    · rw [compositeObj_penalized_eq_shifted hrho x z]
      exact EReal.sub_le_sub
        (iInf_le (fun w ↦ ψ w + (edist ((2 : ℝ) • x) w ^ 2 / (2 * (sigma : ℝ≥0∞)) : ℝ≥0∞)) z)
        le_rfl
  rw [moreauObj_def, TauCeti.moreauEnvelope_def, hmy,
    ← TauCeti.coe_moreauEnvelope_eq_moreauYosida (shiftedCompositeObj_isProper hne)
      (shiftedCompositeObj_convexEpigraph hconv hwc)
      (shiftedCompositeObj_lowerSemicontinuous hclosed hcont) hsigma _,
    ← EReal.coe_sub, EReal.toReal_coe]

private lemma proximalMap_compositeObj_eq_shifted {M K S : ℕ} {Ω : Type*} [MeasureSpace Ω]
    {alpha sigmaSq : Fin K → ℝ} {P rho : ℝ}
    {H : EuclideanSpace ℝ (Fin S) → Ω → PrecoderSpace M K}
    {Theta : Set (EuclideanSpace ℝ (Fin S))}
    (hne : Theta.Nonempty) (hclosed : IsClosed Theta) (hconv : Convex ℝ Theta)
    (hcont : Continuous (firstStageObj alpha sigmaSq P H))
    (hwc : NonsmoothOptimization.IsWeaklyConvexOn rho Theta
      (fun theta ↦ -firstStageObj alpha sigmaSq P H theta))
    (hrho : 0 < rho) (x : EuclideanSpace ℝ (Fin S)) :
    TauCeti.proximalMap (compositeObj alpha sigmaSq P H Theta) (Real.toNNReal (1 / (2 * rho))) x =
      TauCeti.proximalMap (shiftedCompositeObj alpha sigmaSq P rho H Theta)
        (Real.toNNReal (1 / rho)) ((2 : ℝ) • x) := by
  set gamma : ℝ≥0 := Real.toNNReal (1 / (2 * rho))
  set sigma : ℝ≥0 := Real.toNNReal (1 / rho)
  set ψ := shiftedCompositeObj alpha sigmaSq P rho H Theta
  have hres : TauCeti.moreauYosidaResolvent (compositeObj alpha sigmaSq P H Theta) gamma x =
      TauCeti.moreauYosidaResolvent ψ sigma ((2 : ℝ) • x) := by
    ext p
    rw [TauCeti.mem_moreauYosidaResolvent_iff_isMinOn,
      TauCeti.mem_moreauYosidaResolvent_iff_isMinOn, isMinOn_univ_iff, isMinOn_univ_iff]
    refine forall_congr' fun z ↦ ?_
    rw [compositeObj_penalized_eq_shifted hrho x p, compositeObj_penalized_eq_shifted hrho x z]
    set c : EReal := ((rho * ‖x‖ ^ 2 : ℝ) : EReal)
    exact ⟨fun h ↦ by
        have h' := add_le_add_left h c
        rwa [EReal.sub_add_cancel, EReal.sub_add_cancel] at h',
      fun h ↦ EReal.sub_le_sub h le_rfl⟩
  obtain ⟨_, _, huniq, _, _, _⟩ :=
    existsUnique_proximal_compositeObj hne hclosed hconv hcont hwc hrho x
  exact huniq.unique (TauCeti.proximalMap_mem_of_nonempty huniq.exists)
    (by rw [hres]; exact TauCeti.proximalMap_mem_of_nonempty (hres ▸ huniq.exists))

/-- Fréchet differentiability and gradient formula
`∇ (moreauObj alpha sigmaSq P H Theta (2 * rho)) u = (2 * rho) • (u - prox u)` for the Moreau
envelope of the weakly convex composite objective. -/
theorem hasGradientAt_moreauObj {M K S : ℕ} {Ω : Type*} [MeasureSpace Ω]
    {alpha sigmaSq : Fin K → ℝ} {P rho : ℝ}
    {H : EuclideanSpace ℝ (Fin S) → Ω → PrecoderSpace M K}
    {Theta : Set (EuclideanSpace ℝ (Fin S))}
    (hne : Theta.Nonempty) (hclosed : IsClosed Theta) (hconv : Convex ℝ Theta)
    (hcont : Continuous (firstStageObj alpha sigmaSq P H))
    (hwc : NonsmoothOptimization.IsWeaklyConvexOn rho Theta
      (fun theta ↦ -firstStageObj alpha sigmaSq P H theta))
    (hrho : 0 < rho) (u : EuclideanSpace ℝ (Fin S)) :
    HasGradientAt (moreauObj alpha sigmaSq P H Theta (2 * rho))
      ((2 * rho) • (u - TauCeti.proximalMap (compositeObj alpha sigmaSq P H Theta)
        (Real.toNNReal (1 / (2 * rho))) u)) u := by
  set sigma : ℝ≥0 := Real.toNNReal (1 / rho)
  have hsigma : 0 < sigma := Real.toNNReal_pos.2 (by positivity)
  have hsigma_coe : (sigma : ℝ) = 1 / rho := Real.coe_toNNReal _ (by positivity)
  set ψ := shiftedCompositeObj alpha sigmaSq P rho H Theta
  have hcomp := (TauCeti.hasGradientAt_moreauEnvelope (shiftedCompositeObj_isProper hne)
    (shiftedCompositeObj_convexEpigraph hconv hwc)
    (shiftedCompositeObj_lowerSemicontinuous hclosed hcont) hsigma ((2 : ℝ) • u)).hasFDerivAt.comp
    u ((hasFDerivAt_id u).const_smul (2 : ℝ))
  have hquad : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin S) ↦ rho * ‖y‖ ^ 2)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin S)) ((2 * rho) • u)) u := by
    convert (hasStrictFDerivAt_norm_sq u).hasFDerivAt.const_mul rho using 1
    ext d
    simp only [InnerProductSpace.toDual_apply_apply, smul_apply,
      innerSL_apply_apply, real_inner_smul_left, smul_eq_mul]
    ring
  rw [show moreauObj alpha sigmaSq P H Theta (2 * rho) =
      (TauCeti.moreauEnvelope ψ sigma ∘ ((2 : ℝ) • ·)) -
        (fun y : EuclideanSpace ℝ (Fin S) ↦ rho * ‖y‖ ^ 2) from
      funext fun y ↦ moreauObj_eq_shifted_envelope hne hclosed hconv hcont hwc hrho y,
    hasGradientAt_iff_hasFDerivAt]
  convert hcomp.sub hquad using 1
  rw [proximalMap_compositeObj_eq_shifted hne hclosed hconv hcont hwc hrho u]
  set p := TauCeti.proximalMap ψ sigma ((2 : ℝ) • u)
  ext d
  simp only [sub_apply, ContinuousLinearMap.comp_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.id_apply, InnerProductSpace.toDual_apply_apply, real_inner_smul_left,
    real_inner_smul_right, inner_sub_left]
  rw [hsigma_coe, one_div, inv_inv]
  ring

/-- Squared gradient norm identity
`‖∇ (moreauObj alpha sigmaSq P H Theta (2 * rho)) u‖ ^ 2 = 4 * rho ^ 2 * ‖u - prox u‖ ^ 2`. -/
theorem norm_gradient_moreauObj_sq {M K S : ℕ} {Ω : Type*} [MeasureSpace Ω]
    {alpha sigmaSq : Fin K → ℝ} {P rho : ℝ}
    {H : EuclideanSpace ℝ (Fin S) → Ω → PrecoderSpace M K}
    {Theta : Set (EuclideanSpace ℝ (Fin S))}
    (hne : Theta.Nonempty) (hclosed : IsClosed Theta) (hconv : Convex ℝ Theta)
    (hcont : Continuous (firstStageObj alpha sigmaSq P H))
    (hwc : NonsmoothOptimization.IsWeaklyConvexOn rho Theta
      (fun theta ↦ -firstStageObj alpha sigmaSq P H theta))
    (hrho : 0 < rho) (u : EuclideanSpace ℝ (Fin S)) :
    ‖gradient (moreauObj alpha sigmaSq P H Theta (2 * rho)) u‖ ^ 2 =
      4 * rho ^ 2 *
        ‖u - TauCeti.proximalMap (compositeObj alpha sigmaSq P H Theta)
          (Real.toNNReal (1 / (2 * rho))) u‖ ^ 2 := by
  rw [(hasGradientAt_moreauObj hne hclosed hconv hcont hwc hrho u).gradient,
    norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

end MoreauGradient

/-! ### One-Step Moreau Descent and Exact-Gradient Proximal Inequality -/

section DescentInequalities

/-- Deterministic one-step projected ascent inequality for
`moreauObj alpha sigmaSq P H Theta (2 * rho)`: moving from `theta ∈ Theta` to
`Optimization.metricProj Theta (theta + eta • d)` changes the Moreau envelope by at most
`2 * rho * eta * ⟪d, theta - thetaHat⟫ + rho * eta ^ 2 * ‖d‖ ^ 2`. -/
theorem moreauObj_step_le {M K S : ℕ} {Ω : Type*} [MeasureSpace Ω]
    {alpha sigmaSq : Fin K → ℝ} {P rho : ℝ}
    {H : EuclideanSpace ℝ (Fin S) → Ω → PrecoderSpace M K}
    {Theta : Set (EuclideanSpace ℝ (Fin S))}
    (hclosed : IsClosed Theta) (hconv : Convex ℝ Theta)
    (hcont : Continuous (firstStageObj alpha sigmaSq P H))
    (hwc : NonsmoothOptimization.IsWeaklyConvexOn rho Theta
      (fun z ↦ -firstStageObj alpha sigmaSq P H z))
    (hrho : 0 < rho) {theta : EuclideanSpace ℝ (Fin S)} (htheta : theta ∈ Theta)
    (eta : ℝ) (d : EuclideanSpace ℝ (Fin S)) :
    let thetaNext := Optimization.metricProj Theta (theta + eta • d)
    let thetaHat :=
      TauCeti.proximalMap (compositeObj alpha sigmaSq P H Theta)
        (Real.toNNReal (1 / (2 * rho))) theta
    moreauObj alpha sigmaSq P H Theta (2 * rho) thetaNext -
        moreauObj alpha sigmaSq P H Theta (2 * rho) theta ≤
      2 * rho * eta * ⟪d, theta - thetaHat⟫ + rho * eta ^ 2 * ‖d‖ ^ 2 := by
  intro thetaNext thetaHat
  have hne : Theta.Nonempty := ⟨theta, htheta⟩
  obtain ⟨_, _, _, hhat_mem, heq_theta, _⟩ :=
    existsUnique_proximal_compositeObj hne hclosed hconv hcont hwc hrho theta
  obtain ⟨_, _, _, _, _, hle_next⟩ :=
    existsUnique_proximal_compositeObj hne hclosed hconv hcont hwc hrho thetaNext
  have hbound_next := hle_next thetaHat hhat_mem
  have hnonexp : ‖thetaNext - thetaHat‖ ≤ ‖(theta - thetaHat) + eta • d‖ := by
    have hlip := (Optimization.lipschitzWith_one_metricProj Theta).dist_le_mul
      (theta + eta • d) thetaHat
    rw [Optimization.metricProj_eq_self hhat_mem, dist_eq_norm, dist_eq_norm,
      NNReal.coe_one, one_mul] at hlip
    convert hlip using 2
    abel
  have hsq : ‖thetaNext - thetaHat‖ ^ 2 ≤
      ‖theta - thetaHat‖ ^ 2 + 2 * eta * ⟪d, theta - thetaHat⟫ + eta ^ 2 * ‖d‖ ^ 2 := by
    calc ‖thetaNext - thetaHat‖ ^ 2
        ≤ ‖(theta - thetaHat) + eta • d‖ ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hnonexp 2
      _ = ‖theta - thetaHat‖ ^ 2 + 2 * ⟪theta - thetaHat, eta • d⟫ + ‖eta • d‖ ^ 2 :=
          norm_add_sq_real (theta - thetaHat) (eta • d)
      _ = ‖theta - thetaHat‖ ^ 2 + 2 * eta * ⟪d, theta - thetaHat⟫ + eta ^ 2 * ‖d‖ ^ 2 := by
          rw [real_inner_smul_right, real_inner_comm (theta - thetaHat) d,
            norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
          ring
  have hmul := mul_le_mul_of_nonneg_left hsq hrho.le
  linarith

private lemma norm_convex_combo_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y : E) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    ‖a • x + b • y‖ ^ 2 = a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - a * b * ‖x - y‖ ^ 2 := by
  rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb,
    mul_pow, mul_pow, real_inner_smul_left, real_inner_smul_right, norm_sub_sq_real]
  conv_rhs => rw [← mul_one (a * ‖x‖ ^ 2), ← mul_one (b * ‖y‖ ^ 2), ← hab]
  ring

private lemma feasiblePrecoders_eq_closedBall {M K : ℕ} {P : ℝ} (hP : 0 ≤ P) :
    feasiblePrecoders M K P = Metric.closedBall (0 : PrecoderSpace M K) (Real.sqrt P) := by
  ext W
  simp only [mem_feasiblePrecoders_iff, Metric.mem_closedBall, dist_zero_right]
  refine ⟨fun hW ↦ Real.le_sqrt_of_sq_le hW, fun hW ↦ ?_⟩
  calc ‖W‖ ^ 2 ≤ Real.sqrt P ^ 2 := by gcongr
    _ = P := Real.sq_sqrt hP

private lemma sinr_nonneg {M K : ℕ} {sigmaSq : Fin K → ℝ} (hσ : ∀ k, 0 < sigmaSq k)
    (k : Fin K) (W H : PrecoderSpace M K) :
    0 ≤ sinr sigmaSq k W H := by
  rw [sinr_def]
  refine div_nonneg (sq_nonneg _) (le_of_lt ?_)
  exact add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (hσ k)

private lemma inner_receiverVec_eq_sum {M K : ℕ} (V₁ V₂ : PrecoderSpace M K) (k j : Fin K) :
    inner ℂ (receiverVec V₂ k) (receiverVec V₁ j) =
      ∑ m : Fin M, star (V₂ (k, m)) * V₁ (j, m) := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp [mul_comm]

private noncomputable def coordCLM {M K : ℕ} (idx : Fin K × Fin M) :
    PrecoderSpace M K →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun V ↦ V idx
      map_add' := fun V₁ V₂ ↦ by simp
      map_smul' := fun r V ↦ by simp }

private noncomputable def conjCoordCLM {M K : ℕ} (idx : Fin K × Fin M) :
    PrecoderSpace M K →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun V ↦ star (V idx)
      map_add' := fun V₁ V₂ ↦ by simp
      map_smul' := fun r V ↦ by simp [Complex.conj_ofReal] }

private lemma contDiff_receiverInnerNormSq (M : ℕ) {K : ℕ} (k j : Fin K) :
    ContDiff ℝ ⊤ (fun p : PrecoderSpace M K × PrecoderSpace M K ↦
      ‖inner ℂ (receiverVec p.2 k) (receiverVec p.1 j)‖ ^ 2) := by
  have hinner : ContDiff ℝ ⊤ (fun p : PrecoderSpace M K × PrecoderSpace M K ↦
      inner ℂ (receiverVec p.2 k) (receiverVec p.1 j)) := by
    have hsum : ContDiff ℝ ⊤ (fun p : PrecoderSpace M K × PrecoderSpace M K ↦
        ∑ m : Fin M, star (p.2 (k, m)) * p.1 (j, m)) := by
      refine ContDiff.sum fun m _ ↦ ?_
      have hL : ContDiff ℝ ⊤
          (fun p : PrecoderSpace M K × PrecoderSpace M K ↦ star (p.2 (k, m))) :=
        (conjCoordCLM (k, m)).contDiff.comp
          (ContinuousLinearMap.snd ℝ (PrecoderSpace M K) (PrecoderSpace M K)).contDiff
      have hR : ContDiff ℝ ⊤
          (fun p : PrecoderSpace M K × PrecoderSpace M K ↦ p.1 (j, m)) :=
        (coordCLM (j, m)).contDiff.comp
          (ContinuousLinearMap.fst ℝ (PrecoderSpace M K) (PrecoderSpace M K)).contDiff
      exact hL.mul hR
    simpa only [inner_receiverVec_eq_sum] using hsum
  have hre : ContDiff ℝ ⊤ (fun p : PrecoderSpace M K × PrecoderSpace M K ↦
      (inner ℂ (receiverVec p.2 k) (receiverVec p.1 j)).re ^ 2) :=
    (Complex.reCLM.contDiff.comp hinner).pow 2
  have him : ContDiff ℝ ⊤ (fun p : PrecoderSpace M K × PrecoderSpace M K ↦
      (inner ℂ (receiverVec p.2 k) (receiverVec p.1 j)).im ^ 2) :=
    (Complex.imCLM.contDiff.comp hinner).pow 2
  have hsq : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z ↦ by
    rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]
  simpa only [hsq] using hre.add him

private lemma contDiff_sinr (M : ℕ) {K : ℕ} {sigmaSq : Fin K → ℝ} (hσ : ∀ k, 0 < sigmaSq k)
    (k : Fin K) :
    ContDiff ℝ ⊤ (fun p : PrecoderSpace M K × PrecoderSpace M K ↦ sinr sigmaSq k p.1 p.2) := by
  have hnum : ContDiff ℝ ⊤ (fun p : PrecoderSpace M K × PrecoderSpace M K ↦
      ‖inner ℂ (receiverVec p.2 k) (receiverVec p.1 k)‖ ^ 2) :=
    contDiff_receiverInnerNormSq M k k
  have hden : ContDiff ℝ ⊤ (fun p : PrecoderSpace M K × PrecoderSpace M K ↦
      (∑ j ∈ Finset.univ.erase k,
        ‖inner ℂ (receiverVec p.2 k) (receiverVec p.1 j)‖ ^ 2) + sigmaSq k) :=
    (ContDiff.sum fun j _ ↦ contDiff_receiverInnerNormSq M k j).add contDiff_const
  have hden_ne : ∀ p : PrecoderSpace M K × PrecoderSpace M K,
      (∑ j ∈ Finset.univ.erase k,
        ‖inner ℂ (receiverVec p.2 k) (receiverVec p.1 j)‖ ^ 2) + sigmaSq k ≠ 0 := fun p ↦
    ne_of_gt (add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (hσ k))
  have hquot : ContDiff ℝ ⊤ (fun p : PrecoderSpace M K × PrecoderSpace M K ↦
      ‖inner ℂ (receiverVec p.2 k) (receiverVec p.1 k)‖ ^ 2 *
        ((∑ j ∈ Finset.univ.erase k,
          ‖inner ℂ (receiverVec p.2 k) (receiverVec p.1 j)‖ ^ 2) + sigmaSq k)⁻¹) :=
    hnum.mul (hden.inv hden_ne)
  simpa only [sinr_def, div_eq_mul_inv] using hquot

private lemma contDiff_weightedSumrate (M : ℕ) {K : ℕ} (alpha : Fin K → ℝ)
    {sigmaSq : Fin K → ℝ} (hσ : ∀ k, 0 < sigmaSq k) :
    ContDiff ℝ ⊤
      (fun p : PrecoderSpace M K × PrecoderSpace M K ↦ weightedSumrate alpha sigmaSq p.1 p.2) := by
  have hsum : ContDiff ℝ ⊤ (fun p : PrecoderSpace M K × PrecoderSpace M K ↦
      ∑ k : Fin K, alpha k * (Real.log (1 + sinr sigmaSq k p.1 p.2) / Real.log 2)) := by
    refine ContDiff.sum fun k _ ↦ ?_
    have h1 : ContDiff ℝ ⊤ (fun p : PrecoderSpace M K × PrecoderSpace M K ↦
        1 + sinr sigmaSq k p.1 p.2) :=
      contDiff_const.add (contDiff_sinr M hσ k)
    have h1_ne : ∀ p : PrecoderSpace M K × PrecoderSpace M K,
        1 + sinr sigmaSq k p.1 p.2 ≠ 0 := fun p ↦
      ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one (sinr_nonneg hσ k p.1 p.2))
    exact contDiff_const.mul ((h1.log h1_ne).div_const (Real.log 2))
  simpa only [weightedSumrate_def] using hsum

attribute [local irreducible] weightedSumrate sinr receiverVec

private lemma continuous_weightedSumrate_left (M : ℕ) {K : ℕ} (alpha : Fin K → ℝ)
    {sigmaSq : Fin K → ℝ} (hσ : ∀ k, 0 < sigmaSq k) (H : PrecoderSpace M K) :
    Continuous (fun W ↦ weightedSumrate alpha sigmaSq W H) :=
  (contDiff_weightedSumrate M alpha hσ).continuous.comp (continuous_id.prodMk continuous_const)

private lemma differentiable_weightedSumrate_right (M : ℕ) {K : ℕ} (alpha : Fin K → ℝ)
    {sigmaSq : Fin K → ℝ} (hσ : ∀ k, 0 < sigmaSq k) (W : PrecoderSpace M K) :
    Differentiable ℝ (fun z ↦ weightedSumrate alpha sigmaSq W z) :=
  ((contDiff_weightedSumrate M alpha hσ).differentiable (by simp)).comp
    ((differentiable_const W).prodMk differentiable_id)

private lemma nonempty_secondStageArgmax {M K : ℕ} (alpha : Fin K → ℝ)
    {sigmaSq : Fin K → ℝ} (hσ : ∀ k, 0 < sigmaSq k) {P : ℝ} (hP : 0 ≤ P)
    (H : PrecoderSpace M K) :
    (secondStageArgmax alpha sigmaSq P H).Nonempty := by
  have hcomp : IsCompact (feasiblePrecoders M K P) := by
    rw [feasiblePrecoders_eq_closedBall hP]
    exact isCompact_closedBall 0 (Real.sqrt P)
  have hne : (feasiblePrecoders M K P).Nonempty := ⟨0, by simp [mem_feasiblePrecoders_iff, hP]⟩
  obtain ⟨Wstar, hW, hmax⟩ :=
    hcomp.exists_isMaxOn hne (continuous_weightedSumrate_left M alpha hσ H).continuousOn
  exact ⟨Wstar, mem_secondStageArgmax_iff.mpr ⟨hW, hmax⟩⟩

private lemma isCompact_secondStageArgmax {M K : ℕ} (alpha : Fin K → ℝ)
    {sigmaSq : Fin K → ℝ} (hσ : ∀ k, 0 < sigmaSq k) {P : ℝ} (hP : 0 ≤ P)
    (H : PrecoderSpace M K) :
    IsCompact (secondStageArgmax alpha sigmaSq P H) := by
  have hcomp : IsCompact (feasiblePrecoders M K P) := by
    rw [feasiblePrecoders_eq_closedBall hP]
    exact isCompact_closedBall 0 (Real.sqrt P)
  have hcont := continuous_weightedSumrate_left M alpha hσ H
  have heq : secondStageArgmax alpha sigmaSq P H =
      feasiblePrecoders M K P ∩
        ⋂ W' ∈ feasiblePrecoders M K P,
          {W | weightedSumrate alpha sigmaSq W' H ≤ weightedSumrate alpha sigmaSq W H} := by
    ext W
    simp [mem_secondStageArgmax_iff, IsMaxOn, IsMaxFilter]
  rw [heq]
  refine hcomp.inter_right ?_
  exact isClosed_biInter fun W' _ ↦ isClosed_le continuous_const hcont

private lemma abs_weightedSumrate_sub_sub_le {M K : ℕ} (alpha : Fin K → ℝ)
    {sigmaSq : Fin K → ℝ} (hσ : ∀ k, 0 < sigmaSq k) {P BH LFW : ℝ}
    (hF_grad_diff : ∀ W ∈ feasiblePrecoders M K P, ∀ W' ∈ feasiblePrecoders M K P,
      ∀ H' ∈ Metric.closedBall (0 : PrecoderSpace M K) BH,
        ‖fderiv ℝ (fun z ↦ weightedSumrate alpha sigmaSq W z) H' -
          fderiv ℝ (fun z ↦ weightedSumrate alpha sigmaSq W' z) H'‖ ≤ LFW * ‖W - W'‖)
    {W₁ W₂ : PrecoderSpace M K}
    (hW₁ : W₁ ∈ feasiblePrecoders M K P) (hW₂ : W₂ ∈ feasiblePrecoders M K P)
    {H₁ H₂ : PrecoderSpace M K}
    (hH₁ : H₁ ∈ Metric.closedBall (0 : PrecoderSpace M K) BH)
    (hH₂ : H₂ ∈ Metric.closedBall (0 : PrecoderSpace M K) BH) :
    |(weightedSumrate alpha sigmaSq W₁ H₁ - weightedSumrate alpha sigmaSq W₁ H₂) -
      (weightedSumrate alpha sigmaSq W₂ H₁ - weightedSumrate alpha sigmaSq W₂ H₂)| ≤
      LFW * ‖W₁ - W₂‖ * ‖H₁ - H₂‖ := by
  let ψ : PrecoderSpace M K → ℝ :=
    fun z ↦ weightedSumrate alpha sigmaSq W₁ z - weightedSumrate alpha sigmaSq W₂ z
  have hdiff₁ := differentiable_weightedSumrate_right M alpha hσ W₁
  have hdiff₂ := differentiable_weightedSumrate_right M alpha hσ W₂
  have hψ_diff : ∀ z ∈ Metric.closedBall (0 : PrecoderSpace M K) BH,
      DifferentiableAt ℝ ψ z := fun z _ ↦ (hdiff₁ z).sub (hdiff₂ z)
  have hψ_bd : ∀ z ∈ Metric.closedBall (0 : PrecoderSpace M K) BH,
      ‖fderiv ℝ ψ z‖ ≤ LFW * ‖W₁ - W₂‖ := fun z hz ↦ by
    have hf : fderiv ℝ ψ z =
        fderiv ℝ (fun y ↦ weightedSumrate alpha sigmaSq W₁ y) z -
          fderiv ℝ (fun y ↦ weightedSumrate alpha sigmaSq W₂ y) z := by
      dsimp only [ψ]
      rw [← Pi.sub_def, fderiv_sub (hdiff₁ z) (hdiff₂ z)]
    rw [hf]
    exact hF_grad_diff W₁ hW₁ W₂ hW₂ z hz
  have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le
    hψ_diff hψ_bd (convex_closedBall (0 : PrecoderSpace M K) BH) hH₂ hH₁
  rw [Real.norm_eq_abs] at hmv
  have heq : ψ H₁ - ψ H₂ =
      (weightedSumrate alpha sigmaSq W₁ H₁ - weightedSumrate alpha sigmaSq W₁ H₂) -
        (weightedSumrate alpha sigmaSq W₂ H₁ - weightedSumrate alpha sigmaSq W₂ H₂) := by
    dsimp only [ψ]
    ring
  rwa [← heq]

/-- Pointwise second-stage optimal value directional increment bound under the on-`Theta`
Łojasiewicz inequality (`1 / 2 ≤ xi`) and channel regularity. -/
theorem pointwise_secondStageVal_sub_le {M K S : ℕ} {Ω : Type*}
    {alpha sigmaSq : Fin K → ℝ} (hσ : ∀ k, 0 < sigmaSq k)
    {P : ℝ} (hP : 0 ≤ P)
    {H : EuclideanSpace ℝ (Fin S) → Ω → PrecoderSpace M K}
    {C : PrecoderSpace M K → ℝ} {xi CH BH LH L1 LFW : ℝ}
    (hLH : 0 < LH) (hLFW : 0 < LFW) (hxi : 1 / 2 ≤ xi)
    (hF_grad_diff : ∀ W ∈ feasiblePrecoders M K P, ∀ W' ∈ feasiblePrecoders M K P,
      ∀ H' ∈ Metric.closedBall (0 : PrecoderSpace M K) BH,
        ‖fderiv ℝ (fun z ↦ weightedSumrate alpha sigmaSq W z) H' -
          fderiv ℝ (fun z ↦ weightedSumrate alpha sigmaSq W' z) H'‖ ≤ LFW * ‖W - W'‖)
    {omega : Ω}
    (hHc2 : ContDiff ℝ 2 (fun z ↦ H z omega))
    (hHbd : ∀ z, ‖H z omega‖ ≤ BH)
    (hHlip : LipschitzWith (Real.toNNReal LH) (fun z ↦ H z omega))
    (hcomp_lip : ∀ W ∈ feasiblePrecoders M K P, ∀ z₁ z₂,
      ‖fderiv ℝ (fun z ↦ weightedSumrate alpha sigmaSq W (H z omega)) z₁ -
        fderiv ℝ (fun z ↦ weightedSumrate alpha sigmaSq W (H z omega)) z₂‖ ≤ L1 * ‖z₁ - z₂‖)
    {theta thetaHat : EuclideanSpace ℝ (Fin S)}
    {Wstar_om : PrecoderSpace M K} {gStar_om : EuclideanSpace ℝ (Fin S)}
    (hWstar_arg : Wstar_om ∈ secondStageArgmax alpha sigmaSq P (H theta omega))
    (hgStar_eq : gStar_om = (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin S))).symm
      (fderiv ℝ (fun y ↦ weightedSumrate alpha sigmaSq Wstar_om (H y omega)) theta))
    {t : ℝ} (ht_pos : 0 < t) (ht_le : t ≤ 1)
    (hC_nn : 0 ≤ C (H ((1 - t) • theta + t • thetaHat) omega))
    (hC_le : C (H ((1 - t) • theta + t • thetaHat) omega) ≤ CH)
    (hloj_z : ∀ W ∈ feasiblePrecoders M K P,
      Metric.infDist W (secondStageArgmax alpha sigmaSq P
        (H ((1 - t) • theta + t • thetaHat) omega)) ≤
        C (H ((1 - t) • theta + t • thetaHat) omega) *
          (secondStageVal alpha sigmaSq P (H ((1 - t) • theta + t • thetaHat) omega) -
            weightedSumrate alpha sigmaSq W (H ((1 - t) • theta + t • thetaHat) omega)) ^ xi) :
    let z := (1 - t) • theta + t • thetaHat
    let M_Δ := LFW * LH * ‖theta - thetaHat‖ * (2 * Real.sqrt P)
    let C_W := (CH * M_Δ ^ (xi - 1 / 2)) ^ 2 * LFW * LH
    secondStageVal alpha sigmaSq P (H z omega) -
        secondStageVal alpha sigmaSq P (H theta omega) ≤
      -t * ⟪gStar_om, theta - thetaHat⟫ +
        (LFW * LH * C_W + L1 / 2) * ‖theta - thetaHat‖ ^ 2 * t ^ 2 := by
  intro z M_Δ C_W
  obtain ⟨hWstar_mem, hWstar_max⟩ := mem_secondStageArgmax_iff.mp hWstar_arg
  obtain ⟨Wt, hWt_arg, hWt_dist⟩ :=
    (isCompact_secondStageArgmax alpha hσ hP (H z omega)).exists_infDist_eq_dist
      (nonempty_secondStageArgmax alpha hσ hP (H z omega)) Wstar_om
  obtain ⟨hWt_mem, hWt_max⟩ := mem_secondStageArgmax_iff.mp hWt_arg
  set d : ℝ := ‖Wt - Wstar_om‖
  have hd_eq : Metric.infDist Wstar_om (secondStageArgmax alpha sigmaSq P (H z omega)) = d := by
    rw [hWt_dist, dist_eq_norm, norm_sub_rev]
  have hz_sub : z - theta = (-t) • (theta - thetaHat) := by
    dsimp only [z]
    module
  have hnorm_z_sub : ‖z - theta‖ = t * ‖theta - thetaHat‖ := by
    rw [hz_sub, norm_smul, norm_neg, Real.norm_of_nonneg ht_pos.le]
  have hH_dist : ‖H z omega - H theta omega‖ ≤ LH * (t * ‖theta - thetaHat‖) := by
    have h0 := hHlip.dist_le_mul z theta
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hLH.le, hnorm_z_sub] at h0
    exact h0
  set Δ : ℝ := secondStageVal alpha sigmaSq P (H z omega) -
    weightedSumrate alpha sigmaSq Wstar_om (H z omega)
  have hval_z : secondStageVal alpha sigmaSq P (H z omega) =
      weightedSumrate alpha sigmaSq Wt (H z omega) :=
    secondStageVal_eq_of_isMaxOn hWt_mem hWt_max
  have hΔ_nn : 0 ≤ Δ := by
    dsimp only [Δ]
    rw [hval_z]
    exact sub_nonneg.mpr (hWt_max hWstar_mem)
  have hF_theta_le : weightedSumrate alpha sigmaSq Wt (H theta omega) ≤
      weightedSumrate alpha sigmaSq Wstar_om (H theta omega) :=
    hWstar_max hWt_mem
  have hΔ_le_sub : Δ ≤
      (weightedSumrate alpha sigmaSq Wt (H z omega) -
        weightedSumrate alpha sigmaSq Wt (H theta omega)) -
      (weightedSumrate alpha sigmaSq Wstar_om (H z omega) -
        weightedSumrate alpha sigmaSq Wstar_om (H theta omega)) := by
    dsimp only [Δ]
    rw [hval_z]
    linarith
  have hΔ_le_prod : Δ ≤ LFW * LH * ‖theta - thetaHat‖ * t * d := by
    calc Δ ≤ |(weightedSumrate alpha sigmaSq Wt (H z omega) -
                weightedSumrate alpha sigmaSq Wt (H theta omega)) -
              (weightedSumrate alpha sigmaSq Wstar_om (H z omega) -
                weightedSumrate alpha sigmaSq Wstar_om (H theta omega))| :=
          hΔ_le_sub.trans (le_abs_self _)
      _ ≤ LFW * ‖Wt - Wstar_om‖ * ‖H z omega - H theta omega‖ :=
          abs_weightedSumrate_sub_sub_le alpha hσ hF_grad_diff hWt_mem hWstar_mem
            (mem_closedBall_zero_iff.mpr (hHbd z)) (mem_closedBall_zero_iff.mpr (hHbd theta))
      _ ≤ LFW * d * (LH * (t * ‖theta - thetaHat‖)) := by
          gcongr
      _ = LFW * LH * ‖theta - thetaHat‖ * t * d := by ring
  have hd_le_P : d ≤ 2 * Real.sqrt P := by
    calc d = ‖Wt - Wstar_om‖ := rfl
      _ ≤ ‖Wt‖ + ‖Wstar_om‖ := norm_sub_le _ _
      _ ≤ Real.sqrt P + Real.sqrt P :=
          add_le_add (Real.le_sqrt_of_sq_le hWt_mem) (Real.le_sqrt_of_sq_le hWstar_mem)
      _ = 2 * Real.sqrt P := by ring
  have hΔ_le_M : Δ ≤ M_Δ := by
    calc Δ ≤ LFW * LH * ‖theta - thetaHat‖ * t * d := hΔ_le_prod
      _ ≤ LFW * LH * ‖theta - thetaHat‖ * 1 * (2 * Real.sqrt P) := by
          gcongr
      _ = M_Δ := by dsimp only [M_Δ]; ring
  have hCW_nn : 0 ≤ C_W := by
    dsimp only [C_W]
    exact mul_nonneg (mul_nonneg (sq_nonneg _) hLFW.le) hLH.le
  have hd_bound : d ≤ C_W * t * ‖theta - thetaHat‖ := by
    have hd_loj := hloj_z Wstar_om hWstar_mem
    rw [hd_eq] at hd_loj
    change d ≤ C (H z omega) * Δ ^ xi at hd_loj
    rcases eq_or_lt_of_le hΔ_nn with hΔ0 | hΔ_pos
    · have hxi_ne : xi ≠ 0 := by linarith
      rw [← hΔ0, Real.zero_rpow hxi_ne, mul_zero] at hd_loj
      exact hd_loj.trans (mul_nonneg (mul_nonneg hCW_nn ht_pos.le) (norm_nonneg _))
    · have hM_pos : 0 < M_Δ := lt_of_lt_of_le hΔ_pos hΔ_le_M
      have hxi_sub_nn : 0 ≤ xi - 1 / 2 := sub_nonneg.mpr hxi
      have hrpow_le : Δ ^ xi ≤ Real.sqrt Δ * M_Δ ^ (xi - 1 / 2) := by
        have hxi_eq : xi = 1 / 2 + (xi - 1 / 2) := by ring
        conv_lhs => rw [hxi_eq, Real.rpow_add hΔ_pos, ← Real.sqrt_eq_rpow]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow hΔ_pos.le hΔ_le_M hxi_sub_nn) (Real.sqrt_nonneg _)
      have hCH_nn : 0 ≤ CH := hC_nn.trans hC_le
      have hcoef_nn : 0 ≤ CH * M_Δ ^ (xi - 1 / 2) :=
        mul_nonneg hCH_nn (Real.rpow_nonneg hM_pos.le _)
      have hd_sqrt : d ≤ (CH * M_Δ ^ (xi - 1 / 2)) *
          Real.sqrt (LFW * LH * ‖theta - thetaHat‖ * t * d) := by
        calc d ≤ C (H z omega) * Δ ^ xi := hd_loj
          _ ≤ CH * (Real.sqrt Δ * M_Δ ^ (xi - 1 / 2)) :=
              mul_le_mul hC_le hrpow_le (Real.rpow_nonneg hΔ_pos.le _) hCH_nn
          _ = (CH * M_Δ ^ (xi - 1 / 2)) * Real.sqrt Δ := by ring
          _ ≤ (CH * M_Δ ^ (xi - 1 / 2)) *
                Real.sqrt (LFW * LH * ‖theta - thetaHat‖ * t * d) :=
              mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hΔ_le_prod) hcoef_nn
      have hd_sq : d ^ 2 ≤ (C_W * t * ‖theta - thetaHat‖) * d := by
        calc d ^ 2 ≤ ((CH * M_Δ ^ (xi - 1 / 2)) *
                Real.sqrt (LFW * LH * ‖theta - thetaHat‖ * t * d)) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) hd_sqrt 2
          _ = (CH * M_Δ ^ (xi - 1 / 2)) ^ 2 *
                (Real.sqrt (LFW * LH * ‖theta - thetaHat‖ * t * d)) ^ 2 := by ring
          _ = (CH * M_Δ ^ (xi - 1 / 2)) ^ 2 * (LFW * LH * ‖theta - thetaHat‖ * t * d) := by
              rw [Real.sq_sqrt (by positivity)]
          _ = (C_W * t * ‖theta - thetaHat‖) * d := by dsimp only [C_W]; ring
      rw [sq] at hd_sq
      rcases eq_or_lt_of_le (norm_nonneg (Wt - Wstar_om)) with hd0 | hd_pos
      · exact hd0.symm.trans_le (mul_nonneg (mul_nonneg hCW_nn ht_pos.le) (norm_nonneg _))
      · exact le_of_mul_le_mul_right hd_sq hd_pos
  let gt : EuclideanSpace ℝ (Fin S) → EuclideanSpace ℝ (Fin S) := fun y ↦
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin S))).symm
      (fderiv ℝ (fun u ↦ weightedSumrate alpha sigmaSq Wt (H u omega)) y)
  have hgt_grad : ∀ y, HasGradientAt
      (fun u ↦ weightedSumrate alpha sigmaSq Wt (H u omega)) (gt y) y := fun y ↦ by
    have hF_diff : DifferentiableAt ℝ
        (fun z' ↦ weightedSumrate alpha sigmaSq Wt z') (H y omega) :=
      differentiable_weightedSumrate_right M alpha hσ Wt (H y omega)
    have hH_diff : DifferentiableAt ℝ (fun u ↦ H u omega) y :=
      (hHc2.differentiable (by decide)) y
    have hcomp : (fun u ↦ weightedSumrate alpha sigmaSq Wt (H u omega)) =
        (fun z' ↦ weightedSumrate alpha sigmaSq Wt z') ∘ (fun u ↦ H u omega) := rfl
    rw [hasGradientAt_iff_hasFDerivAt, LinearIsometryEquiv.apply_symm_apply, hcomp]
    exact (hF_diff.comp y hH_diff).hasFDerivAt
  have hH_diff_theta : DifferentiableAt ℝ (fun u ↦ H u omega) theta :=
    (hHc2.differentiable (by decide)) theta
  have hF_Wt_diff : DifferentiableAt ℝ
      (fun z' ↦ weightedSumrate alpha sigmaSq Wt z') (H theta omega) :=
    differentiable_weightedSumrate_right M alpha hσ Wt (H theta omega)
  have hF_Ws_diff : DifferentiableAt ℝ
      (fun z' ↦ weightedSumrate alpha sigmaSq Wstar_om z') (H theta omega) :=
    differentiable_weightedSumrate_right M alpha hσ Wstar_om (H theta omega)
  have hfderiv_Wt : fderiv ℝ (fun u ↦ weightedSumrate alpha sigmaSq Wt (H u omega)) theta =
      (fderiv ℝ (fun z' ↦ weightedSumrate alpha sigmaSq Wt z') (H theta omega)).comp
        (fderiv ℝ (fun u ↦ H u omega) theta) := by
    have hcomp : (fun u ↦ weightedSumrate alpha sigmaSq Wt (H u omega)) =
        (fun z' ↦ weightedSumrate alpha sigmaSq Wt z') ∘ (fun u ↦ H u omega) := rfl
    rw [hcomp, fderiv_comp theta hF_Wt_diff hH_diff_theta]
  have hfderiv_Ws :
      fderiv ℝ (fun u ↦ weightedSumrate alpha sigmaSq Wstar_om (H u omega)) theta =
      (fderiv ℝ (fun z' ↦ weightedSumrate alpha sigmaSq Wstar_om z') (H theta omega)).comp
        (fderiv ℝ (fun u ↦ H u omega) theta) := by
    have hcomp : (fun u ↦ weightedSumrate alpha sigmaSq Wstar_om (H u omega)) =
        (fun z' ↦ weightedSumrate alpha sigmaSq Wstar_om z') ∘ (fun u ↦ H u omega) := rfl
    rw [hcomp, fderiv_comp theta hF_Ws_diff hH_diff_theta]
  have hH_fderiv_bd : ‖fderiv ℝ (fun u ↦ H u omega) theta‖ ≤ LH :=
    (norm_fderiv_le_of_lipschitz ℝ hHlip).trans_eq (Real.coe_toNNReal LH hLH.le)
  have hgrad_diff : ‖gt theta - gStar_om‖ ≤ LFW * LH * C_W * t * ‖theta - thetaHat‖ := by
    dsimp only [gt]
    rw [hgStar_eq, ← map_sub, LinearIsometryEquiv.norm_map, hfderiv_Wt, hfderiv_Ws,
      ← ContinuousLinearMap.sub_comp]
    calc ‖(fderiv ℝ (fun z' ↦ weightedSumrate alpha sigmaSq Wt z') (H theta omega) -
            fderiv ℝ (fun z' ↦ weightedSumrate alpha sigmaSq Wstar_om z') (H theta omega)).comp
            (fderiv ℝ (fun u ↦ H u omega) theta)‖
        ≤ ‖fderiv ℝ (fun z' ↦ weightedSumrate alpha sigmaSq Wt z') (H theta omega) -
            fderiv ℝ (fun z' ↦ weightedSumrate alpha sigmaSq Wstar_om z') (H theta omega)‖ *
            ‖fderiv ℝ (fun u ↦ H u omega) theta‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (LFW * d) * LH :=
          mul_le_mul
            (hF_grad_diff Wt hWt_mem Wstar_om hWstar_mem (H theta omega)
              (mem_closedBall_zero_iff.mpr (hHbd theta)))
            hH_fderiv_bd (norm_nonneg _) (mul_nonneg hLFW.le (norm_nonneg _))
      _ ≤ (LFW * (C_W * t * ‖theta - thetaHat‖)) * LH := by
          gcongr
      _ = LFW * LH * C_W * t * ‖theta - thetaHat‖ := by ring
  have hgt_lip : ∀ y₁ y₂, ‖gt y₁ - gt y₂‖ ≤ L1 * ‖y₁ - y₂‖ := fun y₁ y₂ ↦ by
    dsimp only [gt]
    rw [← map_sub, LinearIsometryEquiv.norm_map]
    exact hcomp_lip Wt hWt_mem y₁ y₂
  have hdesc := sub_le_inner_add_half_norm_sq_of_lipschitz_grad hgt_grad hgt_lip theta z
  have htheta_sub_z : theta - z = t • (theta - thetaHat) := by
    dsimp only [z]
    module
  rw [htheta_sub_z, real_inner_smul_right,
    norm_smul, Real.norm_of_nonneg ht_pos.le, mul_pow] at hdesc
  have hinner_split : -⟪gt theta, theta - thetaHat⟫ =
      -⟪gStar_om, theta - thetaHat⟫ - ⟪gt theta - gStar_om, theta - thetaHat⟫ := by
    rw [inner_sub_left]
    ring
  have hinner_err : -⟪gt theta - gStar_om, theta - thetaHat⟫ ≤
      LFW * LH * C_W * t * ‖theta - thetaHat‖ ^ 2 := by
    calc -⟪gt theta - gStar_om, theta - thetaHat⟫
        ≤ ‖-(gt theta - gStar_om)‖ * ‖theta - thetaHat‖ := by
          rw [← inner_neg_left]
          exact real_inner_le_norm _ _
      _ = ‖gt theta - gStar_om‖ * ‖theta - thetaHat‖ := by rw [norm_neg]
      _ ≤ (LFW * LH * C_W * t * ‖theta - thetaHat‖) * ‖theta - thetaHat‖ :=
          mul_le_mul_of_nonneg_right hgrad_diff (norm_nonneg _)
      _ = LFW * LH * C_W * t * ‖theta - thetaHat‖ ^ 2 := by ring
  have hval_theta : weightedSumrate alpha sigmaSq Wt (H theta omega) ≤
      secondStageVal alpha sigmaSq P (H theta omega) := by
    rw [secondStageVal_eq_of_isMaxOn hWstar_mem hWstar_max]
    exact hWstar_max hWt_mem
  have hmul_err : -(t * ⟪gt theta, theta - thetaHat⟫) ≤
      -t * ⟪gStar_om, theta - thetaHat⟫ +
        LFW * LH * C_W * ‖theta - thetaHat‖ ^ 2 * t ^ 2 := by
    rw [← mul_neg, hinner_split]
    have hmul := mul_le_mul_of_nonneg_left hinner_err ht_pos.le
    linarith [show t * (-⟪gStar_om, theta - thetaHat⟫ - ⟪gt theta - gStar_om, theta - thetaHat⟫) =
        -t * ⟪gStar_om, theta - thetaHat⟫ + t * (-⟪gt theta - gStar_om, theta - thetaHat⟫) by
      ring,
      show t * (LFW * LH * C_W * t * ‖theta - thetaHat‖ ^ 2) =
        LFW * LH * C_W * ‖theta - thetaHat‖ ^ 2 * t ^ 2 by ring]
  rw [hval_z]
  linarith [show (LFW * LH * C_W + L1 / 2) * ‖theta - thetaHat‖ ^ 2 * t ^ 2 =
    LFW * LH * C_W * ‖theta - thetaHat‖ ^ 2 * t ^ 2 +
      (L1 / 2) * (t ^ 2 * ‖theta - thetaHat‖ ^ 2) by ring]

/-- Sharp variational proximal inner-product inequality for an a.e. optimal second-stage precoder
`Wstar` under `IsWeaklyConvexOn rho Theta (-firstStageObj ...)` and the on-`Theta` Łojasiewicz
property with exponent `1 / 2 ≤ xi`:
`⟪∫ ω, gStar ω, theta - thetaHat⟫ ≤ -(rho / 2) * ‖theta - thetaHat‖ ^ 2`. -/
theorem inner_exact_grad_sub_prox_le {M K S : ℕ} {Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (volume : Measure Ω)]
    {alpha sigmaSq : Fin K → ℝ} (hσ : ∀ k, 0 < sigmaSq k)
    {P rho : ℝ} (hP : 0 ≤ P) (hrho : 0 < rho)
    {H : EuclideanSpace ℝ (Fin S) → Ω → PrecoderSpace M K}
    {Theta : Set (EuclideanSpace ℝ (Fin S))}
    (hclosed : IsClosed Theta) (hconv : Convex ℝ Theta)
    (hcont : Continuous (firstStageObj alpha sigmaSq P H))
    (hwc : NonsmoothOptimization.IsWeaklyConvexOn rho Theta
      (fun z ↦ -firstStageObj alpha sigmaSq P H z))
    {C : PrecoderSpace M K → ℝ} {xi CH BH LH L1 LFW : ℝ}
    (hLH : 0 < LH) (hLFW : 0 < LFW)
    (hloj : HasLojasiewiczPropertyOn alpha sigmaSq P H Theta C xi)
    (hxi : 1 / 2 ≤ xi)
    (hC_bd : ∀ z ∈ Theta, ∀ᵐ omega, C (H z omega) ≤ CH)
    (hint_val : ∀ z ∈ Theta, Integrable (fun omega ↦ secondStageVal alpha sigmaSq P (H z omega)))
    (hH_ae : ∀ᵐ omega,
      ContDiff ℝ 2 (fun z ↦ H z omega) ∧
      (∀ z, ‖H z omega‖ ≤ BH) ∧
      LipschitzWith (Real.toNNReal LH) (fun z ↦ H z omega))
    (hF_grad_diff : ∀ W ∈ feasiblePrecoders M K P, ∀ W' ∈ feasiblePrecoders M K P,
      ∀ H' ∈ Metric.closedBall (0 : PrecoderSpace M K) BH,
        ‖fderiv ℝ (fun z ↦ weightedSumrate alpha sigmaSq W z) H' -
          fderiv ℝ (fun z ↦ weightedSumrate alpha sigmaSq W' z) H'‖ ≤ LFW * ‖W - W'‖)
    (hF_comp_lip : ∀ᵐ omega, ∀ W ∈ feasiblePrecoders M K P, ∀ z₁ z₂,
      ‖fderiv ℝ (fun z ↦ weightedSumrate alpha sigmaSq W (H z omega)) z₁ -
        fderiv ℝ (fun z ↦ weightedSumrate alpha sigmaSq W (H z omega)) z₂‖ ≤
        L1 * ‖z₁ - z₂‖)
    {Wstar : Ω → PrecoderSpace M K}
    {gStar : Ω → EuclideanSpace ℝ (Fin S)}
    (hint_grad : Integrable gStar)
    {theta : EuclideanSpace ℝ (Fin S)} (htheta : theta ∈ Theta)
    (hstar : ∀ᵐ omega,
      Wstar omega ∈ secondStageArgmax alpha sigmaSq P (H theta omega) ∧
        gStar omega = (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin S))).symm
          (fderiv ℝ (fun y ↦ weightedSumrate alpha sigmaSq (Wstar omega) (H y omega)) theta)) :
    let thetaHat :=
      TauCeti.proximalMap (compositeObj alpha sigmaSq P H Theta)
        (Real.toNNReal (1 / (2 * rho))) theta
    ⟪∫ ω, gStar ω, theta - thetaHat⟫ ≤ -(rho / 2) * ‖theta - thetaHat‖ ^ 2 := by
  intro thetaHat
  have hne : Theta.Nonempty := ⟨theta, htheta⟩
  obtain ⟨_, _, _, hhat_mem, heq_theta, hle_theta⟩ :=
    existsUnique_proximal_compositeObj hne hclosed hconv hcont hwc hrho theta
  have hself := hle_theta theta htheta
  simp only [heq_theta, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, mul_zero, add_zero] at hself
  change -firstStageObj alpha sigmaSq P H thetaHat + rho * ‖theta - thetaHat‖ ^ 2 ≤
    -firstStageObj alpha sigmaSq P H theta at hself
  set M_Δ : ℝ := LFW * LH * ‖theta - thetaHat‖ * (2 * Real.sqrt P)
  set C_W : ℝ := (CH * M_Δ ^ (xi - 1 / 2)) ^ 2 * LFW * LH
  set K₂ : ℝ := (LFW * LH * C_W + L1 / 2) * ‖theta - thetaHat‖ ^ 2
  have hint_inner : Integrable (fun omega ↦ ⟪gStar omega, theta - thetaHat⟫) := by
    have h1 :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin S)) (theta - thetaHat)).integrable_comp
        hint_grad
    simpa only [InnerProductSpace.toDual_apply_apply, real_inner_comm] using h1
  have h_inner_eq : (∫ omega, ⟪gStar omega, theta - thetaHat⟫) =
      ⟪∫ omega, gStar omega, theta - thetaHat⟫ := by
    calc (∫ omega, ⟪gStar omega, theta - thetaHat⟫)
        = ∫ omega, ⟪theta - thetaHat, gStar omega⟫ :=
            integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ real_inner_comm _ _)
      _ = ⟪theta - thetaHat, ∫ omega, gStar omega⟫ := integral_inner hint_grad (theta - thetaHat)
      _ = ⟪∫ omega, gStar omega, theta - thetaHat⟫ := real_inner_comm _ _
  let tSeq : ℕ → ℝ := fun n ↦ (1 : ℝ) / (n + 1 : ℝ)
  have hdiv : ∀ n : ℕ,
      (rho / 2) * (1 + tSeq n) * ‖theta - thetaHat‖ ^ 2 ≤
        -⟪∫ omega, gStar omega, theta - thetaHat⟫ + K₂ * tSeq n := by
    intro n
    set t : ℝ := tSeq n
    have ht_pos : 0 < t := by dsimp only [t, tSeq]; positivity
    have ht_le : t ≤ 1 := by
      dsimp only [t, tSeq]
      exact div_le_one_of_le₀ (by norm_num) (by positivity)
    set z : EuclideanSpace ℝ (Fin S) := (1 - t) • theta + t • thetaHat
    have hz_mem : z ∈ Theta :=
      hconv htheta hhat_mem (sub_nonneg.mpr ht_le) ht_pos.le (sub_add_cancel 1 t)
    have hwc_z := (NonsmoothOptimization.isWeaklyConvexOn_iff.1 hwc).2
      htheta hhat_mem (sub_nonneg.mpr ht_le) ht_pos.le (sub_add_cancel 1 t)
    simp only [smul_eq_mul] at hwc_z
    have hnorm_sq := norm_convex_combo_sq theta thetaHat
      (sub_nonneg.mpr ht_le) ht_pos.le (sub_add_cancel 1 t)
    have hf_lower : t * ((rho / 2) * (1 + t)) * ‖theta - thetaHat‖ ^ 2 ≤
        firstStageObj alpha sigmaSq P H z - firstStageObj alpha sigmaSq P H theta := by
      dsimp only [z] at hwc_z hnorm_sq ⊢
      rw [hnorm_sq] at hwc_z
      have h1 : (1 - t) * -firstStageObj alpha sigmaSq P H theta +
          t * -firstStageObj alpha sigmaSq P H thetaHat =
          -firstStageObj alpha sigmaSq P H theta -
            t * (firstStageObj alpha sigmaSq P H thetaHat -
              firstStageObj alpha sigmaSq P H theta) := by ring
      have h2 : t * (rho * ‖theta - thetaHat‖ ^ 2) ≤
          t * (firstStageObj alpha sigmaSq P H thetaHat -
            firstStageObj alpha sigmaSq P H theta) :=
        mul_le_mul_of_nonneg_left (by linarith) ht_pos.le
      linarith
    have hae : ∀ᵐ omega,
        secondStageVal alpha sigmaSq P (H z omega) -
          secondStageVal alpha sigmaSq P (H theta omega) ≤
          -t * ⟪gStar omega, theta - thetaHat⟫ + K₂ * t ^ 2 := by
      filter_upwards [hloj.2 z hz_mem, hC_bd z hz_mem, hstar, hH_ae, hF_comp_lip] with
        omega ⟨hC_nn, hloj_om⟩ hC_le ⟨hWs_arg, hgStar_eq⟩ ⟨hHc2, hHbd, hHlip⟩ hcomp_lip
      exact pointwise_secondStageVal_sub_le hσ hP hLH hLFW hxi hF_grad_diff
        hHc2 hHbd hHlip hcomp_lip hWs_arg hgStar_eq ht_pos ht_le hC_nn hC_le hloj_om
    have hint_lhs : Integrable (fun omega ↦
        secondStageVal alpha sigmaSq P (H z omega) -
          secondStageVal alpha sigmaSq P (H theta omega)) :=
      (hint_val z hz_mem).sub (hint_val theta htheta)
    have hint_rhs : Integrable (fun omega ↦
        -t * ⟪gStar omega, theta - thetaHat⟫ + K₂ * t ^ 2) :=
      (hint_inner.const_mul (-t)).add (integrable_const _)
    have hmono := integral_mono_ae hint_lhs hint_rhs hae
    rw [integral_sub (hint_val z hz_mem) (hint_val theta htheta),
      integral_add (hint_inner.const_mul (-t)) (integrable_const _),
      integral_const_mul, integral_const, probReal_univ, one_smul,
      ← firstStageObj_def, ← firstStageObj_def, h_inner_eq] at hmono
    have hcomb : t * ((rho / 2) * (1 + t)) * ‖theta - thetaHat‖ ^ 2 ≤
        t * (-⟪∫ omega, gStar omega, theta - thetaHat⟫ + K₂ * t) := by
      linarith [show t * (-⟪∫ omega, gStar omega, theta - thetaHat⟫ + K₂ * t) =
        -t * ⟪∫ omega, gStar omega, theta - thetaHat⟫ + K₂ * t ^ 2 by ring,
        show t * ((rho / 2) * (1 + t)) * ‖theta - thetaHat‖ ^ 2 =
        t * ((rho / 2) * (1 + t) * ‖theta - thetaHat‖ ^ 2) by ring]
    exact le_of_mul_le_mul_left (by linarith) ht_pos
  have ht_tend : Tendsto tSeq atTop (𝓝 (0 : ℝ)) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hlhs_tend : Tendsto
      (fun n ↦ (rho / 2) * (1 + tSeq n) * ‖theta - thetaHat‖ ^ 2)
      atTop (𝓝 ((rho / 2) * ‖theta - thetaHat‖ ^ 2)) := by
    have ht1 : Tendsto (fun n ↦ (1 : ℝ) + tSeq n) atTop (𝓝 (1 : ℝ)) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add ht_tend
    simpa using (ht1.const_mul (rho / 2)).mul_const (‖theta - thetaHat‖ ^ 2)
  have hrhs_tend : Tendsto
      (fun n ↦ -⟪∫ omega, gStar omega, theta - thetaHat⟫ + K₂ * tSeq n)
      atTop (𝓝 (-⟪∫ omega, gStar omega, theta - thetaHat⟫)) := by
    simpa using tendsto_const_nhds.add (ht_tend.const_mul K₂)
  have hlim := le_of_tendsto_of_tendsto hlhs_tend hrhs_tend (Filter.Eventually.of_forall hdiv)
  linarith

end DescentInequalities

end Papers.arxiv_2509_16776
