module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Cypres Verbeeck and Nikolaos Sfakianakis,
"Beyond Classical Diffusion: Fractional Derivatives in Transport and Stochastic Systems",
arXiv:2503.13096 (v1), https://arxiv.org/abs/2503.13096. Original paper copyright (c) 2025 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See Papers/arxiv-2503.13096/README.md.
-/

public import PaperLib.Analysis.LaplaceTransform.PaleyWiener.Basic
public import PaperLib.Analysis.RadonTransform.HyperplaneSlice
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2503_13096.HeavyTailedAbelian

import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Multidimensional Mesoscopic CTRW Reaction-Transport Equations

Formalizes the $d$-dimensional mesoscopic CTRW density equations of Section 2.5
(`\label{rho}`–`\label{MontrollWeissrho}` and spatial rescaling, `ex_article.tex`, lines 702–758)
of Cypres Verbeeck and Nikolaos Sfakianakis, *"Beyond Classical Diffusion: Fractional Derivatives
in Transport and Stochastic Systems"* (`arXiv:2503.13096v1`), under standard Lean axioms:

1. **Multidimensional survival probability and reaction-transport renewal operators**:
   `survivalProbNd`, `mesoscopicMasterRHS` (`\label{rho}`), and `mesoscopicFluxRHS`
   (`\label{jreact}`, stated on $\mathbb{R}^d$ in place of the `\R^3` misprint on line 713).
2. **Spatial Euclidean Fourier and joint Fourier–Laplace analysis**:
   `fourierLaplaceNd`, `angularFourierEuclidean_spatialConv`,
   `angularFourierEuclidean_mesoscopicMasterRHS` (`\label{fourierrho}`),
   `angularFourierEuclidean_mesoscopicFluxRHS` (`\label{fourierjtotalrho}`),
   `fourierLaplaceNd_of_mesoscopicMasterRHS` (`\label{FLrho1}`),
   `fourierLaplaceNd_of_mesoscopicFluxRHS` (`\label{laplacefourierjrho}`),
   `oneSidedLaplace_survivalProbNd`, `oneSidedLaplace_survivalProbNd_mul`,
   `mesoscopicReactionTransformNd`, `fourierLaplaceNd_eq_mesoscopicReaction_montrollWeiss`
   (`\label{MontrollWeissrho}`), and its composition specialization
   `fourierLaplaceNd_eq_mesoscopicReaction_montrollWeiss_comp`.
3. **Multidimensional spatial rescaling**:
   `rescaledJumpPDFNd`, `integral_rescaledJumpPDFNd`, `angularFourierEuclidean_rescaledJumpPDFNd`,
   and `mesoscopicReactionTransformNd_rescaled`.

The 1D heavy-tailed scaling limit (`\label{MontrollWeissscaledrho}`,
`\label{MontrollWeissscaledrhofinal}`), the macroscopic fractional reaction-diffusion PDE
(`\label{fracrho}`, `\label{rhoinitial}`), and the joint non-vacuity witnesses
(`exists_mesoscopicReaction_witness`, `exists_mesoscopicReaction_pde_witness`) live in
`ReactionDiffusionLimit.lean`.

## Source correspondence

* `\label{rho}`, `\label{jreact}`, `\label{fourierrho}`, `\label{FLrho1}`,
  `\label{fourierjtotalrho}`, `\label{laplacefourierjrho}`, `\label{MontrollWeissrho}`
  (`ex_article.tex`, lines 706–758): `survivalProbNd`, `mesoscopicMasterRHS`, `mesoscopicFluxRHS`,
  `fourierLaplaceNd`, `angularFourierEuclidean_spatialConv`,
  `angularFourierEuclidean_mesoscopicMasterRHS`, `angularFourierEuclidean_mesoscopicFluxRHS`,
  `fourierLaplaceNd_of_mesoscopicMasterRHS`, `fourierLaplaceNd_mesoscopicFlux_linear`,
  `fourierLaplaceNd_of_mesoscopicFluxRHS`, `oneSidedLaplace_survivalProbNd`,
  `oneSidedLaplace_survivalProbNd_mul`, `mesoscopicReactionTransformNd`,
  `fourierLaplaceNd_eq_mesoscopicReaction_montrollWeiss`,
  `fourierLaplaceNd_eq_mesoscopicReaction_montrollWeiss_comp`, `rescaledJumpPDFNd`,
  `integral_rescaledJumpPDFNd`, `angularFourierEuclidean_rescaledJumpPDFNd`,
  `mesoscopicReactionTransformNd_rescaled`.

## Formalization notes

Minor notation typo noted in documentation: `\R^3` for `\R^d` in `\eqref{jreact}` at line
713 of `ex_article.tex`.
-/

public section

noncomputable section

namespace Papers.arxiv_2503_13096

open Complex Filter MeasureTheory Set
open scoped Convolution ENNReal InnerProductSpace NNReal Real Topology

/-! ### Private Helpers -/

private lemma norm_cexp_neg_I_inner {d : ℕ} (x ξ : EuclideanSpace ℝ (Fin d)) :
    ‖Complex.exp (-Complex.I * ⟪x, ξ⟫_ℝ)‖ = 1 := by
  rw [show -Complex.I * (⟪x, ξ⟫_ℝ : ℂ) = ((-⟪x, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

private lemma cexp_neg_mul_re_le_one' {s : ℂ} (hs : 0 ≤ s.re) {t : ℝ} (ht : 0 ≤ t) :
    Real.exp ((-s * (t : ℂ)).re) ≤ 1 := by
  rw [Real.exp_le_one_iff]
  simp only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.neg_im,
    Complex.ofReal_im, mul_zero, sub_zero]
  nlinarith

private lemma integrableOn_cexp_mul_ofReal' {f : ℝ → ℝ} {s : ℂ} (hs : 0 ≤ s.re)
    (hf : IntegrableOn f (Ioi 0) volume) :
    IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * (f t : ℂ)) (Ioi 0) volume := by
  refine hf.norm.mono'
    ((Continuous.aestronglyMeasurable (by fun_prop)).mul
      (Complex.continuous_ofReal.comp_aestronglyMeasurable hf.aestronglyMeasurable)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  rw [norm_mul, Complex.norm_exp, Complex.norm_real]
  exact mul_le_of_le_one_left (norm_nonneg _) (cexp_neg_mul_re_le_one' hs ht.le)

private lemma integrable_cexp_inner_comp {d : ℕ} {α : Type*} [TopologicalSpace α]
    [MeasurableSpace α] [OpensMeasurableSpace α] {μ : Measure α}
    {θ : α → EuclideanSpace ℝ (Fin d)} (hθ : Continuous θ) {g : α → ℝ} (hg : Integrable g μ)
    (k : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun p : α ↦ (g p : ℂ) * Complex.exp (-Complex.I * (⟪θ p, k⟫_ℝ : ℂ))) μ :=
  hg.norm.mono'
    ((Complex.continuous_ofReal.comp_aestronglyMeasurable hg.aestronglyMeasurable).mul
      (Continuous.aestronglyMeasurable (by fun_prop)))
    (ae_of_all _ fun p ↦ by rw [norm_mul, norm_cexp_neg_I_inner, mul_one, Complex.norm_real])

private lemma integral_cexp_inner_shift {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (k z : EuclideanSpace ℝ (Fin d)) :
    (∫ x : EuclideanSpace ℝ (Fin d), (f (x - z) : ℂ) * Complex.exp (-Complex.I * ⟪x, k⟫_ℝ)) =
      Complex.exp (-Complex.I * ⟪z, k⟫_ℝ) *
        MeasureTheory.angularFourierEuclidean (fun u ↦ (f u : ℂ)) k := by
  have hsplit : ∀ x : EuclideanSpace ℝ (Fin d),
      (f (x - z) : ℂ) * Complex.exp (-Complex.I * ⟪x, k⟫_ℝ) =
        Complex.exp (-Complex.I * ⟪z, k⟫_ℝ) *
          ((f (x - z) : ℂ) * Complex.exp (-Complex.I * ⟪x - z, k⟫_ℝ)) := fun x ↦ by
    rw [inner_sub_left, mul_left_comm, ← Complex.exp_add]
    congr 2; push_cast; ring
  simp_rw [hsplit, integral_const_mul, MeasureTheory.angularFourierEuclidean_apply]
  exact congrArg _ (integral_sub_right_eq_self
    (fun u : EuclideanSpace ℝ (Fin d) ↦ (f u : ℂ) * Complex.exp (-Complex.I * ⟪u, k⟫_ℝ)) z)

private lemma integrableOn_exp_Ioo_conv' {f₁ f₂ : ℝ → ℂ} {s : ℂ}
    (hf₁ : IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * f₁ t) (Ioi 0))
    (hf₂ : IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * f₂ t) (Ioi 0)) :
    IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * ∫ τ in Ioo 0 t, f₁ (t - τ) * f₂ τ)
      (Ioi 0) := by
  refine (integrable_posConvolution hf₂ hf₁ (ContinuousLinearMap.mul ℝ ℂ)).integrableOn.congr_fun
    (fun t (ht : 0 < t) ↦ ?_) measurableSet_Ioi
  rw [posConvolution, indicator_of_mem ht, intervalIntegral.integral_of_le ht.le,
    integral_Ioc_eq_integral_Ioo, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun τ _ ↦ ?_
  simp only [ContinuousLinearMap.mul_apply']
  have hexp : Complex.exp (-s * (t : ℂ)) =
      Complex.exp (-s * (τ : ℂ)) * Complex.exp (-s * ((t - τ : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]; ring

private lemma oneSidedLaplace_Ioo_conv' {f₁ f₂ : ℝ → ℂ} {s : ℂ}
    (hf₁ : IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * f₁ t) (Ioi 0))
    (hf₂ : IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * f₂ t) (Ioi 0)) :
    PaleyWiener.oneSidedLaplace (fun t ↦ ∫ τ in Ioo 0 t, f₁ (t - τ) * f₂ τ) s =
      PaleyWiener.oneSidedLaplace f₁ s * PaleyWiener.oneSidedLaplace f₂ s := by
  have hpos := integral_posConvolution hf₂ hf₁ (ContinuousLinearMap.mul ℝ ℂ)
  rw [ContinuousLinearMap.mul_apply'] at hpos
  rw [PaleyWiener.oneSidedLaplace_def, PaleyWiener.oneSidedLaplace_def,
    PaleyWiener.oneSidedLaplace_def, mul_comm, ← hpos]
  refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
  rw [intervalIntegral.integral_of_le ht.le, integral_Ioc_eq_integral_Ioo, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun τ _ ↦ ?_
  simp only [ContinuousLinearMap.mul_apply']
  have hexp : Complex.exp (-s * (t : ℂ)) =
      Complex.exp (-s * (τ : ℂ)) * Complex.exp (-s * ((t - τ : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]; ring

/-! ### Section 1: Multidimensional Survival Probability and Mesoscopic CTRW Operators -/

section MesoscopicOperators

/-- Multidimensional survival probability
$\Psi(t) = \int_t^\infty \int_{\mathbb{R}^d} \phi(\vec{y}, \tau)\,\mathrm{d}\vec{y}\,\mathrm{d}\tau$
of remaining unjumped past waiting time $t$. -/
def survivalProbNd {d : ℕ} (ϕ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ τ in Ioi t, ∫ y : EuclideanSpace ℝ (Fin d), ϕ y τ

/-- Definitional unfolding of `survivalProbNd`. -/
lemma survivalProbNd_def {d : ℕ} (ϕ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (t : ℝ) :
    survivalProbNd ϕ t = ∫ τ in Ioi t, ∫ y : EuclideanSpace ℝ (Fin d), ϕ y τ := by rfl

/-- At $t = 0$, the survival probability of a normalized $d$-dimensional joint PDF equals $1$. -/
theorem survivalProbNd_zero {d : ℕ} {ϕ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hnorm : ∫ τ in Ioi (0 : ℝ), ∫ y : EuclideanSpace ℝ (Fin d), ϕ y τ = 1) :
    survivalProbNd ϕ 0 = 1 := by
  rw [survivalProbNd_def, hnorm]

/-- Complement representation $\Psi(t) = 1 - \int_0^t \int_{\mathbb{R}^d} \phi(\vec{y}, \tau)\,
\mathrm{d}\vec{y}\,\mathrm{d}\tau$ for $t \ge 0$ and normalized joint density $\phi$. -/
theorem survivalProbNd_eq_one_sub {d : ℕ} {ϕ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {t : ℝ}
    (ht : 0 ≤ t)
    (hϕ : Integrable (Function.uncurry ϕ) (volume.prod (volume.restrict (Ioi 0))))
    (hnorm : ∫ τ in Ioi (0 : ℝ), ∫ y : EuclideanSpace ℝ (Fin d), ϕ y τ = 1) :
    survivalProbNd ϕ t = 1 - ∫ τ in Ioo 0 t, ∫ y : EuclideanSpace ℝ (Fin d), ϕ y τ := by
  have hg : IntegrableOn (fun τ : ℝ ↦ ∫ y : EuclideanSpace ℝ (Fin d), ϕ y τ) (Ioi 0) volume :=
    hϕ.integral_prod_right
  have hsplit : (∫ τ in Ioi (0 : ℝ), ∫ y : EuclideanSpace ℝ (Fin d), ϕ y τ) =
      (∫ τ in Ioc 0 t, ∫ y : EuclideanSpace ℝ (Fin d), ϕ y τ) +
        ∫ τ in Ioi t, ∫ y : EuclideanSpace ℝ (Fin d), ϕ y τ := by
    rw [← Ioc_union_Ioi_eq_Ioi ht, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hg.mono_set Ioc_subset_Ioi_self) (hg.mono_set (Ioi_subset_Ioi ht))]
  rw [survivalProbNd_def, ← integral_Ioc_eq_integral_Ioo]
  linarith [hnorm, hsplit]

/-- Under independence $\phi(\vec{y}, \tau) = w(\vec{y}) \eta(\tau)$ with
$\int_{\mathbb{R}^d} w = 1$, `survivalProbNd` reduces to $\int_t^\infty \eta(\tau)\,\mathrm{d}\tau$.
-/
theorem survivalProbNd_mul {d : ℕ} {w : EuclideanSpace ℝ (Fin d) → ℝ} {η : ℝ → ℝ}
    (hw : ∫ y : EuclideanSpace ℝ (Fin d), w y = 1) (t : ℝ) :
    survivalProbNd (fun y τ ↦ w y * η τ) t = ∫ τ in Ioi t, η τ := by
  rw [survivalProbNd_def]
  exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by rw [integral_mul_const, hw, one_mul]

/-- Right-hand side $\rho_0(\vec{x}) \Psi(t) + \int_0^t j(\vec{x}, t - \tau) \Psi(\tau)\,
\mathrm{d}\tau$ of the $d$-dimensional mesoscopic CTRW master density equation. -/
def mesoscopicMasterRHS {d : ℕ} (ρ₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (ϕ j : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) : ℝ :=
  ρ₀ x * survivalProbNd ϕ t + ∫ τ in Ioo 0 t, j x (t - τ) * survivalProbNd ϕ τ

/-- Definitional unfolding of `mesoscopicMasterRHS`. -/
lemma mesoscopicMasterRHS_def {d : ℕ} (ρ₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (ϕ j : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    mesoscopicMasterRHS ρ₀ ϕ j x t =
      ρ₀ x * survivalProbNd ϕ t + ∫ τ in Ioo 0 t, j x (t - τ) * survivalProbNd ϕ τ := by rfl

/-- Right-hand side $F(\vec{x}, t) + \int_{\mathbb{R}^d} \rho_0(\vec{x} - \vec{z})
\phi(\vec{z}, t)\,\mathrm{d}\vec{z} + \int_0^t \int_{\mathbb{R}^d}
j(\vec{x} - \vec{z}, t - \tau) \phi(\vec{z}, \tau)\,\mathrm{d}\vec{z}\,\mathrm{d}\tau$ of the
$d$-dimensional mesoscopic reaction-transport flux equation (stated on $\mathbb{R}^d$, correcting
the $\mathbb{R}^3$ misprint in the source display). -/
def mesoscopicFluxRHS {d : ℕ} (ρ₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (ϕ j F : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) : ℝ :=
  F x t + (∫ z : EuclideanSpace ℝ (Fin d), ρ₀ (x - z) * ϕ z t) +
    ∫ τ in Ioo 0 t, ∫ z : EuclideanSpace ℝ (Fin d), j (x - z) (t - τ) * ϕ z τ

/-- Definitional unfolding of `mesoscopicFluxRHS`. -/
lemma mesoscopicFluxRHS_def {d : ℕ} (ρ₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (ϕ j F : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    mesoscopicFluxRHS ρ₀ ϕ j F x t =
      F x t + (∫ z : EuclideanSpace ℝ (Fin d), ρ₀ (x - z) * ϕ z t) +
        ∫ τ in Ioo 0 t, ∫ z : EuclideanSpace ℝ (Fin d), j (x - z) (t - τ) * ϕ z τ := by rfl

/-- Multidimensional joint Fourier–Laplace transform
$\mathcal{L}[\mathcal{F}[u(\cdot, t)](\vec{k})](s)$ on $\mathbb{R}^d \times (0, \infty)$. -/
def fourierLaplaceNd {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (k : EuclideanSpace ℝ (Fin d)) (s : ℂ) : ℂ :=
  PaleyWiener.oneSidedLaplace
    (fun t ↦ MeasureTheory.angularFourierEuclidean (fun x ↦ (u x t : ℂ)) k) s

/-- Definitional unfolding of `fourierLaplaceNd`. -/
lemma fourierLaplaceNd_def {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (k : EuclideanSpace ℝ (Fin d)) (s : ℂ) :
    fourierLaplaceNd u k s = PaleyWiener.oneSidedLaplace
      (fun t ↦ MeasureTheory.angularFourierEuclidean (fun x ↦ (u x t : ℂ)) k) s := by rfl

/-- Factorization $\mathcal{L}[\mathcal{F}[w \otimes \eta]](\vec{k}, s) =
\mathcal{F}[w](\vec{k})\,\mathcal{L}[\eta](s)$ for a separable $d$-dimensional kernel. -/
theorem fourierLaplaceNd_mul {d : ℕ} (w : EuclideanSpace ℝ (Fin d) → ℝ) (η : ℝ → ℝ)
    (k : EuclideanSpace ℝ (Fin d)) (s : ℂ) :
    fourierLaplaceNd (fun x t ↦ w x * η t) k s =
      MeasureTheory.angularFourierEuclidean (fun x ↦ (w x : ℂ)) k *
        PaleyWiener.oneSidedLaplace (fun t ↦ (η t : ℂ)) s := by
  rw [fourierLaplaceNd_def, PaleyWiener.oneSidedLaplace_def, PaleyWiener.oneSidedLaplace_def,
    ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  have hF : MeasureTheory.angularFourierEuclidean (fun x ↦ ((w x * η t : ℝ) : ℂ)) k =
      MeasureTheory.angularFourierEuclidean (fun x ↦ (w x : ℂ)) k * (η t : ℂ) := by
    rw [MeasureTheory.angularFourierEuclidean_apply, MeasureTheory.angularFourierEuclidean_apply,
      ← integral_mul_const]
    exact integral_congr_ae (ae_of_all _ fun _ ↦ by push_cast; ring)
  rw [hF]; ring

end MesoscopicOperators

/-! ### Section 2: Multidimensional Fourier and Fourier–Laplace Identities -/

section MesoscopicTransforms

/-- Spatial convolution theorem for `MeasureTheory.angularFourierEuclidean` on $\mathbb{R}^d$. -/
theorem angularFourierEuclidean_spatialConv {d : ℕ} {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Integrable f volume) (hg : Integrable g volume) (k : EuclideanSpace ℝ (Fin d)) :
    MeasureTheory.angularFourierEuclidean
        (fun x ↦ ((∫ z : EuclideanSpace ℝ (Fin d), f (x - z) * g z : ℝ) : ℂ)) k =
      MeasureTheory.angularFourierEuclidean (fun z ↦ (g z : ℂ)) k *
        MeasureTheory.angularFourierEuclidean (fun x ↦ (f x : ℂ)) k := by
  have hprod : Integrable
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ f (p.1 - p.2) * g p.2)
      (volume.prod volume) :=
    (hg.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) hf).congr
      (ae_of_all _ fun _ ↦ mul_comm _ _)
  let H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ := fun x z ↦
    ((f (x - z) * g z : ℝ) : ℂ) * Complex.exp (-Complex.I * ⟪x, k⟫_ℝ)
  have hH : Integrable (Function.uncurry H) (volume.prod volume) :=
    integrable_cexp_inner_comp continuous_fst hprod k
  have hlhs : MeasureTheory.angularFourierEuclidean
      (fun x ↦ ((∫ z : EuclideanSpace ℝ (Fin d), f (x - z) * g z : ℝ) : ℂ)) k =
      ∫ x : EuclideanSpace ℝ (Fin d), ∫ z : EuclideanSpace ℝ (Fin d), H x z := by
    rw [MeasureTheory.angularFourierEuclidean_apply]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only [H]; rw [← integral_complex_ofReal, ← integral_mul_const]
  rw [hlhs, integral_integral_swap hH]
  have hinner : ∀ z : EuclideanSpace ℝ (Fin d), (∫ x : EuclideanSpace ℝ (Fin d), H x z) =
      ((g z : ℂ) * Complex.exp (-Complex.I * ⟪z, k⟫_ℝ)) *
        MeasureTheory.angularFourierEuclidean (fun u ↦ (f u : ℂ)) k := fun z ↦ by
    have hpull : ∀ x : EuclideanSpace ℝ (Fin d), H x z =
        (g z : ℂ) * ((f (x - z) : ℂ) * Complex.exp (-Complex.I * ⟪x, k⟫_ℝ)) := fun x ↦ by
      dsimp only [H]; push_cast; ring
    simp_rw [hpull, integral_const_mul, integral_cexp_inner_shift]; ring
  simp_rw [hinner]; rw [integral_mul_const, ← MeasureTheory.angularFourierEuclidean_apply]

/-- Spatial Euclidean Fourier transform of `mesoscopicMasterRHS`:
$\mathcal{F}[\mathrm{mesoscopicMasterRHS}](\vec{k}, t) = \mathcal{F}[\rho_0](\vec{k})\,\Psi(t) +
\int_0^t \mathcal{F}[j(\cdot, t - \tau)](\vec{k})\,\Psi(\tau)\,\mathrm{d}\tau$. -/
theorem angularFourierEuclidean_mesoscopicMasterRHS {d : ℕ} {ρ₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    {ϕ j : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {t : ℝ} (hρ₀ : Integrable ρ₀ volume)
    (hjψ : Integrable
      (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ j p.1 (t - p.2) * survivalProbNd ϕ p.2)
      (volume.prod (volume.restrict (Ioo 0 t))))
    (k : EuclideanSpace ℝ (Fin d)) :
    MeasureTheory.angularFourierEuclidean (fun x ↦ (mesoscopicMasterRHS ρ₀ ϕ j x t : ℂ)) k =
      MeasureTheory.angularFourierEuclidean (fun x ↦ (ρ₀ x : ℂ)) k * (survivalProbNd ϕ t : ℂ) +
        ∫ τ in Ioo 0 t,
          MeasureTheory.angularFourierEuclidean (fun x ↦ (j x (t - τ) : ℂ)) k *
            (survivalProbNd ϕ τ : ℂ) := by
  let μ_t : Measure ℝ := volume.restrict (Ioo 0 t)
  have h1 := integrable_cexp_inner_comp continuous_id' (hρ₀.mul_const (survivalProbNd ϕ t)) k
  let H : EuclideanSpace ℝ (Fin d) → ℝ → ℂ := fun x τ ↦
    ((j x (t - τ) * survivalProbNd ϕ τ : ℝ) : ℂ) * Complex.exp (-Complex.I * ⟪x, k⟫_ℝ)
  have hH : Integrable (Function.uncurry H) (volume.prod μ_t) :=
    integrable_cexp_inner_comp continuous_fst hjψ k
  have h2_eq : ∀ x : EuclideanSpace ℝ (Fin d),
      ((∫ τ in Ioo 0 t, j x (t - τ) * survivalProbNd ϕ τ : ℝ) : ℂ) *
        Complex.exp (-Complex.I * ⟪x, k⟫_ℝ) = ∫ τ, H x τ ∂μ_t := fun x ↦ by
    dsimp only [H, μ_t]; rw [← integral_complex_ofReal, ← integral_mul_const]
  have h2 := hH.integral_prod_left.congr (ae_of_all _ fun x ↦ (h2_eq x).symm)
  rw [MeasureTheory.angularFourierEuclidean_apply]
  have hadd : ∀ x : EuclideanSpace ℝ (Fin d),
      (mesoscopicMasterRHS ρ₀ ϕ j x t : ℂ) * Complex.exp (-Complex.I * ⟪x, k⟫_ℝ) =
      ((ρ₀ x * survivalProbNd ϕ t : ℝ) : ℂ) * Complex.exp (-Complex.I * ⟪x, k⟫_ℝ) +
      ((∫ τ in Ioo 0 t, j x (t - τ) * survivalProbNd ϕ τ : ℝ) : ℂ) *
        Complex.exp (-Complex.I * ⟪x, k⟫_ℝ) := fun x ↦ by
    rw [mesoscopicMasterRHS_def]; push_cast; ring
  simp_rw [hadd]; rw [integral_add h1 h2]
  congr 1
  · rw [MeasureTheory.angularFourierEuclidean_apply, ← integral_mul_const]
    exact integral_congr_ae (ae_of_all _ fun _ ↦ by push_cast; ring)
  · simp_rw [h2_eq]; rw [integral_integral_swap hH]
    refine setIntegral_congr_fun measurableSet_Ioo fun τ _ ↦ ?_
    rw [MeasureTheory.angularFourierEuclidean_apply, ← integral_mul_const]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only [H]; push_cast; ring)

/-- Spatial Euclidean Fourier transform of `mesoscopicFluxRHS`:
$\mathcal{F}[\mathrm{mesoscopicFluxRHS}](\vec{k}, t) =
\mathcal{F}[\phi(\cdot, t)](\vec{k})\,\mathcal{F}[\rho_0](\vec{k}) +
\int_0^t \mathcal{F}[j(\cdot, t - \tau)](\vec{k})\,\mathcal{F}[\phi(\cdot, \tau)](\vec{k})\,
\mathrm{d}\tau + \mathcal{F}[F(\cdot, t)](\vec{k})$. -/
theorem angularFourierEuclidean_mesoscopicFluxRHS {d : ℕ} {ρ₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    {ϕ j F : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {t : ℝ}
    (hρ₀ : Integrable ρ₀ volume) (hϕt : Integrable (fun z ↦ ϕ z t) volume)
    (hFt : Integrable (fun x ↦ F x t) volume)
    (hI2 : Integrable
      (fun p : EuclideanSpace ℝ (Fin d) × (ℝ × EuclideanSpace ℝ (Fin d)) ↦
        j (p.1 - p.2.2) (t - p.2.1) * ϕ p.2.2 p.2.1)
      (volume.prod ((volume.restrict (Ioo 0 t)).prod volume)))
    (k : EuclideanSpace ℝ (Fin d)) :
    MeasureTheory.angularFourierEuclidean (fun x ↦ (mesoscopicFluxRHS ρ₀ ϕ j F x t : ℂ)) k =
      MeasureTheory.angularFourierEuclidean (fun z ↦ (ϕ z t : ℂ)) k *
          MeasureTheory.angularFourierEuclidean (fun x ↦ (ρ₀ x : ℂ)) k +
        (∫ τ in Ioo 0 t,
          MeasureTheory.angularFourierEuclidean (fun x ↦ (j x (t - τ) : ℂ)) k *
            MeasureTheory.angularFourierEuclidean (fun z ↦ (ϕ z τ : ℂ)) k) +
        MeasureTheory.angularFourierEuclidean (fun x ↦ (F x t : ℂ)) k := by
  let ν : Measure (ℝ × EuclideanSpace ℝ (Fin d)) := (volume.restrict (Ioo 0 t)).prod volume
  have hF_int := integrable_cexp_inner_comp continuous_id' hFt k
  have hconv1 : Integrable
      (fun x : EuclideanSpace ℝ (Fin d) ↦ ∫ z : EuclideanSpace ℝ (Fin d), ρ₀ (x - z) * ϕ z t)
      volume :=
    ((hϕt.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) hρ₀).congr
      (ae_of_all _ fun _ ↦ mul_comm _ _)).integral_prod_left
  have h1 := integrable_cexp_inner_comp continuous_id' hconv1 k
  let H : EuclideanSpace ℝ (Fin d) → ℝ × EuclideanSpace ℝ (Fin d) → ℂ := fun x q ↦
    ((j (x - q.2) (t - q.1) * ϕ q.2 q.1 : ℝ) : ℂ) * Complex.exp (-Complex.I * ⟪x, k⟫_ℝ)
  have hH : Integrable (Function.uncurry H) (volume.prod ν) :=
    integrable_cexp_inner_comp continuous_fst hI2 k
  have hae : ∀ᵐ x : EuclideanSpace ℝ (Fin d) ∂volume,
      ((∫ τ in Ioo 0 t, ∫ z : EuclideanSpace ℝ (Fin d), j (x - z) (t - τ) * ϕ z τ : ℝ) : ℂ) *
        Complex.exp (-Complex.I * ⟪x, k⟫_ℝ) = ∫ q, H x q ∂ν := by
    filter_upwards [hI2.prod_right_ae] with x hx
    dsimp only [H, ν]; rw [← integral_prod _ hx, ← integral_complex_ofReal, ← integral_mul_const]
  have h2 := hH.integral_prod_left.congr (hae.mono fun _ hx ↦ hx.symm)
  rw [MeasureTheory.angularFourierEuclidean_apply]
  have hsplit : ∀ x : EuclideanSpace ℝ (Fin d),
      (mesoscopicFluxRHS ρ₀ ϕ j F x t : ℂ) * Complex.exp (-Complex.I * ⟪x, k⟫_ℝ) =
      ((F x t : ℂ) * Complex.exp (-Complex.I * ⟪x, k⟫_ℝ) +
        ((∫ z : EuclideanSpace ℝ (Fin d), ρ₀ (x - z) * ϕ z t : ℝ) : ℂ) *
          Complex.exp (-Complex.I * ⟪x, k⟫_ℝ)) +
      ((∫ τ in Ioo 0 t, ∫ z : EuclideanSpace ℝ (Fin d), j (x - z) (t - τ) * ϕ z τ : ℝ) : ℂ) *
        Complex.exp (-Complex.I * ⟪x, k⟫_ℝ) := fun x ↦ by
    rw [mesoscopicFluxRHS_def]; push_cast; ring
  have hF1 : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      (F x t : ℂ) * Complex.exp (-Complex.I * ⟪x, k⟫_ℝ) +
        ((∫ z : EuclideanSpace ℝ (Fin d), ρ₀ (x - z) * ϕ z t : ℝ) : ℂ) *
          Complex.exp (-Complex.I * ⟪x, k⟫_ℝ)) volume := hF_int.add h1
  simp_rw [hsplit]
  rw [integral_add hF1 h2, integral_add hF_int h1,
    ← MeasureTheory.angularFourierEuclidean_apply, ← MeasureTheory.angularFourierEuclidean_apply,
    angularFourierEuclidean_spatialConv hρ₀ hϕt k]
  have hterm2 : (∫ x : EuclideanSpace ℝ (Fin d),
      ((∫ τ in Ioo 0 t, ∫ z : EuclideanSpace ℝ (Fin d), j (x - z) (t - τ) * ϕ z τ : ℝ) : ℂ) *
        Complex.exp (-Complex.I * ⟪x, k⟫_ℝ)) =
      ∫ τ in Ioo 0 t, MeasureTheory.angularFourierEuclidean (fun x ↦ (j x (t - τ) : ℂ)) k *
        MeasureTheory.angularFourierEuclidean (fun z ↦ (ϕ z τ : ℂ)) k := by
    rw [integral_congr_ae hae, integral_integral_swap hH]
    dsimp only [ν]
    rw [integral_prod (fun y : ℝ × EuclideanSpace ℝ (Fin d) ↦
        ∫ x : EuclideanSpace ℝ (Fin d), H x y) hH.integral_prod_right]
    refine setIntegral_congr_fun measurableSet_Ioo fun τ _ ↦ ?_
    have hinner : ∀ z : EuclideanSpace ℝ (Fin d), (∫ x : EuclideanSpace ℝ (Fin d), H x (τ, z)) =
        MeasureTheory.angularFourierEuclidean (fun u ↦ (j u (t - τ) : ℂ)) k *
          ((ϕ z τ : ℂ) * Complex.exp (-Complex.I * ⟪z, k⟫_ℝ)) := fun z ↦ by
      have hpull : ∀ x : EuclideanSpace ℝ (Fin d), H x (τ, z) =
          (ϕ z τ : ℂ) * ((j (x - z) (t - τ) : ℂ) * Complex.exp (-Complex.I * ⟪x, k⟫_ℝ)) :=
        fun x ↦ by dsimp only [H]; push_cast; ring
      simp_rw [hpull]
      rw [integral_const_mul, integral_cexp_inner_shift (fun u ↦ j u (t - τ)) k z]; ring
    simp_rw [hinner]; rw [integral_const_mul, ← MeasureTheory.angularFourierEuclidean_apply]
  rw [hterm2]; ring

/-- Joint Fourier–Laplace transform of a density $\rho$ satisfying the $d$-dimensional mesoscopic
master equation on $t > 0$. -/
theorem fourierLaplaceNd_of_mesoscopicMasterRHS {d : ℕ} {ρ₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    {ϕ j ρ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {k : EuclideanSpace ℝ (Fin d)} {s : ℂ}
    (hρ : ∀ t > 0, ∀ x : EuclideanSpace ℝ (Fin d), ρ x t = mesoscopicMasterRHS ρ₀ ϕ j x t)
    (hρ₀ : Integrable ρ₀ volume)
    (hjψ : ∀ t > 0, Integrable
      (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ j q.1 (t - q.2) * survivalProbNd ϕ q.2)
      (volume.prod (volume.restrict (Ioo 0 t))))
    (hLψ : IntegrableOn
      (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * (survivalProbNd ϕ t : ℂ)) (Ioi 0))
    (hLj : IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) *
      MeasureTheory.angularFourierEuclidean (fun x ↦ (j x t : ℂ)) k) (Ioi 0)) :
    fourierLaplaceNd ρ k s =
      (MeasureTheory.angularFourierEuclidean (fun x ↦ (ρ₀ x : ℂ)) k + fourierLaplaceNd j k s) *
        PaleyWiener.oneSidedLaplace (fun t ↦ (survivalProbNd ϕ t : ℂ)) s := by
  let c₀ : ℂ := MeasureTheory.angularFourierEuclidean (fun x ↦ (ρ₀ x : ℂ)) k
  have h1 : IntegrableOn
      (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * (c₀ * (survivalProbNd ϕ t : ℂ))) (Ioi 0) :=
    Integrable.congr (hLψ.const_mul c₀) (ae_of_all _ fun _ ↦ by dsimp only; ring)
  have h2 := integrableOn_exp_Ioo_conv' hLj hLψ
  have hconv := oneSidedLaplace_Ioo_conv' hLj hLψ
  rw [PaleyWiener.oneSidedLaplace_def, PaleyWiener.oneSidedLaplace_def,
    PaleyWiener.oneSidedLaplace_def] at hconv
  rw [fourierLaplaceNd_def, fourierLaplaceNd_def, PaleyWiener.oneSidedLaplace_def]
  have hcongr : EqOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) *
      MeasureTheory.angularFourierEuclidean (fun x ↦ (ρ x t : ℂ)) k)
      (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * (c₀ * (survivalProbNd ϕ t : ℂ)) +
        Complex.exp (-s * (t : ℂ)) * ∫ τ in Ioo 0 t,
          MeasureTheory.angularFourierEuclidean (fun x ↦ (j x (t - τ) : ℂ)) k *
            (survivalProbNd ϕ τ : ℂ)) (Ioi 0) := by
    intro t (ht : 0 < t); dsimp only
    have hρt : (fun x : EuclideanSpace ℝ (Fin d) ↦ (ρ x t : ℂ)) =
        fun x ↦ (mesoscopicMasterRHS ρ₀ ϕ j x t : ℂ) := by
      ext x; rw [hρ t ht x]
    rw [hρt, angularFourierEuclidean_mesoscopicMasterRHS hρ₀ (hjψ t ht) k, mul_add]
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_add h1 h2, hconv]
  have hfirst : (∫ t in Ioi (0 : ℝ), Complex.exp (-s * (t : ℂ)) * (c₀ * (survivalProbNd ϕ t : ℂ))) =
      c₀ * PaleyWiener.oneSidedLaplace (fun t ↦ (survivalProbNd ϕ t : ℂ)) s := by
    rw [PaleyWiener.oneSidedLaplace_def, ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring
  rw [hfirst, ← PaleyWiener.oneSidedLaplace_def, ← PaleyWiener.oneSidedLaplace_def, add_mul]

/-- Linear algebraic relation
$(1 - \mathcal{L}[\mathcal{F}[\phi]](\vec{k}, s))\,\mathcal{L}[\mathcal{F}[j]](\vec{k}, s) =
\mathcal{L}[\mathcal{F}[\phi]](\vec{k}, s)\,\mathcal{F}[\rho_0](\vec{k}) +
\mathcal{L}[\mathcal{F}[F]](\vec{k}, s)$
derived from the $d$-dimensional mesoscopic reaction-transport flux equation on $t > 0$. -/
theorem fourierLaplaceNd_mesoscopicFlux_linear {d : ℕ} {ρ₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    {ϕ j F : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {k : EuclideanSpace ℝ (Fin d)} {s : ℂ}
    (hj : ∀ t > 0, ∀ x : EuclideanSpace ℝ (Fin d), j x t = mesoscopicFluxRHS ρ₀ ϕ j F x t)
    (hρ₀ : Integrable ρ₀ volume)
    (hϕt : ∀ t > 0, Integrable (fun z ↦ ϕ z t) volume)
    (hFt : ∀ t > 0, Integrable (fun x ↦ F x t) volume)
    (hI2 : ∀ t > 0, Integrable
      (fun p : EuclideanSpace ℝ (Fin d) × (ℝ × EuclideanSpace ℝ (Fin d)) ↦
        j (p.1 - p.2.2) (t - p.2.1) * ϕ p.2.2 p.2.1)
      (volume.prod ((volume.restrict (Ioo 0 t)).prod volume)))
    (hLϕ : IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) *
      MeasureTheory.angularFourierEuclidean (fun z ↦ (ϕ z t : ℂ)) k) (Ioi 0))
    (hLj : IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) *
      MeasureTheory.angularFourierEuclidean (fun x ↦ (j x t : ℂ)) k) (Ioi 0))
    (hLF : IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) *
      MeasureTheory.angularFourierEuclidean (fun x ↦ (F x t : ℂ)) k) (Ioi 0)) :
    (1 - fourierLaplaceNd ϕ k s) * fourierLaplaceNd j k s =
      fourierLaplaceNd ϕ k s * MeasureTheory.angularFourierEuclidean (fun x ↦ (ρ₀ x : ℂ)) k +
        fourierLaplaceNd F k s := by
  let c₀ : ℂ := MeasureTheory.angularFourierEuclidean (fun x ↦ (ρ₀ x : ℂ)) k
  have h1 : IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) *
      (MeasureTheory.angularFourierEuclidean (fun z ↦ (ϕ z t : ℂ)) k * c₀)) (Ioi 0) :=
    Integrable.congr (hLϕ.mul_const c₀) (ae_of_all _ fun _ ↦ by dsimp only; ring)
  have h2 := integrableOn_exp_Ioo_conv' hLj hLϕ
  have hconv := oneSidedLaplace_Ioo_conv' hLj hLϕ
  rw [← fourierLaplaceNd_def, ← fourierLaplaceNd_def, PaleyWiener.oneSidedLaplace_def] at hconv
  have hsum : fourierLaplaceNd j k s =
      fourierLaplaceNd ϕ k s * c₀ + fourierLaplaceNd j k s * fourierLaplaceNd ϕ k s +
        fourierLaplaceNd F k s := by
    nth_rw 1 [fourierLaplaceNd_def, PaleyWiener.oneSidedLaplace_def]
    have hcongr : EqOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) *
        MeasureTheory.angularFourierEuclidean (fun x ↦ (j x t : ℂ)) k)
        (fun t : ℝ ↦ (Complex.exp (-s * (t : ℂ)) *
            (MeasureTheory.angularFourierEuclidean (fun z ↦ (ϕ z t : ℂ)) k * c₀) +
          Complex.exp (-s * (t : ℂ)) * ∫ τ in Ioo 0 t,
            MeasureTheory.angularFourierEuclidean (fun x ↦ (j x (t - τ) : ℂ)) k *
              MeasureTheory.angularFourierEuclidean (fun z ↦ (ϕ z τ : ℂ)) k) +
          Complex.exp (-s * (t : ℂ)) *
            MeasureTheory.angularFourierEuclidean (fun x ↦ (F x t : ℂ)) k) (Ioi 0) := by
      intro t (ht : 0 < t); dsimp only
      have hjt : (fun x : EuclideanSpace ℝ (Fin d) ↦ (j x t : ℂ)) =
          fun x ↦ (mesoscopicFluxRHS ρ₀ ϕ j F x t : ℂ) := by
        ext x; rw [hj t ht x]
      rw [hjt, angularFourierEuclidean_mesoscopicFluxRHS hρ₀ (hϕt t ht) (hFt t ht) (hI2 t ht) k,
        mul_add, mul_add]
    have h12 : IntegrableOn (fun t : ℝ ↦
        Complex.exp (-s * (t : ℂ)) *
            (MeasureTheory.angularFourierEuclidean (fun z ↦ (ϕ z t : ℂ)) k * c₀) +
          Complex.exp (-s * (t : ℂ)) * ∫ τ in Ioo 0 t,
            MeasureTheory.angularFourierEuclidean (fun x ↦ (j x (t - τ) : ℂ)) k *
              MeasureTheory.angularFourierEuclidean (fun z ↦ (ϕ z τ : ℂ)) k) (Ioi 0) := h1.add h2
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_add h12 hLF,
      integral_add h1 h2, hconv]
    rw [show (∫ t in Ioi (0 : ℝ), Complex.exp (-s * (t : ℂ)) *
        MeasureTheory.angularFourierEuclidean (fun x ↦ (F x t : ℂ)) k) =
      fourierLaplaceNd F k s by rw [fourierLaplaceNd_def, PaleyWiener.oneSidedLaplace_def]]
    congr 2
    rw [fourierLaplaceNd_def, PaleyWiener.oneSidedLaplace_def, ← integral_mul_const]
    exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring
  dsimp only [c₀] at hsum
  linear_combination hsum

/-- Closed-form Fourier–Laplace flux
$\mathcal{L}[\mathcal{F}[j]](\vec{k}, s) =
(\mathcal{L}[\mathcal{F}[\phi]](\vec{k}, s)\,\mathcal{F}[\rho_0](\vec{k}) +
\mathcal{L}[\mathcal{F}[F]](\vec{k}, s)) / (1 - \mathcal{L}[\mathcal{F}[\phi]](\vec{k}, s))$
when $\mathcal{L}[\mathcal{F}[\phi]](\vec{k}, s) \ne 1$. -/
theorem fourierLaplaceNd_of_mesoscopicFluxRHS {d : ℕ} {ρ₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    {ϕ j F : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {k : EuclideanSpace ℝ (Fin d)} {s : ℂ}
    (hj : ∀ t > 0, ∀ x : EuclideanSpace ℝ (Fin d), j x t = mesoscopicFluxRHS ρ₀ ϕ j F x t)
    (hρ₀ : Integrable ρ₀ volume)
    (hϕt : ∀ t > 0, Integrable (fun z ↦ ϕ z t) volume)
    (hFt : ∀ t > 0, Integrable (fun x ↦ F x t) volume)
    (hI2 : ∀ t > 0, Integrable
      (fun p : EuclideanSpace ℝ (Fin d) × (ℝ × EuclideanSpace ℝ (Fin d)) ↦
        j (p.1 - p.2.2) (t - p.2.1) * ϕ p.2.2 p.2.1)
      (volume.prod ((volume.restrict (Ioo 0 t)).prod volume)))
    (hLϕ : IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) *
      MeasureTheory.angularFourierEuclidean (fun z ↦ (ϕ z t : ℂ)) k) (Ioi 0))
    (hLj : IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) *
      MeasureTheory.angularFourierEuclidean (fun x ↦ (j x t : ℂ)) k) (Ioi 0))
    (hLF : IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) *
      MeasureTheory.angularFourierEuclidean (fun x ↦ (F x t : ℂ)) k) (Ioi 0))
    (hne : fourierLaplaceNd ϕ k s ≠ 1) :
    fourierLaplaceNd j k s =
      (fourierLaplaceNd ϕ k s * MeasureTheory.angularFourierEuclidean (fun x ↦ (ρ₀ x : ℂ)) k +
        fourierLaplaceNd F k s) / (1 - fourierLaplaceNd ϕ k s) := by
  rw [eq_div_iff (sub_ne_zero.mpr hne.symm), mul_comm]
  exact fourierLaplaceNd_mesoscopicFlux_linear hj hρ₀ hϕt hFt hI2 hLϕ hLj hLF

private lemma integrable_survivalKernelNd {d : ℕ} {ϕ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {s : ℂ}
    (hs : 0 < s.re)
    (hϕ : Integrable (Function.uncurry ϕ) (volume.prod (volume.restrict (Ioi 0)))) :
    Integrable (Function.uncurry fun t τ : ℝ ↦
      if t < τ then Complex.exp (-s * (t : ℂ)) *
        ((∫ y : EuclideanSpace ℝ (Fin d), ϕ y τ : ℝ) : ℂ) else 0)
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
  let μ₀ : Measure ℝ := volume.restrict (Ioi 0)
  have hg : Integrable (fun τ : ℝ ↦ ((∫ y : EuclideanSpace ℝ (Fin d), ϕ y τ : ℝ) : ℂ)) μ₀ :=
    Complex.ofRealCLM.integrable_comp hϕ.integral_prod_right
  have he : Integrable (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ))) μ₀ := by
    have hreal : IntegrableOn (fun t : ℝ ↦ Real.exp (-s.re * t)) (Ioi 0) volume := by
      simpa [neg_mul] using integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hs) 0
    exact hreal.mono' (Continuous.aestronglyMeasurable (by fun_prop))
      (ae_of_all _ fun t ↦ by rw [Complex.norm_exp]; exact le_of_eq (by simp [Complex.mul_re]))
  refine ((he.mul_prod hg).indicator (isOpen_lt continuous_fst continuous_snd).measurableSet).congr
    (ae_of_all _ fun p ↦ ?_)
  dsimp only [Function.uncurry, Set.indicator]; rfl

private lemma integral_survivalKernelNd_right {d : ℕ} (ϕ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (s : ℂ)
    {t : ℝ} (ht : 0 < t) :
    (∫ τ in Ioi (0 : ℝ), if t < τ then Complex.exp (-s * (t : ℂ)) *
        ((∫ y : EuclideanSpace ℝ (Fin d), ϕ y τ : ℝ) : ℂ) else 0) =
      Complex.exp (-s * (t : ℂ)) * (survivalProbNd ϕ t : ℂ) := by
  have hind : (fun τ : ℝ ↦ if t < τ then Complex.exp (-s * (t : ℂ)) *
        ((∫ y : EuclideanSpace ℝ (Fin d), ϕ y τ : ℝ) : ℂ) else 0) =
      Set.indicator (Ioi t) (fun τ ↦ Complex.exp (-s * (t : ℂ)) *
        ((∫ y : EuclideanSpace ℝ (Fin d), ϕ y τ : ℝ) : ℂ)) := by
    ext τ; dsimp only [Set.indicator]; rfl
  rw [hind, setIntegral_indicator measurableSet_Ioi, inter_eq_right.mpr (Ioi_subset_Ioi ht.le),
    integral_const_mul, integral_complex_ofReal, ← survivalProbNd_def]

/-- Exponentially damped integrability on $(0, \infty)$ of `survivalProbNd ϕ` for
$\mathrm{Re}(s) > 0$ and $\phi \in L^1(\mathbb{R}^d \times (0, \infty))$. -/
theorem integrableOn_exp_mul_survivalProbNd {d : ℕ} {ϕ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {s : ℂ}
    (hs : 0 < s.re)
    (hϕ : Integrable (Function.uncurry ϕ) (volume.prod (volume.restrict (Ioi 0)))) :
    IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * (survivalProbNd ϕ t : ℂ)) (Ioi 0) := by
  refine (integrable_survivalKernelNd hs hϕ).integral_prod_left.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  exact integral_survivalKernelNd_right ϕ s ht

/-- Laplace transform
$\mathcal{L}[\Psi](s) = \frac{1}{s}\left(1 - \int_{\mathbb{R}^d}
\mathcal{L}[\phi(\vec{y}, \cdot)](s)\,\mathrm{d}\vec{y}\right)$
of the multidimensional survival probability for $\mathrm{Re}(s) > 0$. -/
theorem oneSidedLaplace_survivalProbNd {d : ℕ} {ϕ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {s : ℂ}
    (hs : 0 < s.re)
    (hϕ : Integrable (Function.uncurry ϕ) (volume.prod (volume.restrict (Ioi 0))))
    (hnorm : ∫ τ in Ioi (0 : ℝ), ∫ y : EuclideanSpace ℝ (Fin d), ϕ y τ = 1) :
    PaleyWiener.oneSidedLaplace (fun t ↦ (survivalProbNd ϕ t : ℂ)) s =
      (1 - ∫ y : EuclideanSpace ℝ (Fin d),
        PaleyWiener.oneSidedLaplace (fun τ ↦ (ϕ y τ : ℂ)) s) / s := by
  have hs_ne : s ≠ 0 := fun h ↦ by simp [h] at hs
  let μ₀ : Measure ℝ := volume.restrict (Ioi 0)
  let g : ℝ → ℝ := fun τ ↦ ∫ y : EuclideanSpace ℝ (Fin d), ϕ y τ
  have hg : Integrable (fun τ : ℝ ↦ (g τ : ℂ)) μ₀ :=
    Complex.ofRealCLM.integrable_comp hϕ.integral_prod_right
  have heg : Integrable (fun τ : ℝ ↦ Complex.exp (-s * (τ : ℂ)) * (g τ : ℂ)) μ₀ :=
    integrableOn_cexp_mul_ofReal' hs.le hϕ.integral_prod_right
  have hK := integrable_survivalKernelNd hs hϕ
  have hlhs : PaleyWiener.oneSidedLaplace (fun t ↦ (survivalProbNd ϕ t : ℂ)) s =
      ∫ t, ∫ τ, (if t < τ then Complex.exp (-s * (t : ℂ)) * (g τ : ℂ) else 0) ∂μ₀ ∂μ₀ := by
    rw [PaleyWiener.oneSidedLaplace_def]
    exact setIntegral_congr_fun measurableSet_Ioi fun t ht ↦
      (integral_survivalKernelNd_right ϕ s ht).symm
  rw [hlhs, integral_integral_swap hK]
  have hftc : ∀ τ > (0 : ℝ),
      (∫ t in Ioo 0 τ, Complex.exp (-s * (t : ℂ))) = (1 - Complex.exp (-s * (τ : ℂ))) / s := by
    intro τ hτ
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hτ.le]
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) τ,
        HasDerivAt (fun u : ℝ ↦ -Complex.exp (-s * (u : ℂ)) / s)
          (Complex.exp (-s * (t : ℂ))) t := fun t _ ↦
      (((((hasDerivAt_id t).ofReal_comp).const_mul (-s)).cexp.neg).div_const s).congr_deriv
        (by simp [hs_ne])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (by fun_prop) 0 τ)]
    simp [div_eq_mul_inv]; ring
  have hrhs1 : (∫ τ, ∫ t, (if t < τ then Complex.exp (-s * (t : ℂ)) * (g τ : ℂ) else 0) ∂μ₀ ∂μ₀) =
      ∫ τ in Ioi (0 : ℝ), ((1 - Complex.exp (-s * (τ : ℂ))) / s) * (g τ : ℂ) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun τ (hτ : 0 < τ) ↦ ?_
    have hind : (fun t : ℝ ↦ if t < τ then Complex.exp (-s * (t : ℂ)) * (g τ : ℂ) else 0) =
        Set.indicator (Iio τ) (fun t ↦ Complex.exp (-s * (t : ℂ)) * (g τ : ℂ)) := by
      ext t; dsimp only [Set.indicator]; rfl
    rw [hind, setIntegral_indicator measurableSet_Iio, Ioi_inter_Iio, integral_mul_const, hftc τ hτ]
  have hswap_y : (∫ τ in Ioi (0 : ℝ), Complex.exp (-s * (τ : ℂ)) * (g τ : ℂ)) =
      ∫ y : EuclideanSpace ℝ (Fin d), PaleyWiener.oneSidedLaplace (fun τ ↦ (ϕ y τ : ℂ)) s := by
    let F : EuclideanSpace ℝ (Fin d) → ℝ → ℂ := fun y τ ↦ Complex.exp (-s * (τ : ℂ)) * (ϕ y τ : ℂ)
    have hF : Integrable (Function.uncurry F) (volume.prod μ₀) := by
      refine hϕ.norm.mono'
        ((Continuous.aestronglyMeasurable (by fun_prop)).mul
          (Complex.continuous_ofReal.comp_aestronglyMeasurable hϕ.aestronglyMeasurable)) ?_
      have hae_pos : ∀ᵐ p : EuclideanSpace ℝ (Fin d) × ℝ ∂volume.prod μ₀, 0 < p.2 := by
        rw [ae_iff, show {p : EuclideanSpace ℝ (Fin d) × ℝ | ¬ 0 < p.2} =
            univ ×ˢ (Ioi (0 : ℝ))ᶜ by ext p; simp,
          Measure.prod_prod, Measure.restrict_apply measurableSet_Ioi.compl,
          compl_inter_self, measure_empty, mul_zero]
      filter_upwards [hae_pos] with p hp
      dsimp only [Function.uncurry, F]; rw [norm_mul, Complex.norm_exp, Complex.norm_real]
      exact mul_le_of_le_one_left (norm_nonneg _) (cexp_neg_mul_re_le_one' hs.le (le_of_lt hp))
    have hl : (∫ τ in Ioi (0 : ℝ), Complex.exp (-s * (τ : ℂ)) * (g τ : ℂ)) =
        ∫ τ, (∫ y : EuclideanSpace ℝ (Fin d), F y τ) ∂μ₀ :=
      setIntegral_congr_fun measurableSet_Ioi fun τ _ ↦ by
        dsimp only [F, g]; rw [← integral_complex_ofReal, ← integral_const_mul]
    rw [hl, ← integral_integral_swap hF]
    dsimp only [F, μ₀]
    simp_rw [← PaleyWiener.oneSidedLaplace_def]
  rw [hrhs1]
  have hlin : ∀ τ : ℝ, ((1 - Complex.exp (-s * (τ : ℂ))) / s) * (g τ : ℂ) =
      s⁻¹ * (g τ : ℂ) - s⁻¹ * (Complex.exp (-s * (τ : ℂ)) * (g τ : ℂ)) := fun _ ↦ by
    field_simp [hs_ne]
  simp_rw [hlin]
  rw [integral_sub (hg.const_mul s⁻¹) (heg.const_mul s⁻¹), integral_const_mul, integral_const_mul,
    hswap_y, show (∫ τ in Ioi (0 : ℝ), (g τ : ℂ)) = 1 by
      dsimp only [g]; rw [integral_complex_ofReal, hnorm, Complex.ofReal_one]]
  field_simp [hs_ne]

/-- Under independence $\phi(\vec{y}, \tau) = w(\vec{y}) \eta(\tau)$ with normalized densities
$w$ on $\mathbb{R}^d$ and $\eta$ on $(0, \infty)$,
$\mathcal{L}[\Psi](s) = (1 - \mathcal{L}[\eta](s)) / s$ for $\mathrm{Re}(s) > 0$. -/
theorem oneSidedLaplace_survivalProbNd_mul {d : ℕ} {w : EuclideanSpace ℝ (Fin d) → ℝ}
    {η : ℝ → ℝ} {s : ℂ} (hs : 0 < s.re) (hw_int : Integrable w volume)
    (hw : ∫ y : EuclideanSpace ℝ (Fin d), w y = 1)
    (hη_int : IntegrableOn η (Ioi 0) volume) (hη : ∫ τ in Ioi (0 : ℝ), η τ = 1) :
    PaleyWiener.oneSidedLaplace (fun t ↦ (survivalProbNd (fun y τ ↦ w y * η τ) t : ℂ)) s =
      (1 - PaleyWiener.oneSidedLaplace (fun τ ↦ (η τ : ℂ)) s) / s := by
  have hnorm : (∫ τ in Ioi (0 : ℝ), ∫ y : EuclideanSpace ℝ (Fin d), w y * η τ) = 1 := by
    simp_rw [integral_mul_const, hw, one_mul, hη]
  have hprod : Integrable (Function.uncurry fun y τ ↦ w y * η τ)
      (volume.prod (volume.restrict (Ioi 0))) := hw_int.mul_prod hη_int
  rw [oneSidedLaplace_survivalProbNd hs hprod hnorm]
  have hfac : ∀ y : EuclideanSpace ℝ (Fin d),
      PaleyWiener.oneSidedLaplace (fun τ ↦ ((w y * η τ : ℝ) : ℂ)) s =
        (w y : ℂ) * PaleyWiener.oneSidedLaplace (fun τ ↦ (η τ : ℂ)) s := fun y ↦ by
    rw [PaleyWiener.oneSidedLaplace_def, PaleyWiener.oneSidedLaplace_def, ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by push_cast; ring
  simp_rw [hfac, integral_mul_const, integral_complex_ofReal, hw, Complex.ofReal_one, one_mul]

/-- $d$-dimensional reaction-diffusion Montroll–Weiss Fourier–Laplace expression
$\frac{\mathcal{F}[\rho_0](\vec{k}) + \mathcal{L}[\mathcal{F}[F]](\vec{k}, s)}
{1 - \mathcal{F}[w](\vec{k})\,\mathcal{L}[\eta](s)} \frac{1 - \mathcal{L}[\eta](s)}{s}$. -/
def mesoscopicReactionTransformNd {d : ℕ} (ρ₀ w : EuclideanSpace ℝ (Fin d) → ℝ) (η : ℝ → ℝ)
    (F : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (k : EuclideanSpace ℝ (Fin d)) (s : ℂ) : ℂ :=
  ((MeasureTheory.angularFourierEuclidean (fun x ↦ (ρ₀ x : ℂ)) k + fourierLaplaceNd F k s) /
    (1 - MeasureTheory.angularFourierEuclidean (fun x ↦ (w x : ℂ)) k *
      PaleyWiener.oneSidedLaplace (fun τ ↦ (η τ : ℂ)) s)) *
    ((1 - PaleyWiener.oneSidedLaplace (fun τ ↦ (η τ : ℂ)) s) / s)

/-- Definitional unfolding of `mesoscopicReactionTransformNd`. -/
lemma mesoscopicReactionTransformNd_def {d : ℕ} (ρ₀ w : EuclideanSpace ℝ (Fin d) → ℝ) (η : ℝ → ℝ)
    (F : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (k : EuclideanSpace ℝ (Fin d)) (s : ℂ) :
    mesoscopicReactionTransformNd ρ₀ w η F k s =
      ((MeasureTheory.angularFourierEuclidean (fun x ↦ (ρ₀ x : ℂ)) k + fourierLaplaceNd F k s) /
        (1 - MeasureTheory.angularFourierEuclidean (fun x ↦ (w x : ℂ)) k *
          PaleyWiener.oneSidedLaplace (fun τ ↦ (η τ : ℂ)) s)) *
        ((1 - PaleyWiener.oneSidedLaplace (fun τ ↦ (η τ : ℂ)) s) / s) := by rfl

/-- **Reaction-diffusion Montroll–Weiss equation** in $d$ dimensions: for an uncoupled CTRW
$\phi(\vec{y}, \tau) = w(\vec{y}) \eta(\tau)$ with reaction term $F(\vec{x}, t)$, any density
$\rho$ and flux $j$ satisfying the mesoscopic master and flux equations on $t > 0$ satisfy
$\mathcal{L}[\mathcal{F}[\rho]](\vec{k}, s) =
\mathrm{mesoscopicReactionTransformNd}\,\rho_0\,w\,\eta\,F\,\vec{k}\,s$. -/
theorem fourierLaplaceNd_eq_mesoscopicReaction_montrollWeiss {d : ℕ}
    {ρ₀ w : EuclideanSpace ℝ (Fin d) → ℝ} {η : ℝ → ℝ}
    {j ρ F : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {k : EuclideanSpace ℝ (Fin d)} {s : ℂ}
    (hs : 0 < s.re)
    (hρ : ∀ t > 0, ∀ x : EuclideanSpace ℝ (Fin d),
      ρ x t = mesoscopicMasterRHS ρ₀ (fun y τ ↦ w y * η τ) j x t)
    (hj : ∀ t > 0, ∀ x : EuclideanSpace ℝ (Fin d),
      j x t = mesoscopicFluxRHS ρ₀ (fun y τ ↦ w y * η τ) j F x t)
    (hρ₀ : Integrable ρ₀ volume) (hw_int : Integrable w volume)
    (hw : ∫ y : EuclideanSpace ℝ (Fin d), w y = 1)
    (hη_int : IntegrableOn η (Ioi 0) volume) (hη : ∫ τ in Ioi (0 : ℝ), η τ = 1)
    (hFt : ∀ t > 0, Integrable (fun x ↦ F x t) volume)
    (hjψ : ∀ t > 0, Integrable
      (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦
        j q.1 (t - q.2) * survivalProbNd (fun y τ ↦ w y * η τ) q.2)
      (volume.prod (volume.restrict (Ioo 0 t))))
    (hI2 : ∀ t > 0, Integrable
      (fun q : EuclideanSpace ℝ (Fin d) × (ℝ × EuclideanSpace ℝ (Fin d)) ↦
        j (q.1 - q.2.2) (t - q.2.1) * (w q.2.2 * η q.2.1))
      (volume.prod ((volume.restrict (Ioo 0 t)).prod volume)))
    (hLj : IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) *
      MeasureTheory.angularFourierEuclidean (fun x ↦ (j x t : ℂ)) k) (Ioi 0))
    (hLF : IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) *
      MeasureTheory.angularFourierEuclidean (fun x ↦ (F x t : ℂ)) k) (Ioi 0))
    (hne : MeasureTheory.angularFourierEuclidean (fun x ↦ (w x : ℂ)) k *
      PaleyWiener.oneSidedLaplace (fun τ ↦ (η τ : ℂ)) s ≠ 1) :
    fourierLaplaceNd ρ k s = mesoscopicReactionTransformNd ρ₀ w η F k s := by
  let ϕ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ := fun y τ ↦ w y * η τ
  have hs_ne : s ≠ 0 := fun h ↦ by simp [h] at hs
  have hLψ := integrableOn_exp_mul_survivalProbNd (ϕ := ϕ) hs (hw_int.mul_prod hη_int)
  have hLϕ : IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) *
      MeasureTheory.angularFourierEuclidean (fun z ↦ (ϕ z t : ℂ)) k) (Ioi 0) := by
    have hF : ∀ t : ℝ, MeasureTheory.angularFourierEuclidean (fun z ↦ (ϕ z t : ℂ)) k =
        MeasureTheory.angularFourierEuclidean (fun z ↦ (w z : ℂ)) k * (η t : ℂ) := fun t ↦ by
      dsimp only [ϕ]
      rw [MeasureTheory.angularFourierEuclidean_apply, MeasureTheory.angularFourierEuclidean_apply,
        ← integral_mul_const]
      exact integral_congr_ae (ae_of_all _ fun _ ↦ by push_cast; ring)
    exact Integrable.congr ((integrableOn_cexp_mul_ofReal' hs.le hη_int).const_mul _)
      (ae_of_all _ fun t ↦ by dsimp only; rw [hF t]; ring)
  have hFL_ϕ := fourierLaplaceNd_mul w η k s
  rw [fourierLaplaceNd_of_mesoscopicMasterRHS hρ hρ₀ hjψ hLψ hLj,
    fourierLaplaceNd_of_mesoscopicFluxRHS hj hρ₀ (fun t _ ↦ hw_int.mul_const (η t)) hFt hI2 hLϕ
      hLj hLF (by rwa [hFL_ϕ]),
    oneSidedLaplace_survivalProbNd_mul hs hw_int hw hη_int hη, hFL_ϕ,
    mesoscopicReactionTransformNd_def]
  field_simp [hs_ne, sub_ne_zero.mpr hne.symm]; ring

/-- Specialization of `fourierLaplaceNd_eq_mesoscopicReaction_montrollWeiss` to a density-dependent
reaction rate $F(\rho(\vec{x}, t))$ with $F : \mathbb{R} \to \mathbb{R}$. -/
theorem fourierLaplaceNd_eq_mesoscopicReaction_montrollWeiss_comp {d : ℕ}
    {ρ₀ w : EuclideanSpace ℝ (Fin d) → ℝ} {η F : ℝ → ℝ}
    {j ρ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {k : EuclideanSpace ℝ (Fin d)} {s : ℂ}
    (hs : 0 < s.re)
    (hρ : ∀ t > 0, ∀ x : EuclideanSpace ℝ (Fin d),
      ρ x t = mesoscopicMasterRHS ρ₀ (fun y τ ↦ w y * η τ) j x t)
    (hj : ∀ t > 0, ∀ x : EuclideanSpace ℝ (Fin d),
      j x t = mesoscopicFluxRHS ρ₀ (fun y τ ↦ w y * η τ) j (fun y τ ↦ F (ρ y τ)) x t)
    (hρ₀ : Integrable ρ₀ volume) (hw_int : Integrable w volume)
    (hw : ∫ y : EuclideanSpace ℝ (Fin d), w y = 1)
    (hη_int : IntegrableOn η (Ioi 0) volume) (hη : ∫ τ in Ioi (0 : ℝ), η τ = 1)
    (hFt : ∀ t > 0, Integrable (fun x ↦ F (ρ x t)) volume)
    (hjψ : ∀ t > 0, Integrable
      (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦
        j q.1 (t - q.2) * survivalProbNd (fun y τ ↦ w y * η τ) q.2)
      (volume.prod (volume.restrict (Ioo 0 t))))
    (hI2 : ∀ t > 0, Integrable
      (fun q : EuclideanSpace ℝ (Fin d) × (ℝ × EuclideanSpace ℝ (Fin d)) ↦
        j (q.1 - q.2.2) (t - q.2.1) * (w q.2.2 * η q.2.1))
      (volume.prod ((volume.restrict (Ioo 0 t)).prod volume)))
    (hLj : IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) *
      MeasureTheory.angularFourierEuclidean (fun x ↦ (j x t : ℂ)) k) (Ioi 0))
    (hLF : IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) *
      MeasureTheory.angularFourierEuclidean (fun x ↦ (F (ρ x t) : ℂ)) k) (Ioi 0))
    (hne : MeasureTheory.angularFourierEuclidean (fun x ↦ (w x : ℂ)) k *
      PaleyWiener.oneSidedLaplace (fun τ ↦ (η τ : ℂ)) s ≠ 1) :
    fourierLaplaceNd ρ k s = mesoscopicReactionTransformNd ρ₀ w η (fun x t ↦ F (ρ x t)) k s :=
  fourierLaplaceNd_eq_mesoscopicReaction_montrollWeiss hs hρ hj hρ₀ hw_int hw hη_int hη hFt hjψ
    hI2 hLj hLF hne

end MesoscopicTransforms

/-! ### Section 3: Multidimensional Spatial Rescaling -/

section Rescaling

/-- Rescaled $d$-dimensional jump-length PDF $w_h(\vec{x}) = w(h^{-1} \vec{x}) / h^d$. -/
def rescaledJumpPDFNd {d : ℕ} (h : ℝ) (w : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  w (h⁻¹ • x) / h ^ d

/-- Definitional unfolding of `rescaledJumpPDFNd`. -/
lemma rescaledJumpPDFNd_def {d : ℕ} (h : ℝ) (w : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    rescaledJumpPDFNd h w x = w (h⁻¹ • x) / h ^ d := by rfl

/-- Mass preservation of `rescaledJumpPDFNd` on $\mathbb{R}^d$ for $h > 0$. -/
theorem integral_rescaledJumpPDFNd {d : ℕ} {h : ℝ} (hh : 0 < h)
    (w : EuclideanSpace ℝ (Fin d) → ℝ) :
    (∫ x : EuclideanSpace ℝ (Fin d), rescaledJumpPDFNd h w x) =
      ∫ u : EuclideanSpace ℝ (Fin d), w u := by
  have hhd : h ^ d ≠ 0 := (pow_pos hh d).ne'
  rw [show rescaledJumpPDFNd h w = fun x ↦ (h ^ d)⁻¹ * w (h⁻¹ • x) by
      ext x; simp [rescaledJumpPDFNd_def, div_eq_mul_inv, mul_comm],
    integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg volume w hh.le,
    finrank_euclideanSpace_fin, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hhd, one_mul]

/-- Spatial Fourier scaling of `rescaledJumpPDFNd`:
$\mathcal{F}[w_h](\vec{k}) = \mathcal{F}[w](h \vec{k})$ for $h > 0$. -/
theorem angularFourierEuclidean_rescaledJumpPDFNd {d : ℕ} {h : ℝ} (hh : 0 < h)
    (w : EuclideanSpace ℝ (Fin d) → ℝ) (k : EuclideanSpace ℝ (Fin d)) :
    MeasureTheory.angularFourierEuclidean (fun x ↦ (rescaledJumpPDFNd h w x : ℂ)) k =
      MeasureTheory.angularFourierEuclidean (fun u ↦ (w u : ℂ)) (h • k) := by
  have hhd : (h ^ d : ℝ) ≠ 0 := (pow_pos hh d).ne'
  rw [MeasureTheory.angularFourierEuclidean_apply, MeasureTheory.angularFourierEuclidean_apply]
  have hrew : (fun x : EuclideanSpace ℝ (Fin d) ↦
      (rescaledJumpPDFNd h w x : ℂ) * Complex.exp (-Complex.I * ⟪x, k⟫_ℝ)) =
      fun x ↦ (((h ^ d)⁻¹ : ℝ) : ℂ) *
        ((w (h⁻¹ • x) : ℂ) * Complex.exp (-Complex.I * ⟪h⁻¹ • x, h • k⟫_ℝ)) := by
    ext x
    have hinner : ⟪h⁻¹ • x, h • k⟫_ℝ = ⟪x, k⟫_ℝ := by
      rw [inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial, ← mul_assoc,
        inv_mul_cancel₀ hh.ne', one_mul]
    rw [rescaledJumpPDFNd_def, hinner, div_eq_mul_inv]; push_cast; ring
  rw [hrew, integral_const_mul,
    Measure.integral_comp_inv_smul_of_nonneg volume (fun u : EuclideanSpace ℝ (Fin d) ↦
      (w u : ℂ) * Complex.exp (-Complex.I * ⟪u, h • k⟫_ℝ)) hh.le,
    finrank_euclideanSpace_fin, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
    inv_mul_cancel₀ hhd, Complex.ofReal_one, one_mul]

/-- Rescaled $d$-dimensional reaction-diffusion Montroll–Weiss transform for $r, h > 0$. -/
theorem mesoscopicReactionTransformNd_rescaled {d : ℕ} {r h : ℝ} (hr : 0 < r) (hh : 0 < h)
    (ρ₀ w : EuclideanSpace ℝ (Fin d) → ℝ) (η : ℝ → ℝ)
    (F : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (k : EuclideanSpace ℝ (Fin d)) (s : ℂ) :
    mesoscopicReactionTransformNd ρ₀ (rescaledJumpPDFNd h w) (rescaledWaitingPDF r η) F k s =
      ((MeasureTheory.angularFourierEuclidean (fun x ↦ (ρ₀ x : ℂ)) k + fourierLaplaceNd F k s) /
        (1 - MeasureTheory.angularFourierEuclidean (fun u ↦ (w u : ℂ)) (h • k) *
          PaleyWiener.oneSidedLaplace (fun τ ↦ (η τ : ℂ)) ((r : ℂ) * s))) *
        ((1 - PaleyWiener.oneSidedLaplace (fun τ ↦ (η τ : ℂ)) ((r : ℂ) * s)) / s) := by
  rw [mesoscopicReactionTransformNd_def, angularFourierEuclidean_rescaledJumpPDFNd hh w k,
    oneSidedLaplace_rescaledWaitingPDF hr η s]

end Rescaling

end Papers.arxiv_2503_13096
