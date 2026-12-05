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

public import PaperLib.Analysis.ODE.IntegratingFactor
public import Papers.arxiv_2511_07453.Orthogonality
public import Papers.arxiv_2511_07453.ShiftEquivalence

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3.3 Modal Projection Coefficients and Duhamel Integrating-Factor ODEs

Formalizes the modal projection coefficients (`\eqref{Gs1}`–`\eqref{Gs2}`, `\eqref{CI}`), the
Duhamel modal time coefficient (`\eqref{solEDO}`) via `ODE.forwardIntegratingFactor`, dispersion
rate matching, ODE uniqueness, and the single-mode nonhomogeneous shifted solution of Section 3.3
of Umbricht, Rubio, and Tarzia (`arXiv:2511.07453v1`).

## Main declarations

* `Papers.arxiv_2511_07453.modalNormSq`,
  `Papers.arxiv_2511_07453.modalBilayerCoeff`,
  `Papers.arxiv_2511_07453.modalInitCoeff`,
  `Papers.arxiv_2511_07453.modalSourceCoeff`,
  `Papers.arxiv_2511_07453.paperSourceCoeff1`,
  `Papers.arxiv_2511_07453.paperSourceCoeff2`: coupled bilayer norm, repaired coupled source
  and initial-condition coefficients (`\eqref{CI}`), and paper layer-wise projections
  (`\eqref{Gs1}`–`\eqref{Gs2}`).
* `Papers.arxiv_2511_07453.modalTimeCoeff`,
  `Papers.arxiv_2511_07453.modalTimeCoeff_eq_exp_mul`,
  `Papers.arxiv_2511_07453.shifted_ode_rates_eq`,
  `Papers.arxiv_2511_07453.hasDerivAt_modalTimeCoeff`,
  `Papers.arxiv_2511_07453.eq_modalTimeCoeff_of_hasDerivAt`: Duhamel integrating-factor time
  coefficient (`\eqref{solEDO}`) and uniqueness.
* `Papers.arxiv_2511_07453.nonhomogMode_isShiftedBilayerSolution`: single-mode nonhomogeneous
  solution to the shifted bilayer CDRS system.

## Source correspondence & errata

- `Paper_GUDRDT_5NOV2025.tex`, Section 3.3 (`\label{SolNoHomegeneo2}`–`\label{CI}`, lines
  587–647).
- Erratum 3 (`Paper_GUDRDT_5NOV2025.tex:610-639`): `modalSourceCoeff` supplies the coupled
  orthogonality-compatible modal source (`\bar{A}_{n,p} = \bar{B}_{n,p}`), contrasted with the
  uncoupled `paperSourceCoeff1`/`paperSourceCoeff2` in `NonhomogSeries.lean`.
-/

public section

noncomputable section

namespace Papers.arxiv_2511_07453

open Filter InnerProductSpace Laplacian MeasureTheory Set
open scoped Interval intervalIntegral

/-! ### 1. Duhamel Modal ODE and Projection Coefficients -/

/-- Weighted bilayer squared norm `‖(f₁ u₁, f₂ u₂)‖²` from the denominator of `\eqref{CI}`. -/
def modalNormSq (d : DimlessCoefficients) (sp : ShiftedCoefficients)
    (f1 f2 u1 u2 : ℝ → ℝ) : ℝ :=
  bilayerInner (bilayerWeight d sp) d.x1Bar d.wBar
    (fun x y ↦ f1 x * u1 y) (fun x y ↦ f2 x * u2 y)
    (fun x y ↦ f1 x * u1 y) (fun x y ↦ f2 x * u2 y)

theorem modalNormSq_def : modalNormSq = fun d sp f1 f2 u1 u2 ↦
    bilayerInner (bilayerWeight d sp) d.x1Bar d.wBar
      (fun x y ↦ f1 x * u1 y) (fun x y ↦ f2 x * u2 y)
      (fun x y ↦ f1 x * u1 y) (fun x y ↦ f2 x * u2 y) := by rfl

@[simp] theorem modalNormSq_apply (d : DimlessCoefficients) (sp : ShiftedCoefficients)
    (f1 f2 u1 u2 : ℝ → ℝ) : modalNormSq d sp f1 f2 u1 u2 =
    bilayerInner (bilayerWeight d sp) d.x1Bar d.wBar
      (fun x y ↦ f1 x * u1 y) (fun x y ↦ f2 x * u2 y)
      (fun x y ↦ f1 x * u1 y) (fun x y ↦ f2 x * u2 y) := by rfl

/-- Strict positivity of `modalNormSq` on explicit unscaled eigenmodes when
`bilayerWeight d sp > 0`. -/
theorem modalNormSq_pos (d : DimlessCoefficients) (sp : ShiftedCoefficients)
    (hw : 0 < bilayerWeight d sp) (w1 eps A2 B2 w2 : ℝ) :
    0 < modalNormSq d sp (f1Mode sp.biABar w1) (f2Mode A2 B2 w2)
      (uMode sp.bi10Bar eps) (uMode sp.bi10Bar eps) :=
  bilayerInner_modes_normSq_pos d sp hw w1 eps A2 B2 w2

/-- Strict positivity of `modalNormSq` on explicit scaled eigenmodes `u₂ = q • u₁` when
`bilayerWeight d sp > 0`. -/
theorem modalNormSq_pos_scaled (d : DimlessCoefficients) (sp : ShiftedCoefficients)
    (hw : 0 < bilayerWeight d sp) (w1 eps A2 B2 w2 q : ℝ) :
    0 < modalNormSq d sp (f1Mode sp.biABar w1) (f2Mode A2 B2 w2)
      (uMode sp.bi10Bar eps) (q • uMode sp.bi10Bar eps) :=
  bilayerInner_modes_normSq_pos_scaled d sp hw w1 eps A2 B2 w2 q

/-- Weighted bilayer modal projection coefficient
`⟨(F₁, F₂), (f₁ u₁, f₂ u₂)⟩ / ‖(f₁ u₁, f₂ u₂)‖²`. -/
def modalBilayerCoeff (d : DimlessCoefficients) (sp : ShiftedCoefficients)
    (F1 F2 : EuclideanSpace ℝ (Fin 2) → ℝ) (f1 f2 u1 u2 : ℝ → ℝ) : ℝ :=
  bilayerInner (bilayerWeight d sp) d.x1Bar d.wBar
    (fun x y ↦ F1 (pt x y)) (fun x y ↦ F2 (pt x y))
    (fun x y ↦ f1 x * u1 y) (fun x y ↦ f2 x * u2 y) / modalNormSq d sp f1 f2 u1 u2

theorem modalBilayerCoeff_def : modalBilayerCoeff = fun d sp F1 F2 f1 f2 u1 u2 ↦
    bilayerInner (bilayerWeight d sp) d.x1Bar d.wBar
      (fun x y ↦ F1 (pt x y)) (fun x y ↦ F2 (pt x y))
      (fun x y ↦ f1 x * u1 y) (fun x y ↦ f2 x * u2 y) / modalNormSq d sp f1 f2 u1 u2 := by rfl

@[simp] theorem modalBilayerCoeff_apply (d : DimlessCoefficients) (sp : ShiftedCoefficients)
    (F1 F2 : EuclideanSpace ℝ (Fin 2) → ℝ) (f1 f2 u1 u2 : ℝ → ℝ) :
    modalBilayerCoeff d sp F1 F2 f1 f2 u1 u2 =
      bilayerInner (bilayerWeight d sp) d.x1Bar d.wBar
        (fun x y ↦ F1 (pt x y)) (fun x y ↦ F2 (pt x y))
        (fun x y ↦ f1 x * u1 y) (fun x y ↦ f2 x * u2 y) /
        modalNormSq d sp f1 f2 u1 u2 := by rfl

/-- Initial-condition modal coefficient `K_{n,p}` from `\eqref{CI}`. -/
def modalInitCoeff (d : DimlessCoefficients) (sp : ShiftedCoefficients)
    (Theta10 Theta20 : EuclideanSpace ℝ (Fin 2) → ℝ) (f1 f2 u1 u2 : ℝ → ℝ) : ℝ :=
  modalBilayerCoeff d sp Theta10 Theta20 f1 f2 u1 u2

theorem modalInitCoeff_def : modalInitCoeff = fun d sp Theta10 Theta20 f1 f2 u1 u2 ↦
    modalBilayerCoeff d sp Theta10 Theta20 f1 f2 u1 u2 := by rfl

@[simp] theorem modalInitCoeff_apply (d : DimlessCoefficients) (sp : ShiftedCoefficients)
    (Theta10 Theta20 : EuclideanSpace ℝ (Fin 2) → ℝ) (f1 f2 u1 u2 : ℝ → ℝ) :
    modalInitCoeff d sp Theta10 Theta20 f1 f2 u1 u2 =
      modalBilayerCoeff d sp Theta10 Theta20 f1 f2 u1 u2 := by rfl

/-- Repaired coupled modal source coefficient `S_{n,p}(τ)` projecting `(ŝ₁(·, τ), ŝ₂(·, τ))`
against the bilayer orthogonality weight. -/
def modalSourceCoeff (d : DimlessCoefficients) (sp : ShiftedCoefficients)
    (sHat1 sHat2 : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ) (f1 f2 u1 u2 : ℝ → ℝ) (tau : ℝ) : ℝ :=
  modalBilayerCoeff d sp (fun p ↦ sHat1 (p, tau)) (fun p ↦ sHat2 (p, tau)) f1 f2 u1 u2

theorem modalSourceCoeff_def : modalSourceCoeff = fun d sp sHat1 sHat2 f1 f2 u1 u2 tau ↦
    modalBilayerCoeff d sp (fun p ↦ sHat1 (p, tau)) (fun p ↦ sHat2 (p, tau)) f1 f2 u1 u2 := by
  rfl

@[simp] theorem modalSourceCoeff_apply (d : DimlessCoefficients) (sp : ShiftedCoefficients)
    (sHat1 sHat2 : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ) (f1 f2 u1 u2 : ℝ → ℝ) (tau : ℝ) :
    modalSourceCoeff d sp sHat1 sHat2 f1 f2 u1 u2 tau =
      modalBilayerCoeff d sp (fun p ↦ sHat1 (p, tau)) (fun p ↦ sHat2 (p, tau))
        f1 f2 u1 u2 := by rfl

/-- Uncoupled layer-1 source projection `S_{1,n,p}(τ)` printed in `\eqref{Gs1}`. -/
def paperSourceCoeff1 (x1Bar wBar : ℝ) (sHat1 : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ)
    (f1 u1 : ℝ → ℝ) (tau : ℝ) : ℝ :=
  (∫ x in (0 : ℝ)..x1Bar, ∫ y in (0 : ℝ)..wBar, sHat1 (pt x y, tau) * (f1 x * u1 y)) /
    (∫ x in (0 : ℝ)..x1Bar, ∫ y in (0 : ℝ)..wBar, (f1 x * u1 y) ^ 2)

theorem paperSourceCoeff1_def : paperSourceCoeff1 = fun x1Bar wBar sHat1 f1 u1 tau ↦
    (∫ x in (0 : ℝ)..x1Bar, ∫ y in (0 : ℝ)..wBar, sHat1 (pt x y, tau) * (f1 x * u1 y)) /
      (∫ x in (0 : ℝ)..x1Bar, ∫ y in (0 : ℝ)..wBar, (f1 x * u1 y) ^ 2) := by rfl

@[simp] theorem paperSourceCoeff1_apply (x1Bar wBar : ℝ)
    (sHat1 : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ) (f1 u1 : ℝ → ℝ) (tau : ℝ) :
    paperSourceCoeff1 x1Bar wBar sHat1 f1 u1 tau =
      (∫ x in (0 : ℝ)..x1Bar, ∫ y in (0 : ℝ)..wBar, sHat1 (pt x y, tau) * (f1 x * u1 y)) /
        (∫ x in (0 : ℝ)..x1Bar, ∫ y in (0 : ℝ)..wBar, (f1 x * u1 y) ^ 2) := by rfl

/-- Uncoupled layer-2 source projection `S_{2,n,p}(τ)` printed in `\eqref{Gs2}`. -/
def paperSourceCoeff2 (x1Bar wBar : ℝ) (sHat2 : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ)
    (f2 u2 : ℝ → ℝ) (tau : ℝ) : ℝ :=
  (∫ x in x1Bar..1, ∫ y in (0 : ℝ)..wBar, sHat2 (pt x y, tau) * (f2 x * u2 y)) /
    (∫ x in x1Bar..1, ∫ y in (0 : ℝ)..wBar, (f2 x * u2 y) ^ 2)

theorem paperSourceCoeff2_def : paperSourceCoeff2 = fun x1Bar wBar sHat2 f2 u2 tau ↦
    (∫ x in x1Bar..1, ∫ y in (0 : ℝ)..wBar, sHat2 (pt x y, tau) * (f2 x * u2 y)) /
      (∫ x in x1Bar..1, ∫ y in (0 : ℝ)..wBar, (f2 x * u2 y) ^ 2) := by rfl

@[simp] theorem paperSourceCoeff2_apply (x1Bar wBar : ℝ)
    (sHat2 : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ) (f2 u2 : ℝ → ℝ) (tau : ℝ) :
    paperSourceCoeff2 x1Bar wBar sHat2 f2 u2 tau =
      (∫ x in x1Bar..1, ∫ y in (0 : ℝ)..wBar, sHat2 (pt x y, tau) * (f2 x * u2 y)) /
        (∫ x in x1Bar..1, ∫ y in (0 : ℝ)..wBar, (f2 x * u2 y) ^ 2) := by rfl

/-- Duhamel modal time coefficient solving `A'(τ) = -λ² A(τ) + S(τ)` with `A(0) = K`
(`\eqref{solEDO}`), defined via `ODE.forwardIntegratingFactor`. -/
def modalTimeCoeff (lam : ℝ) (S : ℝ → ℝ) (K tau : ℝ) : ℝ :=
  ODE.forwardIntegratingFactor 0 (fun _ ↦ -lam ^ 2) S K tau

theorem modalTimeCoeff_def : modalTimeCoeff = fun lam S K tau ↦
    ODE.forwardIntegratingFactor 0 (fun _ ↦ -lam ^ 2) S K tau := by rfl

@[simp] theorem modalTimeCoeff_apply (lam : ℝ) (S : ℝ → ℝ) (K tau : ℝ) :
    modalTimeCoeff lam S K tau = ODE.forwardIntegratingFactor 0 (fun _ ↦ -lam ^ 2) S K tau := by
  rfl

/-- Initial value `modalTimeCoeff lam S K 0 = K`. -/
theorem modalTimeCoeff_zero (lam : ℝ) (S : ℝ → ℝ) (K : ℝ) : modalTimeCoeff lam S K 0 = K :=
  ODE.forwardIntegratingFactor_init 0 (fun _ ↦ -lam ^ 2) S K

/-- Homogeneous specialization (`S = 0`) of `modalTimeCoeff`. -/
theorem modalTimeCoeff_hom (lam K tau : ℝ) :
    modalTimeCoeff lam 0 K tau = K * Real.exp (-lam ^ 2 * tau) := by
  rw [modalTimeCoeff_apply, ODE.forwardIntegratingFactor_hom]
  simp [intervalIntegral.integral_const, smul_eq_mul, mul_comm]

/-- Exponential integrating-factor form matching `\eqref{solEDO}`:
`exp (-λ² τ) * (K + ∫ s in 0..τ, S(s) * exp (λ² s))`. -/
theorem modalTimeCoeff_eq_exp_mul (lam : ℝ) (S : ℝ → ℝ) (K tau : ℝ) :
    modalTimeCoeff lam S K tau =
      Real.exp (-lam ^ 2 * tau) * (K + ∫ s in (0 : ℝ)..tau, S s * Real.exp (lam ^ 2 * s)) := by
  rw [modalTimeCoeff_apply, ODE.forwardIntegratingFactor_eq_exp_mul intervalIntegrable_const]
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm tau]
  congr 2
  exact intervalIntegral.integral_congr fun s _ ↦ by ring_nf

/-- Dispersion rate identity showing that both exponential rates in `\eqref{solEDO}` equal `-λ²`
when `ω₁, ω₂` are defined by `\eqref{Omegas}` with nonnegative radicands. -/
theorem shifted_ode_rates_eq (d : DimlessCoefficients) (sp : ShiftedCoefficients)
    (lam eps1 eps2 : ℝ)
    (h1 : 0 ≤ (lam ^ 2 + sp.psi1) / d.alphaBar - eps1 ^ 2)
    (h2 : 0 ≤ lam ^ 2 + sp.psi2 - eps2 ^ 2) :
    sp.psi1 - d.alphaBar * (omega1 d sp lam eps1 ^ 2 + eps1 ^ 2) = -lam ^ 2 ∧
      sp.psi2 - omega2 sp lam eps2 ^ 2 - eps2 ^ 2 = -lam ^ 2 := by
  have ha := d.alphaBar_pos.ne'
  rw [omega1_apply, omega2_apply, Real.sq_sqrt h1, Real.sq_sqrt h2]
  refine ⟨?_, by ring⟩
  field_simp [ha]; ring

/-- Pointwise differentiability of `modalTimeCoeff lam S K` solving `A'(τ) = -λ² A(τ) + S(τ)`. -/
theorem hasDerivAt_modalTimeCoeff (lam : ℝ) {S : ℝ → ℝ} (hS : Continuous S) (K tau : ℝ) :
    HasDerivAt (modalTimeCoeff lam S K) (-lam ^ 2 * modalTimeCoeff lam S K tau + S tau) tau :=
  ODE.hasDerivAt_forwardIntegratingFactor continuous_const hS 0 K tau

/-- Continuous differentiability (`C¹`) of `modalTimeCoeff lam S K` on `ℝ` for continuous `S`. -/
theorem contDiff_modalTimeCoeff (lam : ℝ) {S : ℝ → ℝ} (hS : Continuous S) (K : ℝ) :
    ContDiff ℝ 1 (modalTimeCoeff lam S K) := by
  rw [contDiff_one_iff_deriv]
  have hd : ∀ tau, HasDerivAt (modalTimeCoeff lam S K)
      (-lam ^ 2 * modalTimeCoeff lam S K tau + S tau) tau := hasDerivAt_modalTimeCoeff lam hS K
  have hdiff : Differentiable ℝ (modalTimeCoeff lam S K) := fun tau ↦ (hd tau).differentiableAt
  have hderiv : deriv (modalTimeCoeff lam S K) =
      fun tau ↦ -lam ^ 2 * modalTimeCoeff lam S K tau + S tau :=
    funext fun tau ↦ (hd tau).deriv
  refine ⟨hdiff, ?_⟩
  rw [hderiv]; exact (continuous_const.mul hdiff.continuous).add hS

/-- Compact-interval uniqueness on `[0, T]` for the modal ODE `A'(τ) = -λ² A(τ) + S(τ)` with
`A(0) = K`. -/
theorem eq_modalTimeCoeff_of_hasDerivAt {T lam K : ℝ} (hT : 0 ≤ T) {S A : ℝ → ℝ}
    (hS : ContinuousOn S (Set.Icc 0 T)) (hA_cont : ContinuousOn A (Set.Icc 0 T))
    (hA0 : A 0 = K) (hA : ∀ s ∈ Set.Ioo 0 T, HasDerivAt A (-lam ^ 2 * A s + S s) s) :
    ∀ s ∈ Set.Icc 0 T, A s = modalTimeCoeff lam S K s :=
  ODE.eq_forwardIntegratingFactor_of_hasDerivAt_Icc hT continuousOn_const hS hA_cont hA0 hA

/-- Half-line uniqueness on `[0, ∞)` for the modal ODE `A'(τ) = -λ² A(τ) + S(τ)` with
`A(0) = K`. -/
theorem eq_modalTimeCoeff_of_hasDerivAt_Ici {lam K : ℝ} {S A : ℝ → ℝ}
    (hS : ContinuousOn S (Set.Ici 0)) (hA_cont : ContinuousOn A (Set.Ici 0))
    (hA0 : A 0 = K) (hA : ∀ s > 0, HasDerivAt A (-lam ^ 2 * A s + S s) s) :
    ∀ tau ≥ 0, A tau = modalTimeCoeff lam S K tau := fun tau htau ↦
  eq_modalTimeCoeff_of_hasDerivAt htau (hS.mono Set.Icc_subset_Ici_self)
    (hA_cont.mono Set.Icc_subset_Ici_self) hA0 (fun s hs ↦ hA s hs.1) tau
    (Set.right_mem_Icc.mpr htau)

/-! ### 2. Single-Mode Nonhomogeneous Shifted Solution -/

private theorem contDiff_separable_spatial {f u : ℝ → ℝ} (hf : ContDiff ℝ ⊤ f)
    (hu : ContDiff ℝ ⊤ u) (c : ℝ) :
    ContDiff ℝ ⊤ (fun q : EuclideanSpace ℝ (Fin 2) ↦ f (q 0) * u (q 1) * c) :=
  ((hf.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff).mul
    (hu.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff)).mul contDiff_const

private theorem partialDeriv_separable_spatial {f u : ℝ → ℝ} {p : EuclideanSpace ℝ (Fin 2)}
    {df du : ℝ} (hf : HasDerivAt f df (p 0)) (hu : HasDerivAt u du (p 1)) (c : ℝ) :
    PaperLib.Analysis.PDE.partialDeriv 0 (fun q ↦ f (q 0) * u (q 1) * c) p = df * u (p 1) * c ∧
      PaperLib.Analysis.PDE.partialDeriv 1 (fun q ↦ f (q 0) * u (q 1) * c) p =
        f (p 0) * du * c := by
  let p0 := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  let p1 := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  have hd0 : HasFDerivAt (fun q ↦ f (q 0)) (df • p0) p := by
    convert hf.comp_hasFDerivAt p p0.hasFDerivAt using 1; ext v; simp [p0]
  have hd1 : HasFDerivAt (fun q ↦ u (q 1)) (du • p1) p := by
    convert hu.comp_hasFDerivAt p p1.hasFDerivAt using 1; ext v; simp [p1]
  rw [PaperLib.Analysis.PDE.partialDeriv_apply, PaperLib.Analysis.PDE.partialDeriv_apply,
    ((hd0.fun_mul hd1).mul_const c).fderiv]
  constructor <;> · simp [p0, p1]; ring

private theorem laplacian_separable_spatial {f f' f'' u u' u'' : ℝ → ℝ}
    (hfcd : ContDiff ℝ ⊤ f) (hucd : ContDiff ℝ ⊤ u)
    (hf1 : ∀ x, HasDerivAt f (f' x) x) (hf2 : ∀ x, HasDerivAt f' (f'' x) x)
    (hu1 : ∀ y, HasDerivAt u (u' y) y) (hu2 : ∀ y, HasDerivAt u' (u'' y) y)
    (c : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    Δ (fun q : EuclideanSpace ℝ (Fin 2) ↦ f (q 0) * u (q 1) * c) p =
      c * (f'' (p 0) * u (p 1) + f (p 0) * u'' (p 1)) := by
  have hcd : ContDiffAt ℝ 2 (fun q : EuclideanSpace ℝ (Fin 2) ↦ f (q 0) * u (q 1) * c) p :=
    ((contDiff_separable_spatial hfcd hucd c).of_le le_top).contDiffAt
  rw [PaperLib.Analysis.PDE.laplacian_eq_sum_partialDeriv_of_contDiffAt (d := 2) hcd,
    Fin.sum_univ_two,
    show PaperLib.Analysis.PDE.partialDeriv 0 (fun q : EuclideanSpace ℝ (Fin 2) ↦
        f (q 0) * u (q 1) * c) = fun q ↦ f' (q 0) * u (q 1) * c from
      funext fun q ↦ (partialDeriv_separable_spatial (hf1 (q 0)) (hu1 (q 1)) c).1,
    show PaperLib.Analysis.PDE.partialDeriv 1 (fun q : EuclideanSpace ℝ (Fin 2) ↦
        f (q 0) * u (q 1) * c) = fun q ↦ f (q 0) * u' (q 1) * c from
      funext fun q ↦ (partialDeriv_separable_spatial (hf1 (q 0)) (hu1 (q 1)) c).2,
    (partialDeriv_separable_spatial (hf2 (p 0)) (hu1 (p 1)) c).1,
    (partialDeriv_separable_spatial (hf1 (p 0)) (hu2 (p 1)) c).2]
  ring

private theorem isRegularLayerField_duhamel {f u A : ℝ → ℝ} (hf : ContDiff ℝ ⊤ f)
    (hu : ContDiff ℝ ⊤ u) (hA : ContDiff ℝ 1 A) (xL xR w : ℝ) :
    IsRegularLayerField xL xR w (fun q ↦ f (q.1 0) * u (q.1 1) * A q.2) := by
  rw [isRegularLayerField_iff]
  refine ⟨fun tau _ ↦ ((contDiff_separable_spatial hf hu (A tau)).of_le le_top).contDiffOn,
    fun p _ ↦ ((contDiff_const (c := f (p 0) * u (p 1))).mul hA).contDiffOn,
    fun y _ tau _ ↦ ?_, fun x _ tau _ ↦ ?_⟩
  · have hx (ξ : ℝ) :
        DifferentiableAt ℝ (fun ξ ↦ f ((pt ξ y) 0) * u ((pt ξ y) 1) * A tau) ξ := by
      simpa only [pt_zero, pt_one] using
        ((hf.differentiable (by simp) ξ).mul_const (u y)).mul_const (A tau)
    exact ⟨(hx xL).differentiableWithinAt, (hx xR).differentiableWithinAt⟩
  · have hy (η : ℝ) :
        DifferentiableAt ℝ (fun η ↦ f ((pt x η) 0) * u ((pt x η) 1) * A tau) η := by
      simpa only [pt_zero, pt_one] using
        ((hu.differentiable (by simp) η).const_mul (f x)).mul_const (A tau)
    exact ⟨(hy 0).differentiableWithinAt, (hy w).differentiableWithinAt⟩

private theorem derivWithin_duhamel_x {f u A : ℝ → ℝ} (hf : ContDiff ℝ ⊤ f)
    {a b x y tau : ℝ} (hab : a < b) (hx : x ∈ Set.Icc a b) :
    derivWithin (fun ξ ↦ f ((pt ξ y) 0) * u ((pt ξ y) 1) * A tau) (Set.Icc a b) x =
      deriv f x * u y * A tau := by
  have hd : HasDerivAt (fun ξ ↦ f ((pt ξ y) 0) * u ((pt ξ y) 1) * A tau)
      (deriv f x * u y * A tau) x := by
    convert (((hf.differentiable (by simp) x).hasDerivAt.mul_const (u y)).mul_const
      (A tau)) using 1
    ext ξ; simp
  exact hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hab x hx)

private theorem derivWithin_duhamel_y {f u A : ℝ → ℝ} (hu : ContDiff ℝ ⊤ u)
    {w x y tau : ℝ} (hw : 0 < w) (hy : y ∈ Set.Icc 0 w) :
    derivWithin (fun η ↦ f ((pt x η) 0) * u ((pt x η) 1) * A tau) (Set.Icc 0 w) y =
      f x * deriv u y * A tau := by
  have hd : HasDerivAt (fun η ↦ f ((pt x η) 0) * u ((pt x η) 1) * A tau)
      (f x * deriv u y * A tau) y := by
    convert ((hu.differentiable (by simp) y).hasDerivAt.const_mul (f x)).mul_const
      (A tau) using 1
    ext η; simp [mul_assoc]
  exact hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hw y hy)

/-- **Single-Mode Nonhomogeneous Solution Theorem**: for any compatible eigenmode `(ε, λ)` and
continuous modal source `S`, `(f₁ u A, f₂ u A)` with `A = modalTimeCoeff λ S K` solves the
shifted nonhomogeneous bilayer PDE, boundary, interface, and initial-value system. -/
theorem nonhomogMode_isShiftedBilayerSolution (d : DimlessCoefficients)
    (hpe : d.pe1 1 = d.alphaBar * d.pe2 1) (hcomp : hasCompatibleLateralBiot d)
    {eps lam : ℝ} (heps : 0 < eps)
    (hlat : lateralEigenEq (mkShiftedCoefficients d).bi10Bar
      (mkShiftedCoefficients d).bi1wBar d.wBar eps = 0)
    (hlam1 : 0 < (lam ^ 2 + (mkShiftedCoefficients d).psi1) / d.alphaBar - eps ^ 2)
    (hlam2 : 0 < lam ^ 2 + (mkShiftedCoefficients d).psi2 - eps ^ 2)
    (hlon :
      let sp := mkShiftedCoefficients d; let si := mkScaledInterface sp 1
      let w1 := omega1 d sp lam eps; let w2 := omega2 sp lam eps
      let j1 := interfaceValJ1 si sp.biABar w1 d.x1Bar
      let j2 := interfaceFluxJ2 si sp.biABar w1 d.x1Bar
      longitudinalEigenEq sp.biBBar w2 (a2Coeff w2 d.x1Bar j1 j2)
        (b2Coeff w2 d.x1Bar j1 j2) = 0)
    {S : ℝ → ℝ} (hS : Continuous S) (K : ℝ) :
    let sp := mkShiftedCoefficients d; let si := mkScaledInterface sp 1
    let w1 := omega1 d sp lam eps; let w2 := omega2 sp lam eps
    let j1 := interfaceValJ1 si sp.biABar w1 d.x1Bar
    let j2 := interfaceFluxJ2 si sp.biABar w1 d.x1Bar
    let a2 := a2Coeff w2 d.x1Bar j1 j2; let b2 := b2Coeff w2 d.x1Bar j1 j2
    let u := uMode sp.bi10Bar eps; let f1 := f1Mode sp.biABar w1; let f2 := f2Mode a2 b2 w2
    let A := modalTimeCoeff lam S K
    let Theta1 : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ := fun q ↦ f1 (q.1 0) * u (q.1 1) * A q.2
    let Theta2 : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ := fun q ↦ f2 (q.1 0) * u (q.1 1) * A q.2
    IsShiftedBilayerSolution d sp
      (fun q ↦ S q.2 * f1 (q.1 0) * u (q.1 1)) (fun q ↦ S q.2 * f2 (q.1 0) * u (q.1 1))
      (fun p ↦ K * f1 (p 0) * u (p 1)) (fun p ↦ K * f2 (p 0) * u (p 1)) Theta1 Theta2 := by
  intro sp si w1 w2 j1 j2 a2 b2 u f1 f2 A Theta1 Theta2
  have hw1 : w1 ≠ 0 := by dsimp only [w1]; rw [omega1_apply]; exact (Real.sqrt_pos.mpr hlam1).ne'
  have hw2 : w2 ≠ 0 := by dsimp only [w2]; rw [omega2_apply]; exact (Real.sqrt_pos.mpr hlam2).ne'
  have heps_ne := heps.ne'
  have hf1_cd := contDiff_f1Mode sp.biABar w1
  have hf2_cd := contDiff_f2Mode a2 b2 w2
  have hu_cd := contDiff_uMode sp.bi10Bar eps
  have hA_cd := contDiff_modalTimeCoeff lam hS K
  have hlat_eq := (equal_lateral_biot_iff d hpe).mpr hcomp
  have hw1_sq : w1 ^ 2 = (lam ^ 2 + sp.psi1) / d.alphaBar - eps ^ 2 := by
    dsimp only [w1]; rw [omega1_apply, Real.sq_sqrt hlam1.le]
  have hw2_sq : w2 ^ 2 = lam ^ 2 + sp.psi2 - eps ^ 2 := by
    dsimp only [w2]; rw [omega2_apply, Real.sq_sqrt hlam2.le]
  have hd_of : ∀ {g : ℝ → ℝ}, ContDiff ℝ ⊤ g → ∀ x, HasDerivAt g (deriv g x) x :=
    fun hg x ↦ (hg.differentiable (by simp) x).hasDerivAt
  rw [isShiftedBilayerSolution_spec_iff]
  refine ⟨isRegularLayerField_duhamel hf1_cd hu_cd hA_cd 0 d.x1Bar d.wBar,
    isRegularLayerField_duhamel hf2_cd hu_cd hA_cd d.x1Bar 1 d.wBar,
    fun p _ tau _ ↦ ?_, fun p _ tau _ ↦ ?_, fun y _ tau _ ↦ ?_, fun y _ tau _ ↦ ?_,
    fun x _ tau _ ↦ ?_, fun x _ tau _ ↦ ?_, fun x _ tau _ ↦ ?_, fun x _ tau _ ↦ ?_,
    fun y _ tau _ ↦ ?_, fun y _ tau _ ↦ ?_, hpe, fun x _ y _ ↦ ?_, fun x _ y _ ↦ ?_⟩
  · have hdt : deriv (fun s ↦ f1 (p 0) * u (p 1) * A s) tau =
        f1 (p 0) * u (p 1) * (-lam ^ 2 * A tau + S tau) :=
      ((hasDerivAt_modalTimeCoeff lam hS K tau).const_mul (f1 (p 0) * u (p 1))).deriv
    have hlap := laplacian_separable_spatial hf1_cd hu_cd (hd_of hf1_cd)
      (fun x ↦ hasDerivAt_deriv_f1Mode sp.biABar w1 x hw1) (hd_of hu_cd)
      (fun y ↦ hasDerivAt_deriv_uMode sp.bi10Bar eps y heps_ne) (A tau) p
    dsimp only [Theta1]; rw [hdt, hlap, hw1_sq]; field_simp [d.alphaBar_pos.ne']; ring
  · have hdt : deriv (fun s ↦ f2 (p 0) * u (p 1) * A s) tau =
        f2 (p 0) * u (p 1) * (-lam ^ 2 * A tau + S tau) :=
      ((hasDerivAt_modalTimeCoeff lam hS K tau).const_mul (f2 (p 0) * u (p 1))).deriv
    have hlap := laplacian_separable_spatial hf2_cd hu_cd (hd_of hf2_cd)
      (fun x ↦ hasDerivAt_deriv_f2Mode a2 b2 w2 x) (hd_of hu_cd)
      (fun y ↦ hasDerivAt_deriv_uMode sp.bi10Bar eps y heps_ne) (A tau) p
    dsimp only [Theta2]; rw [hdt, hlap, hw2_sq]; ring
  · dsimp only [Theta1]
    rw [derivWithin_duhamel_x hf1_cd d.x1Bar_pos (left_mem_Icc.2 d.x1Bar_pos.le),
      deriv_f1Mode_zero sp.biABar w1 hw1]; simp only [pt_zero, pt_one]; ring
  · have hf2_one : deriv f2 1 = sp.biBBar * f2 1 := by
      have hsub := deriv_f2Mode_one_sub_biBBar sp.biBBar w2 a2 b2
      change deriv f2 1 - sp.biBBar * f2 1 = _ at hsub; linarith [hlon]
    dsimp only [Theta2]
    rw [derivWithin_duhamel_x hf2_cd d.x1Bar_lt_one (right_mem_Icc.2 d.x1Bar_lt_one.le), hf2_one]
    simp only [pt_zero, pt_one]; ring
  · dsimp only [Theta1]
    rw [derivWithin_duhamel_y hu_cd d.wBar_pos (left_mem_Icc.2 d.wBar_pos.le),
      deriv_uMode_zero sp.bi10Bar eps heps_ne]; simp only [pt_zero, pt_one]; ring
  · dsimp only [Theta1]
    rw [derivWithin_duhamel_y hu_cd d.wBar_pos (right_mem_Icc.2 d.wBar_pos.le),
      deriv_uMode_wBar heps_ne hlat]; simp only [pt_zero, pt_one]; ring
  · dsimp only [Theta2]
    rw [derivWithin_duhamel_y hu_cd d.wBar_pos (left_mem_Icc.2 d.wBar_pos.le),
      deriv_uMode_zero sp.bi10Bar eps heps_ne, ← hlat_eq.1]; simp only [pt_zero, pt_one]; ring
  · dsimp only [Theta2]
    rw [derivWithin_duhamel_y hu_cd d.wBar_pos (right_mem_Icc.2 d.wBar_pos.le),
      deriv_uMode_wBar heps_ne hlat, ← hlat_eq.2]; simp only [pt_zero, pt_one]; ring
  · dsimp only [Theta1, Theta2]
    rw [derivWithin_duhamel_x hf1_cd d.x1Bar_pos (right_mem_Icc.2 d.x1Bar_pos.le)]
    have hj1' := interfaceValJ1_eq_deriv si sp.biABar w1 d.x1Bar hw1
    simp only [si, mkScaledInterface_phiBar, mkScaledInterface_muBar, div_one] at hj1'
    simp only [pt_zero, pt_one, show f2 d.x1Bar = j1 from f2Mode_interface_val w2 d.x1Bar j1 j2]
    dsimp only [j1]; rw [hj1']; ring
  · dsimp only [Theta1, Theta2]
    rw [derivWithin_duhamel_x hf1_cd d.x1Bar_pos (right_mem_Icc.2 d.x1Bar_pos.le),
      derivWithin_duhamel_x hf2_cd d.x1Bar_lt_one (left_mem_Icc.2 d.x1Bar_lt_one.le)]
    have hj2' := interfaceFluxJ2_eq_deriv si sp.biABar w1 d.x1Bar hw1
    simp only [si, mkScaledInterface_etaBar, mkScaledInterface_varphiBar, div_one] at hj2'
    have hflx : deriv f2 d.x1Bar = j2 := deriv_f2Mode_interface_flux hw2 d.x1Bar j1 j2
    simp only [pt_zero, pt_one]; rw [hflx]; dsimp only [j2]; rw [hj2']; ring
  · dsimp only [Theta1, A]; rw [modalTimeCoeff_zero]; simp only [pt_zero, pt_one]; ring
  · dsimp only [Theta2, A]; rw [modalTimeCoeff_zero]; simp only [pt_zero, pt_one]; ring

end Papers.arxiv_2511_07453
