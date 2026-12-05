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

public import Papers.arxiv_2511_07453.LateralEigenmodes

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Longitudinal Eigenmodes and Homogeneous Shifted Solutions

Formalizes the longitudinal spatial eigenfunctions, interface transmission coefficients,
characteristic equation, and homogeneous separated-variable solution verification of Section 3.2
(`\eqref{SepVar1}`–`\eqref{Tang}`) of Umbricht, Rubio, and Tarzia (`arXiv:2511.07453v1`).

## Main declarations

* `Papers.arxiv_2511_07453.omega1`, `Papers.arxiv_2511_07453.omega2`: longitudinal
  wavenumbers `\eqref{Omegas}`.
* `Papers.arxiv_2511_07453.f1Mode`, `Papers.arxiv_2511_07453.interfaceValJ1`,
  `Papers.arxiv_2511_07453.interfaceFluxJ2`, `Papers.arxiv_2511_07453.a2Coeff`,
  `Papers.arxiv_2511_07453.a2CoeffPaper`, `Papers.arxiv_2511_07453.b2Coeff`,
  `Papers.arxiv_2511_07453.f2Mode`: longitudinal modes and `\eqref{An}`–`\eqref{Bn}`.
* `Papers.arxiv_2511_07453.longitudinalEigenEq`: longitudinal characteristic function
  `\eqref{Tang}`.
* `Papers.arxiv_2511_07453.homogMode_isShiftedBilayerSolution`: verification that every
  compatible eigenmode solves the homogeneous shifted bilayer PDE system.

## Source correspondence

- `Paper_GUDRDT_5NOV2025.tex`, Section 3 (`\label{SepVar1}`, `\label{fs2}`–
  `\label{Tang}`).
-/

public section

noncomputable section

namespace Papers.arxiv_2511_07453

open Filter InnerProductSpace Laplacian Set TopologicalSpace

/-! ### 1. Longitudinal Wavenumbers, Modes, and Eigenvalue Equation -/

/-- Layer-1 longitudinal wavenumber `ω₁ = √((λ² + ψ₁) / ᾱ - ε₁²)` from `\eqref{Omegas}`. -/
def omega1 (d : DimlessCoefficients) (sp : ShiftedCoefficients) (lam eps1 : ℝ) : ℝ :=
  Real.sqrt ((lam ^ 2 + sp.psi1) / d.alphaBar - eps1 ^ 2)

theorem omega1_def : omega1 = fun d sp lam eps1 ↦
    Real.sqrt ((lam ^ 2 + sp.psi1) / d.alphaBar - eps1 ^ 2) := by rfl
@[simp] theorem omega1_apply (d : DimlessCoefficients) (sp : ShiftedCoefficients)
    (lam eps1 : ℝ) :
    omega1 d sp lam eps1 = Real.sqrt ((lam ^ 2 + sp.psi1) / d.alphaBar - eps1 ^ 2) := by rfl

/-- Layer-2 longitudinal wavenumber `ω₂ = √(λ² + ψ₂ - ε₂²)` from `\eqref{Omegas}`. -/
def omega2 (sp : ShiftedCoefficients) (lam eps2 : ℝ) : ℝ :=
  Real.sqrt (lam ^ 2 + sp.psi2 - eps2 ^ 2)

theorem omega2_def : omega2 = fun sp lam eps2 ↦ Real.sqrt (lam ^ 2 + sp.psi2 - eps2 ^ 2) := by rfl
@[simp] theorem omega2_apply (sp : ShiftedCoefficients) (lam eps2 : ℝ) :
    omega2 sp lam eps2 = Real.sqrt (lam ^ 2 + sp.psi2 - eps2 ^ 2) := by rfl

/-- Layer-1 longitudinal eigenfunction `cos(ω₁ x̄) + (Bī_A / ω₁) sin(ω₁ x̄)` (`\eqref{fs2}`). -/
def f1Mode (biABar w1 xBar : ℝ) : ℝ :=
  Real.cos (w1 * xBar) + (biABar / w1) * Real.sin (w1 * xBar)

theorem f1Mode_def : f1Mode = fun biABar w1 xBar ↦
    Real.cos (w1 * xBar) + (biABar / w1) * Real.sin (w1 * xBar) := by rfl
@[simp] theorem f1Mode_apply (biABar w1 xBar : ℝ) :
    f1Mode biABar w1 xBar = Real.cos (w1 * xBar) + (biABar / w1) * Real.sin (w1 * xBar) := by rfl

/-- Equality of functional forms `f1Mode biABar w1 = uMode biABar w1`. -/
theorem f1Mode_eq_uMode (biABar w1 : ℝ) : f1Mode biABar w1 = uMode biABar w1 := by
  rw [f1Mode_def, uMode_def]

/-- Smoothness of `f1Mode biABar w1` on `ℝ`. -/
theorem contDiff_f1Mode (biABar w1 : ℝ) : ContDiff ℝ ⊤ (f1Mode biABar w1) := by
  rw [f1Mode_eq_uMode]; exact contDiff_uMode biABar w1

/-- First derivative of `f1Mode biABar w1` when `ω₁ ≠ 0`. -/
theorem hasDerivAt_f1Mode (biABar w1 xBar : ℝ) (hw1 : w1 ≠ 0) : HasDerivAt (f1Mode biABar w1)
    (-w1 * Real.sin (w1 * xBar) + biABar * Real.cos (w1 * xBar)) xBar := by
  rw [f1Mode_eq_uMode]; exact hasDerivAt_uMode biABar w1 xBar hw1

/-- Value of `deriv (f1Mode biABar w1)` when `ω₁ ≠ 0`. -/
theorem deriv_f1Mode (biABar w1 xBar : ℝ) (hw1 : w1 ≠ 0) :
    deriv (f1Mode biABar w1) xBar = -w1 * Real.sin (w1 * xBar) + biABar * Real.cos (w1 * xBar) :=
  (hasDerivAt_f1Mode biABar w1 xBar hw1).deriv

/-- Second-derivative ODE `f₁'' = -ω₁² f₁` when `ω₁ ≠ 0`. -/
theorem hasDerivAt_deriv_f1Mode (biABar w1 xBar : ℝ) (hw1 : w1 ≠ 0) :
    HasDerivAt (deriv (f1Mode biABar w1)) (-w1 ^ 2 * f1Mode biABar w1 xBar) xBar := by
  rw [f1Mode_eq_uMode]; exact hasDerivAt_deriv_uMode biABar w1 xBar hw1

/-- Left Robin boundary condition `f₁'(0) = Bī_A f₁(0)` when `ω₁ ≠ 0`. -/
theorem deriv_f1Mode_zero (biABar w1 : ℝ) (hw1 : w1 ≠ 0) :
    deriv (f1Mode biABar w1) 0 = biABar * f1Mode biABar w1 0 := by
  rw [f1Mode_eq_uMode]; exact deriv_uMode_zero biABar w1 hw1

/-- Interface value trace `J₁ = φ̄ f₁(x̄₁) + μ̄ f₁'(x̄₁)` (`\eqref{fs}`). -/
def interfaceValJ1 (si : ScaledInterface) (biABar w1 x1Bar : ℝ) : ℝ :=
  si.phiBar * f1Mode biABar w1 x1Bar +
    si.muBar * (biABar * Real.cos (w1 * x1Bar) - w1 * Real.sin (w1 * x1Bar))

theorem interfaceValJ1_def : interfaceValJ1 = fun si biABar w1 x1Bar ↦ si.phiBar *
    f1Mode biABar w1 x1Bar + si.muBar * (biABar * Real.cos (w1 * x1Bar) -
      w1 * Real.sin (w1 * x1Bar)) := by rfl
@[simp] theorem interfaceValJ1_apply (si : ScaledInterface) (biABar w1 x1Bar : ℝ) :
    interfaceValJ1 si biABar w1 x1Bar = si.phiBar * f1Mode biABar w1 x1Bar +
      si.muBar * (biABar * Real.cos (w1 * x1Bar) - w1 * Real.sin (w1 * x1Bar)) := by rfl

/-- Derivative expression for `interfaceValJ1` when `ω₁ ≠ 0`. -/
theorem interfaceValJ1_eq_deriv (si : ScaledInterface) (biABar w1 x1Bar : ℝ) (hw1 : w1 ≠ 0) :
    interfaceValJ1 si biABar w1 x1Bar =
      si.phiBar * f1Mode biABar w1 x1Bar + si.muBar * deriv (f1Mode biABar w1) x1Bar := by
  rw [interfaceValJ1_apply, deriv_f1Mode biABar w1 x1Bar hw1]; ring

/-- Interface flux trace `J₂ = η̄ f₁(x̄₁) + ϕ̄ f₁'(x̄₁)` (`\eqref{fs}`). -/
def interfaceFluxJ2 (si : ScaledInterface) (biABar w1 x1Bar : ℝ) : ℝ :=
  si.etaBar * f1Mode biABar w1 x1Bar +
    si.varphiBar * (biABar * Real.cos (w1 * x1Bar) - w1 * Real.sin (w1 * x1Bar))

theorem interfaceFluxJ2_def : interfaceFluxJ2 = fun si biABar w1 x1Bar ↦ si.etaBar *
    f1Mode biABar w1 x1Bar + si.varphiBar * (biABar * Real.cos (w1 * x1Bar) -
      w1 * Real.sin (w1 * x1Bar)) := by rfl
@[simp] theorem interfaceFluxJ2_apply (si : ScaledInterface) (biABar w1 x1Bar : ℝ) :
    interfaceFluxJ2 si biABar w1 x1Bar = si.etaBar * f1Mode biABar w1 x1Bar +
      si.varphiBar * (biABar * Real.cos (w1 * x1Bar) - w1 * Real.sin (w1 * x1Bar)) := by rfl

/-- Derivative expression for `interfaceFluxJ2` when `ω₁ ≠ 0`. -/
theorem interfaceFluxJ2_eq_deriv (si : ScaledInterface) (biABar w1 x1Bar : ℝ) (hw1 : w1 ≠ 0) :
    interfaceFluxJ2 si biABar w1 x1Bar =
      si.etaBar * f1Mode biABar w1 x1Bar + si.varphiBar * deriv (f1Mode biABar w1) x1Bar := by
  rw [interfaceFluxJ2_apply, deriv_f1Mode biABar w1 x1Bar hw1]; ring

/-- Coefficient `B₂` in `\eqref{Bn}` expressed via `(J₁, J₂)`. -/
def b2Coeff (w2 x1Bar j1 j2 : ℝ) : ℝ :=
  Real.sin (w2 * x1Bar) * j1 + (Real.cos (w2 * x1Bar) / w2) * j2

theorem b2Coeff_def : b2Coeff = fun w2 x1Bar j1 j2 ↦
    Real.sin (w2 * x1Bar) * j1 + (Real.cos (w2 * x1Bar) / w2) * j2 := by rfl
@[simp] theorem b2Coeff_apply (w2 x1Bar j1 j2 : ℝ) : b2Coeff w2 x1Bar j1 j2 =
    Real.sin (w2 * x1Bar) * j1 + (Real.cos (w2 * x1Bar) / w2) * j2 := by rfl

/-- Unconditional coefficient `A₂ = cos(ω₂ x̄₁) J₁ - (sin(ω₂ x̄₁) / ω₂) J₂`. -/
def a2Coeff (w2 x1Bar j1 j2 : ℝ) : ℝ :=
  Real.cos (w2 * x1Bar) * j1 - (Real.sin (w2 * x1Bar) / w2) * j2

theorem a2Coeff_def : a2Coeff = fun w2 x1Bar j1 j2 ↦
    Real.cos (w2 * x1Bar) * j1 - (Real.sin (w2 * x1Bar) / w2) * j2 := by rfl
@[simp] theorem a2Coeff_apply (w2 x1Bar j1 j2 : ℝ) : a2Coeff w2 x1Bar j1 j2 =
    Real.cos (w2 * x1Bar) * j1 - (Real.sin (w2 * x1Bar) / w2) * j2 := by rfl

/-- Paper formula for `A₂` in `\eqref{An}` (defined away from `cos(ω₂ x̄₁) = 0`). -/
def a2CoeffPaper (si : ScaledInterface) (biABar w1 w2 x1Bar : ℝ) : ℝ :=
  Real.sin (w1 * x1Bar) / Real.cos (w2 * x1Bar) * (si.phiBar * (biABar / w1) - si.muBar * w1) +
    Real.cos (w1 * x1Bar) / Real.cos (w2 * x1Bar) * (si.phiBar + si.muBar * biABar) -
    Real.tan (w2 * x1Bar) * b2Coeff w2 x1Bar (interfaceValJ1 si biABar w1 x1Bar)
      (interfaceFluxJ2 si biABar w1 x1Bar)

theorem a2CoeffPaper_def : a2CoeffPaper = fun si biABar w1 w2 x1Bar ↦
    Real.sin (w1 * x1Bar) / Real.cos (w2 * x1Bar) * (si.phiBar * (biABar / w1) - si.muBar * w1) +
      Real.cos (w1 * x1Bar) / Real.cos (w2 * x1Bar) * (si.phiBar + si.muBar * biABar) -
      Real.tan (w2 * x1Bar) * b2Coeff w2 x1Bar (interfaceValJ1 si biABar w1 x1Bar)
        (interfaceFluxJ2 si biABar w1 x1Bar) := by rfl

@[simp] theorem a2CoeffPaper_apply (si : ScaledInterface) (biABar w1 w2 x1Bar : ℝ) :
    a2CoeffPaper si biABar w1 w2 x1Bar =
      Real.sin (w1 * x1Bar) / Real.cos (w2 * x1Bar) *
          (si.phiBar * (biABar / w1) - si.muBar * w1) +
        Real.cos (w1 * x1Bar) / Real.cos (w2 * x1Bar) * (si.phiBar + si.muBar * biABar) -
        Real.tan (w2 * x1Bar) * b2Coeff w2 x1Bar (interfaceValJ1 si biABar w1 x1Bar)
          (interfaceFluxJ2 si biABar w1 x1Bar) := by rfl

/-- Equivalence of `\eqref{An}` and the pole-free `a2Coeff` when `cos(ω₂ x̄₁) ≠ 0`. -/
theorem a2CoeffPaper_eq_a2Coeff (si : ScaledInterface) {biABar w1 w2 x1Bar : ℝ}
    (hcos : Real.cos (w2 * x1Bar) ≠ 0) :
    a2CoeffPaper si biABar w1 w2 x1Bar = a2Coeff w2 x1Bar
      (interfaceValJ1 si biABar w1 x1Bar) (interfaceFluxJ2 si biABar w1 x1Bar) := by
  rw [a2CoeffPaper_apply, a2Coeff_apply, b2Coeff_apply, interfaceValJ1_apply, f1Mode_apply,
    Real.tan_eq_sin_div_cos]
  set j1 := si.phiBar * (Real.cos (w1 * x1Bar) + biABar / w1 * Real.sin (w1 * x1Bar)) +
    si.muBar * (biABar * Real.cos (w1 * x1Bar) - w1 * Real.sin (w1 * x1Bar))
  have hj1 : Real.sin (w1 * x1Bar) / Real.cos (w2 * x1Bar) *
        (si.phiBar * (biABar / w1) - si.muBar * w1) +
      Real.cos (w1 * x1Bar) / Real.cos (w2 * x1Bar) * (si.phiBar + si.muBar * biABar) =
      j1 / Real.cos (w2 * x1Bar) := by dsimp only [j1]; ring
  rw [hj1]; field_simp [hcos]; linear_combination -j1 * Real.sin_sq_add_cos_sq (w2 * x1Bar)

/-- Layer-2 longitudinal eigenfunction `f₂(x̄) = A₂ cos(ω₂ x̄) + B₂ sin(ω₂ x̄)`
(`\eqref{fs2}`). -/
def f2Mode (A2 B2 w2 xBar : ℝ) : ℝ := A2 * Real.cos (w2 * xBar) + B2 * Real.sin (w2 * xBar)

theorem f2Mode_def : f2Mode = fun A2 B2 w2 xBar ↦
    A2 * Real.cos (w2 * xBar) + B2 * Real.sin (w2 * xBar) := by rfl
@[simp] theorem f2Mode_apply (A2 B2 w2 xBar : ℝ) :
    f2Mode A2 B2 w2 xBar = A2 * Real.cos (w2 * xBar) + B2 * Real.sin (w2 * xBar) := by rfl

/-- Smoothness of `f2Mode A2 B2 w2` on `ℝ`. -/
theorem contDiff_f2Mode (A2 B2 w2 : ℝ) : ContDiff ℝ ⊤ (f2Mode A2 B2 w2) := by
  rw [f2Mode_def]
  exact (contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))).add
    (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)))

/-- First derivative of `f2Mode A2 B2 w2`. -/
theorem hasDerivAt_f2Mode (A2 B2 w2 xBar : ℝ) : HasDerivAt (f2Mode A2 B2 w2)
    (-w2 * A2 * Real.sin (w2 * xBar) + w2 * B2 * Real.cos (w2 * xBar)) xBar := by
  rw [f2Mode_def]
  have harg : HasDerivAt (fun x ↦ w2 * x) w2 xBar := by
    simpa using (hasDerivAt_id xBar).const_mul w2
  convert (harg.cos.const_mul A2).add (harg.sin.const_mul B2) using 1; ring

/-- Value of `deriv (f2Mode A2 B2 w2)`. -/
theorem deriv_f2Mode (A2 B2 w2 xBar : ℝ) : deriv (f2Mode A2 B2 w2) xBar =
    -w2 * A2 * Real.sin (w2 * xBar) + w2 * B2 * Real.cos (w2 * xBar) :=
  (hasDerivAt_f2Mode A2 B2 w2 xBar).deriv

/-- Second-derivative ODE `f₂'' = -ω₂² f₂`. -/
theorem hasDerivAt_deriv_f2Mode (A2 B2 w2 xBar : ℝ) :
    HasDerivAt (deriv (f2Mode A2 B2 w2)) (-w2 ^ 2 * f2Mode A2 B2 w2 xBar) xBar := by
  rw [show deriv (f2Mode A2 B2 w2) = fun x ↦ -w2 * A2 * Real.sin (w2 * x) +
    w2 * B2 * Real.cos (w2 * x) from funext fun x ↦ deriv_f2Mode A2 B2 w2 x]
  have harg : HasDerivAt (fun x ↦ w2 * x) w2 xBar := by
    simpa using (hasDerivAt_id xBar).const_mul w2
  convert (harg.sin.const_mul (-w2 * A2)).add (harg.cos.const_mul (w2 * B2)) using 1
  rw [f2Mode_apply]; ring

/-- Interface value identity `f₂(x̄₁) = J₁` for `(a2Coeff, b2Coeff)`. -/
theorem f2Mode_interface_val (w2 x1Bar j1 j2 : ℝ) :
    f2Mode (a2Coeff w2 x1Bar j1 j2) (b2Coeff w2 x1Bar j1 j2) w2 x1Bar = j1 := by
  rw [f2Mode_apply, a2Coeff_apply, b2Coeff_apply]
  linear_combination j1 * Real.cos_sq_add_sin_sq (w2 * x1Bar)

/-- Interface flux identity `f₂'(x̄₁) = J₂` for `(a2Coeff, b2Coeff)` when `ω₂ ≠ 0`. -/
theorem deriv_f2Mode_interface_flux {w2 : ℝ} (hw2 : w2 ≠ 0) (x1Bar j1 j2 : ℝ) :
    deriv (f2Mode (a2Coeff w2 x1Bar j1 j2) (b2Coeff w2 x1Bar j1 j2) w2) x1Bar = j2 := by
  rw [deriv_f2Mode, a2Coeff_apply, b2Coeff_apply]; field_simp [hw2]
  linear_combination j2 * Real.sin_sq_add_cos_sq (w2 * x1Bar)

/-- Longitudinal right-boundary characteristic function (`\eqref{Tang}`). -/
def longitudinalEigenEq (biBBar w2 A2 B2 : ℝ) : ℝ :=
  (w2 * B2 - biBBar * A2) * Real.cos w2 - (biBBar * B2 + w2 * A2) * Real.sin w2

theorem longitudinalEigenEq_def : longitudinalEigenEq = fun biBBar w2 A2 B2 ↦
    (w2 * B2 - biBBar * A2) * Real.cos w2 - (biBBar * B2 + w2 * A2) * Real.sin w2 := by rfl
@[simp] theorem longitudinalEigenEq_apply (biBBar w2 A2 B2 : ℝ) :
    longitudinalEigenEq biBBar w2 A2 B2 =
      (w2 * B2 - biBBar * A2) * Real.cos w2 - (biBBar * B2 + w2 * A2) * Real.sin w2 := by rfl

/-- Boundary residual `f₂'(1) - Bī_B f₂(1) = longitudinalEigenEq`. -/
theorem deriv_f2Mode_one_sub_biBBar (biBBar w2 A2 B2 : ℝ) :
    deriv (f2Mode A2 B2 w2) 1 - biBBar * f2Mode A2 B2 w2 1 =
      longitudinalEigenEq biBBar w2 A2 B2 := by
  rw [deriv_f2Mode, f2Mode_apply, longitudinalEigenEq_apply]
  simp only [mul_one]; ring

/-- Equivalence between `longitudinalEigenEq = 0` and `\eqref{Tang}` away from poles. -/
theorem longitudinalEigenEq_eq_zero_iff_tan {biBBar w2 A2 B2 : ℝ}
    (hcos : Real.cos w2 ≠ 0) (hden : biBBar * B2 + w2 * A2 ≠ 0) :
    longitudinalEigenEq biBBar w2 A2 B2 = 0 ↔
      Real.tan w2 = (w2 * B2 - biBBar * A2) / (biBBar * B2 + w2 * A2) := by
  rw [longitudinalEigenEq_apply, Real.tan_eq_sin_div_cos, div_eq_div_iff hcos hden]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-! ### 2. Homogeneous Mode Solution Theorem -/

private theorem contDiff_separable {f u : ℝ → ℝ} (hf : ContDiff ℝ ⊤ f) (hu : ContDiff ℝ ⊤ u)
    (c : ℝ) : ContDiff ℝ ⊤ (fun q : EuclideanSpace ℝ (Fin 2) ↦ c * f (q 0) * u (q 1)) :=
  (contDiff_const.mul (hf.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff)).mul
    (hu.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff)

private theorem isRegularLayerField_separable {f u : ℝ → ℝ} (hf : ContDiff ℝ ⊤ f)
    (hu : ContDiff ℝ ⊤ u) (K lam xL xR w : ℝ) : IsRegularLayerField xL xR w
      (fun q ↦ K * f (q.1 0) * u (q.1 1) * Real.exp (-lam ^ 2 * q.2)) := by
  rw [isRegularLayerField_iff]
  refine ⟨fun tau _ ↦ ?_, fun p _ ↦ ?_, fun y _ tau _ ↦ ?_, fun x _ tau _ ↦ ?_⟩
  · rw [show (fun q : EuclideanSpace ℝ (Fin 2) ↦ K * f (q 0) * u (q 1) *
        Real.exp (-lam ^ 2 * tau)) = fun q ↦ (K * Real.exp (-lam ^ 2 * tau)) * f (q 0) * u (q 1)
      from funext fun _ ↦ by ring]
    exact ((contDiff_separable hf hu _).of_le le_top).contDiffOn
  · exact (((contDiff_const (c := K * f (p 0) * u (p 1))).mul (Real.contDiff_exp.comp
      ((contDiff_const (c := -lam ^ 2)).mul contDiff_id))).of_le le_top).contDiffOn
  · have hx (ξ : ℝ) : DifferentiableAt ℝ (fun ξ ↦
        K * f ((pt ξ y) 0) * u ((pt ξ y) 1) * Real.exp (-lam ^ 2 * tau)) ξ := by
      simp only [pt_zero, pt_one]
      exact (((hf.differentiable (by simp) ξ).const_mul K).mul_const (u y)).mul_const _
    exact ⟨(hx xL).differentiableWithinAt, (hx xR).differentiableWithinAt⟩
  · have hy (η : ℝ) : DifferentiableAt ℝ (fun η ↦
        K * f ((pt x η) 0) * u ((pt x η) 1) * Real.exp (-lam ^ 2 * tau)) η := by
      simp only [pt_zero, pt_one]
      exact (((hu.differentiable (by simp) η).const_mul (K * f x)).mul_const
        (Real.exp (-lam ^ 2 * tau))).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by ring)
    exact ⟨(hy 0).differentiableWithinAt, (hy w).differentiableWithinAt⟩

private theorem partialDeriv_separable {f u : ℝ → ℝ} {p : EuclideanSpace ℝ (Fin 2)} {df du : ℝ}
    (hf : HasDerivAt f df (p 0)) (hu : HasDerivAt u du (p 1)) (c : ℝ) :
    PaperLib.Analysis.PDE.partialDeriv 0 (fun q ↦ c * f (q 0) * u (q 1)) p = c * df * u (p 1) ∧
    PaperLib.Analysis.PDE.partialDeriv 1 (fun q ↦ c * f (q 0) * u (q 1)) p = c * f (p 0) * du := by
  let p0 := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  let p1 := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  have hd0 : HasFDerivAt (fun q ↦ f (q 0)) (df • p0) p := by
    convert hf.comp_hasFDerivAt p p0.hasFDerivAt using 1; ext v; simp [p0]
  have hd1 : HasFDerivAt (fun q ↦ u (q 1)) (du • p1) p := by
    convert hu.comp_hasFDerivAt p p1.hasFDerivAt using 1; ext v; simp [p1]
  rw [PaperLib.Analysis.PDE.partialDeriv_apply, PaperLib.Analysis.PDE.partialDeriv_apply,
    ((hd0.const_mul c).fun_mul hd1).fderiv]
  simp [p0, p1]; ring

private theorem dt_lap_separable {f f' f'' u u' u'' : ℝ → ℝ} (hfcd : ContDiff ℝ ⊤ f)
    (hucd : ContDiff ℝ ⊤ u) (hf1 : ∀ x, HasDerivAt f (f' x) x)
    (hf2 : ∀ x, HasDerivAt f' (f'' x) x) (hu1 : ∀ y, HasDerivAt u (u' y) y)
    (hu2 : ∀ y, HasDerivAt u' (u'' y) y) (K lam tau : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    deriv (fun s ↦ K * f (p 0) * u (p 1) * Real.exp (-lam ^ 2 * s)) tau =
      -lam ^ 2 * (K * f (p 0) * u (p 1) * Real.exp (-lam ^ 2 * tau)) ∧
    Δ (fun q : EuclideanSpace ℝ (Fin 2) ↦ K * f (q 0) * u (q 1) * Real.exp (-lam ^ 2 * tau)) p =
      (K * Real.exp (-lam ^ 2 * tau)) * (f'' (p 0) * u (p 1) + f (p 0) * u'' (p 1)) := by
  refine ⟨?_, ?_⟩
  · have hd := ((hasDerivAt_id' tau).const_mul (-lam ^ 2)).exp.const_mul (K * f (p 0) * u (p 1))
    convert hd.deriv using 1; ring
  · let c := K * Real.exp (-lam ^ 2 * tau)
    have hfn : (fun q : EuclideanSpace ℝ (Fin 2) ↦
        K * f (q 0) * u (q 1) * Real.exp (-lam ^ 2 * tau)) = fun q ↦ c * f (q 0) * u (q 1) :=
      funext fun q ↦ by dsimp only [c]; ring
    have hcd : ContDiffAt ℝ 2 (fun q : EuclideanSpace ℝ (Fin 2) ↦ c * f (q 0) * u (q 1)) p :=
      ((contDiff_separable hfcd hucd c).of_le le_top).contDiffAt
    rw [hfn, PaperLib.Analysis.PDE.laplacian_eq_sum_partialDeriv_of_contDiffAt (d := 2) hcd,
      Fin.sum_univ_two,
      show PaperLib.Analysis.PDE.partialDeriv 0 (fun q : EuclideanSpace ℝ (Fin 2) ↦
          c * f (q 0) * u (q 1)) = fun q ↦ c * f' (q 0) * u (q 1) from
        funext fun q ↦ (partialDeriv_separable (hf1 (q 0)) (hu1 (q 1)) c).1,
      show PaperLib.Analysis.PDE.partialDeriv 1 (fun q : EuclideanSpace ℝ (Fin 2) ↦
          c * f (q 0) * u (q 1)) = fun q ↦ c * f (q 0) * u' (q 1) from
        funext fun q ↦ (partialDeriv_separable (hf1 (q 0)) (hu1 (q 1)) c).2,
      (partialDeriv_separable (hf2 (p 0)) (hu1 (p 1)) c).1,
      (partialDeriv_separable (hf1 (p 0)) (hu2 (p 1)) c).2]; ring

private theorem derivWithin_separable_x {f u : ℝ → ℝ} (hf : ContDiff ℝ ⊤ f)
    {a b x y tau K lam : ℝ} (hab : a < b) (hx : x ∈ Set.Icc a b) :
    derivWithin (fun ξ ↦ K * f ((pt ξ y) 0) * u ((pt ξ y) 1) * Real.exp (-lam ^ 2 * tau))
      (Set.Icc a b) x = K * deriv f x * u y * Real.exp (-lam ^ 2 * tau) := by
  have hd : HasDerivAt (fun ξ ↦ K * f ((pt ξ y) 0) * u ((pt ξ y) 1) * Real.exp (-lam ^ 2 * tau))
      (K * deriv f x * u y * Real.exp (-lam ^ 2 * tau)) x := by
    convert (((hf.differentiable (by simp) x).hasDerivAt.const_mul K).mul_const (u y)).mul_const
      (Real.exp (-lam ^ 2 * tau)) using 1; ext ξ; simp
  exact hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hab x hx)

private theorem derivWithin_separable_y {f u : ℝ → ℝ} (hu : ContDiff ℝ ⊤ u)
    {w x y tau K lam : ℝ} (hw : 0 < w) (hy : y ∈ Set.Icc 0 w) :
    derivWithin (fun η ↦ K * f ((pt x η) 0) * u ((pt x η) 1) * Real.exp (-lam ^ 2 * tau))
      (Set.Icc 0 w) y = K * f x * deriv u y * Real.exp (-lam ^ 2 * tau) := by
  have hd : HasDerivAt (fun η ↦ K * f ((pt x η) 0) * u ((pt x η) 1) * Real.exp (-lam ^ 2 * tau))
      (K * f x * deriv u y * Real.exp (-lam ^ 2 * tau)) y := by
    convert ((hu.differentiable (by simp) y).hasDerivAt.const_mul (K * f x)).mul_const
      (Real.exp (-lam ^ 2 * tau)) using 1; ext η; simp [mul_assoc]
  exact hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hw y hy)

/-- **Homogeneous Eigenmode Solution Theorem** (`\eqref{SepVar1}`–`\eqref{Tang}`): under lateral
compatibility and eigenvalues `(ε, λ)` solving `lateralEigenEq = 0` and
`longitudinalEigenEq = 0`, `Θₘ(p̄, τ) = K fₘ(p̄₀) u(p̄₁) exp(-λ² τ)` solves the homogeneous
shifted bilayer PDE system. -/
theorem homogMode_isShiftedBilayerSolution (d : DimlessCoefficients)
    (hpe : d.pe1 1 = d.alphaBar * d.pe2 1) (hcomp : hasCompatibleLateralBiot d)
    {eps lam K : ℝ} (heps : 0 < eps)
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
        (b2Coeff w2 d.x1Bar j1 j2) = 0) :
    let sp := mkShiftedCoefficients d; let si := mkScaledInterface sp 1
    let w1 := omega1 d sp lam eps; let w2 := omega2 sp lam eps
    let j1 := interfaceValJ1 si sp.biABar w1 d.x1Bar
    let j2 := interfaceFluxJ2 si sp.biABar w1 d.x1Bar
    let a2 := a2Coeff w2 d.x1Bar j1 j2; let b2 := b2Coeff w2 d.x1Bar j1 j2
    let u := uMode sp.bi10Bar eps; let f1 := f1Mode sp.biABar w1; let f2 := f2Mode a2 b2 w2
    let Theta1 : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ :=
      fun q ↦ K * f1 (q.1 0) * u (q.1 1) * Real.exp (-lam ^ 2 * q.2)
    let Theta2 : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ :=
      fun q ↦ K * f2 (q.1 0) * u (q.1 1) * Real.exp (-lam ^ 2 * q.2)
    IsShiftedBilayerSolution d sp 0 0 (fun p ↦ Theta1 (p, 0)) (fun p ↦ Theta2 (p, 0))
      Theta1 Theta2 := by
  intro sp si w1 w2 j1 j2 a2 b2 u f1 f2 Theta1 Theta2
  have hw1 : w1 ≠ 0 := (Real.sqrt_pos.mpr hlam1).ne'
  have hw2 : w2 ≠ 0 := (Real.sqrt_pos.mpr hlam2).ne'
  have heps_ne := heps.ne'
  have hf1_cd := contDiff_f1Mode sp.biABar w1; have hf2_cd := contDiff_f2Mode a2 b2 w2
  have hu_cd := contDiff_uMode sp.bi10Bar eps
  have hlat_eq := (equal_lateral_biot_iff d hpe).mpr hcomp
  have hw1_sq : w1 ^ 2 = (lam ^ 2 + sp.psi1) / d.alphaBar - eps ^ 2 := Real.sq_sqrt hlam1.le
  have hw2_sq : w2 ^ 2 = lam ^ 2 + sp.psi2 - eps ^ 2 := Real.sq_sqrt hlam2.le
  have hd_of : ∀ {g : ℝ → ℝ}, ContDiff ℝ ⊤ g → ∀ x, HasDerivAt g (deriv g x) x :=
    fun hg x ↦ (hg.differentiable (by simp) x).hasDerivAt
  rw [isShiftedBilayerSolution_spec_iff]
  refine ⟨isRegularLayerField_separable hf1_cd hu_cd K lam 0 d.x1Bar d.wBar,
    isRegularLayerField_separable hf2_cd hu_cd K lam d.x1Bar 1 d.wBar,
    fun p _ tau _ ↦ ?_, fun p _ tau _ ↦ ?_, fun y _ tau _ ↦ ?_, fun y _ tau _ ↦ ?_,
    fun x _ tau _ ↦ ?_, fun x _ tau _ ↦ ?_, fun x _ tau _ ↦ ?_, fun x _ tau _ ↦ ?_,
    fun y _ tau _ ↦ ?_, fun y _ tau _ ↦ ?_, hpe, fun _ _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl⟩
  · obtain ⟨hdt, hlap⟩ := dt_lap_separable hf1_cd hu_cd (hd_of hf1_cd)
      (fun x ↦ hasDerivAt_deriv_f1Mode sp.biABar w1 x hw1) (hd_of hu_cd)
      (fun y ↦ hasDerivAt_deriv_uMode sp.bi10Bar eps y heps_ne) K lam tau p
    dsimp only [Theta1]; rw [hdt, hlap, hw1_sq]
    simp only [Pi.zero_apply, add_zero]; field_simp [d.alphaBar_pos.ne']; ring
  · obtain ⟨hdt, hlap⟩ := dt_lap_separable hf2_cd hu_cd (hd_of hf2_cd)
      (fun x ↦ hasDerivAt_deriv_f2Mode a2 b2 w2 x) (hd_of hu_cd)
      (fun y ↦ hasDerivAt_deriv_uMode sp.bi10Bar eps y heps_ne) K lam tau p
    dsimp only [Theta2]; rw [hdt, hlap, hw2_sq]; simp only [Pi.zero_apply, add_zero]; ring
  · dsimp only [Theta1]; rw [derivWithin_separable_x hf1_cd d.x1Bar_pos
      (left_mem_Icc.2 d.x1Bar_pos.le), deriv_f1Mode_zero sp.biABar w1 hw1]
    simp only [pt_zero, pt_one]; ring
  · have hf2_one : deriv f2 1 = sp.biBBar * f2 1 := by
      have hsub := deriv_f2Mode_one_sub_biBBar sp.biBBar w2 a2 b2
      change deriv f2 1 - sp.biBBar * f2 1 = _ at hsub; linarith [hlon]
    dsimp only [Theta2]; rw [derivWithin_separable_x hf2_cd d.x1Bar_lt_one
      (right_mem_Icc.2 d.x1Bar_lt_one.le), hf2_one]; simp only [pt_zero, pt_one]; ring
  · dsimp only [Theta1]; rw [derivWithin_separable_y hu_cd d.wBar_pos
      (left_mem_Icc.2 d.wBar_pos.le), deriv_uMode_zero sp.bi10Bar eps heps_ne]
    simp only [pt_zero, pt_one]; ring
  · dsimp only [Theta1]; rw [derivWithin_separable_y hu_cd d.wBar_pos
      (right_mem_Icc.2 d.wBar_pos.le), deriv_uMode_wBar heps_ne hlat]
    simp only [pt_zero, pt_one]; ring
  · dsimp only [Theta2]; rw [derivWithin_separable_y hu_cd d.wBar_pos
      (left_mem_Icc.2 d.wBar_pos.le), deriv_uMode_zero sp.bi10Bar eps heps_ne, ← hlat_eq.1]
    simp only [pt_zero, pt_one]; ring
  · dsimp only [Theta2]; rw [derivWithin_separable_y hu_cd d.wBar_pos
      (right_mem_Icc.2 d.wBar_pos.le), deriv_uMode_wBar heps_ne hlat, ← hlat_eq.2]
    simp only [pt_zero, pt_one]; ring
  · dsimp only [Theta1, Theta2]
    rw [derivWithin_separable_x hf1_cd d.x1Bar_pos (right_mem_Icc.2 d.x1Bar_pos.le)]
    have hj1' := interfaceValJ1_eq_deriv si sp.biABar w1 d.x1Bar hw1
    simp only [si, mkScaledInterface_phiBar, mkScaledInterface_muBar, div_one] at hj1'
    simp only [pt_zero, pt_one, show f2 d.x1Bar = j1 from f2Mode_interface_val w2 d.x1Bar j1 j2]
    dsimp only [j1]; rw [hj1']; ring
  · dsimp only [Theta1, Theta2]
    rw [derivWithin_separable_x hf1_cd d.x1Bar_pos (right_mem_Icc.2 d.x1Bar_pos.le),
      derivWithin_separable_x hf2_cd d.x1Bar_lt_one (left_mem_Icc.2 d.x1Bar_lt_one.le)]
    have hj2' := interfaceFluxJ2_eq_deriv si sp.biABar w1 d.x1Bar hw1
    simp only [si, mkScaledInterface_etaBar, mkScaledInterface_varphiBar, div_one] at hj2'
    have hflx : deriv f2 d.x1Bar = j2 := deriv_f2Mode_interface_flux hw2 d.x1Bar j1 j2
    simp only [pt_zero, pt_one]; rw [hflx]; dsimp only [j2]; rw [hj2']; ring

end Papers.arxiv_2511_07453
