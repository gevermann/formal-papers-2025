module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Supriya Chatterjee, Pranab Sarkar, Benoy
   Talukdar, "Travelling-wave solutions and solitons of KdV, mKdV and NLS equations",
   arXiv:2508.18994 (v1), https://arxiv.org/abs/2508.18994v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.DispersiveSolitaryModulation.VirialIdentity
public import PaperLib.Analysis.PDE.KortewegDeVries.ConservationLaws
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Governing Equations and Travelling-Wave Reductions

Formulates the nonlinear evolution equations studied in `arXiv:2508.18994v1` — the Korteweg–de
Vries (KdV), modified KdV (mKdV), generalized mKdV, sine-Gordon, cubic nonlinear Schrödinger
(NLS), and Rosenau–Hyman `K(m, n)` equations — together with the Miura transformation, Cole–Hopf
linearization, and travelling-wave ODE reductions.

## Main declarations

* `Papers.arxiv_2508_18994.partialX`, `partialT`, `partialX2`, `partialX3`, `partialT2`,
  `cpartialX`, `cpartialT`, `cpartialX2`: spatial and temporal partial derivatives via `deriv`.
* `Papers.arxiv_2508_18994.IsKdVSolution`, `IsMKdVSolution`, `IsGenMKdVSolution`,
  `IsSineGordonSolution`, `IsNLSSolution`, `IsRosenauHymanSolution`: global classical PDE
  predicates (`IsKdVSolution` and `IsNLSSolution` defined directly on canonical
  `TauCeti.IsKdVSolution` and `TauCeti.IsNLSSolution`), with temporal and spatial regularity
  guards.
* `Papers.arxiv_2508_18994.miuraTransform`, `miuraTransformNeg`, `miura_kdv_identity`,
  `miura_defocusing_kdv_identity`, `miura_neg_kdv_of_defocusing_mkdv`,
  `riccati_iff_schrodinger_of_ne_zero`: Miura differential identities and Cole–Hopf
  linearization.
* `Papers.arxiv_2508_18994.travellingWave`, `travellingWave_satisfies_transport`,
  `travellingWave_isKdVSolution_iff`, `isKdVSolution_travellingWave_of_secondOrderODE`,
  `travellingWave_isMKdVSolution_iff`, `isMKdVSolution_travellingWave_of_secondOrderODE`,
  `travellingWave_isSineGordonSolution_iff`, `travellingWave_isGenMKdVSolution_iff`,
  `isGenMKdVSolution_travellingWave_of_duffingODE`: travelling-wave ODE reductions.
* `Papers.arxiv_2508_18994.nlsModulatedTravellingWave`, `nlsModulatedTravellingWaveC`,
  `isNLSSolution_modulatedTravellingWave_of_duffingODE`,
  `isNLSSolution_modulatedTravellingWaveC_iff`: phase-modulated travelling-wave reductions of the
  cubic NLS equation for real and complex envelopes.

## Source correspondence

* `integrable.tex` (`arXiv:2508.18994v1`):
  - Eq. (1) (`line 30`): `IsKdVSolution`.
  - Eq. (2) (`line 35`): `IsMKdVSolution`.
  - Eqs. (3)–(5) (`lines 39, 43, 47`): `miuraTransform`, `miuraTransformNeg`,
    `miura_kdv_identity`, `miura_defocusing_kdv_identity`, `miura_neg_kdv_of_defocusing_mkdv`,
    `riccati_iff_schrodinger_of_ne_zero`.
  - Eq. (6) (`line 53`): `IsNLSSolution`.
  - Eq. (7) & transport equation (`lines 59, 61`): `travellingWave`,
    `travellingWave_satisfies_transport`.
  - Eq. (8) (`line 64`): `IsSineGordonSolution`.
  - Eq. (9) (`line 68`): `IsGenMKdVSolution`.
  - Eqs. (10)–(11) (`lines 74, 78`): `travellingWave_isKdVSolution_iff`,
    `isKdVSolution_travellingWave_of_secondOrderODE`.
  - Eq. (17) (`line 112`): `travellingWave_isSineGordonSolution_iff`.
  - Eqs. (20)–(22) (`lines 136, 140, 144`): `travellingWave_isGenMKdVSolution_iff`,
    `isGenMKdVSolution_travellingWave_of_duffingODE`.
  - Eqs. (31)–(32) (`lines 191, 195`): `nlsModulatedTravellingWave`,
    `nlsModulatedTravellingWaveC`, `isNLSSolution_modulatedTravellingWave_of_duffingODE`,
    `isNLSSolution_modulatedTravellingWaveC_iff`.
  - Eq. (43) (`line 261`): `IsRosenauHymanSolution`.

## Formalization Notes

* Eq. (3) (`line 39`) states `V = \phi^2 + \phi_x` for the `+6` focusing signs of Eqs. (1)–(2);
  `miura_kdv_identity` records the exact identity with remainder `12 \phi_x \phi_{xx}`, while
  `miura_defocusing_kdv_identity` and `miura_neg_kdv_of_defocusing_mkdv` establish the exact
  correspondence for `V = \phi^2 + \phi_x` (mapping `φ_t - 6 φ^2 φ_x + φ_{3x} = 0` to
  `V_t - 6 V V_x + V_{3x} = 0`) and `V = -(\phi^2 + \phi_x)` (mapping to
  `V_t + 6 V V_x + V_{3x} = 0`).
-/

public section

namespace Papers.arxiv_2508_18994

/-! ### Partial derivatives for real and complex space-time fields -/

/-- First spatial partial derivative `∂_x V(x, t)`. -/
noncomputable def partialX (V : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  deriv (fun y ↦ V y t) x

/-- Pointwise definitional equation for `partialX`. -/
theorem partialX_apply (V : ℝ → ℝ → ℝ) (x t : ℝ) :
    partialX V x t = deriv (fun y ↦ V y t) x := by rfl

/-- First temporal partial derivative `∂_t V(x, t)`. -/
noncomputable def partialT (V : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  deriv (fun s ↦ V x s) t

/-- Pointwise definitional equation for `partialT`. -/
theorem partialT_apply (V : ℝ → ℝ → ℝ) (x t : ℝ) :
    partialT V x t = deriv (fun s ↦ V x s) t := by rfl

/-- Second spatial partial derivative `∂_x^2 V(x, t)`. -/
noncomputable def partialX2 (V : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  deriv (fun y ↦ partialX V y t) x

/-- Pointwise definitional equation for `partialX2`. -/
theorem partialX2_apply (V : ℝ → ℝ → ℝ) (x t : ℝ) :
    partialX2 V x t = deriv (fun y ↦ partialX V y t) x := by rfl

/-- Identification of `partialX2` with `iteratedDeriv 2`. -/
lemma partialX2_eq_iteratedDeriv_two (V : ℝ → ℝ → ℝ) (x t : ℝ) :
    partialX2 V x t = iteratedDeriv 2 (fun y ↦ V y t) x := by
  rw [partialX2_apply, iteratedDeriv_succ', iteratedDeriv_one]
  rfl

/-- Third spatial partial derivative `∂_x^3 V(x, t)`. -/
noncomputable def partialX3 (V : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  deriv (fun y ↦ partialX2 V y t) x

/-- Pointwise definitional equation for `partialX3`. -/
theorem partialX3_apply (V : ℝ → ℝ → ℝ) (x t : ℝ) :
    partialX3 V x t = deriv (fun y ↦ partialX2 V y t) x := by rfl

/-- Identification of `partialX3` with `iteratedDeriv 3`. -/
lemma partialX3_eq_iteratedDeriv_three (V : ℝ → ℝ → ℝ) (x t : ℝ) :
    partialX3 V x t = iteratedDeriv 3 (fun y ↦ V y t) x := by
  rw [partialX3_apply, iteratedDeriv_succ]
  have h2 : (fun y ↦ partialX2 V y t) = iteratedDeriv 2 (fun y ↦ V y t) :=
    funext fun y ↦ partialX2_eq_iteratedDeriv_two V y t
  rw [h2]

/-- Second temporal partial derivative `∂_t^2 V(x, t)`. -/
noncomputable def partialT2 (V : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  deriv (fun s ↦ partialT V x s) t

/-- Pointwise definitional equation for `partialT2`. -/
theorem partialT2_apply (V : ℝ → ℝ → ℝ) (x t : ℝ) :
    partialT2 V x t = deriv (fun s ↦ partialT V x s) t := by rfl

/-- First spatial partial derivative `∂_x u(x, t)` of a complex field. -/
noncomputable def cpartialX (u : ℝ → ℝ → ℂ) (x t : ℝ) : ℂ :=
  deriv (fun y ↦ u y t) x

/-- Pointwise definitional equation for `cpartialX`. -/
theorem cpartialX_apply (u : ℝ → ℝ → ℂ) (x t : ℝ) :
    cpartialX u x t = deriv (fun y ↦ u y t) x := by rfl

/-- First temporal partial derivative `∂_t u(x, t)` of a complex field. -/
noncomputable def cpartialT (u : ℝ → ℝ → ℂ) (x t : ℝ) : ℂ :=
  deriv (fun s ↦ u x s) t

/-- Pointwise definitional equation for `cpartialT`. -/
theorem cpartialT_apply (u : ℝ → ℝ → ℂ) (x t : ℝ) :
    cpartialT u x t = deriv (fun s ↦ u x s) t := by rfl

/-- Second spatial partial derivative `∂_x^2 u(x, t)` of a complex field. -/
noncomputable def cpartialX2 (u : ℝ → ℝ → ℂ) (x t : ℝ) : ℂ :=
  deriv (fun y ↦ cpartialX u y t) x

/-- Pointwise definitional equation for `cpartialX2`. -/
theorem cpartialX2_apply (u : ℝ → ℝ → ℂ) (x t : ℝ) :
    cpartialX2 u x t = deriv (fun y ↦ cpartialX u y t) x := by rfl

/-- Identification of `cpartialX2` with `iteratedDeriv 2`. -/
lemma cpartialX2_eq_iteratedDeriv_two (u : ℝ → ℝ → ℂ) (x t : ℝ) :
    cpartialX2 u x t = iteratedDeriv 2 (fun y ↦ u y t) x := by
  rw [cpartialX2_apply, iteratedDeriv_succ', iteratedDeriv_one]
  rfl

/-! ### Governing nonlinear evolution equations (Section 1) -/

/-- Global classical solution of the Korteweg–de Vries (KdV) equation
`V_t + 6 V V_x + V_{3x} = 0` (Eq. 1), defined directly on canonical
`PaperLib.PDE.IsKdVSolution 1 6` with temporal differentiability and spatial `C^3` regularity. -/
def IsKdVSolution (V : ℝ → ℝ → ℝ) : Prop :=
  PaperLib.PDE.IsKdVSolution 1 6 (fun t x ↦ V x t)

/-- Definitional unfolding of `IsKdVSolution` to `PaperLib.PDE.IsKdVSolution 1 6`. -/
theorem isKdVSolution_def (V : ℝ → ℝ → ℝ) :
    IsKdVSolution V = PaperLib.PDE.IsKdVSolution 1 6 (fun t x ↦ V x t) := by rfl

/-- Explicit PDE and regularity characterization of `IsKdVSolution`. -/
theorem isKdVSolution_iff {V : ℝ → ℝ → ℝ} :
    IsKdVSolution V ↔
      (∀ x t : ℝ, DifferentiableAt ℝ (fun s ↦ V x s) t) ∧
        (∀ t : ℝ, ContDiff ℝ 3 (fun y ↦ V y t)) ∧
        (∀ x t : ℝ, partialT V x t + 6 * V x t * partialX V x t + partialX3 V x t = 0) := by
  rw [isKdVSolution_def, PaperLib.PDE.isKdVSolution_def, PaperLib.PDE.isKdVSolutionOn_def]
  simp only [Set.mem_univ, forall_true_left]
  refine ⟨fun ⟨ht, hx, hpde⟩ ↦ ⟨fun x t ↦ ht t x, hx, fun x t ↦ ?_⟩,
    fun ⟨ht, hx, hpde⟩ ↦ ⟨fun t x ↦ ht x t, hx, fun t x ↦ ?_⟩⟩
  · have h := hpde t x
    rw [one_mul, ← partialT_apply V x t, ← partialX_apply V x t,
      ← partialX3_eq_iteratedDeriv_three V x t] at h
    linear_combination h
  · have h := hpde x t
    rw [one_mul, ← partialT_apply V x t, ← partialX_apply V x t,
      ← partialX3_eq_iteratedDeriv_three V x t]
    linear_combination h

/-- Global classical solution of the modified KdV (mKdV) equation
`φ_t + 6 φ^2 φ_x + φ_{3x} = 0` (Eq. 2), with temporal differentiability and spatial `C^3`
regularity guards. -/
def IsMKdVSolution (φ : ℝ → ℝ → ℝ) : Prop :=
  (∀ x t : ℝ, DifferentiableAt ℝ (fun s ↦ φ x s) t) ∧
    (∀ t : ℝ, ContDiff ℝ 3 (fun y ↦ φ y t)) ∧
    (∀ x t : ℝ, partialT φ x t + 6 * φ x t ^ 2 * partialX φ x t + partialX3 φ x t = 0)

/-- Definitional unfolding of `IsMKdVSolution`. -/
theorem isMKdVSolution_def (φ : ℝ → ℝ → ℝ) :
    IsMKdVSolution φ =
      ((∀ x t : ℝ, DifferentiableAt ℝ (fun s ↦ φ x s) t) ∧
        (∀ t : ℝ, ContDiff ℝ 3 (fun y ↦ φ y t)) ∧
        (∀ x t : ℝ, partialT φ x t + 6 * φ x t ^ 2 * partialX φ x t + partialX3 φ x t = 0)) := by
  rfl

/-- Explicit PDE and regularity characterization of `IsMKdVSolution`. -/
theorem isMKdVSolution_iff {φ : ℝ → ℝ → ℝ} :
    IsMKdVSolution φ ↔
      (∀ x t : ℝ, DifferentiableAt ℝ (fun s ↦ φ x s) t) ∧
        (∀ t : ℝ, ContDiff ℝ 3 (fun y ↦ φ y t)) ∧
        (∀ x t : ℝ, partialT φ x t + 6 * φ x t ^ 2 * partialX φ x t + partialX3 φ x t = 0) := by
  rfl

/-- Global classical solution of the generalized mKdV equation
`φ_t + α φ^2 φ_x + β φ_{3x} = 0` (Eq. 9), with temporal differentiability and spatial `C^3`
regularity guards. -/
def IsGenMKdVSolution (α β : ℝ) (φ : ℝ → ℝ → ℝ) : Prop :=
  (∀ x t : ℝ, DifferentiableAt ℝ (fun s ↦ φ x s) t) ∧
    (∀ t : ℝ, ContDiff ℝ 3 (fun y ↦ φ y t)) ∧
    (∀ x t : ℝ, partialT φ x t + α * φ x t ^ 2 * partialX φ x t + β * partialX3 φ x t = 0)

/-- Definitional unfolding of `IsGenMKdVSolution`. -/
theorem isGenMKdVSolution_def (α β : ℝ) (φ : ℝ → ℝ → ℝ) :
    IsGenMKdVSolution α β φ =
      ((∀ x t : ℝ, DifferentiableAt ℝ (fun s ↦ φ x s) t) ∧
        (∀ t : ℝ, ContDiff ℝ 3 (fun y ↦ φ y t)) ∧
        (∀ x t : ℝ,
          partialT φ x t + α * φ x t ^ 2 * partialX φ x t + β * partialX3 φ x t = 0)) := by
  rfl

/-- Explicit PDE and regularity characterization of `IsGenMKdVSolution`. -/
theorem isGenMKdVSolution_iff {α β : ℝ} {φ : ℝ → ℝ → ℝ} :
    IsGenMKdVSolution α β φ ↔
      (∀ x t : ℝ, DifferentiableAt ℝ (fun s ↦ φ x s) t) ∧
        (∀ t : ℝ, ContDiff ℝ 3 (fun y ↦ φ y t)) ∧
        (∀ x t : ℝ,
          partialT φ x t + α * φ x t ^ 2 * partialX φ x t + β * partialX3 φ x t = 0) := by
  rfl

/-- Global classical solution of the sine-Gordon equation `U_{xx} - U_{tt} = sin U` (Eq. 8),
with spatial and temporal `C^2` regularity guards. -/
def IsSineGordonSolution (U : ℝ → ℝ → ℝ) : Prop :=
  (∀ t : ℝ, ContDiff ℝ 2 (fun y ↦ U y t)) ∧
    (∀ x : ℝ, ContDiff ℝ 2 (fun s ↦ U x s)) ∧
    (∀ x t : ℝ, partialX2 U x t - partialT2 U x t = Real.sin (U x t))

/-- Definitional unfolding of `IsSineGordonSolution`. -/
theorem isSineGordonSolution_def (U : ℝ → ℝ → ℝ) :
    IsSineGordonSolution U =
      ((∀ t : ℝ, ContDiff ℝ 2 (fun y ↦ U y t)) ∧
        (∀ x : ℝ, ContDiff ℝ 2 (fun s ↦ U x s)) ∧
        (∀ x t : ℝ, partialX2 U x t - partialT2 U x t = Real.sin (U x t))) := by
  rfl

/-- Explicit PDE and regularity characterization of `IsSineGordonSolution`. -/
theorem isSineGordonSolution_iff {U : ℝ → ℝ → ℝ} :
    IsSineGordonSolution U ↔
      (∀ t : ℝ, ContDiff ℝ 2 (fun y ↦ U y t)) ∧
        (∀ x : ℝ, ContDiff ℝ 2 (fun s ↦ U x s)) ∧
        (∀ x t : ℝ, partialX2 U x t - partialT2 U x t = Real.sin (U x t)) := by
  rfl

/-- Global classical solution of the cubic nonlinear Schrödinger (NLS) equation
`i u_t + u_{xx} + λ |u|^2 u = 0` (Eq. 6), defined directly on canonical
`PaperLib.PDE.IsNLSSolution lam id` with temporal differentiability and spatial `C^2` regularity. -/
def IsNLSSolution (lam : ℝ) (u : ℝ → ℝ → ℂ) : Prop :=
  PaperLib.PDE.IsNLSSolution lam id (fun t x ↦ u x t)

/-- Definitional unfolding of `IsNLSSolution` to `PaperLib.PDE.IsNLSSolution`. -/
theorem isNLSSolution_def (lam : ℝ) (u : ℝ → ℝ → ℂ) :
    IsNLSSolution lam u = PaperLib.PDE.IsNLSSolution lam id (fun t x ↦ u x t) := by rfl

/-- Explicit PDE and regularity characterization of `IsNLSSolution`. -/
theorem isNLSSolution_iff {lam : ℝ} {u : ℝ → ℝ → ℂ} :
    IsNLSSolution lam u ↔
      (∀ x t : ℝ, DifferentiableAt ℝ (fun s ↦ u x s) t) ∧
        (∀ t : ℝ, ContDiff ℝ 2 (fun y ↦ u y t)) ∧
        (∀ x t : ℝ,
          Complex.I * cpartialT u x t + cpartialX2 u x t +
            (lam : ℂ) * ((‖u x t‖ ^ 2 : ℝ) : ℂ) * u x t = 0) := by
  rw [isNLSSolution_def, PaperLib.PDE.isNLSSolution_def]
  refine ⟨fun ⟨ht, hx, hpde⟩ ↦ ⟨fun x t ↦ ht t x, hx, fun x t ↦ ?_⟩,
    fun ⟨ht, hx, hpde⟩ ↦ ⟨fun t x ↦ ht x t, hx, fun t x ↦ ?_⟩⟩
  · have h := hpde t x
    dsimp [id] at h
    rw [← cpartialT_apply u x t, ← cpartialX2_eq_iteratedDeriv_two u x t] at h
    push_cast at h ⊢
    linear_combination h
  · have h := hpde x t
    dsimp [id]
    rw [← cpartialT_apply u x t, ← cpartialX2_eq_iteratedDeriv_two u x t]
    push_cast at h ⊢
    linear_combination h

/-- Global classical solution of the Rosenau–Hyman `K(m, n)` equation
`u_t + (u^m)_x + (u^n)_{xxx} = 0` for nonnegative fields `u ≥ 0` (Eq. 43), with temporal
differentiability of `u` and spatial `C^1` / `C^3` regularity guards on `u^m` and `u^n`. -/
def IsRosenauHymanSolution (m n : ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  (∀ x t : ℝ, 0 ≤ u x t) ∧
    (∀ x t : ℝ, DifferentiableAt ℝ (fun s ↦ u x s) t) ∧
    (∀ t : ℝ, ContDiff ℝ 1 (fun y ↦ u y t ^ m)) ∧
    (∀ t : ℝ, ContDiff ℝ 3 (fun y ↦ u y t ^ n)) ∧
    (∀ x t : ℝ,
      partialT u x t + partialX (fun y s ↦ u y s ^ m) x t +
        partialX3 (fun y s ↦ u y s ^ n) x t = 0)

/-- Definitional unfolding of `IsRosenauHymanSolution`. -/
theorem isRosenauHymanSolution_def (m n : ℝ) (u : ℝ → ℝ → ℝ) :
    IsRosenauHymanSolution m n u =
      ((∀ x t : ℝ, 0 ≤ u x t) ∧
        (∀ x t : ℝ, DifferentiableAt ℝ (fun s ↦ u x s) t) ∧
        (∀ t : ℝ, ContDiff ℝ 1 (fun y ↦ u y t ^ m)) ∧
        (∀ t : ℝ, ContDiff ℝ 3 (fun y ↦ u y t ^ n)) ∧
        (∀ x t : ℝ,
          partialT u x t + partialX (fun y s ↦ u y s ^ m) x t +
            partialX3 (fun y s ↦ u y s ^ n) x t = 0)) := by rfl

/-- Explicit PDE and regularity characterization of `IsRosenauHymanSolution`. -/
theorem isRosenauHymanSolution_iff {m n : ℝ} {u : ℝ → ℝ → ℝ} :
    IsRosenauHymanSolution m n u ↔
      (∀ x t : ℝ, 0 ≤ u x t) ∧
        (∀ x t : ℝ, DifferentiableAt ℝ (fun s ↦ u x s) t) ∧
        (∀ t : ℝ, ContDiff ℝ 1 (fun y ↦ u y t ^ m)) ∧
        (∀ t : ℝ, ContDiff ℝ 3 (fun y ↦ u y t ^ n)) ∧
        (∀ x t : ℝ,
          partialT u x t + partialX (fun y s ↦ u y s ^ m) x t +
            partialX3 (fun y s ↦ u y s ^ n) x t = 0) := by rfl

/-! ### Miura transformation and Cole–Hopf linearization (Eqs. 3–5) -/

/-- The Miura transformation `V = φ^2 + φ_x` (Eq. 3). -/
noncomputable def miuraTransform (φ : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  φ x t ^ 2 + partialX φ x t

/-- Function-level definitional equation for `miuraTransform`. -/
theorem miuraTransform_def (φ : ℝ → ℝ → ℝ) :
    miuraTransform φ = fun x t ↦ φ x t ^ 2 + partialX φ x t := by rfl

/-- Pointwise definitional equation for `miuraTransform`. -/
theorem miuraTransform_apply (φ : ℝ → ℝ → ℝ) (x t : ℝ) :
    miuraTransform φ x t = φ x t ^ 2 + partialX φ x t := by rfl

/-- The negated Miura transformation `V = -(φ^2 + φ_x)`. -/
noncomputable def miuraTransformNeg (φ : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  -(φ x t ^ 2 + partialX φ x t)

/-- Function-level definitional equation for `miuraTransformNeg`. -/
theorem miuraTransformNeg_def (φ : ℝ → ℝ → ℝ) :
    miuraTransformNeg φ = fun x t ↦ -(φ x t ^ 2 + partialX φ x t) := by rfl

/-- Pointwise definitional equation for `miuraTransformNeg`. -/
theorem miuraTransformNeg_apply (φ : ℝ → ℝ → ℝ) (x t : ℝ) :
    miuraTransformNeg φ x t = -(φ x t ^ 2 + partialX φ x t) := by rfl

/-- Spatial derivatives of `miuraTransform φ` up to order three for smooth `φ`. -/
lemma miuraTransform_derivs {φ : ℝ → ℝ → ℝ} (hφ : ContDiff ℝ 4 (Function.uncurry φ)) (x t : ℝ) :
    partialX (miuraTransform φ) x t = 2 * φ x t * partialX φ x t + partialX2 φ x t ∧
    partialX3 (miuraTransform φ) x t =
      6 * partialX φ x t * partialX2 φ x t + 2 * φ x t * partialX3 φ x t +
        deriv (fun y ↦ partialX3 φ y t) x := by
  have hx0 : ContDiff ℝ 4 (fun y ↦ φ y t) :=
    hφ.comp (contDiff_id.prodMk contDiff_const)
  have hx1 : ContDiff ℝ 3 (fun y ↦ partialX φ y t) :=
    ContDiff.deriv' (hx0.of_le (by norm_num))
  have hx2 : ContDiff ℝ 2 (fun y ↦ partialX2 φ y t) :=
    ContDiff.deriv' (hx1.of_le (by norm_num))
  have hx3 : ContDiff ℝ 1 (fun y ↦ partialX3 φ y t) :=
    ContDiff.deriv' (hx2.of_le (by norm_num))
  have h1 : ∀ y, partialX (miuraTransform φ) y t =
      2 * φ y t * partialX φ y t + partialX2 φ y t := by
    intro y
    have hφy := (hx0.differentiable (by norm_num)).differentiableAt (x := y) |>.hasDerivAt
    have hd1 : HasDerivAt (fun z ↦ φ z t ^ 2) (2 * φ y t * partialX φ y t) y := by
      convert hφy.fun_pow 2 using 1
      simp only [partialX]
      ring
    have hd2 : HasDerivAt (fun z ↦ partialX φ z t) (partialX2 φ y t) y :=
      (hx1.differentiable (by norm_num)).differentiableAt.hasDerivAt
    exact (hd1.fun_add hd2).deriv
  refine ⟨h1 x, ?_⟩
  have h2 : ∀ y, partialX2 (miuraTransform φ) y t =
      2 * partialX φ y t ^ 2 + 2 * φ y t * partialX2 φ y t + partialX3 φ y t := by
    intro y
    have hφy := (hx0.differentiable (by norm_num)).differentiableAt (x := y) |>.hasDerivAt
    have hφ'y := (hx1.differentiable (by norm_num)).differentiableAt (x := y) |>.hasDerivAt
    have hd_a : HasDerivAt (fun z ↦ 2 * φ z t * partialX φ z t)
        (2 * partialX φ y t ^ 2 + 2 * φ y t * partialX2 φ y t) y := by
      convert ((hφy.const_mul 2).fun_mul hφ'y) using 1
      simp only [partialX, partialX2]
      ring
    have hd_b : HasDerivAt (fun z ↦ partialX2 φ z t) (partialX3 φ y t) y :=
      (hx2.differentiable (by norm_num)).differentiableAt.hasDerivAt
    have hfun : (fun z ↦ partialX (miuraTransform φ) z t) =
        fun z ↦ 2 * φ z t * partialX φ z t + partialX2 φ z t := funext h1
    rw [partialX2, hfun]
    exact (hd_a.fun_add hd_b).deriv
  have hfun2 : (fun z ↦ partialX2 (miuraTransform φ) z t) =
      fun z ↦ 2 * partialX φ z t ^ 2 + 2 * φ z t * partialX2 φ z t + partialX3 φ z t :=
    funext h2
  rw [partialX3, hfun2]
  have hφ'x := (hx1.differentiable (by norm_num)).differentiableAt (x := x) |>.hasDerivAt
  have hd_p1 : HasDerivAt (fun z ↦ 2 * partialX φ z t ^ 2)
      (4 * partialX φ x t * partialX2 φ x t) x := by
    convert ((hφ'x.fun_pow 2).const_mul 2) using 1
    simp only [partialX2]
    ring
  have hφx := (hx0.differentiable (by norm_num)).differentiableAt (x := x) |>.hasDerivAt
  have hφ''x := (hx2.differentiable (by norm_num)).differentiableAt (x := x) |>.hasDerivAt
  have hd_p2 : HasDerivAt (fun z ↦ 2 * φ z t * partialX2 φ z t)
      (2 * partialX φ x t * partialX2 φ x t + 2 * φ x t * partialX3 φ x t) x := by
    convert ((hφx.const_mul 2).fun_mul hφ''x) using 1
    simp only [partialX, partialX3]
  have hd_p3 : HasDerivAt (fun z ↦ partialX3 φ z t)
      (deriv (fun y ↦ partialX3 φ y t) x) x :=
    (hx3.differentiable (by norm_num)).differentiableAt.hasDerivAt
  have hd_sum : HasDerivAt
      (fun z ↦ 2 * partialX φ z t ^ 2 + 2 * φ z t * partialX2 φ z t + partialX3 φ z t)
      (6 * partialX φ x t * partialX2 φ x t + 2 * φ x t * partialX3 φ x t +
        deriv (fun y ↦ partialX3 φ y t) x) x := by
    convert (hd_p1.fun_add hd_p2).fun_add hd_p3 using 1
    ring
  exact hd_sum.deriv

private lemma partialX_eq_fderiv {φ : ℝ → ℝ → ℝ} (hφ : Differentiable ℝ (Function.uncurry φ))
    (y s : ℝ) :
    partialX φ y s = fderiv ℝ (Function.uncurry φ) (y, s) (1, 0) := by
  have hp : HasFDerivAt (Function.uncurry φ) (fderiv ℝ (Function.uncurry φ) (y, s)) (y, s) :=
    (hφ (y, s)).hasFDerivAt
  have hline : HasDerivAt (fun z : ℝ ↦ (z, s)) ((1 : ℝ), (0 : ℝ)) y :=
    (hasDerivAt_id y).prodMk (hasDerivAt_const y s)
  exact (hp.comp_hasDerivAt y hline).deriv

private lemma partialT_eq_fderiv {φ : ℝ → ℝ → ℝ} (hφ : Differentiable ℝ (Function.uncurry φ))
    (y s : ℝ) :
    partialT φ y s = fderiv ℝ (Function.uncurry φ) (y, s) (0, 1) := by
  have hp : HasFDerivAt (Function.uncurry φ) (fderiv ℝ (Function.uncurry φ) (y, s)) (y, s) :=
    (hφ (y, s)).hasFDerivAt
  have hline : HasDerivAt (fun r : ℝ ↦ (y, r)) ((0 : ℝ), (1 : ℝ)) s :=
    (hasDerivAt_const s y).prodMk (hasDerivAt_id s)
  exact (hp.comp_hasDerivAt s hline).deriv

/-- Exact Miura differential identity for `V = φ^2 + φ_x` under the `+6` KdV/mKdV operators:
`V_t + 6 V V_x + V_{3x} = (2φ + ∂_x)(φ_t + 6 φ^2 φ_x + φ_{3x}) + 12 φ_x φ_{xx}`. -/
theorem miura_kdv_identity {φ : ℝ → ℝ → ℝ} (hφ : ContDiff ℝ 4 (Function.uncurry φ)) (x t : ℝ) :
    let V := miuraTransform φ
    let M := fun y s ↦ partialT φ y s + 6 * φ y s ^ 2 * partialX φ y s + partialX3 φ y s
    partialT V x t + 6 * V x t * partialX V x t + partialX3 V x t =
      2 * φ x t * M x t + partialX M x t + 12 * partialX φ x t * partialX2 φ x t := by
  intro V M
  obtain ⟨hVx, hVxxx⟩ := miuraTransform_derivs hφ x t
  have hφd : Differentiable ℝ (Function.uncurry φ) := hφ.differentiable (by norm_num)
  have ht0 : ContDiff ℝ 4 (fun s ↦ φ x s) :=
    hφ.comp (contDiff_const.prodMk contDiff_id)
  have htx : ContDiff ℝ 3 (fun s ↦ partialX φ x s) := by
    have hdx : ContDiff ℝ 3 (fun p : ℝ × ℝ ↦ partialX φ p.1 p.2) := by
      have h1 : ContDiff ℝ 3 (fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry φ) p (1, 0)) :=
        (hφ.fderiv_right (m := 3) (by norm_num)).clm_apply contDiff_const
      convert h1 using 1
      ext ⟨y, s⟩
      exact partialX_eq_fderiv hφd y s
    exact hdx.comp (contDiff_const.prodMk contDiff_id)
  have hVt : partialT V x t = 2 * φ x t * partialT φ x t + deriv (fun s ↦ partialX φ x s) t := by
    have hφt := (ht0.differentiable (by norm_num)).differentiableAt (x := t) |>.hasDerivAt
    have hd1 : HasDerivAt (fun s ↦ φ x s ^ 2) (2 * φ x t * partialT φ x t) t := by
      convert hφt.fun_pow 2 using 1
      simp only [partialT]
      ring
    have hd2 : HasDerivAt (fun s ↦ partialX φ x s) (deriv (fun s ↦ partialX φ x s) t) t :=
      (htx.differentiable (by norm_num)).differentiableAt.hasDerivAt
    exact (hd1.fun_add hd2).deriv
  have hx0 : ContDiff ℝ 4 (fun y ↦ φ y t) :=
    hφ.comp (contDiff_id.prodMk contDiff_const)
  have hx1 : ContDiff ℝ 3 (fun y ↦ partialX φ y t) :=
    ContDiff.deriv' (hx0.of_le (by norm_num))
  have hx2 : ContDiff ℝ 2 (fun y ↦ partialX2 φ y t) :=
    ContDiff.deriv' (hx1.of_le (by norm_num))
  have hx3 : ContDiff ℝ 1 (fun y ↦ partialX3 φ y t) :=
    ContDiff.deriv' (hx2.of_le (by norm_num))
  have hxt : ContDiff ℝ 3 (fun y ↦ partialT φ y t) := by
    have hdt : ContDiff ℝ 3 (fun p : ℝ × ℝ ↦ partialT φ p.1 p.2) := by
      have h1 : ContDiff ℝ 3 (fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry φ) p (0, 1)) :=
        (hφ.fderiv_right (m := 3) (by norm_num)).clm_apply contDiff_const
      convert h1 using 1
      ext ⟨y, s⟩
      exact partialT_eq_fderiv hφd y s
    exact hdt.comp (contDiff_id.prodMk contDiff_const)
  have h_comm : deriv (fun y ↦ partialT φ y t) x = deriv (fun s ↦ partialX φ x s) t := by
    have h2 : ContDiff ℝ 2 (Function.uncurry φ) := hφ.of_le (by norm_num)
    have hsym := (h2.contDiffAt (x := (x, t))).isSymmSndFDerivAt (by simp)
    have hxy := hsym.eq (1, 0) (0, 1)
    have hDφ : DifferentiableAt ℝ (fderiv ℝ (Function.uncurry φ)) (x, t) :=
      ((h2.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)).differentiableAt
    have h_lhs : deriv (fun s ↦ partialX φ x s) t =
        fderiv ℝ (fderiv ℝ (Function.uncurry φ)) (x, t) (0, 1) (1, 0) := by
      have hx_eq : (fun s ↦ partialX φ x s) =
          fun s ↦ fderiv ℝ (Function.uncurry φ) (x, s) (1, 0) :=
        funext fun s ↦ partialX_eq_fderiv hφd x s
      have hF : HasFDerivAt (fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry φ) p (1, 0))
          ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).comp
            (fderiv ℝ (fderiv ℝ (Function.uncurry φ)) (x, t))) (x, t) :=
        (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).hasFDerivAt.comp (x, t)
          hDφ.hasFDerivAt
      have hline : HasDerivAt (fun r : ℝ ↦ (x, r)) ((0 : ℝ), (1 : ℝ)) t :=
        (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
      have hc := hF.comp_hasDerivAt t hline
      rw [hx_eq]
      exact hc.deriv
    have h_rhs : deriv (fun y ↦ partialT φ y t) x =
        fderiv ℝ (fderiv ℝ (Function.uncurry φ)) (x, t) (1, 0) (0, 1) := by
      have ht_eq : (fun y ↦ partialT φ y t) =
          fun y ↦ fderiv ℝ (Function.uncurry φ) (y, t) (0, 1) :=
        funext fun y ↦ partialT_eq_fderiv hφd y t
      have hF : HasFDerivAt (fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry φ) p (0, 1))
          ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).comp
            (fderiv ℝ (fderiv ℝ (Function.uncurry φ)) (x, t))) (x, t) :=
        (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp (x, t)
          hDφ.hasFDerivAt
      have hline : HasDerivAt (fun r : ℝ ↦ (r, t)) ((1 : ℝ), (0 : ℝ)) x :=
        (hasDerivAt_id x).prodMk (hasDerivAt_const x t)
      have hc := hF.comp_hasDerivAt x hline
      rw [ht_eq]
      exact hc.deriv
    rw [h_rhs, h_lhs, hxy]
  have hMx : partialX M x t =
      deriv (fun y ↦ partialT φ y t) x +
        (12 * φ x t * partialX φ x t ^ 2 + 6 * φ x t ^ 2 * partialX2 φ x t) +
        deriv (fun y ↦ partialX3 φ y t) x := by
    have hd1 : HasDerivAt (fun y ↦ partialT φ y t) (deriv (fun y ↦ partialT φ y t) x) x :=
      (hxt.differentiable (by norm_num)).differentiableAt.hasDerivAt
    have hφx := (hx0.differentiable (by norm_num)).differentiableAt (x := x) |>.hasDerivAt
    have hφ'x := (hx1.differentiable (by norm_num)).differentiableAt (x := x) |>.hasDerivAt
    have hd2 : HasDerivAt (fun y ↦ 6 * φ y t ^ 2 * partialX φ y t)
        (12 * φ x t * partialX φ x t ^ 2 + 6 * φ x t ^ 2 * partialX2 φ x t) x := by
      convert (((hφx.fun_pow 2).const_mul 6).fun_mul hφ'x) using 1
      simp only [partialX, partialX2]
      ring
    have hd3 : HasDerivAt (fun y ↦ partialX3 φ y t) (deriv (fun y ↦ partialX3 φ y t) x) x :=
      (hx3.differentiable (by norm_num)).differentiableAt.hasDerivAt
    exact ((hd1.fun_add hd2).fun_add hd3).deriv
  rw [hVt, hVx, hVxxx, hMx, h_comm]
  dsimp [V, M, miuraTransform]
  ring

/-- Defocusing Miura theorem: for `V = φ^2 + φ_x` (Eq. 3),
`V_t - 6 V V_x + V_{3x} = (2φ + ∂_x)(φ_t - 6 φ^2 φ_x + φ_{3x})`. -/
theorem miura_defocusing_kdv_identity {φ : ℝ → ℝ → ℝ} (hφ : ContDiff ℝ 4 (Function.uncurry φ))
    (x t : ℝ) :
    let V := miuraTransform φ
    let D := fun y s ↦ partialT φ y s - 6 * φ y s ^ 2 * partialX φ y s + partialX3 φ y s
    partialT V x t - 6 * V x t * partialX V x t + partialX3 V x t =
      2 * φ x t * D x t + partialX D x t := by
  intro V D
  have hid := miura_kdv_identity hφ x t
  obtain ⟨hVx, _⟩ := miuraTransform_derivs hφ x t
  have hφd : Differentiable ℝ (Function.uncurry φ) := hφ.differentiable (by norm_num)
  have hx0 : ContDiff ℝ 4 (fun y ↦ φ y t) := hφ.comp (contDiff_id.prodMk contDiff_const)
  have hx1 : ContDiff ℝ 3 (fun y ↦ partialX φ y t) :=
    ContDiff.deriv' (hx0.of_le (by norm_num))
  have hφx := (hx0.differentiable (by norm_num)).differentiableAt (x := x) |>.hasDerivAt
  have hφ'x := (hx1.differentiable (by norm_num)).differentiableAt (x := x) |>.hasDerivAt
  have hd_cubic : HasDerivAt (fun y ↦ 6 * φ y t ^ 2 * partialX φ y t)
      (12 * φ x t * partialX φ x t ^ 2 + 6 * φ x t ^ 2 * partialX2 φ x t) x := by
    convert (((hφx.fun_pow 2).const_mul 6).fun_mul hφ'x) using 1
    simp only [partialX, partialX2]
    ring
  set M := fun y s ↦ partialT φ y s + 6 * φ y s ^ 2 * partialX φ y s + partialX3 φ y s
  have hdiff_fn : (fun y ↦ M y t) = fun y ↦ D y t + 2 * (6 * φ y t ^ 2 * partialX φ y t) := by
    ext y
    dsimp [M, D]
    ring
  have hD_diff : DifferentiableAt ℝ (fun y ↦ D y t) x := by
    have hxt : ContDiff ℝ 3 (fun y ↦ partialT φ y t) := by
      have hdt : ContDiff ℝ 3 (fun p : ℝ × ℝ ↦ partialT φ p.1 p.2) := by
        have h1 : ContDiff ℝ 3 (fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry φ) p (0, 1)) :=
          (hφ.fderiv_right (m := 3) (by norm_num)).clm_apply contDiff_const
        convert h1 using 1
        ext ⟨y, s⟩
        exact partialT_eq_fderiv hφd y s
      exact hdt.comp (contDiff_id.prodMk contDiff_const)
    have hx2 : ContDiff ℝ 2 (fun y ↦ partialX2 φ y t) :=
      ContDiff.deriv' (hx1.of_le (by norm_num))
    have hx3 : ContDiff ℝ 1 (fun y ↦ partialX3 φ y t) :=
      ContDiff.deriv' (hx2.of_le (by norm_num))
    exact (((hxt.differentiable (by norm_num)).differentiableAt).sub
      hd_cubic.differentiableAt).add ((hx3.differentiable (by norm_num)).differentiableAt)
  have hMD : partialX M x t = partialX D x t +
      2 * (12 * φ x t * partialX φ x t ^ 2 + 6 * φ x t ^ 2 * partialX2 φ x t) := by
    rw [partialX, hdiff_fn]
    exact (hD_diff.hasDerivAt.fun_add (hd_cubic.const_mul 2)).deriv
  dsimp only at hid
  rw [hMD, hVx] at hid
  rw [hVx]
  dsimp [V, M, D, miuraTransform] at hid ⊢
  linarith

/-- Sign-adapted Miura theorem: if `φ` solves the defocusing mKdV equation
`φ_t - 6 φ^2 φ_x + φ_{3x} = 0`, then `V = -(φ^2 + φ_x)` solves the focusing KdV equation
`V_t + 6 V V_x + V_{3x} = 0` (Eq. 1). -/
theorem miura_neg_kdv_of_defocusing_mkdv {φ : ℝ → ℝ → ℝ}
    (hφ : ContDiff ℝ 4 (Function.uncurry φ))
    (hdefoc : ∀ x t : ℝ, partialT φ x t - 6 * φ x t ^ 2 * partialX φ x t + partialX3 φ x t = 0) :
    IsKdVSolution (miuraTransformNeg φ) := by
  rw [isKdVSolution_iff]
  have hφd : Differentiable ℝ (Function.uncurry φ) := hφ.differentiable (by norm_num)
  have hdx : ContDiff ℝ 3 (fun p : ℝ × ℝ ↦ partialX φ p.1 p.2) := by
    have h1 : ContDiff ℝ 3 (fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry φ) p (1, 0)) :=
      (hφ.fderiv_right (m := 3) (by norm_num)).clm_apply contDiff_const
    convert h1 using 1
    ext ⟨y, s⟩
    exact partialX_eq_fderiv hφd y s
  refine ⟨fun x t ↦ ?_, fun t ↦ ?_, fun x t ↦ ?_⟩
  · have ht0 : ContDiff ℝ 3 (fun s ↦ φ x s) :=
      (hφ.of_le (by norm_num)).comp (contDiff_const.prodMk contDiff_id)
    have htx : ContDiff ℝ 3 (fun s ↦ partialX φ x s) :=
      hdx.comp (contDiff_const.prodMk contDiff_id)
    have hV : ContDiff ℝ 3 (fun s ↦ miuraTransformNeg φ x s) := ((ht0.pow 2).add htx).neg
    exact (hV.differentiable (by norm_num)).differentiableAt
  · have hx0 : ContDiff ℝ 4 (fun y ↦ φ y t) := hφ.comp (contDiff_id.prodMk contDiff_const)
    have hx1 : ContDiff ℝ 3 (fun y ↦ partialX φ y t) := ContDiff.deriv' (hx0.of_le (by norm_num))
    exact (((hx0.of_le (by norm_num)).pow 2).add hx1).neg
  · have hid := miura_defocusing_kdv_identity hφ x t
    dsimp only at hid
    have hDx :
        partialX (fun y s ↦ partialT φ y s - 6 * φ y s ^ 2 * partialX φ y s + partialX3 φ y s)
          x t = 0 := by
      have hfun : (fun y ↦ partialT φ y t - 6 * φ y t ^ 2 * partialX φ y t + partialX3 φ y t) =
          fun _ ↦ 0 := funext fun y ↦ hdefoc y t
      rw [partialX, hfun, deriv_const]
    have hneg : ∀ (g : ℝ → ℝ) (z : ℝ), deriv (fun u ↦ -g u) z = -deriv g z := fun g z ↦
      deriv.neg (f := g) (x := z)
    have hV_eq : miuraTransformNeg φ = fun y s ↦ -miuraTransform φ y s := rfl
    have hVt : partialT (miuraTransformNeg φ) x t = -partialT (miuraTransform φ) x t := by
      simp only [partialT, hV_eq, hneg]
    have hVx : partialX (miuraTransformNeg φ) x t = -partialX (miuraTransform φ) x t := by
      simp only [partialX, hV_eq, hneg]
    have hVx2 : ∀ y, partialX2 (miuraTransformNeg φ) y t = -partialX2 (miuraTransform φ) y t := by
      intro y
      have hf : (fun z ↦ partialX (miuraTransformNeg φ) z t) =
          fun z ↦ -partialX (miuraTransform φ) z t :=
        funext fun z ↦ by simp only [partialX, hV_eq, hneg]
      simp only [partialX2, hf, hneg]
    have hVx3 : partialX3 (miuraTransformNeg φ) x t = -partialX3 (miuraTransform φ) x t := by
      have hf : (fun z ↦ partialX2 (miuraTransformNeg φ) z t) =
          fun z ↦ -partialX2 (miuraTransform φ) z t := funext hVx2
      simp only [partialX3, hf, hneg]
    rw [hVt, hVx, hVx3]
    simp only [miuraTransformNeg]
    dsimp only [miuraTransform] at hid
    rw [hdefoc x t, hDx] at hid
    linarith

/-- Cole–Hopf / Riccati linearization (Eqs. 4–5): if `ψ(·, t)` is twice differentiable and
nonzero at `x` with `φ(y, t) = ψ_x(y, t) / ψ(y, t)`, then the Riccati relation
`φ^2 + φ_x = V` holds at `(x, t)` if and only if `ψ_{xx} - V ψ = 0` at `(x, t)`. -/
theorem riccati_iff_schrodinger_of_ne_zero {ψ V : ℝ → ℝ → ℝ} {x t : ℝ}
    (hψ1 : Differentiable ℝ (fun y ↦ ψ y t))
    (hψ2 : DifferentiableAt ℝ (fun y ↦ partialX ψ y t) x)
    (hψ_ne : ψ x t ≠ 0) :
    let φ := fun y s ↦ partialX ψ y s / ψ y s
    φ x t ^ 2 + partialX φ x t = V x t ↔ partialX2 ψ x t - V x t * ψ x t = 0 := by
  intro φ
  have hd_num : HasDerivAt (fun y ↦ partialX ψ y t) (partialX2 ψ x t) x := hψ2.hasDerivAt
  have hd_den : HasDerivAt (fun y ↦ ψ y t) (partialX ψ x t) x :=
    (hψ1.differentiableAt).hasDerivAt
  have hd_quot : HasDerivAt (fun y ↦ φ y t)
      ((partialX2 ψ x t * ψ x t - partialX ψ x t * partialX ψ x t) / ψ x t ^ 2) x :=
    hd_num.div hd_den hψ_ne
  have hφx : partialX φ x t =
      (partialX2 ψ x t * ψ x t - partialX ψ x t * partialX ψ x t) / ψ x t ^ 2 :=
    hd_quot.deriv
  rw [hφx]
  dsimp [φ]
  constructor
  · intro h
    have hmul : ((partialX ψ x t / ψ x t) ^ 2 +
        (partialX2 ψ x t * ψ x t - partialX ψ x t * partialX ψ x t) / ψ x t ^ 2) * ψ x t =
        V x t * ψ x t := congrArg (· * ψ x t) h
    have hsimp : ((partialX ψ x t / ψ x t) ^ 2 +
        (partialX2 ψ x t * ψ x t - partialX ψ x t * partialX ψ x t) / ψ x t ^ 2) * ψ x t =
        partialX2 ψ x t := by
      field_simp [hψ_ne]
      ring
    linarith
  · intro h
    have hxx : partialX2 ψ x t = V x t * ψ x t := sub_eq_zero.mp h
    rw [hxx]
    field_simp [hψ_ne]
    ring

/-! ### Travelling-wave ansatz and ODE reductions (Eqs. 7, 10–11, 17, 20–22, 31–32) -/

/-- Travelling-wave profile `ω(x, t) = f(x - c t)` (Eq. 7). -/
def travellingWave {α : Type*} (f : ℝ → α) (c : ℝ) (x t : ℝ) : α :=
  f (x - c * t)

/-- Function-level definitional equation for `travellingWave`. -/
theorem travellingWave_def {α : Type*} (f : ℝ → α) (c : ℝ) :
    travellingWave f c = fun x t ↦ f (x - c * t) := by rfl

/-- Pointwise definitional equation for `travellingWave`. -/
theorem travellingWave_apply {α : Type*} (f : ℝ → α) (c x t : ℝ) :
    travellingWave f c x t = f (x - c * t) := by rfl

/-- Every differentiable travelling wave `ω(x, t) = f(x - c t)` solves the linear transport
equation `ω_t + c ω_x = 0` (`line 61`). -/
theorem travellingWave_satisfies_transport {f : ℝ → ℝ} (hf : Differentiable ℝ f) (c x t : ℝ) :
    partialT (travellingWave f c) x t + c * partialX (travellingWave f c) x t = 0 := by
  have hx : partialX (travellingWave f c) x t = deriv f (x - c * t) := by
    have hd : HasDerivAt (fun y ↦ f (y - c * t)) (deriv f (x - c * t) * 1) x :=
      (hf.differentiableAt.hasDerivAt).comp x ((hasDerivAt_id x).sub_const (c * t))
    simpa [partialX, travellingWave] using hd.deriv
  have ht : partialT (travellingWave f c) x t = deriv f (x - c * t) * (-c) := by
    have hlin : HasDerivAt (fun s ↦ x - c * s) (-c) t := by
      simpa using ((hasDerivAt_id t).const_mul c).const_sub x
    have hd : HasDerivAt (fun s ↦ f (x - c * s)) (deriv f (x - c * t) * (-c)) t :=
      (hf.differentiableAt.hasDerivAt).comp t hlin
    simpa [partialT, travellingWave] using hd.deriv
  rw [ht, hx]
  ring

/-- Helper computing spatial derivatives of `travellingWave f c` up to order three. -/
lemma travellingWave_spatial_derivs {f : ℝ → ℝ} (hf : ContDiff ℝ 3 f) (c x t : ℝ) :
    partialX (travellingWave f c) x t = deriv f (x - c * t) ∧
    partialX2 (travellingWave f c) x t = deriv (deriv f) (x - c * t) ∧
    partialX3 (travellingWave f c) x t = deriv (deriv (deriv f)) (x - c * t) := by
  have hf1 : ContDiff ℝ 2 (deriv f) := ContDiff.deriv' (hf.of_le (by norm_num))
  have hf2 : ContDiff ℝ 1 (deriv (deriv f)) := ContDiff.deriv' (hf1.of_le (by norm_num))
  have h1 : ∀ y, partialX (travellingWave f c) y t = deriv f (y - c * t) := by
    intro y
    have hd : HasDerivAt (fun z ↦ f (z - c * t)) (deriv f (y - c * t) * 1) y :=
      ((hf.differentiable (by norm_num)).differentiableAt.hasDerivAt).comp y
        ((hasDerivAt_id y).sub_const (c * t))
    simpa [partialX, travellingWave] using hd.deriv
  have h2 : ∀ y, partialX2 (travellingWave f c) y t = deriv (deriv f) (y - c * t) := by
    intro y
    have hfun : (fun z ↦ partialX (travellingWave f c) z t) = fun z ↦ deriv f (z - c * t) :=
      funext h1
    rw [partialX2, hfun]
    have hd : HasDerivAt (fun z ↦ deriv f (z - c * t)) (deriv (deriv f) (y - c * t) * 1) y :=
      ((hf1.differentiable (by norm_num)).differentiableAt.hasDerivAt).comp y
        ((hasDerivAt_id y).sub_const (c * t))
    simpa using hd.deriv
  refine ⟨h1 x, h2 x, ?_⟩
  have hfun2 : (fun z ↦ partialX2 (travellingWave f c) z t) =
      fun z ↦ deriv (deriv f) (z - c * t) := funext h2
  rw [partialX3, hfun2]
  have hd : HasDerivAt (fun z ↦ deriv (deriv f) (z - c * t))
      (deriv (deriv (deriv f)) (x - c * t) * 1) x :=
    ((hf2.differentiable (by norm_num)).differentiableAt.hasDerivAt).comp x
      ((hasDerivAt_id x).sub_const (c * t))
  simpa using hd.deriv

private lemma travellingWave_regularity {f : ℝ → ℝ} (hf : ContDiff ℝ 3 f) (c : ℝ) :
    (∀ x t : ℝ, DifferentiableAt ℝ (fun s ↦ travellingWave f c x s) t) ∧
      (∀ t : ℝ, ContDiff ℝ 3 (fun y ↦ travellingWave f c y t)) := by
  refine ⟨fun x t ↦ ?_, fun t ↦ ?_⟩
  · have hd : DifferentiableAt ℝ f (x - c * t) := (hf.differentiable (by norm_num)).differentiableAt
    have hlin : DifferentiableAt ℝ (fun s : ℝ ↦ x - c * s) t :=
      (((hasDerivAt_id t).const_mul c).const_sub x).differentiableAt
    exact hd.comp t hlin
  · exact hf.comp (contDiff_id.sub contDiff_const)

private lemma travellingWave_thirdOrderPDE_iff {f : ℝ → ℝ} (hf : ContDiff ℝ 3 f) (c β : ℝ)
    (P : ℝ → ℝ) :
    (∀ x t : ℝ, partialT (travellingWave f c) x t +
        P (travellingWave f c x t) * partialX (travellingWave f c) x t +
        β * partialX3 (travellingWave f c) x t = 0) ↔
      ∀ ξ : ℝ, -c * deriv f ξ + P (f ξ) * deriv f ξ + β * deriv (deriv (deriv f)) ξ = 0 := by
  have hd1 := hf.differentiable (by norm_num)
  constructor
  · intro h ξ
    have h0 := h ξ 0
    obtain ⟨hx, _, hxxx⟩ := travellingWave_spatial_derivs hf c ξ 0
    have htr := travellingWave_satisfies_transport hd1 c ξ 0
    simp only [sub_zero, mul_zero] at hx hxxx htr
    rw [hx] at htr
    have ht : partialT (travellingWave f c) ξ 0 = -c * deriv f ξ := by linarith
    dsimp [travellingWave] at h0
    simp only [sub_zero, mul_zero] at h0
    rw [ht, hx, hxxx] at h0
    exact h0
  · intro h x t
    obtain ⟨hx, _, hxxx⟩ := travellingWave_spatial_derivs hf c x t
    have htr := travellingWave_satisfies_transport hd1 c x t
    rw [hx] at htr
    have ht : partialT (travellingWave f c) x t = -c * deriv f (x - c * t) := by linarith
    dsimp [travellingWave]
    rw [ht, hx, hxxx]
    exact h (x - c * t)

/-- Travelling-wave reduction of the KdV equation (Eq. 10): `V(x, t) = f(x - c t)` solves
`V_t + 6 V V_x + V_{3x} = 0` iff `-c f'(ξ) + 6 f(ξ) f'(ξ) + f'''(ξ) = 0` for all `ξ`. -/
theorem travellingWave_isKdVSolution_iff {f : ℝ → ℝ} (hf : ContDiff ℝ 3 f) (c : ℝ) :
    IsKdVSolution (travellingWave f c) ↔
      ∀ ξ : ℝ, -c * deriv f ξ + 6 * f ξ * deriv f ξ + deriv (deriv (deriv f)) ξ = 0 := by
  rw [isKdVSolution_iff]
  have hreg := travellingWave_regularity hf c
  have hpde := travellingWave_thirdOrderPDE_iff hf c 1 (fun y ↦ 6 * y)
  simp only [one_mul] at hpde
  exact ⟨fun h ↦ hpde.mp h.2.2, fun h ↦ ⟨hreg.1, hreg.2, hpde.mpr h⟩⟩

/-- Differentiating the integrated KdV ODE `f'' + 3 f^2 - c f = 0` (Eq. 11) yields a KdV
travelling-wave soliton. -/
theorem isKdVSolution_travellingWave_of_secondOrderODE {f : ℝ → ℝ} (hf : ContDiff ℝ 3 f) (c : ℝ)
    (hode : ∀ ξ : ℝ, deriv (deriv f) ξ + 3 * f ξ ^ 2 - c * f ξ = 0) :
    IsKdVSolution (travellingWave f c) := by
  rw [travellingWave_isKdVSolution_iff hf c]
  intro ξ
  have hf1 : ContDiff ℝ 2 (deriv f) := ContDiff.deriv' (hf.of_le (by norm_num))
  have hf2 : ContDiff ℝ 1 (deriv (deriv f)) := ContDiff.deriv' (hf1.of_le (by norm_num))
  have hd : HasDerivAt (fun y ↦ deriv (deriv f) y + 3 * f y ^ 2 - c * f y)
      (deriv (deriv (deriv f)) ξ + 6 * f ξ * deriv f ξ - c * deriv f ξ) ξ := by
    have h1 := (hf2.differentiable (by norm_num)).differentiableAt (x := ξ) |>.hasDerivAt
    have h2 := (hf.differentiable (by norm_num)).differentiableAt (x := ξ) |>.hasDerivAt
    convert (h1.fun_add ((h2.fun_pow 2).const_mul 3)).fun_sub (h2.const_mul c) using 1
    ring
  have hzero : deriv (fun y ↦ deriv (deriv f) y + 3 * f y ^ 2 - c * f y) ξ = 0 := by
    have hfun : (fun y ↦ deriv (deriv f) y + 3 * f y ^ 2 - c * f y) = fun _ ↦ 0 := funext hode
    simp [hfun]
  rw [hd.deriv] at hzero
  linarith

/-- Travelling-wave reduction of the mKdV equation (Eq. 2): `φ(x, t) = f(x - c t)` solves
`φ_t + 6 φ^2 φ_x + φ_{3x} = 0` iff `-c f'(ξ) + 6 f(ξ)^2 f'(ξ) + f'''(ξ) = 0`. -/
theorem travellingWave_isMKdVSolution_iff {f : ℝ → ℝ} (hf : ContDiff ℝ 3 f) (c : ℝ) :
    IsMKdVSolution (travellingWave f c) ↔
      ∀ ξ : ℝ, -c * deriv f ξ + 6 * f ξ ^ 2 * deriv f ξ + deriv (deriv (deriv f)) ξ = 0 := by
  rw [isMKdVSolution_iff]
  have hreg := travellingWave_regularity hf c
  have hpde := travellingWave_thirdOrderPDE_iff hf c 1 (fun y ↦ 6 * y ^ 2)
  simp only [one_mul] at hpde
  exact ⟨fun h ↦ hpde.mp h.2.2, fun h ↦ ⟨hreg.1, hreg.2, hpde.mpr h⟩⟩

/-- Differentiating the integrated mKdV ODE `f'' + 2 f^3 - c f = 0` yields an mKdV travelling-wave
soliton. -/
theorem isMKdVSolution_travellingWave_of_secondOrderODE {f : ℝ → ℝ} (hf : ContDiff ℝ 3 f) (c : ℝ)
    (hode : ∀ ξ : ℝ, deriv (deriv f) ξ + 2 * f ξ ^ 3 - c * f ξ = 0) :
    IsMKdVSolution (travellingWave f c) := by
  rw [travellingWave_isMKdVSolution_iff hf c]
  intro ξ
  have hf1 : ContDiff ℝ 2 (deriv f) := ContDiff.deriv' (hf.of_le (by norm_num))
  have hf2 : ContDiff ℝ 1 (deriv (deriv f)) := ContDiff.deriv' (hf1.of_le (by norm_num))
  have hd : HasDerivAt (fun y ↦ deriv (deriv f) y + 2 * f y ^ 3 - c * f y)
      (deriv (deriv (deriv f)) ξ + 6 * f ξ ^ 2 * deriv f ξ - c * deriv f ξ) ξ := by
    have h1 := (hf2.differentiable (by norm_num)).differentiableAt (x := ξ) |>.hasDerivAt
    have h2 := (hf.differentiable (by norm_num)).differentiableAt (x := ξ) |>.hasDerivAt
    convert (h1.fun_add ((h2.fun_pow 3).const_mul 2)).fun_sub (h2.const_mul c) using 1
    ring
  have hzero : deriv (fun y ↦ deriv (deriv f) y + 2 * f y ^ 3 - c * f y) ξ = 0 := by
    have hfun : (fun y ↦ deriv (deriv f) y + 2 * f y ^ 3 - c * f y) = fun _ ↦ 0 := funext hode
    simp [hfun]
  rw [hd.deriv] at hzero
  linarith

/-- Travelling-wave reduction of the sine-Gordon equation (Eq. 17): for `|c| < 1` and
`γ = (1 - c^2)^(-1/2)`, `U(x, t) = G(x - c t)` solves `U_{xx} - U_{tt} = sin U` iff
`G''(ξ) = γ^2 sin G(ξ)`. -/
theorem travellingWave_isSineGordonSolution_iff {G : ℝ → ℝ} (hG : ContDiff ℝ 2 G) {c : ℝ}
    (hc : |c| < 1) :
    let γ := (1 - c ^ 2) ^ (-(1 / 2 : ℝ))
    IsSineGordonSolution (travellingWave G c) ↔
      ∀ ξ : ℝ, deriv (deriv G) ξ = γ ^ 2 * Real.sin (G ξ) := by
  intro γ
  have hpos : 0 < 1 - c ^ 2 := by nlinarith [abs_lt.mp hc]
  have hγ_sq : γ ^ 2 = (1 - c ^ 2)⁻¹ := by
    dsimp [γ]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hpos.le]
    norm_num
    exact Real.rpow_neg_one (1 - c ^ 2)
  have hG1 : ContDiff ℝ 1 (deriv G) := ContDiff.deriv' (hG.of_le (by norm_num))
  have ht2 : ∀ x t, partialT2 (travellingWave G c) x t = c ^ 2 * deriv (deriv G) (x - c * t) := by
    intro x t
    have ht1 : ∀ s, partialT (travellingWave G c) x s = -c * deriv G (x - c * s) := by
      intro s
      have hlin : HasDerivAt (fun r ↦ x - c * r) (-c) s := by
        simpa using ((hasDerivAt_id s).const_mul c).const_sub x
      have hd : HasDerivAt (fun r ↦ G (x - c * r)) (deriv G (x - c * s) * (-c)) s :=
        ((hG.differentiable (by norm_num)).differentiableAt.hasDerivAt).comp s hlin
      simpa [partialT, travellingWave, mul_comm] using hd.deriv
    have hfun : (fun s ↦ partialT (travellingWave G c) x s) = fun s ↦ -c * deriv G (x - c * s) :=
      funext ht1
    rw [partialT2, hfun]
    have hlin : HasDerivAt (fun r ↦ x - c * r) (-c) t := by
      simpa using ((hasDerivAt_id t).const_mul c).const_sub x
    have hd : HasDerivAt (fun r ↦ deriv G (x - c * r)) (deriv (deriv G) (x - c * t) * (-c)) t :=
      ((hG1.differentiable (by norm_num)).differentiableAt.hasDerivAt).comp t hlin
    have hd_mul : HasDerivAt (fun r ↦ -c * deriv G (x - c * r))
        (-c * (deriv (deriv G) (x - c * t) * (-c))) t := hd.const_mul (-c)
    rw [hd_mul.deriv]
    ring
  have hx2 : ∀ x t, partialX2 (travellingWave G c) x t = deriv (deriv G) (x - c * t) := by
    intro x t
    have hx1 : ∀ y, partialX (travellingWave G c) y t = deriv G (y - c * t) := by
      intro y
      have hd : HasDerivAt (fun z ↦ G (z - c * t)) (deriv G (y - c * t) * 1) y :=
        ((hG.differentiable (by norm_num)).differentiableAt.hasDerivAt).comp y
          ((hasDerivAt_id y).sub_const (c * t))
      simpa [partialX, travellingWave] using hd.deriv
    have hfun : (fun y ↦ partialX (travellingWave G c) y t) = fun y ↦ deriv G (y - c * t) :=
      funext hx1
    rw [partialX2, hfun]
    have hd : HasDerivAt (fun z ↦ deriv G (z - c * t)) (deriv (deriv G) (x - c * t) * 1) x :=
      ((hG1.differentiable (by norm_num)).differentiableAt.hasDerivAt).comp x
        ((hasDerivAt_id x).sub_const (c * t))
    simpa using hd.deriv
  have hx_cd : ∀ t : ℝ, ContDiff ℝ 2 (fun y ↦ travellingWave G c y t) := fun t ↦
    hG.comp (contDiff_id.sub contDiff_const)
  have ht_cd : ∀ x : ℝ, ContDiff ℝ 2 (fun s ↦ travellingWave G c x s) := fun x ↦
    hG.comp (contDiff_const.sub (contDiff_const.mul contDiff_id))
  rw [isSineGordonSolution_iff]
  constructor
  · intro h ξ
    have h0 := h.2.2 ξ 0
    rw [hx2, ht2] at h0
    simp only [sub_zero, mul_zero, travellingWave] at h0
    rw [hγ_sq]
    have hne : 1 - c ^ 2 ≠ 0 := hpos.ne'
    calc
      deriv (deriv G) ξ = (1 - c ^ 2)⁻¹ * ((1 - c ^ 2) * deriv (deriv G) ξ) := by
        field_simp [hne]
      _ = (1 - c ^ 2)⁻¹ * Real.sin (G ξ) := by
        congr 1
        linarith
  · intro h
    refine ⟨hx_cd, ht_cd, fun x t ↦ ?_⟩
    rw [hx2, ht2]
    dsimp [travellingWave]
    rw [h (x - c * t), hγ_sq]
    have hne : 1 - c ^ 2 ≠ 0 := hpos.ne'
    field_simp [hne]

/-- Travelling-wave reduction of the generalized mKdV equation (Eq. 20):
`φ(x, t) = f_g(x - c t)` solves `φ_t + α φ^2 φ_x + β φ_{3x} = 0` iff
`-c f_g'(ξ) + α f_g(ξ)^2 f_g'(ξ) + β f_g'''(ξ) = 0`. -/
theorem travellingWave_isGenMKdVSolution_iff {f : ℝ → ℝ} (hf : ContDiff ℝ 3 f) (α β c : ℝ) :
    IsGenMKdVSolution α β (travellingWave f c) ↔
      ∀ ξ : ℝ, -c * deriv f ξ + α * f ξ ^ 2 * deriv f ξ + β * deriv (deriv (deriv f)) ξ = 0 := by
  rw [isGenMKdVSolution_iff]
  have hreg := travellingWave_regularity hf c
  have hpde := travellingWave_thirdOrderPDE_iff hf c β (fun y ↦ α * y ^ 2)
  exact ⟨fun h ↦ hpde.mp h.2.2, fun h ↦ ⟨hreg.1, hreg.2, hpde.mpr h⟩⟩

/-- Differentiating the Duffing ODE `f'' - a f + b f^3 = 0` with `a = c / β` and `b = α / (3β)`
(Eqs. 21–22) gives a travelling-wave solution of the generalized mKdV equation (Eq. 9). -/
theorem isGenMKdVSolution_travellingWave_of_duffingODE {f : ℝ → ℝ} (hf : ContDiff ℝ 3 f)
    {α β c : ℝ} (hβ : β ≠ 0)
    (hode : ∀ ξ : ℝ, deriv (deriv f) ξ - (c / β) * f ξ + (α / (3 * β)) * f ξ ^ 3 = 0) :
    IsGenMKdVSolution α β (travellingWave f c) := by
  rw [travellingWave_isGenMKdVSolution_iff hf α β c]
  intro ξ
  have hf1 : ContDiff ℝ 2 (deriv f) := ContDiff.deriv' (hf.of_le (by norm_num))
  have hf2 : ContDiff ℝ 1 (deriv (deriv f)) := ContDiff.deriv' (hf1.of_le (by norm_num))
  have hd : HasDerivAt
      (fun y ↦ deriv (deriv f) y - (c / β) * f y + (α / (3 * β)) * f y ^ 3)
      (deriv (deriv (deriv f)) ξ - (c / β) * deriv f ξ +
        (α / (3 * β)) * (3 * f ξ ^ 2 * deriv f ξ)) ξ := by
    have h1 := (hf2.differentiable (by norm_num)).differentiableAt (x := ξ) |>.hasDerivAt
    have h2 := (hf.differentiable (by norm_num)).differentiableAt (x := ξ) |>.hasDerivAt
    convert (h1.fun_sub (h2.const_mul (c / β))).fun_add
      ((h2.fun_pow 3).const_mul (α / (3 * β))) using 1
  have hzero :
      deriv (fun y ↦ deriv (deriv f) y - (c / β) * f y + (α / (3 * β)) * f y ^ 3) ξ = 0 := by
    have hfun : (fun y ↦ deriv (deriv f) y - (c / β) * f y + (α / (3 * β)) * f y ^ 3) =
        fun _ ↦ 0 := funext hode
    simp [hfun]
  rw [hd.deriv] at hzero
  have hmul : β * (deriv (deriv (deriv f)) ξ - (c / β) * deriv f ξ +
      (α / (3 * β)) * (3 * f ξ ^ 2 * deriv f ξ)) = 0 := by
    rw [hzero, mul_zero]
  have hsimp : β * (deriv (deriv (deriv f)) ξ - (c / β) * deriv f ξ +
      (α / (3 * β)) * (3 * f ξ ^ 2 * deriv f ξ)) =
      -c * deriv f ξ + α * f ξ ^ 2 * deriv f ξ + β * deriv (deriv (deriv f)) ξ := by
    field_simp [hβ]
    ring
  linarith

/-! ### Phase-modulated travelling-wave reduction of NLS (Eqs. 31–32) -/

/-- Phase-modulated travelling-wave ansatz `u(x, t) = exp(i (c x / 2 + η t)) ν(x - c t)`
for real envelopes `ν : ℝ → ℝ` (Eq. 31). -/
noncomputable def nlsModulatedTravellingWave (c η : ℝ) (ν : ℝ → ℝ) (x t : ℝ) : ℂ :=
  Complex.exp (Complex.I * (((c * x / 2 + η * t : ℝ) : ℂ))) * (ν (x - c * t) : ℂ)

/-- Function-level definitional equation for `nlsModulatedTravellingWave`. -/
theorem nlsModulatedTravellingWave_def (c η : ℝ) (ν : ℝ → ℝ) :
    nlsModulatedTravellingWave c η ν = fun x t ↦
      Complex.exp (Complex.I * (((c * x / 2 + η * t : ℝ) : ℂ))) * (ν (x - c * t) : ℂ) := by
  rfl

/-- Pointwise definitional equation for `nlsModulatedTravellingWave`. -/
theorem nlsModulatedTravellingWave_apply (c η : ℝ) (ν : ℝ → ℝ) (x t : ℝ) :
    nlsModulatedTravellingWave c η ν x t =
      Complex.exp (Complex.I * (((c * x / 2 + η * t : ℝ) : ℂ))) * (ν (x - c * t) : ℂ) := by
  rfl

/-- Phase-modulated travelling-wave ansatz `u(x, t) = exp(i (c x / 2 + η t)) ν(x - c t)`
for complex envelopes `ν : ℝ → ℂ` (Eq. 31). -/
noncomputable def nlsModulatedTravellingWaveC (c η : ℝ) (ν : ℝ → ℂ) (x t : ℝ) : ℂ :=
  Complex.exp (Complex.I * (((c * x / 2 + η * t : ℝ) : ℂ))) * ν (x - c * t)

/-- Function-level definitional equation for `nlsModulatedTravellingWaveC`. -/
theorem nlsModulatedTravellingWaveC_def (c η : ℝ) (ν : ℝ → ℂ) :
    nlsModulatedTravellingWaveC c η ν = fun x t ↦
      Complex.exp (Complex.I * (((c * x / 2 + η * t : ℝ) : ℂ))) * ν (x - c * t) := by
  rfl

/-- Pointwise definitional equation for `nlsModulatedTravellingWaveC`. -/
theorem nlsModulatedTravellingWaveC_apply (c η : ℝ) (ν : ℝ → ℂ) (x t : ℝ) :
    nlsModulatedTravellingWaveC c η ν x t =
      Complex.exp (Complex.I * (((c * x / 2 + η * t : ℝ) : ℂ))) * ν (x - c * t) := by
  rfl

/-- Exact reduction of the cubic NLS equation (Eq. 6) for complex envelopes
`u(x, t) = exp(i (c x / 2 + η t)) ν(x - c t)` to `ν'' - (η + c^2 / 4) ν + λ |ν|^2 ν = 0`. -/
theorem isNLSSolution_modulatedTravellingWaveC_iff {ν : ℝ → ℂ} (hν : ContDiff ℝ 2 ν)
    (lam c η : ℝ) :
    IsNLSSolution lam (nlsModulatedTravellingWaveC c η ν) ↔
      ∀ ξ : ℝ,
        deriv (deriv ν) ξ - ((η + c ^ 2 / 4 : ℝ) : ℂ) * ν ξ +
          (lam : ℂ) * ((‖ν ξ‖ ^ 2 : ℝ) : ℂ) * ν ξ = 0 := by
  have hν0 : Differentiable ℝ ν := hν.differentiable (by norm_num)
  have hν1 : ContDiff ℝ 1 (deriv ν) := ContDiff.deriv' (hν.of_le (by norm_num))
  have hν1d : Differentiable ℝ (deriv ν) := hν1.differentiable (by norm_num)
  set θ : ℝ → ℝ → ℝ := fun y s ↦ c * y / 2 + η * s
  set E : ℝ → ℝ → ℂ := fun y s ↦ Complex.exp (Complex.I * ((θ y s : ℝ) : ℂ))
  have hEt : ∀ x t : ℝ, HasDerivAt (fun s ↦ E x s) (E x t * (Complex.I * (η : ℂ))) t := by
    intro x t
    have h1 : HasDerivAt (fun s : ℝ ↦ (θ x s : ℂ)) (η : ℂ) t := by
      have hr : HasDerivAt (fun s : ℝ ↦ θ x s) η t := by
        simpa [θ] using ((hasDerivAt_id t).const_mul η).const_add (c * x / 2)
      simpa using hr.ofReal_comp
    have h2 : HasDerivAt (fun s : ℝ ↦ Complex.I * (θ x s : ℂ)) (Complex.I * (η : ℂ)) t :=
      h1.const_mul Complex.I
    simpa [E] using h2.cexp
  have hνt : ∀ x t : ℝ, HasDerivAt (fun s ↦ ν (x - c * s)) ((-c : ℂ) * deriv ν (x - c * t)) t := by
    intro x t
    have hlin : HasDerivAt (fun s ↦ x - c * s) (-c) t := by
      simpa using ((hasDerivAt_id t).const_mul c).const_sub x
    have hc : HasDerivAt (fun s ↦ ν (x - c * s)) (-c • deriv ν (x - c * t)) t :=
      (hν0.differentiableAt.hasDerivAt).scomp t hlin
    simpa [Complex.real_smul] using hc
  have ht_diff : ∀ x t : ℝ, DifferentiableAt ℝ (fun s ↦ nlsModulatedTravellingWaveC c η ν x s) t :=
    fun x t ↦ ((hEt x t).fun_mul (hνt x t)).differentiableAt
  have hx_cd : ∀ t : ℝ, ContDiff ℝ 2 (fun y ↦ nlsModulatedTravellingWaveC c η ν y t) := by
    intro t
    have hθx : ContDiff ℝ 2 (fun y : ℝ ↦ θ y t) :=
      ((contDiff_const.mul contDiff_id).div_const 2).add contDiff_const
    have hEx : ContDiff ℝ 2 (fun y ↦ E y t) :=
      (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hθx)).cexp
    exact hEx.mul (hν.comp (contDiff_id.sub contDiff_const))
  have hid : ∀ x t : ℝ,
      Complex.I * cpartialT (nlsModulatedTravellingWaveC c η ν) x t +
        cpartialX2 (nlsModulatedTravellingWaveC c η ν) x t +
        (lam : ℂ) * ((‖nlsModulatedTravellingWaveC c η ν x t‖ ^ 2 : ℝ) : ℂ) *
          nlsModulatedTravellingWaveC c η ν x t =
      E x t * (deriv (deriv ν) (x - c * t) - ((η + c ^ 2 / 4 : ℝ) : ℂ) * ν (x - c * t) +
        (lam : ℂ) * ((‖ν (x - c * t)‖ ^ 2 : ℝ) : ℂ) * ν (x - c * t)) := by
    intro x t
    have hut : cpartialT (nlsModulatedTravellingWaveC c η ν) x t =
        E x t * (Complex.I * (η : ℂ) * ν (x - c * t) + (-c : ℂ) * deriv ν (x - c * t)) := by
      have hprod : HasDerivAt (fun s ↦ E x s * ν (x - c * s))
          (E x t * (Complex.I * (η : ℂ)) * ν (x - c * t) +
            E x t * ((-c : ℂ) * deriv ν (x - c * t))) t := (hEt x t).fun_mul (hνt x t)
      have hfun : (fun s ↦ nlsModulatedTravellingWaveC c η ν x s) =
          fun s ↦ E x s * ν (x - c * s) := rfl
      rw [cpartialT, hfun, hprod.deriv]
      ring
    have hEx : ∀ y, HasDerivAt (fun z ↦ E z t) (E y t * (Complex.I * ((c / 2 : ℝ) : ℂ))) y := by
      intro y
      have hr : HasDerivAt (fun z : ℝ ↦ θ z t) (c / 2) y := by
        have h0 : HasDerivAt (fun z : ℝ ↦ c * z / 2) (c * 1 / 2) y :=
          ((hasDerivAt_id y).const_mul c).div_const 2
        simpa [θ] using h0.add_const (η * t)
      have h1 : HasDerivAt (fun z : ℝ ↦ Complex.I * (θ z t : ℂ))
          (Complex.I * ((c / 2 : ℝ) : ℂ)) y := (hr.ofReal_comp).const_mul Complex.I
      simpa [E] using h1.cexp
    have hνx : ∀ y, HasDerivAt (fun z ↦ ν (z - c * t)) (deriv ν (y - c * t)) y := by
      intro y
      have hc : HasDerivAt (fun z : ℝ ↦ ν (z - c * t)) ((1 : ℝ) • deriv ν (y - c * t)) y :=
        (hν0.differentiableAt.hasDerivAt).scomp y ((hasDerivAt_id y).sub_const (c * t))
      simpa using hc
    have hux_fn : (fun y ↦ cpartialX (nlsModulatedTravellingWaveC c η ν) y t) =
        fun y ↦ E y t * (Complex.I * ((c / 2 : ℝ) : ℂ) * ν (y - c * t) + deriv ν (y - c * t)) := by
      ext y
      have hprod : HasDerivAt (fun z ↦ E z t * ν (z - c * t))
          (E y t * (Complex.I * ((c / 2 : ℝ) : ℂ)) * ν (y - c * t) +
            E y t * deriv ν (y - c * t)) y := (hEx y).fun_mul (hνx y)
      have hfun : (fun z ↦ nlsModulatedTravellingWaveC c η ν z t) =
          fun z ↦ E z t * ν (z - c * t) := rfl
      rw [cpartialX, hfun, hprod.deriv]
      ring
    have hνxx : HasDerivAt (fun z ↦ deriv ν (z - c * t)) (deriv (deriv ν) (x - c * t)) x := by
      have hc : HasDerivAt (fun z : ℝ ↦ deriv ν (z - c * t))
          ((1 : ℝ) • deriv (deriv ν) (x - c * t)) x :=
        (hν1d.differentiableAt.hasDerivAt).scomp x ((hasDerivAt_id x).sub_const (c * t))
      simpa using hc
    have huxx : cpartialX2 (nlsModulatedTravellingWaveC c η ν) x t =
        E x t * (Complex.I * ((c / 2 : ℝ) : ℂ)) *
          (Complex.I * ((c / 2 : ℝ) : ℂ) * ν (x - c * t) + deriv ν (x - c * t)) +
        E x t * (Complex.I * ((c / 2 : ℝ) : ℂ) * deriv ν (x - c * t) +
          deriv (deriv ν) (x - c * t)) := by
      rw [cpartialX2, hux_fn]
      have hd_right : HasDerivAt
          (fun y ↦ Complex.I * ((c / 2 : ℝ) : ℂ) * ν (y - c * t) + deriv ν (y - c * t))
          (Complex.I * ((c / 2 : ℝ) : ℂ) * deriv ν (x - c * t) +
            deriv (deriv ν) (x - c * t)) x :=
        ((hνx x).const_mul _).fun_add hνxx
      exact ((hEx x).fun_mul hd_right).deriv
    have hnorm : (‖nlsModulatedTravellingWaveC c η ν x t‖ ^ 2 : ℝ) = ‖ν (x - c * t)‖ ^ 2 := by
      dsimp [nlsModulatedTravellingWaveC, E, θ]
      rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul]
    rw [hut, huxx, hnorm]
    have hrew : Complex.I * (E x t * (Complex.I * (η : ℂ) * ν (x - c * t) +
          (-c : ℂ) * deriv ν (x - c * t))) +
        (E x t * (Complex.I * ((c / 2 : ℝ) : ℂ)) *
            (Complex.I * ((c / 2 : ℝ) : ℂ) * ν (x - c * t) + deriv ν (x - c * t)) +
          E x t * (Complex.I * ((c / 2 : ℝ) : ℂ) * deriv ν (x - c * t) +
            deriv (deriv ν) (x - c * t))) +
        (lam : ℂ) * ((‖ν (x - c * t)‖ ^ 2 : ℝ) : ℂ) *
          nlsModulatedTravellingWaveC c η ν x t =
        E x t * (Complex.I ^ 2 * ((η : ℂ) + (c : ℂ) ^ 2 / 4) * ν (x - c * t) +
          deriv (deriv ν) (x - c * t) +
          (lam : ℂ) * ((‖ν (x - c * t)‖ ^ 2 : ℝ) : ℂ) * ν (x - c * t)) := by
      dsimp [nlsModulatedTravellingWaveC, E, θ]
      push_cast
      ring
    rw [hrew, Complex.I_sq]
    push_cast
    ring
  rw [isNLSSolution_iff]
  constructor
  · intro h ξ
    have h0 := h.2.2 ξ 0
    rw [hid ξ 0] at h0
    simp only [mul_zero, sub_zero] at h0
    exact (mul_eq_zero.mp h0).resolve_left (Complex.exp_ne_zero _)
  · intro h
    refine ⟨ht_diff, hx_cd, fun x t ↦ ?_⟩
    rw [hid x t, h (x - c * t), mul_zero]

/-- Reduction of the cubic NLS equation (Eq. 6) to the Duffing equation
`ν''(ξ) - (η + c^2 / 4) ν(ξ) + λ ν(ξ)^3 = 0` (Eq. 32) under the modulated travelling-wave
ansatz (Eq. 31) for real envelopes `ν : ℝ → ℝ`. -/
theorem isNLSSolution_modulatedTravellingWave_of_duffingODE {ν : ℝ → ℝ} (hν : ContDiff ℝ 2 ν)
    (lam c η : ℝ)
    (hode : ∀ ξ : ℝ, deriv (deriv ν) ξ - (η + c ^ 2 / 4) * ν ξ + lam * ν ξ ^ 3 = 0) :
    IsNLSSolution lam (nlsModulatedTravellingWave c η ν) := by
  let νC : ℝ → ℂ := fun ξ ↦ (ν ξ : ℂ)
  have hν0 : Differentiable ℝ ν := hν.differentiable (by norm_num)
  have hν1 : ContDiff ℝ 1 (deriv ν) := ContDiff.deriv' (hν.of_le (by norm_num))
  have hν1d : Differentiable ℝ (deriv ν) := hν1.differentiable (by norm_num)
  have hνC : ContDiff ℝ 2 νC := Complex.ofRealCLM.contDiff.comp hν
  have hd1 : ∀ ξ, deriv νC ξ = ((deriv ν ξ : ℝ) : ℂ) := fun ξ ↦
    ((hν0.differentiableAt (x := ξ)).hasDerivAt.ofReal_comp).deriv
  have hd2 : ∀ ξ, deriv (deriv νC) ξ = ((deriv (deriv ν) ξ : ℝ) : ℂ) := by
    intro ξ
    rw [show deriv νC = fun y ↦ ((deriv ν y : ℝ) : ℂ) from funext hd1]
    exact ((hν1d.differentiableAt (x := ξ)).hasDerivAt.ofReal_comp).deriv
  change IsNLSSolution lam (nlsModulatedTravellingWaveC c η νC)
  rw [isNLSSolution_modulatedTravellingWaveC_iff hνC lam c η]
  intro ξ
  rw [hd2 ξ]
  have hnorm : (‖νC ξ‖ ^ 2 : ℝ) = ν ξ ^ 2 := by
    simp [νC, Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm]
  have h0 : (((deriv (deriv ν) ξ - (η + c ^ 2 / 4) * ν ξ + lam * ν ξ ^ 3 : ℝ) : ℂ)) = 0 := by
    rw [hode ξ, Complex.ofReal_zero]
  dsimp [νC]
  push_cast at h0 ⊢
  rw [← h0]
  ring

end Papers.arxiv_2508_18994
