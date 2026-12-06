module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Silke Glas, Benjamin Unger, "Leveraging
   time and parameters for nonlinear model reduction methods", arXiv:2501.03853,
   https://arxiv.org/abs/2501.03853v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.RelativeL2Error
public import PaperLib.NumericalAnalysis.ModelReduction.WeightedProj
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Setting, Petrov–Galerkin Projections, and Time–Parameter Extension

Core definitions and foundational lemmas for `arXiv:2501.03853v1` (*Leveraging time and
parameters for nonlinear model reduction methods* by Silke Glas and Benjamin Unger):

1. Parametric initial value problems (`ParametricIVP`), solution predicates (`IsSolutionOn`), and
   error-free reduced-order surrogates (`IsErrorFreeSurrogate`).
2. Linear Petrov–Galerkin projections over `Matrix.IsBiorthogonalPair`, nonlinear point-projection
   property (`HasPointProjection`), and nonlinear Petrov–Galerkin reduced vector fields.
3. Time-and-parameter coordinate packing (`packTP`, `packExt`) and the autonomous extended IVP
   (`extendedVectorField`, `extendedIVP`), equivalence of original and extended solutions
   (`extendedIVP_isSolutionOn_iff`), and the canonical linear encoder matrix `extCanonicalMatrix`.

## Main declarations

* `Papers.arxiv_2501_03853.l2NormSq`, `Papers.arxiv_2501_03853.ParametricIVP`,
  `Papers.arxiv_2501_03853.ParametricIVP.IsSolutionOn`,
  `Papers.arxiv_2501_03853.IsErrorFreeSurrogate`,
  `Papers.arxiv_2501_03853.HasPointProjection`,
  `Papers.arxiv_2501_03853.petrovGalerkinLinearROM`,
  `Papers.arxiv_2501_03853.petrovGalerkinNonlinearROM`.
* `Papers.arxiv_2501_03853.packTP`, `Papers.arxiv_2501_03853.tpTime`,
  `Papers.arxiv_2501_03853.tpParam`, `Papers.arxiv_2501_03853.packExt`,
  `Papers.arxiv_2501_03853.extTime`, `Papers.arxiv_2501_03853.extState`,
  `Papers.arxiv_2501_03853.extParam`, `Papers.arxiv_2501_03853.extendedVectorField`,
  `Papers.arxiv_2501_03853.extendedIVP`,
  `Papers.arxiv_2501_03853.extendedIVP_isSolutionOn_iff`,
  `Papers.arxiv_2501_03853.extCanonicalMatrix`,
  `Papers.arxiv_2501_03853.extCanonicalMatrix_transpose_mulVec_packExt`.

## Source correspondence

* `GlaU25.tex` (`arXiv:2501.03853v1`):
  * Section 2, Eq. (1) (`GlaU25.tex:101-107`): `ParametricIVP`, `ParametricIVP.IsSolutionOn`.
  * Section 2, Eq. (2) (`GlaU25.tex:109-119`): `IsErrorFreeSurrogate`, `petrovGalerkinLinearROM`,
    `petrovGalerkinNonlinearROM`.
  * Section 2, Eq. (3) (`GlaU25.tex:128-131`): `HasPointProjection`.
  * Section 3, Eq. (4) (`GlaU25.tex:144-163`): `packExt`, `extendedVectorField`, `extendedIVP`,
    `extendedIVP_isSolutionOn_iff`, `extCanonicalMatrix`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2501_03853

open scoped Matrix

/-! ### Squared Euclidean Norm Helper -/

section NormHelpers

/-- Squared Euclidean $\ell^2$-norm `∑ i, (v i) ^ 2` on `Fin m → ℝ`. -/
def l2NormSq {m : ℕ} (v : Fin m → ℝ) : ℝ :=
  ∑ i : Fin m, v i ^ 2

/-- Definitional expansion of `l2NormSq`. -/
theorem l2NormSq_def {m : ℕ} (v : Fin m → ℝ) :
    l2NormSq v = ∑ i : Fin m, v i ^ 2 := by rfl

/-- Bridge between `l2NormSq` and `NumericalAnalysis.l2GridNorm`. -/
@[grind =]
theorem l2NormSq_eq_l2GridNorm_sq {m : ℕ} (v : Fin m → ℝ) :
    l2NormSq v = NumericalAnalysis.l2GridNorm v ^ 2 :=
  (NumericalAnalysis.l2GridNorm_sq v).symm

/-- Bridge between `l2NormSq` and the squared norm on `EuclideanSpace ℝ (Fin m)`. -/
theorem l2NormSq_eq_euclideanSpace_norm_sq {m : ℕ} (v : Fin m → ℝ) :
    l2NormSq v = ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin m))‖ ^ 2 := by
  rw [l2NormSq_eq_l2GridNorm_sq, NumericalAnalysis.l2GridNorm_eq_norm_euclideanSpace]

/-- Nonnegativity of `l2NormSq`. -/
theorem l2NormSq_nonneg {m : ℕ} (v : Fin m → ℝ) : 0 ≤ l2NormSq v :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- `l2NormSq v = 0` if and only if `v = 0`. -/
@[simp, grind =]
theorem l2NormSq_eq_zero_iff {m : ℕ} {v : Fin m → ℝ} : l2NormSq v = 0 ↔ v = 0 := by
  rw [l2NormSq_eq_l2GridNorm_sq, sq_eq_zero_iff, NumericalAnalysis.l2GridNorm_eq_zero_iff]

@[simp, grind =]
theorem l2NormSq_zero {m : ℕ} : l2NormSq (0 : Fin m → ℝ) = 0 := by
  simp

end NormHelpers

/-! ### Parametric Initial Value Problems and Reduced-Order Models -/

section IVPAndROM

/-- A parametric initial value problem `\dot{x}(t; μ) = f(t, x(t; μ); μ)`, `x(t0; μ) = x0(μ)`
with state dimension `n` and parameter dimension `p`. -/
@[ext]
structure ParametricIVP (n p : ℕ) where
  /-- Initial time `t0`. -/
  t0 : ℝ
  /-- Time- and parameter-dependent vector field `f(t, x; μ)`. -/
  f : ℝ → (Fin n → ℝ) → (Fin p → ℝ) → (Fin n → ℝ)
  /-- Parameter-dependent initial state `x0(μ)`. -/
  x0 : (Fin p → ℝ) → (Fin n → ℝ)

namespace ParametricIVP

/-- Predicate asserting that `x(t; μ)` solves the parametric IVP on parameter set `P` and time
domain `I` (with `ivp.t0 ∈ I`). -/
@[expose]
def IsSolutionOn {n p : ℕ} (ivp : ParametricIVP n p) (P : Set (Fin p → ℝ)) (I : Set ℝ)
    (x : ℝ → (Fin p → ℝ) → (Fin n → ℝ)) : Prop :=
  ivp.t0 ∈ I ∧
    ∀ μ ∈ P, x ivp.t0 μ = ivp.x0 μ ∧
      ∀ t ∈ I, HasDerivWithinAt (fun s ↦ x s μ) (ivp.f t (x t μ) μ) I t

/-- Definitional expansion of `ParametricIVP.IsSolutionOn`. -/
theorem isSolutionOn_def {n p : ℕ} (ivp : ParametricIVP n p) (P : Set (Fin p → ℝ)) (I : Set ℝ)
    (x : ℝ → (Fin p → ℝ) → (Fin n → ℝ)) :
    ivp.IsSolutionOn P I x ↔
      ivp.t0 ∈ I ∧
        ∀ μ ∈ P, x ivp.t0 μ = ivp.x0 μ ∧
          ∀ t ∈ I, HasDerivWithinAt (fun s ↦ x s μ) (ivp.f t (x t μ) μ) I t :=
  Iff.rfl

/-- Characterization of `ParametricIVP.IsSolutionOn`. -/
@[grind =]
theorem isSolutionOn_iff {n p : ℕ} (ivp : ParametricIVP n p) (P : Set (Fin p → ℝ)) (I : Set ℝ)
    (x : ℝ → (Fin p → ℝ) → (Fin n → ℝ)) :
    ivp.IsSolutionOn P I x ↔
      ivp.t0 ∈ I ∧
        ∀ μ ∈ P, x ivp.t0 μ = ivp.x0 μ ∧
          ∀ t ∈ I, HasDerivWithinAt (fun s ↦ x s μ) (ivp.f t (x t μ) μ) I t :=
  Iff.rfl

end ParametricIVP

/-- Predicate asserting that a reduced-order model `rom` of dimension `r` together with a decoder
`φ : ℝ^r → ℝ^n` yields an error-free surrogate for `x` on `(P, I)`. -/
@[expose]
def IsErrorFreeSurrogate {n r p : ℕ} (ivp : ParametricIVP n p) (rom : ParametricIVP r p)
    (φ : (Fin r → ℝ) → (Fin n → ℝ)) (P : Set (Fin p → ℝ)) (I : Set ℝ)
    (x : ℝ → (Fin p → ℝ) → (Fin n → ℝ)) : Prop :=
  rom.t0 = ivp.t0 ∧
    ∃ xHat : ℝ → (Fin p → ℝ) → (Fin r → ℝ),
      rom.IsSolutionOn P I xHat ∧ ∀ μ ∈ P, ∀ t ∈ I, φ (xHat t μ) = x t μ

/-- Definitional expansion of `IsErrorFreeSurrogate`. -/
theorem isErrorFreeSurrogate_def {n r p : ℕ} (ivp : ParametricIVP n p) (rom : ParametricIVP r p)
    (φ : (Fin r → ℝ) → (Fin n → ℝ)) (P : Set (Fin p → ℝ)) (I : Set ℝ)
    (x : ℝ → (Fin p → ℝ) → (Fin n → ℝ)) :
    IsErrorFreeSurrogate ivp rom φ P I x ↔
      rom.t0 = ivp.t0 ∧
        ∃ xHat : ℝ → (Fin p → ℝ) → (Fin r → ℝ),
          rom.IsSolutionOn P I xHat ∧ ∀ μ ∈ P, ∀ t ∈ I, φ (xHat t μ) = x t μ :=
  Iff.rfl

/-- Characterization of `IsErrorFreeSurrogate`. -/
@[grind =]
theorem isErrorFreeSurrogate_iff {n r p : ℕ} (ivp : ParametricIVP n p) (rom : ParametricIVP r p)
    (φ : (Fin r → ℝ) → (Fin n → ℝ)) (P : Set (Fin p → ℝ)) (I : Set ℝ)
    (x : ℝ → (Fin p → ℝ) → (Fin n → ℝ)) :
    IsErrorFreeSurrogate ivp rom φ P I x ↔
      rom.t0 = ivp.t0 ∧
        ∃ xHat : ℝ → (Fin p → ℝ) → (Fin r → ℝ),
          rom.IsSolutionOn P I xHat ∧ ∀ μ ∈ P, ∀ t ∈ I, φ (xHat t μ) = x t μ :=
  Iff.rfl

/-- The point projection property `ρ ∘ φ = id` for an encoder `ρ : ℝ^n → ℝ^r` and decoder
`φ : ℝ^r → ℝ^n`. -/
@[expose]
def HasPointProjection {n r : ℕ} (ρ : (Fin n → ℝ) → (Fin r → ℝ))
    (φ : (Fin r → ℝ) → (Fin n → ℝ)) : Prop :=
  ∀ z : Fin r → ℝ, ρ (φ z) = z

/-- Definitional expansion of `HasPointProjection`. -/
theorem hasPointProjection_def {n r : ℕ} (ρ : (Fin n → ℝ) → (Fin r → ℝ))
    (φ : (Fin r → ℝ) → (Fin n → ℝ)) :
    HasPointProjection ρ φ ↔ ∀ z : Fin r → ℝ, ρ (φ z) = z :=
  Iff.rfl

/-- Characterization of `HasPointProjection` via function composition. -/
@[simp, grind =]
theorem hasPointProjection_iff {n r : ℕ} (ρ : (Fin n → ℝ) → (Fin r → ℝ))
    (φ : (Fin r → ℝ) → (Fin n → ℝ)) :
    HasPointProjection ρ φ ↔ ρ ∘ φ = id :=
  ⟨fun h ↦ funext h, fun h z ↦ congrFun h z⟩

/-- Linear Petrov–Galerkin reduced-order model induced by matrices
`V, W : Matrix (Fin n) (Fin r) ℝ`:
`\widehat{f}(t, \widehat{x}; μ) = Wᵀ f(t, V \widehat{x}; μ)` and `\widehat{x}_0(μ) = Wᵀ x_0(μ)`. -/
def petrovGalerkinLinearROM {n r p : ℕ} (ivp : ParametricIVP n p)
    (V W : Matrix (Fin n) (Fin r) ℝ) : ParametricIVP r p where
  t0 := ivp.t0
  f := fun t z μ ↦ Wᵀ *ᵥ ivp.f t (V *ᵥ z) μ
  x0 := fun μ ↦ Wᵀ *ᵥ ivp.x0 μ

/-- Definitional expansion of `petrovGalerkinLinearROM`. -/
theorem petrovGalerkinLinearROM_def {n r p : ℕ} (ivp : ParametricIVP n p)
    (V W : Matrix (Fin n) (Fin r) ℝ) :
    petrovGalerkinLinearROM ivp V W =
      ⟨ivp.t0, fun t z μ ↦ Wᵀ *ᵥ ivp.f t (V *ᵥ z) μ, fun μ ↦ Wᵀ *ᵥ ivp.x0 μ⟩ := by
  rfl

@[simp, grind =]
theorem petrovGalerkinLinearROM_t0 {n r p : ℕ} (ivp : ParametricIVP n p)
    (V W : Matrix (Fin n) (Fin r) ℝ) :
    (petrovGalerkinLinearROM ivp V W).t0 = ivp.t0 := by rfl

@[simp, grind =]
theorem petrovGalerkinLinearROM_f {n r p : ℕ} (ivp : ParametricIVP n p)
    (V W : Matrix (Fin n) (Fin r) ℝ) (t : ℝ) (z : Fin r → ℝ) (μ : Fin p → ℝ) :
    (petrovGalerkinLinearROM ivp V W).f t z μ = Wᵀ *ᵥ ivp.f t (V *ᵥ z) μ := by rfl

@[simp, grind =]
theorem petrovGalerkinLinearROM_x0 {n r p : ℕ} (ivp : ParametricIVP n p)
    (V W : Matrix (Fin n) (Fin r) ℝ) (μ : Fin p → ℝ) :
    (petrovGalerkinLinearROM ivp V W).x0 μ = Wᵀ *ᵥ ivp.x0 μ := by rfl

/-- If `x` solves `ivp` and stays in the column space of `V`, and `(V, W)` is a biorthogonal
pair (`Wᵀ * V = 1`), then `petrovGalerkinLinearROM ivp V W` yields an error-free surrogate. -/
theorem isErrorFreeSurrogate_petrovGalerkinLinearROM {n r p : ℕ} {ivp : ParametricIVP n p}
    {V W : Matrix (Fin n) (Fin r) ℝ} (hVW : Matrix.IsBiorthogonalPair V W)
    {P : Set (Fin p → ℝ)} {I : Set ℝ} {x : ℝ → (Fin p → ℝ) → (Fin n → ℝ)}
    (hx : ivp.IsSolutionOn P I x)
    (himg : ∀ μ ∈ P, ∀ t ∈ I, ∃ z : Fin r → ℝ, x t μ = V *ᵥ z) :
    IsErrorFreeSurrogate ivp (petrovGalerkinLinearROM ivp V W) (fun z ↦ V *ᵥ z) P I x := by
  have hWtV : Wᵀ * V = 1 := Matrix.isBiorthogonalPair_real_iff.mp hVW
  have hproj : ∀ μ ∈ P, ∀ t ∈ I, V *ᵥ (Wᵀ *ᵥ x t μ) = x t μ := by
    intro μ hμ t ht
    obtain ⟨z, hz⟩ := himg μ hμ t ht
    rw [hz, Matrix.mulVec_mulVec z Wᵀ V, hWtV, Matrix.one_mulVec]
  refine ⟨rfl, fun t μ ↦ Wᵀ *ᵥ x t μ, ⟨hx.1, fun μ hμ ↦ ⟨?_, fun t ht ↦ ?_⟩⟩, hproj⟩
  · dsimp only
    rw [petrovGalerkinLinearROM_t0, petrovGalerkinLinearROM_x0, (hx.2 μ hμ).1]
  · have hlin : HasDerivWithinAt (fun s ↦ Wᵀ.mulVecLin (x s μ))
        (Wᵀ.mulVecLin (ivp.f t (x t μ) μ)) I t :=
      (Wᵀ.mulVecLin.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt t
        ((hx.2 μ hμ).2 t ht))
    simpa only [Matrix.coe_mulVecLin, LinearMap.coe_toContinuousLinearMap',
      petrovGalerkinLinearROM_f, hproj μ hμ t ht] using hlin

/-- Nonlinear Petrov–Galerkin reduced-order model induced by encoder `ρ` and decoder `φ`:
`\widehat{f}(t, \widehat{x}; μ) = Dρ(φ(\widehat{x})) f(t, φ(\widehat{x}); μ)` and
`\widehat{x}_0(μ) = ρ(x_0(μ))`. -/
noncomputable def petrovGalerkinNonlinearROM {n r p : ℕ} (ivp : ParametricIVP n p)
    (ρ : (Fin n → ℝ) → (Fin r → ℝ)) (φ : (Fin r → ℝ) → (Fin n → ℝ)) : ParametricIVP r p where
  t0 := ivp.t0
  f := fun t z μ ↦ fderiv ℝ ρ (φ z) (ivp.f t (φ z) μ)
  x0 := fun μ ↦ ρ (ivp.x0 μ)

/-- Definitional expansion of `petrovGalerkinNonlinearROM`. -/
theorem petrovGalerkinNonlinearROM_def {n r p : ℕ} (ivp : ParametricIVP n p)
    (ρ : (Fin n → ℝ) → (Fin r → ℝ)) (φ : (Fin r → ℝ) → (Fin n → ℝ)) :
    petrovGalerkinNonlinearROM ivp ρ φ =
      ⟨ivp.t0, fun t z μ ↦ fderiv ℝ ρ (φ z) (ivp.f t (φ z) μ), fun μ ↦ ρ (ivp.x0 μ)⟩ := by
  rfl

@[simp, grind =]
theorem petrovGalerkinNonlinearROM_t0 {n r p : ℕ} (ivp : ParametricIVP n p)
    (ρ : (Fin n → ℝ) → (Fin r → ℝ)) (φ : (Fin r → ℝ) → (Fin n → ℝ)) :
    (petrovGalerkinNonlinearROM ivp ρ φ).t0 = ivp.t0 := by rfl

@[simp, grind =]
theorem petrovGalerkinNonlinearROM_f {n r p : ℕ} (ivp : ParametricIVP n p)
    (ρ : (Fin n → ℝ) → (Fin r → ℝ)) (φ : (Fin r → ℝ) → (Fin n → ℝ))
    (t : ℝ) (z : Fin r → ℝ) (μ : Fin p → ℝ) :
    (petrovGalerkinNonlinearROM ivp ρ φ).f t z μ =
      fderiv ℝ ρ (φ z) (ivp.f t (φ z) μ) := by rfl

@[simp, grind =]
theorem petrovGalerkinNonlinearROM_x0 {n r p : ℕ} (ivp : ParametricIVP n p)
    (ρ : (Fin n → ℝ) → (Fin r → ℝ)) (φ : (Fin r → ℝ) → (Fin n → ℝ)) (μ : Fin p → ℝ) :
    (petrovGalerkinNonlinearROM ivp ρ φ).x0 μ = ρ (ivp.x0 μ) := by rfl

/-- If `x` solves `ivp` on `(P, I)`, `ρ` is differentiable along `x`, and `φ (ρ (x t μ)) = x t μ`
on `(P, I)`, then `petrovGalerkinNonlinearROM ivp ρ φ` with decoder `φ` yields an error-free
surrogate for `x`. -/
theorem isErrorFreeSurrogate_petrovGalerkinNonlinearROM {n r p : ℕ} {ivp : ParametricIVP n p}
    {ρ : (Fin n → ℝ) → (Fin r → ℝ)} {φ : (Fin r → ℝ) → (Fin n → ℝ)}
    {P : Set (Fin p → ℝ)} {I : Set ℝ} {x : ℝ → (Fin p → ℝ) → (Fin n → ℝ)}
    (hx : ivp.IsSolutionOn P I x)
    (hρdiff : ∀ μ ∈ P, ∀ t ∈ I, DifferentiableAt ℝ ρ (x t μ))
    (hproj : ∀ μ ∈ P, ∀ t ∈ I, φ (ρ (x t μ)) = x t μ) :
    IsErrorFreeSurrogate ivp (petrovGalerkinNonlinearROM ivp ρ φ) φ P I x := by
  refine ⟨rfl, fun t μ ↦ ρ (x t μ), ⟨hx.1, fun μ hμ ↦ ⟨?_, fun t ht ↦ ?_⟩⟩, hproj⟩
  · dsimp only
    rw [petrovGalerkinNonlinearROM_t0, petrovGalerkinNonlinearROM_x0, (hx.2 μ hμ).1]
  · have hcomp := (hρdiff μ hμ t ht).hasFDerivAt.comp_hasDerivWithinAt t ((hx.2 μ hμ).2 t ht)
    simpa only [Function.comp_def, petrovGalerkinNonlinearROM_f, hproj μ hμ t ht] using hcomp

end IVPAndROM

/-! ### Time-and-Parameter Extended Coordinate System -/

section ExtendedSystem

/-- Pack `(t, μ) ∈ ℝ × ℝ^p` into `Fin (1 + p) → ℝ`. -/
def packTP {p : ℕ} (t : ℝ) (μ : Fin p → ℝ) : Fin (1 + p) → ℝ :=
  fun i ↦ if h : i.1 = 0 then t else μ ⟨i.1 - 1, by omega⟩

/-- Extract the time coordinate from `y : Fin (1 + p) → ℝ`. -/
def tpTime {p : ℕ} (y : Fin (1 + p) → ℝ) : ℝ :=
  y ⟨0, by omega⟩

/-- Extract the parameter vector from `y : Fin (1 + p) → ℝ`. -/
def tpParam {p : ℕ} (y : Fin (1 + p) → ℝ) : Fin p → ℝ :=
  fun j ↦ y ⟨1 + j.1, by omega⟩

theorem packTP_def {p : ℕ} (t : ℝ) (μ : Fin p → ℝ) :
    packTP t μ = fun i ↦ if h : i.1 = 0 then t else μ ⟨i.1 - 1, by omega⟩ := by rfl

theorem tpTime_def {p : ℕ} (y : Fin (1 + p) → ℝ) :
    tpTime y = y ⟨0, by omega⟩ := by rfl

theorem tpParam_def {p : ℕ} (y : Fin (1 + p) → ℝ) :
    tpParam y = fun j ↦ y ⟨1 + j.1, by omega⟩ := by rfl

@[simp, grind =]
theorem tpTime_packTP {p : ℕ} (t : ℝ) (μ : Fin p → ℝ) :
    tpTime (packTP t μ) = t := by
  simp [tpTime_def, packTP_def]

@[simp, grind =]
theorem tpParam_packTP {p : ℕ} (t : ℝ) (μ : Fin p → ℝ) :
    tpParam (packTP t μ) = μ := by
  ext j
  simp [tpParam_def, packTP_def]

@[simp, grind =]
theorem packTP_tpTime_tpParam {p : ℕ} (y : Fin (1 + p) → ℝ) :
    packTP (tpTime y) (tpParam y) = y := by
  ext i
  rcases i with ⟨k, hk⟩
  cases k with
  | zero => simp [packTP_def, tpTime_def]
  | succ k' =>
    simp [packTP_def, tpParam_def, Nat.add_comm]

@[simp, grind =]
theorem packTP_zero {p : ℕ} : packTP (0 : ℝ) (0 : Fin p → ℝ) = 0 := by
  ext i
  simp [packTP_def]

theorem packTP_add {p : ℕ} (t₁ t₂ : ℝ) (μ₁ μ₂ : Fin p → ℝ) :
    packTP (t₁ + t₂) (μ₁ + μ₂) = packTP t₁ μ₁ + packTP t₂ μ₂ := by
  ext i
  simp only [packTP_def, Pi.add_apply]
  split_ifs <;> rfl

theorem packTP_smul {p : ℕ} (c t : ℝ) (μ : Fin p → ℝ) :
    packTP (c * t) (c • μ) = c • packTP t μ := by
  ext i
  simp only [packTP_def, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> rfl

/-- Regularity of `packTP`: `packTP` is `ContDiff ℝ ⊤` in `(t, μ)`. -/
theorem contDiff_packTP {p : ℕ} :
    ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × (Fin p → ℝ) ↦ packTP q.1 q.2) := by
  refine contDiff_pi.mpr fun i ↦ ?_
  simp only [packTP_def]
  split_ifs
  · exact contDiff_fst
  · exact (contDiff_apply ℝ (fun _ ↦ ℝ) _).comp contDiff_snd

/-- Regularity of `tpTime` and `tpParam`. -/
theorem contDiff_tpTime {p : ℕ} : ContDiff ℝ (⊤ : ℕ∞) (tpTime (p := p)) :=
  contDiff_apply ℝ (fun _ ↦ ℝ) _

theorem contDiff_tpParam {p : ℕ} : ContDiff ℝ (⊤ : ℕ∞) (tpParam (p := p)) :=
  contDiff_pi.mpr fun _ ↦ contDiff_apply ℝ (fun _ ↦ ℝ) _

/-- Pack `(t, x, μ) ∈ ℝ × ℝ^n × ℝ^p` into the extended state `z ∈ ℝ^{1 + n + p}`. -/
def packExt {n p : ℕ} (t : ℝ) (x : Fin n → ℝ) (μ : Fin p → ℝ) : Fin (1 + n + p) → ℝ :=
  fun i ↦
    if h0 : i.1 = 0 then t
    else if h1 : i.1 < 1 + n then x ⟨i.1 - 1, by omega⟩
    else μ ⟨i.1 - (1 + n), by omega⟩

/-- Extract the time coordinate from an extended state `z ∈ ℝ^{1 + n + p}`. -/
def extTime {n p : ℕ} (z : Fin (1 + n + p) → ℝ) : ℝ :=
  z ⟨0, by omega⟩

/-- Extract the state vector `x ∈ ℝ^n` from an extended state `z ∈ ℝ^{1 + n + p}`. -/
def extState {n p : ℕ} (z : Fin (1 + n + p) → ℝ) : Fin n → ℝ :=
  fun j ↦ z ⟨1 + j.1, by omega⟩

/-- Extract the parameter vector `μ ∈ ℝ^p` from an extended state `z ∈ ℝ^{1 + n + p}`. -/
def extParam {n p : ℕ} (z : Fin (1 + n + p) → ℝ) : Fin p → ℝ :=
  fun k ↦ z ⟨1 + n + k.1, by omega⟩

theorem packExt_def {n p : ℕ} (t : ℝ) (x : Fin n → ℝ) (μ : Fin p → ℝ) :
    packExt t x μ = fun i ↦
      if h0 : i.1 = 0 then t
      else if h1 : i.1 < 1 + n then x ⟨i.1 - 1, by omega⟩
      else μ ⟨i.1 - (1 + n), by omega⟩ := by rfl

theorem extTime_def {n p : ℕ} (z : Fin (1 + n + p) → ℝ) :
    extTime z = z ⟨0, by omega⟩ := by rfl

theorem extState_def {n p : ℕ} (z : Fin (1 + n + p) → ℝ) :
    extState z = fun j ↦ z ⟨1 + j.1, by omega⟩ := by rfl

theorem extParam_def {n p : ℕ} (z : Fin (1 + n + p) → ℝ) :
    extParam z = fun k ↦ z ⟨1 + n + k.1, by omega⟩ := by rfl

@[simp, grind =]
theorem extTime_packExt {n p : ℕ} (t : ℝ) (x : Fin n → ℝ) (μ : Fin p → ℝ) :
    extTime (packExt t x μ) = t := by
  simp [extTime_def, packExt_def]

@[simp, grind =]
theorem extState_packExt {n p : ℕ} (t : ℝ) (x : Fin n → ℝ) (μ : Fin p → ℝ) :
    extState (packExt t x μ) = x := by
  ext j
  simp only [extState_def, packExt_def]
  have h1 : 1 + j.1 < 1 + n := by omega
  simp [h1]

@[simp, grind =]
theorem extParam_packExt {n p : ℕ} (t : ℝ) (x : Fin n → ℝ) (μ : Fin p → ℝ) :
    extParam (packExt t x μ) = μ := by
  ext k
  simp only [extParam_def, packExt_def]
  have h1 : ¬ (1 + n + k.1 < 1 + n) := by omega
  simp [h1]

@[simp, grind =]
theorem packExt_eta {n p : ℕ} (z : Fin (1 + n + p) → ℝ) :
    packExt (extTime z) (extState z) (extParam z) = z := by
  ext i
  rcases i with ⟨m, hm⟩
  simp only [packExt_def, extTime_def, extState_def, extParam_def]
  split_ifs with h0 h1
  · exact congrArg z (Fin.ext (by dsimp; omega))
  · exact congrArg z (Fin.ext (by dsimp; omega))
  · exact congrArg z (Fin.ext (by dsimp; omega))

@[simp, grind =]
theorem packExt_zero {n p : ℕ} :
    packExt (0 : ℝ) (0 : Fin n → ℝ) (0 : Fin p → ℝ) = 0 := by
  ext i
  simp only [packExt_def, Pi.zero_apply]
  split_ifs <;> rfl

theorem packExt_sub {n p : ℕ} (t₁ t₂ : ℝ) (x₁ x₂ : Fin n → ℝ) (μ₁ μ₂ : Fin p → ℝ) :
    packExt (t₁ - t₂) (x₁ - x₂) (μ₁ - μ₂) = packExt t₁ x₁ μ₁ - packExt t₂ x₂ μ₂ := by
  ext i
  simp only [packExt_def, Pi.sub_apply]
  split_ifs <;> rfl

@[simp, grind =]
theorem l2NormSq_packExt {n p : ℕ} (t : ℝ) (x : Fin n → ℝ) (μ : Fin p → ℝ) :
    l2NormSq (packExt t x μ) = t ^ 2 + l2NormSq x + l2NormSq μ := by
  rw [l2NormSq_def, l2NormSq_def, l2NormSq_def,
    Fin.sum_univ_add (fun i : Fin (1 + n + p) ↦ packExt t x μ i ^ 2),
    Fin.sum_univ_add (fun j : Fin (1 + n) ↦ packExt t x μ (Fin.castAdd p j) ^ 2)]
  congr 1
  · congr 1
    · rw [Fin.sum_univ_one]
      change extTime (packExt t x μ) ^ 2 = t ^ 2
      rw [extTime_packExt]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      change extState (packExt t x μ) j ^ 2 = x j ^ 2
      rw [extState_packExt]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    change extParam (packExt t x μ) k ^ 2 = μ k ^ 2
    rw [extParam_packExt]

/-- Derivative of a curve `s ↦ packExt (t s) (x s) (μ s)` on `I`. -/
theorem hasDerivWithinAt_packExt {n p : ℕ} {t : ℝ → ℝ} {x : ℝ → Fin n → ℝ}
    {μ : ℝ → Fin p → ℝ} {t' : ℝ} {x' : Fin n → ℝ} {μ' : Fin p → ℝ} {I : Set ℝ} {s : ℝ}
    (ht : HasDerivWithinAt t t' I s) (hx : HasDerivWithinAt x x' I s)
    (hμ : HasDerivWithinAt μ μ' I s) :
    HasDerivWithinAt (fun r ↦ packExt (t r) (x r) (μ r)) (packExt t' x' μ') I s := by
  rw [hasDerivWithinAt_pi]
  intro i
  simp only [packExt_def]
  split_ifs
  · exact ht
  · exact (hasDerivWithinAt_pi.mp hx) _
  · exact (hasDerivWithinAt_pi.mp hμ) _

/-- Smoothness of `packExt` given smoothness of its three components. -/
theorem contDiff_packExt_comp {n p : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ∞} {t : E → ℝ} {x : E → Fin n → ℝ} {μ : E → Fin p → ℝ}
    (ht : ContDiff ℝ k t) (hx : ContDiff ℝ k x) (hμ : ContDiff ℝ k μ) :
    ContDiff ℝ k (fun e ↦ packExt (t e) (x e) (μ e)) := by
  refine contDiff_pi.mpr fun i ↦ ?_
  simp only [packExt_def]
  split_ifs
  · exact ht
  · exact (contDiff_apply ℝ (fun _ ↦ ℝ) _).comp hx
  · exact (contDiff_apply ℝ (fun _ ↦ ℝ) _).comp hμ

/-- Autonomous extended vector field `f_ext(z) = [1, f(t, x; μ), 0]ᵀ`. -/
def extendedVectorField {n p : ℕ}
    (f : ℝ → (Fin n → ℝ) → (Fin p → ℝ) → (Fin n → ℝ))
    (z : Fin (1 + n + p) → ℝ) : Fin (1 + n + p) → ℝ :=
  packExt 1 (f (extTime z) (extState z) (extParam z)) 0

/-- Definitional expansion of `extendedVectorField`. -/
theorem extendedVectorField_def {n p : ℕ}
    (f : ℝ → (Fin n → ℝ) → (Fin p → ℝ) → (Fin n → ℝ))
    (z : Fin (1 + n + p) → ℝ) :
    extendedVectorField f z = packExt 1 (f (extTime z) (extState z) (extParam z)) 0 := by rfl

@[simp, grind =]
theorem extendedVectorField_packExt {n p : ℕ}
    (f : ℝ → (Fin n → ℝ) → (Fin p → ℝ) → (Fin n → ℝ))
    (t : ℝ) (x : Fin n → ℝ) (μ : Fin p → ℝ) :
    extendedVectorField f (packExt t x μ) = packExt 1 (f t x μ) 0 := by
  simp [extendedVectorField_def]

/-- Autonomous extended initial value problem on `ℝ^{1 + n + p}`. -/
def extendedIVP {n p : ℕ} (ivp : ParametricIVP n p) : ParametricIVP (1 + n + p) p where
  t0 := ivp.t0
  f := fun _ z _ ↦ extendedVectorField ivp.f z
  x0 := fun μ ↦ packExt ivp.t0 (ivp.x0 μ) μ

/-- Definitional expansion of `extendedIVP`. -/
theorem extendedIVP_def {n p : ℕ} (ivp : ParametricIVP n p) :
    extendedIVP ivp =
      ⟨ivp.t0, fun _ z _ ↦ extendedVectorField ivp.f z,
        fun μ ↦ packExt ivp.t0 (ivp.x0 μ) μ⟩ := by rfl

@[simp, grind =]
theorem extendedIVP_t0 {n p : ℕ} (ivp : ParametricIVP n p) :
    (extendedIVP ivp).t0 = ivp.t0 := by rfl

@[simp, grind =]
theorem extendedIVP_f {n p : ℕ} (ivp : ParametricIVP n p)
    (t : ℝ) (z : Fin (1 + n + p) → ℝ) (μ : Fin p → ℝ) :
    (extendedIVP ivp).f t z μ = extendedVectorField ivp.f z := by rfl

@[simp, grind =]
theorem extendedIVP_x0 {n p : ℕ} (ivp : ParametricIVP n p) (μ : Fin p → ℝ) :
    (extendedIVP ivp).x0 μ = packExt ivp.t0 (ivp.x0 μ) μ := by rfl

/-- Equivalence between solving the parametric IVP and solving the autonomous extended IVP via
`z(t; μ) = [t, x(t; μ), μ]ᵀ`. -/
theorem extendedIVP_isSolutionOn_iff {n p : ℕ} (ivp : ParametricIVP n p)
    (P : Set (Fin p → ℝ)) (I : Set ℝ) (x : ℝ → (Fin p → ℝ) → (Fin n → ℝ)) :
    ivp.IsSolutionOn P I x ↔
      (extendedIVP ivp).IsSolutionOn P I (fun t μ ↦ packExt t (x t μ) μ) := by
  constructor
  · rintro ⟨ht0, hsol⟩
    refine ⟨ht0, fun μ hμ ↦ ⟨?_, fun t ht ↦ ?_⟩⟩
    · simp [(hsol μ hμ).1]
    · rw [extendedIVP_f, extendedVectorField_packExt]
      exact hasDerivWithinAt_packExt (hasDerivWithinAt_id t I) ((hsol μ hμ).2 t ht)
        (hasDerivWithinAt_const t I μ)
  · rintro ⟨ht0, hsol⟩
    refine ⟨ht0, fun μ hμ ↦ ⟨?_, fun t ht ↦ ?_⟩⟩
    · have h0 := congrArg extState (hsol μ hμ).1
      simpa using h0
    · have hder := hasDerivWithinAt_pi.mp ((hsol μ hμ).2 t ht)
      rw [hasDerivWithinAt_pi]
      intro j
      have hj := hder ⟨1 + j.1, by omega⟩
      have hlhs : (fun s ↦ packExt s (x s μ) μ ⟨1 + j.1, by omega⟩) = (fun s ↦ x s μ j) := by
        ext s
        change extState (packExt s (x s μ) μ) j = x s μ j
        rw [extState_packExt]
      have hrhs : (extendedIVP ivp).f t (packExt t (x t μ) μ) μ ⟨1 + j.1, by omega⟩ =
          ivp.f t (x t μ) μ j := by
        rw [extendedIVP_f, extendedVectorField_packExt]
        change extState (packExt 1 (ivp.f t (x t μ) μ) 0) j = ivp.f t (x t μ) μ j
        rw [extState_packExt]
      rwa [hlhs, hrhs] at hj

/-- Canonical linear encoder matrix `W_ext ∈ ℝ^{(1 + n + p) × (1 + p)}` extracting time and
parameters from the extended state `z = [t, x, μ]ᵀ` via `W_extᵀ *ᵥ z = [t, μ]ᵀ`.
Rows `0` (time), `1 .. n` (state, identically zero), and `1 + n .. n + p` (parameters) form the
vertical block matrix `[W_t; W_x; W_p]` with `W_t = [1, 0_{1×p}]`, `W_x = 0_{n×(1+p)}`, and
`W_p = [0_{p×1}, I_p]`. -/
def extCanonicalMatrix (n p : ℕ) : Matrix (Fin (1 + n + p)) (Fin (1 + p)) ℝ :=
  Matrix.of fun i j ↦
    if i.1 = 0 ∧ j.1 = 0 then 1
    else if 1 + n ≤ i.1 ∧ 1 ≤ j.1 ∧ i.1 - (1 + n) = j.1 - 1 then 1
    else 0

/-- Definitional expansion of `extCanonicalMatrix`. -/
theorem extCanonicalMatrix_def (n p : ℕ) :
    extCanonicalMatrix n p = Matrix.of fun i j ↦
      if i.1 = 0 ∧ j.1 = 0 then 1
      else if 1 + n ≤ i.1 ∧ 1 ≤ j.1 ∧ i.1 - (1 + n) = j.1 - 1 then 1
      else 0 := by rfl

/-- Applying `(extCanonicalMatrix n p)ᵀ` to an extended state `packExt t x μ` extracts the
time–parameter coordinates `packTP t μ`. -/
@[simp, grind =]
theorem extCanonicalMatrix_transpose_mulVec_packExt (n p : ℕ)
    (t : ℝ) (x : Fin n → ℝ) (μ : Fin p → ℝ) :
    (extCanonicalMatrix n p)ᵀ *ᵥ packExt t x μ = packTP t μ := by
  ext j
  rw [Matrix.mulVec, dotProduct]
  rcases j with ⟨jv, hjv⟩
  cases jv with
  | zero =>
    rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin (1 + n + p))]
    · simp [extCanonicalMatrix_def, packExt_def, packTP_def]
    · intro i _ hi
      have hi0 : i ≠ 0 := fun h ↦ hi (Fin.ext (by simp [h]))
      have hval : (extCanonicalMatrix n p)ᵀ ⟨0, hjv⟩ i = 0 := by
        simp [extCanonicalMatrix_def, hi0]
      rw [hval, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  | succ j' =>
    have hj'_lt : j' < p := by omega
    let idx : Fin (1 + n + p) := ⟨1 + n + j', by omega⟩
    rw [Finset.sum_eq_single idx]
    · have h0 : idx.1 ≠ 0 := by dsimp [idx]; omega
      have h1 : 1 + n ≤ idx.1 := by dsimp [idx]; omega
      have h2 : ¬ (idx.1 < 1 + n) := by dsimp [idx]; omega
      have h3 : idx.1 - (1 + n) = j' := by dsimp [idx]; omega
      simp [extCanonicalMatrix_def, packExt_def, packTP_def, h0, h1, h2, h3]
    · intro i _ hi
      have hne : i.1 ≠ 1 + n + j' := fun h ↦ hi (Fin.ext h)
      have hnot : ¬ (1 + n ≤ i.1 ∧ i.1 - (1 + n) = j') := fun ⟨hle, heq⟩ ↦ hne (by omega)
      have hval : (extCanonicalMatrix n p)ᵀ ⟨j' + 1, hjv⟩ i = 0 := by
        simp [extCanonicalMatrix_def, hnot]
      rw [hval, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h

/-- Top time-block value of `extCanonicalMatrix n p`: `W_{0, j} = δ_{0, j}`. -/
@[simp, grind =]
theorem extCanonicalMatrix_zero_row (n p : ℕ) (j : Fin (1 + p)) :
    extCanonicalMatrix n p 0 j = if j.1 = 0 then 1 else 0 := by
  have hnot : ¬ (1 + n ≤ 0) := by omega
  by_cases hj : j = 0
  · subst hj; simp [extCanonicalMatrix_def]
  · simp [extCanonicalMatrix_def, hj, hnot]

/-- Middle state-block of `extCanonicalMatrix n p` vanishes identically: `W_x = 0`. -/
@[simp, grind =]
theorem extCanonicalMatrix_state_row (n p : ℕ) (i : Fin n) (j : Fin (1 + p)) :
    extCanonicalMatrix n p ⟨1 + i.1, by omega⟩ j = 0 := by
  have hnot : ¬ (1 + n ≤ 1 + i.1) := by omega
  simp [extCanonicalMatrix_def, hnot]

/-- Bottom parameter-block of `extCanonicalMatrix n p`: `W_{1 + n + k, j} = δ_{1 + k, j}`. -/
@[simp, grind =]
theorem extCanonicalMatrix_param_row (n p : ℕ) (k : Fin p) (j : Fin (1 + p)) :
    extCanonicalMatrix n p ⟨1 + n + k.1, by omega⟩ j = if 1 + k.1 = j.1 then 1 else 0 := by
  by_cases hj : 1 + k.1 = j.1
  · have hj1 : 1 ≤ j.1 := by omega
    have hsub : k.1 = j.1 - 1 := by omega
    simp [extCanonicalMatrix_def, hj1, hsub]
  · have hnot : ¬ (1 ≤ j.1 ∧ k.1 = j.1 - 1) := fun ⟨h1, h2⟩ ↦ hj (by omega)
    simp [extCanonicalMatrix_def, hj, hnot]

end ExtendedSystem

end Papers.arxiv_2501_03853
