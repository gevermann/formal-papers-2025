module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmad Hazazi Ahmad Sumadi, Nurisya Mohd
   Shah, Umair Abdul Halim, Hishamuddin Zainuddin, "Qubit Geometry through Holomorphic
   Quantization", arXiv:2504.16426 (v1), https://arxiv.org/abs/2504.16426v1, DOI:
   https://doi.org/10.2478/qic-2025-0022. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Geometry.Manifold.IntegralCurve.Basic
public import Mathlib.Geometry.Manifold.VectorField.LieBracket
public import Mathlib.LinearAlgebra.UnitaryGroup
public import TauCeti.Algebra.Lie.Orthogonal.CrossProduct
public import TauCeti.AlgebraicTopology.Sphere.SimplyConnected
public import TauCeti.Analysis.Matrix.EuclideanLin
public import TauCeti.Geometry.Diffeomorphism.Sphere
public import TauCeti.Geometry.Lie.Exponential.Matrix.SpecialOrthogonal
public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
public import TauCeti.Geometry.Symplectic.Coadjoint.Sphere
public import TauCeti.Geometry.Symplectic.Hamiltonian.Bracket
public import TauCeti.Geometry.Symplectic.Hamiltonian.Manifold
public import TauCeti.Geometry.Symplectic.Manifold.Sphere
public import TauCeti.Geometry.Symplectic.Manifold.TwoForm
public import TauCeti.RepresentationTheory.SU2.Adjoint

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Geometry.Lie.Exponential.OneParameter
import TauCeti.Geometry.Manifold.Orientation.Sphere
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Sphere.LinearIsometry
import TauCeti.LinearAlgebra.Matrix.CrossProduct

/-!
# Symplectic geometry of the two-sphere as a classical qubit phase space

This module formalizes the symplectic phase-space formulation on the unit two-sphere
$S^2 \subset \mathbb{R}^3$ from Ahmad Sumadi, Mohd Shah, Abdul Halim, and Zainuddin,
*Qubit Geometry through Holomorphic Quantization* (`arXiv:2504.16426v1`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`),
building on canonical `Mathlib` and `TauCeti` carriers (`TauCeti.sphereAreaForm`,
`TauCeti.soThreeEquiv`, `TauCeti.SU2.toSO3`).

## Main contents

1. **Hamiltonian conventions**: `paperHamVF`, `IsPaperHamVF`, and `paperPoissonBracket` with
   convention $\xi_f \lrcorner \omega = -df$, establishing the Lie homomorphism
   $[\xi_f, \xi_g] = \xi_{\{f, g\}}$.
2. **Symplectic form and observables on $S^2$**: `sphereSymplecticForm` (closed and
   nondegenerate), `compactSpace_sphereTwo` and `simplyConnectedSpace_sphereTwo`, global coordinate
   observables `sphereCoordObs`, and the spherical coordinate parametrization `sphereAngleMap`
   satisfying $\omega = \sin\theta\, d\theta \wedge d\phi$.
3. **Hamiltonian vector fields on $S^2$**: `sphereHamVF`, ambient formulas
   $\xi_j(\vec{x}) = -(e_j \times \vec{x})$, and explicit spherical coordinate pushforwards.
4. **Commutator and Poisson bracket algebras**: the $\mathfrak{so}(3)$ Lie bracket identity
   $[\xi_j, \xi_k] = \varepsilon_{jkl} \xi_l$, the repaired Poisson bracket identity
   $\{x_j, x_k\} = +\varepsilon_{jkl} x_l$, and `erratum_pb1_sign_counterexample` refuting the
   sign $-\varepsilon_{jkl} x_l$ written in the paper.
5. **Transitive `SO(3)` action and integral curves**: isometric and symplectomorphic transitivity
   of `Matrix.specialOrthogonalGroup (Fin 3) ℝ` (and `TauCeti.SU2` via `TauCeti.SU2.toSO3`) on
   $S^2$, and one-parameter subgroup integral curves `rotAxis` generating `sphereHamVF`.
-/

public section

noncomputable section

open Bundle Filter Manifold Metric Module TauCeti VectorField WithLp
open scoped ContDiff EuclideanSpace Matrix Manifold Topology

namespace Papers.arxiv_2504_16426

/-! ### Hamiltonian vector fields and Poisson brackets in the sign convention -/

section HamiltonianConventions

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A vector field `X` satisfies the paper's Hamiltonian convention for `f` and `σ` when
`X ⌟ σ = -df`, i.e. `σ_x(X x, v) = -df_x(v)` for every point `x` and tangent vector `v`. -/
def IsPaperHamVF (σ : SmoothTwoForm I M) (f : M → ℝ) (X : (x : M) → TangentSpace I x) :
    Prop :=
  ∀ x v, SmoothBundleForm.eval₂ σ x (X x) v = -mvfderiv I f x v

/-- Definitional expansion of `IsPaperHamVF`. -/
theorem isPaperHamVF_def (σ : SmoothTwoForm I M) (f : M → ℝ)
    (X : (x : M) → TangentSpace I x) :
    IsPaperHamVF σ f X ↔ ∀ x v, SmoothBundleForm.eval₂ σ x (X x) v = -mvfderiv I f x v :=
  Iff.rfl

/-- Characterization of `IsPaperHamVF`. -/
@[simp]
theorem isPaperHamVF_iff (σ : SmoothTwoForm I M) (f : M → ℝ)
    (X : (x : M) → TangentSpace I x) :
    IsPaperHamVF σ f X ↔ ∀ x v, SmoothBundleForm.eval₂ σ x (X x) v = -mvfderiv I f x v :=
  Iff.rfl

/-- A vector field satisfies `X ⌟ σ = -df` iff it is a `TauCeti` Hamiltonian vector field
of `-f`. -/
theorem isPaperHamVF_iff_isHamiltonianVectorField_neg
    (σ : SmoothTwoForm I M) (f : M → ℝ) (X : (x : M) → TangentSpace I x) :
    IsPaperHamVF σ f X ↔ σ.IsHamiltonianVectorField (-f) X := by
  simp [isPaperHamVF_iff, SmoothTwoForm.isHamiltonianVectorField_iff]

/-- Interior-product characterization of `IsPaperHamVF`: `X ⌟ σ = -df`. -/
theorem isPaperHamVF_iff_interior_eq (σ : SmoothTwoForm I M) (f : M → ℝ)
    (X : (x : M) → TangentSpace I x) :
    IsPaperHamVF σ f X ↔
      RoughForm.interior X σ.1 = -mextDeriv (RoughForm.ofFunction I f) := by
  rw [isPaperHamVF_iff_isHamiltonianVectorField_neg,
    SmoothTwoForm.isHamiltonianVectorField_iff_interior_eq]
  have hneg : RoughForm.ofFunction I (-f) = -RoughForm.ofFunction I f := by
    ext x v
    simp [RoughForm.ofFunction_apply]
  rw [hneg, mextDeriv_neg]

/-- The Hamiltonian vector field `ξ_f` in the paper's convention `ξ_f ⌟ σ = -df`, defined as
`-σ.hamiltonianVectorField f`. -/
def paperHamVF (σ : SmoothTwoForm I M) (f : M → ℝ) (x : M) : TangentSpace I x :=
  -σ.hamiltonianVectorField f x

/-- Definitional expansion of `paperHamVF`. -/
theorem paperHamVF_def (σ : SmoothTwoForm I M) (f : M → ℝ) :
    paperHamVF σ f = fun x ↦ -σ.hamiltonianVectorField f x :=
  (rfl)

/-- Pointwise evaluation of `paperHamVF`. -/
@[simp]
theorem paperHamVF_apply (σ : SmoothTwoForm I M) (f : M → ℝ) (x : M) :
    paperHamVF σ f x = -σ.hamiltonianVectorField f x :=
  (rfl)

/-- The paper's Hamiltonian vector field of `f` equals `σ.hamiltonianVectorField (-f)`. -/
theorem paperHamVF_eq_hamiltonianVectorField_neg (σ : SmoothTwoForm I M)
    (f : M → ℝ) (x : M) :
    paperHamVF σ f x = σ.hamiltonianVectorField (-f) x := by
  rw [paperHamVF_apply, σ.hamiltonianVectorField_neg]

section Nondegenerate

variable [FiniteDimensional ℝ E] {σ : SmoothTwoForm I M} (hσ : σ.IsNondegenerate)
include hσ

/-- For a nondegenerate two-form, `paperHamVF σ f` satisfies `σ_x(ξ_f, v) = -df_x(v)`. -/
theorem eval₂_paperHamVF (f : M → ℝ) (x : M) (v : TangentSpace I x) :
    SmoothBundleForm.eval₂ σ x (paperHamVF σ f x) v = -mvfderiv I f x v := by
  rw [paperHamVF_apply, SmoothBundleForm.eval₂_neg_left, hσ.eval₂_hamiltonianVectorField]

/-- For a nondegenerate two-form, `paperHamVF σ f` is a paper Hamiltonian vector field of `f`. -/
theorem isPaperHamVF_paperHamVF (f : M → ℝ) : IsPaperHamVF σ f (paperHamVF σ f) :=
  eval₂_paperHamVF hσ f

/-- Uniqueness of the Hamiltonian vector field in the paper's convention. -/
theorem isPaperHamVF_iff_eq_paperHamVF (f : M → ℝ) (X : (x : M) → TangentSpace I x) :
    IsPaperHamVF σ f X ↔ X = paperHamVF σ f := by
  rw [isPaperHamVF_iff_isHamiltonianVectorField_neg, hσ.isHamiltonianVectorField_iff_eq]
  constructor
  · intro h
    funext x
    rw [h, paperHamVF_eq_hamiltonianVectorField_neg]
  · intro h
    funext x
    rw [h, paperHamVF_eq_hamiltonianVectorField_neg]

/-- Regularity of `paperHamVF`: for a `C^(n+1)` function `f`, `paperHamVF σ f` is `C^n`. -/
theorem contMDiff_paperHamVF {n : WithTop ℕ∞} (hn : n ≤ ∞) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) (n + 1) f) :
    ContMDiff I I.tangent n (T% (paperHamVF σ f)) := by
  have hneg : ContMDiff I 𝓘(ℝ) (n + 1) (-f) := hf.neg
  have hvf := hσ.contMDiff_hamiltonianVectorField hn hneg
  refine hvf.congr fun x ↦ ?_
  exact congrArg (Bundle.TotalSpace.mk x) (paperHamVF_eq_hamiltonianVectorField_neg σ f x)

end Nondegenerate

/-- The paper's Poisson bracket `{f, g} = σ(ξ_f, ξ_g)`. -/
def paperPoissonBracket (σ : SmoothTwoForm I M) (f g : M → ℝ) (x : M) : ℝ :=
  SmoothBundleForm.eval₂ σ x (paperHamVF σ f x) (paperHamVF σ g x)

/-- Definitional expansion of `paperPoissonBracket`. -/
theorem paperPoissonBracket_def (σ : SmoothTwoForm I M) (f g : M → ℝ) :
    paperPoissonBracket σ f g = fun x ↦
      SmoothBundleForm.eval₂ σ x (paperHamVF σ f x) (paperHamVF σ g x) :=
  (rfl)

/-- Pointwise evaluation of `paperPoissonBracket`. -/
@[simp]
theorem paperPoissonBracket_apply (σ : SmoothTwoForm I M) (f g : M → ℝ) (x : M) :
    paperPoissonBracket σ f g x =
      SmoothBundleForm.eval₂ σ x (paperHamVF σ f x) (paperHamVF σ g x) :=
  (rfl)

/-- The paper's Poisson bracket agrees identically with `TauCeti.SmoothTwoForm.poissonBracket`. -/
theorem paperPoissonBracket_eq_poissonBracket (σ : SmoothTwoForm I M) (f g : M → ℝ) (x : M) :
    paperPoissonBracket σ f g x = σ.poissonBracket f g x := by
  rw [paperPoissonBracket_apply, paperHamVF_apply, paperHamVF_apply,
    SmoothBundleForm.eval₂_neg_left, SmoothBundleForm.eval₂_neg_right,
    neg_neg, σ.poissonBracket_def]

/-- Antisymmetry of `paperPoissonBracket`. -/
theorem paperPoissonBracket_antisymm (σ : SmoothTwoForm I M) (f g : M → ℝ) (x : M) :
    paperPoissonBracket σ f g x = -paperPoissonBracket σ g f x := by
  rw [paperPoissonBracket_apply, paperPoissonBracket_apply, SmoothBundleForm.eval₂_swap]

/-- For a nondegenerate two-form, `{f, g} = -df(ξ_g)`. -/
theorem paperPoissonBracket_eq_neg_mvfderiv [FiniteDimensional ℝ E] {σ : SmoothTwoForm I M}
    (hσ : σ.IsNondegenerate) (f g : M → ℝ) (x : M) :
    paperPoissonBracket σ f g x = -mvfderiv I f x (paperHamVF σ g x) := by
  rw [paperPoissonBracket_apply, eval₂_paperHamVF hσ]

/-- For a nondegenerate two-form, `{f, g} = dg(ξ_f)`. -/
theorem paperPoissonBracket_eq_mvfderiv_right [FiniteDimensional ℝ E] {σ : SmoothTwoForm I M}
    (hσ : σ.IsNondegenerate) (f g : M → ℝ) (x : M) :
    paperPoissonBracket σ f g x = mvfderiv I g x (paperHamVF σ f x) := by
  rw [paperPoissonBracket_antisymm, paperPoissonBracket_eq_neg_mvfderiv hσ, neg_neg]

/-- Under the convention `ξ_f ⌟ σ = -df` and `{f, g} = σ(ξ_f, ξ_g)`, the map `f ↦ ξ_f` is a
Lie algebra homomorphism: `[ξ_f, ξ_g] = ξ_{{f, g}}`. -/
theorem mlieBracket_paperHamVF [FiniteDimensional ℝ E] {σ : SmoothTwoForm I M}
    (hσ_closed : σ.IsClosed) (hσ_nd : σ.IsNondegenerate) {f g : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) 2 f) (hg : ContMDiff I 𝓘(ℝ) 2 g) :
    VectorField.mlieBracket I (paperHamVF σ f) (paperHamVF σ g) =
      paperHamVF σ (paperPoissonBracket σ f g) := by
  have hpb : paperPoissonBracket σ f g = σ.poissonBracket f g :=
    funext (paperPoissonBracket_eq_poissonBracket σ f g)
  have hham := hσ_nd.hamiltonianVectorField_poissonBracket hσ_closed hf hg
  have hf' : paperHamVF σ f = -σ.hamiltonianVectorField f := funext (paperHamVF_apply σ f)
  have hg' : paperHamVF σ g = -σ.hamiltonianVectorField g := funext (paperHamVF_apply σ g)
  funext x
  rw [hf', hg', VectorField.mlieBracket_neg_left, VectorField.mlieBracket_neg_right, neg_neg,
    hpb, paperHamVF_apply, congrFun hham x, Pi.neg_apply, neg_neg]

end HamiltonianConventions

/-! ### Symplectic form and coordinate observables on the two-sphere -/

section SphereSymplecticAndObservables

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "S²" => Metric.sphere (0 : ℝ³) 1
local notation "ι" => ((↑) : S² → ℝ³)

/-- The canonical symplectic area form on `S²`. -/
def sphereSymplecticForm : SmoothTwoForm (𝓡 2) S² :=
  TauCeti.sphereAreaForm

/-- Definitional expansion of `sphereSymplecticForm`. -/
theorem sphereSymplecticForm_def : sphereSymplecticForm = TauCeti.sphereAreaForm :=
  (rfl)

/-- `sphereSymplecticForm` is closed. -/
theorem isClosed_sphereSymplecticForm : sphereSymplecticForm.IsClosed :=
  TauCeti.isSymplectic_sphereAreaForm.isClosed

/-- `sphereSymplecticForm` is fiberwise nondegenerate. -/
theorem isNondegenerate_sphereSymplecticForm : sphereSymplecticForm.IsNondegenerate :=
  TauCeti.isSymplectic_sphereAreaForm.isNondegenerate

/-- `sphereSymplecticForm` is symplectic. -/
theorem isSymplectic_sphereSymplecticForm : sphereSymplecticForm.IsSymplectic :=
  TauCeti.isSymplectic_sphereAreaForm

/-- The unit sphere `S²` is compact. -/
theorem compactSpace_sphereTwo : CompactSpace S² :=
  inferInstance

/-- The unit sphere `S²` is simply connected (`main.tex:210`). -/
theorem simplyConnectedSpace_sphereTwo : SimplyConnectedSpace S² :=
  TauCeti.simplyConnectedSpace_sphere_euclideanSpace (le_refl 2)

/-- The global Cartesian coordinate observables `x_0, x_1, x_2` on `S²`. -/
def sphereCoordObs (j : Fin 3) (x : S²) : ℝ :=
  WithLp.ofLp (x : ℝ³) j

/-- Definitional expansion of `sphereCoordObs`. -/
theorem sphereCoordObs_def (j : Fin 3) :
    sphereCoordObs j = fun x : S² ↦ WithLp.ofLp (x : ℝ³) j :=
  (rfl)

/-- Pointwise evaluation of `sphereCoordObs`. -/
@[simp]
theorem sphereCoordObs_apply (j : Fin 3) (x : S²) :
    sphereCoordObs j x = WithLp.ofLp (x : ℝ³) j :=
  (rfl)

/-- Each Cartesian coordinate observable is the height function along the basis vector `e_j`. -/
theorem sphereCoordObs_eq_dotProduct (j : Fin 3) (x : S²) :
    sphereCoordObs j x = WithLp.ofLp (x : ℝ³) ⬝ᵥ Pi.single j 1 := by
  simp [sphereCoordObs_apply, dotProduct_single]

/-- Each global coordinate observable `x_j : S² → ℝ` is smooth. -/
theorem contMDiff_sphereCoordObs (j : Fin 3) :
    ContMDiff (𝓡 2) 𝓘(ℝ) ∞ (sphereCoordObs j) :=
  (EuclideanSpace.proj j : ℝ³ →L[ℝ] ℝ).contMDiff.comp contMDiff_coe_sphere

/-- The defining sphere equation `x_0^2 + x_1^2 + x_2^2 = 1` on `S²`. -/
theorem sum_sq_sphereCoordObs (x : S²) :
    ∑ j : Fin 3, (sphereCoordObs j x) ^ 2 = 1 := by
  have hnorm : ‖(x : ℝ³)‖ ^ 2 = 1 := by
    rw [norm_eq_of_mem_sphere x, one_pow]
  rw [EuclideanSpace.norm_sq_eq] at hnorm
  simpa only [sphereCoordObs_apply, Real.norm_eq_abs, sq_abs] using hnorm

/-- The spherical coordinate vector `(sin θ cos φ, sin θ sin φ, cos θ)` lies on `S²`. -/
theorem sphereAngleVec_mem_sphere (θ φ : ℝ) :
    WithLp.toLp 2 ![Real.sin θ * Real.cos φ, Real.sin θ * Real.sin φ, Real.cos θ] ∈ S² := by
  rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow,
    EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  linear_combination (Real.sin θ) ^ 2 * Real.cos_sq_add_sin_sq φ +
    Real.sin_sq_add_cos_sq θ

/-- The spherical coordinate parametrization `(θ, φ) ↦ (sin θ cos φ, sin θ sin φ, cos θ)`
onto `S²`. -/
def sphereAngleMap (θ φ : ℝ) : S² :=
  ⟨WithLp.toLp 2 ![Real.sin θ * Real.cos φ, Real.sin θ * Real.sin φ, Real.cos θ],
    sphereAngleVec_mem_sphere θ φ⟩

/-- Definitional expansion of `sphereAngleMap`. -/
theorem sphereAngleMap_def (θ φ : ℝ) :
    sphereAngleMap θ φ =
      ⟨WithLp.toLp 2 ![Real.sin θ * Real.cos φ, Real.sin θ * Real.sin φ, Real.cos θ],
        sphereAngleVec_mem_sphere θ φ⟩ :=
  (rfl)

/-- Ambient Euclidean coordinates of `sphereAngleMap θ φ`. -/
@[simp]
theorem coe_sphereAngleMap (θ φ : ℝ) :
    (sphereAngleMap θ φ : ℝ³) =
      WithLp.toLp 2 ![Real.sin θ * Real.cos φ, Real.sin θ * Real.sin φ, Real.cos θ] :=
  (rfl)

/-- First coordinate observable along `sphereAngleMap`: `x_0 = sin θ cos φ`. -/
theorem sphereCoordObs_zero_sphereAngleMap (θ φ : ℝ) :
    sphereCoordObs 0 (sphereAngleMap θ φ) = Real.sin θ * Real.cos φ :=
  (rfl)

/-- Second coordinate observable along `sphereAngleMap`: `x_1 = sin θ sin φ`. -/
theorem sphereCoordObs_one_sphereAngleMap (θ φ : ℝ) :
    sphereCoordObs 1 (sphereAngleMap θ φ) = Real.sin θ * Real.sin φ :=
  (rfl)

/-- Third coordinate observable along `sphereAngleMap`: `x_2 = cos θ`. -/
theorem sphereCoordObs_two_sphereAngleMap (θ φ : ℝ) :
    sphereCoordObs 2 (sphereAngleMap θ φ) = Real.cos θ :=
  (rfl)

private theorem contDiff_coe_sphereAngleMap :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ (sphereAngleMap p.1 p.2 : ℝ³)) := by
  have h : (fun p : ℝ × ℝ ↦ (sphereAngleMap p.1 p.2 : ℝ³)) =
      (EuclideanSpace.equiv (Fin 3) ℝ).symm ∘ fun p : ℝ × ℝ ↦
        ![Real.sin p.1 * Real.cos p.2, Real.sin p.1 * Real.sin p.2, Real.cos p.1] :=
    rfl
  rw [h]
  refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.comp (contDiff_pi.2 fun i ↦ ?_)
  fin_cases i
  · exact (Real.contDiff_sin.comp contDiff_fst).mul (Real.contDiff_cos.comp contDiff_snd)
  · exact (Real.contDiff_sin.comp contDiff_fst).mul (Real.contDiff_sin.comp contDiff_snd)
  · exact Real.contDiff_cos.comp contDiff_fst

/-- The spherical coordinate parametrization `(θ, φ) ↦ sphereAngleMap θ φ` is smooth. -/
theorem contMDiff_sphereAngleMap :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ (fun p : ℝ × ℝ ↦ sphereAngleMap p.1 p.2) := by
  have h := (contDiff_coe_sphereAngleMap.contMDiff).codRestrict_sphere
    (n := 2) (fun p ↦ (sphereAngleMap p.1 p.2).2)
  refine h.congr fun p ↦ Subtype.ext rfl

private theorem hasFDerivAt_coe_sphereAngleMap (θ φ : ℝ) :
    HasFDerivAt (fun p : ℝ × ℝ ↦ (sphereAngleMap p.1 p.2 : ℝ³))
      ((EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi
          ![(Real.cos θ * Real.cos φ) • ContinuousLinearMap.fst ℝ ℝ ℝ +
              (-(Real.sin θ * Real.sin φ)) • ContinuousLinearMap.snd ℝ ℝ ℝ,
            (Real.cos θ * Real.sin φ) • ContinuousLinearMap.fst ℝ ℝ ℝ +
              (Real.sin θ * Real.cos φ) • ContinuousLinearMap.snd ℝ ℝ ℝ,
            (-Real.sin θ) • ContinuousLinearMap.fst ℝ ℝ ℝ]))
      (θ, φ) := by
  change HasFDerivAt
    ((EuclideanSpace.equiv (Fin 3) ℝ).symm ∘ fun p : ℝ × ℝ ↦
      ![Real.sin p.1 * Real.cos p.2, Real.sin p.1 * Real.sin p.2, Real.cos p.1]) _ (θ, φ)
  have hfst : HasFDerivAt (Prod.fst : ℝ × ℝ → ℝ) (ContinuousLinearMap.fst ℝ ℝ ℝ) (θ, φ) :=
    hasFDerivAt_fst
  have hsnd : HasFDerivAt (Prod.snd : ℝ × ℝ → ℝ) (ContinuousLinearMap.snd ℝ ℝ ℝ) (θ, φ) :=
    hasFDerivAt_snd
  have h0 : HasFDerivAt (fun p : ℝ × ℝ ↦ Real.sin p.1 * Real.cos p.2)
      ((Real.cos θ * Real.cos φ) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (-(Real.sin θ * Real.sin φ)) • ContinuousLinearMap.snd ℝ ℝ ℝ) (θ, φ) := by
    have ha := HasDerivAt.comp_hasFDerivAt (θ, φ) (Real.hasDerivAt_sin θ) hfst
    have hb := HasDerivAt.comp_hasFDerivAt (θ, φ) (Real.hasDerivAt_cos φ) hsnd
    refine (ha.mul hb).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      smul_eq_mul, Function.comp_apply]
    ring
  have h1 : HasFDerivAt (fun p : ℝ × ℝ ↦ Real.sin p.1 * Real.sin p.2)
      ((Real.cos θ * Real.sin φ) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (Real.sin θ * Real.cos φ) • ContinuousLinearMap.snd ℝ ℝ ℝ) (θ, φ) := by
    have ha := HasDerivAt.comp_hasFDerivAt (θ, φ) (Real.hasDerivAt_sin θ) hfst
    have hb := HasDerivAt.comp_hasFDerivAt (θ, φ) (Real.hasDerivAt_sin φ) hsnd
    refine (ha.mul hb).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      smul_eq_mul, Function.comp_apply]
    ring
  have h2 : HasFDerivAt (fun p : ℝ × ℝ ↦ Real.cos p.1)
      ((-Real.sin θ) • ContinuousLinearMap.fst ℝ ℝ ℝ) (θ, φ) := by
    change HasFDerivAt (Real.cos ∘ Prod.fst) _ (θ, φ)
    exact HasDerivAt.comp_hasFDerivAt (θ, φ) (Real.hasDerivAt_cos θ) hfst
  refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.hasFDerivAt.comp (θ, φ)
    (hasFDerivAt_pi.2 fun i ↦ ?_)
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

private theorem mvfderiv_coe_sphereAngleMap (θ φ : ℝ) (v : ℝ × ℝ) :
    mvfderiv (𝓡 2) ι (sphereAngleMap θ φ)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (fun p : ℝ × ℝ ↦ sphereAngleMap p.1 p.2) (θ, φ) v) =
      WithLp.toLp 2
        ![v.1 * (Real.cos θ * Real.cos φ) - v.2 * (Real.sin θ * Real.sin φ),
          v.1 * (Real.cos θ * Real.sin φ) + v.2 * (Real.sin θ * Real.cos φ),
          -(v.1 * Real.sin θ)] := by
  have hcoe : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℝ³) ι (sphereAngleMap θ φ) :=
    (contMDiff_coe_sphere (m := 1)).mdifferentiableAt one_ne_zero
  have hΦ : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2)
      (fun p : ℝ × ℝ ↦ sphereAngleMap p.1 p.2) (θ, φ) :=
    (contMDiff_sphereAngleMap (θ, φ)).mdifferentiableAt (by simp)
  let v' : TangentSpace 𝓘(ℝ, ℝ × ℝ) (θ, φ) := v
  change mvfderiv (𝓡 2) ι (sphereAngleMap θ φ)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (fun p : ℝ × ℝ ↦ sphereAngleMap p.1 p.2) (θ, φ) v') = _
  rw [← mvfderiv_comp_apply (θ, φ) hcoe hΦ v', mvfderiv_apply_eq_mfderiv_apply, mfderiv_eq_fderiv]
  change fderiv ℝ (fun p : ℝ × ℝ ↦ (sphereAngleMap p.1 p.2 : ℝ³)) (θ, φ) v = _
  rw [(hasFDerivAt_coe_sphereAngleMap θ φ).fderiv]
  ext i
  fin_cases i <;> simp <;> ring

/-- Evaluating `TauCeti.sphereAreaForm` on the spherical coordinate tangent vectors
`d(sphereAngleMap)(∂_θ)` and `d(sphereAngleMap)(∂_φ)` gives `sin θ` identically. -/
theorem eval₂_sphereAreaForm_sphereAngleMap (θ φ : ℝ) :
    SmoothBundleForm.eval₂ TauCeti.sphereAreaForm (sphereAngleMap θ φ)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (fun p : ℝ × ℝ ↦ sphereAngleMap p.1 p.2) (θ, φ)
        ((1 : ℝ), (0 : ℝ)))
      (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (fun p : ℝ × ℝ ↦ sphereAngleMap p.1 p.2) (θ, φ)
        ((0 : ℝ), (1 : ℝ))) = Real.sin θ := by
  rw [TauCeti.eval₂_sphereAreaForm, mvfderiv_coe_sphereAngleMap, mvfderiv_coe_sphereAngleMap,
    coe_sphereAngleMap, ofLp_toLp, ofLp_toLp, ofLp_toLp]
  simp only [one_mul, zero_mul, sub_zero, add_zero, neg_zero, zero_sub, crossProduct]
  simp only [dotProduct, LinearMap.mk₂_apply, Fin.sum_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  calc
    _ = Real.sin θ * ((Real.sin θ) ^ 2 * ((Real.cos φ) ^ 2 + (Real.sin φ) ^ 2) +
          (Real.cos θ) ^ 2 * ((Real.cos φ) ^ 2 + (Real.sin φ) ^ 2)) := by ring
    _ = Real.sin θ := by
      rw [Real.cos_sq_add_sin_sq φ, mul_one, mul_one, Real.sin_sq_add_cos_sq θ, mul_one]

/-- Pullback of `TauCeti.sphereAreaForm` by `sphereAngleMap`: `ω = sin θ dθ ∧ dφ`. -/
theorem mpullback_sphereAngleMap_sphereAreaForm (θ φ : ℝ)
    (v w : TangentSpace 𝓘(ℝ, ℝ × ℝ) (θ, φ)) :
    SmoothBundleForm.eval₂
      (SmoothForm.mpullback (fun p : ℝ × ℝ ↦ sphereAngleMap p.1 p.2)
        contMDiff_sphereAngleMap TauCeti.sphereAreaForm)
      (θ, φ) v w = Real.sin θ * ((v : ℝ × ℝ).1 * (w : ℝ × ℝ).2 -
        (w : ℝ × ℝ).1 * (v : ℝ × ℝ).2) := by
  let D : TangentSpace 𝓘(ℝ, ℝ × ℝ) (θ, φ) →L[ℝ] TangentSpace (𝓡 2) (sphereAngleMap θ φ) :=
    mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (fun p : ℝ × ℝ ↦ sphereAngleMap p.1 p.2) (θ, φ)
  let e10 : TangentSpace 𝓘(ℝ, ℝ × ℝ) (θ, φ) := ((1 : ℝ), (0 : ℝ))
  let e01 : TangentSpace 𝓘(ℝ, ℝ × ℝ) (θ, φ) := ((0 : ℝ), (1 : ℝ))
  have hv : v = (v : ℝ × ℝ).1 • e10 + (v : ℝ × ℝ).2 • e01 := by
    change (v : ℝ × ℝ) =
      (v : ℝ × ℝ).1 • ((1 : ℝ), (0 : ℝ)) + (v : ℝ × ℝ).2 • ((0 : ℝ), (1 : ℝ))
    exact Prod.ext (by simp) (by simp)
  have hw : w = (w : ℝ × ℝ).1 • e10 + (w : ℝ × ℝ).2 • e01 := by
    change (w : ℝ × ℝ) =
      (w : ℝ × ℝ).1 • ((1 : ℝ), (0 : ℝ)) + (w : ℝ × ℝ).2 • ((0 : ℝ), (1 : ℝ))
    exact Prod.ext (by simp) (by simp)
  rw [SmoothForm.eval₂_mpullback]
  change SmoothBundleForm.eval₂ TauCeti.sphereAreaForm (sphereAngleMap θ φ) (D v) (D w) =
    Real.sin θ * ((v : ℝ × ℝ).1 * (w : ℝ × ℝ).2 - (w : ℝ × ℝ).1 * (v : ℝ × ℝ).2)
  conv_lhs => rw [hv, hw]
  rw [map_add, map_add, map_smul, map_smul, map_smul, map_smul,
    SmoothBundleForm.eval₂_add_left, SmoothBundleForm.eval₂_add_right,
    SmoothBundleForm.eval₂_add_right]
  simp only [SmoothBundleForm.eval₂_smul_left, SmoothBundleForm.eval₂_smul_right,
    SmoothBundleForm.eval₂_self]
  have h01 : SmoothBundleForm.eval₂ TauCeti.sphereAreaForm (sphereAngleMap θ φ)
      (D e10) (D e01) = Real.sin θ :=
    eval₂_sphereAreaForm_sphereAngleMap θ φ
  have h10 : SmoothBundleForm.eval₂ TauCeti.sphereAreaForm (sphereAngleMap θ φ)
      (D e01) (D e10) = -Real.sin θ := by
    rw [SmoothBundleForm.eval₂_swap, h01]
  rw [h01, h10]
  ring

/-- Surjectivity of the spherical coordinate chart on `[0, π] × [0, 2π]`. -/
theorem exists_sphereAngleMap_eq (x : S²) :
    ∃ θ ∈ Set.Icc 0 Real.pi, ∃ φ ∈ Set.Icc 0 (2 * Real.pi), sphereAngleMap θ φ = x := by
  let θ := Real.arccos (sphereCoordObs 2 x)
  have hsum :
      (sphereCoordObs 0 x) ^ 2 + (sphereCoordObs 1 x) ^ 2 + (sphereCoordObs 2 x) ^ 2 = 1 := by
    simpa [Fin.sum_univ_three] using sum_sq_sphereCoordObs x
  have h2_le : |sphereCoordObs 2 x| ≤ 1 := by
    rw [← sq_le_one_iff_abs_le_one]
    nlinarith [sq_nonneg (sphereCoordObs 0 x), sq_nonneg (sphereCoordObs 1 x)]
  have hθ_mem : θ ∈ Set.Icc 0 Real.pi :=
    ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
  have hcosθ : Real.cos θ = sphereCoordObs 2 x :=
    Real.cos_arccos (abs_le.mp h2_le).1 (abs_le.mp h2_le).2
  have hsinθ_sq : (Real.sin θ) ^ 2 = (sphereCoordObs 0 x) ^ 2 + (sphereCoordObs 1 x) ^ 2 := by
    have htrig := Real.sin_sq_add_cos_sq θ
    rw [hcosθ] at htrig
    linarith [htrig, hsum]
  by_cases hs0 : Real.sin θ = 0
  · have hs0' : (sphereCoordObs 0 x) ^ 2 + (sphereCoordObs 1 x) ^ 2 = 0 := by
      rw [← hsinθ_sq, hs0, zero_pow two_ne_zero]
    have hx0 : sphereCoordObs 0 x = 0 := by
      nlinarith [sq_nonneg (sphereCoordObs 0 x), sq_nonneg (sphereCoordObs 1 x)]
    have hx1 : sphereCoordObs 1 x = 0 := by
      nlinarith [sq_nonneg (sphereCoordObs 0 x), sq_nonneg (sphereCoordObs 1 x)]
    refine ⟨θ, hθ_mem, 0, ⟨le_rfl, by positivity⟩, Subtype.ext ?_⟩
    apply WithLp.ofLp_injective
    ext i
    fin_cases i
    · simp [hs0, ← sphereCoordObs_apply, hx0]
    · simp [hs0, ← sphereCoordObs_apply, hx1]
    · simp [hcosθ, sphereCoordObs_apply]
  · let u : ℝ := sphereCoordObs 0 x / Real.sin θ
    let v : ℝ := sphereCoordObs 1 x / Real.sin θ
    have huv : u ^ 2 + v ^ 2 = 1 := by
      dsimp only [u, v]
      rw [div_pow, div_pow, ← add_div, ← hsinθ_sq, div_self (pow_ne_zero 2 hs0)]
    let z : ℂ := ⟨u, v⟩
    have hz_norm : ‖z‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg z) zero_le_one, Complex.sq_norm, Complex.normSq_apply]
      simpa [z, sq] using huv
    have hz_ne : z ≠ 0 := fun h ↦ by simp [h] at hz_norm
    have hcos_arg : Real.cos (Complex.arg z) = u := by
      simpa [z, hz_norm] using Complex.cos_arg hz_ne
    have hsin_arg : Real.sin (Complex.arg z) = v := by
      simpa [z, hz_norm] using Complex.sin_arg z
    let φ : ℝ := if 0 ≤ Complex.arg z then Complex.arg z else Complex.arg z + 2 * Real.pi
    have hφ_mem : φ ∈ Set.Icc 0 (2 * Real.pi) := by
      have harg_gt : -Real.pi < Complex.arg z := Complex.neg_pi_lt_arg z
      have harg_le : Complex.arg z ≤ Real.pi := Complex.arg_le_pi z
      dsimp only [φ]
      split_ifs with harg
      · exact ⟨harg, by linarith [Real.pi_pos]⟩
      · exact ⟨by linarith, by linarith⟩
    have hcosφ : Real.cos φ = u := by
      dsimp only [φ]
      split_ifs
      · exact hcos_arg
      · rw [Real.cos_add_two_pi, hcos_arg]
    have hsinφ : Real.sin φ = v := by
      dsimp only [φ]
      split_ifs
      · exact hsin_arg
      · rw [Real.sin_add_two_pi, hsin_arg]
    refine ⟨θ, hθ_mem, φ, hφ_mem, Subtype.ext ?_⟩
    apply WithLp.ofLp_injective
    ext i
    fin_cases i
    · simp [hcosφ, u, mul_div_cancel₀ _ hs0, sphereCoordObs_apply]
    · simp [hsinφ, v, mul_div_cancel₀ _ hs0, sphereCoordObs_apply]
    · simp [hcosθ, sphereCoordObs_apply]

end SphereSymplecticAndObservables

/-! ### Hamiltonian vector fields on the two-sphere -/

section SphereHamiltonianVectorFields

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "S²" => Metric.sphere (0 : ℝ³) 1
local notation "ι" => ((↑) : S² → ℝ³)

/-- The Hamiltonian vector fields `ξ_0, ξ_1, ξ_2` on `S²` generated by the global coordinate
observables `x_0, x_1, x_2` under the convention `ξ_j ⌟ ω = -dx_j`. -/
def sphereHamVF (j : Fin 3) : (x : S²) → TangentSpace (𝓡 2) x :=
  paperHamVF TauCeti.sphereAreaForm (sphereCoordObs j)

/-- Definitional expansion of `sphereHamVF`. -/
theorem sphereHamVF_def (j : Fin 3) :
    sphereHamVF j = paperHamVF TauCeti.sphereAreaForm (sphereCoordObs j) :=
  (rfl)

/-- Pointwise evaluation of `sphereHamVF`. -/
@[simp]
theorem sphereHamVF_apply (j : Fin 3) (x : S²) :
    sphereHamVF j x = paperHamVF TauCeti.sphereAreaForm (sphereCoordObs j) x :=
  (rfl)

/-- Each vector field `sphereHamVF j` is smooth on `S²`. -/
theorem contMDiff_sphereHamVF (j : Fin 3) :
    ContMDiff (𝓡 2) (𝓡 2).tangent ∞ (T% (sphereHamVF j)) :=
  contMDiff_paperHamVF TauCeti.isSymplectic_sphereAreaForm.isNondegenerate le_rfl
    (contMDiff_sphereCoordObs j)

/-- Ambient formula for `sphereHamVF j`: in `ℝ³`, `ξ_j(x) = -(e_j × x) = x × e_j`. -/
theorem mvfderiv_sphereHamVF (j : Fin 3) (x : S²) :
    mvfderiv (𝓡 2) ι x (sphereHamVF j x) =
      WithLp.toLp 2 (-(Pi.single j (1 : ℝ) ⨯₃ WithLp.ofLp (x : ℝ³))) := by
  have hobs : sphereCoordObs j = fun y : S² ↦ WithLp.ofLp (y : ℝ³) ⬝ᵥ Pi.single j 1 :=
    funext (sphereCoordObs_eq_dotProduct j)
  rw [sphereHamVF_apply, paperHamVF_apply, hobs, map_neg,
    TauCeti.mvfderiv_hamiltonianVectorField_sphereAreaForm]
  rfl

/-- Ambient coordinates of `sphereHamVF 0`: `(0, x_2, -x_1)`. -/
theorem mvfderiv_sphereHamVF_zero (x : S²) :
    mvfderiv (𝓡 2) ι x (sphereHamVF 0 x) =
      WithLp.toLp 2 ![0, sphereCoordObs 2 x, -sphereCoordObs 1 x] := by
  rw [mvfderiv_sphereHamVF]
  ext i
  fin_cases i <;> simp [crossProduct, sphereCoordObs_apply]

/-- Ambient coordinates of `sphereHamVF 1`: `(-x_2, 0, x_0)`. -/
theorem mvfderiv_sphereHamVF_one (x : S²) :
    mvfderiv (𝓡 2) ι x (sphereHamVF 1 x) =
      WithLp.toLp 2 ![-sphereCoordObs 2 x, 0, sphereCoordObs 0 x] := by
  rw [mvfderiv_sphereHamVF]
  ext i
  fin_cases i <;> simp [crossProduct, sphereCoordObs_apply]

/-- Ambient coordinates of `sphereHamVF 2`: `(x_1, -x_0, 0)`. -/
theorem mvfderiv_sphereHamVF_two (x : S²) :
    mvfderiv (𝓡 2) ι x (sphereHamVF 2 x) =
      WithLp.toLp 2 ![sphereCoordObs 1 x, -sphereCoordObs 0 x, 0] := by
  rw [mvfderiv_sphereHamVF]
  ext i
  fin_cases i <;> simp [crossProduct, sphereCoordObs_apply]

/-- Identification of `sphereHamVF j` with the infinitesimal rotation action of `-e_j`. -/
theorem sphereHamVF_eq_sphereRotationAction (j : Fin 3) (x : S²) :
    sphereHamVF j x =
      TauCeti.sphereRotationAction (TauCeti.soThreeEquiv ℝ (-Pi.single j 1)) x := by
  apply injective_mvfderiv_subtypeVal_sphere x
  rw [mvfderiv_sphereHamVF, TauCeti.mvfderiv_sphereRotationAction_apply, TauCeti.coe_soThreeEquiv,
    TauCeti.crossProductMatrix_mulVec, LinearMap.map_neg]
  rfl

/-- Spherical coordinate expression for `ξ_0 = sin φ ∂_θ + cot θ cos φ ∂_φ` on `0 < θ < π`. -/
theorem sphereAngleMap_pushforward_sphereHamVF_zero {θ : ℝ} (hθ₀ : 0 < θ) (hθπ : θ < Real.pi)
    (φ : ℝ) :
    mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (fun p : ℝ × ℝ ↦ sphereAngleMap p.1 p.2) (θ, φ)
        (Real.sin φ, Real.cot θ * Real.cos φ) =
      sphereHamVF 0 (sphereAngleMap θ φ) := by
  have hsin : Real.sin θ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hθ₀ hθπ).ne'
  have hcot : Real.sin θ * Real.cot θ = Real.cos θ := by
    rw [Real.cot_eq_cos_div_sin, mul_div_cancel₀ _ hsin]
  apply injective_mvfderiv_subtypeVal_sphere (sphereAngleMap θ φ)
  rw [mvfderiv_coe_sphereAngleMap, mvfderiv_sphereHamVF_zero]
  ext i
  fin_cases i
  · calc
      Real.sin φ * (Real.cos θ * Real.cos φ) -
          Real.cot θ * Real.cos φ * (Real.sin θ * Real.sin φ)
        = Real.cos φ * Real.sin φ * (Real.cos θ - Real.sin θ * Real.cot θ) := by ring
      _ = 0 := by rw [hcot, sub_self, mul_zero]
  · simp only [sphereCoordObs_two_sphereAngleMap]
    calc
      Real.sin φ * (Real.cos θ * Real.sin φ) +
          Real.cot θ * Real.cos φ * (Real.sin θ * Real.cos φ)
        = (Real.sin φ) ^ 2 * Real.cos θ +
            (Real.cos φ) ^ 2 * (Real.sin θ * Real.cot θ) := by ring
      _ = ((Real.cos φ) ^ 2 + (Real.sin φ) ^ 2) * Real.cos θ := by rw [hcot]; ring
      _ = Real.cos θ := by rw [Real.cos_sq_add_sin_sq φ, one_mul]
  · simp
    ring

/-- Spherical coordinate expression for `ξ_1 = -cos φ ∂_θ + cot θ sin φ ∂_φ` on `0 < θ < π`. -/
theorem sphereAngleMap_pushforward_sphereHamVF_one {θ : ℝ} (hθ₀ : 0 < θ) (hθπ : θ < Real.pi)
    (φ : ℝ) :
    mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (fun p : ℝ × ℝ ↦ sphereAngleMap p.1 p.2) (θ, φ)
        (-Real.cos φ, Real.cot θ * Real.sin φ) =
      sphereHamVF 1 (sphereAngleMap θ φ) := by
  have hsin : Real.sin θ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hθ₀ hθπ).ne'
  have hcot : Real.sin θ * Real.cot θ = Real.cos θ := by
    rw [Real.cot_eq_cos_div_sin, mul_div_cancel₀ _ hsin]
  apply injective_mvfderiv_subtypeVal_sphere (sphereAngleMap θ φ)
  rw [mvfderiv_coe_sphereAngleMap, mvfderiv_sphereHamVF_one]
  ext i
  fin_cases i
  · simp only [sphereCoordObs_two_sphereAngleMap]
    calc
      -Real.cos φ * (Real.cos θ * Real.cos φ) -
          Real.cot θ * Real.sin φ * (Real.sin θ * Real.sin φ)
        = -((Real.cos φ) ^ 2 * Real.cos θ +
            (Real.sin φ) ^ 2 * (Real.sin θ * Real.cot θ)) := by ring
      _ = -(((Real.cos φ) ^ 2 + (Real.sin φ) ^ 2) * Real.cos θ) := by rw [hcot]; ring
      _ = -Real.cos θ := by rw [Real.cos_sq_add_sin_sq φ, one_mul]
  · calc
      -Real.cos φ * (Real.cos θ * Real.sin φ) +
          Real.cot θ * Real.sin φ * (Real.sin θ * Real.cos φ)
        = Real.cos φ * Real.sin φ * (Real.sin θ * Real.cot θ - Real.cos θ) := by ring
      _ = 0 := by rw [hcot, sub_self, mul_zero]
  · simp
    ring

/-- Spherical coordinate expression for `ξ_2 = -∂_φ`. -/
theorem sphereAngleMap_pushforward_sphereHamVF_two (θ φ : ℝ) :
    mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (fun p : ℝ × ℝ ↦ sphereAngleMap p.1 p.2) (θ, φ)
        ((0 : ℝ), (-1 : ℝ)) =
      sphereHamVF 2 (sphereAngleMap θ φ) := by
  apply injective_mvfderiv_subtypeVal_sphere (sphereAngleMap θ φ)
  rw [mvfderiv_coe_sphereAngleMap, mvfderiv_sphereHamVF_two]
  ext i
  fin_cases i <;> simp

end SphereHamiltonianVectorFields

/-! ### Lie bracket, Poisson bracket, and sign erratum -/

section BracketsAndErratum

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "S²" => Metric.sphere (0 : ℝ³) 1
local notation "ι" => ((↑) : S² → ℝ³)

/-- The three-dimensional Levi-Civita symbol `ε_{jkl} = (e_j × e_k)_l`. -/
def leviCivita3 (j k l : Fin 3) : ℝ :=
  (Pi.single j (1 : ℝ) ⨯₃ Pi.single k 1) l

/-- Definitional expansion of `leviCivita3`. -/
theorem leviCivita3_def (j k l : Fin 3) :
    leviCivita3 j k l = (Pi.single j (1 : ℝ) ⨯₃ Pi.single k 1) l :=
  (rfl)

/-- Evaluation of `leviCivita3`. -/
@[simp]
theorem leviCivita3_apply (j k l : Fin 3) :
    leviCivita3 j k l = (Pi.single j (1 : ℝ) ⨯₃ Pi.single k 1) l :=
  (rfl)

/-- Antisymmetry in the first two indices: `ε_{kjl} = -ε_{jkl}`. -/
theorem leviCivita3_swap_left (j k l : Fin 3) :
    leviCivita3 k j l = -leviCivita3 j k l := by
  rw [leviCivita3_apply, leviCivita3_apply, ← cross_anticomm (Pi.single j 1)]
  rfl

/-- Antisymmetry in the last two indices: `ε_{jlk} = -ε_{jkl}`. -/
theorem leviCivita3_swap_right (j k l : Fin 3) :
    leviCivita3 j l k = -leviCivita3 j k l := by
  fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [leviCivita3_apply, crossProduct]

/-- Cyclic positive values of `leviCivita3`: `ε_{012} = 1`. -/
theorem leviCivita3_zero_one_two : leviCivita3 0 1 2 = 1 := by
  simp [leviCivita3_apply, crossProduct]

/-- Cyclic positive values of `leviCivita3`: `ε_{120} = 1`. -/
theorem leviCivita3_one_two_zero : leviCivita3 1 2 0 = 1 := by
  simp [leviCivita3_apply, crossProduct]

/-- Cyclic positive values of `leviCivita3`: `ε_{201} = 1`. -/
theorem leviCivita3_two_zero_one : leviCivita3 2 0 1 = 1 := by
  simp [leviCivita3_apply, crossProduct]

/-- Cross product of basis vectors expanded via `leviCivita3`. -/
theorem cross_single_eq_sum (j k : Fin 3) :
    Pi.single j (1 : ℝ) ⨯₃ Pi.single k 1 = ∑ l : Fin 3, leviCivita3 j k l • Pi.single l 1 := by
  ext m
  simp [leviCivita3_apply, Finset.sum_apply, Pi.smul_apply, Pi.single_apply]

private theorem paperHamVF_height_linear (c : Fin 3 → ℝ) (x : S²) :
    paperHamVF TauCeti.sphereAreaForm (fun y : S² ↦ ∑ l : Fin 3, c l * sphereCoordObs l y) x =
      ∑ l : Fin 3, c l • sphereHamVF l x := by
  have hfun : (fun y : S² ↦ ∑ l : Fin 3, c l * sphereCoordObs l y) =
      fun y : S² ↦ WithLp.ofLp (y : ℝ³) ⬝ᵥ c := by
    funext y
    simp [dotProduct, Fin.sum_univ_three, sphereCoordObs_apply, mul_comm]
  apply injective_mvfderiv_subtypeVal_sphere x
  rw [paperHamVF_apply, hfun, map_neg, TauCeti.mvfderiv_hamiltonianVectorField_sphereAreaForm,
    map_sum]
  simp_rw [map_smul, mvfderiv_sphereHamVF]
  apply WithLp.ofLp_injective
  ext i
  fin_cases i <;>
    simp [crossProduct, Fin.sum_univ_three] <;> ring

/-- General `so(3)` Lie bracket relation `[ξ_j, ξ_k] = ∑_l ε_{jkl} ξ_l`. -/
theorem mlieBracket_sphereHamVF (j k : Fin 3) (x : S²) :
    VectorField.mlieBracket (𝓡 2) (sphereHamVF j) (sphereHamVF k) x =
      ∑ l : Fin 3, leviCivita3 j k l • sphereHamVF l x := by
  have hcomm := mlieBracket_paperHamVF TauCeti.isSymplectic_sphereAreaForm.isClosed
    TauCeti.isSymplectic_sphereAreaForm.isNondegenerate
    ((contMDiff_sphereCoordObs j).of_le (by simp))
    ((contMDiff_sphereCoordObs k).of_le (by simp))
  have hj : sphereCoordObs j = fun z : S² ↦ WithLp.ofLp (z : ℝ³) ⬝ᵥ Pi.single j 1 :=
    funext (sphereCoordObs_eq_dotProduct j)
  have hk : sphereCoordObs k = fun z : S² ↦ WithLp.ofLp (z : ℝ³) ⬝ᵥ Pi.single k 1 :=
    funext (sphereCoordObs_eq_dotProduct k)
  have hpb : paperPoissonBracket TauCeti.sphereAreaForm (sphereCoordObs j) (sphereCoordObs k) =
      fun y : S² ↦ ∑ l : Fin 3, leviCivita3 j k l * sphereCoordObs l y := by
    funext y
    rw [paperPoissonBracket_eq_poissonBracket, hj, hk, TauCeti.sphereAreaForm_poissonBracket]
    simp only [cross_single_eq_sum, dotProduct_sum, dotProduct_smul, smul_eq_mul,
      dotProduct_single, mul_one, sphereCoordObs_apply]
  change VectorField.mlieBracket (𝓡 2)
      (paperHamVF TauCeti.sphereAreaForm (sphereCoordObs j))
      (paperHamVF TauCeti.sphereAreaForm (sphereCoordObs k)) x = _
  rw [hcomm, hpb, paperHamVF_height_linear]

/-- Cyclic Lie bracket `[ξ_0, ξ_1] = ξ_2`. -/
theorem mlieBracket_sphereHamVF_zero_one :
    VectorField.mlieBracket (𝓡 2) (sphereHamVF 0) (sphereHamVF 1) = sphereHamVF 2 := by
  funext x
  rw [mlieBracket_sphereHamVF, Fin.sum_univ_three]
  simp [leviCivita3_apply, crossProduct]

/-- Cyclic Lie bracket `[ξ_1, ξ_2] = ξ_0`. -/
theorem mlieBracket_sphereHamVF_one_two :
    VectorField.mlieBracket (𝓡 2) (sphereHamVF 1) (sphereHamVF 2) = sphereHamVF 0 := by
  funext x
  rw [mlieBracket_sphereHamVF, Fin.sum_univ_three]
  simp [leviCivita3_apply, crossProduct]

/-- Cyclic Lie bracket `[ξ_2, ξ_0] = ξ_1`. -/
theorem mlieBracket_sphereHamVF_two_zero :
    VectorField.mlieBracket (𝓡 2) (sphereHamVF 2) (sphereHamVF 0) = sphereHamVF 1 := by
  funext x
  rw [mlieBracket_sphereHamVF, Fin.sum_univ_three]
  simp [leviCivita3_apply, crossProduct]

/-- Self-commutator vanishes: `[ξ_j, ξ_j] = 0`. -/
theorem mlieBracket_sphereHamVF_self (j : Fin 3) :
    VectorField.mlieBracket (𝓡 2) (sphereHamVF j) (sphereHamVF j) = 0 :=
  VectorField.mlieBracket_self

/-- Antisymmetry of the Hamiltonian vector field bracket: `[ξ_j, ξ_k] = -[ξ_k, ξ_j]`. -/
theorem mlieBracket_sphereHamVF_swap (j k : Fin 3) :
    VectorField.mlieBracket (𝓡 2) (sphereHamVF j) (sphereHamVF k) =
      -VectorField.mlieBracket (𝓡 2) (sphereHamVF k) (sphereHamVF j) := by
  funext x
  rw [Pi.neg_apply, VectorField.mlieBracket_swap_apply]

/-- Repaired Poisson bracket algebra on `S²`: `{x_j, x_k} = +∑_l ε_{jkl} x_l`. -/
theorem paperPoissonBracket_sphereCoordObs (j k : Fin 3) (x : S²) :
    paperPoissonBracket TauCeti.sphereAreaForm (sphereCoordObs j) (sphereCoordObs k) x =
      ∑ l : Fin 3, leviCivita3 j k l * sphereCoordObs l x := by
  have hj : sphereCoordObs j = fun y : S² ↦ WithLp.ofLp (y : ℝ³) ⬝ᵥ Pi.single j 1 :=
    funext (sphereCoordObs_eq_dotProduct j)
  have hk : sphereCoordObs k = fun y : S² ↦ WithLp.ofLp (y : ℝ³) ⬝ᵥ Pi.single k 1 :=
    funext (sphereCoordObs_eq_dotProduct k)
  rw [paperPoissonBracket_eq_poissonBracket, hj, hk, TauCeti.sphereAreaForm_poissonBracket,
    cross_single_eq_sum]
  simp [dotProduct_sum, dotProduct_smul, smul_eq_mul, dotProduct_single, sphereCoordObs_apply]

/-- Repaired cyclic Poisson bracket `{x_0, x_1} = x_2`. -/
theorem paperPoissonBracket_sphereCoordObs_zero_one (x : S²) :
    paperPoissonBracket TauCeti.sphereAreaForm (sphereCoordObs 0) (sphereCoordObs 1) x =
      sphereCoordObs 2 x := by
  rw [paperPoissonBracket_sphereCoordObs, Fin.sum_univ_three]
  simp [leviCivita3_apply, crossProduct]

/-- Repaired cyclic Poisson bracket `{x_1, x_2} = x_0`. -/
theorem paperPoissonBracket_sphereCoordObs_one_two (x : S²) :
    paperPoissonBracket TauCeti.sphereAreaForm (sphereCoordObs 1) (sphereCoordObs 2) x =
      sphereCoordObs 0 x := by
  rw [paperPoissonBracket_sphereCoordObs, Fin.sum_univ_three]
  simp [leviCivita3_apply, crossProduct]

/-- Repaired cyclic Poisson bracket `{x_2, x_0} = x_1`. -/
theorem paperPoissonBracket_sphereCoordObs_two_zero (x : S²) :
    paperPoissonBracket TauCeti.sphereAreaForm (sphereCoordObs 2) (sphereCoordObs 0) x =
      sphereCoordObs 1 x := by
  rw [paperPoissonBracket_sphereCoordObs, Fin.sum_univ_three]
  simp [leviCivita3_apply, crossProduct]

/-- Self Poisson bracket vanishes: `{x_j, x_j} = 0`. -/
theorem paperPoissonBracket_sphereCoordObs_self (j : Fin 3) (x : S²) :
    paperPoissonBracket TauCeti.sphereAreaForm (sphereCoordObs j) (sphereCoordObs j) x = 0 := by
  rw [paperPoissonBracket_eq_poissonBracket, SmoothTwoForm.poissonBracket_self]

/-- The north pole `(0, 0, 1)` lies on `S²`. -/
theorem northPole_mem_sphere :
    WithLp.toLp 2 ![(0 : ℝ), 0, 1] ∈ S² := by
  rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
    EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  norm_num

/-- The north pole `(0, 0, 1) ∈ S²`. -/
def northPole : S² :=
  ⟨WithLp.toLp 2 ![0, 0, 1], northPole_mem_sphere⟩

/-- Definitional expansion of `northPole`. -/
theorem northPole_def :
    northPole = ⟨WithLp.toLp 2 ![0, 0, 1], northPole_mem_sphere⟩ :=
  (rfl)

/-- Ambient coordinates of `northPole`. -/
@[simp]
theorem coe_northPole : (northPole : ℝ³) = WithLp.toLp 2 ![0, 0, 1] :=
  (rfl)

/-- Counterexample refuting the paper's stated sign `{x_j, x_k} = -ε_{jkl} x_l` at the north
pole `(0, 0, 1)`: `{x_0, x_1}(N) = 1 ≠ -1 = -x_2(N)`. -/
theorem erratum_pb1_sign_counterexample :
    paperPoissonBracket TauCeti.sphereAreaForm (sphereCoordObs 0) (sphereCoordObs 1) northPole =
        1 ∧
      -(sphereCoordObs 2 northPole) = -1 ∧
      paperPoissonBracket TauCeti.sphereAreaForm (sphereCoordObs 0) (sphereCoordObs 1) northPole ≠
        -(sphereCoordObs 2 northPole) := by
  have h1 : paperPoissonBracket TauCeti.sphereAreaForm (sphereCoordObs 0) (sphereCoordObs 1)
      northPole = 1 := by
    rw [paperPoissonBracket_sphereCoordObs_zero_one, sphereCoordObs_apply, coe_northPole,
      ofLp_toLp]
    rfl
  have h2 : -(sphereCoordObs 2 northPole) = -1 := by
    rw [sphereCoordObs_apply, coe_northPole, ofLp_toLp]
    norm_num
  exact ⟨h1, h2, by rw [h1, h2]; norm_num⟩

/-- Basis generators of `so(3)` satisfy `[J_j, J_k] = ∑_l ε_{jkl} J_l` via
`TauCeti.soThreeEquiv`. -/
theorem lie_soThreeEquiv_single (j k : Fin 3) :
    ⁅TauCeti.soThreeEquiv ℝ (Pi.single j 1), TauCeti.soThreeEquiv ℝ (Pi.single k 1)⁆ =
      ∑ l : Fin 3, leviCivita3 j k l • TauCeti.soThreeEquiv ℝ (Pi.single l 1) := by
  rw [TauCeti.lie_soThreeEquiv, cross_single_eq_sum, map_sum]
  simp_rw [map_smul]

end BracketsAndErratum

/-! ### Transitive `SO(3)` action and integral curves -/

section GroupActionAndIntegralCurves

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "S²" => Metric.sphere (0 : ℝ³) 1
local notation "ι" => ((↑) : S² → ℝ³)

attribute [local instance] Matrix.linftyOpTopologicalSpace Matrix.linftyOpContinuousStar
open scoped Matrix.Norms.Operator

/-- Action of `R ∈ SO(3)` on `S²` by matrix-vector multiplication in `ℝ³`. -/
def so3SphereAct (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (x : S²) : S² :=
  (Matrix.UnitaryGroup.toLinearIsometryEquiv ⟨R.1, R.2.1⟩).unitSphereEquiv x

/-- Definitional expansion of `so3SphereAct`. -/
theorem so3SphereAct_def (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (x : S²) :
    so3SphereAct R x =
      (Matrix.UnitaryGroup.toLinearIsometryEquiv ⟨R.1, R.2.1⟩).unitSphereEquiv x :=
  (rfl)

/-- Ambient coordinates of `so3SphereAct R x` are `R *ᵥ x`. -/
@[simp]
theorem coe_so3SphereAct (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (x : S²) :
    (so3SphereAct R x : ℝ³) = WithLp.toLp 2 (R.1 *ᵥ WithLp.ofLp (x : ℝ³)) := by
  rw [so3SphereAct_def, LinearIsometryEquiv.coe_unitSphereEquiv_apply,
    Matrix.UnitaryGroup.toLinearIsometryEquiv_apply]

/-- Identity of `SO(3)` acts trivially on `S²`. -/
@[simp]
theorem so3SphereAct_one (x : S²) : so3SphereAct 1 x = x := by
  apply Subtype.ext
  rw [coe_so3SphereAct]
  simp

/-- Multiplication in `SO(3)` composes the action on `S²`. -/
theorem so3SphereAct_mul (R₁ R₂ : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (x : S²) :
    so3SphereAct (R₁ * R₂) x = so3SphereAct R₁ (so3SphereAct R₂ x) := by
  apply Subtype.ext
  simp [coe_so3SphereAct, Matrix.mulVec_mulVec]

/-- Each `R ∈ SO(3)` acts on `S²` by an isometry. -/
theorem isometry_so3SphereAct (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    Isometry (so3SphereAct R) := by
  rw [show so3SphereAct R =
      (Matrix.UnitaryGroup.toLinearIsometryEquiv ⟨R.1, R.2.1⟩).unitSphereEquiv from
    funext (so3SphereAct_def R)]
  exact (Matrix.UnitaryGroup.toLinearIsometryEquiv ⟨R.1, R.2.1⟩).isometry_unitSphereEquiv

/-- Each `R ∈ SO(3)` acts on `S²` smoothly. -/
theorem contMDiff_so3SphereAct (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    ContMDiff (𝓡 2) (𝓡 2) ∞ (so3SphereAct R) := by
  rw [show so3SphereAct R =
      (Matrix.UnitaryGroup.toLinearIsometryEquiv ⟨R.1, R.2.1⟩).unitSphereEquiv from
    funext (so3SphereAct_def R)]
  exact (Matrix.UnitaryGroup.toLinearIsometryEquiv ⟨R.1, R.2.1⟩).contMDiff_unitSphereEquiv

/-- `SO(3)` acts on `S²` by symplectomorphisms preserving `TauCeti.sphereAreaForm`. -/
theorem mpullback_so3SphereAct_sphereAreaForm (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    SmoothForm.mpullback (so3SphereAct R) (contMDiff_so3SphereAct R)
        TauCeti.sphereAreaForm =
      TauCeti.sphereAreaForm := by
  let U := Matrix.UnitaryGroup.toLinearIsometryEquiv ⟨R.1, R.2.1⟩
  have hact : so3SphereAct R = U.unitSphereEquiv := funext (so3SphereAct_def R)
  have hmv (x : S²) (v : TangentSpace (𝓡 2) x) :
      WithLp.ofLp (mvfderiv (𝓡 2) ι (so3SphereAct R x)
          (mfderiv (𝓡 2) (𝓡 2) (so3SphereAct R) x v)) =
        R.1 *ᵥ WithLp.ofLp (mvfderiv (𝓡 2) ι x v) := by
    have hmvU :=
      LinearIsometryEquiv.mvfderiv_coe_sphere_unitSphereEquiv (n := 2) (k := 2) U x v
    rw [hact, hmvU]
    simp only [U, Matrix.UnitaryGroup.toLinearIsometryEquiv_apply, ofLp_toLp]
  have hdot (u v : Fin 3 → ℝ) : (R.1 *ᵥ u) ⬝ᵥ (R.1 *ᵥ v) = u ⬝ᵥ v := by
    have horth : R.1ᵀ * R.1 = 1 :=
      (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp R.2.1
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, horth,
      Matrix.one_mulVec]
  refine Subtype.ext (funext fun x ↦ ContinuousAlternatingMap.ext fun v ↦ ?_)
  have hv : v = ![v 0, v 1] := by
    ext i
    fin_cases i <;> rfl
  rw [hv, ← SmoothBundleForm.eval₂_apply _ x (v 0) (v 1),
    ← SmoothBundleForm.eval₂_apply TauCeti.sphereAreaForm x (v 0) (v 1),
    SmoothForm.eval₂_mpullback, TauCeti.eval₂_sphereAreaForm,
    TauCeti.eval₂_sphereAreaForm, coe_so3SphereAct, ofLp_toLp, hmv x (v 0), hmv x (v 1),
    Matrix.mulVec_cross_mulVec_of_mem_specialOrthogonalGroup R.2, hdot]

private def reflXMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  !![-1, 0, 0; 0, 1, 0; 0, 0, 1]

private theorem reflXMatrix_mem_orthogonal :
    reflXMatrix ∈ Matrix.orthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [reflXMatrix, Matrix.mul_apply, Fin.sum_univ_three]

private theorem reflXMatrix_det : reflXMatrix.det = -1 := by
  rw [reflXMatrix, Matrix.det_fin_three]
  norm_num

private theorem reflXMatrix_mulVec_northPole :
    reflXMatrix *ᵥ WithLp.ofLp (northPole : ℝ³) = WithLp.ofLp (northPole : ℝ³) := by
  ext i
  fin_cases i <;> simp [reflXMatrix, northPole, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

private theorem exists_so3_map_northPole (x : S²) :
    ∃ R : Matrix.specialOrthogonalGroup (Fin 3) ℝ, so3SphereAct R northPole = x := by
  obtain ⟨U, hU⟩ :=
    (LinearIsometryEquiv.isPretransitive_unitSphere (𝕜 := ℝ)).exists_smul_eq northPole x
  obtain ⟨A, hA⟩ :=
    Matrix.UnitaryGroup.toLinearIsometryEquiv_surjective U
  have hAx : WithLp.toLp 2 (A.1 *ᵥ WithLp.ofLp (northPole : ℝ³)) = (x : ℝ³) := by
    have hU' := congrArg (fun p : S² ↦ (p : ℝ³)) hU
    rw [LinearIsometryEquiv.coe_smul_unitSphere, ← hA,
      Matrix.UnitaryGroup.toLinearIsometryEquiv_apply] at hU'
    exact hU'
  have hdet : A.1.det = 1 ∨ A.1.det = -1 := by
    have hsq : A.1.det ^ 2 = 1 := by
      have h := congrArg Matrix.det ((Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp A.2)
      rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
      linarith [sq A.1.det]
    exact sq_eq_one_iff.mp hsq
  rcases hdet with h1 | hm1
  · refine ⟨⟨A.1, Matrix.mem_specialOrthogonalGroup_iff.mpr ⟨A.2, h1⟩⟩, Subtype.ext ?_⟩
    rw [coe_so3SphereAct]
    exact hAx
  · refine ⟨⟨A.1 * reflXMatrix, Matrix.mem_specialOrthogonalGroup_iff.mpr
      ⟨Submonoid.mul_mem _ A.2 reflXMatrix_mem_orthogonal,
        by rw [Matrix.det_mul, hm1, reflXMatrix_det]; norm_num⟩⟩, Subtype.ext ?_⟩
    rw [coe_so3SphereAct, ← Matrix.mulVec_mulVec, reflXMatrix_mulVec_northPole]
    exact hAx

/-- `SO(3)` acts transitively on `S²`. -/
theorem so3SphereAct_transitive (x y : S²) :
    ∃ R : Matrix.specialOrthogonalGroup (Fin 3) ℝ, so3SphereAct R x = y := by
  obtain ⟨Rx, hRx⟩ := exists_so3_map_northPole x
  obtain ⟨Ry, hRy⟩ := exists_so3_map_northPole y
  refine ⟨Ry * Rx⁻¹, ?_⟩
  rw [← hRx, ← so3SphereAct_mul, mul_assoc, inv_mul_cancel, mul_one, hRy]

/-- `SU(2)` acts transitively on `S²` via the double cover `TauCeti.SU2.toSO3`. -/
theorem su2SphereAct_transitive (x y : S²) :
    ∃ g : TauCeti.SU2, so3SphereAct (TauCeti.SU2.toSO3 g) x = y := by
  obtain ⟨R, hR⟩ := so3SphereAct_transitive x y
  obtain ⟨g, rfl⟩ := TauCeti.SU2.toSO3_surjective R
  exact ⟨g, hR⟩

/-- `SU(2)` preserves `TauCeti.sphereAreaForm` via `TauCeti.SU2.toSO3`. -/
theorem mpullback_su2_sphereAreaForm (g : TauCeti.SU2) :
    SmoothForm.mpullback (so3SphereAct (TauCeti.SU2.toSO3 g))
        (contMDiff_so3SphereAct (TauCeti.SU2.toSO3 g)) TauCeti.sphereAreaForm =
      TauCeti.sphereAreaForm :=
  mpullback_so3SphereAct_sphereAreaForm (TauCeti.SU2.toSO3 g)

/-- Infinitesimal `so(3)` generator associated with the Hamiltonian vector field `sphereHamVF j`:
`rotGen j = soThreeEquiv ℝ (-e_j)`. -/
def rotGen (j : Fin 3) : LieAlgebra.Orthogonal.so (Fin 3) ℝ :=
  TauCeti.soThreeEquiv ℝ (-Pi.single j 1)

/-- Definitional expansion of `rotGen`. -/
theorem rotGen_def (j : Fin 3) :
    rotGen j = TauCeti.soThreeEquiv ℝ (-Pi.single j 1) :=
  (rfl)

/-- Matrix action of `rotGen j` on `x : Fin 3 → ℝ` is `-(e_j × x)`. -/
@[simp]
theorem coe_rotGen_mulVec (j : Fin 3) (x : Fin 3 → ℝ) :
    (rotGen j : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ x = -(Pi.single j (1 : ℝ) ⨯₃ x) := by
  rw [rotGen_def, TauCeti.coe_soThreeEquiv, TauCeti.crossProductMatrix_mulVec, LinearMap.map_neg]
  rfl

/-- Exponential one-parameter subgroup `t ↦ exp(t • A)` in `SO(3)` for `A ∈ so(3)`. -/
def so3Exp (A : LieAlgebra.Orthogonal.so (Fin 3) ℝ) (t : ℝ) :
    Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  ⟨NormedSpace.exp (t • (A : Matrix (Fin 3) (Fin 3) ℝ)),
    Matrix.exp_mem_specialOrthogonalGroup_of_mem_so _ (Submodule.smul_mem _ t A.2)⟩

/-- Definitional expansion of `so3Exp`. -/
theorem so3Exp_def (A : LieAlgebra.Orthogonal.so (Fin 3) ℝ) (t : ℝ) :
    (so3Exp A t : Matrix (Fin 3) (Fin 3) ℝ) =
      NormedSpace.exp (t • (A : Matrix (Fin 3) (Fin 3) ℝ)) :=
  (rfl)

/-- At `t = 0`, `so3Exp A 0 = 1`. -/
@[simp]
theorem so3Exp_zero (A : LieAlgebra.Orthogonal.so (Fin 3) ℝ) : so3Exp A 0 = 1 := by
  apply Subtype.ext
  simp [so3Exp_def]

/-- Homomorphism property `so3Exp A (s + t) = so3Exp A s * so3Exp A t`. -/
theorem so3Exp_add (A : LieAlgebra.Orthogonal.so (Fin 3) ℝ) (s t : ℝ) :
    so3Exp A (s + t) = so3Exp A s * so3Exp A t := by
  apply Subtype.ext
  change (so3Exp A (s + t) : Matrix (Fin 3) (Fin 3) ℝ) =
    (so3Exp A s : Matrix (Fin 3) (Fin 3) ℝ) * (so3Exp A t : Matrix (Fin 3) (Fin 3) ℝ)
  rw [so3Exp_def, so3Exp_def, so3Exp_def, add_smul]
  exact NormedSpace.exp_add_of_commute (Commute.smul_left (Commute.smul_right rfl _) _)

/-- One-parameter rotation subgroup around axis `j` generating `sphereHamVF j`. -/
def rotAxis (j : Fin 3) (t : ℝ) : Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  so3Exp (rotGen j) t

/-- Definitional expansion of `rotAxis`. -/
theorem rotAxis_def (j : Fin 3) (t : ℝ) : rotAxis j t = so3Exp (rotGen j) t :=
  (rfl)

/-- At `t = 0`, `rotAxis j 0 = 1`. -/
@[simp]
theorem rotAxis_zero (j : Fin 3) : rotAxis j 0 = 1 :=
  so3Exp_zero (rotGen j)

/-- Group property `rotAxis j (s + t) = rotAxis j s * rotAxis j t`. -/
theorem rotAxis_add (j : Fin 3) (s t : ℝ) :
    rotAxis j (s + t) = rotAxis j s * rotAxis j t :=
  so3Exp_add (rotGen j) s t

/-- The orbit curve `t ↦ so3SphereAct (so3Exp A t) x` is a global integral curve of the
infinitesimal rotation field `TauCeti.sphereRotationAction A`. -/
theorem isMIntegralCurve_so3Exp (A : LieAlgebra.Orthogonal.so (Fin 3) ℝ) (x : S²) :
    IsMIntegralCurve (fun t ↦ so3SphereAct (so3Exp A t) x) (TauCeti.sphereRotationAction A) := by
  let γ : ℝ → S² := fun t ↦ so3SphereAct (so3Exp A t) x
  let L0 : Matrix (Fin 3) (Fin 3) ℝ →ₗ[ℝ] ℝ³ :=
    { toFun := fun M ↦ WithLp.toLp 2 (M *ᵥ WithLp.ofLp (x : ℝ³))
      map_add' := fun M N ↦ by ext i; simp [Matrix.add_mulVec]
      map_smul' := fun c M ↦ by ext i; simp [Matrix.smul_mulVec] }
  let L : Matrix (Fin 3) (Fin 3) ℝ →L[ℝ] ℝ³ := LinearMap.toContinuousLinearMap L0
  have hL_apply (M : Matrix (Fin 3) (Fin 3) ℝ) :
      L M = WithLp.toLp 2 (M *ᵥ WithLp.ofLp (x : ℝ³)) := rfl
  have hγ_coe (t : ℝ) :
      (γ t : ℝ³) = L (NormedSpace.exp (t • (A : Matrix (Fin 3) (Fin 3) ℝ))) := by
    rw [hL_apply]
    exact coe_so3SphereAct (so3Exp A t) x
  have hγ_smooth : ContMDiff 𝓘(ℝ) (𝓡 2) ∞ γ := by
    have hexp :
        ContDiff ℝ ∞ (fun t : ℝ ↦ NormedSpace.exp (t • (A : Matrix (Fin 3) (Fin 3) ℝ))) :=
      (TauCeti.contDiff_exp_smul (A : Matrix (Fin 3) (Fin 3) ℝ)).of_le (by simp)
    have hLexp : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℝ³) ∞
        (fun t : ℝ ↦ L (NormedSpace.exp (t • (A : Matrix (Fin 3) (Fin 3) ℝ)))) :=
      (L.contDiff.comp hexp).contMDiff
    have hmem : ∀ t, L (NormedSpace.exp (t • (A : Matrix (Fin 3) (Fin 3) ℝ))) ∈ S² := fun t ↦ by
      rw [← hγ_coe t]
      exact (γ t).2
    refine (hLexp.codRestrict_sphere (n := 2) hmem).congr fun t ↦ Subtype.ext ?_
    exact hγ_coe t
  intro t
  have hmd : MDifferentiableAt 𝓘(ℝ) (𝓡 2) γ t :=
    (hγ_smooth t).mdifferentiableAt (by simp)
  have hcoe : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℝ³) ι (γ t) :=
    (contMDiff_coe_sphere (m := 1)).mdifferentiableAt one_ne_zero
  have hderiv_mat : HasDerivAt
      (fun s : ℝ ↦ NormedSpace.exp (s • (A : Matrix (Fin 3) (Fin 3) ℝ)))
      ((A : Matrix (Fin 3) (Fin 3) ℝ) * NormedSpace.exp (t • (A : Matrix (Fin 3) (Fin 3) ℝ))) t :=
    hasDerivAt_exp_smul_const' (A : Matrix (Fin 3) (Fin 3) ℝ) t
  have hderiv_vec : HasDerivAt (fun s : ℝ ↦ (γ s : ℝ³))
      (WithLp.toLp 2 ((A : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ WithLp.ofLp (γ t : ℝ³))) t := by
    have hL' := L.hasFDerivAt.comp_hasDerivAt t hderiv_mat
    have hfun : L ∘ (fun s : ℝ ↦ NormedSpace.exp (s • (A : Matrix (Fin 3) (Fin 3) ℝ))) =
        fun s : ℝ ↦ (γ s : ℝ³) := funext fun s ↦ (hγ_coe s).symm
    rw [hfun] at hL'
    refine hL'.congr_deriv ?_
    rw [hL_apply, ← Matrix.mulVec_mulVec]
    simp [γ, coe_so3SphereAct, so3Exp_def]
  let e1 : TangentSpace 𝓘(ℝ) t := (1 : ℝ)
  have hv : mfderiv 𝓘(ℝ) (𝓡 2) γ t e1 = TauCeti.sphereRotationAction A (γ t) := by
    apply injective_mvfderiv_subtypeVal_sphere (γ t)
    have h1 : mvfderiv 𝓘(ℝ) (ι ∘ γ) t e1 =
        WithLp.toLp 2 ((A : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ WithLp.ofLp (γ t : ℝ³)) := by
      rw [mvfderiv_apply_eq_mfderiv_apply, mfderiv_eq_fderiv]
      change fderiv ℝ (fun s ↦ (γ s : ℝ³)) t 1 = _
      rw [hderiv_vec.hasFDerivAt.fderiv]
      exact one_smul ℝ _
    rw [← mvfderiv_comp_apply t hcoe hmd e1, h1, TauCeti.mvfderiv_sphereRotationAction_apply]
  refine hmd.hasMFDerivAt.congr_mfderiv (ContinuousLinearMap.ext fun r ↦ ?_)
  let r' : ℝ := r
  have hr : r = r' • e1 := (mul_one r').symm
  conv_lhs => rw [hr]
  rw [map_smul, hv]
  rfl

/-- The one-parameter subgroup `rotAxis j` generates `sphereHamVF j` through its integral curves
`t ↦ so3SphereAct (rotAxis j t) x`. -/
theorem isMIntegralCurve_rotAxis (j : Fin 3) (x : S²) :
    IsMIntegralCurve (fun t ↦ so3SphereAct (rotAxis j t) x) (sphereHamVF j) := by
  have hcurve := isMIntegralCurve_so3Exp (rotGen j) x
  have hf : sphereHamVF j = TauCeti.sphereRotationAction (rotGen j) :=
    funext (sphereHamVF_eq_sphereRotationAction j)
  intro t
  rw [hf]
  exact hcurve t

private theorem exp_smul_eq_of_hasDerivAt {A : Matrix (Fin 3) (Fin 3) ℝ}
    {M : ℝ → Matrix (Fin 3) (Fin 3) ℝ} (h0 : M 0 = 1)
    (hderiv : ∀ t, HasDerivAt M (A * M t) t) (t : ℝ) :
    NormedSpace.exp (t • A) = M t := by
  let F : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun s ↦ NormedSpace.exp ((-s) • A) * M s
  have hF_deriv : ∀ s, HasDerivAt F 0 s := fun s ↦ by
    have hexp : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp ((-u) • A))
        (NormedSpace.exp ((-s) • A) * (-A)) s := by
      have hneg : HasDerivAt (fun u : ℝ ↦ -u) (-1) s := (hasDerivAt_id s).fun_neg
      have hcomp := (hasDerivAt_exp_smul_const A (-s)).scomp s hneg
      simpa [Function.comp_def, smul_neg, neg_one_smul, mul_neg] using hcomp
    have hmul := hexp.mul (hderiv s)
    convert hmul using 1
    rw [← mul_assoc]
    simp [mul_assoc, neg_add_cancel]
  have hF_const : F t = F 0 := is_const_of_deriv_eq_zero
    (fun s ↦ (hF_deriv s).differentiableAt) (fun s ↦ (hF_deriv s).deriv) t 0
  have hF0 : F 0 = 1 := by simp [F, h0]
  have hFt : NormedSpace.exp ((-t) • A) * M t = 1 := hF_const.trans hF0
  calc
    NormedSpace.exp (t • A) = NormedSpace.exp (t • A) * (NormedSpace.exp ((-t) • A) * M t) := by
      rw [hFt, mul_one]
    _ = (NormedSpace.exp (t • A) * NormedSpace.exp ((-t) • A)) * M t := by
      rw [mul_assoc]
    _ = M t := by
      rw [← NormedSpace.exp_add_of_commute (Commute.smul_left (Commute.smul_right rfl _) _),
        ← add_smul, add_neg_cancel, zero_smul, NormedSpace.exp_zero, one_mul]

private theorem hasDerivAt_matrix_of_entries {M M' : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {t : ℝ}
    (h : ∀ i j : Fin 3, HasDerivAt (fun s ↦ M s i j) (M' t i j) t) :
    HasDerivAt M (M' t) t := by
  rw [hasDerivAt_iff_hasFDerivAt]
  refine (hasFDerivAt_pi.2 fun i ↦ hasFDerivAt_pi.2 fun j ↦ (h i j).hasFDerivAt).congr_fderiv
    (ContinuousLinearMap.ext fun r ↦ ?_)
  ext i j
  simp
  rfl

private theorem coe_rotGen_cases :
    (rotGen 0 : Matrix (Fin 3) (Fin 3) ℝ) = !![0, 0, 0; 0, 0, 1; 0, -1, 0] ∧
    (rotGen 1 : Matrix (Fin 3) (Fin 3) ℝ) = !![0, 0, -1; 0, 0, 0; 1, 0, 0] ∧
    (rotGen 2 : Matrix (Fin 3) (Fin 3) ℝ) = !![0, 1, 0; -1, 0, 0; 0, 0, 0] := by
  simp_rw [rotGen_def, TauCeti.coe_soThreeEquiv, TauCeti.crossProductMatrix_apply]
  refine ⟨?_, ?_, ?_⟩ <;> { ext a b; fin_cases a <;> fin_cases b <;> simp }

private theorem coe_rotAxis_eq_of_deriv (j : Fin 3) (M : ℝ → Matrix (Fin 3) (Fin 3) ℝ)
    {K : Matrix (Fin 3) (Fin 3) ℝ} (hgen : (rotGen j : Matrix (Fin 3) (Fin 3) ℝ) = K)
    (h0 : M 0 = 1)
    (hderiv : ∀ s (i k : Fin 3),
      HasDerivAt (fun u ↦ M u i k) ((K * M s) i k) s)
    (t : ℝ) :
    (rotAxis j t : Matrix (Fin 3) (Fin 3) ℝ) = M t := by
  change (so3Exp (rotGen j) t : Matrix (Fin 3) (Fin 3) ℝ) = M t
  rw [so3Exp_def]
  refine exp_smul_eq_of_hasDerivAt h0 (fun s ↦ ?_) t
  rw [hgen]
  exact hasDerivAt_matrix_of_entries (M' := fun u ↦ K * M u) (hderiv s)

private theorem coe_rotAxis_all (t : ℝ) :
    ((rotAxis 0 t : Matrix (Fin 3) (Fin 3) ℝ) =
      !![1, 0, 0; 0, Real.cos t, Real.sin t; 0, -Real.sin t, Real.cos t]) ∧
    ((rotAxis 1 t : Matrix (Fin 3) (Fin 3) ℝ) =
      !![Real.cos t, 0, -Real.sin t; 0, 1, 0; Real.sin t, 0, Real.cos t]) ∧
    ((rotAxis 2 t : Matrix (Fin 3) (Fin 3) ℝ) =
      !![Real.cos t, Real.sin t, 0; -Real.sin t, Real.cos t, 0; 0, 0, 1]) := by
  refine ⟨coe_rotAxis_eq_of_deriv 0
      (fun s ↦ !![1, 0, 0; 0, Real.cos s, Real.sin s; 0, -Real.sin s, Real.cos s])
      coe_rotGen_cases.1 (by ext i j; fin_cases i <;> fin_cases j <;> simp)
      (fun s i j ↦ ?_) t,
    coe_rotAxis_eq_of_deriv 1
      (fun s ↦ !![Real.cos s, 0, -Real.sin s; 0, 1, 0; Real.sin s, 0, Real.cos s])
      coe_rotGen_cases.2.1 (by ext i j; fin_cases i <;> fin_cases j <;> simp)
      (fun s i j ↦ ?_) t,
    coe_rotAxis_eq_of_deriv 2
      (fun s ↦ !![Real.cos s, Real.sin s, 0; -Real.sin s, Real.cos s, 0; 0, 0, 1])
      coe_rotGen_cases.2.2 (by ext i j; fin_cases i <;> fin_cases j <;> simp)
      (fun s i j ↦ ?_) t⟩
  all_goals
    fin_cases i <;> fin_cases j <;>
      first
      | simpa [Matrix.mul_apply, Fin.sum_univ_three] using hasDerivAt_const s _
      | simpa [Matrix.mul_apply, Fin.sum_univ_three] using Real.hasDerivAt_cos s
      | simpa [Matrix.mul_apply, Fin.sum_univ_three] using Real.hasDerivAt_sin s
      | simpa [Matrix.mul_apply, Fin.sum_univ_three] using (Real.hasDerivAt_sin s).fun_neg

/-- Explicit matrix formula for `rotAxis 0 t` (rotation around the `x_0`-axis). -/
theorem coe_rotAxis_zero (t : ℝ) :
    (rotAxis 0 t : Matrix (Fin 3) (Fin 3) ℝ) =
      !![1, 0, 0; 0, Real.cos t, Real.sin t; 0, -Real.sin t, Real.cos t] :=
  (coe_rotAxis_all t).1

/-- Explicit matrix formula for `rotAxis 1 t` (rotation around the `x_1`-axis). -/
theorem coe_rotAxis_one (t : ℝ) :
    (rotAxis 1 t : Matrix (Fin 3) (Fin 3) ℝ) =
      !![Real.cos t, 0, -Real.sin t; 0, 1, 0; Real.sin t, 0, Real.cos t] :=
  (coe_rotAxis_all t).2.1

/-- Explicit matrix formula for `rotAxis 2 t` (rotation around the `x_2`-axis). -/
theorem coe_rotAxis_two (t : ℝ) :
    (rotAxis 2 t : Matrix (Fin 3) (Fin 3) ℝ) =
      !![Real.cos t, Real.sin t, 0; -Real.sin t, Real.cos t, 0; 0, 0, 1] :=
  (coe_rotAxis_all t).2.2

/-- Correspondence between the `x_2`-axis `SO(3)` rotation subgroup and the maximal torus of
`SU(2)` under `TauCeti.SU2.toSO3`. -/
theorem rotAxis_two_eq_toSO3_torusExp (t : ℝ) :
    rotAxis 2 t = TauCeti.SU2.toSO3 (TauCeti.SU2.torusExp (t / 2)) := by
  apply Subtype.ext
  rw [coe_rotAxis_two, TauCeti.SU2.torusExp_def, TauCeti.SU2.coe_toSO3_torusHom]
  have hsq : ((Circle.exp (t / 2) : ℂ) ^ 2) = Complex.exp (t * Complex.I) := by
    rw [Circle.coe_exp, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hre : ((Circle.exp (t / 2) : ℂ) ^ 2).re = Real.cos t := by
    rw [hsq, Complex.exp_mul_I, Complex.add_re, Complex.cos_ofReal_re, Complex.mul_re,
      Complex.sin_ofReal_re, Complex.sin_ofReal_im, Complex.I_re, Complex.I_im]
    ring
  have him : ((Circle.exp (t / 2) : ℂ) ^ 2).im = Real.sin t := by
    rw [hsq, Complex.exp_mul_I, Complex.add_im, Complex.cos_ofReal_im, Complex.mul_im,
      Complex.sin_ofReal_re, Complex.sin_ofReal_im, Complex.I_re, Complex.I_im]
    ring
  rw [hre, him]

end GroupActionAndIntegralCurves

end Papers.arxiv_2504_16426

end
