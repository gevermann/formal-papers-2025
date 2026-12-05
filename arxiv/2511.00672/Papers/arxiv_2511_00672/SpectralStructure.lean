module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Eshima, Luc Deike, Howard A. Stone,
   "Similarity Solutions of Shock Formation for First-order Strictly Hyperbolic Systems",
   arXiv:2511.00672, https://arxiv.org/abs/2511.00672. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.ConservationLaw
public import PaperLib.LinearAlgebra.Matrix.Diagonalizable
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.FDeriv.Linear
import TauCeti.LinearAlgebra.Eigenspace.DiagonalBasis
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Conjugation

/-!
# Spectral Structure and Linear Advection Reduction for Strictly Hyperbolic Systems

Formalizes the algebraic spectral framework, first-order hyperbolic PDE systems, Burgers
reduction, shock-centered coordinate transformation, leading-order linear advection theory,
and spectral preimage solvability from Eshima, Deike, and Stone (`arXiv:2511.00672`).

## Main declarations

* **Hyperbolic and strictly hyperbolic matrices**: `IsHyperbolicMatrix`,
  `isHyperbolicMatrix_iff`, `isHyperbolicMatrix_iff_exists_basis`, `IsStrictlyHyperbolicMatrix`,
  `isStrictlyHyperbolicMatrix_iff`, `IsStrictlyHyperbolicMatrix.isHyperbolicMatrix`,
  `isStrictlyHyperbolicMatrix_iff_exists_basis`, and concrete diagonal, non-diagonal, and
  repeated-eigenvalue witnesses (`isHyperbolicMatrix_one`, `not_isStrictlyHyperbolicMatrix_one`,
  `isStrictlyHyperbolicMatrix_diagonal`, `isStrictlyHyperbolicMatrix_diag_one_neg_one`,
  `isStrictlyHyperbolicMatrix_of_fin_one`, `isStrictlyHyperbolicMatrix_swapFinTwo`).
* **First-order hyperbolic systems and Burgers bridge**: `IsClassicalHyperbolicPDESol`,
  `isClassicalHyperbolicPDESol_iff`, `IsClassicalHyperbolicPDESol.mono`, `matDerivEntry`,
  `matDerivEntry_def`, `matDerivEntry_apply`, `burgersMatrix`, `burgersMatrix_apply`,
  `isStrictlyHyperbolicMatrix_burgersMatrix`, `matDerivEntry_burgersMatrix`,
  `isClassicalHyperbolicPDESol_burgersMatrix_iff`, `isClassicalHyperbolicPDESol_const`,
  `not_isClassicalHyperbolicPDESol_burgersMatrix_snd`.
* **Right/left eigenbases, biorthogonality, uniqueness, and spectral preimage**: `rightEigVec`,
  `rightEigVec_apply`, `leftEigVec`, `leftEigVec_apply`, `rightEigVec_ne_zero`,
  `leftEigVec_ne_zero`, `mulVec_rightEigVec`, `vecMul_leftEigVec`,
  `leftEigVec_dotProduct_rightEigVec`, `linearIndependent_rightEigVec`,
  `linearIndependent_leftEigVec`, `sum_leftEigVec_dotProduct_smul_rightEigVec`,
  `sum_dotProduct_rightEigVec_smul_leftEigVec`, `rightEigBasis`,
  `exists_eigenvector_eq_smul_rightEigVec_of_strictlyHyperbolic`,
  `exists_leftEigVec_of_strictlyHyperbolic`, `leftEigVec_eq_smul_of_strictlyHyperbolic`,
  `dotProduct_ne_zero_of_vecMul_eq_smul`, `eigenvector_mem_span_of_strictlyHyperbolic`,
  `not_forall_eigenvector_parallel_of_repeated`, `spectralPreimage`, `spectralPreimage_def`,
  `leftEigVec_dotProduct_spectralPreimage`, `mulVec_sub_smul_spectralPreimage`,
  `mulVec_sub_smul_spectralPreimage_of_leftEigVec`.
* **Shock-centered variables, leading-order advection, and Appendix A smoothness**:
  `shockCenteredFun`, `shockCenteredFun_apply`, `IsShockFrameHyperbolicPDESol`,
  `isShockFrameHyperbolicPDESol_iff`, `shockCentered_pde_iff`, `IsLinearAdvectionSol`,
  `isLinearAdvectionSol_iff`, `IsLinearAdvectionSol.mono`,
  `isLinearAdvectionSol_iff_isClassicalHyperbolicPDESol`, `leadingOrderWave`,
  `leadingOrderWave_apply`, `leadingOrderWave_isLinearAdvectionSol_of_mulVec_eq`,
  `leadingOrderWave_isLinearAdvectionSol`, `aeval_erase_prod_mulVec_leadingOrder`,
  `aeval_erase_prod_mulVec_leadingOrderWave`, `contDiff_leadingOrder_extension`,
  `contDiff_leadingOrder_extension_Ioi`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2511.00672`):
* Section 1 (`sec:intro`, eq. `eq:hyperbolic_PDE`, eq. `eq:burger`): `IsHyperbolicMatrix`,
  `IsStrictlyHyperbolicMatrix`, `IsClassicalHyperbolicPDESol`, `burgersMatrix`,
  `isClassicalHyperbolicPDESol_burgersMatrix_iff`.
* Section 4.1 (`subsec:leading_exp`, eqs. `eq:defn_variables`, `eq:leading_exp`,
  `eq:leading_order_soln`): `shockCenteredFun`, `shockCentered_pde_iff`, `IsLinearAdvectionSol`,
  `leadingOrderWave`, `leadingOrderWave_isLinearAdvectionSol`.
* Section 4.2 (`subsec:higher_exp`, L173–176, L188–191, eq. `eq:left_evec_condition`) and
  Appendix B (`app:left_evec`, L396–401): `rightEigVec`, `leftEigVec`, `mulVec_rightEigVec`,
  `vecMul_leftEigVec`, `leftEigVec_dotProduct_rightEigVec`,
  `exists_leftEigVec_of_strictlyHyperbolic`, `eigenvector_mem_span_of_strictlyHyperbolic`,
  `not_forall_eigenvector_parallel_of_repeated`, `spectralPreimage`,
  `mulVec_sub_smul_spectralPreimage`.
* Appendix A (`app:smooth_advection`, L387–395): `aeval_erase_prod_mulVec_leadingOrder`,
  `contDiff_leadingOrder_extension`, `contDiff_leadingOrder_extension_Ioi`.

## Formalization Notes

None in the sections formalized here.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2511_00672

open scoped Matrix Polynomial ContDiff

/-! ### 1. Hyperbolic and strictly hyperbolic matrices -/

section HyperbolicMatrices

/-- A real `N × N` matrix `A` is **hyperbolic** if it is diagonalizable over `ℝ` (i.e., admits a
real similarity transformation to a real diagonal matrix). -/
def IsHyperbolicMatrix {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) : Prop :=
  A.IsDiagonalizable

/-- Definitional unfolding of `IsHyperbolicMatrix`. -/
@[grind =]
theorem isHyperbolicMatrix_iff {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} :
    IsHyperbolicMatrix A ↔ A.IsDiagonalizable :=
  Iff.rfl

/-- A real `N × N` matrix `A` is hyperbolic if and only if `Fin N → ℝ` admits a basis of real
eigenvectors of `A`. -/
theorem isHyperbolicMatrix_iff_exists_basis {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} :
    IsHyperbolicMatrix A ↔
      ∃ (b : Module.Basis (Fin N) ℝ (Fin N → ℝ)) (d : Fin N → ℝ),
        ∀ i, A *ᵥ b i = d i • b i :=
  Matrix.isDiagonalizable_iff_exists_basis

/-- A real `N × N` matrix `A` is **strictly hyperbolic** if it is diagonalizable over `ℝ` with
pairwise distinct real eigenvalues: there exist `u : GL (Fin N) ℝ` and an injective `d : Fin N → ℝ`
such that `u⁻¹ * A * u = Matrix.diagonal d`. -/
def IsStrictlyHyperbolicMatrix {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) : Prop :=
  ∃ (u : GL (Fin N) ℝ) (d : Fin N → ℝ),
    ((u⁻¹ : GL (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ) * A * (u : Matrix (Fin N) (Fin N) ℝ) =
      Matrix.diagonal d ∧ Function.Injective d

/-- Definitional unfolding of `IsStrictlyHyperbolicMatrix`. -/
@[grind =]
theorem isStrictlyHyperbolicMatrix_iff {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} :
    IsStrictlyHyperbolicMatrix A ↔
      ∃ (u : GL (Fin N) ℝ) (d : Fin N → ℝ),
        ((u⁻¹ : GL (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ) * A * (u : Matrix (Fin N) (Fin N) ℝ) =
          Matrix.diagonal d ∧ Function.Injective d :=
  Iff.rfl

/-- Every strictly hyperbolic matrix is hyperbolic. -/
theorem IsStrictlyHyperbolicMatrix.isHyperbolicMatrix {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : IsStrictlyHyperbolicMatrix A) : IsHyperbolicMatrix A := by
  obtain ⟨u, d, hu, _⟩ := hA
  exact ⟨u, d, hu⟩

/-- A real `N × N` matrix `A` is strictly hyperbolic if and only if `Fin N → ℝ` admits a basis of
eigenvectors with pairwise distinct real eigenvalues. -/
theorem isStrictlyHyperbolicMatrix_iff_exists_basis {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} :
    IsStrictlyHyperbolicMatrix A ↔
      ∃ (b : Module.Basis (Fin N) ℝ (Fin N → ℝ)) (d : Fin N → ℝ),
        Function.Injective d ∧ ∀ i, A *ᵥ b i = d i • b i := by
  refine ⟨fun ⟨u, d, hu, hd⟩ ↦ ?_, fun ⟨b, d, hd, hb⟩ ↦ ?_⟩
  · let eu : (Fin N → ℝ) ≃ₗ[ℝ] (Fin N → ℝ) :=
      LinearMap.GeneralLinearGroup.generalLinearEquiv ℝ (Fin N → ℝ)
        (Units.map Matrix.toLinAlgEquiv'.toMonoidHom u)
    refine ⟨(Pi.basisFun ℝ (Fin N)).map eu, d, hd, fun i ↦ ?_⟩
    have hAu : A * (u : Matrix (Fin N) (Fin N) ℝ) =
        (u : Matrix (Fin N) (Fin N) ℝ) * Matrix.diagonal d := by
      calc A * (u : Matrix (Fin N) (Fin N) ℝ)
          = (u : Matrix (Fin N) (Fin N) ℝ) *
              (((u⁻¹ : GL (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ) * A *
                (u : Matrix (Fin N) (Fin N) ℝ)) := by
              simp [Matrix.mul_assoc, ← Matrix.mul_assoc (u : Matrix (Fin N) (Fin N) ℝ)]
        _ = (u : Matrix (Fin N) (Fin N) ℝ) * Matrix.diagonal d := by rw [hu]
    change A *ᵥ ((u : Matrix (Fin N) (Fin N) ℝ) *ᵥ Pi.basisFun ℝ (Fin N) i) =
      d i • ((u : Matrix (Fin N) (Fin N) ℝ) *ᵥ Pi.basisFun ℝ (Fin N) i)
    have hdiag : Matrix.diagonal d *ᵥ Pi.basisFun ℝ (Fin N) i =
        d i • Pi.basisFun ℝ (Fin N) i := by
      ext j
      by_cases hij : j = i <;> simp [Pi.basisFun_apply, Matrix.mulVec_single, hij]
    rw [Matrix.mulVec_mulVec, hAu, ← Matrix.mulVec_mulVec, hdiag, Matrix.mulVec_smul]
  · let e : (Fin N → ℝ) ≃ₗ[ℝ] (Fin N → ℝ) := b.equiv (Pi.basisFun ℝ (Fin N)) (Equiv.refl (Fin N))
    have hconj : e.conj A.toLin' = (Matrix.diagonal d).toLin' := by
      refine (Pi.basisFun ℝ (Fin N)).ext fun i ↦ ?_
      have hesymm : e.symm (Pi.basisFun ℝ (Fin N) i) = b i := by
        rw [Module.Basis.equiv_symm, Equiv.refl_symm, Module.Basis.equiv_apply, Equiv.refl_apply]
      have heb : e (b i) = Pi.basisFun ℝ (Fin N) i := by
        rw [Module.Basis.equiv_apply, Equiv.refl_apply]
      rw [LinearEquiv.conj_apply_apply, hesymm, Matrix.toLin'_apply, hb i, map_smul, heb,
        Matrix.toLin'_apply]
      ext j
      by_cases hij : j = i <;> simp [Pi.basisFun_apply, Matrix.mulVec_single, hij]
    have horb : Matrix.diagonal d ∈ MulAction.orbit (ConjAct (GL (Fin N) ℝ)) A :=
      Matrix.mem_orbit_conjAct_iff_exists_linearEquiv_conj.mpr ⟨e, hconj⟩
    obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp horb
    refine ⟨g.ofConjAct⁻¹, d, ?_, hd⟩
    simpa [ConjAct.units_smul_def] using hg

/-- The identity matrix `1 : Matrix (Fin N) (Fin N) ℝ` is hyperbolic in every dimension `N`. -/
theorem isHyperbolicMatrix_one (N : ℕ) :
    IsHyperbolicMatrix (1 : Matrix (Fin N) (Fin N) ℝ) :=
  Matrix.isDiagonalizable_one

/-- For `N ≥ 2`, the identity matrix has repeated eigenvalue `1` and is therefore not strictly
hyperbolic. -/
theorem not_isStrictlyHyperbolicMatrix_one {N : ℕ} (hN : 2 ≤ N) :
    ¬ IsStrictlyHyperbolicMatrix (1 : Matrix (Fin N) (Fin N) ℝ) := by
  rintro ⟨u, d, hu, hd⟩
  have hdiag : Matrix.diagonal d = (1 : Matrix (Fin N) (Fin N) ℝ) := by
    rw [← hu, Matrix.mul_one]
    exact Units.inv_mul u
  have hd_const : ∀ i : Fin N, d i = 1 := fun i ↦ by
    simpa using congr_fun₂ hdiag i i
  let i₀ : Fin N := ⟨0, by omega⟩
  let i₁ : Fin N := ⟨1, by omega⟩
  have hne : i₀ ≠ i₁ := by
    intro h
    have := congrArg Fin.val h
    norm_num [i₀, i₁] at this
  exact hne (hd ((hd_const i₀).trans (hd_const i₁).symm))

/-- A real diagonal matrix with pairwise distinct diagonal entries is strictly hyperbolic. -/
theorem isStrictlyHyperbolicMatrix_diagonal {N : ℕ} {d : Fin N → ℝ}
    (hd : Function.Injective d) :
    IsStrictlyHyperbolicMatrix (Matrix.diagonal d) :=
  ⟨1, d, by simp, hd⟩

/-- Concrete strictly hyperbolic `2 × 2` diagonal witness `diag(1, -1)`. -/
theorem isStrictlyHyperbolicMatrix_diag_one_neg_one :
    IsStrictlyHyperbolicMatrix (Matrix.diagonal ![(1 : ℝ), -1]) := by
  refine isStrictlyHyperbolicMatrix_diagonal fun a b h ↦ ?_
  fin_cases a <;> fin_cases b <;> first | rfl | norm_num at h

/-- Every `1 × 1` real matrix is strictly hyperbolic. -/
theorem isStrictlyHyperbolicMatrix_of_fin_one (A : Matrix (Fin 1) (Fin 1) ℝ) :
    IsStrictlyHyperbolicMatrix A := by
  refine ⟨1, fun _ ↦ A 0 0, ?_, fun a b _ ↦ Subsingleton.elim a b⟩
  ext i j
  fin_cases i
  fin_cases j
  simp

/-- Non-diagonal strictly hyperbolic `2 × 2` witness `[[0, 1], [1, 0]]` with eigenvalues `1` and
`-1`. -/
theorem isStrictlyHyperbolicMatrix_swapFinTwo :
    IsStrictlyHyperbolicMatrix (Matrix.of ![![(0 : ℝ), 1], ![1, 0]]) := by
  let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![1, -1]]
  let Pinv : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 / 2 : ℝ), 1 / 2], ![1 / 2, -(1 / 2)]]
  let u : GL (Fin 2) ℝ :=
    ⟨P, Pinv,
      by
        ext i j
        fin_cases i <;> fin_cases j <;> norm_num [P, Pinv, Matrix.mul_apply, Fin.sum_univ_two],
      by
        ext i j
        fin_cases i <;> fin_cases j <;> norm_num [P, Pinv, Matrix.mul_apply, Fin.sum_univ_two]⟩
  refine ⟨u, ![(1 : ℝ), -1], ?_, fun a b h ↦ ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [u, P, Pinv, Matrix.mul_apply, Fin.sum_univ_two]
  · fin_cases a <;> fin_cases b <;> first | rfl | norm_num at h

end HyperbolicMatrices

/-! ### 2. First-order hyperbolic PDE systems and Burgers reduction -/

section HyperbolicPDE

/-- A function `f : ℝ × ℝ → Fin N → ℝ` (written in `(x, t)` coordinates) is a classical solution
of the first-order hyperbolic system `∂ₜ f = M(f) · ∂ₓ f` on `U ⊆ ℝ × ℝ` if at every `(x, t) ∈ U`,
the spatial and temporal slices are differentiable and satisfy
`∂ₜ f(x, t) = M(f(x, t)) *ᵥ ∂ₓ f(x, t)`. -/
def IsClassicalHyperbolicPDESol {N : ℕ} (M : (Fin N → ℝ) → Matrix (Fin N) (Fin N) ℝ)
    (U : Set (ℝ × ℝ)) (f : ℝ × ℝ → Fin N → ℝ) : Prop :=
  ∀ p ∈ U,
    DifferentiableAt ℝ (fun y ↦ f (y, p.2)) p.1 ∧
      DifferentiableAt ℝ (fun s ↦ f (p.1, s)) p.2 ∧
      deriv (fun s ↦ f (p.1, s)) p.2 = M (f p) *ᵥ deriv (fun y ↦ f (y, p.2)) p.1

/-- Pointwise unfolding of `IsClassicalHyperbolicPDESol`. -/
@[grind =]
theorem isClassicalHyperbolicPDESol_iff {N : ℕ}
    {M : (Fin N → ℝ) → Matrix (Fin N) (Fin N) ℝ} {U : Set (ℝ × ℝ)}
    {f : ℝ × ℝ → Fin N → ℝ} :
    IsClassicalHyperbolicPDESol M U f ↔
      ∀ p ∈ U,
        DifferentiableAt ℝ (fun y ↦ f (y, p.2)) p.1 ∧
          DifferentiableAt ℝ (fun s ↦ f (p.1, s)) p.2 ∧
          deriv (fun s ↦ f (p.1, s)) p.2 = M (f p) *ᵥ deriv (fun y ↦ f (y, p.2)) p.1 :=
  Iff.rfl

/-- Domain monotonicity for `IsClassicalHyperbolicPDESol`. -/
theorem IsClassicalHyperbolicPDESol.mono {N : ℕ}
    {M : (Fin N → ℝ) → Matrix (Fin N) (Fin N) ℝ} {U₁ U₂ : Set (ℝ × ℝ)}
    {f : ℝ × ℝ → Fin N → ℝ} (h : IsClassicalHyperbolicPDESol M U₂ f) (hU : U₁ ⊆ U₂) :
    IsClassicalHyperbolicPDESol M U₁ f :=
  fun p hp ↦ h p (hU hp)

/-- The exact Fréchet partial derivative `∂M_{ij}/∂f_k|_{f = fStar}` of entry `(i, j)` of `M`
in the `k`-th coordinate direction `Pi.single k 1` at `fStar : Fin N → ℝ`. -/
def matDerivEntry {N : ℕ} (M : (Fin N → ℝ) → Matrix (Fin N) (Fin N) ℝ)
    (fStar : Fin N → ℝ) (i j k : Fin N) : ℝ :=
  fderiv ℝ (fun v ↦ M v i j) fStar (Pi.single k 1)

/-- Definitional expansion of `matDerivEntry`. -/
theorem matDerivEntry_def {N : ℕ} (M : (Fin N → ℝ) → Matrix (Fin N) (Fin N) ℝ)
    (fStar : Fin N → ℝ) (i j k : Fin N) :
    matDerivEntry M fStar i j k = fderiv ℝ (fun v ↦ M v i j) fStar (Pi.single k 1) :=
  rfl

/-- Evaluation formula for `matDerivEntry`. -/
@[simp, grind =]
theorem matDerivEntry_apply {N : ℕ} (M : (Fin N → ℝ) → Matrix (Fin N) (Fin N) ℝ)
    (fStar : Fin N → ℝ) (i j k : Fin N) :
    matDerivEntry M fStar i j k = fderiv ℝ (fun v ↦ M v i j) fStar (Pi.single k 1) :=
  rfl

/-- The `1 × 1` coefficient matrix `[-u₀]` representing the inviscid Burgers equation
`∂ₜ u + u ∂ₓ u = 0` in first-order system form `∂ₜ u = (-u) ∂ₓ u`. -/
def burgersMatrix (u : Fin 1 → ℝ) : Matrix (Fin 1) (Fin 1) ℝ :=
  Matrix.of fun _ _ ↦ -(u 0)

/-- Entry evaluation for `burgersMatrix`. -/
@[simp, grind =]
theorem burgersMatrix_apply (u : Fin 1 → ℝ) (i j : Fin 1) :
    burgersMatrix u i j = -(u 0) :=
  rfl

/-- `burgersMatrix u` is strictly hyperbolic for every scalar state `u : Fin 1 → ℝ`. -/
theorem isStrictlyHyperbolicMatrix_burgersMatrix (u : Fin 1 → ℝ) :
    IsStrictlyHyperbolicMatrix (burgersMatrix u) :=
  isStrictlyHyperbolicMatrix_of_fin_one (burgersMatrix u)

/-- The Fréchet state derivative of the Burgers matrix entry equals `-1`. -/
theorem matDerivEntry_burgersMatrix (u : Fin 1 → ℝ) :
    matDerivEntry burgersMatrix u 0 0 0 = -1 := by
  rw [matDerivEntry_apply]
  let p0 : (Fin 1 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0
  have hL : HasFDerivAt (fun v : Fin 1 → ℝ ↦ burgersMatrix v 0 0) (-p0) u :=
    p0.hasFDerivAt.neg
  rw [hL.fderiv]
  simp [p0]

private lemma deriv_fin_one_coord_eq {g : ℝ → Fin 1 → ℝ} {a : ℝ} (hg : DifferentiableAt ℝ g a) :
    deriv g a 0 = deriv (fun z ↦ g z 0) a := by
  let p0 : (Fin 1 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0
  have hcomp : HasDerivAt (fun z ↦ p0 (g z)) (p0 (deriv g a)) a :=
    p0.hasFDerivAt.comp_hasDerivAt a hg.hasDerivAt
  exact hcomp.deriv.symm

/-- Bridge between the `N = 1` hyperbolic PDE system `IsClassicalHyperbolicPDESol burgersMatrix`
and `TauCeti.PDE.IsQuasilinearTransportSolution TauCeti.PDE.burgersFlux`. -/
theorem isClassicalHyperbolicPDESol_burgersMatrix_iff {I Ω : Set ℝ}
    {f : ℝ × ℝ → Fin 1 → ℝ} :
    IsClassicalHyperbolicPDESol burgersMatrix (Ω ×ˢ I) f ↔
      TauCeti.PDE.IsQuasilinearTransportSolution TauCeti.PDE.burgersFlux I Ω
        (fun p ↦ f (p.2, p.1) 0) := by
  rw [isClassicalHyperbolicPDESol_iff, TauCeti.PDE.isQuasilinearTransportSolution_iff]
  refine ⟨fun h t ht x hx ↦ ?_, fun h p hp ↦ ?_⟩
  · obtain ⟨hfx, hft, heq⟩ := h (x, t) ⟨hx, ht⟩
    refine ⟨differentiableAt_pi.mp hft 0, differentiableAt_pi.mp hfx 0,
      TauCeti.PDE.differentiable_burgersFlux _, ?_⟩
    have h0 := congr_fun heq 0
    rw [deriv_fin_one_coord_eq hft, Matrix.mulVec, dotProduct, Fin.sum_univ_one,
      burgersMatrix_apply, deriv_fin_one_coord_eq hfx] at h0
    rw [TauCeti.PDE.deriv_burgersFlux]
    linarith
  · obtain ⟨hft0, hfx0, _, heq⟩ := h p.2 hp.2 p.1 hp.1
    have hfx : DifferentiableAt ℝ (fun y ↦ f (y, p.2)) p.1 :=
      differentiableAt_pi.mpr (Fin.forall_fin_one.mpr hfx0)
    have hft : DifferentiableAt ℝ (fun s ↦ f (p.1, s)) p.2 :=
      differentiableAt_pi.mpr (Fin.forall_fin_one.mpr hft0)
    refine ⟨hfx, hft, funext (Fin.forall_fin_one.mpr ?_)⟩
    rw [deriv_fin_one_coord_eq hft, Matrix.mulVec, dotProduct, Fin.sum_univ_one,
      burgersMatrix_apply, deriv_fin_one_coord_eq hfx]
    rw [TauCeti.PDE.deriv_burgersFlux] at heq
    linarith

/-- Every constant state `fun _ ↦ c` is a global classical solution of `∂ₜ f = M(f) · ∂ₓ f`. -/
theorem isClassicalHyperbolicPDESol_const {N : ℕ}
    (M : (Fin N → ℝ) → Matrix (Fin N) (Fin N) ℝ) (c : Fin N → ℝ) :
    IsClassicalHyperbolicPDESol M Set.univ (fun _ ↦ c) := by
  intro p _
  refine ⟨differentiableAt_const c, differentiableAt_const c, ?_⟩
  simp

/-- Non-example for `IsClassicalHyperbolicPDESol`: the purely temporal ramp `(x, t) ↦ (fun _ ↦ t)`
does not solve the Burgers system on `ℝ × ℝ`. -/
theorem not_isClassicalHyperbolicPDESol_burgersMatrix_snd :
    ¬ IsClassicalHyperbolicPDESol burgersMatrix Set.univ (fun p _ ↦ p.2) := by
  intro h
  obtain ⟨_, hft, heq⟩ := h (0, 0) (Set.mem_univ _)
  have hx : deriv (fun _ : ℝ ↦ (fun _ : Fin 1 ↦ (0 : ℝ))) 0 = 0 := deriv_const 0 _
  have h0 := congr_fun heq 0
  rw [hx, Matrix.mulVec_zero, deriv_fin_one_coord_eq hft, deriv_id''] at h0
  exact one_ne_zero h0

end HyperbolicPDE

/-! ### 3. Right and left eigenbases, biorthogonality, uniqueness, and spectral preimage -/

section Eigenbases

/-- The `j`-th right eigenvector column of a diagonalizing matrix `u : GL (Fin N) ℝ`. -/
def rightEigVec {N : ℕ} (u : GL (Fin N) ℝ) (j : Fin N) : Fin N → ℝ :=
  fun i ↦ (u : Matrix (Fin N) (Fin N) ℝ) i j

/-- Entry evaluation of `rightEigVec`. -/
@[simp, grind =]
theorem rightEigVec_apply {N : ℕ} (u : GL (Fin N) ℝ) (j i : Fin N) :
    rightEigVec u j i = (u : Matrix (Fin N) (Fin N) ℝ) i j :=
  rfl

/-- The `i`-th left eigenvector row of `u⁻¹` for a diagonalizing matrix `u : GL (Fin N) ℝ`. -/
def leftEigVec {N : ℕ} (u : GL (Fin N) ℝ) (i : Fin N) : Fin N → ℝ :=
  fun k ↦ ((u⁻¹ : GL (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ) i k

/-- Entry evaluation of `leftEigVec`. -/
@[simp, grind =]
theorem leftEigVec_apply {N : ℕ} (u : GL (Fin N) ℝ) (i k : Fin N) :
    leftEigVec u i k = ((u⁻¹ : GL (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ) i k :=
  rfl

/-- Biorthogonality of the left eigenvector rows of `u⁻¹` and right eigenvector columns of `u`:
`leftEigVec u i ⬝ᵥ rightEigVec u j = if i = j then 1 else 0`. -/
theorem leftEigVec_dotProduct_rightEigVec {N : ℕ} (u : GL (Fin N) ℝ) (i j : Fin N) :
    leftEigVec u i ⬝ᵥ rightEigVec u j = if i = j then 1 else 0 := by
  have hdot : leftEigVec u i ⬝ᵥ rightEigVec u j =
      (((u⁻¹ : GL (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ) *
        (u : Matrix (Fin N) (Fin N) ℝ)) i j := by
    simp only [dotProduct, Matrix.mul_apply, leftEigVec_apply, rightEigVec_apply]
  rw [hdot, Units.inv_mul, Matrix.one_apply]

/-- Every right eigenvector column `rightEigVec u j` is nonzero. -/
theorem rightEigVec_ne_zero {N : ℕ} (u : GL (Fin N) ℝ) (j : Fin N) :
    rightEigVec u j ≠ 0 := by
  intro h
  have h1 := leftEigVec_dotProduct_rightEigVec u j j
  simp [h] at h1

/-- Every left eigenvector row `leftEigVec u i` is nonzero. -/
theorem leftEigVec_ne_zero {N : ℕ} (u : GL (Fin N) ℝ) (i : Fin N) :
    leftEigVec u i ≠ 0 := by
  intro h
  have h1 := leftEigVec_dotProduct_rightEigVec u i i
  simp [h] at h1

/-- Column eigenvector identity: if `u⁻¹ * A * u = Matrix.diagonal d`, then
`A *ᵥ rightEigVec u j = d j • rightEigVec u j`. -/
theorem mulVec_rightEigVec {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} {u : GL (Fin N) ℝ}
    {d : Fin N → ℝ}
    (hu : ((u⁻¹ : GL (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ) * A *
      (u : Matrix (Fin N) (Fin N) ℝ) = Matrix.diagonal d)
    (j : Fin N) :
    A *ᵥ rightEigVec u j = d j • rightEigVec u j := by
  have hAu : A * (u : Matrix (Fin N) (Fin N) ℝ) =
      (u : Matrix (Fin N) (Fin N) ℝ) * Matrix.diagonal d := by
    calc A * (u : Matrix (Fin N) (Fin N) ℝ)
        = (u : Matrix (Fin N) (Fin N) ℝ) *
            (((u⁻¹ : GL (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ) * A *
              (u : Matrix (Fin N) (Fin N) ℝ)) := by
            simp [Matrix.mul_assoc, ← Matrix.mul_assoc (u : Matrix (Fin N) (Fin N) ℝ)]
      _ = (u : Matrix (Fin N) (Fin N) ℝ) * Matrix.diagonal d := by rw [hu]
  ext i
  have hij := congr_fun₂ hAu i j
  have hrhs : ((u : Matrix (Fin N) (Fin N) ℝ) * Matrix.diagonal d) i j =
      d j * rightEigVec u j i := by
    simp [Matrix.mul_diagonal, mul_comm, rightEigVec_apply]
  simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, rightEigVec_apply] using hij.trans hrhs

/-- Row left-eigenvector identity: if `u⁻¹ * A * u = Matrix.diagonal d`, then
`leftEigVec u i ᵥ* A = d i • leftEigVec u i`. -/
theorem vecMul_leftEigVec {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} {u : GL (Fin N) ℝ}
    {d : Fin N → ℝ}
    (hu : ((u⁻¹ : GL (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ) * A *
      (u : Matrix (Fin N) (Fin N) ℝ) = Matrix.diagonal d)
    (i : Fin N) :
    leftEigVec u i ᵥ* A = d i • leftEigVec u i := by
  have huA : ((u⁻¹ : GL (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ) * A =
      Matrix.diagonal d * ((u⁻¹ : GL (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ) := by
    calc ((u⁻¹ : GL (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ) * A
        = (((u⁻¹ : GL (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ) * A *
            (u : Matrix (Fin N) (Fin N) ℝ)) *
            ((u⁻¹ : GL (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ) := by
            simp [Matrix.mul_assoc]
      _ = Matrix.diagonal d * ((u⁻¹ : GL (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ) := by rw [hu]
  ext k
  have hik := congr_fun₂ huA i k
  have hrhs : (Matrix.diagonal d * ((u⁻¹ : GL (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ)) i k =
      d i * leftEigVec u i k := by
    simp [Matrix.diagonal_mul, leftEigVec_apply]
  simpa [Matrix.vecMul, dotProduct, Matrix.mul_apply, leftEigVec_apply] using hik.trans hrhs

/-- The right eigenvector columns `rightEigVec u` are linearly independent over `ℝ`. -/
theorem linearIndependent_rightEigVec {N : ℕ} (u : GL (Fin N) ℝ) :
    LinearIndependent ℝ (rightEigVec u) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have hdot := congrArg (fun v ↦ leftEigVec u i ⬝ᵥ v) hc
  simp only [dotProduct_sum, dotProduct_smul, smul_eq_mul,
    leftEigVec_dotProduct_rightEigVec, mul_ite, mul_one, mul_zero, dotProduct_zero] at hdot
  simpa using hdot

/-- The left eigenvector rows `leftEigVec u` are linearly independent over `ℝ`. -/
theorem linearIndependent_leftEigVec {N : ℕ} (u : GL (Fin N) ℝ) :
    LinearIndependent ℝ (leftEigVec u) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  have hdot := congrArg (fun v ↦ v ⬝ᵥ rightEigVec u j) hc
  simp only [sum_dotProduct, smul_dotProduct, smul_eq_mul,
    leftEigVec_dotProduct_rightEigVec, mul_ite, mul_one, mul_zero, zero_dotProduct] at hdot
  simpa using hdot

/-- Spectral completeness expansion in the right eigenbasis: every `z : Fin N → ℝ` satisfies
`∑ j, (leftEigVec u j ⬝ᵥ z) • rightEigVec u j = z`. -/
theorem sum_leftEigVec_dotProduct_smul_rightEigVec {N : ℕ} (u : GL (Fin N) ℝ)
    (z : Fin N → ℝ) :
    (∑ j : Fin N, (leftEigVec u j ⬝ᵥ z) • rightEigVec u j) = z := by
  ext i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, rightEigVec_apply, dotProduct,
    leftEigVec_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hprod (k : Fin N) :
      (∑ j : Fin N, ((u⁻¹ : GL (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ) j k * z k *
        (u : Matrix (Fin N) (Fin N) ℝ) i j) =
      ((u : Matrix (Fin N) (Fin N) ℝ) *
        ((u⁻¹ : GL (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ)) i k * z k := by
    rw [Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  simp_rw [hprod, Units.mul_inv, Matrix.one_apply]
  simp

/-- Dual spectral completeness expansion in the left eigenbasis: every `w : Fin N → ℝ` satisfies
`∑ i, (w ⬝ᵥ rightEigVec u i) • leftEigVec u i = w`. -/
theorem sum_dotProduct_rightEigVec_smul_leftEigVec {N : ℕ} (u : GL (Fin N) ℝ)
    (w : Fin N → ℝ) :
    (∑ i : Fin N, (w ⬝ᵥ rightEigVec u i) • leftEigVec u i) = w := by
  ext k
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, leftEigVec_apply, dotProduct,
    rightEigVec_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hprod (j : Fin N) :
      (∑ i : Fin N, w j * (u : Matrix (Fin N) (Fin N) ℝ) j i *
        ((u⁻¹ : GL (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ) i k) =
      w j * ((u : Matrix (Fin N) (Fin N) ℝ) *
        ((u⁻¹ : GL (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ)) j k := by
    rw [Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  simp_rw [hprod, Units.mul_inv, Matrix.one_apply]
  simp

/-- The `Module.Basis` of `Fin N → ℝ` formed by the right eigenvector columns of `u`. -/
def rightEigBasis {N : ℕ} (u : GL (Fin N) ℝ) : Module.Basis (Fin N) ℝ (Fin N → ℝ) :=
  (Pi.basisFun ℝ (Fin N)).map
    (LinearMap.GeneralLinearGroup.generalLinearEquiv ℝ (Fin N → ℝ)
      (Units.map Matrix.toLinAlgEquiv'.toMonoidHom u))

/-- Evaluation of `rightEigBasis u` recovers `rightEigVec u`. -/
@[simp]
theorem rightEigBasis_apply {N : ℕ} (u : GL (Fin N) ℝ) (j : Fin N) :
    rightEigBasis u j = rightEigVec u j := by
  change (u : Matrix (Fin N) (Fin N) ℝ) *ᵥ Pi.basisFun ℝ (Fin N) j = rightEigVec u j
  ext i
  simp [Pi.basisFun_apply, Matrix.mulVec_single, rightEigVec_apply]

/-- Coordinates in `rightEigBasis u` are given by dot products with `leftEigVec u`. -/
@[simp]
theorem rightEigBasis_repr {N : ℕ} (u : GL (Fin N) ℝ) (z : Fin N → ℝ) (j : Fin N) :
    (rightEigBasis u).repr z j = leftEigVec u j ⬝ᵥ z := by
  have hsum : z = ∑ k : Fin N, (leftEigVec u k ⬝ᵥ z) • rightEigBasis u k := by
    simpa [rightEigBasis_apply] using (sum_leftEigVec_dotProduct_smul_rightEigVec u z).symm
  conv_lhs => rw [hsum]
  simp [-rightEigBasis_apply, Finsupp.single_apply]

/-- For a strictly hyperbolic matrix `A`, any nonzero right eigenvector `(e, μ)` is a nonzero
scalar multiple of a unique right eigenvector column `rightEigVec u j₀` with `d j₀ = μ`. -/
theorem exists_eigenvector_eq_smul_rightEigVec_of_strictlyHyperbolic {N : ℕ}
    {A : Matrix (Fin N) (Fin N) ℝ} {u : GL (Fin N) ℝ} {d : Fin N → ℝ} {e : Fin N → ℝ} {μ : ℝ}
    (hu : ((u⁻¹ : GL (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ) * A *
      (u : Matrix (Fin N) (Fin N) ℝ) = Matrix.diagonal d)
    (hd : Function.Injective d) (he0 : e ≠ 0) (he : A *ᵥ e = μ • e) :
    ∃ j₀ : Fin N, d j₀ = μ ∧ ∃ α : ℝ, α ≠ 0 ∧ e = α • rightEigVec u j₀ := by
  have hdiag : ∀ i : Fin N, A.toLin' (rightEigBasis u i) = d i • rightEigBasis u i := by
    intro i
    rw [rightEigBasis_apply, Matrix.toLin'_apply]
    exact mulVec_rightEigVec hu i
  obtain ⟨j₀, hj₀, hmem⟩ :=
    (rightEigBasis u).exists_apply_eq_and_mem_span_singleton hdiag hd he0 he
  rw [rightEigBasis_apply, Submodule.mem_span_singleton] at hmem
  obtain ⟨α, rfl⟩ := hmem
  have hα : α ≠ 0 := by
    intro h0
    apply he0
    simp [h0]
  exact ⟨j₀, hj₀, α, hα, rfl⟩

/-- Any left eigenvector `w` of a strictly hyperbolic matrix `A` for eigenvalue `d j₀` is a scalar
multiple of `leftEigVec u j₀`. -/
theorem leftEigVec_eq_smul_of_strictlyHyperbolic {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    {u : GL (Fin N) ℝ} {d : Fin N → ℝ} {w : Fin N → ℝ} {j₀ : Fin N}
    (hu : ((u⁻¹ : GL (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ) * A *
      (u : Matrix (Fin N) (Fin N) ℝ) = Matrix.diagonal d)
    (hd : Function.Injective d) (hw : w ᵥ* A = d j₀ • w) :
    w = (w ⬝ᵥ rightEigVec u j₀) • leftEigVec u j₀ := by
  have hzero : ∀ i : Fin N, i ≠ j₀ → w ⬝ᵥ rightEigVec u i = 0 := by
    intro i hi
    have hdot : (w ⬝ᵥ rightEigVec u i) * d i = (w ⬝ᵥ rightEigVec u i) * d j₀ := by
      calc (w ⬝ᵥ rightEigVec u i) * d i
          = w ⬝ᵥ (d i • rightEigVec u i) := by rw [dotProduct_smul, smul_eq_mul, mul_comm]
        _ = w ⬝ᵥ (A *ᵥ rightEigVec u i) := by rw [mulVec_rightEigVec hu i]
        _ = (w ᵥ* A) ⬝ᵥ rightEigVec u i := Matrix.dotProduct_mulVec w A (rightEigVec u i)
        _ = (d j₀ • w) ⬝ᵥ rightEigVec u i := by rw [hw]
        _ = (w ⬝ᵥ rightEigVec u i) * d j₀ := by rw [smul_dotProduct, smul_eq_mul, mul_comm]
    have hsub : (w ⬝ᵥ rightEigVec u i) * (d i - d j₀) = 0 := by linarith
    exact (mul_eq_zero.mp hsub).resolve_right (sub_ne_zero.mpr (hd.ne hi))
  calc w = ∑ i : Fin N, (w ⬝ᵥ rightEigVec u i) • leftEigVec u i :=
        (sum_dotProduct_rightEigVec_smul_leftEigVec u w).symm
    _ = (w ⬝ᵥ rightEigVec u j₀) • leftEigVec u j₀ :=
        Finset.sum_eq_single j₀ (fun i _ hi ↦ by rw [hzero i hi, zero_smul]) (by simp)

/-- For a strictly hyperbolic matrix `A`, any nonzero left eigenvector `w` and nonzero right
eigenvector `e` with the same eigenvalue satisfy `w ⬝ᵥ e ≠ 0`. -/
theorem dotProduct_ne_zero_of_vecMul_eq_smul {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    {e w : Fin N → ℝ} {μ : ℝ} (hA : IsStrictlyHyperbolicMatrix A)
    (he0 : e ≠ 0) (he : A *ᵥ e = μ • e) (hw0 : w ≠ 0) (hw : w ᵥ* A = μ • w) :
    w ⬝ᵥ e ≠ 0 := by
  obtain ⟨u, d, hu, hd⟩ := hA
  obtain ⟨j₀, hj₀, α, hα, rfl⟩ :=
    exists_eigenvector_eq_smul_rightEigVec_of_strictlyHyperbolic hu hd he0 he
  rw [← hj₀] at hw
  have hw_eq := leftEigVec_eq_smul_of_strictlyHyperbolic hu hd hw
  have hβ : w ⬝ᵥ rightEigVec u j₀ ≠ 0 := by
    intro h0
    apply hw0
    rw [hw_eq, h0, zero_smul]
  calc w ⬝ᵥ (α • rightEigVec u j₀)
      = ((w ⬝ᵥ rightEigVec u j₀) • leftEigVec u j₀) ⬝ᵥ (α • rightEigVec u j₀) := by
        nth_rw 1 [hw_eq]
    _ = ((w ⬝ᵥ rightEigVec u j₀) * α) * (leftEigVec u j₀ ⬝ᵥ rightEigVec u j₀) := by
        rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
        ring
    _ = (w ⬝ᵥ rightEigVec u j₀) * α := by
        rw [leftEigVec_dotProduct_rightEigVec,
          ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), mul_one]
    _ ≠ 0 := mul_ne_zero hβ hα

/-- Existence of a paired left eigenvector for a strictly hyperbolic matrix: given a nonzero right
eigenvector `(e, μ)`, there exists `eL` such that `eL ᵥ* A = μ • eL` and `eL ⬝ᵥ e ≠ 0`. -/
theorem exists_leftEigVec_of_strictlyHyperbolic {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    {e : Fin N → ℝ} {μ : ℝ} (hA : IsStrictlyHyperbolicMatrix A)
    (he0 : e ≠ 0) (he : A *ᵥ e = μ • e) :
    ∃ eL : Fin N → ℝ, eL ᵥ* A = μ • eL ∧ eL ⬝ᵥ e ≠ 0 := by
  obtain ⟨u, d, hu, hd⟩ := hA
  obtain ⟨j₀, hj₀, α, hα, rfl⟩ :=
    exists_eigenvector_eq_smul_rightEigVec_of_strictlyHyperbolic hu hd he0 he
  refine ⟨leftEigVec u j₀, ?_, ?_⟩
  · rw [← hj₀]
    exact vecMul_leftEigVec hu j₀
  · rw [dotProduct_smul, leftEigVec_dotProduct_rightEigVec,
      ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), smul_eq_mul, mul_one]
    exact hα

/-- Eigenspace simplicity under strict hyperbolicity: if `A` is strictly hyperbolic and `e ≠ 0`
satisfies `A *ᵥ e = μ • e`, then every `v` solving `(A - μ • 1) *ᵥ v = 0` is a scalar multiple
of `e`. -/
theorem eigenvector_mem_span_of_strictlyHyperbolic {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    {e v : Fin N → ℝ} {μ : ℝ} (hA : IsStrictlyHyperbolicMatrix A)
    (he0 : e ≠ 0) (he : A *ᵥ e = μ • e) (hv : (A - μ • 1) *ᵥ v = 0) :
    v ∈ Submodule.span ℝ {e} := by
  have hAv : A *ᵥ v = μ • v := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hv
    exact hv
  obtain ⟨u, d, hu, hd⟩ := hA
  obtain ⟨j₀, hj₀, α, hα, rfl⟩ :=
    exists_eigenvector_eq_smul_rightEigVec_of_strictlyHyperbolic hu hd he0 he
  have hzero : ∀ j : Fin N, j ≠ j₀ → leftEigVec u j ⬝ᵥ v = 0 := by
    intro j hj
    have hdot : d j * (leftEigVec u j ⬝ᵥ v) = μ * (leftEigVec u j ⬝ᵥ v) := by
      calc d j * (leftEigVec u j ⬝ᵥ v)
          = (d j • leftEigVec u j) ⬝ᵥ v := by rw [smul_dotProduct, smul_eq_mul]
        _ = (leftEigVec u j ᵥ* A) ⬝ᵥ v := by rw [vecMul_leftEigVec hu j]
        _ = leftEigVec u j ⬝ᵥ (A *ᵥ v) := (Matrix.dotProduct_mulVec _ A v).symm
        _ = leftEigVec u j ⬝ᵥ (μ • v) := by rw [hAv]
        _ = μ * (leftEigVec u j ⬝ᵥ v) := by rw [dotProduct_smul, smul_eq_mul]
    rw [← hj₀] at hdot
    have hsub : (d j - d j₀) * (leftEigVec u j ⬝ᵥ v) = 0 := by linear_combination hdot
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr (hd.ne hj))
  have hv_eq : v = ((leftEigVec u j₀ ⬝ᵥ v) / α) • (α • rightEigVec u j₀) := by
    calc v = ∑ j : Fin N, (leftEigVec u j ⬝ᵥ v) • rightEigVec u j :=
          (sum_leftEigVec_dotProduct_smul_rightEigVec u v).symm
      _ = (leftEigVec u j₀ ⬝ᵥ v) • rightEigVec u j₀ :=
          Finset.sum_eq_single j₀ (fun j _ hj ↦ by rw [hzero j hj, zero_smul]) (by simp)
      _ = ((leftEigVec u j₀ ⬝ᵥ v) / α) • (α • rightEigVec u j₀) := by
          rw [smul_smul, div_mul_cancel₀ _ hα]
  rw [hv_eq]
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

/-- Counterexample for repeated eigenvalues: `1 : Matrix (Fin 2) (Fin 2) ℝ` admits an eigenvector
`e = ![1, 0]` for `μ = 1` and a vector `v = ![0, 1]` satisfying `(1 - 1 • 1) *ᵥ v = 0` that is not
in `Submodule.span ℝ {e}`. -/
theorem not_forall_eigenvector_parallel_of_repeated :
    ∃ (e v : Fin 2 → ℝ),
      e ≠ 0 ∧
      (1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ e = (1 : ℝ) • e ∧
      ((1 : Matrix (Fin 2) (Fin 2) ℝ) - (1 : ℝ) • 1) *ᵥ v = 0 ∧
      v ∉ Submodule.span ℝ {e} := by
  refine ⟨![1, 0], ![0, 1], ?_, by simp, by simp, ?_⟩
  · intro h
    have h0 := congr_fun h 0
    simp at h0
  · rw [Submodule.mem_span_singleton]
    rintro ⟨c, hc⟩
    have h1 := congr_fun hc 1
    simp at h1

/-- Explicit spectral preimage solving `(A - d i₀ • 1) *ᵥ h = z` for any `z` orthogonal to
`leftEigVec u i₀`. -/
def spectralPreimage {N : ℕ} (u : GL (Fin N) ℝ) (d : Fin N → ℝ) (i₀ : Fin N)
    (z : Fin N → ℝ) : Fin N → ℝ :=
  ∑ j ∈ Finset.univ.erase i₀, ((leftEigVec u j ⬝ᵥ z) / (d j - d i₀)) • rightEigVec u j

/-- Definitional expansion of `spectralPreimage`. -/
@[simp, grind =]
theorem spectralPreimage_def {N : ℕ} (u : GL (Fin N) ℝ) (d : Fin N → ℝ) (i₀ : Fin N)
    (z : Fin N → ℝ) :
    spectralPreimage u d i₀ z =
      ∑ j ∈ Finset.univ.erase i₀, ((leftEigVec u j ⬝ᵥ z) / (d j - d i₀)) • rightEigVec u j :=
  rfl

/-- The spectral preimage has zero pairing with `leftEigVec u i₀`. -/
theorem leftEigVec_dotProduct_spectralPreimage {N : ℕ} (u : GL (Fin N) ℝ) (d : Fin N → ℝ)
    (i₀ : Fin N) (z : Fin N → ℝ) :
    leftEigVec u i₀ ⬝ᵥ spectralPreimage u d i₀ z = 0 := by
  rw [spectralPreimage_def, dotProduct_sum]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  have hji : i₀ ≠ j := (Finset.ne_of_mem_erase hj).symm
  rw [dotProduct_smul, leftEigVec_dotProduct_rightEigVec,
    ite_eq_right_iff.mpr (fun h ↦ absurd h hji), smul_zero]

/-- Spectral preimage solvability: if `u⁻¹ * A * u = Matrix.diagonal d`, `d` is injective, and
`leftEigVec u i₀ ⬝ᵥ z = 0`, then `(A - d i₀ • 1) *ᵥ spectralPreimage u d i₀ z = z`. -/
theorem mulVec_sub_smul_spectralPreimage {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    {u : GL (Fin N) ℝ} {d : Fin N → ℝ} {i₀ : Fin N} {z : Fin N → ℝ}
    (hu : ((u⁻¹ : GL (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ) * A *
      (u : Matrix (Fin N) (Fin N) ℝ) = Matrix.diagonal d)
    (hd : Function.Injective d) (hz : leftEigVec u i₀ ⬝ᵥ z = 0) :
    (A - d i₀ • 1) *ᵥ spectralPreimage u d i₀ z = z := by
  have hcol (j : Fin N) : (A - d i₀ • 1) *ᵥ rightEigVec u j = (d j - d i₀) • rightEigVec u j := by
    rw [Matrix.sub_mulVec, mulVec_rightEigVec hu j, Matrix.smul_mulVec, Matrix.one_mulVec,
      sub_smul]
  rw [spectralPreimage_def, Matrix.mulVec_sum]
  have hterm :
      (∑ j ∈ Finset.univ.erase i₀,
        (A - d i₀ • 1) *ᵥ (((leftEigVec u j ⬝ᵥ z) / (d j - d i₀)) • rightEigVec u j)) =
      ∑ j ∈ Finset.univ.erase i₀, (leftEigVec u j ⬝ᵥ z) • rightEigVec u j := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hne : d j - d i₀ ≠ 0 := sub_ne_zero.mpr (hd.ne (Finset.ne_of_mem_erase hj))
    rw [Matrix.mulVec_smul, hcol j, smul_smul, div_mul_cancel₀ _ hne]
  rw [hterm]
  calc (∑ j ∈ Finset.univ.erase i₀, (leftEigVec u j ⬝ᵥ z) • rightEigVec u j)
      = (∑ j : Fin N, (leftEigVec u j ⬝ᵥ z) • rightEigVec u j) := by
        refine Finset.sum_erase_eq_sub ?_ |>.trans ?_
        · exact Finset.mem_univ i₀
        · rw [hz, zero_smul, sub_zero]
    _ = z := sum_leftEigVec_dotProduct_smul_rightEigVec u z

/-- Spectral preimage solvability under an arbitrary nonzero left eigenvector `eL` for `d i₀`:
if `eL ᵥ* A = d i₀ • eL` and `eL ⬝ᵥ z = 0`, then
`(A - d i₀ • 1) *ᵥ spectralPreimage u d i₀ z = z`. -/
theorem mulVec_sub_smul_spectralPreimage_of_leftEigVec {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    {u : GL (Fin N) ℝ} {d : Fin N → ℝ} {i₀ : Fin N} {eL z : Fin N → ℝ}
    (hu : ((u⁻¹ : GL (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ) * A *
      (u : Matrix (Fin N) (Fin N) ℝ) = Matrix.diagonal d)
    (hd : Function.Injective d) (heL0 : eL ≠ 0) (heL : eL ᵥ* A = d i₀ • eL)
    (hz : eL ⬝ᵥ z = 0) :
    (A - d i₀ • 1) *ᵥ spectralPreimage u d i₀ z = z := by
  have heL_eq := leftEigVec_eq_smul_of_strictlyHyperbolic hu hd heL
  have hcoef : eL ⬝ᵥ rightEigVec u i₀ ≠ 0 := by
    intro h0
    apply heL0
    rw [heL_eq, h0, zero_smul]
  have hz' : leftEigVec u i₀ ⬝ᵥ z = 0 := by
    rw [heL_eq, smul_dotProduct, smul_eq_mul] at hz
    exact (mul_eq_zero.mp hz).resolve_left hcoef
  exact mulVec_sub_smul_spectralPreimage hu hd hz'

end Eigenbases

/-! ### 4. Shock-centered coordinates, linear advection, and Appendix A smoothness -/

section LeadingOrderAndAppendixA

/-- Shock-centered dependent function `f'(x', τ) = f(x_* + x', t_* - τ) - f_*`. -/
def shockCenteredFun {N : ℕ} (f : ℝ × ℝ → Fin N → ℝ) (xStar tStar : ℝ)
    (fStar : Fin N → ℝ) (p : ℝ × ℝ) : Fin N → ℝ :=
  f (xStar + p.1, tStar - p.2) - fStar

/-- Evaluation formula for `shockCenteredFun`. -/
@[simp, grind =]
theorem shockCenteredFun_apply {N : ℕ} (f : ℝ × ℝ → Fin N → ℝ) (xStar tStar : ℝ)
    (fStar : Fin N → ℝ) (p : ℝ × ℝ) :
    shockCenteredFun f xStar tStar fStar p = f (xStar + p.1, tStar - p.2) - fStar :=
  rfl

/-- Classical solution predicate in shock-centered `(x', τ)` coordinates:
`∂_τ f' + M(f_* + f') *ᵥ ∂_{x'} f' = 0` on `U'`. -/
def IsShockFrameHyperbolicPDESol {N : ℕ} (M : (Fin N → ℝ) → Matrix (Fin N) (Fin N) ℝ)
    (fStar : Fin N → ℝ) (U' : Set (ℝ × ℝ)) (f' : ℝ × ℝ → Fin N → ℝ) : Prop :=
  ∀ p ∈ U',
    DifferentiableAt ℝ (fun y ↦ f' (y, p.2)) p.1 ∧
      DifferentiableAt ℝ (fun s ↦ f' (p.1, s)) p.2 ∧
      deriv (fun s ↦ f' (p.1, s)) p.2 + M (fStar + f' p) *ᵥ deriv (fun y ↦ f' (y, p.2)) p.1 = 0

/-- Pointwise unfolding of `IsShockFrameHyperbolicPDESol`. -/
@[grind =]
theorem isShockFrameHyperbolicPDESol_iff {N : ℕ}
    {M : (Fin N → ℝ) → Matrix (Fin N) (Fin N) ℝ} {fStar : Fin N → ℝ} {U' : Set (ℝ × ℝ)}
    {f' : ℝ × ℝ → Fin N → ℝ} :
    IsShockFrameHyperbolicPDESol M fStar U' f' ↔
      ∀ p ∈ U',
        DifferentiableAt ℝ (fun y ↦ f' (y, p.2)) p.1 ∧
          DifferentiableAt ℝ (fun s ↦ f' (p.1, s)) p.2 ∧
          deriv (fun s ↦ f' (p.1, s)) p.2 +
            M (fStar + f' p) *ᵥ deriv (fun y ↦ f' (y, p.2)) p.1 = 0 :=
  Iff.rfl

private lemma shockCentered_slice_x {N : ℕ} (f : ℝ × ℝ → Fin N → ℝ) (xStar tStar : ℝ)
    (fStar : Fin N → ℝ) (p : ℝ × ℝ) :
    (DifferentiableAt ℝ (fun y ↦ shockCenteredFun f xStar tStar fStar (y, p.2)) p.1 ↔
      DifferentiableAt ℝ (fun y ↦ f (y, tStar - p.2)) (xStar + p.1)) ∧
    (DifferentiableAt ℝ (fun y ↦ f (y, tStar - p.2)) (xStar + p.1) →
      deriv (fun y ↦ shockCenteredFun f xStar tStar fStar (y, p.2)) p.1 =
        deriv (fun y ↦ f (y, tStar - p.2)) (xStar + p.1)) := by
  refine ⟨⟨fun h ↦ ?_, fun h ↦ ?_⟩, fun h ↦ ?_⟩
  · have hd : HasDerivAt (fun y : ℝ ↦ f (y, tStar - p.2))
        (deriv (fun y ↦ shockCenteredFun f xStar tStar fStar (y, p.2)) p.1) (xStar + p.1) := by
      have hid : (fun y : ℝ ↦ f (y, tStar - p.2)) =
          fun y ↦ shockCenteredFun f xStar tStar fStar (y - xStar, p.2) + fStar := by
        ext y i
        simp [shockCenteredFun_apply, add_sub_cancel]
      rw [hid]
      have h' : HasDerivAt (fun y ↦ shockCenteredFun f xStar tStar fStar (y, p.2))
          (deriv (fun y ↦ shockCenteredFun f xStar tStar fStar (y, p.2)) p.1)
          (xStar + p.1 - xStar) := by
        simpa [add_sub_cancel_left] using h.hasDerivAt
      exact (h'.comp_sub_const (xStar + p.1) xStar).add_const fStar
    exact hd.differentiableAt
  · exact ((h.hasDerivAt.comp_const_add xStar p.1).sub_const fStar).differentiableAt
  · exact ((h.hasDerivAt.comp_const_add xStar p.1).sub_const fStar).deriv

private lemma shockCentered_slice_t {N : ℕ} (f : ℝ × ℝ → Fin N → ℝ) (xStar tStar : ℝ)
    (fStar : Fin N → ℝ) (p : ℝ × ℝ) :
    (DifferentiableAt ℝ (fun s ↦ shockCenteredFun f xStar tStar fStar (p.1, s)) p.2 ↔
      DifferentiableAt ℝ (fun s ↦ f (xStar + p.1, s)) (tStar - p.2)) ∧
    (DifferentiableAt ℝ (fun s ↦ f (xStar + p.1, s)) (tStar - p.2) →
      deriv (fun s ↦ shockCenteredFun f xStar tStar fStar (p.1, s)) p.2 =
        -deriv (fun s ↦ f (xStar + p.1, s)) (tStar - p.2)) := by
  refine ⟨⟨fun h ↦ ?_, fun h ↦ ?_⟩, fun h ↦ ?_⟩
  · have hd : HasDerivAt (fun s : ℝ ↦ f (xStar + p.1, s))
        (-deriv (fun s ↦ shockCenteredFun f xStar tStar fStar (p.1, s)) p.2) (tStar - p.2) := by
      have hid : (fun s : ℝ ↦ f (xStar + p.1, s)) =
          fun s ↦ shockCenteredFun f xStar tStar fStar (p.1, tStar - s) + fStar := by
        ext s i
        simp [shockCenteredFun_apply, sub_sub_cancel]
      rw [hid]
      have h' : HasDerivAt (fun s ↦ shockCenteredFun f xStar tStar fStar (p.1, s))
          (deriv (fun s ↦ shockCenteredFun f xStar tStar fStar (p.1, s)) p.2)
          (tStar - (tStar - p.2)) := by
        simpa [sub_sub_cancel] using h.hasDerivAt
      exact (h'.comp_const_sub tStar (tStar - p.2)).add_const fStar
    exact hd.differentiableAt
  · exact ((h.hasDerivAt.comp_const_sub tStar p.2).sub_const fStar).differentiableAt
  · exact ((h.hasDerivAt.comp_const_sub tStar p.2).sub_const fStar).deriv

/-- Exact equivalence between `eq:hyperbolic_PDE` in `(x, t)` coordinates and its shock-frame
form `∂_τ f' + M(f_* + f') *ᵥ ∂_{x'} f' = 0`. -/
theorem shockCentered_pde_iff {N : ℕ} (M : (Fin N → ℝ) → Matrix (Fin N) (Fin N) ℝ)
    (xStar tStar : ℝ) (fStar : Fin N → ℝ) (U : Set (ℝ × ℝ)) (f : ℝ × ℝ → Fin N → ℝ) :
    IsClassicalHyperbolicPDESol M U f ↔
      IsShockFrameHyperbolicPDESol M fStar
        ((fun p : ℝ × ℝ ↦ (xStar + p.1, tStar - p.2)) ⁻¹' U)
        (shockCenteredFun f xStar tStar fStar) := by
  rw [isClassicalHyperbolicPDESol_iff, isShockFrameHyperbolicPDESol_iff]
  refine ⟨fun h p hp ↦ ?_, fun h q hq ↦ ?_⟩
  · obtain ⟨hx, ht, heq⟩ := h (xStar + p.1, tStar - p.2) hp
    have sx := shockCentered_slice_x f xStar tStar fStar p
    have st := shockCentered_slice_t f xStar tStar fStar p
    refine ⟨sx.1.mpr hx, st.1.mpr ht, ?_⟩
    rw [st.2 ht, sx.2 hx]
    change -deriv (fun s ↦ f (xStar + p.1, s)) (tStar - p.2) +
      M (fStar + (f (xStar + p.1, tStar - p.2) - fStar)) *ᵥ
        deriv (fun y ↦ f (y, tStar - p.2)) (xStar + p.1) = 0
    rw [add_sub_cancel, heq, neg_add_cancel]
  · let p : ℝ × ℝ := (q.1 - xStar, tStar - q.2)
    have hp : (xStar + p.1, tStar - p.2) ∈ U := by
      simpa [p, add_sub_cancel, sub_sub_cancel] using hq
    obtain ⟨hx', ht', heq'⟩ := h p hp
    have sx := shockCentered_slice_x f xStar tStar fStar p
    have st := shockCentered_slice_t f xStar tStar fStar p
    have hx : DifferentiableAt ℝ (fun y ↦ f (y, q.2)) q.1 := by
      simpa [p, add_sub_cancel, sub_sub_cancel] using sx.1.mp hx'
    have ht : DifferentiableAt ℝ (fun s ↦ f (q.1, s)) q.2 := by
      simpa [p, add_sub_cancel, sub_sub_cancel] using st.1.mp ht'
    refine ⟨hx, ht, ?_⟩
    have hx_p : DifferentiableAt ℝ (fun y ↦ f (y, tStar - p.2)) (xStar + p.1) := by
      simpa [p, add_sub_cancel, sub_sub_cancel] using hx
    have ht_p : DifferentiableAt ℝ (fun s ↦ f (xStar + p.1, s)) (tStar - p.2) := by
      simpa [p, add_sub_cancel, sub_sub_cancel] using ht
    rw [st.2 ht_p, sx.2 hx_p] at heq'
    have hqeq : (xStar + p.1, tStar - p.2) = q := by
      ext <;> simp [p]
    rw [shockCenteredFun_apply, hqeq, add_sub_cancel, neg_add_eq_zero] at heq'
    simpa [p, add_sub_cancel, sub_sub_cancel] using heq'

/-- Classical solution of the leading-order constant-coefficient linear advection system
`∂_τ f' + A *ᵥ ∂_{x'} f' = 0` on `U`. -/
def IsLinearAdvectionSol {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (U : Set (ℝ × ℝ))
    (f' : ℝ × ℝ → Fin N → ℝ) : Prop :=
  ∀ p ∈ U,
    DifferentiableAt ℝ (fun y ↦ f' (y, p.2)) p.1 ∧
      DifferentiableAt ℝ (fun s ↦ f' (p.1, s)) p.2 ∧
      deriv (fun s ↦ f' (p.1, s)) p.2 + A *ᵥ deriv (fun y ↦ f' (y, p.2)) p.1 = 0

/-- Pointwise unfolding of `IsLinearAdvectionSol`. -/
@[grind =]
theorem isLinearAdvectionSol_iff {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} {U : Set (ℝ × ℝ)}
    {f' : ℝ × ℝ → Fin N → ℝ} :
    IsLinearAdvectionSol A U f' ↔
      ∀ p ∈ U,
        DifferentiableAt ℝ (fun y ↦ f' (y, p.2)) p.1 ∧
          DifferentiableAt ℝ (fun s ↦ f' (p.1, s)) p.2 ∧
          deriv (fun s ↦ f' (p.1, s)) p.2 + A *ᵥ deriv (fun y ↦ f' (y, p.2)) p.1 = 0 :=
  Iff.rfl

/-- Domain monotonicity for `IsLinearAdvectionSol`. -/
theorem IsLinearAdvectionSol.mono {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    {U₁ U₂ : Set (ℝ × ℝ)} {f' : ℝ × ℝ → Fin N → ℝ}
    (h : IsLinearAdvectionSol A U₂ f') (hU : U₁ ⊆ U₂) :
    IsLinearAdvectionSol A U₁ f' :=
  fun p hp ↦ h p (hU hp)

/-- Equivalence between `IsLinearAdvectionSol A` and `IsClassicalHyperbolicPDESol (fun _ ↦ -A)`. -/
theorem isLinearAdvectionSol_iff_isClassicalHyperbolicPDESol {N : ℕ}
    {A : Matrix (Fin N) (Fin N) ℝ} {U : Set (ℝ × ℝ)} {f' : ℝ × ℝ → Fin N → ℝ} :
    IsLinearAdvectionSol A U f' ↔ IsClassicalHyperbolicPDESol (fun _ ↦ -A) U f' := by
  simp only [isLinearAdvectionSol_iff, isClassicalHyperbolicPDESol_iff, Matrix.neg_mulVec,
    add_eq_zero_iff_eq_neg]

/-- The leading-order traveling-wave superposition `∑ a, g a (x' - d a * τ) • v a`. -/
def leadingOrderWave {N : ℕ} (v : Fin N → Fin N → ℝ) (d : Fin N → ℝ)
    (g : Fin N → ℝ → ℝ) (p : ℝ × ℝ) : Fin N → ℝ :=
  ∑ a : Fin N, g a (p.1 - d a * p.2) • v a

/-- Evaluation formula for `leadingOrderWave`. -/
@[simp, grind =]
theorem leadingOrderWave_apply {N : ℕ} (v : Fin N → Fin N → ℝ) (d : Fin N → ℝ)
    (g : Fin N → ℝ → ℝ) (p : ℝ × ℝ) :
    leadingOrderWave v d g p = ∑ a : Fin N, g a (p.1 - d a * p.2) • v a :=
  rfl

/-- Any traveling-wave superposition along eigenvectors `MStar *ᵥ v a = d a • v a` with
differentiable wave profiles `g a` solves the linear advection equation `IsLinearAdvectionSol`. -/
theorem leadingOrderWave_isLinearAdvectionSol_of_mulVec_eq {N : ℕ}
    {MStar : Matrix (Fin N) (Fin N) ℝ} {v : Fin N → Fin N → ℝ} {d : Fin N → ℝ}
    {g : Fin N → ℝ → ℝ} (hv : ∀ a, MStar *ᵥ v a = d a • v a)
    (hg : ∀ a, Differentiable ℝ (g a)) :
    IsLinearAdvectionSol MStar Set.univ (leadingOrderWave v d g) := by
  intro p _
  have hx_term : ∀ a : Fin N,
      HasDerivAt (fun y : ℝ ↦ g a (y - d a * p.2) • v a)
        (deriv (g a) (p.1 - d a * p.2) • v a) p.1 := fun a ↦ by
    have hinner : HasDerivAt (fun y : ℝ ↦ y - d a * p.2) 1 p.1 :=
      (hasDerivAt_id p.1).sub_const (d a * p.2)
    have hcomp := (hg a (p.1 - d a * p.2)).hasDerivAt.comp p.1 hinner
    rw [mul_one] at hcomp
    exact hcomp.smul_const (v a)
  have ht_term : ∀ a : Fin N,
      HasDerivAt (fun s : ℝ ↦ g a (p.1 - d a * s) • v a)
        ((-(d a * deriv (g a) (p.1 - d a * p.2))) • v a) p.2 := fun a ↦ by
    have hinner : HasDerivAt (fun s : ℝ ↦ p.1 - d a * s) (-d a) p.2 := by
      simpa using ((hasDerivAt_id p.2).const_mul (d a)).const_sub p.1
    have hcomp := (hg a (p.1 - d a * p.2)).hasDerivAt.comp p.2 hinner
    rw [show deriv (g a) (p.1 - d a * p.2) * (-d a) =
      -(d a * deriv (g a) (p.1 - d a * p.2)) by ring] at hcomp
    exact hcomp.smul_const (v a)
  have hx : HasDerivAt (fun y : ℝ ↦ leadingOrderWave v d g (y, p.2))
      (∑ a : Fin N, deriv (g a) (p.1 - d a * p.2) • v a) p.1 := by
    simpa only [leadingOrderWave_apply] using HasDerivAt.fun_sum (fun a _ ↦ hx_term a)
  have ht : HasDerivAt (fun s : ℝ ↦ leadingOrderWave v d g (p.1, s))
      (∑ a : Fin N, (-(d a * deriv (g a) (p.1 - d a * p.2))) • v a) p.2 := by
    simpa only [leadingOrderWave_apply] using HasDerivAt.fun_sum (fun a _ ↦ ht_term a)
  refine ⟨hx.differentiableAt, ht.differentiableAt, ?_⟩
  rw [ht.deriv, hx.deriv, Matrix.mulVec_sum]
  calc (∑ a : Fin N, (-(d a * deriv (g a) (p.1 - d a * p.2))) • v a) +
        ∑ a : Fin N, MStar *ᵥ (deriv (g a) (p.1 - d a * p.2) • v a)
      = ∑ a : Fin N, ((-(d a * deriv (g a) (p.1 - d a * p.2))) • v a +
          MStar *ᵥ (deriv (g a) (p.1 - d a * p.2) • v a)) := Finset.sum_add_distrib.symm
    _ = ∑ a : Fin N, (0 : Fin N → ℝ) := by
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Matrix.mulVec_smul, hv a, smul_smul, neg_smul, mul_comm (deriv (g a) _),
          neg_add_cancel]
    _ = 0 := Finset.sum_const_zero

/-- The right-eigenvector traveling-wave superposition
`f'(x', τ) = ∑ a, g a (x' - d a * τ) • rightEigVec u a` solves `IsLinearAdvectionSol MStar`. -/
theorem leadingOrderWave_isLinearAdvectionSol {N : ℕ} {MStar : Matrix (Fin N) (Fin N) ℝ}
    {u : GL (Fin N) ℝ} {d : Fin N → ℝ} {g : Fin N → ℝ → ℝ}
    (hu : ((u⁻¹ : GL (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ) * MStar *
      (u : Matrix (Fin N) (Fin N) ℝ) = Matrix.diagonal d)
    (hg : ∀ a, Differentiable ℝ (g a)) :
    IsLinearAdvectionSol MStar Set.univ (leadingOrderWave (rightEigVec u) d g) :=
  leadingOrderWave_isLinearAdvectionSol_of_mulVec_eq (mulVec_rightEigVec hu) hg

private lemma aeval_mulVec_of_mulVec_eq_smul {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    {v : Fin N → ℝ} {μ : ℝ} (h : A *ᵥ v = μ • v) (p : ℝ[X]) :
    Polynomial.aeval A p *ᵥ v = p.eval μ • v := by
  induction p using Polynomial.induction_on with
  | C a =>
    rw [Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec,
      Matrix.one_mulVec, Polynomial.eval_C]
  | add p q hp hq =>
    rw [map_add, Matrix.add_mulVec, hp, hq, Polynomial.eval_add, add_smul]
  | monomial n a ih =>
    have hEq : Polynomial.C a * Polynomial.X ^ (n + 1) =
        Polynomial.X * (Polynomial.C a * Polynomial.X ^ n) := by ring
    have heval :
        Polynomial.eval μ (Polynomial.X * (Polynomial.C a * Polynomial.X ^ n)) =
          Polynomial.eval μ (Polynomial.C a * Polynomial.X ^ n) * μ := by
      rw [Polynomial.eval_mul, Polynomial.eval_X, mul_comm]
    rw [hEq, map_mul, Polynomial.aeval_X, ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, h,
      smul_smul, heval, ← smul_smul]

/-- Appendix A spectral annihilator identity: multiplying `∑ a, c a • rightEigVec u a` by
`∏ a ∈ Finset.univ.erase b, (MStar - d a • 1)` isolates the `b`-th eigenmode scaled by
`∏ a ∈ Finset.univ.erase b, (d b - d a)`. -/
theorem aeval_erase_prod_mulVec_leadingOrder {N : ℕ} {MStar : Matrix (Fin N) (Fin N) ℝ}
    {u : GL (Fin N) ℝ} {d : Fin N → ℝ} {c : Fin N → ℝ} (b : Fin N)
    (hu : ((u⁻¹ : GL (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ) * MStar *
      (u : Matrix (Fin N) (Fin N) ℝ) = Matrix.diagonal d) :
    (Polynomial.aeval MStar
        (∏ a ∈ Finset.univ.erase b, (Polynomial.X - Polynomial.C (d a)))) *ᵥ
        (∑ a : Fin N, c a • rightEigVec u a) =
      (∏ a ∈ Finset.univ.erase b, (d b - d a)) • (c b • rightEigVec u b) := by
  let p : ℝ[X] := ∏ a ∈ Finset.univ.erase b, (Polynomial.X - Polynomial.C (d a))
  rw [Matrix.mulVec_sum]
  have hterm :
      (∑ a : Fin N, Polynomial.aeval MStar p *ᵥ (c a • rightEigVec u a)) =
        ∑ a : Fin N, (p.eval (d a) * c a) • rightEigVec u a := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Matrix.mulVec_smul, aeval_mulVec_of_mulVec_eq_smul (mulVec_rightEigVec hu a) p,
      smul_smul, mul_comm]
  rw [hterm]
  refine (Finset.sum_eq_single b (fun a _ hab ↦ ?_) (by simp)).trans ?_
  · have ha : a ∈ Finset.univ.erase b := Finset.mem_erase.mpr ⟨hab, Finset.mem_univ a⟩
    have hp0 : p.eval (d a) = 0 := by
      dsimp [p]
      rw [Polynomial.eval_prod]
      refine Finset.prod_eq_zero ha ?_
      simp
    rw [hp0, zero_mul, zero_smul]
  · have hpb : p.eval (d b) = ∏ a ∈ Finset.univ.erase b, (d b - d a) := by
      dsimp [p]
      rw [Polynomial.eval_prod]
      refine Finset.prod_congr rfl fun a _ ↦ ?_
      simp
    rw [hpb, smul_smul]

/-- Specialization of `aeval_erase_prod_mulVec_leadingOrder` to the leading-order traveling-wave
superposition `leadingOrderWave (rightEigVec u) d g p`. -/
theorem aeval_erase_prod_mulVec_leadingOrderWave {N : ℕ} {MStar : Matrix (Fin N) (Fin N) ℝ}
    {u : GL (Fin N) ℝ} {d : Fin N → ℝ} {g : Fin N → ℝ → ℝ} (b : Fin N) (p : ℝ × ℝ)
    (hu : ((u⁻¹ : GL (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ) * MStar *
      (u : Matrix (Fin N) (Fin N) ℝ) = Matrix.diagonal d) :
    (Polynomial.aeval MStar
        (∏ a ∈ Finset.univ.erase b, (Polynomial.X - Polynomial.C (d a)))) *ᵥ
        leadingOrderWave (rightEigVec u) d g p =
      (∏ a ∈ Finset.univ.erase b, (d b - d a)) •
        (g b (p.1 - d b * p.2) • rightEigVec u b) :=
  aeval_erase_prod_mulVec_leadingOrder b hu

/-- Appendix A smoothness extension: if `MStar` is strictly hyperbolic and the leading-order
traveling-wave superposition `f'(x', τ) = ∑ a, g a (x' - d a * τ) • rightEigVec u a` is `C^n` on
`ℝ × (0, T)` for some `T > 0`, then every profile `g b` is globally `C^n` on `ℝ` and `f'` extends
to a global `C^n` function on `ℝ × ℝ` (in particular smooth at `τ = 0`). -/
theorem contDiff_leadingOrder_extension {N : ℕ} {MStar : Matrix (Fin N) (Fin N) ℝ}
    {u : GL (Fin N) ℝ} {d : Fin N → ℝ} {T : ℝ} {g : Fin N → ℝ → ℝ} {n : WithTop ℕ∞}
    (hu : ((u⁻¹ : GL (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ) * MStar *
      (u : Matrix (Fin N) (Fin N) ℝ) = Matrix.diagonal d)
    (hd : Function.Injective d) (hT : 0 < T)
    (hf' : ContDiffOn ℝ n (leadingOrderWave (rightEigVec u) d g) (Set.univ ×ˢ Set.Ioo 0 T)) :
    (∀ b : Fin N, ContDiff ℝ n (g b)) ∧ ContDiff ℝ n (leadingOrderWave (rightEigVec u) d g) := by
  let τ₀ : ℝ := T / 2
  have hτ₀ : τ₀ ∈ Set.Ioo 0 T := ⟨half_pos hT, half_lt_self hT⟩
  have hopen : IsOpen (Set.univ ×ˢ Set.Ioo (0 : ℝ) T) :=
    (isOpen_univ : IsOpen (Set.univ : Set ℝ)).prod isOpen_Ioo
  have hg : ∀ b : Fin N, ContDiff ℝ n (g b) := by
    intro b
    let p : ℝ[X] := ∏ a ∈ Finset.univ.erase b, (Polynomial.X - Polynomial.C (d a))
    let c_b : ℝ := ∏ a ∈ Finset.univ.erase b, (d b - d a)
    have hc_b : c_b ≠ 0 := Finset.prod_ne_zero_iff.mpr fun a ha ↦
      sub_ne_zero.mpr (hd.ne (Finset.ne_of_mem_erase ha).symm)
    have hformula : ∀ x'' : ℝ,
        g b x'' = c_b⁻¹ * (leftEigVec u b ⬝ᵥ
          ((Polynomial.aeval MStar p) *ᵥ
            leadingOrderWave (rightEigVec u) d g (x'' + d b * τ₀, τ₀))) := by
      intro x''
      rw [leadingOrderWave_apply, aeval_erase_prod_mulVec_leadingOrder b hu,
        dotProduct_smul, dotProduct_smul, leftEigVec_dotProduct_rightEigVec]
      simp only [add_sub_cancel_right, ↓reduceIte, smul_eq_mul, mul_one]
      change g b x'' = c_b⁻¹ * (c_b * g b x'')
      rw [← mul_assoc, inv_mul_cancel₀ hc_b, one_mul]
    rw [funext hformula, contDiff_iff_contDiffAt]
    intro x''
    have hmem : (x'' + d b * τ₀, τ₀) ∈ Set.univ ×ˢ Set.Ioo (0 : ℝ) T :=
      ⟨Set.mem_univ _, hτ₀⟩
    have hf'_at : ContDiffAt ℝ n (leadingOrderWave (rightEigVec u) d g) (x'' + d b * τ₀, τ₀) :=
      hf'.contDiffAt (hopen.mem_nhds hmem)
    have hpath : ContDiffAt ℝ n (fun x : ℝ ↦ (x + d b * τ₀, τ₀)) x'' :=
      (contDiffAt_id.add contDiffAt_const).prodMk contDiffAt_const
    have hcomp : ContDiffAt ℝ n
        (fun x : ℝ ↦ leadingOrderWave (rightEigVec u) d g (x + d b * τ₀, τ₀)) x'' :=
      ContDiffAt.comp (g := leadingOrderWave (rightEigVec u) d g)
        (f := fun x : ℝ ↦ (x + d b * τ₀, τ₀)) x'' hf'_at hpath
    have hmul : ContDiffAt ℝ n
        (fun x : ℝ ↦ (Polynomial.aeval MStar p) *ᵥ
          leadingOrderWave (rightEigVec u) d g (x + d b * τ₀, τ₀)) x'' := by
      rw [contDiffAt_pi]
      intro i
      simp only [Matrix.mulVec, dotProduct]
      refine ContDiffAt.sum fun j _ ↦ contDiffAt_const.mul ((contDiffAt_pi.mp hcomp) j)
    have hdot : ContDiffAt ℝ n
        (fun x : ℝ ↦ leftEigVec u b ⬝ᵥ
          ((Polynomial.aeval MStar p) *ᵥ
            leadingOrderWave (rightEigVec u) d g (x + d b * τ₀, τ₀))) x'' := by
      simp only [dotProduct]
      refine ContDiffAt.sum fun i _ ↦ contDiffAt_const.mul ((contDiffAt_pi.mp hmul) i)
    exact contDiffAt_const.mul hdot
  refine ⟨hg, ?_⟩
  rw [show leadingOrderWave (rightEigVec u) d g =
      fun q : ℝ × ℝ ↦ ∑ a : Fin N, g a (q.1 - d a * q.2) • rightEigVec u a from rfl]
  refine ContDiff.sum fun a _ ↦ ?_
  have harg : ContDiff ℝ n (fun q : ℝ × ℝ ↦ q.1 - d a * q.2) :=
    contDiff_fst.sub (contDiff_const.mul contDiff_snd)
  exact ((hg a).comp harg).smul contDiff_const

/-- Corollary of `contDiff_leadingOrder_extension` when `f'` is `C^n` on `ℝ × (0, ∞)`. -/
theorem contDiff_leadingOrder_extension_Ioi {N : ℕ} {MStar : Matrix (Fin N) (Fin N) ℝ}
    {u : GL (Fin N) ℝ} {d : Fin N → ℝ} {g : Fin N → ℝ → ℝ} {n : WithTop ℕ∞}
    (hu : ((u⁻¹ : GL (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ) * MStar *
      (u : Matrix (Fin N) (Fin N) ℝ) = Matrix.diagonal d)
    (hd : Function.Injective d)
    (hf' : ContDiffOn ℝ n (leadingOrderWave (rightEigVec u) d g) (Set.univ ×ˢ Set.Ioi 0)) :
    (∀ b : Fin N, ContDiff ℝ n (g b)) ∧ ContDiff ℝ n (leadingOrderWave (rightEigVec u) d g) :=
  contDiff_leadingOrder_extension hu hd one_pos
    (hf'.mono (Set.prod_mono_right Set.Ioo_subset_Ioi_self))

end LeadingOrderAndAppendixA

end Papers.arxiv_2511_00672
