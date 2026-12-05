module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ondřej Kubů, Piergiulio Tempesta,
   "Stäckel and Eisenhart lifts, Haantjes geometry and Gravitation", arXiv:2509.19950,
   https://arxiv.org/abs/2509.19950, DOI: https://doi.org/10.1098/rspa.2025.1103. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.PseudoRiemannian.Conformal.ConformalChange
public import PaperLib.Geometry.PseudoRiemannian.Conformal.WeylCurvature
public import PaperLib.Geometry.PseudoRiemannian.Curvature
public import PaperLib.Geometry.PseudoRiemannian.Geodesic
public import Papers.arxiv_2509_19950.EisenhartLift
public import TauCeti.LinearAlgebra.Matrix.Signature

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Logic.Equiv.Fin.Basic
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LocalFrame
import TauCeti.Geometry.Manifold.VectorBundle.Hom
import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Restriction
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Symplectic.Hamiltonian.Standard

/-!
# Stäckel Lift, Platonic Waves, and Conformal Bargmann–Eisenhart Equivalence

This module formalizes Section 6 of Kubů and Tempesta on Platonic waves obtained via the
momentum-dependent Stäckel lift, their contravariant/covariant Lorentzian metrics, Killing
symmetries, null criterion, and conformal Bargmann–Eisenhart equivalence under standard Lean
axioms. Subsection 6.1 (the explicit curved integrable Platonic wave with flat wave fronts) is
formalized in `Papers.arxiv_2509_19950.CurvedPlatonicWave`.

## Main declarations

* `platonicBase2D`, `platonicLift3DMatrix`, `platonicLift4DMatrix`, `inv_platonicLift4DMatrix`,
  `platonicVec`, `platonicRawHamiltonians`, `platonicHamiltonians`,
  `poissonBracket_platonicHamiltonians_eq_zero`: 4D Stäckel lifting matrix, row separation,
  explicit inverse, lifted integrable Hamiltonians, and mutual involution.
* `hamiltonJacobi_platonic_iff_separation`, `platonicConformalFactor`, `platonicDelta`,
  `platonicInvMetric`, `det_platonicInvMetric`, `platonicCovMetric`, `platonicCovMetric_mul_inv`,
  `platonicCovMetric_quadraticForm_eq`: Hamilton–Jacobi separation, contravariant and covariant
  Platonic-wave metric matrices, inverse identity, and quadratic line-element expansion.
* `platonicDomain`, `platonicDu`, `platonicDt`, `platonicMetricOn`, `platonicMetric`,
  `isKillingField_platonicDu`, `isKillingField_platonicDt`, `isNullAt_platonicDu_iff`,
  `platonicBargmannMatrix`, `platonicBargmannMetricOn`,
  `leviCivitaConnection_platonicBargmann_du`, `areConformallyRelated_platonicMetric_bargmann`,
  `platonicBargmannMatrix_submatrix_swap_eq`: smooth nondegenerate metric structure, Killing
  symmetries, null criterion, parallel null field on the associated Bargmann–Eisenhart wave, and
  conformal equivalence when `W₁ = W₂ = 0`.

## Source correspondence

* Kubů and Tempesta, *Stäckel and Eisenhart lifts, Haantjes geometry and Gravitation*
  (`arXiv:2509.19950v4`): Section `\ref{sec:6}` (`\ref{Platonic lift}`).
-/

public section

noncomputable section

open Bundle CovariantDerivative FiberBundle Manifold Set TopologicalSpace VectorField
open scoped ContDiff Gradient InnerProductSpace Manifold Matrix Matrix.Norms.Operator Topology

namespace Papers.arxiv_2509_19950

/-! ### 1. Section 6 Stäckel lifting matrix and Platonic integrable family -/

/-- The constant `2 × 2` base Stäckel matrix `[[0, 1/2], [1, -1/2]]` for the Platonic-wave
construction. -/
def platonicBase2D : PhaseSpace 2 → Matrix (Fin 2) (Fin 2) ℝ :=
  fun _ ↦ !![0, 1 / 2; 1, -(1 / 2)]

/-- Unfolding lemma for `platonicBase2D`. -/
theorem platonicBase2D_def (x : PhaseSpace 2) :
    platonicBase2D x = !![0, 1 / 2; 1, -(1 / 2)] := by rfl

/-- Pointwise evaluation of `platonicBase2D`. -/
@[simp]
theorem platonicBase2D_apply (x : PhaseSpace 2) (i j : Fin 2) :
    platonicBase2D x i j = (!![0, 1 / 2; 1, -(1 / 2)] : Matrix (Fin 2) (Fin 2) ℝ) i j := by rfl

/-- Determinant of `platonicBase2D` equals `-1 / 2`. -/
theorem det_platonicBase2D (x : PhaseSpace 2) : (platonicBase2D x).det = -(1 / 2 : ℝ) := by
  rw [platonicBase2D_def, Matrix.det_fin_two]
  norm_num

/-- `platonicBase2D` is row-separated. -/
theorem isRowSeparated_platonicBase2D : IsRowSeparated platonicBase2D :=
  isRowSeparated_iff.mpr fun _ _ _ _ _ _ ↦ rfl

/-- The `3 × 3` intermediate Stäckel lifting matrix for the Platonic-wave construction. -/
def platonicLift3DMatrix (V₁ V₂ : ℝ → ℝ) : PhaseSpace 3 → Matrix (Fin 3) (Fin 3) ℝ :=
  stackelLiftMatrix platonicBase2D (fun i q _ ↦ if i = 0 then -V₁ q else -V₂ q) (fun _ _ ↦ 1)

/-- Unfolding lemma for `platonicLift3DMatrix`. -/
theorem platonicLift3DMatrix_def (V₁ V₂ : ℝ → ℝ) :
    platonicLift3DMatrix V₁ V₂ =
      stackelLiftMatrix platonicBase2D (fun i q _ ↦ if i = 0 then -V₁ q else -V₂ q)
        (fun _ _ ↦ 1) := by rfl

/-- Determinant of `platonicLift3DMatrix` equals `-1 / 2`. -/
theorem det_platonicLift3DMatrix (V₁ V₂ : ℝ → ℝ) (x : PhaseSpace 3) :
    (platonicLift3DMatrix V₁ V₂ x).det = -(1 / 2 : ℝ) := by
  rw [platonicLift3DMatrix_def, det_stackelLiftMatrix, det_platonicBase2D]
  ring

/-- `platonicLift3DMatrix` is row-separated. -/
theorem isRowSeparated_platonicLift3DMatrix (V₁ V₂ : ℝ → ℝ) :
    IsRowSeparated (platonicLift3DMatrix V₁ V₂) :=
  isRowSeparated_stackelLiftMatrix isRowSeparated_platonicBase2D _ _

/-- The `4 × 4` momentum-dependent Stäckel lifting matrix `ℒ^{(4)}(q, p)` of Section 6,
coordinates `(x¹, x², u, t)` and momenta `(p₁, p₂, p_u, p_t)`. -/
def platonicLift4DMatrix (V₁ V₂ W₁ W₂ : ℝ → ℝ) : PhaseSpace 4 → Matrix (Fin 4) (Fin 4) ℝ :=
  stackelLiftMatrix (platonicLift3DMatrix V₁ V₂)
    (fun i q p ↦ Fin.lastCases (-p) (fun j ↦ if j = 0 then -W₁ q * p else -W₂ q * p) i)
    (fun _ _ ↦ 1)

/-- Unfolding lemma for `platonicLift4DMatrix`. -/
theorem platonicLift4DMatrix_def (V₁ V₂ W₁ W₂ : ℝ → ℝ) :
    platonicLift4DMatrix V₁ V₂ W₁ W₂ =
      stackelLiftMatrix (platonicLift3DMatrix V₁ V₂)
        (fun i q p ↦ Fin.lastCases (-p) (fun j ↦ if j = 0 then -W₁ q * p else -W₂ q * p) i)
        (fun _ _ ↦ 1) := by rfl

/-- Explicit `4 × 4` entrywise matrix form of `platonicLift4DMatrix`. -/
theorem platonicLift4DMatrix_eq_of (V₁ V₂ W₁ W₂ : ℝ → ℝ) (x : PhaseSpace 4) :
    platonicLift4DMatrix V₁ V₂ W₁ W₂ x =
      !![0, 1 / 2, -V₁ (x.1 0), -W₁ (x.1 0) * x.2 0;
         1, -(1 / 2), -V₂ (x.1 1), -W₂ (x.1 1) * x.2 1;
         0, 0, 1, -x.2 2;
         0, 0, 0, 1] := by
  ext i j
  rw [platonicLift4DMatrix_def]
  rcases Fin.eq_castSucc_or_eq_last i with ⟨i', rfl⟩ | rfl <;>
    rcases Fin.eq_castSucc_or_eq_last j with ⟨j', rfl⟩ | rfl
  · rw [stackelLiftMatrix_castSucc_castSucc, platonicLift3DMatrix_def]
    rcases Fin.eq_castSucc_or_eq_last i' with ⟨a, rfl⟩ | rfl <;>
      rcases Fin.eq_castSucc_or_eq_last j' with ⟨b, rfl⟩ | rfl
    · rw [stackelLiftMatrix_castSucc_castSucc, platonicBase2D_def]
      fin_cases a <;> fin_cases b <;> rfl
    · rw [stackelLiftMatrix_castSucc_last]; fin_cases a <;> simp
    · rw [stackelLiftMatrix_last_castSucc]; fin_cases b <;> rfl
    · rw [stackelLiftMatrix_last_last]; rfl
  · rw [stackelLiftMatrix_castSucc_last]
    rcases Fin.eq_castSucc_or_eq_last i' with ⟨a, rfl⟩ | rfl
    · rw [Fin.lastCases_castSucc]; fin_cases a <;> simp
    · rw [Fin.lastCases_last]; rfl
  · rw [stackelLiftMatrix_last_castSucc]; fin_cases j' <;> rfl
  · rw [stackelLiftMatrix_last_last]; rfl

/-- Determinant of `platonicLift4DMatrix` equals `-1 / 2`. -/
theorem det_platonicLift4DMatrix (V₁ V₂ W₁ W₂ : ℝ → ℝ) (x : PhaseSpace 4) :
    (platonicLift4DMatrix V₁ V₂ W₁ W₂ x).det = -(1 / 2 : ℝ) := by
  rw [platonicLift4DMatrix_def, det_stackelLiftMatrix, det_platonicLift3DMatrix]; ring

/-- `platonicLift4DMatrix` is row-separated. -/
theorem isRowSeparated_platonicLift4DMatrix (V₁ V₂ W₁ W₂ : ℝ → ℝ) :
    IsRowSeparated (platonicLift4DMatrix V₁ V₂ W₁ W₂) :=
  isRowSeparated_stackelLiftMatrix (isRowSeparated_platonicLift3DMatrix V₁ V₂) _ _

/-- `platonicLift4DMatrix` is nondegenerate everywhere on `PhaseSpace 4`. -/
theorem det_platonicLift4DMatrix_ne_zero (V₁ V₂ W₁ W₂ : ℝ → ℝ) (x : PhaseSpace 4) :
    (platonicLift4DMatrix V₁ V₂ W₁ W₂ x).det ≠ 0 := by
  rw [det_platonicLift4DMatrix]; norm_num

/-- Explicit inverse `(platonicLift4DMatrix V₁ V₂ W₁ W₂ x)⁻¹`. -/
theorem inv_platonicLift4DMatrix (V₁ V₂ W₁ W₂ : ℝ → ℝ) (x : PhaseSpace 4) :
    (platonicLift4DMatrix V₁ V₂ W₁ W₂ x)⁻¹ =
      !![1, 1, V₁ (x.1 0) + V₂ (x.1 1),
           W₁ (x.1 0) * x.2 0 + W₂ (x.1 1) * x.2 1 + (V₁ (x.1 0) + V₂ (x.1 1)) * x.2 2;
         2, 0, 2 * V₁ (x.1 0), 2 * W₁ (x.1 0) * x.2 0 + 2 * V₁ (x.1 0) * x.2 2;
         0, 0, 1, x.2 2;
         0, 0, 0, 1] := by
  refine Matrix.inv_eq_right_inv ?_
  rw [platonicLift4DMatrix_eq_of]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four] <;> ring

/-- The Stäckel vector `f = (p₁²/2, p₂²/2, p_u²/2, p_t)` for the Platonic-wave system. -/
def platonicVec (x : PhaseSpace 4) : Fin 4 → ℝ :=
  ![(x.2 0) ^ 2 / 2, (x.2 1) ^ 2 / 2, (x.2 2) ^ 2 / 2, x.2 3]

/-- Unfolding lemma for `platonicVec`. -/
theorem platonicVec_def (x : PhaseSpace 4) :
    platonicVec x = ![(x.2 0) ^ 2 / 2, (x.2 1) ^ 2 / 2, (x.2 2) ^ 2 / 2, x.2 3] := by rfl

/-- Pointwise evaluation of `platonicVec`. -/
@[simp]
theorem platonicVec_apply (x : PhaseSpace 4) (i : Fin 4) :
    platonicVec x i = ![(x.2 0) ^ 2 / 2, (x.2 1) ^ 2 / 2, (x.2 2) ^ 2 / 2, x.2 3] i := by rfl

/-- `platonicVec` is a generalized Stäckel vector. -/
theorem isSeparatedVec_platonicVec : IsSeparatedVec platonicVec := by
  rw [isSeparatedVec_iff]
  intro i x y _ hp
  fin_cases i
  · exact congrArg (fun t : ℝ ↦ t ^ 2 / 2) (by simpa using hp)
  · exact congrArg (fun t : ℝ ↦ t ^ 2 / 2) (by simpa using hp)
  · exact congrArg (fun t : ℝ ↦ t ^ 2 / 2) (by simpa using hp)
  · simpa using hp

/-- Raw Stäckel-lifted Hamiltonians `(ℒ^{(4)})⁻¹ f` before scaling `H₂` by `1/2` and squaring/
halving `H₄ = p_t² / 2`. -/
def platonicRawHamiltonians (V₁ V₂ W₁ W₂ : ℝ → ℝ) (x : PhaseSpace 4) : Fin 4 → ℝ :=
  stackelHamiltonians (platonicLift4DMatrix V₁ V₂ W₁ W₂) platonicVec x

/-- Unfolding lemma for `platonicRawHamiltonians`. -/
theorem platonicRawHamiltonians_def (V₁ V₂ W₁ W₂ : ℝ → ℝ) :
    platonicRawHamiltonians V₁ V₂ W₁ W₂ =
      stackelHamiltonians (platonicLift4DMatrix V₁ V₂ W₁ W₂) platonicVec := by rfl

/-- Explicit formula for raw Stäckel Hamiltonian `0`. -/
theorem platonicRawHamiltonians_zero (V₁ V₂ W₁ W₂ : ℝ → ℝ) (x : PhaseSpace 4) :
    platonicRawHamiltonians V₁ V₂ W₁ W₂ x 0 =
      (1 / 2 : ℝ) * ((x.2 0) ^ 2 + (x.2 1) ^ 2) +
        (V₁ (x.1 0) + V₂ (x.1 1)) * ((1 / 2 : ℝ) * (x.2 2) ^ 2 + x.2 3 * x.2 2) +
        W₁ (x.1 0) * x.2 0 * x.2 3 + W₂ (x.1 1) * x.2 1 * x.2 3 := by
  simp [platonicRawHamiltonians_def, stackelHamiltonians_apply, inv_platonicLift4DMatrix,
    Fin.sum_univ_four]; ring

/-- Explicit formula for raw Stäckel Hamiltonian `1`. -/
theorem platonicRawHamiltonians_one (V₁ V₂ W₁ W₂ : ℝ → ℝ) (x : PhaseSpace 4) :
    platonicRawHamiltonians V₁ V₂ W₁ W₂ x 1 =
      (x.2 0) ^ 2 + V₁ (x.1 0) * (x.2 2) ^ 2 + 2 * V₁ (x.1 0) * x.2 3 * x.2 2 +
        2 * W₁ (x.1 0) * x.2 0 * x.2 3 := by
  simp [platonicRawHamiltonians_def, stackelHamiltonians_apply, inv_platonicLift4DMatrix,
    Fin.sum_univ_four]; ring

/-- Explicit formula for raw Stäckel Hamiltonian `2`. -/
theorem platonicRawHamiltonians_two (V₁ V₂ W₁ W₂ : ℝ → ℝ) (x : PhaseSpace 4) :
    platonicRawHamiltonians V₁ V₂ W₁ W₂ x 2 = (1 / 2 : ℝ) * (x.2 2) ^ 2 + x.2 3 * x.2 2 := by
  simp [platonicRawHamiltonians_def, stackelHamiltonians_apply, inv_platonicLift4DMatrix,
    Fin.sum_univ_four]; ring

/-- Explicit formula for raw Stäckel Hamiltonian `3`. -/
theorem platonicRawHamiltonians_three (V₁ V₂ W₁ W₂ : ℝ → ℝ) (x : PhaseSpace 4) :
    platonicRawHamiltonians V₁ V₂ W₁ W₂ x 3 = x.2 3 := by
  simp [platonicRawHamiltonians_def, stackelHamiltonians_apply, inv_platonicLift4DMatrix,
    Fin.sum_univ_four]

/-- The four homogeneous degree-2 commuting Platonic-wave Hamiltonians `H₁, H₂, H₃, H₄`
obtained from `platonicRawHamiltonians` by scaling `H₂` by `1/2` and squaring/halving
`H₄ = p_t² / 2`. -/
def platonicHamiltonians (V₁ V₂ W₁ W₂ : ℝ → ℝ) (x : PhaseSpace 4) : Fin 4 → ℝ :=
  ![platonicRawHamiltonians V₁ V₂ W₁ W₂ x 0,
    (1 / 2 : ℝ) * platonicRawHamiltonians V₁ V₂ W₁ W₂ x 1,
    platonicRawHamiltonians V₁ V₂ W₁ W₂ x 2,
    (1 / 2 : ℝ) * (platonicRawHamiltonians V₁ V₂ W₁ W₂ x 3) ^ 2]

/-- Unfolding lemma for `platonicHamiltonians`. -/
theorem platonicHamiltonians_def (V₁ V₂ W₁ W₂ : ℝ → ℝ) (x : PhaseSpace 4) :
    platonicHamiltonians V₁ V₂ W₁ W₂ x =
      ![platonicRawHamiltonians V₁ V₂ W₁ W₂ x 0,
        (1 / 2 : ℝ) * platonicRawHamiltonians V₁ V₂ W₁ W₂ x 1,
        platonicRawHamiltonians V₁ V₂ W₁ W₂ x 2,
        (1 / 2 : ℝ) * (platonicRawHamiltonians V₁ V₂ W₁ W₂ x 3) ^ 2] := by rfl

/-- Explicit formula for `H₁`. -/
theorem platonicHamiltonians_zero (V₁ V₂ W₁ W₂ : ℝ → ℝ) (x : PhaseSpace 4) :
    platonicHamiltonians V₁ V₂ W₁ W₂ x 0 =
      (1 / 2 : ℝ) * ((x.2 0) ^ 2 + (x.2 1) ^ 2) +
        (V₁ (x.1 0) + V₂ (x.1 1)) * ((1 / 2 : ℝ) * (x.2 2) ^ 2 + x.2 3 * x.2 2) +
        W₁ (x.1 0) * x.2 0 * x.2 3 + W₂ (x.1 1) * x.2 1 * x.2 3 :=
  platonicRawHamiltonians_zero V₁ V₂ W₁ W₂ x

/-- Explicit formula for `H₂`. -/
theorem platonicHamiltonians_one (V₁ V₂ W₁ W₂ : ℝ → ℝ) (x : PhaseSpace 4) :
    platonicHamiltonians V₁ V₂ W₁ W₂ x 1 =
      (1 / 2 : ℝ) * ((x.2 0) ^ 2 + V₁ (x.1 0) * (x.2 2) ^ 2) +
        V₁ (x.1 0) * x.2 3 * x.2 2 + W₁ (x.1 0) * x.2 0 * x.2 3 := by
  simp [platonicHamiltonians_def, platonicRawHamiltonians_one]; ring

/-- Explicit formula for `H₃`. -/
theorem platonicHamiltonians_two (V₁ V₂ W₁ W₂ : ℝ → ℝ) (x : PhaseSpace 4) :
    platonicHamiltonians V₁ V₂ W₁ W₂ x 2 = (1 / 2 : ℝ) * (x.2 2) ^ 2 + x.2 3 * x.2 2 :=
  platonicRawHamiltonians_two V₁ V₂ W₁ W₂ x

/-- Explicit formula for `H₄ = p_t² / 2`. -/
theorem platonicHamiltonians_three (V₁ V₂ W₁ W₂ : ℝ → ℝ) (x : PhaseSpace 4) :
    platonicHamiltonians V₁ V₂ W₁ W₂ x 3 = (1 / 2 : ℝ) * (x.2 3) ^ 2 := by
  simp [platonicHamiltonians_def, platonicRawHamiltonians_three]

private theorem differentiableAt_qCoord4 (i : Fin 4) (x : PhaseSpace 4) :
    DifferentiableAt ℝ (fun y : PhaseSpace 4 ↦ y.1 i) x :=
  ((EuclideanSpace.proj (𝕜 := ℝ) i).comp
    (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 4))
      (EuclideanSpace ℝ (Fin 4)))).differentiableAt

private theorem differentiableAt_pCoord4 (i : Fin 4) (x : PhaseSpace 4) :
    DifferentiableAt ℝ (fun y : PhaseSpace 4 ↦ y.2 i) x :=
  ((EuclideanSpace.proj (𝕜 := ℝ) i).comp
    (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 4))
      (EuclideanSpace ℝ (Fin 4)))).differentiableAt

private theorem differentiableAt_platonicLift4DMatrix
    {V₁ V₂ W₁ W₂ : ℝ → ℝ} {x : PhaseSpace 4}
    (hV₁ : DifferentiableAt ℝ V₁ (x.1 0)) (hV₂ : DifferentiableAt ℝ V₂ (x.1 1))
    (hW₁ : DifferentiableAt ℝ W₁ (x.1 0)) (hW₂ : DifferentiableAt ℝ W₂ (x.1 1)) :
    ∀ i j : Fin 4, DifferentiableAt ℝ (fun y ↦ platonicLift4DMatrix V₁ V₂ W₁ W₂ y i j) x := by
  intro i j
  simp_rw [platonicLift4DMatrix_eq_of]
  fin_cases i <;> fin_cases j <;> dsimp
  all_goals first
    | exact differentiableAt_const _
    | exact (hV₁.comp x (differentiableAt_qCoord4 0 x)).neg
    | exact (hV₂.comp x (differentiableAt_qCoord4 1 x)).neg
    | exact (hW₁.comp x (differentiableAt_qCoord4 0 x)).neg.mul (differentiableAt_pCoord4 0 x)
    | exact (hW₂.comp x (differentiableAt_qCoord4 1 x)).neg.mul (differentiableAt_pCoord4 1 x)
    | exact (differentiableAt_pCoord4 2 x).neg

private theorem differentiableAt_platonicVec (x : PhaseSpace 4) (i : Fin 4) :
    DifferentiableAt ℝ (fun y ↦ platonicVec y i) x := by
  fin_cases i <;> simp only [platonicVec_apply, div_eq_mul_inv]
  · exact ((differentiableAt_pCoord4 0 x).fun_pow 2).fun_mul (differentiableAt_const (2⁻¹ : ℝ))
  · exact ((differentiableAt_pCoord4 1 x).fun_pow 2).fun_mul (differentiableAt_const (2⁻¹ : ℝ))
  · exact ((differentiableAt_pCoord4 2 x).fun_pow 2).fun_mul (differentiableAt_const (2⁻¹ : ℝ))
  · exact differentiableAt_pCoord4 3 x

private theorem poissonBracket_stdOmega_comp_scalar {n : ℕ} {F G : PhaseSpace n → ℝ}
    {φ : ℝ → ℝ} {x : PhaseSpace n} (hF : DifferentiableAt ℝ F x)
    (hG : DifferentiableAt ℝ G x) (hφ : DifferentiableAt ℝ φ (G x)) :
    (stdOmega n).poissonBracket F (fun y ↦ φ (G y)) x =
      deriv φ (G x) * (stdOmega n).poissonBracket F G x := by
  have hcomp : DifferentiableAt ℝ (fun y ↦ φ (G y)) x := hφ.comp x hG
  rw [poissonBracket_stdOmega_eq_sum hF hcomp, poissonBracket_stdOmega_eq_sum hF hG,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hfd : fderiv ℝ (fun y ↦ φ (G y)) x = deriv φ (G x) • fderiv ℝ G x :=
    ContinuousLinearMap.ext fun v ↦ by
      change fderiv ℝ (φ ∘ G) x v = (deriv φ (G x) • fderiv ℝ G x) v
      rw [(hφ.hasDerivAt.comp_hasFDerivAt x hG.hasFDerivAt).fderiv]
  simp only [pderivQ_def, pderivP_def, hfd, smul_apply, smul_eq_mul]; ring

private theorem poissonBracket_stdOmega_skew {n : ℕ} {F G : PhaseSpace n → ℝ}
    {x : PhaseSpace n} (hF : DifferentiableAt ℝ F x) (hG : DifferentiableAt ℝ G x) :
    (stdOmega n).poissonBracket F G x = -(stdOmega n).poissonBracket G F x := by
  rw [poissonBracket_stdOmega_eq_sum hF hG, poissonBracket_stdOmega_eq_sum hG hF,
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Mutual involution `{H_a, H_b} = 0` of the four Platonic-wave Hamiltonians under both
`stdOmega 4` and `paperOmega 4`. -/
theorem poissonBracket_platonicHamiltonians_eq_zero
    {V₁ V₂ W₁ W₂ : ℝ → ℝ} {x : PhaseSpace 4}
    (hV₁ : DifferentiableAt ℝ V₁ (x.1 0)) (hV₂ : DifferentiableAt ℝ V₂ (x.1 1))
    (hW₁ : DifferentiableAt ℝ W₁ (x.1 0)) (hW₂ : DifferentiableAt ℝ W₂ (x.1 1))
    (a b : Fin 4) :
    (stdOmega 4).poissonBracket (fun y ↦ platonicHamiltonians V₁ V₂ W₁ W₂ y a)
        (fun y ↦ platonicHamiltonians V₁ V₂ W₁ W₂ y b) x = 0 ∧
      (paperOmega 4).poissonBracket (fun y ↦ platonicHamiltonians V₁ V₂ W₁ W₂ y a)
        (fun y ↦ platonicHamiltonians V₁ V₂ W₁ W₂ y b) x = 0 := by
  have hS := differentiableAt_platonicLift4DMatrix hV₁ hV₂ hW₁ hW₂
  have hraw_diff : ∀ i, DifferentiableAt ℝ (fun y ↦ platonicRawHamiltonians V₁ V₂ W₁ W₂ y i) x :=
    differentiableAt_stackelHamiltonians hS (differentiableAt_platonicVec x)
      (det_platonicLift4DMatrix_ne_zero V₁ V₂ W₁ W₂ x)
  have hraw_pb : ∀ i j,
      (stdOmega 4).poissonBracket (fun y ↦ platonicRawHamiltonians V₁ V₂ W₁ W₂ y i)
        (fun y ↦ platonicRawHamiltonians V₁ V₂ W₁ W₂ y j) x = 0 :=
    poissonBracket_stackelHamiltonians_eq_zero (isRowSeparated_platonicLift4DMatrix V₁ V₂ W₁ W₂)
      isSeparatedVec_platonicVec hS (differentiableAt_platonicVec x)
      (det_platonicLift4DMatrix_ne_zero V₁ V₂ W₁ W₂ x)
  let scale : Fin 4 → ℝ → ℝ := ![id, fun t ↦ (1 / 2 : ℝ) * t, id, fun t ↦ (1 / 2 : ℝ) * t ^ 2]
  have hscale_diff : ∀ k : Fin 4,
      DifferentiableAt ℝ (scale k) (platonicRawHamiltonians V₁ V₂ W₁ W₂ x k) := fun k ↦ by
    fin_cases k
    · exact differentiableAt_id
    · exact (differentiableAt_const _).mul differentiableAt_id
    · exact differentiableAt_id
    · exact (differentiableAt_const _).mul (differentiableAt_id.pow 2)
  have hH_eq : ∀ k : Fin 4,
      (fun y ↦ platonicHamiltonians V₁ V₂ W₁ W₂ y k) =
        fun y ↦ scale k (platonicRawHamiltonians V₁ V₂ W₁ W₂ y k) := fun k ↦ by
    funext y; fin_cases k <;> rfl
  have hstd : (stdOmega 4).poissonBracket (fun y ↦ platonicHamiltonians V₁ V₂ W₁ W₂ y a)
      (fun y ↦ platonicHamiltonians V₁ V₂ W₁ W₂ y b) x = 0 := by
    rw [hH_eq a, hH_eq b]
    have ha : DifferentiableAt ℝ (fun y ↦ scale a (platonicRawHamiltonians V₁ V₂ W₁ W₂ y a)) x :=
      (hscale_diff a).comp x (hraw_diff a)
    rw [poissonBracket_stdOmega_comp_scalar ha (hraw_diff b) (hscale_diff b),
      poissonBracket_stdOmega_skew ha (hraw_diff b),
      poissonBracket_stdOmega_comp_scalar (hraw_diff b) (hraw_diff a) (hscale_diff a),
      hraw_pb b a]
    ring
  exact ⟨hstd, (poissonBracket_paperOmega_eq_zero_iff _ _ x).mpr hstd⟩

/-! ### 2. Hamilton–Jacobi separation, Platonic-wave metric, and Bargmann conformal relation -/

private theorem forall_fin_four {P : Fin 4 → Prop} :
    (∀ i, P i) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 :=
  ⟨fun h ↦ ⟨h 0, h 1, h 2, h 3⟩, fun ⟨h0, h1, h2, h3⟩ i ↦ by fin_cases i <;> assumption⟩

/-- **Hamilton–Jacobi Separation Equivalence for the Platonic-wave system**: `W` solves
`platonicHamiltonians V₁ V₂ W₁ W₂ (q, ∇W(q)) = h` if and only if its partial derivatives satisfy
the separated ODE system in `(x¹, x², u, t)`. -/
theorem hamiltonJacobi_platonic_iff_separation
    (V₁ V₂ W₁ W₂ : ℝ → ℝ) (W : EuclideanSpace ℝ (Fin 4) → ℝ)
    (q : EuclideanSpace ℝ (Fin 4)) (h : Fin 4 → ℝ) :
    platonicHamiltonians V₁ V₂ W₁ W₂ (q, gradient W q) = h ↔
      ((1 / 2 : ℝ) * (gradient W q 0) ^ 2 + V₁ (q 0) * h 2 +
          W₁ (q 0) * gradient W q 0 * gradient W q 3 - h 1 = 0) ∧
      ((1 / 2 : ℝ) * (gradient W q 1) ^ 2 - h 0 + h 1 + V₂ (q 1) * h 2 +
          W₂ (q 1) * gradient W q 1 * gradient W q 3 = 0) ∧
      ((1 / 2 : ℝ) * (gradient W q 2) ^ 2 + gradient W q 2 * gradient W q 3 - h 2 = 0) ∧
      ((1 / 2 : ℝ) * (gradient W q 3) ^ 2 - h 3 = 0) := by
  set p := gradient W q
  set h' : Fin 4 → ℝ := ![h 0, 2 * h 1, h 2, p 3]
  have hraw_iff :
      platonicHamiltonians V₁ V₂ W₁ W₂ (q, p) = h ↔
        platonicRawHamiltonians V₁ V₂ W₁ W₂ (q, p) = h' ∧ (1 / 2 : ℝ) * (p 3) ^ 2 - h 3 = 0 := by
    rw [funext_iff, funext_iff, forall_fin_four, forall_fin_four]
    simp only [platonicHamiltonians_def, platonicRawHamiltonians_three, h',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons]
    constructor
    · rintro ⟨H0, H1, H2, H3⟩; exact ⟨⟨H0, by linarith, H2, trivial⟩, by linarith⟩
    · rintro ⟨⟨H0, H1, H2, _⟩, H3⟩; exact ⟨H0, by linarith, H2, by linarith⟩
  rw [hraw_iff, platonicRawHamiltonians_def,
    hamiltonJacobi_iff_separation _ _ _ _ _ (det_platonicLift4DMatrix_ne_zero V₁ V₂ W₁ W₂ _),
    forall_fin_four]
  simp only [Fin.sum_univ_four, platonicLift4DMatrix_eq_of, platonicVec_apply, h',
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  constructor
  · rintro ⟨⟨e0, e1, e2, _⟩, e3⟩
    exact ⟨by linarith, by linarith, by linarith, e3⟩
  · rintro ⟨e0, e1, e2, e3⟩
    exact ⟨⟨by linarith, by linarith, by linarith, by linarith⟩, e3⟩

/-- The conformal factor `Ω(x¹, x²) = V₁(x¹) + V₂(x²)` of the Platonic-wave metric. -/
def platonicConformalFactor (V₁ V₂ : ℝ → ℝ) (q : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  V₁ (q 0) + V₂ (q 1)

/-- Unfolding lemma for `platonicConformalFactor`. -/
theorem platonicConformalFactor_def (V₁ V₂ : ℝ → ℝ) :
    platonicConformalFactor V₁ V₂ = fun q ↦ V₁ (q 0) + V₂ (q 1) := by rfl

/-- Pointwise evaluation of `platonicConformalFactor`. -/
@[simp]
theorem platonicConformalFactor_apply (V₁ V₂ : ℝ → ℝ) (q : EuclideanSpace ℝ (Fin 4)) :
    platonicConformalFactor V₁ V₂ q = V₁ (q 0) + V₂ (q 1) := by rfl

/-- The auxiliary denominator `Δ(x¹, x²) = Ω(x¹, x²) + W₁(x¹)² + W₂(x²)²`. -/
def platonicDelta (V₁ V₂ W₁ W₂ : ℝ → ℝ) (q : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  platonicConformalFactor V₁ V₂ q + W₁ (q 0) ^ 2 + W₂ (q 1) ^ 2

/-- Unfolding lemma for `platonicDelta`. -/
theorem platonicDelta_def (V₁ V₂ W₁ W₂ : ℝ → ℝ) :
    platonicDelta V₁ V₂ W₁ W₂ =
      fun q ↦ platonicConformalFactor V₁ V₂ q + W₁ (q 0) ^ 2 + W₂ (q 1) ^ 2 := by rfl

/-- Pointwise evaluation of `platonicDelta`. -/
@[simp]
theorem platonicDelta_apply (V₁ V₂ W₁ W₂ : ℝ → ℝ) (q : EuclideanSpace ℝ (Fin 4)) :
    platonicDelta V₁ V₂ W₁ W₂ q =
      platonicConformalFactor V₁ V₂ q + W₁ (q 0) ^ 2 + W₂ (q 1) ^ 2 := by rfl

/-- Contravariant metric matrix `g^{μν}` in coordinates `(x¹, x², u, t)` read off from
`H₁ = (1/2) g^{μν} p_μ p_ν`. -/
def platonicInvMetric (V₁ V₂ W₁ W₂ : ℝ → ℝ)
    (q : EuclideanSpace ℝ (Fin 4)) : Matrix (Fin 4) (Fin 4) ℝ :=
  let Ω := platonicConformalFactor V₁ V₂ q
  let w1 := W₁ (q 0)
  let w2 := W₂ (q 1)
  !![1, 0, 0, w1;
     0, 1, 0, w2;
     0, 0, Ω, Ω;
     w1, w2, Ω, 0]

/-- Unfolding lemma for `platonicInvMetric`. -/
theorem platonicInvMetric_def (V₁ V₂ W₁ W₂ : ℝ → ℝ) (q : EuclideanSpace ℝ (Fin 4)) :
    platonicInvMetric V₁ V₂ W₁ W₂ q =
      !![1, 0, 0, W₁ (q 0);
         0, 1, 0, W₂ (q 1);
         0, 0, platonicConformalFactor V₁ V₂ q, platonicConformalFactor V₁ V₂ q;
         W₁ (q 0), W₂ (q 1), platonicConformalFactor V₁ V₂ q, 0] := by rfl

/-- `platonicInvMetric` is symmetric. -/
theorem isSymm_platonicInvMetric (V₁ V₂ W₁ W₂ : ℝ → ℝ) (q : EuclideanSpace ℝ (Fin 4)) :
    (platonicInvMetric V₁ V₂ W₁ W₂ q).IsSymm := by
  ext i j; rw [Matrix.transpose_apply, platonicInvMetric_def]
  fin_cases i <;> fin_cases j <;> rfl

/-- Determinant of `platonicInvMetric` equals `-Ω Δ`. -/
theorem det_platonicInvMetric (V₁ V₂ W₁ W₂ : ℝ → ℝ) (q : EuclideanSpace ℝ (Fin 4)) :
    (platonicInvMetric V₁ V₂ W₁ W₂ q).det =
      -platonicConformalFactor V₁ V₂ q * platonicDelta V₁ V₂ W₁ W₂ q := by
  let Ω := platonicConformalFactor V₁ V₂ q
  let w1 := W₁ (q 0)
  let w2 := W₂ (q 1)
  let B : Matrix (Fin 2) (Fin 2) ℝ := !![0, w1; 0, w2]
  let C : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; w1, w2]
  let D : Matrix (Fin 2) (Fin 2) ℝ := !![Ω, Ω; Ω, 0]
  let e : Fin 2 ⊕ Fin 2 ≃ Fin 4 := finSumFinEquiv
  have hsub : (platonicInvMetric V₁ V₂ W₁ W₂ q).submatrix e e =
      Matrix.fromBlocks (1 : Matrix (Fin 2) (Fin 2) ℝ) B C D := by
    ext a b
    rcases a with i | i <;> rcases b with j | j <;> fin_cases i <;> fin_cases j <;> rfl
  have : Invertible (1 : Matrix (Fin 2) (Fin 2) ℝ) := invertibleOne
  rw [← Matrix.det_submatrix_equiv_self e (platonicInvMetric V₁ V₂ W₁ W₂ q),
    hsub, Matrix.det_fromBlocks₁₁, Matrix.det_one, one_mul, invOf_one, Matrix.mul_one,
    Matrix.det_fin_two]
  simp only [D, C, B, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  dsimp only [Ω, w1, w2]; rw [platonicDelta_apply]; ring

/-- `platonicInvMetric` is invertible whenever `Ω ≠ 0` and `Δ ≠ 0`. -/
theorem det_platonicInvMetric_ne_zero {V₁ V₂ W₁ W₂ : ℝ → ℝ} {q : EuclideanSpace ℝ (Fin 4)}
    (hΩ : platonicConformalFactor V₁ V₂ q ≠ 0) (hΔ : platonicDelta V₁ V₂ W₁ W₂ q ≠ 0) :
    (platonicInvMetric V₁ V₂ W₁ W₂ q).det ≠ 0 := by
  rw [det_platonicInvMetric]; exact mul_ne_zero (neg_ne_zero.mpr hΩ) hΔ

/-- Covariant Platonic-wave metric matrix `g_{μν}` in coordinates `(x¹, x², u, t)`. -/
def platonicCovMetric (V₁ V₂ W₁ W₂ : ℝ → ℝ)
    (q : EuclideanSpace ℝ (Fin 4)) : Matrix (Fin 4) (Fin 4) ℝ :=
  let Ω := platonicConformalFactor V₁ V₂ q; let Δ := platonicDelta V₁ V₂ W₁ W₂ q
  let w1 := W₁ (q 0); let w2 := W₂ (q 1)
  !![1 - w1 ^ 2 / Δ, -(w1 * w2) / Δ, -w1 / Δ, w1 / Δ;
     -(w1 * w2) / Δ, 1 - w2 ^ 2 / Δ, -w2 / Δ, w2 / Δ;
     -w1 / Δ, -w2 / Δ, (w1 ^ 2 + w2 ^ 2) / (Ω * Δ), 1 / Δ;
     w1 / Δ, w2 / Δ, 1 / Δ, -(1 / Δ)]

/-- Unfolding lemma for `platonicCovMetric`. -/
theorem platonicCovMetric_def (V₁ V₂ W₁ W₂ : ℝ → ℝ) (q : EuclideanSpace ℝ (Fin 4)) :
    platonicCovMetric V₁ V₂ W₁ W₂ q =
      let Ω := platonicConformalFactor V₁ V₂ q; let Δ := platonicDelta V₁ V₂ W₁ W₂ q
      let w1 := W₁ (q 0); let w2 := W₂ (q 1)
      !![1 - w1 ^ 2 / Δ, -(w1 * w2) / Δ, -w1 / Δ, w1 / Δ;
         -(w1 * w2) / Δ, 1 - w2 ^ 2 / Δ, -w2 / Δ, w2 / Δ;
         -w1 / Δ, -w2 / Δ, (w1 ^ 2 + w2 ^ 2) / (Ω * Δ), 1 / Δ;
         w1 / Δ, w2 / Δ, 1 / Δ, -(1 / Δ)] := by rfl

/-- `platonicCovMetric` is symmetric. -/
theorem isSymm_platonicCovMetric (V₁ V₂ W₁ W₂ : ℝ → ℝ) (q : EuclideanSpace ℝ (Fin 4)) :
    (platonicCovMetric V₁ V₂ W₁ W₂ q).IsSymm := by
  ext i j; rw [Matrix.transpose_apply, platonicCovMetric_def]
  fin_cases i <;> fin_cases j <;> rfl

/-- `platonicCovMetric` is the matrix inverse of `platonicInvMetric` whenever `Ω ≠ 0` and `Δ ≠ 0`.
-/
theorem platonicCovMetric_mul_inv {V₁ V₂ W₁ W₂ : ℝ → ℝ} {q : EuclideanSpace ℝ (Fin 4)}
    (hΩ : platonicConformalFactor V₁ V₂ q ≠ 0) (hΔ : platonicDelta V₁ V₂ W₁ W₂ q ≠ 0) :
    platonicCovMetric V₁ V₂ W₁ W₂ q * platonicInvMetric V₁ V₂ W₁ W₂ q = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [platonicCovMetric_def, platonicInvMetric_def, Matrix.mul_apply, Fin.sum_univ_four,
      -platonicDelta_apply, -platonicConformalFactor_apply] <;>
    field_simp [hΩ, hΔ] <;>
    simp only [platonicDelta_apply, platonicConformalFactor_apply] <;> ring

/-- Left inverse identity `g^{μν} g_{νρ} = δ^μ_ρ` whenever `Ω ≠ 0` and `Δ ≠ 0`. -/
theorem platonicInvMetric_mul_cov {V₁ V₂ W₁ W₂ : ℝ → ℝ} {q : EuclideanSpace ℝ (Fin 4)}
    (hΩ : platonicConformalFactor V₁ V₂ q ≠ 0) (hΔ : platonicDelta V₁ V₂ W₁ W₂ q ≠ 0) :
    platonicInvMetric V₁ V₂ W₁ W₂ q * platonicCovMetric V₁ V₂ W₁ W₂ q = 1 := by
  have hT := congrArg Matrix.transpose (platonicCovMetric_mul_inv hΩ hΔ)
  rwa [Matrix.transpose_mul, (isSymm_platonicInvMetric V₁ V₂ W₁ W₂ q).eq,
    (isSymm_platonicCovMetric V₁ V₂ W₁ W₂ q).eq, Matrix.transpose_one] at hT

/-- `platonicCovMetric` is nondegenerate whenever `Ω ≠ 0` and `Δ ≠ 0`. -/
theorem det_platonicCovMetric_ne_zero {V₁ V₂ W₁ W₂ : ℝ → ℝ} {q : EuclideanSpace ℝ (Fin 4)}
    (hΩ : platonicConformalFactor V₁ V₂ q ≠ 0) (hΔ : platonicDelta V₁ V₂ W₁ W₂ q ≠ 0) :
    (platonicCovMetric V₁ V₂ W₁ W₂ q).det ≠ 0 := by
  intro hzero
  have hmul := congrArg Matrix.det (platonicCovMetric_mul_inv hΩ hΔ)
  rw [Matrix.det_mul, hzero, zero_mul, Matrix.det_one] at hmul; exact zero_ne_one hmul

/-- Exact line-element identity `ds² = ∑_{μ,ν} g_{μν} dx^μ dx^ν` matching the `dW`, `‖W‖²`, `Ω`,
`Δ` expansion of Section 6. -/
theorem platonicCovMetric_quadraticForm_eq {V₁ V₂ W₁ W₂ : ℝ → ℝ} {q : EuclideanSpace ℝ (Fin 4)}
    (hΩ : platonicConformalFactor V₁ V₂ q ≠ 0) (hΔ : platonicDelta V₁ V₂ W₁ W₂ q ≠ 0)
    (dx : EuclideanSpace ℝ (Fin 4)) :
    let Ω := platonicConformalFactor V₁ V₂ q
    let Δ := platonicDelta V₁ V₂ W₁ W₂ q
    let dW := W₁ (q 0) * dx 0 + W₂ (q 1) * dx 1
    let normWsq := W₁ (q 0) ^ 2 + W₂ (q 1) ^ 2
    (∑ μ : Fin 4, ∑ ν : Fin 4, platonicCovMetric V₁ V₂ W₁ W₂ q μ ν * (dx μ * dx ν)) =
      dx 0 ^ 2 + dx 1 ^ 2 +
        (2 * dW * (dx 3 - dx 2) - dW ^ 2 + (normWsq / Ω) * dx 2 ^ 2 +
          2 * dx 2 * dx 3 - dx 3 ^ 2) / Δ := by
  have hΔ' : platonicConformalFactor V₁ V₂ q + W₁ (q 0) ^ 2 + W₂ (q 1) ^ 2 ≠ 0 := hΔ
  simp only [Fin.sum_univ_four, platonicCovMetric_def, platonicDelta_apply,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  field_simp [hΩ, hΔ']; ring

/-- Geodesic Hamiltonian identity `H₁ = (1/2) g^{μν} p_μ p_ν`. -/
theorem platonicHamiltonians_zero_eq_invMetric (V₁ V₂ W₁ W₂ : ℝ → ℝ) (x : PhaseSpace 4) :
    platonicHamiltonians V₁ V₂ W₁ W₂ x 0 =
      (1 / 2 : ℝ) *
        ∑ μ : Fin 4, ∑ ν : Fin 4, platonicInvMetric V₁ V₂ W₁ W₂ x.1 μ ν * x.2 μ * x.2 ν := by
  rw [platonicHamiltonians_zero]
  simp only [Fin.sum_univ_four, platonicInvMetric_def, platonicConformalFactor_apply,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  ring

/-- Conformal factorization `H₁ = Ω [ (p₁² + p₂²)/(2Ω) + p_u²/2 + p_t p_u + (W₁/Ω) p₁ p_t +
(W₂/Ω) p₂ p_t ]` whenever `Ω ≠ 0`. -/
theorem platonicHamiltonians_zero_eq_conformal {V₁ V₂ W₁ W₂ : ℝ → ℝ} {x : PhaseSpace 4}
    (hΩ : platonicConformalFactor V₁ V₂ x.1 ≠ 0) :
    let Ω := platonicConformalFactor V₁ V₂ x.1
    platonicHamiltonians V₁ V₂ W₁ W₂ x 0 =
      Ω * (((x.2 0) ^ 2 + (x.2 1) ^ 2) / (2 * Ω) + (1 / 2 : ℝ) * (x.2 2) ^ 2 +
        x.2 3 * x.2 2 + (W₁ (x.1 0) / Ω) * x.2 0 * x.2 3 +
        (W₂ (x.1 1) / Ω) * x.2 1 * x.2 3) := by
  rw [platonicHamiltonians_zero]
  simp only [platonicConformalFactor_apply] at hΩ ⊢
  field_simp [hΩ]; ring

private def matrixToBilinCLM4 :
    Matrix (Fin 4) (Fin 4) ℝ →L[ℝ]
      (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ LinearMap.toContinuousLinearMap
        { toFun := fun u ↦ LinearMap.toContinuousLinearMap
            { toFun := fun v ↦ ∑ i : Fin 4, ∑ j : Fin 4, M i j * (u i * v j)
              map_add' := fun _ _ ↦ by simp only [PiLp.add_apply, mul_add, Finset.sum_add_distrib]
              map_smul' := fun _ _ ↦ by
                simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
                exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring }
          map_add' := fun _ _ ↦ by
            ext v
            simp only [_root_.add_apply, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
              AddHom.coe_mk, PiLp.add_apply, add_mul, mul_add, Finset.sum_add_distrib]
          map_smul' := fun _ _ ↦ by
            ext v
            simp only [_root_.smul_apply, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
              AddHom.coe_mk, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring }
      map_add' := fun _ _ ↦ by
        ext u v; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by
        ext u v; simp [Finset.mul_sum, mul_assoc] }

private theorem matrixToBilinCLM4_apply (M : Matrix (Fin 4) (Fin 4) ℝ)
    (u v : EuclideanSpace ℝ (Fin 4)) :
    matrixToBilinCLM4 M u v = ∑ i : Fin 4, ∑ j : Fin 4, M i j * (u i * v j) := rfl

private theorem matrixToBilinCLM4_isSymm {M : Matrix (Fin 4) (Fin 4) ℝ} (hsymm : M.IsSymm) :
    (matrixToBilinCLM4 M).toBilinForm.IsSymm :=
  { eq := fun u v ↦ by
      change matrixToBilinCLM4 M u v = matrixToBilinCLM4 M v u
      rw [matrixToBilinCLM4_apply, matrixToBilinCLM4_apply, Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
        rw [hsymm.apply j i]; ring }

private theorem matrixToBilinCLM4_nondegenerate {M : Matrix (Fin 4) (Fin 4) ℝ}
    (hsymm : M.IsSymm) (hdet : M.det ≠ 0) :
    (matrixToBilinCLM4 M).toBilinForm.Nondegenerate := by
  have hsep : ∀ u : EuclideanSpace ℝ (Fin 4),
      (∀ v : EuclideanSpace ℝ (Fin 4), matrixToBilinCLM4 M u v = 0) → u = 0 := by
    intro u hu
    have hmul : Mᵀ *ᵥ u.ofLp = 0 := by
      ext j
      have hj := hu (EuclideanSpace.single j (1 : ℝ))
      rw [matrixToBilinCLM4_apply] at hj
      simpa [Matrix.mulVec, dotProduct, PiLp.single_apply, mul_comm] using hj
    have hdetT : IsUnit Mᵀ.det := by rw [Matrix.det_transpose]; exact IsUnit.mk0 _ hdet
    have hzero := congrArg (Mᵀ⁻¹ *ᵥ ·) hmul
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdetT, Matrix.one_mulVec,
      Matrix.mulVec_zero] at hzero
    ext i; exact congrFun hzero i
  exact ⟨fun u hu ↦ hsep u (fun v ↦ hu v), fun v hv ↦ hsep v fun u ↦ by
    change (matrixToBilinCLM4 M).toBilinForm v u = 0
    rw [(matrixToBilinCLM4_isSymm hsymm).eq v u]; exact hv u⟩

private def tangentMatrixBilin4 (M : EuclideanSpace ℝ (Fin 4) → Matrix (Fin 4) (Fin 4) ℝ)
    (q : EuclideanSpace ℝ (Fin 4)) :
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) q →L[ℝ]
      TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) q →L[ℝ] ℝ :=
  (matrixToBilinCLM4 (M q)).bilinearComp
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) q).toContinuousLinearMap
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) q).toContinuousLinearMap

private theorem tangentMatrixBilin4_apply
    (M : EuclideanSpace ℝ (Fin 4) → Matrix (Fin 4) (Fin 4) ℝ) (q : EuclideanSpace ℝ (Fin 4))
    (u v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) q) :
    tangentMatrixBilin4 M q u v =
      matrixToBilinCLM4 (M q) (NormedSpace.fromTangentSpace (𝕜 := ℝ) q u)
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) q v) := rfl

private def openModelEquiv {U : Opens (EuclideanSpace ℝ (Fin 4))} (x : U) :
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x ≃L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  (TauCeti.Manifold.tangentSpaceOpenEquiv x).trans (NormedSpace.fromTangentSpace x.1)

private theorem openModelEquiv_apply {U : Opens (EuclideanSpace ℝ (Fin 4))} (x : U)
    (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x) :
    openModelEquiv x v =
      NormedSpace.fromTangentSpace x.1 (TauCeti.Manifold.tangentSpaceOpenEquiv x v) :=
  rfl

private def openMatrixBilinSection (U : Opens (EuclideanSpace ℝ (Fin 4)))
    (M : EuclideanSpace ℝ (Fin 4) → Matrix (Fin 4) (Fin 4) ℝ)
    (hM : ∀ q ∈ U, ContDiffAt ℝ ∞ M q) :
    ContMDiffSection 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
      (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ) ∞
      (fun x : U ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x →L[ℝ]
        TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x →L[ℝ] ℝ) :=
  ⟨TauCeti.Manifold.restrictOpenTangentSpaceBilinear (tangentMatrixBilin4 M) U, by
    intro x
    refine TauCeti.Manifold.contMDiffAt_restrictOpenTangentSpaceBilinear ?_
    rw [contMDiffAt_hom_bundle]
    refine ⟨contMDiffAt_id, ?_⟩
    have hsmooth : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
        𝓘(ℝ, EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ) ∞
        (fun q ↦ matrixToBilinCLM4 (M q)) x.1 :=
      ((matrixToBilinCLM4.contDiff.contDiffAt).comp x.1 (hM x.1 x.2)).contMDiffAt
    refine hsmooth.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)
    ext u v
    simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply,
      TangentBundle.symmL_model_space]
    let L : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) y →L[ℝ] ℝ :=
      tangentMatrixBilin4 M y ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm u)
    change ((trivializationAt (EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ)
        (fun z : EuclideanSpace ℝ (Fin 4) ↦
          TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) z →L[ℝ] ℝ) x.1).continuousLinearMapAt
        ℝ y L) ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm v) = _
    rw [Trivialization.continuousLinearMapAt_apply,
      Trivialization.coe_linearMapAt_of_mem _ (by simp)]
    dsimp only; rw [hom_trivializationAt_apply]
    simp only [ContinuousLinearMap.inCoordinates, TangentBundle.symmL_model_space,
      Trivial.fiberBundle_trivializationAt', Trivial.continuousLinearMapAt_trivialization, L]
    rfl⟩

private theorem openMatrixBilinSection_apply (U : Opens (EuclideanSpace ℝ (Fin 4)))
    (M : EuclideanSpace ℝ (Fin 4) → Matrix (Fin 4) (Fin 4) ℝ)
    (hM : ∀ q ∈ U, ContDiffAt ℝ ∞ M q) (x : U)
    (u v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x) :
    openMatrixBilinSection U M hM x u v =
      matrixToBilinCLM4 (M x.1) (openModelEquiv x u) (openModelEquiv x v) := by
  change TauCeti.Manifold.restrictOpenTangentSpaceBilinear (tangentMatrixBilin4 M) U x u v = _
  rw [TauCeti.Manifold.restrictOpenTangentSpaceBilinear_apply]
  rfl

private def openMatrixMetric (U : Opens (EuclideanSpace ℝ (Fin 4)))
    (M : EuclideanSpace ℝ (Fin 4) → Matrix (Fin 4) (Fin 4) ℝ)
    (hM : ∀ q ∈ U, ContDiffAt ℝ ∞ M q) (hsymm : ∀ q ∈ U, (M q).IsSymm)
    (hdet : ∀ q ∈ U, (M q).det ≠ 0) :
    TauCeti.Manifold.ContMDiffNondegenerateMetric
      (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) (M := U) where
  toContMDiffSection := openMatrixBilinSection U M hM
  symm x :=
    { eq := fun u v ↦ by
        simp only [ContinuousLinearMap.toBilinForm_apply]
        change openMatrixBilinSection U M hM x u v = openMatrixBilinSection U M hM x v u
        rw [openMatrixBilinSection_apply, openMatrixBilinSection_apply]
        exact (matrixToBilinCLM4_isSymm (hsymm x.1 x.2)).eq _ _ }
  nondegenerate x := by
    have hnd := (matrixToBilinCLM4_nondegenerate (hsymm x.1 x.2) (hdet x.1 x.2)).congr
      (openModelEquiv x).symm.toLinearEquiv
    refine ⟨fun u hu ↦ hnd.1 u fun v ↦ ?_, fun v hv ↦ hnd.2 v fun u ↦ ?_⟩
    · have hv0 : openMatrixBilinSection U M hM x u v = 0 := hu v
      rw [openMatrixBilinSection_apply] at hv0
      exact hv0
    · have hu0 : openMatrixBilinSection U M hM x u v = 0 := hv u
      rw [openMatrixBilinSection_apply] at hu0
      exact hu0

private theorem openMatrixMetric_apply (U : Opens (EuclideanSpace ℝ (Fin 4)))
    (M : EuclideanSpace ℝ (Fin 4) → Matrix (Fin 4) (Fin 4) ℝ)
    (hM : ∀ q ∈ U, ContDiffAt ℝ ∞ M q) (hsymm : ∀ q ∈ U, (M q).IsSymm)
    (hdet : ∀ q ∈ U, (M q).det ≠ 0) (x : U)
    (u v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x) :
    openMatrixMetric U M hM hsymm hdet x u v =
      ∑ i : Fin 4, ∑ j : Fin 4,
        M x.1 i j * ((openModelEquiv x u) i * (openModelEquiv x v) j) := by
  change openMatrixBilinSection U M hM x u v = _
  rw [openMatrixBilinSection_apply, matrixToBilinCLM4_apply]

private def openConstField (U : Opens (EuclideanSpace ℝ (Fin 4)))
    (v : EuclideanSpace ℝ (Fin 4)) (x : U) :
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x :=
  (openModelEquiv x).symm v

private theorem openConstField_apply (U : Opens (EuclideanSpace ℝ (Fin 4)))
    (v : EuclideanSpace ℝ (Fin 4)) (x : U) :
    openModelEquiv x (openConstField U v x) = v :=
  (openModelEquiv x).apply_symm_apply v

private theorem mpullback_const_eq_openConstField (U : Opens (EuclideanSpace ℝ (Fin 4)))
    (v : EuclideanSpace ℝ (Fin 4)) :
    mpullback 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
      (Subtype.val : U → EuclideanSpace ℝ (Fin 4))
      (fun y : EuclideanSpace ℝ (Fin 4) ↦ (NormedSpace.fromTangentSpace y).symm v) =
        openConstField U v := by
  funext x
  have hcoe : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
      (Subtype.val : U → EuclideanSpace ℝ (Fin 4)) x =
      (TauCeti.Manifold.tangentSpaceOpenEquiv
        (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) x).toContinuousLinearMap :=
    TauCeti.Manifold.mfderiv_subtype_val x
  rw [mpullback_apply, hcoe, ContinuousLinearMap.inverse_equiv]; rfl

private theorem contMDiff_openConstField (U : Opens (EuclideanSpace ℝ (Fin 4)))
    (v : EuclideanSpace ℝ (Fin 4)) : CMDiff ∞ (T% (openConstField U v)) := by
  rw [← mpullback_const_eq_openConstField]
  exact ((contMDiff_vectorSpace_iff_contDiff (n := ∞)).2
    (contDiff_const (c := v))).mpullback_vectorField
    (contMDiff_subtype_val.of_le (show (∞ : ℕ∞ω) ≤ ω from le_top))
    (fun x ↦ ⟨TauCeti.Manifold.tangentSpaceOpenEquiv x,
      (TauCeti.Manifold.mfderiv_subtype_val x).symm⟩) (by simp)

private theorem mlieBracket_openConstField (U : Opens (EuclideanSpace ℝ (Fin 4)))
    (u v : EuclideanSpace ℝ (Fin 4)) (x : U) :
    mlieBracket 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (openConstField U u)
      (openConstField U v) x = 0 := by
  rw [← mpullback_const_eq_openConstField, ← mpullback_const_eq_openConstField]
  let Uf : ∀ y : EuclideanSpace ℝ (Fin 4), TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) y :=
    fun y ↦ (NormedSpace.fromTangentSpace y).symm u
  let Vf : ∀ y : EuclideanSpace ℝ (Fin 4), TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) y :=
    fun y ↦ (NormedSpace.fromTangentSpace y).symm v
  have hm := mpullback_mlieBracket (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)))
    (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) (f := (Subtype.val : U → EuclideanSpace ℝ (Fin 4)))
    (V := Uf) (W := Vf)
    (((contMDiffAt_vectorSpace_iff_contDiffAt (n := 1)).2 contDiffAt_const).mdifferentiableAt
      one_ne_zero)
    (((contMDiffAt_vectorSpace_iff_contDiffAt (n := 1)).2 contDiffAt_const).mdifferentiableAt
      one_ne_zero)
    (contMDiff_subtype_val.of_le (show (2 : ℕ∞ω) ≤ ω from le_top) x) (by simp)
  have hUf : Uf = fun _ ↦ u := funext fun y ↦ NormedSpace.fromTangentSpace_symm_apply y u
  have hVf : Vf = fun _ ↦ v := funext fun y ↦ NormedSpace.fromTangentSpace_symm_apply y v
  rw [← hm, mpullback_apply, hUf, hVf, mlieBracket_const_model_space, map_zero]

private theorem contDiffAt_of_entrywise {m : ℕ}
    {M : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ} {q : EuclideanSpace ℝ (Fin m)}
    (h : ∀ i j : Fin m, ContDiffAt ℝ ∞ (fun y ↦ M y i j) q) : ContDiffAt ℝ ∞ M q := by
  let ofMat : (Fin m → Fin m → ℝ) →L[ℝ] Matrix (Fin m) (Fin m) ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := Matrix.of, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  exact ofMat.contDiff.contDiffAt.comp q
    (contDiffAt_pi.mpr fun i ↦ contDiffAt_pi.mpr fun j ↦ h i j)

private theorem isKillingField_openMatrixMetric (U : Opens (EuclideanSpace ℝ (Fin 4)))
    (M : EuclideanSpace ℝ (Fin 4) → Matrix (Fin 4) (Fin 4) ℝ)
    (hM : ∀ q ∈ U, ContDiffAt ℝ ∞ M q) (hsymm : ∀ q ∈ U, (M q).IsSymm)
    (hdet : ∀ q ∈ U, (M q).det ≠ 0) (v : EuclideanSpace ℝ (Fin 4))
    (hconst : ∀ (q : EuclideanSpace ℝ (Fin 4)) (s : ℝ), M (q + s • v) = M q) :
    (openMatrixMetric U M hM hsymm hdet).IsKillingField
      (openMatrixMetric U M hM hsymm hdet).leviCivitaConnection (openConstField U v) := by
  set g := openMatrixMetric U M hM hsymm hdet
  rw [TauCeti.Manifold.ContMDiffNondegenerateMetric.isKillingField_iff]
  intro x; ext a' b'; simp only [LinearMap.zero_apply]
  set a := openModelEquiv x a'; set b := openModelEquiv x b'
  have ha : openConstField U a x = a' := (openModelEquiv x).symm_apply_apply a'
  have hb : openConstField U b x = b' := (openModelEquiv x).symm_apply_apply b'
  rw [← ha, ← hb, g.isLeviCivitaConnection_leviCivitaConnection.lieDerivMetric_eq_mvfderiv
    ((contMDiff_openConstField U v x).mdifferentiableAt (by simp))
    ((contMDiff_openConstField U a x).mdifferentiableAt (by simp))
    ((contMDiff_openConstField U b x).mdifferentiableAt (by simp)),
    mlieBracket_openConstField, mlieBracket_openConstField]
  simp only [map_zero, zero_apply, sub_zero]
  let F : EuclideanSpace ℝ (Fin 4) → ℝ :=
    fun q ↦ ∑ i : Fin 4, ∑ j : Fin 4, M q i j * (a i * b j)
  have hpair :
      (fun y : U ↦ g y (openConstField U a y) (openConstField U b y)) = F ∘ Subtype.val :=
    funext fun y ↦ by
      simp only [g, openMatrixMetric_apply, openConstField_apply, Function.comp_apply, F]
  have hF_diff : DifferentiableAt ℝ F x.1 := by
    have hM_diff : DifferentiableAt ℝ M x.1 := (hM x.1 x.2).differentiableAt (by simp)
    refine DifferentiableAt.fun_sum fun i _ ↦ DifferentiableAt.fun_sum fun j _ ↦ ?_
    let evalMat : Matrix (Fin 4) (Fin 4) ℝ →L[ℝ] ℝ :=
      LinearMap.toContinuousLinearMap
        { toFun := fun N ↦ N i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    exact ((evalMat.differentiableAt).comp x.1 hM_diff).mul_const _
  have hline : fderiv ℝ F x.1 v = 0 := by
    have hray : (fun s : ℝ ↦ F (x.1 + s • v)) = fun _ ↦ F x.1 :=
      funext fun s ↦ by simp only [F, hconst]
    have h0 : HasDerivAt (fun s : ℝ ↦ x.1 + s • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x.1
    have hF0 : HasFDerivAt F (fderiv ℝ F x.1) (x.1 + (0 : ℝ) • v) := by
      simpa using hF_diff.hasFDerivAt
    have hd := (hF0.comp_hasDerivAt 0 h0).deriv
    dsimp only [Function.comp_def] at hd; rw [hray, deriv_const] at hd; exact hd.symm
  rw [hpair, mvfderiv_comp_apply x hF_diff.mdifferentiableAt
      ((contMDiff_subtype_val (n := ω) x).mdifferentiableAt (by simp)),
    TauCeti.Manifold.mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe, mvfderiv_eq_fderiv]
  change fderiv ℝ F x.1 (openModelEquiv x (openConstField U v x)) = 0
  rw [openConstField_apply, hline]

private theorem contDiffAt_platonicConformalFactor
    {V₁ V₂ : ℝ → ℝ} {q : EuclideanSpace ℝ (Fin 4)}
    (hV₁ : ContDiffAt ℝ ∞ V₁ (q 0)) (hV₂ : ContDiffAt ℝ ∞ V₂ (q 1)) :
    ContDiffAt ℝ ∞ (platonicConformalFactor V₁ V₂) q :=
  (hV₁.comp q (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff.contDiffAt).add
    (hV₂.comp q (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff.contDiffAt)

private theorem contDiffAt_platonicCovMetric {V₁ V₂ W₁ W₂ : ℝ → ℝ}
    {q : EuclideanSpace ℝ (Fin 4)}
    (hV₁ : ContDiffAt ℝ ∞ V₁ (q 0)) (hV₂ : ContDiffAt ℝ ∞ V₂ (q 1))
    (hW₁ : ContDiffAt ℝ ∞ W₁ (q 0)) (hW₂ : ContDiffAt ℝ ∞ W₂ (q 1))
    (hΩ : 0 < platonicConformalFactor V₁ V₂ q) :
    ContDiffAt ℝ ∞ (platonicCovMetric V₁ V₂ W₁ W₂) q := by
  have hw1 : ContDiffAt ℝ ∞ (fun y : EuclideanSpace ℝ (Fin 4) ↦ W₁ (y 0)) q :=
    hW₁.comp q (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff.contDiffAt
  have hw2 : ContDiffAt ℝ ∞ (fun y : EuclideanSpace ℝ (Fin 4) ↦ W₂ (y 1)) q :=
    hW₂.comp q (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff.contDiffAt
  have hΩcd := contDiffAt_platonicConformalFactor hV₁ hV₂
  have hΔcd : ContDiffAt ℝ ∞ (platonicDelta V₁ V₂ W₁ W₂) q :=
    (hΩcd.add (hw1.pow 2)).add (hw2.pow 2)
  have hΔpos : 0 < platonicDelta V₁ V₂ W₁ W₂ q := by rw [platonicDelta_apply]; positivity
  have hΩne : platonicConformalFactor V₁ V₂ q ≠ 0 := hΩ.ne'
  have hΔne : platonicDelta V₁ V₂ W₁ W₂ q ≠ 0 := hΔpos.ne'
  refine contDiffAt_of_entrywise fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> simp only [platonicCovMetric_def, Matrix.of_apply]
  all_goals first
    | exact contDiffAt_const.sub ((hw1.pow 2).div hΔcd hΔne)
    | exact contDiffAt_const.sub ((hw2.pow 2).div hΔcd hΔne)
    | exact (hw1.mul hw2).neg.div hΔcd hΔne
    | exact hw1.neg.div hΔcd hΔne
    | exact hw1.div hΔcd hΔne
    | exact hw2.neg.div hΔcd hΔne
    | exact hw2.div hΔcd hΔne
    | exact ((hw1.pow 2).add (hw2.pow 2)).div (hΩcd.mul hΔcd) (mul_ne_zero hΩne hΔne)
    | exact contDiffAt_const.div hΔcd hΔne
    | exact (contDiffAt_const.div hΔcd hΔne).neg

/-- The open Lorentzian domain `{q ∈ ℝ⁴ | 0 < V₁(q⁰) + V₂(q¹)}` for smooth potentials
`V₁, V₂`. -/
def platonicDomain (V₁ V₂ : ℝ → ℝ) (hV₁ : Continuous V₁) (hV₂ : Continuous V₂) :
    Opens (EuclideanSpace ℝ (Fin 4)) where
  carrier := {q | 0 < platonicConformalFactor V₁ V₂ q}
  is_open' := isOpen_lt continuous_const <|
    (hV₁.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous).add
      (hV₂.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous)

/-- The coordinate vector field `∂_u` on an open submanifold `U ⊆ ℝ⁴`. -/
def platonicDu (U : Opens (EuclideanSpace ℝ (Fin 4))) (x : U) :
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x :=
  openConstField U (EuclideanSpace.single 2 (1 : ℝ)) x

/-- The coordinate vector field `∂_t` on an open submanifold `U ⊆ ℝ⁴`. -/
def platonicDt (U : Opens (EuclideanSpace ℝ (Fin 4))) (x : U) :
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x :=
  openConstField U (EuclideanSpace.single 3 (1 : ℝ)) x

/-- Unfolding lemma for `platonicDu` in the model Euclidean space. -/
@[simp]
theorem fromTangentSpace_platonicDu (U : Opens (EuclideanSpace ℝ (Fin 4))) (x : U) :
    NormedSpace.fromTangentSpace (𝕜 := ℝ) x.1 (platonicDu U x) =
      EuclideanSpace.single 2 (1 : ℝ) := by
  simpa only [platonicDu, openModelEquiv_apply,
    TauCeti.Manifold.tangentSpaceOpenEquiv_apply] using
    openConstField_apply U (EuclideanSpace.single 2 (1 : ℝ)) x

/-- Unfolding lemma for `platonicDt` in the model Euclidean space. -/
@[simp]
theorem fromTangentSpace_platonicDt (U : Opens (EuclideanSpace ℝ (Fin 4))) (x : U) :
    NormedSpace.fromTangentSpace (𝕜 := ℝ) x.1 (platonicDt U x) =
      EuclideanSpace.single 3 (1 : ℝ) := by
  simpa only [platonicDt, openModelEquiv_apply,
    TauCeti.Manifold.tangentSpaceOpenEquiv_apply] using
    openConstField_apply U (EuclideanSpace.single 3 (1 : ℝ)) x

private theorem platonicCovMetric_add_smul_eq (V₁ V₂ W₁ W₂ : ℝ → ℝ)
    (v : EuclideanSpace ℝ (Fin 4)) (hv0 : v 0 = 0) (hv1 : v 1 = 0)
    (q : EuclideanSpace ℝ (Fin 4)) (s : ℝ) :
    platonicCovMetric V₁ V₂ W₁ W₂ (q + s • v) = platonicCovMetric V₁ V₂ W₁ W₂ q := by
  have h0 : (q + s • v) 0 = q 0 := by simp [hv0]
  have h1 : (q + s • v) 1 = q 1 := by simp [hv1]
  simp only [platonicCovMetric_def, platonicConformalFactor_apply, platonicDelta_apply, h0, h1]

section OpenPlatonic

variable (U : Opens (EuclideanSpace ℝ (Fin 4))) (V₁ V₂ W₁ W₂ : ℝ → ℝ)
  (hV₁ : ∀ q ∈ U, ContDiffAt ℝ ∞ V₁ (q 0)) (hV₂ : ∀ q ∈ U, ContDiffAt ℝ ∞ V₂ (q 1))
  (hW₁ : ∀ q ∈ U, ContDiffAt ℝ ∞ W₁ (q 0)) (hW₂ : ∀ q ∈ U, ContDiffAt ℝ ∞ W₂ (q 1))
  (hΩ : ∀ q ∈ U, 0 < platonicConformalFactor V₁ V₂ q)

/-- The smooth nondegenerate Platonic-wave Lorentzian metric on any open submanifold
`U ⊆ ℝ⁴` where `V₁, V₂, W₁, W₂` are `C^∞` and `0 < Ω`. -/
def platonicMetricOn :
    TauCeti.Manifold.ContMDiffNondegenerateMetric
      (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) (M := U) :=
  openMatrixMetric U (platonicCovMetric V₁ V₂ W₁ W₂)
    (fun q hq ↦ contDiffAt_platonicCovMetric (hV₁ q hq) (hV₂ q hq) (hW₁ q hq) (hW₂ q hq)
      (hΩ q hq))
    (fun q _ ↦ isSymm_platonicCovMetric V₁ V₂ W₁ W₂ q)
    (fun q hq ↦ det_platonicCovMetric_ne_zero (hΩ q hq).ne' <| by
      have hpos : 0 < platonicDelta V₁ V₂ W₁ W₂ q := by
        rw [platonicDelta_apply]; have := hΩ q hq; positivity
      exact hpos.ne')

/-- Pointwise evaluation of `platonicMetricOn`. -/
@[simp]
theorem platonicMetricOn_apply (x : U) (u v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x) :
    platonicMetricOn U V₁ V₂ W₁ W₂ hV₁ hV₂ hW₁ hW₂ hΩ x u v =
      ∑ i : Fin 4, ∑ j : Fin 4,
        platonicCovMetric V₁ V₂ W₁ W₂ x.1 i j *
          (NormedSpace.fromTangentSpace x.1 (TauCeti.Manifold.tangentSpaceOpenEquiv x u) i *
            NormedSpace.fromTangentSpace x.1 (TauCeti.Manifold.tangentSpaceOpenEquiv x v) j) :=
  openMatrixMetric_apply _ _ _ _ _ x u v

/-- `∂_u` is a Killing vector field of `platonicMetricOn`. -/
theorem isKillingField_platonicDu :
    let g := platonicMetricOn U V₁ V₂ W₁ W₂ hV₁ hV₂ hW₁ hW₂ hΩ
    g.IsKillingField g.leviCivitaConnection (platonicDu U) :=
  isKillingField_openMatrixMetric U _ _ _ _ (EuclideanSpace.single 2 (1 : ℝ))
    (platonicCovMetric_add_smul_eq V₁ V₂ W₁ W₂ _ (by simp) (by simp))

/-- `∂_t` is a Killing vector field of `platonicMetricOn`. -/
theorem isKillingField_platonicDt :
    let g := platonicMetricOn U V₁ V₂ W₁ W₂ hV₁ hV₂ hW₁ hW₂ hΩ
    g.IsKillingField g.leviCivitaConnection (platonicDt U) :=
  isKillingField_openMatrixMetric U _ _ _ _ (EuclideanSpace.single 3 (1 : ℝ))
    (platonicCovMetric_add_smul_eq V₁ V₂ W₁ W₂ _ (by simp) (by simp))

/-- Explicit value `g(∂_u, ∂_u) = (W₁² + W₂²) / (Ω Δ)`. -/
theorem platonicMetricOn_du_du (x : U) :
    platonicMetricOn U V₁ V₂ W₁ W₂ hV₁ hV₂ hW₁ hW₂ hΩ x (platonicDu U x) (platonicDu U x) =
      (W₁ (x.1 0) ^ 2 + W₂ (x.1 1) ^ 2) /
        (platonicConformalFactor V₁ V₂ x.1 * platonicDelta V₁ V₂ W₁ W₂ x.1) := by
  simp only [platonicMetricOn_apply, TauCeti.Manifold.tangentSpaceOpenEquiv_apply,
    fromTangentSpace_platonicDu, Fin.sum_univ_four]
  simp [platonicCovMetric_def]

/-- Nullity criterion: `∂_u` is null at `x` iff `W₁(x¹) = 0 ∧ W₂(x²) = 0` (and is spacelike
otherwise). -/
theorem isNullAt_platonicDu_iff (x : U) :
    platonicMetricOn U V₁ V₂ W₁ W₂ hV₁ hV₂ hW₁ hW₂ hΩ x (platonicDu U x) (platonicDu U x) = 0 ↔
      W₁ (x.1 0) = 0 ∧ W₂ (x.1 1) = 0 := by
  rw [platonicMetricOn_du_du]
  have hΩx : 0 < platonicConformalFactor V₁ V₂ x.1 := hΩ x.1 x.2
  have hΔx : 0 < platonicDelta V₁ V₂ W₁ W₂ x.1 := by rw [platonicDelta_apply]; positivity
  rw [div_eq_zero_iff, or_iff_left (mul_ne_zero hΩx.ne' hΔx.ne')]
  constructor
  · intro h; exact ⟨by nlinarith [sq_nonneg (W₂ (x.1 1))], by nlinarith [sq_nonneg (W₁ (x.1 0))]⟩
  · rintro ⟨h1, h2⟩; simp [h1, h2]

/-- When `W₁(x¹) ≠ 0 ∨ W₂(x²) ≠ 0`, `∂_u` is spacelike (`0 < g(∂_u, ∂_u)`). -/
theorem platonicMetricOn_du_du_pos {x : U} (hW : W₁ (x.1 0) ≠ 0 ∨ W₂ (x.1 1) ≠ 0) :
    0 < platonicMetricOn U V₁ V₂ W₁ W₂ hV₁ hV₂ hW₁ hW₂ hΩ x
      (platonicDu U x) (platonicDu U x) := by
  rw [platonicMetricOn_du_du]
  have hΩx : 0 < platonicConformalFactor V₁ V₂ x.1 := hΩ x.1 x.2
  have hΔx : 0 < platonicDelta V₁ V₂ W₁ W₂ x.1 := by rw [platonicDelta_apply]; positivity
  have hnum : 0 < W₁ (x.1 0) ^ 2 + W₂ (x.1 1) ^ 2 := by
    rcases hW with h1 | h2
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h1) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h2)
  exact div_pos hnum (mul_pos hΩx hΔx)

end OpenPlatonic

/-- The smooth nondegenerate Platonic-wave Lorentzian metric on `platonicDomain V₁ V₂` for
globally smooth `V₁, V₂, W₁, W₂`. -/
def platonicMetric (V₁ V₂ W₁ W₂ : ℝ → ℝ)
    (hV₁ : ContDiff ℝ ∞ V₁) (hV₂ : ContDiff ℝ ∞ V₂)
    (hW₁ : ContDiff ℝ ∞ W₁) (hW₂ : ContDiff ℝ ∞ W₂) :
    TauCeti.Manifold.ContMDiffNondegenerateMetric
      (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)))
      (M := platonicDomain V₁ V₂ hV₁.continuous hV₂.continuous) :=
  platonicMetricOn (platonicDomain V₁ V₂ hV₁.continuous hV₂.continuous) V₁ V₂ W₁ W₂
    (fun _ _ ↦ hV₁.contDiffAt) (fun _ _ ↦ hV₂.contDiffAt)
    (fun _ _ ↦ hW₁.contDiffAt) (fun _ _ ↦ hW₂.contDiffAt) (fun _ hq ↦ hq)

/-- The associated Bargmann–Eisenhart metric matrix `g̃ = Ω ((dx¹)² + (dx²)²) + 2 dt du - dt²`
in coordinates `(x¹, x², u, t)`. -/
def platonicBargmannMatrix (V₁ V₂ : ℝ → ℝ)
    (q : EuclideanSpace ℝ (Fin 4)) : Matrix (Fin 4) (Fin 4) ℝ :=
  let Ω := platonicConformalFactor V₁ V₂ q
  !![Ω, 0, 0, 0;
     0, Ω, 0, 0;
     0, 0, 0, 1;
     0, 0, 1, -1]

/-- Unfolding lemma for `platonicBargmannMatrix`. -/
theorem platonicBargmannMatrix_def (V₁ V₂ : ℝ → ℝ) (q : EuclideanSpace ℝ (Fin 4)) :
    platonicBargmannMatrix V₁ V₂ q =
      !![platonicConformalFactor V₁ V₂ q, 0, 0, 0;
         0, platonicConformalFactor V₁ V₂ q, 0, 0;
         0, 0, 0, 1;
         0, 0, 1, -1] := by rfl

/-- Symmetry of `platonicBargmannMatrix`. -/
theorem isSymm_platonicBargmannMatrix (V₁ V₂ : ℝ → ℝ) (q : EuclideanSpace ℝ (Fin 4)) :
    (platonicBargmannMatrix V₁ V₂ q).IsSymm := by
  ext i j; rw [Matrix.transpose_apply, platonicBargmannMatrix_def]
  fin_cases i <;> fin_cases j <;> rfl

/-- Determinant of `platonicBargmannMatrix` equals `-Ω²`. -/
theorem det_platonicBargmannMatrix (V₁ V₂ : ℝ → ℝ) (q : EuclideanSpace ℝ (Fin 4)) :
    (platonicBargmannMatrix V₁ V₂ q).det = -(platonicConformalFactor V₁ V₂ q) ^ 2 := by
  let Ω := platonicConformalFactor V₁ V₂ q
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![Ω, 0; 0, Ω]
  let D : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, -1]
  let e : Fin 2 ⊕ Fin 2 ≃ Fin 4 := finSumFinEquiv
  have hsub : (platonicBargmannMatrix V₁ V₂ q).submatrix e e =
      Matrix.fromBlocks A 0 0 D := by
    ext a b
    rcases a with i | i <;> rcases b with j | j <;> fin_cases i <;> fin_cases j <;> rfl
  have hdet : (platonicBargmannMatrix V₁ V₂ q).det =
      ((platonicBargmannMatrix V₁ V₂ q).submatrix e e).det :=
    (Matrix.det_submatrix_equiv_self e (platonicBargmannMatrix V₁ V₂ q)).symm
  rw [hdet, hsub, Matrix.det_fromBlocks_zero₁₂, Matrix.det_fin_two, Matrix.det_fin_two]
  simp only [A, D, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Ω]
  ring

private theorem contDiffAt_platonicBargmannMatrix {V₁ V₂ : ℝ → ℝ} {q : EuclideanSpace ℝ (Fin 4)}
    (hV₁ : ContDiffAt ℝ ∞ V₁ (q 0)) (hV₂ : ContDiffAt ℝ ∞ V₂ (q 1)) :
    ContDiffAt ℝ ∞ (platonicBargmannMatrix V₁ V₂) q := by
  have hΩ := contDiffAt_platonicConformalFactor hV₁ hV₂
  refine contDiffAt_of_entrywise fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> dsimp [platonicBargmannMatrix]
  all_goals first | exact hΩ | exact contDiffAt_const

section BargmannConformal

variable (U : Opens (EuclideanSpace ℝ (Fin 4))) (V₁ V₂ : ℝ → ℝ)
  (hV₁ : ∀ q ∈ U, ContDiffAt ℝ ∞ V₁ (q 0)) (hV₂ : ∀ q ∈ U, ContDiffAt ℝ ∞ V₂ (q 1))
  (hΩ : ∀ q ∈ U, 0 < platonicConformalFactor V₁ V₂ q)

/-- The smooth nondegenerate Bargmann–Eisenhart metric
`g̃ = Ω((dx¹)² + (dx²)²) + 2 dt du - dt²` on `U`. -/
def platonicBargmannMetricOn :
    TauCeti.Manifold.ContMDiffNondegenerateMetric
      (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) (M := U) :=
  openMatrixMetric U (platonicBargmannMatrix V₁ V₂)
    (fun q hq ↦ contDiffAt_platonicBargmannMatrix (hV₁ q hq) (hV₂ q hq))
    (fun q _ ↦ isSymm_platonicBargmannMatrix V₁ V₂ q)
    (fun q hq ↦ by
      rw [det_platonicBargmannMatrix]
      exact neg_ne_zero.mpr (pow_ne_zero 2 (hΩ q hq).ne'))

/-- Pointwise evaluation of `platonicBargmannMetricOn`. -/
@[simp]
theorem platonicBargmannMetricOn_apply (x : U)
    (u v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x) :
    platonicBargmannMetricOn U V₁ V₂ hV₁ hV₂ hΩ x u v =
      ∑ i : Fin 4, ∑ j : Fin 4,
        platonicBargmannMatrix V₁ V₂ x.1 i j *
          (NormedSpace.fromTangentSpace x.1 (TauCeti.Manifold.tangentSpaceOpenEquiv x u) i *
            NormedSpace.fromTangentSpace x.1 (TauCeti.Manifold.tangentSpaceOpenEquiv x v) j) :=
  openMatrixMetric_apply _ _ _ _ _ x u v

/-- `∂_u` is null for `platonicBargmannMetricOn`. -/
theorem isNull_platonicBargmann_du (x : U) :
    platonicBargmannMetricOn U V₁ V₂ hV₁ hV₂ hΩ x (platonicDu U x) (platonicDu U x) = 0 := by
  rw [platonicBargmannMetricOn_apply, TauCeti.Manifold.tangentSpaceOpenEquiv_apply,
    fromTangentSpace_platonicDu]
  simp [platonicBargmannMatrix_def]

private theorem isParallel_openConstField (U : Opens (EuclideanSpace ℝ (Fin 4)))
    (g : TauCeti.Manifold.ContMDiffNondegenerateMetric
      (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) (M := U))
    (v : EuclideanSpace ℝ (Fin 4))
    (hconst_pair : ∀ w : EuclideanSpace ℝ (Fin 4),
      ∃ c : ℝ, (fun y : U ↦ g y (openConstField U v y) (openConstField U w y)) = fun _ ↦ c)
    (hderiv_symm : ∀ (x : U) (a b : EuclideanSpace ℝ (Fin 4)),
      mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
        (fun y : U ↦ g y (openConstField U b y) (openConstField U a y)) x
        (openConstField U v x) = 0)
    (x : U) :
    g.leviCivitaConnection (openConstField U v) x = 0 := by
  ext w₁; simp only [zero_apply]
  refine (g.nondegenerate x).1 _ fun w₂ ↦ ?_
  rw [ContinuousLinearMap.toBilinForm_apply]
  let a := openModelEquiv x w₁
  let b := openModelEquiv x w₂
  have hk := g.two_apply_leviCivitaConnection_eq_koszul
    ((contMDiff_openConstField U a x).mdifferentiableAt (by simp))
    ((contMDiff_openConstField U v x).mdifferentiableAt (by simp))
    ((contMDiff_openConstField U b x).mdifferentiableAt (by simp)) (x := x)
  rw [g.koszul_apply] at hk
  obtain ⟨cb, hcb⟩ := hconst_pair b
  obtain ⟨ca, hca⟩ := hconst_pair a
  have hXY : (fun y : U ↦ g y (openConstField U a y) (openConstField U v y)) = fun _ ↦ ca :=
    funext fun y ↦ by rw [g.apply_comm]; exact congrFun hca y
  rw [hcb, hXY, mvfderiv_const, mvfderiv_const, hderiv_symm x a b,
    mlieBracket_openConstField, mlieBracket_openConstField, mlieBracket_openConstField,
    show openConstField U a x = w₁ from (openModelEquiv x).symm_apply_apply w₁,
    show openConstField U b x = w₂ from (openModelEquiv x).symm_apply_apply w₂] at hk
  simp only [zero_apply, map_zero, add_zero, sub_zero] at hk
  exact (mul_eq_zero.mp hk).resolve_left two_ne_zero

/-- `∂_u` is **parallel** (`∇^{g̃} ∂_u = 0`) for the Bargmann–Eisenhart metric `g̃`. -/
theorem leviCivitaConnection_platonicBargmann_du (x : U) :
    (platonicBargmannMetricOn U V₁ V₂ hV₁ hV₂ hΩ).leviCivitaConnection (platonicDu U) x = 0 := by
  refine isParallel_openConstField U _ (EuclideanSpace.single 2 (1 : ℝ)) (fun w ↦ ⟨w 3, ?_⟩)
    (fun y a b ↦ ?_) x
  · funext y
    simp only [platonicBargmannMetricOn_apply, platonicBargmannMatrix_def, Fin.sum_univ_four,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, ← openModelEquiv_apply,
      openConstField_apply, PiLp.single_apply, Fin.reduceEq, ite_true, ite_false]
    ring
  · let duVec : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single 2 (1 : ℝ)
    let F : EuclideanSpace ℝ (Fin 4) → ℝ :=
      fun q ↦ platonicConformalFactor V₁ V₂ q * (b 0 * a 0 + b 1 * a 1) +
        (b 2 * a 3 + b 3 * a 2 - b 3 * a 3)
    have hXZ_eq : (fun z : U ↦ platonicBargmannMetricOn U V₁ V₂ hV₁ hV₂ hΩ z
        (openConstField U b z) (openConstField U a z)) = F ∘ Subtype.val := funext fun z ↦ by
      simp only [platonicBargmannMetricOn_apply, platonicBargmannMatrix_def, Fin.sum_univ_four,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Function.comp_apply, F,
        ← openModelEquiv_apply, openConstField_apply]
      ring
    have hF_diff : DifferentiableAt ℝ F y.1 :=
      ((contDiffAt_platonicConformalFactor (hV₁ y.1 y.2) (hV₂ y.1 y.2)).differentiableAt
        (by simp) |>.mul_const _).add_const _
    have hF_dir : fderiv ℝ F y.1 duVec = 0 := by
      have hray : (fun s : ℝ ↦ F (y.1 + s • duVec)) = fun _ ↦ F y.1 := funext fun s ↦ by
        simp only [F, duVec, platonicConformalFactor_apply, PiLp.add_apply, PiLp.smul_apply,
          PiLp.single_apply, Fin.reduceEq, ite_false, smul_zero, add_zero]
      have h0 : HasDerivAt (fun s : ℝ ↦ y.1 + s • duVec) duVec 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const duVec).const_add y.1
      have hF0 : HasFDerivAt F (fderiv ℝ F y.1) (y.1 + (0 : ℝ) • duVec) := by
        simpa using hF_diff.hasFDerivAt
      have hd := (hF0.comp_hasDerivAt 0 h0).deriv
      dsimp only [Function.comp_def] at hd
      rw [hray, deriv_const] at hd; exact hd.symm
    have hsub_md : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
        𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (Subtype.val : U → EuclideanSpace ℝ (Fin 4)) y :=
      (contMDiff_subtype_val (n := ω) y).mdifferentiableAt (by simp)
    rw [hXZ_eq, mvfderiv_comp_apply y hF_diff.mdifferentiableAt hsub_md,
      TauCeti.Manifold.mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe, mvfderiv_eq_fderiv]
    change fderiv ℝ F y.1 (openModelEquiv y (openConstField U duVec y)) = 0
    rw [openConstField_apply, hF_dir]

include hV₁ hV₂ hΩ in
/-- Smoothness of the conformal factor `Θ(x) = Ω(x)⁻¹/²` relating `platonicMetricOn` to
`platonicBargmannMetricOn`. -/
theorem contMDiff_platonicConformalScaleFactor :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ) ∞
      (fun x : U ↦ (Real.sqrt (platonicConformalFactor V₁ V₂ x.1))⁻¹) := fun x ↦
  (((contDiffAt_platonicConformalFactor (hV₁ x.1 x.2) (hV₂ x.1 x.2)).sqrt
    (hΩ x.1 x.2).ne').inv (Real.sqrt_ne_zero'.mpr (hΩ x.1 x.2))).contMDiffAt.comp x
    ((contMDiff_subtype_val x).of_le le_top)

/-- When `W₁ = 0` and `W₂ = 0` on `U`, `platonicMetricOn` equals `Ω⁻¹ g̃`, i.e. the conformal
rescaling of `platonicBargmannMetricOn` by `Θ(x) = Ω(x)⁻¹/²`. -/
theorem platonicMetricOn_eq_conformalScale_bargmann (W₁ W₂ : ℝ → ℝ)
    (hW₁ : ∀ q ∈ U, ContDiffAt ℝ ∞ W₁ (q 0)) (hW₂ : ∀ q ∈ U, ContDiffAt ℝ ∞ W₂ (q 1))
    (hW₀ : ∀ q ∈ U, W₁ (q 0) = 0 ∧ W₂ (q 1) = 0) :
    platonicMetricOn U V₁ V₂ W₁ W₂ hV₁ hV₂ hW₁ hW₂ hΩ =
      (platonicBargmannMetricOn U V₁ V₂ hV₁ hV₂ hΩ).conformalScale
        (fun x ↦ (Real.sqrt (platonicConformalFactor V₁ V₂ x.1))⁻¹)
        (contMDiff_platonicConformalScaleFactor U V₁ V₂ hV₁ hV₂ hΩ)
        (fun x ↦ inv_pos.mpr (Real.sqrt_pos.mpr (hΩ x.1 x.2))) := by
  ext x u v
  simp only [platonicMetricOn_apply,
    TauCeti.Manifold.ContMDiffNondegenerateMetric.conformalScale_apply,
    platonicBargmannMetricOn_apply, inv_pow, Real.sq_sqrt (hΩ x.1 x.2).le, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hw1 : W₁ (x.1 0) = 0 := (hW₀ x.1 x.2).1
  have hw2 : W₂ (x.1 1) = 0 := (hW₀ x.1 x.2).2
  have hΩne : V₁ (x.1 0) + V₂ (x.1 1) ≠ 0 := (hΩ x.1 x.2).ne'
  have hentry : platonicCovMetric V₁ V₂ W₁ W₂ x.1 i j =
      (platonicConformalFactor V₁ V₂ x.1)⁻¹ * platonicBargmannMatrix V₁ V₂ x.1 i j := by
    fin_cases i <;> fin_cases j <;>
      simp [platonicCovMetric_def, platonicBargmannMatrix_def, platonicDelta_apply, hw1, hw2] <;>
      field_simp [hΩne]
  rw [hentry]; ring

/-- When `W₁ = 0` and `W₂ = 0`, `platonicMetricOn` is conformally related
(`AreConformallyRelated`) to the Bargmann–Eisenhart wave metric `platonicBargmannMetricOn`. -/
theorem areConformallyRelated_platonicMetric_bargmann (W₁ W₂ : ℝ → ℝ)
    (hW₁ : ∀ q ∈ U, ContDiffAt ℝ ∞ W₁ (q 0)) (hW₂ : ∀ q ∈ U, ContDiffAt ℝ ∞ W₂ (q 1))
    (hW₀ : ∀ q ∈ U, W₁ (q 0) = 0 ∧ W₂ (q 1) = 0) :
    TauCeti.Manifold.ContMDiffNondegenerateMetric.AreConformallyRelated
      (platonicMetricOn U V₁ V₂ W₁ W₂ hV₁ hV₂ hW₁ hW₂ hΩ)
      (platonicBargmannMetricOn U V₁ V₂ hV₁ hV₂ hΩ) :=
  (TauCeti.Manifold.ContMDiffNondegenerateMetric.areConformallyRelated_iff _ _).mpr
    ⟨fun x ↦ (Real.sqrt (platonicConformalFactor V₁ V₂ x.1))⁻¹,
      contMDiff_platonicConformalScaleFactor U V₁ V₂ hV₁ hV₂ hΩ,
      fun x ↦ inv_pos.mpr (Real.sqrt_pos.mpr (hΩ x.1 x.2)),
      platonicMetricOn_eq_conformalScale_bargmann U V₁ V₂ hV₁ hV₂ hΩ W₁ W₂ hW₁ hW₂ hW₀⟩

end BargmannConformal

private theorem lor_e3_ham :
    lorentzianEisenhartHamiltonian (n := 2) (fun _ _ ↦ 0) (fun _ _ _ ↦ 0) (fun _ _ ↦ 1)
      (0, EuclideanSpace.single 3 (1 : ℝ)) = 1 := by
  rw [← geodesicHamiltonian_bargmannEisenhartInvMatrix]
  change (1 / 2 : ℝ) * ∑ μ : Fin 4, ∑ ν : Fin 4,
    bargmannEisenhartInvMatrix (n := 2) (fun _ _ ↦ 0) (fun _ _ _ ↦ 0) (fun _ _ ↦ 1)
      (0 : EuclideanSpace ℝ (Fin 4)) μ ν * (EuclideanSpace.single (3 : Fin 4) (1 : ℝ)) μ *
      (EuclideanSpace.single (3 : Fin 4) (1 : ℝ)) ν = 1
  simp only [Fin.sum_univ_four, bargmannEisenhartInvMatrix_def, Matrix.of_apply,
    PiLp.single_apply, Fin.reduceEq, ite_true, ite_false, mul_zero, zero_mul, add_zero, zero_add,
    mul_one]
  rw [show (3 : Fin 4) = Fin.last 3 from rfl]
  simp only [Fin.lastCases_last, Finset.sum_const_zero, add_zero]; norm_num

private theorem lorNullIdx_two : lorNullIdx 2 = 3 := by
  have h := lor_e3_ham; rw [lorentzianEisenhartHamiltonian_apply] at h; by_contra hne
  have hnu : (EuclideanSpace.single (3 : Fin 4) (1 : ℝ)) (lorNullIdx 2) = 0 := by
    simp [Ne.symm hne]
  rw [hnu] at h; norm_num at h

private theorem lorTimeIdx_two : lorTimeIdx 2 = 2 := by
  let u : EuclideanSpace ℝ (Fin 4) :=
    (EuclideanSpace.single 2 (1 : ℝ) + EuclideanSpace.single 3 1 : EuclideanSpace ℝ (Fin 4))
  have h1 := geodesicHamiltonian_bargmannEisenhartInvMatrix (n := 2)
    (fun _ _ ↦ 0) (fun _ _ _ ↦ 0) (fun _ _ ↦ 0) ((0 : EuclideanSpace ℝ (Fin 4)), u)
  rw [lorentzianEisenhartHamiltonian_apply, lorNullIdx_two] at h1
  have hlhs :
      (1 / 2 : ℝ) * ∑ μ : Fin 4, ∑ ν : Fin 4,
        bargmannEisenhartInvMatrix (n := 2) (fun _ _ ↦ 0) (fun _ _ _ ↦ 0) (fun _ _ ↦ 0)
          (0 : EuclideanSpace ℝ (Fin 4)) μ ν * u μ * u ν = 1 := by
    simp only [Fin.sum_univ_four, bargmannEisenhartInvMatrix_def, Matrix.of_apply, u,
      PiLp.add_apply, PiLp.single_apply, Fin.reduceEq, ite_true, ite_false, add_zero, zero_add,
      mul_zero, zero_mul, mul_one]
    rw [show (2 : Fin 4) = (Fin.last 2).castSucc from rfl, show (3 : Fin 4) = Fin.last 3 from rfl]
    simp only [Fin.lastCases_last, Fin.lastCases_castSucc, Finset.sum_const_zero, zero_add,
      add_zero]; norm_num
  rw [hlhs] at h1
  have hne3 : lorTimeIdx 2 ≠ 3 := fun heq ↦ by
    have h2 := lor_e3_ham; rw [lorentzianEisenhartHamiltonian_apply, lorNullIdx_two, heq] at h2
    simp at h2
  have hu3 : u 3 = 1 := by simp [u]
  simp only [Matrix.zero_apply, zero_mul, Finset.sum_const_zero, mul_zero, add_zero, zero_add,
    hu3, mul_one] at h1
  have hmem : (if lorTimeIdx 2 = 2 then (1 : ℝ) else 0) +
      (if lorTimeIdx 2 = 3 then 1 else 0) = 1 := by
    simpa [u, PiLp.add_apply, PiLp.single_apply] using h1.symm
  by_contra hne2
  simp only [hne2, hne3, ite_false, add_zero] at hmem; norm_num at hmem

private theorem lorSpatialIdx_two_zero : lorSpatialIdx (n := 2) 0 = 0 := by
  have h := geodesicHamiltonian_bargmannEisenhartInvMatrix (n := 2)
    (fun _ _ ↦ !![1, 0; 0, 2]) (fun _ _ _ ↦ 0) (fun _ _ ↦ 0) (0, EuclideanSpace.single 0 1)
  rw [lorentzianEisenhartHamiltonian_apply, lorTimeIdx_two, lorNullIdx_two] at h
  have hlhs :
      (1 / 2 : ℝ) * ∑ μ : Fin 4, ∑ ν : Fin 4,
        bargmannEisenhartInvMatrix (n := 2) (fun _ _ ↦ !![1, 0; 0, 2]) (fun _ _ _ ↦ 0)
          (fun _ _ ↦ 0) (0 : EuclideanSpace ℝ (Fin 4)) μ ν *
          (EuclideanSpace.single (0 : Fin 4) (1 : ℝ)) μ *
          (EuclideanSpace.single (0 : Fin 4) (1 : ℝ)) ν = 1 / 2 := by
    simp only [Fin.sum_univ_four, bargmannEisenhartInvMatrix_def, Matrix.of_apply,
      PiLp.single_apply, Fin.reduceEq, ite_true, ite_false, mul_zero, zero_mul, add_zero,
      zero_add, mul_one]
    rw [show (0 : Fin 4) = (0 : Fin 2).castSucc.castSucc from rfl]
    simp only [Fin.lastCases_castSucc, Matrix.cons_val_zero]; norm_num
  rw [hlhs] at h
  simp only [PiLp.single_apply, Fin.reduceEq, ite_false, sub_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, mul_zero, add_zero, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one] at h
  by_contra hne; simp only [hne, ite_false] at h; split_ifs at h <;> norm_num at h

private theorem lorSpatialIdx_two_one : lorSpatialIdx (n := 2) 1 = 1 := by
  have h := geodesicHamiltonian_bargmannEisenhartInvMatrix (n := 2)
    (fun _ _ ↦ !![1, 0; 0, 2]) (fun _ _ _ ↦ 0) (fun _ _ ↦ 0) (0, EuclideanSpace.single 1 1)
  rw [lorentzianEisenhartHamiltonian_apply, lorTimeIdx_two, lorNullIdx_two] at h
  have hlhs :
      (1 / 2 : ℝ) * ∑ μ : Fin 4, ∑ ν : Fin 4,
        bargmannEisenhartInvMatrix (n := 2) (fun _ _ ↦ !![1, 0; 0, 2]) (fun _ _ _ ↦ 0)
          (fun _ _ ↦ 0) (0 : EuclideanSpace ℝ (Fin 4)) μ ν *
          (EuclideanSpace.single (1 : Fin 4) (1 : ℝ)) μ *
          (EuclideanSpace.single (1 : Fin 4) (1 : ℝ)) ν = 1 := by
    simp only [Fin.sum_univ_four, bargmannEisenhartInvMatrix_def, Matrix.of_apply,
      PiLp.single_apply, Fin.reduceEq, ite_true, ite_false, mul_zero, zero_mul, add_zero,
      zero_add, mul_one]
    rw [show (1 : Fin 4) = (1 : Fin 2).castSucc.castSucc from rfl]
    simp only [Fin.lastCases_castSucc, Matrix.cons_val_one]; norm_num
  rw [hlhs] at h
  simp only [PiLp.single_apply, Fin.reduceEq, ite_false, sub_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, mul_zero, add_zero, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one] at h
  by_contra hne; split_ifs at h <;> norm_num at h

/-- Under swapping `(u, t) ↔ (t, u)` (`Equiv.swap 2 3`), `platonicBargmannMatrix` coincides with
the `bargmannEisenhartMatrix` of Section 3.1 with spatial metric `Ω • I₂`, `A = 0`, `V = 1/2`. -/
theorem platonicBargmannMatrix_submatrix_swap_eq (V₁ V₂ : ℝ → ℝ) (q : EuclideanSpace ℝ (Fin 4)) :
    (platonicBargmannMatrix V₁ V₂ q).submatrix (Equiv.swap (2 : Fin 4) 3)
        (Equiv.swap (2 : Fin 4) 3) =
      bargmannEisenhartMatrix (n := 2)
        (fun q₀ _ ↦ (V₁ (q₀ 0) + V₂ (q₀ 1)) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
        (fun _ _ _ ↦ 0) (fun _ _ ↦ (1 / 2 : ℝ)) q := by
  have hsw2 : Equiv.swap (2 : Fin 4) 3 (Fin.last 3) = 2 := by decide
  have hsw3 : Equiv.swap (2 : Fin 4) 3 (Fin.last 2).castSucc = 3 := by decide
  have hswi : ∀ i : Fin 2, Equiv.swap (2 : Fin 4) 3 i.castSucc.castSucc = i.castSucc.castSucc :=
    fun i ↦ by fin_cases i <;> decide
  ext μ ν
  rw [Matrix.submatrix_apply, platonicBargmannMatrix_def, bargmannEisenhartMatrix_def]
  refine Fin.lastCases ?_ (Fin.lastCases ?_ fun i ↦ ?_) μ <;>
    refine Fin.lastCases ?_ (Fin.lastCases ?_ fun j ↦ ?_) ν <;>
    simp only [Fin.lastCases_last, Fin.lastCases_castSucc, lorBaseQ_apply,
      lorSpatialIdx_two_zero, lorSpatialIdx_two_one, platonicConformalFactor_apply,
      Matrix.of_apply]
  · rw [hsw2]; simp
  · rw [hsw2, hsw3]; simp
  · rw [hsw2, hswi j]; fin_cases j <;> simp
  · rw [hsw3, hsw2]; simp
  · rw [hsw3]; simp
  · rw [hsw3, hswi j]; fin_cases j <;> simp
  · rw [hswi i, hsw2]; fin_cases i <;> simp
  · rw [hswi i, hsw3]; fin_cases i <;> simp
  · rw [hswi i, hswi j]; fin_cases i <;> fin_cases j <;> simp

end Papers.arxiv_2509_19950
