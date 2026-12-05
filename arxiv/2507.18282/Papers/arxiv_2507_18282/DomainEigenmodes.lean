module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Appelo, Jeffrey W. Banks, William D.
   Henshaw, Ngan Le, Donald W. Schwendeman, "EigenWave: An Optimal O(N) Method for Computing
   Eigenvalues and Eigenvectors by Time-Filtering the Wave Equation", arXiv:2507.18282,
   https://arxiv.org/abs/2507.18282. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.BallDirichletModes
public import PaperLib.Analysis.PDE.BoxSineBasis
public import PaperLib.Analysis.SpecialFunctions.BesselZero
public import PaperLib.NumericalAnalysis.FiniteDifference.DirichletLaplacian
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Papers.arxiv_2507_18282.ContinuousWaveHoltz
public import Papers.arxiv_2507_18282.DiscreteTimeStepping

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.LinearAlgebra.Matrix.PosDef.Kronecker

/-!
# Eigenpair Accuracy Metrics and Benchmark Domain Eigenmodes

This module formalizes the eigenpair accuracy metrics and the exact continuous and discrete
Dirichlet Laplacian eigenmodes on the benchmark domains of `arXiv:2507.18282` under standard Lean
axioms:

1. Relative eigenvalue error, relative eigenvector error in the max norm, relative eigenpair
   residual, and the `L²`-orthogonal-projection / `ℓ∞`-distance error metric for multiple
   eigenvalues.
2. Exact continuous Dirichlet eigenvalues, weak `H¹₀` eigenfunctions, and multiplicities (`≥ 2` on
   the unit square, `≥ 3` and `≥ 6` on the unit cube), together with the second-order Cartesian
   finite-difference Dirichlet Laplacians in 2D and 3D, exact Kronecker-DST eigenmodes, implicit
   EigenWave spectral action, and `O(h²)` eigenvalue convergence.
3. Exact Dirichlet eigenvalues, polar Bessel eigenmodes, weak `H¹₀` realizations, and
   `L²`-orthogonal multiplicity `≥ 2` on circular disks of radius `a > 0`.
4. Exact Dirichlet eigenvalues, spherical Bessel / associated Legendre-Fourier eigenmodes, weak
   `H¹₀` realizations, and multiplicity `≥ 2 m_φ + 1` (hence arbitrarily large multiplicities) on
   three-dimensional solid spheres of radius `a > 0`.

## Source correspondence

Corresponds to Section 6 (`tex/numericalResults.tex`, `tex/squareEigenpairs.tex`,
`tex/diskEigenpairs.tex`, `tex/boxEigenpairs.tex`, `tex/sphereEigenpairs.tex`) and Appendix C.1
(`tex/accuracyOfEigenpairs.tex`) of `arXiv:2507.18282`.
-/

@[expose] public section

namespace Papers.arxiv_2507_18282

open Filter Matrix MeasureTheory Real Set TopologicalSpace
open scoped InnerProductSpace Kronecker Topology

/-! ### 1. Eigenpair Accuracy Metrics -/

section AccuracyMetrics

/-- Relative error in a computed eigenvalue `lam` compared to the reference value `lamTrue`. -/
noncomputable def eigenvalueRelErr (lam lamTrue : ℝ) : ℝ :=
  |lam - lamTrue| / lamTrue

/-- Definitional unfolding of `eigenvalueRelErr`. -/
theorem eigenvalueRelErr_def (lam lamTrue : ℝ) :
    eigenvalueRelErr lam lamTrue = |lam - lamTrue| / lamTrue := rfl

/-- Nonnegativity of `eigenvalueRelErr` when `0 ≤ lamTrue`. -/
theorem eigenvalueRelErr_nonneg {lam lamTrue : ℝ} (hTrue : 0 ≤ lamTrue) :
    0 ≤ eigenvalueRelErr lam lamTrue :=
  div_nonneg (abs_nonneg _) hTrue

/-- For `0 < lamTrue`, the relative eigenvalue error vanishes iff `lam = lamTrue`. -/
theorem eigenvalueRelErr_eq_zero_iff {lam lamTrue : ℝ} (hTrue : 0 < lamTrue) :
    eigenvalueRelErr lam lamTrue = 0 ↔ lam = lamTrue := by
  rw [eigenvalueRelErr_def, div_eq_zero_iff, abs_eq_zero, sub_eq_zero]
  exact ⟨fun h ↦ h.resolve_right hTrue.ne', Or.inl⟩

/-- Relative max-norm (`ℓ∞`) error in a computed eigenvector `v` compared to `vTrue`. -/
noncomputable def eigenvectorRelErr {I : Type*} [Fintype I] (v vTrue : I → ℝ) : ℝ :=
  ‖v - vTrue‖ / ‖vTrue‖

/-- Definitional unfolding of `eigenvectorRelErr`. -/
theorem eigenvectorRelErr_def {I : Type*} [Fintype I] (v vTrue : I → ℝ) :
    eigenvectorRelErr v vTrue = ‖v - vTrue‖ / ‖vTrue‖ := rfl

/-- Nonnegativity of `eigenvectorRelErr`. -/
theorem eigenvectorRelErr_nonneg {I : Type*} [Fintype I] (v vTrue : I → ℝ) :
    0 ≤ eigenvectorRelErr v vTrue :=
  div_nonneg (norm_nonneg _) (norm_nonneg _)

/-- For `vTrue ≠ 0`, the relative eigenvector error vanishes iff `v = vTrue`. -/
theorem eigenvectorRelErr_eq_zero_iff {I : Type*} [Fintype I] {v vTrue : I → ℝ}
    (hv : vTrue ≠ 0) :
    eigenvectorRelErr v vTrue = 0 ↔ v = vTrue := by
  rw [eigenvectorRelErr_def, div_eq_zero_iff, norm_eq_zero, norm_eq_zero, sub_eq_zero]
  exact ⟨fun h ↦ h.resolve_right hv, Or.inl⟩

/-- Relative max-norm (`ℓ∞`) eigenpair residual `‖L *ᵥ v + λ² • v‖_∞ / λ²`. -/
noncomputable def eigenpairRelRes {I : Type*} [Fintype I]
    (L : Matrix I I ℝ) (lam : ℝ) (v : I → ℝ) : ℝ :=
  ‖L *ᵥ v + (lam ^ 2) • v‖ / lam ^ 2

/-- Definitional unfolding of `eigenpairRelRes`. -/
theorem eigenpairRelRes_def {I : Type*} [Fintype I]
    (L : Matrix I I ℝ) (lam : ℝ) (v : I → ℝ) :
    eigenpairRelRes L lam v = ‖L *ᵥ v + (lam ^ 2) • v‖ / lam ^ 2 := rfl

/-- Nonnegativity of `eigenpairRelRes`. -/
theorem eigenpairRelRes_nonneg {I : Type*} [Fintype I]
    (L : Matrix I I ℝ) (lam : ℝ) (v : I → ℝ) :
    0 ≤ eigenpairRelRes L lam v :=
  div_nonneg (norm_nonneg _) (sq_nonneg _)

/-- For `lam ≠ 0`, the relative eigenpair residual vanishes iff `L *ᵥ v = -(lam ^ 2) • v`. -/
theorem eigenpairRelRes_eq_zero_iff {I : Type*} [Fintype I]
    (L : Matrix I I ℝ) {lam : ℝ} (hlam : lam ≠ 0) (v : I → ℝ) :
    eigenpairRelRes L lam v = 0 ↔ L *ᵥ v = -(lam ^ 2) • v := by
  rw [eigenpairRelRes_def, div_eq_zero_iff, norm_eq_zero, add_eq_zero_iff_eq_neg, neg_smul]
  exact ⟨fun h ↦ h.resolve_right (pow_ne_zero 2 hlam), Or.inl⟩

/-- Max-norm distance from an approximate eigenvector `v` to its `L²`-orthogonal projection onto a
true discrete eigenspace `E`. -/
noncomputable def eigenspaceProjDistInf {I : Type*} [Fintype I]
    (E : Submodule ℝ (EuclideanSpace ℝ I)) (v : EuclideanSpace ℝ I) : ℝ :=
  ‖(v - E.starProjection v).ofLp‖

/-- Definitional unfolding of `eigenspaceProjDistInf`. -/
theorem eigenspaceProjDistInf_def {I : Type*} [Fintype I]
    (E : Submodule ℝ (EuclideanSpace ℝ I)) (v : EuclideanSpace ℝ I) :
    eigenspaceProjDistInf E v = ‖(v - E.starProjection v).ofLp‖ := rfl

/-- Nonnegativity of `eigenspaceProjDistInf`. -/
theorem eigenspaceProjDistInf_nonneg {I : Type*} [Fintype I]
    (E : Submodule ℝ (EuclideanSpace ℝ I)) (v : EuclideanSpace ℝ I) :
    0 ≤ eigenspaceProjDistInf E v :=
  norm_nonneg _

/-- The max-norm projection distance vanishes iff `v` belongs to the eigenspace `E`. -/
theorem eigenspaceProjDistInf_eq_zero_iff {I : Type*} [Fintype I]
    (E : Submodule ℝ (EuclideanSpace ℝ I)) (v : EuclideanSpace ℝ I) :
    eigenspaceProjDistInf E v = 0 ↔ v ∈ E := by
  have h0 : (v - E.starProjection v).ofLp = 0 ↔ v - E.starProjection v = 0 :=
    ⟨fun h ↦ by ext i; exact congrFun h i, fun h ↦ by rw [h]; rfl⟩
  rw [eigenspaceProjDistInf_def, norm_eq_zero, h0, sub_eq_zero, eq_comm,
    Submodule.starProjection_eq_self_iff]

/-- Least-squares optimality: the orthogonal projection `E.starProjection v` minimizes the `L²`
distance `‖v - w‖` over all `w ∈ E`. -/
theorem norm_sub_starProjection_le {I : Type*} [Fintype I]
    (E : Submodule ℝ (EuclideanSpace ℝ I)) (v : EuclideanSpace ℝ I)
    {w : EuclideanSpace ℝ I} (hw : w ∈ E) :
    ‖v - E.starProjection v‖ ≤ ‖v - w‖ := by
  have horth : ⟪v - E.starProjection v, E.starProjection v - w⟫_ℝ = 0 :=
    Submodule.starProjection_inner_eq_zero v _ (E.sub_mem (E.starProjection_apply_mem v) hw)
  have hsq : ‖v - w‖ ^ 2 = ‖v - E.starProjection v‖ ^ 2 + ‖E.starProjection v - w‖ ^ 2 := by
    have hsplit : v - w = (v - E.starProjection v) + (E.starProjection v - w) := by abel
    rw [hsplit, norm_add_sq_real, horth, mul_zero, add_zero]
  nlinarith [norm_nonneg (v - E.starProjection v), norm_nonneg (v - w),
    sq_nonneg ‖E.starProjection v - w‖]

/-- The max-norm projection distance is bounded above by the `L²` projection error. -/
theorem eigenspaceProjDistInf_le_norm_sub_starProjection {I : Type*} [Fintype I]
    (E : Submodule ℝ (EuclideanSpace ℝ I)) (v : EuclideanSpace ℝ I) :
    eigenspaceProjDistInf E v ≤ ‖v - E.starProjection v‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i ↦
    PiLp.norm_apply_le (v - E.starProjection v) i

end AccuracyMetrics

/-! ### 2. Continuous Unit Square and Unit Box Eigenmodes -/

section ContinuousBoxEigenmodes

/-- The open unit cube `(0, 1)^3 ⊂ ℝ³`. -/
def unitBoxOpens : Opens (EuclideanSpace ℝ (Fin 3)) :=
  TauCeti.PDE.openBox (fun _ : Fin 3 ↦ (0 : ℝ)) (fun _ ↦ 1)

/-- Definitional unfolding of `unitBoxOpens`. -/
theorem unitBoxOpens_def :
    unitBoxOpens = TauCeti.PDE.openBox (fun _ : Fin 3 ↦ (0 : ℝ)) (fun _ ↦ 1) := rfl

/-- Exact continuous Dirichlet frequency `π √((k₀ + 1)² + (k₁ + 1)²)` on the unit square. -/
noncomputable def squareContEig (k : Fin 2 → ℕ) : ℝ :=
  Real.pi * Real.sqrt (((k 0 + 1 : ℕ) : ℝ) ^ 2 + ((k 1 + 1 : ℕ) : ℝ) ^ 2)

/-- Exact continuous Dirichlet frequency `π √((k₀ + 1)² + (k₁ + 1)² + (k₂ + 1)²)` on the unit
cube. -/
noncomputable def boxContEig (k : Fin 3 → ℕ) : ℝ :=
  Real.pi * Real.sqrt
    (((k 0 + 1 : ℕ) : ℝ) ^ 2 + ((k 1 + 1 : ℕ) : ℝ) ^ 2 + ((k 2 + 1 : ℕ) : ℝ) ^ 2)

/-- Definitional unfolding of `squareContEig`. -/
theorem squareContEig_def (k : Fin 2 → ℕ) :
    squareContEig k =
      Real.pi * Real.sqrt (((k 0 + 1 : ℕ) : ℝ) ^ 2 + ((k 1 + 1 : ℕ) : ℝ) ^ 2) := rfl

/-- Definitional unfolding of `boxContEig`. -/
theorem boxContEig_def (k : Fin 3 → ℕ) :
    boxContEig k =
      Real.pi * Real.sqrt
        (((k 0 + 1 : ℕ) : ℝ) ^ 2 + ((k 1 + 1 : ℕ) : ℝ) ^ 2 + ((k 2 + 1 : ℕ) : ℝ) ^ 2) := rfl

/-- Positivity of `squareContEig`. -/
theorem squareContEig_pos (k : Fin 2 → ℕ) : 0 < squareContEig k :=
  mul_pos Real.pi_pos (Real.sqrt_pos.mpr (by positivity))

/-- Positivity of `boxContEig`. -/
theorem boxContEig_pos (k : Fin 3 → ℕ) : 0 < boxContEig k :=
  mul_pos Real.pi_pos (Real.sqrt_pos.mpr (by positivity))

/-- Agreement of `(squareContEig k)^2` with `TauCeti.PDE.openBoxDirichletEigenvalue`. -/
theorem squareContEig_sq_eq_openBoxDirichletEigenvalue (k : Fin 2 → ℕ) :
    squareContEig k ^ 2 =
      TauCeti.PDE.openBoxDirichletEigenvalue (fun _ : Fin 2 ↦ (0 : ℝ)) (fun _ ↦ 1) k := by
  rw [squareContEig_def, mul_pow, Real.sq_sqrt (by positivity),
    TauCeti.PDE.openBoxDirichletEigenvalue_def, Fin.sum_univ_two]
  simp only [sub_zero, div_one]; ring

/-- Agreement of `(boxContEig k)^2` with `TauCeti.PDE.openBoxDirichletEigenvalue`. -/
theorem boxContEig_sq_eq_openBoxDirichletEigenvalue (k : Fin 3 → ℕ) :
    boxContEig k ^ 2 =
      TauCeti.PDE.openBoxDirichletEigenvalue (fun _ : Fin 3 ↦ (0 : ℝ)) (fun _ ↦ 1) k := by
  rw [boxContEig_def, mul_pow, Real.sq_sqrt (by positivity),
    TauCeti.PDE.openBoxDirichletEigenvalue_def, Fin.sum_univ_three]
  simp only [sub_zero, div_one]; ring

private lemma exists_orthonormal_dirichletEigenfunctions_unitBox_general {d : ℕ} {J : Type*}
    {κ : J → (Fin d → ℕ)} (hκ : Function.Injective κ) {lamSq : ℝ}
    (hlam : ∀ j,
      TauCeti.PDE.openBoxDirichletEigenvalue (fun _ : Fin d ↦ (0 : ℝ)) (fun _ ↦ 1) (κ j) =
        lamSq) :
    ∃ u : J → TauCeti.W1p0 volume
        (TauCeti.PDE.openBox (fun _ : Fin d ↦ (0 : ℝ)) (fun _ ↦ 1)) 2,
      LinearIndependent ℝ u ∧
      Orthonormal ℝ (fun j ↦
        TauCeti.W1p.value (u j : TauCeti.W1p volume
          (TauCeti.PDE.openBox (fun _ : Fin d ↦ (0 : ℝ)) (fun _ ↦ 1)) 2)) ∧
      ∀ j, ∀ v : TauCeti.W1p0 volume
          (TauCeti.PDE.openBox (fun _ : Fin d ↦ (0 : ℝ)) (fun _ ↦ 1)) 2,
        TauCeti.PDE.energyFormH1 (fun _ ↦ 1) 0 0
            (u j : TauCeti.W1p volume
              (TauCeti.PDE.openBox (fun _ : Fin d ↦ (0 : ℝ)) (fun _ ↦ 1)) 2)
            (v : TauCeti.W1p volume
              (TauCeti.PDE.openBox (fun _ : Fin d ↦ (0 : ℝ)) (fun _ ↦ 1)) 2) =
          lamSq *
            ⟪TauCeti.W1p.value (u j : TauCeti.W1p volume
                (TauCeti.PDE.openBox (fun _ : Fin d ↦ (0 : ℝ)) (fun _ ↦ 1)) 2),
              TauCeti.W1p.value (v : TauCeti.W1p volume
                (TauCeti.PDE.openBox (fun _ : Fin d ↦ (0 : ℝ)) (fun _ ↦ 1)) 2)⟫_ℝ := by
  have hab : ∀ _ : Fin d, (0 : ℝ) < 1 := fun _ ↦ zero_lt_one
  choose u hu_val hu_eq using fun j ↦ TauCeti.PDE.exists_w1p0_openBoxSineHilbertBasis hab (κ j)
  have horth : Orthonormal ℝ (fun j ↦
      TauCeti.W1p.value (u j : TauCeti.W1p volume
        (TauCeti.PDE.openBox (fun _ : Fin d ↦ (0 : ℝ)) (fun _ ↦ 1)) 2)) := by
    rw [show (fun j ↦ TauCeti.W1p.value (u j : TauCeti.W1p volume
        (TauCeti.PDE.openBox (fun _ : Fin d ↦ (0 : ℝ)) (fun _ ↦ 1)) 2)) =
      ⇑(TauCeti.PDE.openBoxSineHilbertBasis hab) ∘ κ from funext hu_val]
    exact (TauCeti.PDE.openBoxSineHilbertBasis hab).orthonormal.comp κ hκ
  have hlin : LinearIndependent ℝ u :=
    LinearIndependent.of_comp
      (TauCeti.W1p0.valueL (mu := volume)
        (Omega := TauCeti.PDE.openBox (fun _ : Fin d ↦ (0 : ℝ)) (fun _ ↦ 1))
        (p := 2)).toLinearMap
      (by
        have heq_fn :
            (⇑(TauCeti.W1p0.valueL (mu := volume)
              (Omega := TauCeti.PDE.openBox (fun _ : Fin d ↦ (0 : ℝ)) (fun _ ↦ 1))
              (p := 2)).toLinearMap ∘ u) =
            fun j ↦ TauCeti.W1p.value (u j : TauCeti.W1p volume
              (TauCeti.PDE.openBox (fun _ : Fin d ↦ (0 : ℝ)) (fun _ ↦ 1)) 2) :=
          funext fun j ↦ TauCeti.W1p0.valueL_apply (u j)
        rw [heq_fn]
        exact horth.linearIndependent)
  exact ⟨u, hlin, horth, fun j v ↦ by rw [hu_eq j v, hlam j]⟩

/-- Every `(squareContEig k)^2` is a weak Dirichlet Laplacian eigenvalue on `unitSquareOpens`. -/
theorem isDirichletEigenvalue_unitSquare (k : Fin 2 → ℕ) :
    TauCeti.PDE.IsDirichletEigenvalue volume unitSquareOpens (fun _ ↦ 1) 0 0
      (squareContEig k ^ 2) := by
  obtain ⟨u, hlin, _, heq⟩ := exists_orthonormal_dirichletEigenfunctions_unitBox_general
    (d := 2) (J := Unit) (κ := fun _ ↦ k) (fun _ _ _ ↦ rfl)
    (lamSq := squareContEig k ^ 2)
    (fun _ ↦ (squareContEig_sq_eq_openBoxDirichletEigenvalue k).symm)
  exact (TauCeti.PDE.isDirichletEigenvalue_iff _).2 ⟨u (), hlin.ne_zero (), heq ()⟩

/-- Every `(boxContEig k)^2` is a weak Dirichlet Laplacian eigenvalue on `unitBoxOpens`. -/
theorem isDirichletEigenvalue_unitBox (k : Fin 3 → ℕ) :
    TauCeti.PDE.IsDirichletEigenvalue volume unitBoxOpens (fun _ ↦ 1) 0 0 (boxContEig k ^ 2) := by
  obtain ⟨u, hlin, _, heq⟩ := exists_orthonormal_dirichletEigenfunctions_unitBox_general
    (d := 3) (J := Unit) (κ := fun _ ↦ k) (fun _ _ _ ↦ rfl)
    (lamSq := boxContEig k ^ 2) (fun _ ↦ (boxContEig_sq_eq_openBoxDirichletEigenvalue k).symm)
  exact (TauCeti.PDE.isDirichletEigenvalue_iff _).2 ⟨u (), hlin.ne_zero (), heq ()⟩

/-- Multiplicity `≥ 2` on the unit square: whenever `k₁ ≠ k₂`, there are `2` orthonormal weak
Dirichlet eigenfunctions with eigenvalue `π² ((k₁ + 1)² + (k₂ + 1)²)`. -/
theorem exists_two_orthonormal_dirichletEigenfunctions_unitSquare {k₁ k₂ : ℕ} (hne : k₁ ≠ k₂) :
    ∃ u : Fin 2 → TauCeti.W1p0 volume unitSquareOpens 2,
      LinearIndependent ℝ u ∧
      Orthonormal ℝ
        (fun i ↦ TauCeti.W1p.value (u i : TauCeti.W1p volume unitSquareOpens 2)) ∧
      ∀ i : Fin 2, ∀ v : TauCeti.W1p0 volume unitSquareOpens 2,
        TauCeti.PDE.energyFormH1 (fun _ ↦ 1) 0 0
            (u i : TauCeti.W1p volume unitSquareOpens 2)
            (v : TauCeti.W1p volume unitSquareOpens 2) =
          squareContEig ![k₁, k₂] ^ 2 *
            ⟪TauCeti.W1p.value (u i : TauCeti.W1p volume unitSquareOpens 2),
              TauCeti.W1p.value (v : TauCeti.W1p volume unitSquareOpens 2)⟫_ℝ := by
  let κ : Fin 2 → (Fin 2 → ℕ) := ![ ![k₁, k₂], ![k₂, k₁] ]
  have hκ : Function.Injective κ := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> try rfl
    · exact absurd (congrFun hij 0) hne
    · exact absurd (congrFun hij 0).symm hne
  refine exists_orthonormal_dirichletEigenfunctions_unitBox_general hκ (fun i ↦ ?_)
  rw [squareContEig_sq_eq_openBoxDirichletEigenvalue]
  fin_cases i <;> simp [κ, TauCeti.PDE.openBoxDirichletEigenvalue_def, Fin.sum_univ_two]
  ring

/-- Multiplicity `≥ 3` on the unit cube: whenever `k₁ ≠ k₂`, `(k₁, k₁, k₂)` and its cyclic
permutations produce `3` orthonormal weak Dirichlet eigenfunctions with the same eigenvalue. -/
theorem exists_three_orthonormal_dirichletEigenfunctions_unitBox {k₁ k₂ : ℕ} (hne : k₁ ≠ k₂) :
    ∃ u : Fin 3 → TauCeti.W1p0 volume unitBoxOpens 2,
      LinearIndependent ℝ u ∧
      Orthonormal ℝ
        (fun i ↦ TauCeti.W1p.value (u i : TauCeti.W1p volume unitBoxOpens 2)) ∧
      ∀ i : Fin 3, ∀ v : TauCeti.W1p0 volume unitBoxOpens 2,
        TauCeti.PDE.energyFormH1 (fun _ ↦ 1) 0 0
            (u i : TauCeti.W1p volume unitBoxOpens 2)
            (v : TauCeti.W1p volume unitBoxOpens 2) =
          boxContEig ![k₁, k₁, k₂] ^ 2 *
            ⟪TauCeti.W1p.value (u i : TauCeti.W1p volume unitBoxOpens 2),
              TauCeti.W1p.value (v : TauCeti.W1p volume unitBoxOpens 2)⟫_ℝ := by
  let κ : Fin 3 → (Fin 3 → ℕ) := ![ ![k₁, k₁, k₂], ![k₁, k₂, k₁], ![k₂, k₁, k₁] ]
  have hκ : Function.Injective κ := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> try rfl
    · exact absurd (congrFun hij 1) hne
    · exact absurd (congrFun hij 0) hne
    · exact absurd (congrFun hij 1).symm hne
    · exact absurd (congrFun hij 0) hne
    · exact absurd (congrFun hij 0).symm hne
    · exact absurd (congrFun hij 0).symm hne
  refine exists_orthonormal_dirichletEigenfunctions_unitBox_general hκ (fun i ↦ ?_)
  rw [boxContEig_sq_eq_openBoxDirichletEigenvalue]
  fin_cases i <;> simp [κ, TauCeti.PDE.openBoxDirichletEigenvalue_def, Fin.sum_univ_three] <;>
    ring

/-- Multiplicity `≥ 6` on the unit cube via `Equiv.Perm (Fin 3)`: whenever `k₁, k₂, k₃` are
pairwise distinct, all `6` coordinate permutations yield orthonormal weak Dirichlet eigenfunctions
with the same eigenvalue. -/
theorem exists_six_orthonormal_dirichletEigenfunctions_unitBox {k₁ k₂ k₃ : ℕ}
    (h12 : k₁ ≠ k₂) (h13 : k₁ ≠ k₃) (h23 : k₂ ≠ k₃) :
    ∃ u : Fin 6 → TauCeti.W1p0 volume unitBoxOpens 2,
      LinearIndependent ℝ u ∧
      Orthonormal ℝ
        (fun i ↦ TauCeti.W1p.value (u i : TauCeti.W1p volume unitBoxOpens 2)) ∧
      ∀ i : Fin 6, ∀ v : TauCeti.W1p0 volume unitBoxOpens 2,
        TauCeti.PDE.energyFormH1 (fun _ ↦ 1) 0 0
            (u i : TauCeti.W1p volume unitBoxOpens 2)
            (v : TauCeti.W1p volume unitBoxOpens 2) =
          boxContEig ![k₁, k₂, k₃] ^ 2 *
            ⟪TauCeti.W1p.value (u i : TauCeti.W1p volume unitBoxOpens 2),
              TauCeti.W1p.value (v : TauCeti.W1p volume unitBoxOpens 2)⟫_ℝ := by
  let f : Fin 3 → ℕ := ![k₁, k₂, k₃]
  have hf : Function.Injective f := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> simp_all [f]
  let e : Fin 6 ≃ Equiv.Perm (Fin 3) :=
    (Fintype.equivFinOfCardEq (by decide : Fintype.card (Equiv.Perm (Fin 3)) = 6)).symm
  have hκ : Function.Injective (fun i : Fin 6 ↦ f ∘ (e i)) := fun i j hij ↦
    e.injective (Equiv.ext fun a ↦ hf (congrFun hij a))
  refine exists_orthonormal_dirichletEigenfunctions_unitBox_general hκ (fun i ↦ ?_)
  rw [boxContEig_sq_eq_openBoxDirichletEigenvalue,
    TauCeti.PDE.openBoxDirichletEigenvalue_def, TauCeti.PDE.openBoxDirichletEigenvalue_def]
  exact Equiv.sum_comp (e i) fun a ↦ (((f a + 1 : ℕ) : ℝ) * Real.pi / (1 - 0)) ^ 2

end ContinuousBoxEigenmodes

/-! ### 3. Discrete 2D and 3D Second-Order Cartesian Dirichlet Laplacians -/

section DiscreteCartesianLaplacians

/-- Second-order finite-difference Dirichlet Laplacian on an `m × m` interior grid of `(0, 1)^2`
with grid spacing `h = 1 / (m + 1)`. -/
noncomputable def discreteSquareLaplacian (m : ℕ) :
    Matrix (Fin m × Fin m) (Fin m × Fin m) ℝ :=
  -(Matrix.kroneckerSum
      (Matrix.dirichletLaplacian1D m (1 / ((m : ℝ) + 1)))
      (Matrix.dirichletLaplacian1D m (1 / ((m : ℝ) + 1))))

/-- Second-order finite-difference Dirichlet Laplacian on an `m × m × m` interior grid of
`(0, 1)^3` with grid spacing `h = 1 / (m + 1)`. -/
noncomputable def discreteBoxLaplacian (m : ℕ) :
    Matrix ((Fin m × Fin m) × Fin m) ((Fin m × Fin m) × Fin m) ℝ :=
  -(Matrix.kroneckerSum3
      (Matrix.dirichletLaplacian1D m (1 / ((m : ℝ) + 1)))
      (Matrix.dirichletLaplacian1D m (1 / ((m : ℝ) + 1)))
      (Matrix.dirichletLaplacian1D m (1 / ((m : ℝ) + 1))))

/-- Exact discrete frequency `λ_{h, k}` of `discreteSquareLaplacian m`. -/
noncomputable def discreteSquareEig (m : ℕ) (k : Fin m × Fin m) : ℝ :=
  Real.sqrt
    (((m : ℝ) + 1) ^ 2 * (Matrix.poissonTridiagEig m k.1 + Matrix.poissonTridiagEig m k.2))

/-- Exact discrete frequency `λ_{h, k}` of `discreteBoxLaplacian m`. -/
noncomputable def discreteBoxEig (m : ℕ) (k : (Fin m × Fin m) × Fin m) : ℝ :=
  Real.sqrt (((m : ℝ) + 1) ^ 2 *
    (Matrix.poissonTridiagEig m k.1.1 + Matrix.poissonTridiagEig m k.1.2 +
      Matrix.poissonTridiagEig m k.2))

/-- Orthonormal 2D discrete sine eigenvector of `discreteSquareLaplacian m` built from columns of
`Matrix.dstOneMatrix m`. -/
noncomputable def discreteSquareMode (m : ℕ) (k : Fin m × Fin m) : Fin m × Fin m → ℝ :=
  fun ij ↦ Matrix.dstOneMatrix m ij.1 k.1 * Matrix.dstOneMatrix m ij.2 k.2

/-- Orthonormal 3D discrete sine eigenvector of `discreteBoxLaplacian m` built from columns of
`Matrix.dstOneMatrix m`. -/
noncomputable def discreteBoxMode (m : ℕ) (k : (Fin m × Fin m) × Fin m) :
    (Fin m × Fin m) × Fin m → ℝ :=
  fun ijk ↦
    Matrix.dstOneMatrix m ijk.1.1 k.1.1 * Matrix.dstOneMatrix m ijk.1.2 k.1.2 *
      Matrix.dstOneMatrix m ijk.2 k.2

/-- Definitional unfolding of `discreteSquareLaplacian`. -/
theorem discreteSquareLaplacian_def (m : ℕ) :
    discreteSquareLaplacian m =
      -(Matrix.kroneckerSum
          (Matrix.dirichletLaplacian1D m (1 / ((m : ℝ) + 1)))
          (Matrix.dirichletLaplacian1D m (1 / ((m : ℝ) + 1)))) := rfl

/-- Definitional unfolding of `discreteBoxLaplacian`. -/
theorem discreteBoxLaplacian_def (m : ℕ) :
    discreteBoxLaplacian m =
      -(Matrix.kroneckerSum3
          (Matrix.dirichletLaplacian1D m (1 / ((m : ℝ) + 1)))
          (Matrix.dirichletLaplacian1D m (1 / ((m : ℝ) + 1)))
          (Matrix.dirichletLaplacian1D m (1 / ((m : ℝ) + 1)))) := rfl

/-- Definitional unfolding of `discreteSquareEig`. -/
theorem discreteSquareEig_def (m : ℕ) (k : Fin m × Fin m) :
    discreteSquareEig m k =
      Real.sqrt (((m : ℝ) + 1) ^ 2 *
        (Matrix.poissonTridiagEig m k.1 + Matrix.poissonTridiagEig m k.2)) := rfl

/-- Definitional unfolding of `discreteBoxEig`. -/
theorem discreteBoxEig_def (m : ℕ) (k : (Fin m × Fin m) × Fin m) :
    discreteBoxEig m k =
      Real.sqrt (((m : ℝ) + 1) ^ 2 *
        (Matrix.poissonTridiagEig m k.1.1 + Matrix.poissonTridiagEig m k.1.2 +
          Matrix.poissonTridiagEig m k.2)) := rfl

/-- Definitional unfolding of `discreteSquareMode`. -/
theorem discreteSquareMode_def (m : ℕ) (k : Fin m × Fin m) (ij : Fin m × Fin m) :
    discreteSquareMode m k ij =
      Matrix.dstOneMatrix m ij.1 k.1 * Matrix.dstOneMatrix m ij.2 k.2 := rfl

/-- Definitional unfolding of `discreteBoxMode`. -/
theorem discreteBoxMode_def (m : ℕ) (k : (Fin m × Fin m) × Fin m)
    (ijk : (Fin m × Fin m) × Fin m) :
    discreteBoxMode m k ijk =
      Matrix.dstOneMatrix m ijk.1.1 k.1.1 * Matrix.dstOneMatrix m ijk.1.2 k.1.2 *
        Matrix.dstOneMatrix m ijk.2 k.2 := rfl

/-- Positivity of `discreteSquareEig`. -/
theorem discreteSquareEig_pos (m : ℕ) (k : Fin m × Fin m) : 0 < discreteSquareEig m k :=
  Real.sqrt_pos.mpr (mul_pos (by positivity)
    (add_pos (Matrix.poissonTridiagEig_pos m k.1) (Matrix.poissonTridiagEig_pos m k.2)))

/-- Positivity of `discreteBoxEig`. -/
theorem discreteBoxEig_pos (m : ℕ) (k : (Fin m × Fin m) × Fin m) : 0 < discreteBoxEig m k :=
  Real.sqrt_pos.mpr (mul_pos (by positivity)
    (add_pos
      (add_pos (Matrix.poissonTridiagEig_pos m k.1.1) (Matrix.poissonTridiagEig_pos m k.1.2))
      (Matrix.poissonTridiagEig_pos m k.2)))

/-- Squared formula for `discreteSquareEig`. -/
theorem discreteSquareEig_sq (m : ℕ) (k : Fin m × Fin m) :
    discreteSquareEig m k ^ 2 =
      ((m : ℝ) + 1) ^ 2 * (Matrix.poissonTridiagEig m k.1 + Matrix.poissonTridiagEig m k.2) :=
  Real.sq_sqrt (mul_nonneg (sq_nonneg _)
    (add_nonneg (Matrix.poissonTridiagEig_pos m k.1).le (Matrix.poissonTridiagEig_pos m k.2).le))

/-- Squared formula for `discreteBoxEig`. -/
theorem discreteBoxEig_sq (m : ℕ) (k : (Fin m × Fin m) × Fin m) :
    discreteBoxEig m k ^ 2 =
      ((m : ℝ) + 1) ^ 2 *
        (Matrix.poissonTridiagEig m k.1.1 + Matrix.poissonTridiagEig m k.1.2 +
          Matrix.poissonTridiagEig m k.2) :=
  Real.sq_sqrt (mul_nonneg (sq_nonneg _)
    (add_nonneg (add_nonneg (Matrix.poissonTridiagEig_pos m k.1.1).le
      (Matrix.poissonTridiagEig_pos m k.1.2).le) (Matrix.poissonTridiagEig_pos m k.2).le))

private lemma dotProduct_dstOneMatrix_col (m : ℕ) (k l : Fin m) :
    dotProduct (fun i ↦ Matrix.dstOneMatrix m i k) (fun i ↦ Matrix.dstOneMatrix m i l) =
      if k = l then 1 else 0 := by
  have hmul := congrFun (congrFun (Matrix.dstOneMatrix_mul_self m) k) l
  rw [Matrix.mul_apply, Matrix.one_apply] at hmul
  rw [← hmul]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [(Matrix.isSymm_dstOneMatrix m).apply i k]

private lemma dirichletLaplacian1D_mulVec_dstOne_col (m : ℕ) (k : Fin m) :
    Matrix.dirichletLaplacian1D m (1 / ((m : ℝ) + 1)) *ᵥ (fun i ↦ Matrix.dstOneMatrix m i k) =
      (((m : ℝ) + 1) ^ 2 * Matrix.poissonTridiagEig m k) •
        (fun i ↦ Matrix.dstOneMatrix m i k) := by
  have h1 : (1 : ℝ) / (1 / ((m : ℝ) + 1)) ^ 2 = ((m : ℝ) + 1) ^ 2 := by field_simp
  have hcol : (fun i ↦ Matrix.dstOneMatrix m i k) =
      Real.sqrt (2 / ((m : ℝ) + 1)) • Matrix.discreteSineMode m k := by
    ext i; simp [Matrix.dstOneMatrix_apply]
  rw [Matrix.dirichletLaplacian1D_def, h1, Matrix.smul_mulVec, hcol, Matrix.mulVec_smul,
    Matrix.mulVec_poissonTridiag_discreteSineMode, ← Matrix.poissonTridiagEig_def,
    smul_smul, smul_smul, smul_smul]
  congr 1; ring

/-- Orthonormality of the 2D discrete sine eigenmodes `discreteSquareMode m`. -/
theorem dotProduct_discreteSquareMode (m : ℕ) (k l : Fin m × Fin m) :
    dotProduct (discreteSquareMode m k) (discreteSquareMode m l) = if k = l then 1 else 0 := by
  simp only [dotProduct, discreteSquareMode_def, Fintype.sum_prod_type]
  calc
    ∑ i : Fin m, ∑ j : Fin m,
        Matrix.dstOneMatrix m i k.1 * Matrix.dstOneMatrix m j k.2 *
          (Matrix.dstOneMatrix m i l.1 * Matrix.dstOneMatrix m j l.2)
      = (∑ i : Fin m, Matrix.dstOneMatrix m i k.1 * Matrix.dstOneMatrix m i l.1) *
          (∑ j : Fin m, Matrix.dstOneMatrix m j k.2 * Matrix.dstOneMatrix m j l.2) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ ↦ by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    _ = (if k.1 = l.1 then 1 else 0) * (if k.2 = l.2 then 1 else 0) := by
        rw [← dotProduct, dotProduct_dstOneMatrix_col, ← dotProduct, dotProduct_dstOneMatrix_col]
    _ = if k = l then 1 else 0 := by
        rcases k with ⟨k1, k2⟩; rcases l with ⟨l1, l2⟩
        by_cases h1 : k1 = l1 <;> by_cases h2 : k2 = l2 <;> simp [h1, h2]

/-- Every 2D discrete sine eigenmode `discreteSquareMode m k` is nonzero. -/
theorem discreteSquareMode_ne_zero (m : ℕ) (k : Fin m × Fin m) :
    discreteSquareMode m k ≠ 0 := by
  intro h0
  have h := dotProduct_discreteSquareMode m k k
  rw [h0, zero_dotProduct] at h
  simp at h

/-- Orthonormality of the 3D discrete sine eigenmodes `discreteBoxMode m`. -/
theorem dotProduct_discreteBoxMode (m : ℕ) (k l : (Fin m × Fin m) × Fin m) :
    dotProduct (discreteBoxMode m k) (discreteBoxMode m l) = if k = l then 1 else 0 := by
  rw [dotProduct, Fintype.sum_prod_type]
  have h1 : ∀ ij : Fin m × Fin m,
      ∑ r : Fin m, discreteBoxMode m k (ij, r) * discreteBoxMode m l (ij, r) =
        (discreteSquareMode m k.1 ij * discreteSquareMode m l.1 ij) *
          dotProduct (fun r ↦ Matrix.dstOneMatrix m r k.2)
            (fun r ↦ Matrix.dstOneMatrix m r l.2) := fun ij ↦ by
    rw [dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ ↦ by
      simp only [discreteBoxMode_def, discreteSquareMode_def]; ring
  simp_rw [h1, ← Finset.sum_mul]
  change dotProduct (discreteSquareMode m k.1) (discreteSquareMode m l.1) * _ = _
  rw [dotProduct_discreteSquareMode, dotProduct_dstOneMatrix_col]
  rcases k with ⟨k1, k2⟩; rcases l with ⟨l1, l2⟩
  by_cases h1 : k1 = l1 <;> by_cases h2 : k2 = l2 <;> simp [h1, h2]

/-- Every 3D discrete sine eigenmode `discreteBoxMode m k` is nonzero. -/
theorem discreteBoxMode_ne_zero (m : ℕ) (k : (Fin m × Fin m) × Fin m) :
    discreteBoxMode m k ≠ 0 := by
  intro h0
  have h := dotProduct_discreteBoxMode m k k
  rw [h0, zero_dotProduct] at h
  simp at h

/-- Exact eigenvector equation for `discreteSquareLaplacian m`. -/
theorem discreteSquareLaplacian_mulVec_mode (m : ℕ) (k : Fin m × Fin m) :
    discreteSquareLaplacian m *ᵥ discreteSquareMode m k =
      -(discreteSquareEig m k ^ 2) • discreteSquareMode m k := by
  have hmode : discreteSquareMode m k =
      fun ij ↦ Matrix.dstOneMatrix m ij.1 k.1 * Matrix.dstOneMatrix m ij.2 k.2 := rfl
  have h := Matrix.kroneckerSum_mulVec_mul_of_mulVec_eq_smul
    (dirichletLaplacian1D_mulVec_dstOne_col m k.1)
    (dirichletLaplacian1D_mulVec_dstOne_col m k.2)
  rw [discreteSquareLaplacian_def, neg_mulVec, discreteSquareEig_sq, hmode, h, ← neg_smul]
  congr 1; ring

/-- Exact zero residual of `(discreteSquareEig m k, discreteSquareMode m k)`. -/
theorem eigenpairRelRes_discreteSquareLaplacian_mode (m : ℕ) (k : Fin m × Fin m) :
    eigenpairRelRes (discreteSquareLaplacian m) (discreteSquareEig m k)
      (discreteSquareMode m k) = 0 :=
  (eigenpairRelRes_eq_zero_iff _ (discreteSquareEig_pos m k).ne' _).mpr
    (discreteSquareLaplacian_mulVec_mode m k)

/-- Exact eigenvector equation for `discreteBoxLaplacian m`. -/
theorem discreteBoxLaplacian_mulVec_mode (m : ℕ) (k : (Fin m × Fin m) × Fin m) :
    discreteBoxLaplacian m *ᵥ discreteBoxMode m k =
      -(discreteBoxEig m k ^ 2) • discreteBoxMode m k := by
  have hmode : discreteBoxMode m k = fun ijk ↦
      (Matrix.dstOneMatrix m ijk.1.1 k.1.1 * Matrix.dstOneMatrix m ijk.1.2 k.1.2) *
        Matrix.dstOneMatrix m ijk.2 k.2 := rfl
  have h12 := Matrix.kroneckerSum_mulVec_mul_of_mulVec_eq_smul
    (dirichletLaplacian1D_mulVec_dstOne_col m k.1.1)
    (dirichletLaplacian1D_mulVec_dstOne_col m k.1.2)
  have h123 := Matrix.kroneckerSum_mulVec_mul_of_mulVec_eq_smul h12
    (dirichletLaplacian1D_mulVec_dstOne_col m k.2)
  rw [discreteBoxLaplacian_def, Matrix.kroneckerSum3_def, neg_mulVec, discreteBoxEig_sq, hmode,
    h123, ← neg_smul]
  congr 1; ring

/-- Exact zero residual of `(discreteBoxEig m k, discreteBoxMode m k)`. -/
theorem eigenpairRelRes_discreteBoxLaplacian_mode (m : ℕ) (k : (Fin m × Fin m) × Fin m) :
    eigenpairRelRes (discreteBoxLaplacian m) (discreteBoxEig m k)
      (discreteBoxMode m k) = 0 :=
  (eigenpairRelRes_eq_zero_iff _ (discreteBoxEig_pos m k).ne' _).mpr
    (discreteBoxLaplacian_mulVec_mode m k)

private lemma posDef_kroneckerSum {m n : Type*} [DecidableEq m] [DecidableEq n]
    {A : Matrix m m ℝ} {B : Matrix n n ℝ} (hA : A.PosDef) (hB : B.PosDef) :
    (Matrix.kroneckerSum A B).PosDef := by
  rw [Matrix.kroneckerSum_def]
  have hA1 : (A ⊗ₖ (1 : Matrix n n ℝ)).PosDef := by
    rw [← Matrix.submatrix_swap_kronecker]
    exact (Matrix.PosDef.one_kronecker (m := n) hA).submatrix Prod.swap_injective
  exact hA1.add (Matrix.PosDef.one_kronecker (m := m) hB)

/-- Positive definiteness of `-discreteSquareLaplacian m`. -/
theorem posDef_neg_discreteSquareLaplacian (m : ℕ) :
    (-discreteSquareLaplacian m).PosDef := by
  rw [discreteSquareLaplacian_def, neg_neg]
  have hh : (1 / ((m : ℝ) + 1)) ≠ 0 := by positivity
  exact posDef_kroneckerSum
    (Matrix.posDef_dirichletLaplacian1D m hh) (Matrix.posDef_dirichletLaplacian1D m hh)

/-- Positive definiteness of `-discreteBoxLaplacian m`. -/
theorem posDef_neg_discreteBoxLaplacian (m : ℕ) :
    (-discreteBoxLaplacian m).PosDef := by
  rw [discreteBoxLaplacian_def, neg_neg, Matrix.kroneckerSum3_def]
  have hh : (1 / ((m : ℝ) + 1)) ≠ 0 := by positivity
  have h1 := Matrix.posDef_dirichletLaplacian1D m hh
  exact posDef_kroneckerSum (posDef_kroneckerSum h1 h1) h1

/-- Unconditional positive definiteness of `implicitStepMatrix` on the 2D unit square grid. -/
theorem posDef_implicitStepMatrix_discreteSquareLaplacian (m : ℕ) (dt : ℝ) :
    (implicitStepMatrix (discreteSquareLaplacian m) dt).PosDef :=
  posDef_implicitStepMatrix (posDef_neg_discreteSquareLaplacian m).posSemidef dt

/-- Unconditional positive definiteness of `implicitStepMatrix` on the 3D unit cube grid. -/
theorem posDef_implicitStepMatrix_discreteBoxLaplacian (m : ℕ) (dt : ℝ) :
    (implicitStepMatrix (discreteBoxLaplacian m) dt).PosDef :=
  posDef_implicitStepMatrix (posDef_neg_discreteBoxLaplacian m).posSemidef dt

/-- Exact spectral action of `implicitEigenWaveMatrix` on the 2D unit square grid. -/
theorem implicitEigenWaveMatrix_discreteSquareLaplacian_mode (m : ℕ) (k : Fin m × Fin m)
    (ω : ℝ) (N_p N_t : ℕ) :
    implicitEigenWaveMatrix (discreteSquareLaplacian m) ω N_p N_t *ᵥ discreteSquareMode m k =
      correctedDiscreteWaveHoltzBeta ω N_p N_t (discreteSquareEig m k) •
        discreteSquareMode m k :=
  implicitEigenWaveMatrix_mulVec_eigenvector
    (posDef_implicitStepMatrix_discreteSquareLaplacian m _).isUnit
    (discreteSquareLaplacian_mulVec_mode m k)

/-- Exact spectral action of `implicitEigenWaveMatrix` on the 3D unit cube grid. -/
theorem implicitEigenWaveMatrix_discreteBoxLaplacian_mode (m : ℕ) (k : (Fin m × Fin m) × Fin m)
    (ω : ℝ) (N_p N_t : ℕ) :
    implicitEigenWaveMatrix (discreteBoxLaplacian m) ω N_p N_t *ᵥ discreteBoxMode m k =
      correctedDiscreteWaveHoltzBeta ω N_p N_t (discreteBoxEig m k) •
        discreteBoxMode m k :=
  implicitEigenWaveMatrix_mulVec_eigenvector
    (posDef_implicitStepMatrix_discreteBoxLaplacian m _).isUnit
    (discreteBoxLaplacian_mulVec_mode m k)

private lemma oneD_discrete_eig_sq_error {n m : ℕ} (hnm : n < m) :
    let d : ℝ := ((m : ℝ) + 1) ^ 2 * Matrix.poissonTridiagEig m ⟨n, hnm⟩
    let c : ℝ := (((n + 1 : ℕ) : ℝ) * Real.pi) ^ 2
    0 ≤ c - d ∧ c - d ≤ ((((n + 1 : ℕ) : ℝ) * Real.pi) ^ 4 / 12) * (1 / ((m : ℝ) + 1)) ^ 2 := by
  intro d c
  set θ : ℝ := ((n + 1 : ℕ) : ℝ) * Real.pi / (2 * ((m : ℝ) + 1))
  have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hθ_pos : 0 < θ := by positivity
  have hθ_lt : θ < Real.pi / 2 := by
    simp only [θ]
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have hlt : ((n + 1 : ℕ) : ℝ) < (m : ℝ) + 1 := by exact_mod_cast Nat.succ_lt_succ hnm
    nlinarith [Real.pi_pos]
  have hsin_pos : 0 < Real.sin θ :=
    Real.sin_pos_of_pos_of_lt_pi hθ_pos (by linarith [Real.pi_pos])
  have hsin_le : Real.sin θ ≤ θ := Real.sin_le hθ_pos.le
  have hsin_ge : θ - θ ^ 3 / 6 ≤ Real.sin θ := Real.sin_ge_sub_cube hθ_pos.le
  have hdiff_le : θ ^ 2 - Real.sin θ ^ 2 ≤ θ ^ 4 / 3 := by
    nlinarith [mul_le_mul (show θ - Real.sin θ ≤ θ ^ 3 / 6 by linarith)
      (show θ + Real.sin θ ≤ 2 * θ by linarith) (by linarith) (by positivity)]
  have hc_eq : c = 4 * ((m : ℝ) + 1) ^ 2 * θ ^ 2 := by simp only [c, θ]; field_simp; ring
  have hd_eq : d = 4 * ((m : ℝ) + 1) ^ 2 * Real.sin θ ^ 2 := by
    simp only [d, Matrix.poissonTridiagEig_def, θ, Nat.cast_add, Nat.cast_one]; ring
  have hrhs_eq :
      ((((n + 1 : ℕ) : ℝ) * Real.pi) ^ 4 / 12) * (1 / ((m : ℝ) + 1)) ^ 2 =
        4 * ((m : ℝ) + 1) ^ 2 * (θ ^ 4 / 3) := by simp only [θ]; field_simp; ring
  rw [hc_eq, hd_eq, hrhs_eq, ← mul_sub]
  exact ⟨mul_nonneg (by positivity) (by nlinarith),
    mul_le_mul_of_nonneg_left hdiff_le (by positivity)⟩

private lemma abs_sub_le_abs_sq_sub_div {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    |a - b| ≤ |a ^ 2 - b ^ 2| / b := by
  rw [le_div_iff₀ hb, show a ^ 2 - b ^ 2 = (a - b) * (a + b) by ring, abs_mul,
    abs_of_pos (add_pos ha hb)]
  nlinarith [abs_nonneg (a - b)]

/-- Second-order `O(h²)` squared-eigenvalue error bound on the unit square with `h = 1 / (m + 1)`.
-/
theorem discreteSquareEig_sq_error_bound (k : Fin 2 → ℕ) {m : ℕ}
    (h0 : k 0 < m) (h1 : k 1 < m) :
    |discreteSquareEig m (⟨k 0, h0⟩, ⟨k 1, h1⟩) ^ 2 - squareContEig k ^ 2| ≤
      (((((k 0 + 1 : ℕ) : ℝ) * Real.pi) ^ 4 + (((k 1 + 1 : ℕ) : ℝ) * Real.pi) ^ 4) / 12) *
        (1 / ((m : ℝ) + 1)) ^ 2 := by
  obtain ⟨h0_lo, h0_hi⟩ := oneD_discrete_eig_sq_error h0
  obtain ⟨h1_lo, h1_hi⟩ := oneD_discrete_eig_sq_error h1
  have hsq_cont : squareContEig k ^ 2 =
      (((k 0 + 1 : ℕ) : ℝ) * Real.pi) ^ 2 + (((k 1 + 1 : ℕ) : ℝ) * Real.pi) ^ 2 := by
    rw [squareContEig_def, mul_pow, Real.sq_sqrt (by positivity)]; ring
  rw [discreteSquareEig_sq, hsq_cont, mul_add, abs_sub_comm, abs_of_nonneg (by linarith)]
  linarith

/-- Second-order `O(h²)` eigenvalue error bound on the unit square with `h = 1 / (m + 1)`. -/
theorem discreteSquareEig_error_bound (k : Fin 2 → ℕ) {m : ℕ}
    (h0 : k 0 < m) (h1 : k 1 < m) :
    |discreteSquareEig m (⟨k 0, h0⟩, ⟨k 1, h1⟩) - squareContEig k| ≤
      (((((k 0 + 1 : ℕ) : ℝ) * Real.pi) ^ 4 + (((k 1 + 1 : ℕ) : ℝ) * Real.pi) ^ 4) /
        (12 * squareContEig k)) * (1 / ((m : ℝ) + 1)) ^ 2 := by
  have hb := squareContEig_pos k
  have h := (abs_sub_le_abs_sq_sub_div (discreteSquareEig_pos m (⟨k 0, h0⟩, ⟨k 1, h1⟩)) hb).trans
    (div_le_div_of_nonneg_right (discreteSquareEig_sq_error_bound k h0 h1) hb.le)
  convert h using 1; field_simp

/-- Convergence `discreteSquareEig m k → squareContEig k` as the mesh is refined (`m → ∞`). -/
theorem tendsto_discreteSquareEig (k : Fin 2 → ℕ) :
    Filter.Tendsto
      (fun m : ℕ ↦
        if h : k 0 < m ∧ k 1 < m then discreteSquareEig m (⟨k 0, h.1⟩, ⟨k 1, h.2⟩) else 0)
      Filter.atTop (𝓝 (squareContEig k)) := by
  set C : ℝ :=
    ((((k 0 + 1 : ℕ) : ℝ) * Real.pi) ^ 4 + (((k 1 + 1 : ℕ) : ℝ) * Real.pi) ^ 4) /
      (12 * squareContEig k)
  have hbound : Filter.Tendsto (fun m : ℕ ↦ C * (1 / ((m : ℝ) + 1)) ^ 2) Filter.atTop (𝓝 0) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat.pow 2).const_mul C
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hbound
  filter_upwards [Filter.eventually_ge_atTop (max (k 0) (k 1) + 1)] with m hm
  have h0 : k 0 < m := lt_of_le_of_lt (le_max_left _ _) (Nat.lt_of_succ_le hm)
  have h1 : k 1 < m := lt_of_le_of_lt (le_max_right _ _) (Nat.lt_of_succ_le hm)
  split_ifs with h
  · rw [Real.norm_eq_abs]; exact discreteSquareEig_error_bound k h.1 h.2
  · exact absurd ⟨h0, h1⟩ h

/-- Second-order `O(h²)` squared-eigenvalue error bound on the unit cube with `h = 1 / (m + 1)`.
-/
theorem discreteBoxEig_sq_error_bound (k : Fin 3 → ℕ) {m : ℕ}
    (h0 : k 0 < m) (h1 : k 1 < m) (h2 : k 2 < m) :
    |discreteBoxEig m ((⟨k 0, h0⟩, ⟨k 1, h1⟩), ⟨k 2, h2⟩) ^ 2 - boxContEig k ^ 2| ≤
      (((((k 0 + 1 : ℕ) : ℝ) * Real.pi) ^ 4 + (((k 1 + 1 : ℕ) : ℝ) * Real.pi) ^ 4 +
        (((k 2 + 1 : ℕ) : ℝ) * Real.pi) ^ 4) / 12) * (1 / ((m : ℝ) + 1)) ^ 2 := by
  obtain ⟨h0_lo, h0_hi⟩ := oneD_discrete_eig_sq_error h0
  obtain ⟨h1_lo, h1_hi⟩ := oneD_discrete_eig_sq_error h1
  obtain ⟨h2_lo, h2_hi⟩ := oneD_discrete_eig_sq_error h2
  have hsq_cont : boxContEig k ^ 2 =
      (((k 0 + 1 : ℕ) : ℝ) * Real.pi) ^ 2 + (((k 1 + 1 : ℕ) : ℝ) * Real.pi) ^ 2 +
        (((k 2 + 1 : ℕ) : ℝ) * Real.pi) ^ 2 := by
    rw [boxContEig_def, mul_pow, Real.sq_sqrt (by positivity)]; ring
  rw [discreteBoxEig_sq, hsq_cont, mul_add, mul_add, abs_sub_comm, abs_of_nonneg (by linarith)]
  linarith

/-- Convergence `discreteBoxEig m k → boxContEig k` as the mesh is refined (`m → ∞`). -/
theorem tendsto_discreteBoxEig (k : Fin 3 → ℕ) :
    Filter.Tendsto
      (fun m : ℕ ↦
        if h : k 0 < m ∧ k 1 < m ∧ k 2 < m then
          discreteBoxEig m ((⟨k 0, h.1⟩, ⟨k 1, h.2.1⟩), ⟨k 2, h.2.2⟩)
        else 0)
      Filter.atTop (𝓝 (boxContEig k)) := by
  set C : ℝ :=
    ((((k 0 + 1 : ℕ) : ℝ) * Real.pi) ^ 4 + (((k 1 + 1 : ℕ) : ℝ) * Real.pi) ^ 4 +
      (((k 2 + 1 : ℕ) : ℝ) * Real.pi) ^ 4) / (12 * boxContEig k)
  have hbound : Filter.Tendsto (fun m : ℕ ↦ C * (1 / ((m : ℝ) + 1)) ^ 2) Filter.atTop (𝓝 0) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat.pow 2).const_mul C
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hbound
  filter_upwards [Filter.eventually_ge_atTop (max (max (k 0) (k 1)) (k 2) + 1)] with m hm
  have h0 : k 0 < m := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _))
    (Nat.lt_of_succ_le hm)
  have h1 : k 1 < m := lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _))
    (Nat.lt_of_succ_le hm)
  have h2 : k 2 < m := lt_of_le_of_lt (le_max_right _ _) (Nat.lt_of_succ_le hm)
  split_ifs with h
  · rw [Real.norm_eq_abs]
    have hb := boxContEig_pos k
    have hle := (abs_sub_le_abs_sq_sub_div
      (discreteBoxEig_pos m ((⟨k 0, h.1⟩, ⟨k 1, h.2.1⟩), ⟨k 2, h.2.2⟩)) hb).trans
      (div_le_div_of_nonneg_right (discreteBoxEig_sq_error_bound k h.1 h.2.1 h.2.2) hb.le)
    refine hle.trans_eq ?_; dsimp only [C]; field_simp
  · exact absurd ⟨h0, h1, h2⟩ h

end DiscreteCartesianLaplacians

/-! ### 4. Circular Disk of Radius `a > 0` -/

section CircularDiskEigenmodes

/-- The open circular disk `B_a(0) ⊂ ℝ²` of radius `a`. -/
noncomputable def diskOpens (a : ℝ) : Opens (EuclideanSpace ℝ (Fin 2)) :=
  Real.openBallOpens 2 a

/-- Definitional unfolding of `diskOpens`. -/
theorem diskOpens_def (a : ℝ) : diskOpens a = Real.openBallOpens 2 a := rfl

/-- For radius `a = 1`, `diskOpens 1` coincides with `TauCeti.PDE.openUnitDisk`. -/
theorem diskOpens_one_eq_openUnitDisk : diskOpens 1 = TauCeti.PDE.openUnitDisk := rfl

/-- Exact continuous Dirichlet frequency `λ_{m_θ, m_r} = q_{m_θ, m_r} / a` on the disk of radius
`a`. -/
noncomputable def diskEigenvalue (a : ℝ) (mTheta mR : ℕ) : ℝ :=
  Real.besselJNatZero mTheta mR / a

/-- Definitional unfolding of `diskEigenvalue`. -/
theorem diskEigenvalue_def (a : ℝ) (mTheta mR : ℕ) :
    diskEigenvalue a mTheta mR = Real.besselJNatZero mTheta mR / a := rfl

/-- Positivity of `diskEigenvalue a mTheta mR` for `0 < a` and `1 ≤ mR`. -/
theorem diskEigenvalue_pos {a : ℝ} (ha : 0 < a) (mTheta : ℕ) {mR : ℕ} (hmR : 1 ≤ mR) :
    0 < diskEigenvalue a mTheta mR :=
  div_pos (Real.besselJNatZero_pos mTheta hmR) ha

/-- Cosine Dirichlet eigenmode `J_{m_θ}(λ_{m_θ, m_r} r) cos(m_θ θ)` on the disk of radius `a`. -/
noncomputable def diskCosMode (a : ℝ) (mTheta mR : ℕ) (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.unitDiskBesselCosMode mTheta (diskEigenvalue a mTheta mR) p

/-- Sine Dirichlet eigenmode `J_{m_θ}(λ_{m_θ, m_r} r) sin(m_θ θ)` on the disk of radius `a`. -/
noncomputable def diskSinMode (a : ℝ) (mTheta mR : ℕ) (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.unitDiskBesselSinMode mTheta (diskEigenvalue a mTheta mR) p

/-- Definitional unfolding of `diskCosMode`. -/
theorem diskCosMode_def (a : ℝ) (mTheta mR : ℕ) (p : EuclideanSpace ℝ (Fin 2)) :
    diskCosMode a mTheta mR p =
      Real.unitDiskBesselCosMode mTheta (diskEigenvalue a mTheta mR) p := rfl

/-- Definitional unfolding of `diskSinMode`. -/
theorem diskSinMode_def (a : ℝ) (mTheta mR : ℕ) (p : EuclideanSpace ℝ (Fin 2)) :
    diskSinMode a mTheta mR p =
      Real.unitDiskBesselSinMode mTheta (diskEigenvalue a mTheta mR) p := rfl

/-- Polar formula for the radially symmetric (`m_θ = 0`) disk eigenmode: `J_0(λ_{0, m_r} r)`. -/
theorem diskCosMode_zero_polar (a : ℝ) (mR : ℕ) (r θ : ℝ) :
    diskCosMode a 0 mR (WithLp.toLp 2 ![r * Real.cos θ, r * Real.sin θ]) =
      Real.besselJ 0 (diskEigenvalue a 0 mR * r) := by
  rw [diskCosMode_def, Real.unitDiskBesselCosMode_polar]; simp

/-- Polar formula for the cosine disk eigenmode: `J_{m_θ}(λ_{m_θ, m_r} r) cos(m_θ θ)`. -/
theorem diskCosMode_polar (a : ℝ) (mTheta mR : ℕ) (r θ : ℝ) :
    diskCosMode a mTheta mR (WithLp.toLp 2 ![r * Real.cos θ, r * Real.sin θ]) =
      Real.besselJ (mTheta : ℝ) (diskEigenvalue a mTheta mR * r) * Real.cos ((mTheta : ℝ) * θ) :=
  Real.unitDiskBesselCosMode_polar mTheta (diskEigenvalue a mTheta mR) r θ

/-- Polar formula for the sine disk eigenmode: `J_{m_θ}(λ_{m_θ, m_r} r) sin(m_θ θ)`. -/
theorem diskSinMode_polar (a : ℝ) (mTheta mR : ℕ) (r θ : ℝ) :
    diskSinMode a mTheta mR (WithLp.toLp 2 ![r * Real.cos θ, r * Real.sin θ]) =
      Real.besselJ (mTheta : ℝ) (diskEigenvalue a mTheta mR * r) * Real.sin ((mTheta : ℝ) * θ) :=
  Real.unitDiskBesselSinMode_polar mTheta (diskEigenvalue a mTheta mR) r θ

private lemma diskCosMode_eq_unitDisk_smul (a : ℝ) (mTheta mR : ℕ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    diskCosMode a mTheta mR p =
      Real.unitDiskBesselCosMode mTheta (Real.besselJNatZero mTheta mR) (a⁻¹ • p) := by
  rw [diskCosMode_def, Real.unitDiskBesselCosMode_def, Real.unitDiskBesselCosMode_def,
    diskEigenvalue_def]
  have hz : (⟨(a⁻¹ • p) 0, (a⁻¹ • p) 1⟩ : ℂ) = (a⁻¹ : ℂ) * (⟨p 0, p 1⟩ : ℂ) :=
    Complex.ext (by simp [PiLp.smul_apply]) (by simp [PiLp.smul_apply])
  have hre : ((⟨(a⁻¹ • p) 0, (a⁻¹ • p) 1⟩ : ℂ) ^ mTheta).re =
      a⁻¹ ^ mTheta * ((⟨p 0, p 1⟩ : ℂ) ^ mTheta).re := by
    rw [hz, mul_pow, ← Complex.ofReal_inv, ← Complex.ofReal_pow, Complex.re_ofReal_mul]
  have hrad : (Real.besselJNatZero mTheta mR / a) ^ 2 * (p 0 ^ 2 + p 1 ^ 2) =
      Real.besselJNatZero mTheta mR ^ 2 * ((a⁻¹ • p) 0 ^ 2 + (a⁻¹ • p) 1 ^ 2) := by
    simp only [PiLp.smul_apply, smul_eq_mul, div_eq_mul_inv]; ring
  rw [hre, hrad, show Real.besselJNatZero mTheta mR / a / 2 =
    Real.besselJNatZero mTheta mR / 2 * a⁻¹ by ring, mul_pow]
  ring

private lemma diskSinMode_eq_unitDisk_smul (a : ℝ) (mTheta mR : ℕ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    diskSinMode a mTheta mR p =
      Real.unitDiskBesselSinMode mTheta (Real.besselJNatZero mTheta mR) (a⁻¹ • p) := by
  rw [diskSinMode_def, Real.unitDiskBesselSinMode_def, Real.unitDiskBesselSinMode_def,
    diskEigenvalue_def]
  have hz : (⟨(a⁻¹ • p) 0, (a⁻¹ • p) 1⟩ : ℂ) = (a⁻¹ : ℂ) * (⟨p 0, p 1⟩ : ℂ) :=
    Complex.ext (by simp [PiLp.smul_apply]) (by simp [PiLp.smul_apply])
  have him : ((⟨(a⁻¹ • p) 0, (a⁻¹ • p) 1⟩ : ℂ) ^ mTheta).im =
      a⁻¹ ^ mTheta * ((⟨p 0, p 1⟩ : ℂ) ^ mTheta).im := by
    rw [hz, mul_pow, ← Complex.ofReal_inv, ← Complex.ofReal_pow, Complex.im_ofReal_mul]
  have hrad : (Real.besselJNatZero mTheta mR / a) ^ 2 * (p 0 ^ 2 + p 1 ^ 2) =
      Real.besselJNatZero mTheta mR ^ 2 * ((a⁻¹ • p) 0 ^ 2 + (a⁻¹ • p) 1 ^ 2) := by
    simp only [PiLp.smul_apply, smul_eq_mul, div_eq_mul_inv]; ring
  rw [him, hrad, show Real.besselJNatZero mTheta mR / a / 2 =
    Real.besselJNatZero mTheta mR / 2 * a⁻¹ by ring, mul_pow]
  ring

private lemma inv_smul_mem_frontier_unitBall {a : ℝ} (ha : 0 < a)
    {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ frontier (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) a)) :
    a⁻¹ • p ∈ frontier (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  have hcl : ‖p‖ ≤ a := by
    simpa [Metric.mem_closedBall, dist_zero_right] using
      Metric.closure_ball_subset_closedBall hp.1
  have hnot : a ≤ ‖p‖ := by
    have h := hp.2; rw [Metric.isOpen_ball.interior_eq, Metric.mem_ball, dist_zero_right] at h
    exact not_lt.mp h
  have hnorm1 : ‖a⁻¹ • p‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ha), le_antisymm hcl hnot,
      inv_mul_cancel₀ ha.ne']
  refine ⟨?_, ?_⟩
  · rw [closure_ball (0 : EuclideanSpace ℝ (Fin 2)) one_ne_zero, Metric.mem_closedBall,
      dist_zero_right, hnorm1]
  · rw [Metric.isOpen_ball.interior_eq, Metric.mem_ball, dist_zero_right, hnorm1]
    exact lt_irrefl 1

/-- Weak `H¹₀` Dirichlet eigenfunction realization of `diskCosMode a mTheta mR` on `diskOpens a`.
-/
theorem exists_w1p0_diskCosMode {a : ℝ} (ha : 0 < a) (mTheta : ℕ) {mR : ℕ} (hmR : 1 ≤ mR) :
    ∃ u : TauCeti.W1p0 volume (diskOpens a) 2,
      TauCeti.W1p.value (u : TauCeti.W1p volume (diskOpens a) 2)
          =ᵐ[volume.restrict (diskOpens a : Set (EuclideanSpace ℝ (Fin 2)))]
        diskCosMode a mTheta mR ∧
      ∀ v : TauCeti.W1p0 volume (diskOpens a) 2,
        TauCeti.PDE.energyFormH1 (fun _ ↦ 1) 0 0
            (u : TauCeti.W1p volume (diskOpens a) 2)
            (v : TauCeti.W1p volume (diskOpens a) 2) =
          diskEigenvalue a mTheta mR ^ 2 *
            ⟪TauCeti.W1p.value (u : TauCeti.W1p volume (diskOpens a) 2),
              TauCeti.W1p.value (v : TauCeti.W1p volume (diskOpens a) 2)⟫_ℝ := by
  have hsmooth := Real.contDiff_unitDiskBesselCosMode mTheta (diskEigenvalue a mTheta mR)
  refine TauCeti.PDE.exists_value_ae_eq_and_energyFormH1_eq_of_laplacian_eq (mu := volume)
    (Omega := diskOpens a) Metric.isBounded_ball (hsmooth.of_le (by norm_num)).contDiffOn
    hsmooth.continuous.continuousOn ?_ (fun p _ ↦
      Real.laplacian_unitDiskBesselCosMode mTheta (diskEigenvalue a mTheta mR) p)
  intro p hp
  rw [← diskCosMode_def, diskCosMode_eq_unitDisk_smul]
  exact Real.unitDiskBesselCosMode_frontier_eq_zero (Real.besselJ_besselJNatZero mTheta hmR)
    (inv_smul_mem_frontier_unitBall ha hp)

/-- Weak `H¹₀` Dirichlet eigenfunction realization of `diskSinMode a mTheta mR` on `diskOpens a`.
-/
theorem exists_w1p0_diskSinMode {a : ℝ} (ha : 0 < a) (mTheta : ℕ) {mR : ℕ} (hmR : 1 ≤ mR) :
    ∃ u : TauCeti.W1p0 volume (diskOpens a) 2,
      TauCeti.W1p.value (u : TauCeti.W1p volume (diskOpens a) 2)
          =ᵐ[volume.restrict (diskOpens a : Set (EuclideanSpace ℝ (Fin 2)))]
        diskSinMode a mTheta mR ∧
      ∀ v : TauCeti.W1p0 volume (diskOpens a) 2,
        TauCeti.PDE.energyFormH1 (fun _ ↦ 1) 0 0
            (u : TauCeti.W1p volume (diskOpens a) 2)
            (v : TauCeti.W1p volume (diskOpens a) 2) =
          diskEigenvalue a mTheta mR ^ 2 *
            ⟪TauCeti.W1p.value (u : TauCeti.W1p volume (diskOpens a) 2),
              TauCeti.W1p.value (v : TauCeti.W1p volume (diskOpens a) 2)⟫_ℝ := by
  have hsmooth := Real.contDiff_unitDiskBesselSinMode mTheta (diskEigenvalue a mTheta mR)
  refine TauCeti.PDE.exists_value_ae_eq_and_energyFormH1_eq_of_laplacian_eq (mu := volume)
    (Omega := diskOpens a) Metric.isBounded_ball (hsmooth.of_le (by norm_num)).contDiffOn
    hsmooth.continuous.continuousOn ?_ (fun p _ ↦
      Real.laplacian_unitDiskBesselSinMode mTheta (diskEigenvalue a mTheta mR) p)
  intro p hp
  rw [← diskSinMode_def, diskSinMode_eq_unitDisk_smul]
  exact Real.unitDiskBesselSinMode_frontier_eq_zero (Real.besselJ_besselJNatZero mTheta hmR)
    (inv_smul_mem_frontier_unitBall ha hp)

/-- Every squared disk frequency `(q_{m_θ, m_r} / a)^2` is a weak Dirichlet Laplacian eigenvalue
on `diskOpens a` (`0 < a`, `1 ≤ mR`). -/
theorem isDirichletEigenvalue_disk {a : ℝ} (ha : 0 < a) (mTheta : ℕ) {mR : ℕ} (hmR : 1 ≤ mR) :
    TauCeti.PDE.IsDirichletEigenvalue volume (diskOpens a) (fun _ ↦ 1) 0 0
      (diskEigenvalue a mTheta mR ^ 2) := by
  have h := Real.isDirichletEigenvalue_laplacian_openBall (d := 2) (by omega) mTheta hmR ha
  have hcast : ((mTheta : ℝ) + (((2 : ℕ) : ℝ) - 2) / 2) = (mTheta : ℝ) := by norm_num
  rw [hcast, Real.besselJOrderZero_natCast] at h
  exact h

private lemma setIntegral_diskCosMode_mul_sinMode (a : ℝ) (mTheta mR : ℕ) :
    ∫ p in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) a,
      diskCosMode a mTheta mR p * diskSinMode a mTheta mR p ∂volume = 0 := by
  let σ : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (Complex.orthonormalBasisOneI.repr.symm.trans Complex.conjLIE).trans
      Complex.orthonormalBasisOneI.repr
  have hσ_neg (p : EuclideanSpace ℝ (Fin 2)) :
      diskCosMode a mTheta mR (σ p) * diskSinMode a mTheta mR (σ p) =
        -(diskCosMode a mTheta mR p * diskSinMode a mTheta mR p) := by
    have hc : σ p 0 = p 0 ∧ σ p 1 = -p 1 := ⟨by simp [σ], by simp [σ]⟩
    have hm : (⟨σ p 0, σ p 1⟩ : ℂ) = starRingEnd ℂ (⟨p 0, p 1⟩ : ℂ) := by
      rw [hc.1, hc.2]; exact Complex.ext (by simp) (by simp)
    simp only [diskCosMode_def, diskSinMode_def, Real.unitDiskBesselCosMode_def,
      Real.unitDiskBesselSinMode_def]
    rw [hm, ← map_pow, Complex.conj_re, Complex.conj_im, hc.1, hc.2, neg_sq]; ring
  have hint := σ.measurePreserving.setIntegral_preimage_emb σ.toHomeomorph.measurableEmbedding
    (fun p ↦ diskCosMode a mTheta mR p * diskSinMode a mTheta mR p) (Metric.ball 0 a)
  rw [show σ ⁻¹' Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) a = Metric.ball 0 a by
    ext p; simp [Metric.mem_ball]] at hint
  simp_rw [hσ_neg, MeasureTheory.integral_neg] at hint; linarith

private lemma disk_ne_zero_of_value_ae_eq {a : ℝ} {w : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hw : Continuous w) (hne : ∃ p ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) a, w p ≠ 0)
    {u : TauCeti.W1p0 volume (diskOpens a) 2}
    (hu : TauCeti.W1p.value (u : TauCeti.W1p volume (diskOpens a) 2)
      =ᵐ[volume.restrict (diskOpens a : Set (EuclideanSpace ℝ (Fin 2)))] w) :
    TauCeti.W1p.value (u : TauCeti.W1p volume (diskOpens a) 2) ≠ 0 := by
  intro hval
  obtain ⟨p, hp, hp_ne⟩ := hne
  exact hp_ne (Measure.eqOn_open_of_ae_eq (μ := volume) (by
    filter_upwards [hu, Lp.coeFn_zero ℝ 2
      (volume.restrict (diskOpens a : Set (EuclideanSpace ℝ (Fin 2))))] with q h1 h2
    rw [← h1, hval, h2]; rfl) (diskOpens a).isOpen hw.continuousOn continuousOn_const hp)

private lemma linearIndependent_pair_of_inner_zero {V E : Type*}
    [AddCommGroup V] [Module ℝ V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : V →ₗ[ℝ] E) {u₀ u₁ : V} (hv₀ : f u₀ ≠ 0) (hv₁ : f u₁ ≠ 0)
    (horth : ⟪f u₀, f u₁⟫_ℝ = 0) :
    LinearIndependent ℝ ![u₀, u₁] := by
  rw [Fintype.linearIndependent_iff]; intro c hc
  have hval0 : c 0 • f u₀ + c 1 • f u₁ = 0 := by
    have hmap := congrArg f hc
    simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      map_add, map_smul, map_zero] at hmap
    exact hmap
  intro i; fin_cases i
  · have h := congrArg (fun x ↦ ⟪x, f u₀⟫_ℝ) hval0
    rw [inner_add_left, inner_smul_left, inner_smul_left, real_inner_comm (f u₀) (f u₁), horth,
      mul_zero, add_zero, inner_zero_left, conj_trivial] at h
    exact (mul_eq_zero.mp h).resolve_right (inner_self_ne_zero.mpr hv₀)
  · have h := congrArg (fun x ↦ ⟪x, f u₁⟫_ℝ) hval0
    rw [inner_add_left, inner_smul_left, inner_smul_left, horth,
      mul_zero, zero_add, inner_zero_left, conj_trivial] at h
    exact (mul_eq_zero.mp h).resolve_right (inner_self_ne_zero.mpr hv₁)

private lemma diskCosMode_exists_ne_zero {a : ℝ} (ha : 0 < a) (mTheta : ℕ)
    {mR : ℕ} (hmR : 1 ≤ mR) :
    ∃ p ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) a, diskCosMode a mTheta mR p ≠ 0 := by
  obtain ⟨q, hq, hq_ne⟩ := Real.exists_mem_ball_unitDiskBesselCosMode_ne_zero mTheta
    (Or.inl (Real.besselJNatZero_pos mTheta hmR).ne')
  refine ⟨a • q, ?_, ?_⟩
  · rw [Metric.mem_ball, dist_zero_right] at hq ⊢
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ha]; nlinarith
  · rw [diskCosMode_eq_unitDisk_smul, inv_smul_smul₀ ha.ne']; exact hq_ne

private lemma diskSinMode_exists_ne_zero {a : ℝ} (ha : 0 < a) {mTheta mR : ℕ}
    (hmTheta : 1 ≤ mTheta) (hmR : 1 ≤ mR) :
    ∃ p ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) a, diskSinMode a mTheta mR p ≠ 0 := by
  obtain ⟨q, hq, hq_ne⟩ := Real.exists_mem_ball_unitDiskBesselSinMode_ne_zero hmTheta
    (Real.besselJNatZero_pos mTheta hmR).ne'
  refine ⟨a • q, ?_, ?_⟩
  · rw [Metric.mem_ball, dist_zero_right] at hq ⊢
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ha]; nlinarith
  · rw [diskSinMode_eq_unitDisk_smul, inv_smul_smul₀ ha.ne']; exact hq_ne

private lemma disk_w1p0_value_inner_zero {a : ℝ} {mTheta mR : ℕ}
    {u₀ u₁ : TauCeti.W1p0 volume (diskOpens a) 2}
    (hu₀ : TauCeti.W1p.value (u₀ : TauCeti.W1p volume (diskOpens a) 2)
      =ᵐ[volume.restrict (diskOpens a : Set (EuclideanSpace ℝ (Fin 2)))]
      diskCosMode a mTheta mR)
    (hu₁ : TauCeti.W1p.value (u₁ : TauCeti.W1p volume (diskOpens a) 2)
      =ᵐ[volume.restrict (diskOpens a : Set (EuclideanSpace ℝ (Fin 2)))]
      diskSinMode a mTheta mR) :
    ⟪TauCeti.W1p.value (u₀ : TauCeti.W1p volume (diskOpens a) 2),
      TauCeti.W1p.value (u₁ : TauCeti.W1p volume (diskOpens a) 2)⟫_ℝ = 0 := by
  rw [TauCeti.W1p.inner_value_eq_setIntegral, integral_congr_ae (by
      filter_upwards [hu₀, hu₁] with p hp0 hp1; rw [hp0, hp1]),
    diskOpens_def, Real.coe_openBallOpens, setIntegral_diskCosMode_mul_sinMode]

private lemma linearIndependent_disk_w1p0_pair {a : ℝ}
    {u₀ u₁ : TauCeti.W1p0 volume (diskOpens a) 2}
    (hv₀ : TauCeti.W1p.value (u₀ : TauCeti.W1p volume (diskOpens a) 2) ≠ 0)
    (hv₁ : TauCeti.W1p.value (u₁ : TauCeti.W1p volume (diskOpens a) 2) ≠ 0)
    (horth : ⟪TauCeti.W1p.value (u₀ : TauCeti.W1p volume (diskOpens a) 2),
      TauCeti.W1p.value (u₁ : TauCeti.W1p volume (diskOpens a) 2)⟫_ℝ = 0) :
    LinearIndependent ℝ ![u₀, u₁] := by
  let f : TauCeti.W1p0 volume (diskOpens a) 2 →ₗ[ℝ]
      Lp ℝ 2 (volume.restrict (diskOpens a : Set (EuclideanSpace ℝ (Fin 2)))) :=
    (TauCeti.W1p0.valueL (mu := volume) (Omega := diskOpens a) (p := 2)).toLinearMap
  have hf : ∀ w, f w = TauCeti.W1p.value (w : TauCeti.W1p volume (diskOpens a) 2) := fun w ↦
    TauCeti.W1p0.valueL_apply w
  exact linearIndependent_pair_of_inner_zero f (by rwa [hf]) (by rwa [hf]) (by rwa [hf, hf])

private lemma disk_two_eigenfunctions_of_exists {a : ℝ} (ha : 0 < a)
    {mTheta mR : ℕ} (hmTheta : 1 ≤ mTheta) (hmR : 1 ≤ mR)
    (h1 : ∃ u : TauCeti.W1p0 volume (diskOpens a) 2,
      TauCeti.W1p.value (u : TauCeti.W1p volume (diskOpens a) 2)
          =ᵐ[volume.restrict (diskOpens a : Set (EuclideanSpace ℝ (Fin 2)))]
        diskCosMode a mTheta mR ∧
      ∀ v : TauCeti.W1p0 volume (diskOpens a) 2,
        TauCeti.PDE.energyFormH1 (fun _ ↦ 1) 0 0
            (u : TauCeti.W1p volume (diskOpens a) 2)
            (v : TauCeti.W1p volume (diskOpens a) 2) =
          diskEigenvalue a mTheta mR ^ 2 *
            ⟪TauCeti.W1p.value (u : TauCeti.W1p volume (diskOpens a) 2),
              TauCeti.W1p.value (v : TauCeti.W1p volume (diskOpens a) 2)⟫_ℝ)
    (h2 : ∃ u : TauCeti.W1p0 volume (diskOpens a) 2,
      TauCeti.W1p.value (u : TauCeti.W1p volume (diskOpens a) 2)
          =ᵐ[volume.restrict (diskOpens a : Set (EuclideanSpace ℝ (Fin 2)))]
        diskSinMode a mTheta mR ∧
      ∀ v : TauCeti.W1p0 volume (diskOpens a) 2,
        TauCeti.PDE.energyFormH1 (fun _ ↦ 1) 0 0
            (u : TauCeti.W1p volume (diskOpens a) 2)
            (v : TauCeti.W1p volume (diskOpens a) 2) =
          diskEigenvalue a mTheta mR ^ 2 *
            ⟪TauCeti.W1p.value (u : TauCeti.W1p volume (diskOpens a) 2),
              TauCeti.W1p.value (v : TauCeti.W1p volume (diskOpens a) 2)⟫_ℝ) :
    ∃ u : Fin 2 → TauCeti.W1p0 volume (diskOpens a) 2,
      LinearIndependent ℝ u ∧
      ⟪TauCeti.W1p.value (u 0 : TauCeti.W1p volume (diskOpens a) 2),
        TauCeti.W1p.value (u 1 : TauCeti.W1p volume (diskOpens a) 2)⟫_ℝ = 0 ∧
      TauCeti.W1p.value (u 0 : TauCeti.W1p volume (diskOpens a) 2)
          =ᵐ[volume.restrict (diskOpens a : Set (EuclideanSpace ℝ (Fin 2)))]
        diskCosMode a mTheta mR ∧
      TauCeti.W1p.value (u 1 : TauCeti.W1p volume (diskOpens a) 2)
          =ᵐ[volume.restrict (diskOpens a : Set (EuclideanSpace ℝ (Fin 2)))]
        diskSinMode a mTheta mR ∧
      ∀ i : Fin 2, ∀ v : TauCeti.W1p0 volume (diskOpens a) 2,
        TauCeti.PDE.energyFormH1 (fun _ ↦ 1) 0 0
            (u i : TauCeti.W1p volume (diskOpens a) 2)
            (v : TauCeti.W1p volume (diskOpens a) 2) =
          diskEigenvalue a mTheta mR ^ 2 *
            ⟪TauCeti.W1p.value (u i : TauCeti.W1p volume (diskOpens a) 2),
              TauCeti.W1p.value (v : TauCeti.W1p volume (diskOpens a) 2)⟫_ℝ := by
  rcases h1 with ⟨u₀, hu₀, heq₀⟩
  rcases h2 with ⟨u₁, hu₁, heq₁⟩
  have horth := disk_w1p0_value_inner_zero hu₀ hu₁
  have hv₀ := disk_ne_zero_of_value_ae_eq
    (Real.contDiff_unitDiskBesselCosMode mTheta (diskEigenvalue a mTheta mR)).continuous
    (diskCosMode_exists_ne_zero ha mTheta hmR) hu₀
  have hv₁ := disk_ne_zero_of_value_ae_eq
    (Real.contDiff_unitDiskBesselSinMode mTheta (diskEigenvalue a mTheta mR)).continuous
    (diskSinMode_exists_ne_zero ha hmTheta hmR) hu₁
  exact ⟨![u₀, u₁], linearIndependent_disk_w1p0_pair hv₀ hv₁ horth, horth, hu₀, hu₁,
    Fin.forall_fin_two.mpr ⟨heq₀, heq₁⟩⟩

/-- Multiplicity `≥ 2` on the circular disk of radius `a > 0`: for every `1 ≤ mTheta`, `1 ≤ mR`,
there exist two linearly independent, `L²`-orthogonal weak Dirichlet eigenfunctions in
`H¹₀(B_a(0))` realizing `diskCosMode` and `diskSinMode`. -/
theorem exists_two_orthogonal_dirichletEigenfunctions_disk {a : ℝ} (ha : 0 < a)
    {mTheta mR : ℕ} (hmTheta : 1 ≤ mTheta) (hmR : 1 ≤ mR) :
    ∃ u : Fin 2 → TauCeti.W1p0 volume (diskOpens a) 2,
      LinearIndependent ℝ u ∧
      ⟪TauCeti.W1p.value (u 0 : TauCeti.W1p volume (diskOpens a) 2),
        TauCeti.W1p.value (u 1 : TauCeti.W1p volume (diskOpens a) 2)⟫_ℝ = 0 ∧
      TauCeti.W1p.value (u 0 : TauCeti.W1p volume (diskOpens a) 2)
          =ᵐ[volume.restrict (diskOpens a : Set (EuclideanSpace ℝ (Fin 2)))]
        diskCosMode a mTheta mR ∧
      TauCeti.W1p.value (u 1 : TauCeti.W1p volume (diskOpens a) 2)
          =ᵐ[volume.restrict (diskOpens a : Set (EuclideanSpace ℝ (Fin 2)))]
        diskSinMode a mTheta mR ∧
      ∀ i : Fin 2, ∀ v : TauCeti.W1p0 volume (diskOpens a) 2,
        TauCeti.PDE.energyFormH1 (fun _ ↦ 1) 0 0
            (u i : TauCeti.W1p volume (diskOpens a) 2)
            (v : TauCeti.W1p volume (diskOpens a) 2) =
          diskEigenvalue a mTheta mR ^ 2 *
            ⟪TauCeti.W1p.value (u i : TauCeti.W1p volume (diskOpens a) 2),
              TauCeti.W1p.value (v : TauCeti.W1p volume (diskOpens a) 2)⟫_ℝ :=
  disk_two_eigenfunctions_of_exists ha hmTheta hmR
    (exists_w1p0_diskCosMode ha mTheta hmR) (exists_w1p0_diskSinMode ha mTheta hmR)

end CircularDiskEigenmodes

/-! ### 5. Solid Sphere (3D Ball) of Radius `a > 0` -/

section SolidSphereEigenmodes

/-- The open solid sphere (3D ball) `B_a(0) ⊂ ℝ³` of radius `a`. -/
noncomputable def ballOpens (a : ℝ) : Opens (EuclideanSpace ℝ (Fin 3)) :=
  Real.openBallOpens 3 a

/-- Definitional unfolding of `ballOpens`. -/
theorem ballOpens_def (a : ℝ) : ballOpens a = Real.openBallOpens 3 a := rfl

/-- Exact continuous Dirichlet frequency `λ_{m_φ, m_r} = ζ_{m_φ, m_r} / a` on the 3D ball of
radius `a`, where `ζ_{m_φ, m_r}` is the `m_r`-th positive zero of `J_{m_φ + 1/2}`. -/
noncomputable def sphereEigenvalue (a : ℝ) (mPhi mR : ℕ) : ℝ :=
  Real.besselJOrderZero ((mPhi : ℝ) + 1 / 2) mR / a

/-- Definitional unfolding of `sphereEigenvalue`. -/
theorem sphereEigenvalue_def (a : ℝ) (mPhi mR : ℕ) :
    sphereEigenvalue a mPhi mR = Real.besselJOrderZero ((mPhi : ℝ) + 1 / 2) mR / a := rfl

/-- Positivity of `sphereEigenvalue a mPhi mR` for `0 < a` and `1 ≤ mR`. -/
theorem sphereEigenvalue_pos {a : ℝ} (ha : 0 < a) (mPhi : ℕ) {mR : ℕ} (hmR : 1 ≤ mR) :
    0 < sphereEigenvalue a mPhi mR :=
  div_pos (Real.besselJOrderZero_pos (by linarith [Nat.cast_nonneg (α := ℝ) mPhi]) hmR) ha

/-- Exact normalized cosine 3D ball eigenmode matching
`r^{-1/2} J_{m_φ + 1/2}(λ_{m_φ, m_r} r) P_{m_φ}^{m_θ}(cos φ) cos(m_θ θ)` away from the origin. -/
noncomputable def sphereCosMode (a : ℝ) (mPhi mR mTheta : ℕ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (sphereEigenvalue a mPhi mR / 2) ^ ((mPhi : ℝ) + 1 / 2) *
    Real.ballHarmonicMode mPhi (sphereEigenvalue a mPhi mR)
      (Real.solidHarmonicCos mPhi mTheta) x

/-- Exact normalized sine 3D ball eigenmode matching
`r^{-1/2} J_{m_φ + 1/2}(λ_{m_φ, m_r} r) P_{m_φ}^{m_θ}(cos φ) sin(m_θ θ)` away from the origin. -/
noncomputable def sphereSinMode (a : ℝ) (mPhi mR mTheta : ℕ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (sphereEigenvalue a mPhi mR / 2) ^ ((mPhi : ℝ) + 1 / 2) *
    Real.ballHarmonicMode mPhi (sphereEigenvalue a mPhi mR)
      (Real.solidHarmonicSin mPhi mTheta) x

/-- Definitional unfolding of `sphereCosMode`. -/
theorem sphereCosMode_def (a : ℝ) (mPhi mR mTheta : ℕ) (x : EuclideanSpace ℝ (Fin 3)) :
    sphereCosMode a mPhi mR mTheta x =
      (sphereEigenvalue a mPhi mR / 2) ^ ((mPhi : ℝ) + 1 / 2) *
        Real.ballHarmonicMode mPhi (sphereEigenvalue a mPhi mR)
          (Real.solidHarmonicCos mPhi mTheta) x := rfl

/-- Definitional unfolding of `sphereSinMode`. -/
theorem sphereSinMode_def (a : ℝ) (mPhi mR mTheta : ℕ) (x : EuclideanSpace ℝ (Fin 3)) :
    sphereSinMode a mPhi mR mTheta x =
      (sphereEigenvalue a mPhi mR / 2) ^ ((mPhi : ℝ) + 1 / 2) *
        Real.ballHarmonicMode mPhi (sphereEigenvalue a mPhi mR)
          (Real.solidHarmonicSin mPhi mTheta) x := rfl

private lemma rpow_cancel_left {s : ℝ} (hs : 0 < s) (ν y : ℝ) :
    (s / 2) ^ ν * ((s / 2) ^ (-ν) * y) = y := by
  rw [← mul_assoc, ← Real.rpow_add (half_pos hs), add_neg_cancel, Real.rpow_zero, one_mul]

/-- General radial-angular factorization on `ℝ³ \ {0}` for any homogeneous harmonic polynomial `P`
of degree `mPhi`: `‖x‖^{-1/2} J_{m_φ + 1/2}(λ_{m_φ, m_r} ‖x‖) P(x / ‖x‖)`. -/
theorem sphereHarmonicMode_spherical {a : ℝ} (ha : 0 < a) (mPhi : ℕ) {mR : ℕ} (hmR : 1 ≤ mR)
    {P : MvPolynomial (Fin 3) ℝ} (hP : P ∈ MvPolynomial.harmonicSubmodule (Fin 3) ℝ mPhi)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0) :
    (sphereEigenvalue a mPhi mR / 2) ^ ((mPhi : ℝ) + 1 / 2) *
        Real.ballHarmonicMode mPhi (sphereEigenvalue a mPhi mR) P x =
      ‖x‖ ^ (-(1 / 2 : ℝ)) *
        Real.besselJ ((mPhi : ℝ) + 1 / 2) (sphereEigenvalue a mPhi mR * ‖x‖) *
        MvPolynomial.eval ((‖x‖⁻¹ • x).ofLp) P := by
  have hs := sphereEigenvalue_pos ha mPhi hmR
  rw [Real.ballHarmonicMode_fin_three_spherical hs hP hx]
  simpa only [mul_assoc] using rpow_cancel_left hs ((mPhi : ℝ) + 1 / 2)
    (‖x‖ ^ (-(1 / 2 : ℝ)) * Real.besselJ ((mPhi : ℝ) + 1 / 2) (sphereEigenvalue a mPhi mR * ‖x‖) *
      MvPolynomial.eval ((‖x‖⁻¹ • x).ofLp) P)

/-- Exact spherical-coordinate representation of `sphereCosMode`:
`r^{-1/2} J_{m_φ + 1/2}(λ_{m_φ, m_r} r) P_{m_φ}^{m_θ}(cos φ) cos(m_θ θ)`. -/
theorem sphereCosMode_sphericalPoint3D {a : ℝ} (ha : 0 < a) {mPhi mR mTheta : ℕ}
    (hmR : 1 ≤ mR) (hmTheta : mTheta ≤ mPhi) {r : ℝ} (hr : 0 < r)
    {ϕ : ℝ} (hϕ : ϕ ∈ Set.Icc 0 Real.pi) (θ : ℝ) :
    sphereCosMode a mPhi mR mTheta (Real.sphericalPoint3D r ϕ θ) =
      r ^ (-(1 / 2 : ℝ)) * Real.besselJ ((mPhi : ℝ) + 1 / 2) (sphereEigenvalue a mPhi mR * r) *
        Real.assocLegendre mPhi (mTheta : ℤ) (Real.cos ϕ) * Real.cos ((mTheta : ℝ) * θ) := by
  have hs := sphereEigenvalue_pos ha mPhi hmR
  rw [sphereCosMode_def,
    Real.ballHarmonicMode_solidHarmonicCos_sphericalPoint3D hmTheta hs hr hϕ θ]
  simpa only [mul_assoc] using rpow_cancel_left hs ((mPhi : ℝ) + 1 / 2)
    (r ^ (-(1 / 2 : ℝ)) * Real.besselJ ((mPhi : ℝ) + 1 / 2) (sphereEigenvalue a mPhi mR * r) *
      Real.assocLegendre mPhi (mTheta : ℤ) (Real.cos ϕ) * Real.cos ((mTheta : ℝ) * θ))

/-- Exact spherical-coordinate representation of `sphereSinMode`:
`r^{-1/2} J_{m_φ + 1/2}(λ_{m_φ, m_r} r) P_{m_φ}^{m_θ}(cos φ) sin(m_θ θ)`. -/
theorem sphereSinMode_sphericalPoint3D {a : ℝ} (ha : 0 < a) {mPhi mR mTheta : ℕ}
    (hmR : 1 ≤ mR) (hmTheta : mTheta ≤ mPhi) {r : ℝ} (hr : 0 < r)
    {ϕ : ℝ} (hϕ : ϕ ∈ Set.Icc 0 Real.pi) (θ : ℝ) :
    sphereSinMode a mPhi mR mTheta (Real.sphericalPoint3D r ϕ θ) =
      r ^ (-(1 / 2 : ℝ)) * Real.besselJ ((mPhi : ℝ) + 1 / 2) (sphereEigenvalue a mPhi mR * r) *
        Real.assocLegendre mPhi (mTheta : ℤ) (Real.cos ϕ) * Real.sin ((mTheta : ℝ) * θ) := by
  have hs := sphereEigenvalue_pos ha mPhi hmR
  rw [sphereSinMode_def,
    Real.ballHarmonicMode_solidHarmonicSin_sphericalPoint3D hmTheta hs hr hϕ θ]
  simpa only [mul_assoc] using rpow_cancel_left hs ((mPhi : ℝ) + 1 / 2)
    (r ^ (-(1 / 2 : ℝ)) * Real.besselJ ((mPhi : ℝ) + 1 / 2) (sphereEigenvalue a mPhi mR * r) *
      Real.assocLegendre mPhi (mTheta : ℤ) (Real.cos ϕ) * Real.sin ((mTheta : ℝ) * θ))

private lemma exists_w1p0_sphereHarmonicMode {a : ℝ} (ha : 0 < a) {mPhi mR : ℕ} (hmR : 1 ≤ mR)
    {P : MvPolynomial (Fin 3) ℝ} (hP : P ∈ MvPolynomial.harmonicSubmodule (Fin 3) ℝ mPhi) :
    ∃ u : TauCeti.W1p0 volume (ballOpens a) 2,
      TauCeti.W1p.value (u : TauCeti.W1p volume (ballOpens a) 2)
          =ᵐ[volume.restrict (ballOpens a : Set (EuclideanSpace ℝ (Fin 3)))]
        (fun x ↦ (sphereEigenvalue a mPhi mR / 2) ^ ((mPhi : ℝ) + 1 / 2) *
          Real.ballHarmonicMode mPhi (sphereEigenvalue a mPhi mR) P x) ∧
      ∀ v : TauCeti.W1p0 volume (ballOpens a) 2,
        TauCeti.PDE.energyFormH1 (fun _ ↦ 1) 0 0
            (u : TauCeti.W1p volume (ballOpens a) 2)
            (v : TauCeti.W1p volume (ballOpens a) 2) =
          sphereEigenvalue a mPhi mR ^ 2 *
            ⟪TauCeti.W1p.value (u : TauCeti.W1p volume (ballOpens a) 2),
              TauCeti.W1p.value (v : TauCeti.W1p volume (ballOpens a) 2)⟫_ℝ := by
  dsimp only [ballOpens]
  have hs := sphereEigenvalue_pos ha mPhi hmR
  have h3 : ((mPhi : ℝ) + (((3 : ℕ) : ℝ) - 2) / 2) = (mPhi : ℝ) + 1 / 2 := by norm_num
  have hz : Real.besselJ ((mPhi : ℝ) + (((3 : ℕ) : ℝ) - 2) / 2)
      (sphereEigenvalue a mPhi mR * a) = 0 := by
    rw [h3, sphereEigenvalue_def, div_mul_cancel₀ _ ha.ne']
    exact Real.besselJ_besselJOrderZero (by linarith [Nat.cast_nonneg (α := ℝ) mPhi]) hmR
  let c : ℝ := (sphereEigenvalue a mPhi mR / 2) ^ ((mPhi : ℝ) + 1 / 2)
  obtain ⟨u, hae, heq⟩ :=
    Real.exists_w1p0_ballHarmonicMode ha hs hz (Submodule.smul_mem _ c hP)
  refine ⟨u, ?_, heq⟩
  filter_upwards [hae] with x hx
  rw [hx, Real.ballHarmonicMode_smul]

/-- Weak `H¹₀` Dirichlet eigenfunction realization of `sphereCosMode a mPhi mR mTheta` on
`ballOpens a`. -/
theorem exists_w1p0_sphereCosMode {a : ℝ} (ha : 0 < a) {mPhi mR mTheta : ℕ}
    (hmR : 1 ≤ mR) (hmTheta : mTheta ≤ mPhi) :
    ∃ u : TauCeti.W1p0 volume (ballOpens a) 2,
      TauCeti.W1p.value (u : TauCeti.W1p volume (ballOpens a) 2)
          =ᵐ[volume.restrict (ballOpens a : Set (EuclideanSpace ℝ (Fin 3)))]
        sphereCosMode a mPhi mR mTheta ∧
      ∀ v : TauCeti.W1p0 volume (ballOpens a) 2,
        TauCeti.PDE.energyFormH1 (fun _ ↦ 1) 0 0
            (u : TauCeti.W1p volume (ballOpens a) 2)
            (v : TauCeti.W1p volume (ballOpens a) 2) =
          sphereEigenvalue a mPhi mR ^ 2 *
            ⟪TauCeti.W1p.value (u : TauCeti.W1p volume (ballOpens a) 2),
              TauCeti.W1p.value (v : TauCeti.W1p volume (ballOpens a) 2)⟫_ℝ :=
  exists_w1p0_sphereHarmonicMode ha hmR (Real.solidHarmonicCos_mem_harmonicSubmodule hmTheta)

/-- Weak `H¹₀` Dirichlet eigenfunction realization of `sphereSinMode a mPhi mR mTheta` on
`ballOpens a`. -/
theorem exists_w1p0_sphereSinMode {a : ℝ} (ha : 0 < a) {mPhi mR mTheta : ℕ}
    (hmR : 1 ≤ mR) (hmTheta : mTheta ≤ mPhi) :
    ∃ u : TauCeti.W1p0 volume (ballOpens a) 2,
      TauCeti.W1p.value (u : TauCeti.W1p volume (ballOpens a) 2)
          =ᵐ[volume.restrict (ballOpens a : Set (EuclideanSpace ℝ (Fin 3)))]
        sphereSinMode a mPhi mR mTheta ∧
      ∀ v : TauCeti.W1p0 volume (ballOpens a) 2,
        TauCeti.PDE.energyFormH1 (fun _ ↦ 1) 0 0
            (u : TauCeti.W1p volume (ballOpens a) 2)
            (v : TauCeti.W1p volume (ballOpens a) 2) =
          sphereEigenvalue a mPhi mR ^ 2 *
            ⟪TauCeti.W1p.value (u : TauCeti.W1p volume (ballOpens a) 2),
              TauCeti.W1p.value (v : TauCeti.W1p volume (ballOpens a) 2)⟫_ℝ :=
  exists_w1p0_sphereHarmonicMode ha hmR (Real.solidHarmonicSin_mem_harmonicSubmodule hmTheta)

/-- Every squared sphere frequency `(ζ_{m_φ, m_r} / a)^2` is a weak Dirichlet Laplacian eigenvalue
on `ballOpens a` (`0 < a`, `1 ≤ mR`). -/
theorem isDirichletEigenvalue_ball {a : ℝ} (ha : 0 < a) (mPhi : ℕ) {mR : ℕ} (hmR : 1 ≤ mR) :
    TauCeti.PDE.IsDirichletEigenvalue volume (ballOpens a) (fun _ ↦ 1) 0 0
      (sphereEigenvalue a mPhi mR ^ 2) := by
  have h := Real.isDirichletEigenvalue_laplacian_openBall (d := 3) (by omega) mPhi hmR ha
  have h3 : ((3 : ℕ) : ℝ) - 2 = 1 := by norm_num
  simpa only [ballOpens_def, sphereEigenvalue_def, h3] using h

/-- Multiplicity `≥ 2 m_φ + 1` on the solid sphere `ballOpens a`: for every `0 < a`, `mPhi : ℕ`,
and `1 ≤ mR`, there exist `2 * mPhi + 1` linearly independent weak Dirichlet eigenfunctions in
`H¹₀(B_a(0))` for eigenvalue `(sphereEigenvalue a mPhi mR)^2`. -/
theorem exists_ballDirichletEigenfunctions_multiplicity {a : ℝ} (ha : 0 < a) (mPhi : ℕ)
    {mR : ℕ} (hmR : 1 ≤ mR) :
    ∃ u : Fin (2 * mPhi + 1) → TauCeti.W1p0 volume (ballOpens a) 2,
      LinearIndependent ℝ u ∧
      ∀ i : Fin (2 * mPhi + 1), ∀ v : TauCeti.W1p0 volume (ballOpens a) 2,
        TauCeti.PDE.energyFormH1 (fun _ ↦ 1) 0 0
            (u i : TauCeti.W1p volume (ballOpens a) 2)
            (v : TauCeti.W1p volume (ballOpens a) 2) =
          sphereEigenvalue a mPhi mR ^ 2 *
            ⟪TauCeti.W1p.value (u i : TauCeti.W1p volume (ballOpens a) 2),
              TauCeti.W1p.value (v : TauCeti.W1p volume (ballOpens a) 2)⟫_ℝ :=
  Real.exists_ballDirichletEigenfunctions_linearIndependent_three mPhi hmR ha

/-- Arbitrarily high eigenvalue multiplicities on the solid sphere `ballOpens a`: for every
`M : ℕ`, there is a positive Dirichlet frequency `λ` with at least `M` linearly independent weak
Dirichlet eigenfunctions in `H¹₀(B_a(0))`. -/
theorem exists_ballDirichletEigenvalue_multiplicity_ge {a : ℝ} (ha : 0 < a) (M : ℕ) :
    ∃ (lam : ℝ) (k : ℕ) (u : Fin k → TauCeti.W1p0 volume (ballOpens a) 2),
      0 < lam ∧ M ≤ k ∧ LinearIndependent ℝ u ∧
      ∀ i : Fin k, ∀ v : TauCeti.W1p0 volume (ballOpens a) 2,
        TauCeti.PDE.energyFormH1 (fun _ ↦ 1) 0 0
            (u i : TauCeti.W1p volume (ballOpens a) 2)
            (v : TauCeti.W1p volume (ballOpens a) 2) =
          lam ^ 2 *
            ⟪TauCeti.W1p.value (u i : TauCeti.W1p volume (ballOpens a) 2),
              TauCeti.W1p.value (v : TauCeti.W1p volume (ballOpens a) 2)⟫_ℝ := by
  obtain ⟨u, hlin, heq⟩ :=
    exists_ballDirichletEigenfunctions_multiplicity ha M (mR := 1) le_rfl
  exact ⟨sphereEigenvalue a M 1, 2 * M + 1, u, sphereEigenvalue_pos ha M le_rfl,
    by omega, hlin, heq⟩

end SolidSphereEigenmodes

end Papers.arxiv_2507_18282
