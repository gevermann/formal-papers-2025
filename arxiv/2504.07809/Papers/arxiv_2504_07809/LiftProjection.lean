module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alban Bloor Riley, Marcus Webb, Michael L.
   Baker, "A Riemannian Gradient Descent Method for the Least Squares Inverse Eigenvalue
   Problem", arXiv:2504.07809, https://arxiv.org/abs/2504.07809v1, DOI:
   https://doi.org/10.1007/s10543-026-01113-z. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.Interlacing
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Data.Fin.Tuple.Sort
import TauCeti.Analysis.Matrix.HoffmanWielandt

/-!
# Lift and Projection for the Least Squares Inverse Eigenvalue Problem

Sections 1 and 2 of Bloor Riley, Webb, and Baker (`arXiv:2504.07809v1`): spectral and
Frobenius-norm theory of the least squares inverse eigenvalue problem (LSIEP) for real symmetric
affine matrix families, and descent and algorithmic equivalence for the Chen-Chu Lift and
Projection (LP) method.

## Main declarations

- `orderedEig`, `affineMatrix`, `linearMatrix`, `residual`, `objective`, `reducedObjective`,
  `IsLSIEPSolution`, `IsOptimalPerm`: LSIEP objective and optimal-permutation exchange bounds.
- `colVec`, `IsOrderedEigenbasis`, `firstCols`, `liftDiag`, `liftMatrix`, `spectralConstraintSet`:
  spectral lift `Z`, rank-`m` identity `Z = A(x) - Q₁ diag(r(x, ρ)) Q₁ᵀ`, and Hoffman-Wielandt
  Frobenius optimality.
- `gramMatrix`, `projRhs`, `projStep`, `chen_chu_descent`: Frobenius Gram matrix `B`, projection
  normal equations, Pythagorean identity, and Chen-Chu Frobenius descent.
- `jacobianMatrix`, `algGrad`, `rgdLpStep`, `lpIterate`, `rgdLpIterate`,
  `lpIterate_eq_rgdLpIterate`: residual Jacobian `J_r`, gradient `J_rᵀ r`, and LP equivalence.

## Source correspondence

- `\eqref{eqn: A(x)}`, `\eqref{eqn: Objective function}`, `\label{prob: rho}`:
  `affineMatrix`, `linearMatrix`, `residual`, `objective`, `IsLSIEPSolution`, `IsOptimalPerm`,
  `reducedObjective`, `exists_isOptimalPerm`, `IsOptimalPerm.orderedEig_le_of_lt`,
  `IsOptimalPerm.div_orderedEig_sub_nonneg`, `IsOptimalPerm.sq_sub_le_of_unmatched`,
  `IsOptimalPerm.div_sub_unmatched_le_half`.
- `\eqref{eqn: eigendecomposition}`, `\eqref{OG Lift}`,
  `\eqref{eqn: Lift step}`: `IsOrderedEigenbasis`, `firstCols`, `liftDiag`, `liftMatrix`,
  `spectralConstraintSet`, `liftMatrix_eq_sub`, `frobenius_norm_sub_liftMatrix_le`.
- `\eqref{eqn: Old Project}`, `\eqref{eqn. Def B}`, `\eqref{eqn. Def c}`, `\eqref{eq. Chu Chen
  descent thrm}`: `gramMatrix`,
  `projRhs`, `projStep`, `frobenius_norm_sq_sub_affineMatrix_eq`, `chen_chu_descent`.
- `\eqref{eqn. Jacobian}`,
  `\label{Thrm. Alg equivalence}`: `jacobianMatrix`, `algGrad`, `rgdLpStep`,
  `projStep_liftMatrix_eq_rgdLpStep`, `lpIterate`, `rgdLpIterate`, `lpIterate_eq_rgdLpIterate`.

## Formalization Notes

None.
-/

@[expose] public section
open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace
namespace Papers.arxiv_2504_07809

section OrderedEig
variable {n : ℕ} {M M' : Matrix (Fin n) (Fin n) ℝ}
/-- The `j`-th ascending eigenvalue of a real symmetric `Fin n × Fin n` matrix `M`. -/
noncomputable def orderedEig (hM : M.IsHermitian) (j : Fin n) : ℝ :=
  hM.eigenvaluesInc (Fin.cast (Fintype.card_fin n).symm j)
theorem orderedEig_def (hM : M.IsHermitian) (j : Fin n) :
    orderedEig hM j = hM.eigenvaluesInc (Fin.cast (Fintype.card_fin n).symm j) := rfl
theorem orderedEig_eq_eigenvalues₀ (hM : M.IsHermitian) (j : Fin n) :
    orderedEig hM j = hM.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm j).rev := by
  rw [orderedEig_def, Matrix.IsHermitian.eigenvaluesInc_def]
theorem orderedEig_congr (h : M = M') (hM : M.IsHermitian) (hM' : M'.IsHermitian) :
    orderedEig hM = orderedEig hM' := by subst h; rfl
/-- The ascending eigenvalue map `orderedEig hM` is monotone on `Fin n`. -/
@[simp] theorem orderedEig_mono (hM : M.IsHermitian) : Monotone (orderedEig hM) :=
  fun _ _ hij ↦ hM.eigenvaluesInc_mono (by simpa only [Fin.le_def, Fin.val_cast] using hij)
/-- For a real diagonal matrix with monotone diagonal `d : Fin n → ℝ`, `orderedEig` recovers `d`. -/
@[simp, grind =] theorem orderedEig_diagonal {d : Fin n → ℝ} (hd : Monotone d)
    (hD : (Matrix.diagonal d).IsHermitian) (j : Fin n) : orderedEig hD j = d j := by
  rw [orderedEig_def, hD.eigenvaluesInc_diagonal hd]; simp
end OrderedEig

section AffineMatrices
variable {n ℓ : ℕ} (A₀ : Matrix (Fin n) (Fin n) ℝ) (A : Fin ℓ → Matrix (Fin n) (Fin n) ℝ)
/-- Homogeneous linear combination `∑ i, v_i • A_i` of symmetric basis matrices `A`. -/
def linearMatrix (v : EuclideanSpace ℝ (Fin ℓ)) : Matrix (Fin n) (Fin n) ℝ := ∑ i : Fin ℓ, v i • A i
theorem linearMatrix_def (v : EuclideanSpace ℝ (Fin ℓ)) :
    linearMatrix A v = ∑ i : Fin ℓ, v i • A i := rfl
@[simp, grind =] theorem linearMatrix_apply (v : EuclideanSpace ℝ (Fin ℓ)) (r s : Fin n) :
    linearMatrix A v r s = ∑ i : Fin ℓ, v i * A i r s := by
  simp [linearMatrix_def, Matrix.sum_apply]
@[simp, grind =] theorem linearMatrix_zero : linearMatrix A 0 = 0 := by simp [linearMatrix_def]
@[simp, grind =] theorem linearMatrix_add (u v : EuclideanSpace ℝ (Fin ℓ)) :
    linearMatrix A (u + v) = linearMatrix A u + linearMatrix A v := by
  simp [linearMatrix_def, add_smul, Finset.sum_add_distrib]
@[simp, grind =] theorem linearMatrix_neg (v : EuclideanSpace ℝ (Fin ℓ)) :
    linearMatrix A (-v) = -linearMatrix A v := by simp [linearMatrix_def, neg_smul]
@[simp, grind =] theorem linearMatrix_sub (u v : EuclideanSpace ℝ (Fin ℓ)) :
    linearMatrix A (u - v) = linearMatrix A u - linearMatrix A v := by
  rw [sub_eq_add_neg, linearMatrix_add, linearMatrix_neg, sub_eq_add_neg]
@[simp, grind =] theorem linearMatrix_smul (c : ℝ) (v : EuclideanSpace ℝ (Fin ℓ)) :
    linearMatrix A (c • v) = c • linearMatrix A v := by
  simp [linearMatrix_def, mul_smul, Finset.smul_sum]
@[simp, grind =] theorem linearMatrix_single (i : Fin ℓ) (c : ℝ) :
    linearMatrix A (EuclideanSpace.single i c) = c • A i := by
  rw [linearMatrix_def, Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [hji]
  · exact fun hi ↦ (hi (Finset.mem_univ i)).elim
/-- Affine matrix family `A(x) = A₀ + ∑ i, x_i • A_i`. -/
def affineMatrix (x : EuclideanSpace ℝ (Fin ℓ)) : Matrix (Fin n) (Fin n) ℝ := A₀ + ∑ i, x i • A i
theorem affineMatrix_def (x : EuclideanSpace ℝ (Fin ℓ)) :
    affineMatrix A₀ A x = A₀ + ∑ i : Fin ℓ, x i • A i := rfl
/-- Decomposition of `affineMatrix` into base matrix `A₀` plus `linearMatrix`. -/
theorem affineMatrix_eq_add_linearMatrix (x : EuclideanSpace ℝ (Fin ℓ)) :
    affineMatrix A₀ A x = A₀ + linearMatrix A x := rfl
@[simp, grind =] theorem affineMatrix_apply (x : EuclideanSpace ℝ (Fin ℓ)) (r s : Fin n) :
    affineMatrix A₀ A x r s = A₀ r s + ∑ i : Fin ℓ, x i * A i r s := by
  simp [affineMatrix_def, Matrix.sum_apply]
@[simp, grind =] theorem affineMatrix_zero : affineMatrix A₀ A 0 = A₀ := by simp [affineMatrix_def]
@[simp, grind =] theorem affineMatrix_sub_affineMatrix (x y : EuclideanSpace ℝ (Fin ℓ)) :
    affineMatrix A₀ A x - affineMatrix A₀ A y = linearMatrix A (x - y) := by
  simp [affineMatrix_eq_add_linearMatrix]
end AffineMatrices

section AffineHermitian
variable {n ℓ : ℕ} {A₀ : Matrix (Fin n) (Fin n) ℝ} {A : Fin ℓ → Matrix (Fin n) (Fin n) ℝ}
/-- Any real linear combination `linearMatrix A v` of Hermitian matrices is Hermitian. -/
theorem isHermitian_linearMatrix (hA : ∀ i, (A i).IsHermitian) (v : EuclideanSpace ℝ (Fin ℓ)) :
    (linearMatrix A v).IsHermitian := by
  rw [Matrix.IsHermitian, linearMatrix_def, Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Matrix.conjTranspose_smul, star_trivial, (hA i).eq]
/-- Every member `affineMatrix A₀ A x` of a real symmetric affine matrix family is Hermitian. -/
theorem isHermitian_affineMatrix (hA₀ : A₀.IsHermitian) (hA : ∀ i, (A i).IsHermitian)
    (x : EuclideanSpace ℝ (Fin ℓ)) : (affineMatrix A₀ A x).IsHermitian :=
  hA₀.add (isHermitian_linearMatrix hA x)

variable (hA₀ : A₀.IsHermitian) (hA : ∀ i, (A i).IsHermitian) {m : ℕ} (hmn : m ≤ n)
  (lamStar : Fin m → ℝ)
/-- Eigenvalue residual `r(x, ρ)` with components `λ_{ρ(i)}(A(x)) - λ*_i`. -/
noncomputable def residual (x : EuclideanSpace ℝ (Fin ℓ)) (ρ : Equiv.Perm (Fin n)) :
    EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun i ↦
    orderedEig (isHermitian_affineMatrix hA₀ hA x) (ρ (Fin.castLE hmn i)) - lamStar i
theorem residual_def (x : EuclideanSpace ℝ (Fin ℓ)) (ρ : Equiv.Perm (Fin n)) :
    residual hA₀ hA hmn lamStar x ρ = WithLp.toLp 2 fun i ↦
      orderedEig (isHermitian_affineMatrix hA₀ hA x) (ρ (Fin.castLE hmn i)) - lamStar i := rfl
@[simp, grind =] theorem residual_apply (x : EuclideanSpace ℝ (Fin ℓ)) (ρ : Equiv.Perm (Fin n))
    (i : Fin m) : residual hA₀ hA hmn lamStar x ρ i =
      orderedEig (isHermitian_affineMatrix hA₀ hA x) (ρ (Fin.castLE hmn i)) - lamStar i := rfl
/-- Least squares inverse eigenvalue objective `F(x, ρ) = (1 / 2) ‖r(x, ρ)‖²`. -/
noncomputable def objective (x : EuclideanSpace ℝ (Fin ℓ)) (ρ : Equiv.Perm (Fin n)) : ℝ :=
  (1 / 2 : ℝ) * ‖residual hA₀ hA hmn lamStar x ρ‖ ^ 2
theorem objective_def (x : EuclideanSpace ℝ (Fin ℓ)) (ρ : Equiv.Perm (Fin n)) :
    objective hA₀ hA hmn lamStar x ρ = (1 / 2 : ℝ) * ‖residual hA₀ hA hmn lamStar x ρ‖ ^ 2 := rfl
/-- Expansion of `objective` as one half the sum of squared eigenvalue residuals. -/
theorem objective_eq_half_sum_sq (x : EuclideanSpace ℝ (Fin ℓ)) (ρ : Equiv.Perm (Fin n)) :
    objective hA₀ hA hmn lamStar x ρ = (1 / 2 : ℝ) * ∑ i : Fin m,
      (orderedEig (isHermitian_affineMatrix hA₀ hA x) (ρ (Fin.castLE hmn i)) - lamStar i) ^ 2 := by
  rw [objective_def, EuclideanSpace.norm_sq_eq]
  simp only [residual_apply, Real.norm_eq_abs, sq_abs]
/-- The least squares objective `F(x, ρ)` is nonnegative. -/
theorem objective_nonneg (x : EuclideanSpace ℝ (Fin ℓ)) (ρ : Equiv.Perm (Fin n)) :
    0 ≤ objective hA₀ hA hmn lamStar x ρ := by rw [objective_def]; positivity
/-- Global minimizer predicate for the Least Squares Inverse Eigenvalue Problem. -/
def IsLSIEPSolution (x : EuclideanSpace ℝ (Fin ℓ)) (ρ : Equiv.Perm (Fin n)) : Prop :=
  ∀ (x' : EuclideanSpace ℝ (Fin ℓ)) (ρ' : Equiv.Perm (Fin n)),
    objective hA₀ hA hmn lamStar x ρ ≤ objective hA₀ hA hmn lamStar x' ρ'
@[simp, grind =] theorem isLSIEPSolution_iff (x : EuclideanSpace ℝ (Fin ℓ))
    (ρ : Equiv.Perm (Fin n)) : IsLSIEPSolution hA₀ hA hmn lamStar x ρ ↔
      ∀ (x' : EuclideanSpace ℝ (Fin ℓ)) (ρ' : Equiv.Perm (Fin n)),
        objective hA₀ hA hmn lamStar x ρ ≤ objective hA₀ hA hmn lamStar x' ρ' := Iff.rfl
/-- Solution predicate for the subordinate Eigenvalue Permutation Problem at fixed `x`. -/
def IsOptimalPerm (x : EuclideanSpace ℝ (Fin ℓ)) (ρ : Equiv.Perm (Fin n)) : Prop :=
  ∀ ρ' : Equiv.Perm (Fin n), objective hA₀ hA hmn lamStar x ρ ≤ objective hA₀ hA hmn lamStar x ρ'
@[simp, grind =] theorem isOptimalPerm_iff (x : EuclideanSpace ℝ (Fin ℓ))
    (ρ : Equiv.Perm (Fin n)) : IsOptimalPerm hA₀ hA hmn lamStar x ρ ↔ ∀ ρ' : Equiv.Perm (Fin n),
      objective hA₀ hA hmn lamStar x ρ ≤ objective hA₀ hA hmn lamStar x ρ' := Iff.rfl
/-- `IsOptimalPerm` is equivalent to minimizing `∑ i, (λ_{ρ(i)}(x) - λ*_i)²`. -/
theorem isOptimalPerm_iff_sum_sq_le (x : EuclideanSpace ℝ (Fin ℓ)) (ρ : Equiv.Perm (Fin n)) :
    IsOptimalPerm hA₀ hA hmn lamStar x ρ ↔ ∀ ρ' : Equiv.Perm (Fin n),
      ∑ i : Fin m,
          (orderedEig (isHermitian_affineMatrix hA₀ hA x) (ρ (Fin.castLE hmn i)) - lamStar i) ^ 2 ≤
        ∑ i : Fin m,
          (orderedEig (isHermitian_affineMatrix hA₀ hA x)
            (ρ' (Fin.castLE hmn i)) - lamStar i) ^ 2 := by
  simp only [isOptimalPerm_iff, objective_eq_half_sum_sq]
  exact forall_congr' fun _ ↦ mul_le_mul_iff_of_pos_left (by norm_num)
/-- Permutation-reduced least squares objective `min_{ρ ∈ S_n} F(x, ρ)`. -/
noncomputable def reducedObjective (x : EuclideanSpace ℝ (Fin ℓ)) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun ρ : Equiv.Perm (Fin n) ↦
    objective hA₀ hA hmn lamStar x ρ
theorem reducedObjective_def (x : EuclideanSpace ℝ (Fin ℓ)) :
    reducedObjective hA₀ hA hmn lamStar x = Finset.univ.inf' Finset.univ_nonempty
      fun ρ : Equiv.Perm (Fin n) ↦ objective hA₀ hA hmn lamStar x ρ := rfl
/-- The reduced objective is bounded above by `objective` at any permutation `ρ`. -/
theorem reducedObjective_le_objective (x : EuclideanSpace ℝ (Fin ℓ)) (ρ : Equiv.Perm (Fin n)) :
    reducedObjective hA₀ hA hmn lamStar x ≤ objective hA₀ hA hmn lamStar x ρ :=
  Finset.inf'_le _ (Finset.mem_univ ρ)
/-- The reduced objective is nonnegative everywhere. -/
theorem reducedObjective_nonneg (x : EuclideanSpace ℝ (Fin ℓ)) :
    0 ≤ reducedObjective hA₀ hA hmn lamStar x :=
  Finset.le_inf' Finset.univ_nonempty _ fun ρ _ ↦ objective_nonneg hA₀ hA hmn lamStar x ρ
/-- For every parameter vector `x`, there exists an optimal eigenvalue permutation `ρ ∈ S_n`. -/
theorem exists_isOptimalPerm (x : EuclideanSpace ℝ (Fin ℓ)) :
    ∃ ρ : Equiv.Perm (Fin n), IsOptimalPerm hA₀ hA hmn lamStar x ρ := by
  obtain ⟨ρ, _, hρ⟩ := Finset.exists_min_image Finset.univ
    (fun ρ : Equiv.Perm (Fin n) ↦ objective hA₀ hA hmn lamStar x ρ) Finset.univ_nonempty
  exact ⟨ρ, fun ρ' ↦ hρ ρ' (Finset.mem_univ ρ')⟩
/-- Canonical choice of optimal permutation solving the Eigenvalue Permutation Problem at `x`. -/
noncomputable def optimalPerm (x : EuclideanSpace ℝ (Fin ℓ)) : Equiv.Perm (Fin n) :=
  (exists_isOptimalPerm hA₀ hA hmn lamStar x).choose
/-- `optimalPerm` satisfies `IsOptimalPerm` at `x`. -/
theorem isOptimalPerm_optimalPerm (x : EuclideanSpace ℝ (Fin ℓ)) :
    IsOptimalPerm hA₀ hA hmn lamStar x (optimalPerm hA₀ hA hmn lamStar x) :=
  (exists_isOptimalPerm hA₀ hA hmn lamStar x).choose_spec
/-- Joint LSIEP optimality of `(x, ρ)` is equivalent to `ρ` being optimal for `x` and `x`
minimizing `reducedObjective`. -/
theorem isLSIEPSolution_iff_isOptimalPerm_and_forall_reducedObjective
    (x : EuclideanSpace ℝ (Fin ℓ)) (ρ : Equiv.Perm (Fin n)) :
    IsLSIEPSolution hA₀ hA hmn lamStar x ρ ↔ IsOptimalPerm hA₀ hA hmn lamStar x ρ ∧
      ∀ x' : EuclideanSpace ℝ (Fin ℓ),
        reducedObjective hA₀ hA hmn lamStar x ≤ reducedObjective hA₀ hA hmn lamStar x' := by
  refine ⟨fun h ↦ ⟨fun ρ' ↦ h x ρ', fun x' ↦ ?_⟩, fun ⟨hρ, hx⟩ x' ρ' ↦ ?_⟩
  · exact (reducedObjective_le_objective hA₀ hA hmn lamStar x ρ).trans
      (Finset.le_inf' Finset.univ_nonempty _ fun ρ' _ ↦ h x' ρ')
  · exact (le_antisymm (Finset.le_inf' Finset.univ_nonempty _ fun ρ' _ ↦ hρ ρ')
      (reducedObjective_le_objective hA₀ hA hmn lamStar x ρ)).trans_le
      ((hx x').trans (reducedObjective_le_objective hA₀ hA hmn lamStar x' ρ'))
end AffineHermitian

section OptimalPermLemmas
variable {n ℓ : ℕ} {A₀ : Matrix (Fin n) (Fin n) ℝ} {A : Fin ℓ → Matrix (Fin n) (Fin n) ℝ}
  {hA₀ : A₀.IsHermitian} {hA : ∀ i, (A i).IsHermitian} {m : ℕ} {hmn : m ≤ n}
  {lamStar : Fin m → ℝ} {x : EuclideanSpace ℝ (Fin ℓ)} {ρ : Equiv.Perm (Fin n)}
/-- At any optimal permutation `ρ`, `objective` attains `reducedObjective`. -/
theorem IsOptimalPerm.objective_eq_reducedObjective (hρ : IsOptimalPerm hA₀ hA hmn lamStar x ρ) :
    objective hA₀ hA hmn lamStar x ρ = reducedObjective hA₀ hA hmn lamStar x :=
  le_antisymm (Finset.le_inf' Finset.univ_nonempty _ fun ρ' _ ↦ hρ ρ')
    (reducedObjective_le_objective hA₀ hA hmn lamStar x ρ)
/-- Pairwise exchange inequality `0 ≤ (λ_{ρ(k)}(x) - λ_{ρ(t)}(x)) * (λ*_k - λ*_t)`. -/
theorem IsOptimalPerm.mul_sub_orderedEig_nonneg (hopt : IsOptimalPerm hA₀ hA hmn lamStar x ρ)
    (t k : Fin m) :
    0 ≤ (orderedEig (isHermitian_affineMatrix hA₀ hA x) (ρ (Fin.castLE hmn k)) -
          orderedEig (isHermitian_affineMatrix hA₀ hA x) (ρ (Fin.castLE hmn t))) *
        (lamStar k - lamStar t) := by
  classical
  by_cases htk : t = k; · subst htk; simp
  set ρ' : Equiv.Perm (Fin n) := (Equiv.swap (Fin.castLE hmn t) (Fin.castLE hmn k)).trans ρ
  have hle := sub_nonneg.mpr ((isOptimalPerm_iff_sum_sq_le hA₀ hA hmn lamStar x ρ).mp hopt ρ')
  rw [← Finset.sum_sub_distrib, ← Finset.sum_subset (Finset.subset_univ ({t, k} : Finset _))] at hle
  · rw [Finset.sum_pair htk] at hle
    simp only [ρ', Equiv.trans_apply, Equiv.swap_apply_left, Equiv.swap_apply_right] at hle
    nlinarith
  · intro i _ hi; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    simp [ρ', Equiv.swap_apply_of_ne_of_ne
      (fun h ↦ hi.1 (Fin.castLE_injective hmn h)) (fun h ↦ hi.2 (Fin.castLE_injective hmn h))]
/-- If `lamStar t < lamStar k`, any optimal `ρ` satisfies `λ_{ρ(t)}(x) ≤ λ_{ρ(k)}(x)`. -/
theorem IsOptimalPerm.orderedEig_le_of_lt (hopt : IsOptimalPerm hA₀ hA hmn lamStar x ρ)
    {t k : Fin m} (hlamtk : lamStar t < lamStar k) :
    orderedEig (isHermitian_affineMatrix hA₀ hA x) (ρ (Fin.castLE hmn t)) ≤
      orderedEig (isHermitian_affineMatrix hA₀ hA x) (ρ (Fin.castLE hmn k)) := by
  linarith [nonneg_of_mul_nonneg_left (hopt.mul_sub_orderedEig_nonneg t k) (sub_pos.mpr hlamtk)]
/-- Under `Monotone lamStar` and `t < k`, `(λ*_k - λ*_t) / (λ_{ρ(k)}(x) - λ_{ρ(t)}(x)) ≥ 0`. -/
theorem IsOptimalPerm.div_orderedEig_sub_nonneg (hopt : IsOptimalPerm hA₀ hA hmn lamStar x ρ)
    (hlam : Monotone lamStar) {t k : Fin m} (htk : t < k) :
    0 ≤ (lamStar k - lamStar t) /
      (orderedEig (isHermitian_affineMatrix hA₀ hA x) (ρ (Fin.castLE hmn k)) -
        orderedEig (isHermitian_affineMatrix hA₀ hA x) (ρ (Fin.castLE hmn t))) := by
  rcases eq_or_lt_of_le (hlam htk.le) with heq | hlt
  · simp [heq]
  · exact div_nonneg (sub_nonneg.mpr hlt.le) (sub_nonneg.mpr (hopt.orderedEig_le_of_lt hlt))
/-- Unmatched exchange bound `(λ_{ρ(k)}(x) - λ*_k)² ≤ (λ_{ρ(t)}(x) - λ*_k)²` for `m ≤ t`. -/
theorem IsOptimalPerm.sq_sub_le_of_unmatched (hopt : IsOptimalPerm hA₀ hA hmn lamStar x ρ)
    (k : Fin m) {t : Fin n} (ht : m ≤ t.1) :
    (orderedEig (isHermitian_affineMatrix hA₀ hA x) (ρ (Fin.castLE hmn k)) - lamStar k) ^ 2 ≤
      (orderedEig (isHermitian_affineMatrix hA₀ hA x) (ρ t) - lamStar k) ^ 2 := by
  classical
  set ρ' : Equiv.Perm (Fin n) := (Equiv.swap (Fin.castLE hmn k) t).trans ρ
  have hle := sub_nonneg.mpr ((isOptimalPerm_iff_sum_sq_le hA₀ hA hmn lamStar x ρ).mp hopt ρ')
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single k] at hle
  · simp only [ρ', Equiv.trans_apply, Equiv.swap_apply_left] at hle; linarith
  · intro i _ hik
    have hit : Fin.castLE hmn i ≠ t := fun h ↦ by
      have hval := congrArg Fin.val h; simp only [Fin.val_castLE] at hval; omega
    simp [ρ', Equiv.swap_apply_of_ne_of_ne (fun h ↦ hik (Fin.castLE_injective hmn h)) hit]
  · intro hk; exact (hk (Finset.mem_univ k)).elim
/-- Unmatched ratio bound `(λ_{ρ(k)}(x) - λ*_k) / (λ_{ρ(k)}(x) - λ_{ρ(t)}(x)) ≤ 1 / 2`. -/
theorem IsOptimalPerm.div_sub_unmatched_le_half (hopt : IsOptimalPerm hA₀ hA hmn lamStar x ρ)
    (k : Fin m) {t : Fin n} (ht : m ≤ t.1)
    (hne : orderedEig (isHermitian_affineMatrix hA₀ hA x) (ρ (Fin.castLE hmn k)) ≠
      orderedEig (isHermitian_affineMatrix hA₀ hA x) (ρ t)) :
    (orderedEig (isHermitian_affineMatrix hA₀ hA x) (ρ (Fin.castLE hmn k)) - lamStar k) /
      (orderedEig (isHermitian_affineMatrix hA₀ hA x) (ρ (Fin.castLE hmn k)) -
        orderedEig (isHermitian_affineMatrix hA₀ hA x) (ρ t)) ≤ 1 / 2 := by
  have hsq := hopt.sq_sub_le_of_unmatched k ht
  set a := orderedEig (isHermitian_affineMatrix hA₀ hA x) (ρ (Fin.castLE hmn k))
  set b := orderedEig (isHermitian_affineMatrix hA₀ hA x) (ρ t)
  have hab : a - b ≠ 0 := sub_ne_zero.mpr hne
  rw [← mul_le_mul_iff_of_pos_right (by positivity : 0 < 2 * (a - b) ^ 2)]
  have hident : (a - lamStar k) / (a - b) * (2 * (a - b) ^ 2) = 2 * (a - lamStar k) * (a - b) := by
    field_simp
  rw [hident]; nlinarith
end OptimalPermLemmas

section ColVec
variable {r c n m : ℕ}
/-- The `j`-th column of `Q : Matrix (Fin r) (Fin c) ℝ` in `EuclideanSpace ℝ (Fin r)`. -/
def colVec (Q : Matrix (Fin r) (Fin c) ℝ) (j : Fin c) : EuclideanSpace ℝ (Fin r) :=
  WithLp.toLp 2 fun i ↦ Q i j
theorem colVec_def (Q : Matrix (Fin r) (Fin c) ℝ) (j : Fin c) :
    colVec Q j = WithLp.toLp 2 fun i ↦ Q i j := rfl
@[simp, grind =] theorem colVec_apply (Q : Matrix (Fin r) (Fin c) ℝ) (j : Fin c) (i : Fin r) :
    colVec Q j i = Q i j := rfl
/-- Euclidean inner product of two column vectors equals `(Qᵀ * Q) j k`. -/
theorem inner_colVec_colVec (Q : Matrix (Fin r) (Fin c) ℝ) (j k : Fin c) :
    ⟪colVec Q j, colVec Q k⟫_ℝ = (Qᵀ * Q) j k := by
  simp only [PiLp.inner_apply, colVec_apply, RCLike.inner_apply, conj_trivial, Matrix.mul_apply,
    Matrix.transpose_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
private lemma orthogonal_transpose_mul_self {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ) : Qᵀ * Q = 1 := by
  simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
    (Unitary.mem_iff.mp hQ).1
private lemma orthogonal_mul_transpose_self {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ) : Q * Qᵀ = 1 := by
  simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
    (Unitary.mem_iff.mp hQ).2
/-- Columns of an orthogonal matrix form an orthonormal family in `EuclideanSpace ℝ (Fin n)`. -/
theorem orthonormal_colVec {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ) : Orthonormal ℝ (colVec Q) := by
  rw [orthonormal_iff_ite]; intro j k
  rw [inner_colVec_colVec, orthogonal_transpose_mul_self hQ, Matrix.one_apply]
private lemma mul_diagonal_mul_transpose_apply (P : Matrix (Fin r) (Fin c) ℝ)
    (d : Fin c → ℝ) (a b : Fin r) :
    (P * Matrix.diagonal d * Pᵀ) a b = ∑ j : Fin c, P a j * d j * P b j := by
  rw [Matrix.mul_apply]; simp [Matrix.mul_diagonal]
/-- Submatrix `Q₁ : Matrix (Fin n) (Fin m) ℝ` consisting of the first `m` columns of `Q`. -/
def firstCols (hmn : m ≤ n) (Q : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin m) ℝ :=
  Q.submatrix id (Fin.castLE hmn)
theorem firstCols_def (hmn : m ≤ n) (Q : Matrix (Fin n) (Fin n) ℝ) :
    firstCols hmn Q = Q.submatrix id (Fin.castLE hmn) := rfl
@[simp, grind =] theorem firstCols_apply (hmn : m ≤ n) (Q : Matrix (Fin n) (Fin n) ℝ) (i : Fin n)
    (j : Fin m) : firstCols hmn Q i j = Q i (Fin.castLE hmn j) := rfl
@[simp, grind =] theorem colVec_firstCols (hmn : m ≤ n) (Q : Matrix (Fin n) (Fin n) ℝ) (j : Fin m) :
    colVec (firstCols hmn Q) j = colVec Q (Fin.castLE hmn j) := rfl
/-- When `Q` is orthogonal, `(firstCols hmn Q)ᵀ * firstCols hmn Q = 1`. -/
theorem transpose_mul_firstCols_eq_one (hmn : m ≤ n) {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ) : (firstCols hmn Q)ᵀ * firstCols hmn Q = 1 := by
  ext i j
  have hij := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M (Fin.castLE hmn i) (Fin.castLE hmn j))
    (orthogonal_transpose_mul_self hQ)
  simpa only [firstCols_def, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply,
    id_eq, Matrix.one_apply, (Fin.castLE_injective hmn).eq_iff] using hij
end ColVec

section EigenbasisDefs
variable {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.IsHermitian) (ρ : Equiv.Perm (Fin n))
/-- Orthogonal eigenbasis predicate `M = Q * diag(orderedEig hM ∘ ρ) * Qᵀ`. -/
def IsOrderedEigenbasis (Q : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  Q ∈ Matrix.orthogonalGroup (Fin n) ℝ ∧
    M = Q * Matrix.diagonal (fun j : Fin n ↦ orderedEig hM (ρ j)) * Qᵀ
@[simp, grind =] theorem isOrderedEigenbasis_iff (Q : Matrix (Fin n) (Fin n) ℝ) :
    IsOrderedEigenbasis M hM ρ Q ↔ Q ∈ Matrix.orthogonalGroup (Fin n) ℝ ∧
      M = Q * Matrix.diagonal (fun j : Fin n ↦ orderedEig hM (ρ j)) * Qᵀ := Iff.rfl
/-- Canonical `ρ`-ordered orthogonal eigenbasis matrix of a real symmetric matrix `M`. -/
noncomputable def orderedEigenbasis : Matrix (Fin n) (Fin n) ℝ :=
  let hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hM
  let e := Fin.revPerm.trans ((finCongr (Fintype.card_fin n)).trans ρ.symm)
  Matrix.of fun i j ↦ ((hT.eigenvectorBasis finrank_euclideanSpace).reindex e) j i
/-- `orderedEigenbasis M hM ρ` is an `IsOrderedEigenbasis` of `M` for permutation `ρ`. -/
theorem isOrderedEigenbasis_orderedEigenbasis :
    IsOrderedEigenbasis M hM ρ (orderedEigenbasis M hM ρ) := by
  set hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hM
  set e := Fin.revPerm.trans ((finCongr (Fintype.card_fin n)).trans ρ.symm)
  set b := (hT.eigenvectorBasis finrank_euclideanSpace).reindex e
  set Q : Matrix (Fin n) (Fin n) ℝ := orderedEigenbasis M hM ρ
  have hcol : ∀ j : Fin n, colVec Q j = b j := fun _ ↦ by ext; rfl
  have hQtQ : Qᵀ * Q = 1 := by
    ext j k
    rw [← inner_colVec_colVec, hcol, hcol, orthonormal_iff_ite.mp b.orthonormal, Matrix.one_apply]
  have hQQt : Q * Qᵀ = 1 := mul_eq_one_comm.mp hQtQ
  have hQorth : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ := Unitary.mem_iff.mpr (by
    simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      ⟨hQtQ, hQQt⟩)
  have hMQ : M * Q = Q * Matrix.diagonal (fun j : Fin n ↦ orderedEig hM (ρ j)) := by
    ext i j
    have heig : M.toEuclideanLin (b j) = orderedEig hM (ρ j) • b j := by
      have hsymm : e.symm j = (Fin.cast (Fintype.card_fin n).symm (ρ j)).rev := by
        simp [e, finCongr]
      rw [OrthonormalBasis.reindex_apply, hT.apply_eigenvectorBasis finrank_euclideanSpace, hsymm,
        orderedEig_eq_eigenvalues₀, Matrix.IsHermitian.eigenvalues₀]; rfl
    have hi := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i) heig
    simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, PiLp.smul_apply, smul_eq_mul] at hi
    exact hi.trans (by rw [Matrix.mul_diagonal]; exact mul_comm _ _)
  refine ⟨hQorth, ?_⟩
  calc M = M * (Q * Qᵀ) := by rw [hQQt, Matrix.mul_one]
    _ = Q * Matrix.diagonal (fun j : Fin n ↦ orderedEig hM (ρ j)) * Qᵀ := by
      rw [← Matrix.mul_assoc, hMQ]
/-- Every real symmetric `n × n` matrix admits an `IsOrderedEigenbasis` for every `ρ`. -/
theorem exists_isOrderedEigenbasis :
    ∃ Q : Matrix (Fin n) (Fin n) ℝ, IsOrderedEigenbasis M hM ρ Q :=
  ⟨orderedEigenbasis M hM ρ, isOrderedEigenbasis_orderedEigenbasis M hM ρ⟩
end EigenbasisDefs

section EigenbasisAPI
variable {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} {hM : M.IsHermitian} {ρ : Equiv.Perm (Fin n)}
  {Q : Matrix (Fin n) (Fin n) ℝ}
theorem IsOrderedEigenbasis.mem_orthogonalGroup (hQ : IsOrderedEigenbasis M hM ρ Q) :
    Q ∈ Matrix.orthogonalGroup (Fin n) ℝ := hQ.1
/-- Column `colVec Q j` of an `IsOrderedEigenbasis` has eigenvalue `orderedEig hM (ρ j)`. -/
theorem IsOrderedEigenbasis.toEuclideanLin_colVec (hQ : IsOrderedEigenbasis M hM ρ Q)
    (j : Fin n) : M.toEuclideanLin (colVec Q j) = orderedEig hM (ρ j) • colVec Q j := by
  have hMQ : M * Q = Q * Matrix.diagonal (fun k : Fin n ↦ orderedEig hM (ρ k)) :=
    calc M * Q = Q * Matrix.diagonal (fun k : Fin n ↦ orderedEig hM (ρ k)) * (Qᵀ * Q) := by
          rw [← Matrix.mul_assoc, ← hQ.2]
      _ = Q * Matrix.diagonal (fun k : Fin n ↦ orderedEig hM (ρ k)) := by
          rw [orthogonal_transpose_mul_self hQ.1, Matrix.mul_one]
  ext i
  calc (M.toEuclideanLin (colVec Q j)) i
      = (M * Q) i j := by simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply]
    _ = (orderedEig hM (ρ j) • colVec Q j) i := by rw [hMQ]; simp [Matrix.mul_diagonal, mul_comm]
/-- Orthonormal basis of `EuclideanSpace ℝ (Fin n)` formed by the columns of `Q`. -/
noncomputable def IsOrderedEigenbasis.orthonormalBasis (hQ : IsOrderedEigenbasis M hM ρ Q) :
    OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) :=
  let hon := orthonormal_colVec hQ.1
  OrthonormalBasis.mk hon (Submodule.eq_top_of_finrank_eq
    ((finrank_span_eq_card hon.linearIndependent).trans finrank_euclideanSpace.symm)).ge
@[simp, grind =] theorem IsOrderedEigenbasis.orthonormalBasis_apply
    (hQ : IsOrderedEigenbasis M hM ρ Q) (j : Fin n) : hQ.orthonormalBasis j = colVec Q j := by
  simp [IsOrderedEigenbasis.orthonormalBasis]
end EigenbasisAPI

section LiftDefs
variable {n m : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsHermitian) (hmn : m ≤ n)
  (lamStar : Fin m → ℝ) (ρ : Equiv.Perm (Fin n))
/-- Diagonal entries of the lifted spectral matrix. -/
noncomputable def liftDiag (j : Fin n) : ℝ :=
  if hj : ∃ i : Fin m, Fin.castLE hmn i = j then lamStar hj.choose else orderedEig hM (ρ j)
theorem liftDiag_def (j : Fin n) : liftDiag hM hmn lamStar ρ j =
    if hj : ∃ i : Fin m, Fin.castLE hmn i = j then lamStar hj.choose else orderedEig hM (ρ j) := rfl
/-- Dependent `if`-characterization of `liftDiag` by `j.1 < m`. -/
theorem liftDiag_eq_dite (j : Fin n) : liftDiag hM hmn lamStar ρ j =
    if hj : j.1 < m then lamStar ⟨j.1, hj⟩ else orderedEig hM (ρ j) := by
  rw [liftDiag_def]; split_ifs with h1 h2 h2
  · congr 1; exact Fin.ext (by simpa using congrArg Fin.val h1.choose_spec)
  · exfalso; obtain ⟨i, rfl⟩ := h1; exact h2 i.2
  · exfalso; exact h1 ⟨⟨j.1, h2⟩, Fin.ext rfl⟩
  · rfl
@[simp, grind =] theorem liftDiag_castLE (i : Fin m) :
    liftDiag hM hmn lamStar ρ (Fin.castLE hmn i) = lamStar i := by rw [liftDiag_eq_dite]; simp
theorem liftDiag_of_le {j : Fin n} (hj : m ≤ j.1) :
    liftDiag hM hmn lamStar ρ j = orderedEig hM (ρ j) := by
  rw [liftDiag_eq_dite, dite_eq_right_iff]; intro hlt; exact (not_lt_of_ge hj hlt).elim
/-- Lifted matrix `Z = Q * diag(liftDiag ...) * Qᵀ`. -/
noncomputable def liftMatrix (Q : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Q * Matrix.diagonal (liftDiag hM hmn lamStar ρ) * Qᵀ
theorem liftMatrix_def (Q : Matrix (Fin n) (Fin n) ℝ) :
    liftMatrix hM hmn lamStar ρ Q = Q * Matrix.diagonal (liftDiag hM hmn lamStar ρ) * Qᵀ := rfl
/-- Every lifted matrix `liftMatrix hM hmn lamStar ρ Q` is Hermitian (symmetric). -/
theorem isHermitian_liftMatrix (Q : Matrix (Fin n) (Fin n) ℝ) :
    (liftMatrix hM hmn lamStar ρ Q).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, liftMatrix_def]
  simp [Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc]
/-- Spectral constraint set of real symmetric `n × n` matrices realizing `lamStar`. -/
def spectralConstraintSet : Set (Matrix (Fin n) (Fin n) ℝ) :=
  {Z | ∃ (hZ : Z.IsHermitian) (τ : Equiv.Perm (Fin n)),
    ∀ i : Fin m, orderedEig hZ (τ (Fin.castLE hmn i)) = lamStar i}
@[simp, grind =] theorem mem_spectralConstraintSet_iff (Z : Matrix (Fin n) (Fin n) ℝ) :
    Z ∈ spectralConstraintSet hmn lamStar ↔ ∃ (hZ : Z.IsHermitian) (τ : Equiv.Perm (Fin n)),
      ∀ i : Fin m, orderedEig hZ (τ (Fin.castLE hmn i)) = lamStar i := Iff.rfl
/-- For orthogonal `Q`, the ascending eigenvalues of `liftMatrix` permute `liftDiag`. -/
theorem exists_perm_orderedEig_liftMatrix {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    ∃ σ : Equiv.Perm (Fin n), ∀ j : Fin n,
      orderedEig (isHermitian_liftMatrix hM hmn lamStar ρ Q) j =
        liftDiag hM hmn lamStar ρ (σ j) := by
  set d := liftDiag hM hmn lamStar ρ
  set σ : Equiv.Perm (Fin n) := Tuple.sort d
  have hD := Matrix.isHermitian_iff_isSymm.mpr (Matrix.isSymm_diagonal d)
  have hDσ := Matrix.isHermitian_iff_isSymm.mpr (Matrix.isSymm_diagonal (d ∘ σ))
  have hreind : Matrix.reindex σ.symm σ.symm (Matrix.diagonal d) = Matrix.diagonal (d ∘ σ) := by
    ext i j; simp [Matrix.submatrix_apply, Matrix.diagonal_apply, σ.injective.eq_iff]
  have hU : (Qᵀ)ᴴ * Qᵀ = 1 := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose] using
      orthogonal_mul_transpose_self hQ
  have hZeq : (Qᵀ)ᴴ * Matrix.diagonal d * Qᵀ = liftMatrix hM hmn lamStar ρ Q := by
    simp [liftMatrix_def, d, Matrix.conjTranspose_eq_transpose_of_trivial]
  refine ⟨σ, fun j ↦ ?_⟩
  have h1 : orderedEig (isHermitian_liftMatrix hM hmn lamStar ρ Q) j = orderedEig hD j := by
    rw [← congrFun (orderedEig_congr hZeq (Matrix.isHermitian_conjTranspose_mul_mul Qᵀ hD)
      (isHermitian_liftMatrix hM hmn lamStar ρ Q)) j, orderedEig_def, orderedEig_def,
      hD.eigenvaluesInc_conjTranspose_mul_mul_of_unitary hU]
  have h2 : orderedEig hD j = orderedEig hDσ j := by
    rw [← congrFun (orderedEig_congr hreind (hD.reindex σ.symm) hDσ) j, orderedEig_def,
      orderedEig_def, hD.eigenvaluesInc_reindex σ.symm]; rfl
  rw [h1, h2, orderedEig_diagonal (Tuple.monotone_sort d)]; rfl
/-- When `Q` is orthogonal, `liftMatrix` belongs to `spectralConstraintSet hmn lamStar`. -/
theorem liftMatrix_mem_spectralConstraintSet {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    liftMatrix hM hmn lamStar ρ Q ∈ spectralConstraintSet hmn lamStar := by
  obtain ⟨σ, hσ⟩ := exists_perm_orderedEig_liftMatrix hM hmn lamStar ρ hQ
  exact ⟨isHermitian_liftMatrix hM hmn lamStar ρ Q, σ.symm, fun i ↦ by
    rw [hσ, Equiv.apply_symm_apply, liftDiag_castLE]⟩
end LiftDefs

section LiftOptimality
variable {n ℓ m : ℕ} {A₀ : Matrix (Fin n) (Fin n) ℝ} {A : Fin ℓ → Matrix (Fin n) (Fin n) ℝ}
/-- Rank-`m` partial-eigendecomposition formula `Z = A(x) - Q₁ * diag(r(x, ρ)) * Q₁ᵀ`. -/
theorem liftMatrix_eq_sub (hA₀ : A₀.IsHermitian) (hA : ∀ i, (A i).IsHermitian) (hmn : m ≤ n)
    (lamStar : Fin m → ℝ) (x : EuclideanSpace ℝ (Fin ℓ)) (ρ : Equiv.Perm (Fin n))
    {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : IsOrderedEigenbasis (affineMatrix A₀ A x) (isHermitian_affineMatrix hA₀ hA x) ρ Q) :
    liftMatrix (isHermitian_affineMatrix hA₀ hA x) hmn lamStar ρ Q =
      affineMatrix A₀ A x - firstCols hmn Q *
        Matrix.diagonal (fun i : Fin m ↦ residual hA₀ hA hmn lamStar x ρ i) *
        (firstCols hmn Q)ᵀ := by
  classical
  set hAx := isHermitian_affineMatrix hA₀ hA x
  ext a b; have hAeq := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M a b) hQ.2
  rw [mul_diagonal_mul_transpose_apply] at hAeq
  rw [liftMatrix_def, Matrix.sub_apply, hAeq, mul_diagonal_mul_transpose_apply,
    mul_diagonal_mul_transpose_apply]
  set f : Fin n → ℝ :=
    fun j ↦ Q a j * (orderedEig hAx (ρ j) - liftDiag hAx hmn lamStar ρ j) * Q b j
  have hrem : ∑ j : Fin n, f j = ∑ i : Fin m, f (Fin.castLE hmn i) := by
    rw [← Finset.sum_image (f := f) (g := Fin.castLE hmn)
      (fun _ _ _ _ h ↦ Fin.castLE_injective hmn h)]
    refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_).symm
    have hge : m ≤ j.1 := not_lt.mp fun hlt ↦
      hj (Finset.mem_image.mpr ⟨⟨j.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    simp [f, liftDiag_of_le hAx hmn lamStar ρ hge]
  have hcast :
      ∑ i : Fin m, firstCols hmn Q a i * residual hA₀ hA hmn lamStar x ρ i * firstCols hmn Q b i =
        ∑ i : Fin m, f (Fin.castLE hmn i) := Finset.sum_congr rfl fun _ _ ↦ by simp [f]
  rw [hcast, ← hrem, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by dsimp [f]; ring
/-- Squared Frobenius distance `‖A(x) - liftMatrix‖² = 2 * objective` for eigenbasis `Q`. -/
theorem frobenius_norm_sq_sub_liftMatrix (hA₀ : A₀.IsHermitian) (hA : ∀ i, (A i).IsHermitian)
    (hmn : m ≤ n) (lamStar : Fin m → ℝ) (x : EuclideanSpace ℝ (Fin ℓ)) (ρ : Equiv.Perm (Fin n))
    {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : IsOrderedEigenbasis (affineMatrix A₀ A x) (isHermitian_affineMatrix hA₀ hA x) ρ Q) :
    ‖affineMatrix A₀ A x -
        liftMatrix (isHermitian_affineMatrix hA₀ hA x) hmn lamStar ρ Q‖ ^ 2 =
      2 * objective hA₀ hA hmn lamStar x ρ := by
  set Q₁ := firstCols hmn Q
  set R := Matrix.diagonal (fun i : Fin m ↦ residual hA₀ hA hmn lamStar x ρ i)
  have hsub : affineMatrix A₀ A x -
      liftMatrix (isHermitian_affineMatrix hA₀ hA x) hmn lamStar ρ Q = Q₁ * R * Q₁ᵀ := by
    rw [liftMatrix_eq_sub hA₀ hA hmn lamStar x ρ hQ, sub_sub_cancel]
  have hQtQ : Q₁ᵀ * Q₁ = 1 := transpose_mul_firstCols_eq_one hmn hQ.1
  have hsym : (Q₁ * R * Q₁ᵀ)ᵀ = Q₁ * R * Q₁ᵀ := by
    simp [R, Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc]
  have hmul : (Q₁ * R * Q₁ᵀ) * (Q₁ * R * Q₁ᵀ) = Q₁ * (R * R) * Q₁ᵀ := by
    calc (Q₁ * R * Q₁ᵀ) * (Q₁ * R * Q₁ᵀ) = Q₁ * R * (Q₁ᵀ * Q₁) * R * Q₁ᵀ := by
          simp only [Matrix.mul_assoc]
      _ = Q₁ * (R * R) * Q₁ᵀ := by rw [hQtQ, Matrix.mul_one, Matrix.mul_assoc Q₁ R R]
  rw [hsub, ← real_inner_self_eq_norm_sq, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial, hsym, hmul, Matrix.trace_mul_cycle, hQtQ,
    Matrix.one_mul, objective_eq_half_sum_sq]
  simp [R, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, sq]
/-- Hoffman-Wielandt lower bound over `spectralConstraintSet`. -/
theorem exists_perm_sum_sq_le_of_mem_spectralConstraintSet {M' Z' : Matrix (Fin n) (Fin n) ℝ}
    (hM' : M'.IsHermitian) {hmn : m ≤ n} {lamStar : Fin m → ℝ}
    (hZ'mem : Z' ∈ spectralConstraintSet hmn lamStar) :
    ∃ τ : Equiv.Perm (Fin n),
      ∑ i : Fin m, (orderedEig hM' (τ (Fin.castLE hmn i)) - lamStar i) ^ 2 ≤ ‖M' - Z'‖ ^ 2 := by
  classical
  obtain ⟨hZ', τ, hτ⟩ := hZ'mem
  have hhw := hM'.sum_sq_eigenvalues₀_sub_le_frobenius_norm_sub_sq hZ'
  set e : Fin n ≃ Fin (Fintype.card (Fin n)) :=
    (finCongr (Fintype.card_fin n)).symm.trans Fin.revPerm
  have hsum_τ :
      ∑ j : Fin n, (orderedEig hM' (τ j) - orderedEig hZ' (τ j)) ^ 2 ≤ ‖M' - Z'‖ ^ 2 := by
    rw [Equiv.sum_comp τ (fun j ↦ (orderedEig hM' j - orderedEig hZ' j) ^ 2)]
    refine le_of_eq_of_le ?_ hhw; rw [← e.sum_comp]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [e, orderedEig_eq_eigenvalues₀]
  refine ⟨τ, ?_⟩
  calc ∑ i : Fin m, (orderedEig hM' (τ (Fin.castLE hmn i)) - lamStar i) ^ 2
      = ∑ j ∈ Finset.univ.image (Fin.castLE hmn),
          (orderedEig hM' (τ j) - orderedEig hZ' (τ j)) ^ 2 := by
        rw [Finset.sum_image (fun _ _ _ _ h ↦ Fin.castLE_injective hmn h)]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [hτ i]
    _ ≤ ∑ j : Fin n, (orderedEig hM' (τ j) - orderedEig hZ' (τ j)) ^ 2 :=
        Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
    _ ≤ ‖M' - Z'‖ ^ 2 := hsum_τ
/-- Hoffman-Wielandt lower bound for `liftMatrix` when `Q` is orthogonal. -/
theorem exists_perm_sum_sq_le_frobenius_liftMatrix {M M' : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsHermitian) (hM' : M'.IsHermitian) (hmn : m ≤ n) (lamStar : Fin m → ℝ)
    (ρ : Equiv.Perm (Fin n)) {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    ∃ τ : Equiv.Perm (Fin n),
      ∑ i : Fin m, (orderedEig hM' (τ (Fin.castLE hmn i)) - lamStar i) ^ 2 ≤
        ‖M' - liftMatrix hM hmn lamStar ρ Q‖ ^ 2 :=
  exists_perm_sum_sq_le_of_mem_spectralConstraintSet hM'
    (liftMatrix_mem_spectralConstraintSet hM hmn lamStar ρ hQ)
/-- Frobenius optimality of the lift step over `spectralConstraintSet hmn lamStar`. -/
theorem frobenius_norm_sub_liftMatrix_le {Z' : Matrix (Fin n) (Fin n) ℝ}
    (hA₀ : A₀.IsHermitian) (hA : ∀ i, (A i).IsHermitian) (hmn : m ≤ n) (lamStar : Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin ℓ)) {ρ : Equiv.Perm (Fin n)} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hZ' : Z' ∈ spectralConstraintSet hmn lamStar) (hρ : IsOptimalPerm hA₀ hA hmn lamStar x ρ)
    (hQ : IsOrderedEigenbasis (affineMatrix A₀ A x) (isHermitian_affineMatrix hA₀ hA x) ρ Q) :
    ‖affineMatrix A₀ A x -
        liftMatrix (isHermitian_affineMatrix hA₀ hA x) hmn lamStar ρ Q‖ ≤
      ‖affineMatrix A₀ A x - Z'‖ := by
  obtain ⟨τ, hτ⟩ := exists_perm_sum_sq_le_of_mem_spectralConstraintSet
    (isHermitian_affineMatrix hA₀ hA x) hZ'
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  calc ‖affineMatrix A₀ A x -
          liftMatrix (isHermitian_affineMatrix hA₀ hA x) hmn lamStar ρ Q‖ ^ 2
      = 2 * objective hA₀ hA hmn lamStar x ρ :=
        frobenius_norm_sq_sub_liftMatrix hA₀ hA hmn lamStar x ρ hQ
    _ ≤ 2 * objective hA₀ hA hmn lamStar x τ := mul_le_mul_of_nonneg_left (hρ τ) (by norm_num)
    _ = ∑ i : Fin m, (orderedEig (isHermitian_affineMatrix hA₀ hA x)
          (τ (Fin.castLE hmn i)) - lamStar i) ^ 2 := by rw [objective_eq_half_sum_sq]; ring
    _ ≤ ‖affineMatrix A₀ A x - Z'‖ ^ 2 := hτ
end LiftOptimality

section GramMatrix
variable {n ℓ : ℕ} (A : Fin ℓ → Matrix (Fin n) (Fin n) ℝ)
/-- Frobenius Gram matrix `B ∈ Matrix (Fin ℓ) (Fin ℓ) ℝ` with entries `B_{i, j} = ⟪A_i, A_j⟫_ℝ`. -/
noncomputable def gramMatrix : Matrix (Fin ℓ) (Fin ℓ) ℝ := Matrix.of fun i j ↦ ⟪A i, A j⟫_ℝ
theorem gramMatrix_def : gramMatrix A = Matrix.of fun i j ↦ ⟪A i, A j⟫_ℝ := rfl
@[simp, grind =] theorem gramMatrix_apply (i j : Fin ℓ) : gramMatrix A i j = ⟪A i, A j⟫_ℝ := rfl
/-- The Frobenius Gram matrix `gramMatrix A` is symmetric. -/
theorem isSymm_gramMatrix : (gramMatrix A).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, gramMatrix_apply]; exact real_inner_comm _ _
/-- The Frobenius Gram matrix `gramMatrix A` is Hermitian. -/
theorem isHermitian_gramMatrix : (gramMatrix A).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_gramMatrix A)
private lemma frobenius_inner_smul_right_real (X Y : Matrix (Fin n) (Fin n) ℝ) (r : ℝ) :
    ⟪X, r • Y⟫_ℝ = r * ⟪X, Y⟫_ℝ := by
  rw [real_inner_comm, Matrix.frobenius_inner_smul_left, conj_trivial, real_inner_comm]
/-- Bilinear form identity `⟪u, B v⟫_ℝ = ⟪linearMatrix A u, linearMatrix A v⟫_ℝ`. -/
theorem inner_gramMatrix_eq_frobenius_inner (u v : EuclideanSpace ℝ (Fin ℓ)) :
    ⟪u, (gramMatrix A).toEuclideanLin v⟫_ℝ = ⟪linearMatrix A u, linearMatrix A v⟫_ℝ := by
  rw [linearMatrix_def, linearMatrix_def, sum_inner]
  simp only [PiLp.inner_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, gramMatrix_apply,
    RCLike.inner_apply, conj_trivial]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.frobenius_inner_smul_left, frobenius_inner_smul_right_real, conj_trivial]; ring
/-- Quadratic form identity `⟪v, B v⟫_ℝ = ‖linearMatrix A v‖²`. -/
theorem inner_gramMatrix_self_eq_norm_sq (v : EuclideanSpace ℝ (Fin ℓ)) :
    ⟪v, (gramMatrix A).toEuclideanLin v⟫_ℝ = ‖linearMatrix A v‖ ^ 2 := by
  rw [inner_gramMatrix_eq_frobenius_inner, real_inner_self_eq_norm_sq]
/-- For any family `A`, `gramMatrix A` is positive semidefinite. -/
theorem posSemidef_gramMatrix : (gramMatrix A).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]; refine ⟨isHermitian_gramMatrix A, fun x ↦ ?_⟩
  set v : EuclideanSpace ℝ (Fin ℓ) := WithLp.toLp 2 x
  have hdot : star x ⬝ᵥ (gramMatrix A) *ᵥ x = ⟪v, (gramMatrix A).toEuclideanLin v⟫_ℝ := by
    simp [v, PiLp.inner_apply, Matrix.toLpLin_apply, dotProduct, mul_comm]
  rw [hdot, inner_gramMatrix_self_eq_norm_sq]; positivity
end GramMatrix

section ProjDefs
variable {n ℓ : ℕ} (A₀ : Matrix (Fin n) (Fin n) ℝ) (A : Fin ℓ → Matrix (Fin n) (Fin n) ℝ)
  (Z : Matrix (Fin n) (Fin n) ℝ)
/-- Right-hand side vector `c ∈ EuclideanSpace ℝ (Fin ℓ)` with entries `c_j = ⟪Z - A₀, A_j⟫_ℝ`. -/
noncomputable def projRhs : EuclideanSpace ℝ (Fin ℓ) := WithLp.toLp 2 fun j ↦ ⟪Z - A₀, A j⟫_ℝ
theorem projRhs_def : projRhs A₀ A Z = WithLp.toLp 2 fun j ↦ ⟪Z - A₀, A j⟫_ℝ := rfl
@[simp, grind =] theorem projRhs_apply (j : Fin ℓ) : projRhs A₀ A Z j = ⟪Z - A₀, A j⟫_ℝ := rfl
/-- Affine projection parameter `projStep A₀ A Z = B⁻¹ c` minimizing `‖Z - A(x)‖`. -/
noncomputable def projStep : EuclideanSpace ℝ (Fin ℓ) :=
  (gramMatrix A)⁻¹.toEuclideanLin (projRhs A₀ A Z)
theorem projStep_def : projStep A₀ A Z = (gramMatrix A)⁻¹.toEuclideanLin (projRhs A₀ A Z) := rfl
end ProjDefs

section ProjectionOptimality
variable {n ℓ m : ℕ} (A₀ : Matrix (Fin n) (Fin n) ℝ) {A : Fin ℓ → Matrix (Fin n) (Fin n) ℝ}
private lemma linearMatrix_eq_zero_iff (hli : LinearIndependent ℝ A)
    (v : EuclideanSpace ℝ (Fin ℓ)) : linearMatrix A v = 0 ↔ v = 0 :=
  ⟨fun h ↦ by ext i; exact Fintype.linearIndependent_iff.mp hli (fun j ↦ v j) h i,
    fun h ↦ by simp [h]⟩
/-- When `A₁, ..., A_ℓ` are linearly independent over `ℝ`, `gramMatrix A` is positive definite. -/
theorem posDef_gramMatrix (hli : LinearIndependent ℝ A) : (gramMatrix A).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]; refine ⟨isHermitian_gramMatrix A, fun x hx ↦ ?_⟩
  set v : EuclideanSpace ℝ (Fin ℓ) := WithLp.toLp 2 x
  have hv : v ≠ 0 := fun h ↦ hx (by simpa [v] using congrArg WithLp.ofLp h)
  have hdot : star x ⬝ᵥ (gramMatrix A) *ᵥ x = ⟪v, (gramMatrix A).toEuclideanLin v⟫_ℝ := by
    simp [v, PiLp.inner_apply, Matrix.toLpLin_apply, dotProduct, mul_comm]
  rw [hdot, inner_gramMatrix_self_eq_norm_sq]
  exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (mt (linearMatrix_eq_zero_iff hli v).mp hv))
/-- Under `LinearIndependent ℝ A`, the determinant of `gramMatrix A` is a unit in `ℝ`. -/
theorem isUnit_det_gramMatrix (hli : LinearIndependent ℝ A) : IsUnit (gramMatrix A).det :=
  isUnit_iff_ne_zero.mpr (posDef_gramMatrix hli).det_pos.ne'
/-- Under `LinearIndependent ℝ A`, `(gramMatrix A)⁻¹` is positive definite. -/
theorem posDef_gramMatrix_inv (hli : LinearIndependent ℝ A) : (gramMatrix A)⁻¹.PosDef :=
  (posDef_gramMatrix hli).inv
/-- Normal equations `B (projStep A₀ A Z) = projRhs A₀ A Z` under `LinearIndependent ℝ A`. -/
theorem gramMatrix_toEuclideanLin_projStep (hli : LinearIndependent ℝ A)
    (Z : Matrix (Fin n) (Fin n) ℝ) :
    (gramMatrix A).toEuclideanLin (projStep A₀ A Z) = projRhs A₀ A Z := by
  rw [projStep_def]
  change (Matrix.toLpLin 2 2 (gramMatrix A) ∘ₗ Matrix.toLpLin 2 2 (gramMatrix A)⁻¹)
      (projRhs A₀ A Z) = projRhs A₀ A Z
  rw [← Matrix.toLpLin_mul_same, Matrix.mul_nonsing_inv _ (isUnit_det_gramMatrix hli),
    Matrix.toLpLin_one, LinearMap.id_apply]
/-- Frobenius orthogonality of `Z - A(projStep A₀ A Z)` to `{linearMatrix A v}`. -/
theorem frobenius_inner_sub_projStep_linearMatrix_eq_zero (hli : LinearIndependent ℝ A)
    (Z : Matrix (Fin n) (Fin n) ℝ) (v : EuclideanSpace ℝ (Fin ℓ)) :
    ⟪Z - affineMatrix A₀ A (projStep A₀ A Z), linearMatrix A v⟫_ℝ = 0 := by
  have hsplit : Z - affineMatrix A₀ A (projStep A₀ A Z) =
      (Z - A₀) - linearMatrix A (projStep A₀ A Z) := by
    rw [affineMatrix_eq_add_linearMatrix, sub_add_eq_sub_sub]
  have hgram : ⟪linearMatrix A (projStep A₀ A Z), linearMatrix A v⟫_ℝ = ⟪v, projRhs A₀ A Z⟫_ℝ := by
    rw [real_inner_comm, ← inner_gramMatrix_eq_frobenius_inner,
      gramMatrix_toEuclideanLin_projStep A₀ hli Z]
  have hrhs : ⟪Z - A₀, linearMatrix A v⟫_ℝ = ⟪v, projRhs A₀ A Z⟫_ℝ := by
    rw [linearMatrix_def, inner_sum, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [frobenius_inner_smul_right_real, projRhs_apply, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [hsplit, inner_sub_left, hgram, hrhs, sub_self]
/-- Pythagorean Frobenius identity for the affine projection `projStep A₀ A Z`. -/
theorem frobenius_norm_sq_sub_affineMatrix_eq (hli : LinearIndependent ℝ A)
    (Z : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin ℓ)) :
    ‖Z - affineMatrix A₀ A x‖ ^ 2 = ‖Z - affineMatrix A₀ A (projStep A₀ A Z)‖ ^ 2 +
      ‖affineMatrix A₀ A (projStep A₀ A Z) - affineMatrix A₀ A x‖ ^ 2 := by
  set xP := projStep A₀ A Z
  have hdecomp : Z - affineMatrix A₀ A x =
      (Z - affineMatrix A₀ A xP) + (affineMatrix A₀ A xP - affineMatrix A₀ A x) := by abel
  have horth : ⟪Z - affineMatrix A₀ A xP, affineMatrix A₀ A xP - affineMatrix A₀ A x⟫_ℝ = 0 := by
    rw [affineMatrix_sub_affineMatrix]
    exact frobenius_inner_sub_projStep_linearMatrix_eq_zero A₀ hli Z (xP - x)
  rw [hdecomp, norm_add_sq_real, horth]; ring
/-- `projStep A₀ A Z` minimizes `‖Z - A(x)‖` over `x : EuclideanSpace ℝ (Fin ℓ)`. -/
theorem frobenius_norm_sub_projStep_le (hli : LinearIndependent ℝ A)
    (Z : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin ℓ)) :
    ‖Z - affineMatrix A₀ A (projStep A₀ A Z)‖ ≤ ‖Z - affineMatrix A₀ A x‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [frobenius_norm_sq_sub_affineMatrix_eq A₀ hli Z x]
  linarith [sq_nonneg ‖affineMatrix A₀ A (projStep A₀ A Z) - affineMatrix A₀ A x‖]
/-- Strict uniqueness of the Frobenius projection minimizer `projStep A₀ A Z`. -/
theorem frobenius_norm_sub_projStep_lt_of_ne (hli : LinearIndependent ℝ A)
    (Z : Matrix (Fin n) (Fin n) ℝ) {x : EuclideanSpace ℝ (Fin ℓ)} (hx : x ≠ projStep A₀ A Z) :
    ‖Z - affineMatrix A₀ A (projStep A₀ A Z)‖ < ‖Z - affineMatrix A₀ A x‖ := by
  have hlin : linearMatrix A (projStep A₀ A Z - x) ≠ 0 :=
    mt (linearMatrix_eq_zero_iff hli _).mp (sub_ne_zero.mpr hx.symm)
  have hpos : 0 < ‖affineMatrix A₀ A (projStep A₀ A Z) - affineMatrix A₀ A x‖ ^ 2 := by
    rw [affineMatrix_sub_affineMatrix]; exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hlin)
  refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
  rw [frobenius_norm_sq_sub_affineMatrix_eq A₀ hli Z x]; linarith
end ProjectionOptimality

/-- Chen-Chu Frobenius descent `‖A(x') - Z'‖ ≤ ‖A(x') - Z‖ ∧ ‖A(x') - Z‖ ≤ ‖A(x) - Z‖`. -/
theorem chen_chu_descent {n ℓ m : ℕ} {A₀ : Matrix (Fin n) (Fin n) ℝ}
    {A : Fin ℓ → Matrix (Fin n) (Fin n) ℝ} (hA₀ : A₀.IsHermitian) (hA : ∀ i, (A i).IsHermitian)
    (hli : LinearIndependent ℝ A) (hmn : m ≤ n) (lamStar : Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin ℓ)) {ρ ρ' : Equiv.Perm (Fin n)} {Q Q' : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (hρ' : IsOptimalPerm hA₀ hA hmn lamStar
      (projStep A₀ A (liftMatrix (isHermitian_affineMatrix hA₀ hA x) hmn lamStar ρ Q)) ρ')
    (hQ' : IsOrderedEigenbasis
      (affineMatrix A₀ A
        (projStep A₀ A (liftMatrix (isHermitian_affineMatrix hA₀ hA x) hmn lamStar ρ Q)))
      (isHermitian_affineMatrix hA₀ hA
        (projStep A₀ A (liftMatrix (isHermitian_affineMatrix hA₀ hA x) hmn lamStar ρ Q))) ρ' Q') :
    let Z := liftMatrix (isHermitian_affineMatrix hA₀ hA x) hmn lamStar ρ Q
    let x' := projStep A₀ A Z
    let Z' := liftMatrix (isHermitian_affineMatrix hA₀ hA x') hmn lamStar ρ' Q'
    ‖affineMatrix A₀ A x' - Z'‖ ≤ ‖affineMatrix A₀ A x' - Z‖ ∧
      ‖affineMatrix A₀ A x' - Z‖ ≤ ‖affineMatrix A₀ A x - Z‖ := by
  dsimp only; set Z := liftMatrix (isHermitian_affineMatrix hA₀ hA x) hmn lamStar ρ Q
  refine ⟨frobenius_norm_sub_liftMatrix_le hA₀ hA hmn lamStar (projStep A₀ A Z)
    (liftMatrix_mem_spectralConstraintSet (isHermitian_affineMatrix hA₀ hA x) hmn lamStar ρ hQ)
    hρ' hQ', ?_⟩
  rw [norm_sub_rev _ Z, norm_sub_rev _ Z]; exact frobenius_norm_sub_projStep_le A₀ hli Z x

section Jacobian
variable {n ℓ m : ℕ} (A : Fin ℓ → Matrix (Fin n) (Fin n) ℝ) (Q₁ : Matrix (Fin n) (Fin m) ℝ)
/-- Residual Jacobian `J_r ∈ Matrix (Fin m) (Fin ℓ) ℝ` with `(J_r)_{i, j} = ⟪q_i, A_j q_i⟫_ℝ`. -/
noncomputable def jacobianMatrix : Matrix (Fin m) (Fin ℓ) ℝ :=
  Matrix.of fun i j ↦ ⟪colVec Q₁ i, (A j).toEuclideanLin (colVec Q₁ i)⟫_ℝ
theorem jacobianMatrix_def :
    jacobianMatrix A Q₁ = Matrix.of fun i j ↦ ⟪colVec Q₁ i, (A j).toEuclideanLin (colVec Q₁ i)⟫_ℝ :=
  rfl
@[simp, grind =] theorem jacobianMatrix_apply (i : Fin m) (j : Fin ℓ) :
    jacobianMatrix A Q₁ i j = ⟪colVec Q₁ i, (A j).toEuclideanLin (colVec Q₁ i)⟫_ℝ := rfl
/-- Entry `(i, j)` of `jacobianMatrix A Q₁` equals `(Q₁ᵀ * A j * Q₁) i i`. -/
theorem jacobianMatrix_apply_eq_diag (i : Fin m) (j : Fin ℓ) :
    jacobianMatrix A Q₁ i j = (Q₁ᵀ * A j * Q₁) i i := by
  have h1 : jacobianMatrix A Q₁ i j = ∑ r : Fin n, Q₁ r i * ∑ s : Fin n, A j r s * Q₁ s i := by
    simp [jacobianMatrix_apply, PiLp.inner_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      mul_comm]
  have h2 : (Q₁ᵀ * A j * Q₁) i i = ∑ r : Fin n, Q₁ r i * ∑ s : Fin n, A j r s * Q₁ s i := by
    rw [Matrix.mul_assoc]; simp only [Matrix.mul_apply, Matrix.transpose_apply]
  exact h1.trans h2.symm
/-- Action of `jacobianMatrix A Q₁` on `v` yields `⟪q_i, (linearMatrix A v) q_i⟫_ℝ`. -/
theorem jacobianMatrix_toEuclideanLin_apply (v : EuclideanSpace ℝ (Fin ℓ)) (i : Fin m) :
    (jacobianMatrix A Q₁).toEuclideanLin v i =
      ⟪colVec Q₁ i, (linearMatrix A v).toEuclideanLin (colVec Q₁ i)⟫_ℝ := by
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, jacobianMatrix_apply,
    linearMatrix_def, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, inner_sum,
    real_inner_smul_right]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
private lemma frobenius_inner_mul_diagonal_transpose (d : Fin m → ℝ) (j : Fin ℓ) :
    ⟪Q₁ * Matrix.diagonal d * Q₁ᵀ, A j⟫_ℝ = ∑ i : Fin m, jacobianMatrix A Q₁ i j * d i := by
  rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial]
  have hsym : (Q₁ * Matrix.diagonal d * Q₁ᵀ)ᵀ = Q₁ * Matrix.diagonal d * Q₁ᵀ := by
    simp [Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc]
  have htr : (Q₁ * Matrix.diagonal d * Q₁ᵀ * A j).trace =
      (Matrix.diagonal d * (Q₁ᵀ * A j * Q₁)).trace := by
    calc (Q₁ * Matrix.diagonal d * Q₁ᵀ * A j).trace
        = (Q₁ * (Matrix.diagonal d * (Q₁ᵀ * A j))).trace := by simp only [Matrix.mul_assoc]
      _ = (Matrix.diagonal d * (Q₁ᵀ * A j) * Q₁).trace := Matrix.trace_mul_comm Q₁ _
      _ = (Matrix.diagonal d * (Q₁ᵀ * A j * Q₁)).trace := by simp only [Matrix.mul_assoc]
  rw [hsym, htr]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul, jacobianMatrix_apply_eq_diag]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
end Jacobian

section AlgGradAndIterates
variable {n ℓ : ℕ} {A₀ : Matrix (Fin n) (Fin n) ℝ} {A : Fin ℓ → Matrix (Fin n) (Fin n) ℝ}
  (hA₀ : A₀.IsHermitian) (hA : ∀ i, (A i).IsHermitian) {m : ℕ} (hmn : m ≤ n) (lamStar : Fin m → ℝ)
/-- Gradient vector `algGrad = J_rᵀ r(x, ρ) ∈ EuclideanSpace ℝ (Fin ℓ)`. -/
noncomputable def algGrad (x : EuclideanSpace ℝ (Fin ℓ)) (ρ : Equiv.Perm (Fin n))
    (Q₁ : Matrix (Fin n) (Fin m) ℝ) : EuclideanSpace ℝ (Fin ℓ) :=
  (jacobianMatrix A Q₁)ᵀ.toEuclideanLin (residual hA₀ hA hmn lamStar x ρ)
theorem algGrad_def (x : EuclideanSpace ℝ (Fin ℓ)) (ρ : Equiv.Perm (Fin n))
    (Q₁ : Matrix (Fin n) (Fin m) ℝ) : algGrad hA₀ hA hmn lamStar x ρ Q₁ =
      (jacobianMatrix A Q₁)ᵀ.toEuclideanLin (residual hA₀ hA hmn lamStar x ρ) := rfl
@[simp, grind =] theorem algGrad_apply (x : EuclideanSpace ℝ (Fin ℓ)) (ρ : Equiv.Perm (Fin n))
    (Q₁ : Matrix (Fin n) (Fin m) ℝ) (j : Fin ℓ) : algGrad hA₀ hA hmn lamStar x ρ Q₁ j =
      ∑ i : Fin m, jacobianMatrix A Q₁ i j * residual hA₀ hA hmn lamStar x ρ i := by
  simp [algGrad_def, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
/-- Single update step `x - B⁻¹ (J_rᵀ r)` of gradient-formulated Lift and Projection. -/
noncomputable def rgdLpStep (x : EuclideanSpace ℝ (Fin ℓ)) (ρ : Equiv.Perm (Fin n))
    (Q₁ : Matrix (Fin n) (Fin m) ℝ) : EuclideanSpace ℝ (Fin ℓ) :=
  x - (gramMatrix A)⁻¹.toEuclideanLin (algGrad hA₀ hA hmn lamStar x ρ Q₁)
theorem rgdLpStep_def (x : EuclideanSpace ℝ (Fin ℓ)) (ρ : Equiv.Perm (Fin n))
    (Q₁ : Matrix (Fin n) (Fin m) ℝ) : rgdLpStep hA₀ hA hmn lamStar x ρ Q₁ =
      x - (gramMatrix A)⁻¹.toEuclideanLin (algGrad hA₀ hA hmn lamStar x ρ Q₁) := rfl
/-- Identity `c = B x - J_rᵀ r` expressing `projRhs` at `liftMatrix` via `algGrad`. -/
theorem projRhs_liftMatrix_eq_sub_algGrad (x : EuclideanSpace ℝ (Fin ℓ)) (ρ : Equiv.Perm (Fin n))
    {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : IsOrderedEigenbasis (affineMatrix A₀ A x) (isHermitian_affineMatrix hA₀ hA x) ρ Q) :
    projRhs A₀ A (liftMatrix (isHermitian_affineMatrix hA₀ hA x) hmn lamStar ρ Q) =
      (gramMatrix A).toEuclideanLin x - algGrad hA₀ hA hmn lamStar x ρ (firstCols hmn Q) := by
  ext j; rw [projRhs_apply, liftMatrix_eq_sub hA₀ hA hmn lamStar x ρ hQ]
  have hsub : affineMatrix A₀ A x - firstCols hmn Q *
        Matrix.diagonal (fun i : Fin m ↦ residual hA₀ hA hmn lamStar x ρ i) *
        (firstCols hmn Q)ᵀ - A₀ = linearMatrix A x - firstCols hmn Q *
        Matrix.diagonal (fun i : Fin m ↦ residual hA₀ hA hmn lamStar x ρ i) *
        (firstCols hmn Q)ᵀ := by rw [affineMatrix_eq_add_linearMatrix]; abel
  rw [hsub, inner_sub_left, PiLp.sub_apply, algGrad_apply, frobenius_inner_mul_diagonal_transpose]
  congr 1; rw [linearMatrix_def, sum_inner]
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, gramMatrix_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.frobenius_inner_smul_left, conj_trivial, real_inner_comm (A j) (A i), mul_comm]
/-- Iterate sequence `x^0, x^1, ...` produced by the Lift and Projection algorithm from `x₀`. -/
noncomputable def lpIterate (x₀ : EuclideanSpace ℝ (Fin ℓ)) : ℕ → EuclideanSpace ℝ (Fin ℓ)
  | 0 => x₀
  | k + 1 =>
      let xk := lpIterate x₀ k
      let ρk := optimalPerm hA₀ hA hmn lamStar xk
      projStep A₀ A (liftMatrix (isHermitian_affineMatrix hA₀ hA xk) hmn lamStar ρk
        (orderedEigenbasis (affineMatrix A₀ A xk) (isHermitian_affineMatrix hA₀ hA xk) ρk))
@[simp, grind =] theorem lpIterate_zero (x₀ : EuclideanSpace ℝ (Fin ℓ)) :
    lpIterate hA₀ hA hmn lamStar x₀ 0 = x₀ := rfl
theorem lpIterate_succ (x₀ : EuclideanSpace ℝ (Fin ℓ)) (k : ℕ) :
    lpIterate hA₀ hA hmn lamStar x₀ (k + 1) =
      let xk := lpIterate hA₀ hA hmn lamStar x₀ k
      let ρk := optimalPerm hA₀ hA hmn lamStar xk
      projStep A₀ A (liftMatrix (isHermitian_affineMatrix hA₀ hA xk) hmn lamStar ρk
        (orderedEigenbasis (affineMatrix A₀ A xk) (isHermitian_affineMatrix hA₀ hA xk) ρk)) := rfl
/-- Iterate sequence `x^0, x^1, ...` of gradient-formulated Lift and Projection from `x₀`. -/
noncomputable def rgdLpIterate (x₀ : EuclideanSpace ℝ (Fin ℓ)) : ℕ → EuclideanSpace ℝ (Fin ℓ)
  | 0 => x₀
  | k + 1 =>
      let xk := rgdLpIterate x₀ k
      let ρk := optimalPerm hA₀ hA hmn lamStar xk
      rgdLpStep hA₀ hA hmn lamStar xk ρk (firstCols hmn
        (orderedEigenbasis (affineMatrix A₀ A xk) (isHermitian_affineMatrix hA₀ hA xk) ρk))
@[simp, grind =] theorem rgdLpIterate_zero (x₀ : EuclideanSpace ℝ (Fin ℓ)) :
    rgdLpIterate hA₀ hA hmn lamStar x₀ 0 = x₀ := rfl
theorem rgdLpIterate_succ (x₀ : EuclideanSpace ℝ (Fin ℓ)) (k : ℕ) :
    rgdLpIterate hA₀ hA hmn lamStar x₀ (k + 1) =
      let xk := rgdLpIterate hA₀ hA hmn lamStar x₀ k
      let ρk := optimalPerm hA₀ hA hmn lamStar xk
      rgdLpStep hA₀ hA hmn lamStar xk ρk (firstCols hmn
        (orderedEigenbasis (affineMatrix A₀ A xk) (isHermitian_affineMatrix hA₀ hA xk) ρk)) := rfl
end AlgGradAndIterates

section AlgEquivTheorems
variable {n ℓ : ℕ} {A₀ : Matrix (Fin n) (Fin n) ℝ} {A : Fin ℓ → Matrix (Fin n) (Fin n) ℝ}
  (hA₀ : A₀.IsHermitian) (hA : ∀ i, (A i).IsHermitian)
/-- One-step equivalence of Lift and Projection (`projStep ∘ liftMatrix`) and `rgdLpStep`. -/
theorem projStep_liftMatrix_eq_rgdLpStep (hli : LinearIndependent ℝ A) {m : ℕ} (hmn : m ≤ n)
    (lamStar : Fin m → ℝ) (x : EuclideanSpace ℝ (Fin ℓ)) (ρ : Equiv.Perm (Fin n))
    {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : IsOrderedEigenbasis (affineMatrix A₀ A x) (isHermitian_affineMatrix hA₀ hA x) ρ Q) :
    projStep A₀ A (liftMatrix (isHermitian_affineMatrix hA₀ hA x) hmn lamStar ρ Q) =
      rgdLpStep hA₀ hA hmn lamStar x ρ (firstCols hmn Q) := by
  rw [projStep_def, projRhs_liftMatrix_eq_sub_algGrad hA₀ hA hmn lamStar x ρ hQ, map_sub,
    rgdLpStep_def]; congr 1
  change (Matrix.toLpLin 2 2 (gramMatrix A)⁻¹ ∘ₗ Matrix.toLpLin 2 2 (gramMatrix A)) x = x
  rw [← Matrix.toLpLin_mul_same, Matrix.nonsing_inv_mul _ (isUnit_det_gramMatrix hli),
    Matrix.toLpLin_one, LinearMap.id_apply]
/-- Under `LinearIndependent ℝ A`, `lpIterate` and `rgdLpIterate` produce identical iterates. -/
theorem lpIterate_eq_rgdLpIterate (hli : LinearIndependent ℝ A) {m : ℕ} (hmn : m ≤ n)
    (lamStar : Fin m → ℝ) (x₀ : EuclideanSpace ℝ (Fin ℓ)) (k : ℕ) :
    lpIterate hA₀ hA hmn lamStar x₀ k = rgdLpIterate hA₀ hA hmn lamStar x₀ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [lpIterate_succ, rgdLpIterate_succ]; dsimp only; rw [ih]
    set xk := rgdLpIterate hA₀ hA hmn lamStar x₀ k
    set ρk := optimalPerm hA₀ hA hmn lamStar xk
    exact projStep_liftMatrix_eq_rgdLpStep hA₀ hA hli hmn lamStar xk ρk
      (isOrderedEigenbasis_orderedEigenbasis
        (affineMatrix A₀ A xk) (isHermitian_affineMatrix hA₀ hA xk) ρk)
/-- Monotonicity of `reducedObjective` along `lpIterate` iterates. -/
theorem reducedObjective_lpIterate_succ_le (hli : LinearIndependent ℝ A) {m : ℕ} (hmn : m ≤ n)
    (lamStar : Fin m → ℝ) (x₀ : EuclideanSpace ℝ (Fin ℓ)) (k : ℕ) :
    reducedObjective hA₀ hA hmn lamStar (lpIterate hA₀ hA hmn lamStar x₀ (k + 1)) ≤
      reducedObjective hA₀ hA hmn lamStar (lpIterate hA₀ hA hmn lamStar x₀ k) := by
  rw [lpIterate_succ]; dsimp only
  set xk := lpIterate hA₀ hA hmn lamStar x₀ k
  set hAxk := isHermitian_affineMatrix hA₀ hA xk
  set ρk := optimalPerm hA₀ hA hmn lamStar xk
  have hQk := isOrderedEigenbasis_orderedEigenbasis (affineMatrix A₀ A xk) hAxk ρk
  have hρk := isOptimalPerm_optimalPerm hA₀ hA hmn lamStar xk
  set x' := projStep A₀ A (liftMatrix hAxk hmn lamStar ρk (orderedEigenbasis _ hAxk ρk))
  set ρ' := optimalPerm hA₀ hA hmn lamStar x'
  have hQ' := isOrderedEigenbasis_orderedEigenbasis
    (affineMatrix A₀ A x') (isHermitian_affineMatrix hA₀ hA x') ρ'
  have hρ' := isOptimalPerm_optimalPerm hA₀ hA hmn lamStar x'
  have hdesc := chen_chu_descent hA₀ hA hli hmn lamStar xk hQk.1 hρ' hQ'
  have hsq : 2 * objective hA₀ hA hmn lamStar x' ρ' ≤ 2 * objective hA₀ hA hmn lamStar xk ρk := by
    rw [← frobenius_norm_sq_sub_liftMatrix hA₀ hA hmn lamStar x' ρ' hQ',
      ← frobenius_norm_sq_sub_liftMatrix hA₀ hA hmn lamStar xk ρk hQk]
    exact pow_le_pow_left₀ (norm_nonneg _) (hdesc.1.trans hdesc.2) 2
  rw [← hρ'.objective_eq_reducedObjective, ← hρk.objective_eq_reducedObjective]; linarith
end AlgEquivTheorems

/-- Concrete `2 × 2` verification that the standing LSIEP hypotheses (`IsHermitian`,
`LinearIndependent ℝ A`, `m ≤ n`, `Monotone lamStar`) are inhabited with `gramMatrix = 5`. -/
theorem exists_fin_two_lsiep_witness :
    ∃ (A₀ : Matrix (Fin 2) (Fin 2) ℝ) (A : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ)
      (hA₀ : A₀.IsHermitian) (hA : ∀ i, (A i).IsHermitian) (lamStar : Fin 1 → ℝ),
      LinearIndependent ℝ A ∧ Monotone lamStar ∧ gramMatrix A 0 0 = 5 ∧
      ∀ (x₀ : EuclideanSpace ℝ (Fin 1)) (k : ℕ),
        lpIterate hA₀ hA (by decide : 1 ≤ 2) lamStar x₀ k =
          rgdLpIterate hA₀ hA (by decide : 1 ≤ 2) lamStar x₀ k := by
  let A : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ Matrix.diagonal ![1, 2]
  have hA : ∀ i, (A i).IsHermitian := fun _ ↦
    Matrix.isHermitian_iff_isSymm.mpr (Matrix.isSymm_diagonal _)
  have hli : LinearIndependent ℝ A := Fintype.linearIndependent_iff.mpr fun g hg i ↦ by
    fin_cases i; simpa [A] using congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) hg
  have hgram : gramMatrix A 0 0 = 5 := by
    rw [gramMatrix_apply, Matrix.frobenius_real_inner_eq_sum_mul]; simp [A, Fin.sum_univ_two]
    norm_num
  exact ⟨0, A, Matrix.isHermitian_zero, hA, fun _ ↦ 1, hli, monotone_const, hgram,
    lpIterate_eq_rgdLpIterate Matrix.isHermitian_zero hA hli (by decide) (fun _ ↦ 1)⟩
end Papers.arxiv_2504_07809
