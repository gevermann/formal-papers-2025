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

public import Papers.arxiv_2504_07809.LiftProjection

import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Global Convergence, Loewner Hessian Bounds, and Numerical Examples for RGD LP

Sections 4 and 5 of Bloor Riley, Webb, and Baker (`arXiv:2504.07809v1`): quadratic form
expansions for the truncated and full objective Hessians `H_F`, the Loewner dominance
`B - H_F ≥ 0` over the Frobenius Gram matrix `B`, unconditional quantitative descent, strict
descent at non-stationary points, doubled-step descent, asymptotic gradient convergence
`∇F(x^k) → 0`, the `RGD LP Min` specialization (`ρ = id`), and the symmetric Toeplitz band
basis example.

## Main declarations

- `truncObjectiveHessian`, `fullObjectiveHessian`, `isSymm_truncObjectiveHessian`,
  `isSymm_fullObjectiveHessian`, `inner_truncObjectiveHessian_self_eq`,
  `inner_fullObjectiveHessian_self_eq`: truncated and full objective Hessians and quadratic forms.
- `sum_inner_colVec_linearMatrix_sq`, `posSemidef_gramMatrix_sub_truncObjectiveHessian`,
  `posSemidef_gramMatrix_sub_fullObjectiveHessian`: Loewner order `B - H_F ≥ 0`.
- `descent_of_quadratic_hessian_bound`, `strict_descent_of_gradient_ne_zero`,
  `doubled_step_descent`, `sum_gradient_gram_inv_le`, `tendsto_gradient_eq_zero_of_descent`:
  quantitative decrease, doubled-step descent, and asymptotic stationarity.
- `rgdLpMinStep`, `rgdLpMinIterate`, `isOptimalPerm_refl_of_eq`,
  `rgdLpMinIterate_eq_rgdLpIterate_of_strictMono`,
  `not_posSemidef_gramMatrix_sub_fullObjectiveHessian_of_fixed_perm`,
  `truncObjectiveHessian_ne_fullObjectiveHessian_witness`, `toeplitzBandBasis`,
  `isHermitian_toeplitzBandBasis`, `linearIndependent_toeplitzBandBasis`,
  `gramMatrix_toeplitzBandBasis_apply`, `exists_toeplitz_lsiep_witness`: Section 5 algorithms,
  sharpness witnesses, and symmetric Toeplitz example.

## Source correspondence

- `\eqref{eqn:Hessian}`: `truncObjectiveHessian`, `fullObjectiveHessian`,
  `inner_truncObjectiveHessian_self_eq`, `inner_fullObjectiveHessian_self_eq`.
- `\label{Lem. B-H_F posdef}`: `sum_inner_colVec_linearMatrix_sq`,
  `posSemidef_gramMatrix_sub_truncObjectiveHessian`,
  `posSemidef_gramMatrix_sub_fullObjectiveHessian`.
- `\label{thrm. Global convergence of RGD LP}`: `descent_of_quadratic_hessian_bound`,
  `strict_descent_of_gradient_ne_zero`, `sum_gradient_gram_inv_le`,
  `tendsto_gradient_eq_zero_of_descent`.
- Section 4 Corollary (`main.tex:503`): `doubled_step_descent`.
- `\label{sec. Numerical Experiments}` (`main.tex:526`, `main.tex:576`): `rgdLpMinStep`,
  `rgdLpMinIterate`, `isOptimalPerm_refl_of_eq`, `rgdLpMinIterate_eq_rgdLpIterate_of_strictMono`,
  `not_posSemidef_gramMatrix_sub_fullObjectiveHessian_of_fixed_perm`.
- `\label{Ex. toeplitz}`: `toeplitzBandBasis`, `isHermitian_toeplitzBandBasis`,
  `linearIndependent_toeplitzBandBasis`, `gramMatrix_toeplitzBandBasis_apply`,
  `exists_toeplitz_lsiep_witness`.

## Formalization Notes

- Displayed Hessian (`\eqref{eqn:Hessian}`): sums `t` only over `1 ≤ t ≤ m`
  (`truncObjectiveHessian`), omitting the `m < t ≤ n` curvature terms of the true objective
  Hessian (`fullObjectiveHessian`) when `m < n`; see
  `truncObjectiveHessian_ne_fullObjectiveHessian_witness`.
- `RGD LP Min`: when `m < n` and `ρ = 1` is non-optimal,
  `B - H_F` need not be positive semidefinite; see
  `not_posSemidef_gramMatrix_sub_fullObjectiveHessian_of_fixed_perm`.
-/

@[expose] public section
open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace Topology
namespace Papers.arxiv_2504_07809

/-! ### Section 4: Truncated and Full Objective Hessians -/

section ObjectiveHessians
variable {n ℓ : ℕ} {A₀ : Matrix (Fin n) (Fin n) ℝ} {A : Fin ℓ → Matrix (Fin n) (Fin n) ℝ}
  (hA₀ : A₀.IsHermitian) (hA : ∀ i, (A i).IsHermitian) {m : ℕ} (hmn : m ≤ n)
  (lamStar : Fin m → ℝ)

/-- Truncated objective Hessian `H_F` from the displayed second-order formula
(`\eqref{eqn:Hessian}`), summing off-diagonal curvature terms over `t ∈ Finset.univ.erase k` in
`Fin m`. -/
noncomputable def truncObjectiveHessian (x : EuclideanSpace ℝ (Fin ℓ)) (ρ : Equiv.Perm (Fin n))
    (Q : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin ℓ) (Fin ℓ) ℝ :=
  let hAx := isHermitian_affineMatrix hA₀ hA x
  let Jr := jacobianMatrix A (firstCols hmn Q)
  let r := residual hA₀ hA hmn lamStar x ρ
  Jrᵀ * Jr + Matrix.of fun a b ↦ 2 * ∑ k : Fin m, r k * ∑ t ∈ Finset.univ.erase k,
    (⟪colVec Q (Fin.castLE hmn t), (A a).toEuclideanLin (colVec Q (Fin.castLE hmn k))⟫_ℝ *
      ⟪colVec Q (Fin.castLE hmn t), (A b).toEuclideanLin (colVec Q (Fin.castLE hmn k))⟫_ℝ) /
    (orderedEig hAx (ρ (Fin.castLE hmn k)) - orderedEig hAx (ρ (Fin.castLE hmn t)))

theorem truncObjectiveHessian_def (x : EuclideanSpace ℝ (Fin ℓ)) (ρ : Equiv.Perm (Fin n))
    (Q : Matrix (Fin n) (Fin n) ℝ) :
    truncObjectiveHessian hA₀ hA hmn lamStar x ρ Q =
      let hAx := isHermitian_affineMatrix hA₀ hA x
      let Jr := jacobianMatrix A (firstCols hmn Q)
      let r := residual hA₀ hA hmn lamStar x ρ
      Jrᵀ * Jr + Matrix.of fun a b ↦ 2 * ∑ k : Fin m, r k * ∑ t ∈ Finset.univ.erase k,
        (⟪colVec Q (Fin.castLE hmn t), (A a).toEuclideanLin (colVec Q (Fin.castLE hmn k))⟫_ℝ *
          ⟪colVec Q (Fin.castLE hmn t), (A b).toEuclideanLin (colVec Q (Fin.castLE hmn k))⟫_ℝ) /
        (orderedEig hAx (ρ (Fin.castLE hmn k)) - orderedEig hAx (ρ (Fin.castLE hmn t))) := rfl

@[simp, grind =] theorem truncObjectiveHessian_apply (x : EuclideanSpace ℝ (Fin ℓ))
    (ρ : Equiv.Perm (Fin n)) (Q : Matrix (Fin n) (Fin n) ℝ) (a b : Fin ℓ) :
    truncObjectiveHessian hA₀ hA hmn lamStar x ρ Q a b =
      ((jacobianMatrix A (firstCols hmn Q))ᵀ * jacobianMatrix A (firstCols hmn Q)) a b +
        2 * ∑ k : Fin m, residual hA₀ hA hmn lamStar x ρ k * ∑ t ∈ Finset.univ.erase k,
          (⟪colVec Q (Fin.castLE hmn t), (A a).toEuclideanLin (colVec Q (Fin.castLE hmn k))⟫_ℝ *
            ⟪colVec Q (Fin.castLE hmn t),
              (A b).toEuclideanLin (colVec Q (Fin.castLE hmn k))⟫_ℝ) /
          (orderedEig (isHermitian_affineMatrix hA₀ hA x) (ρ (Fin.castLE hmn k)) -
            orderedEig (isHermitian_affineMatrix hA₀ hA x) (ρ (Fin.castLE hmn t))) := rfl

/-- Full second derivative `H_F` of the LSIEP objective `F(x, ρ)` when `m ≤ n`, summing
off-diagonal curvature terms over all `t ∈ Finset.univ.erase (Fin.castLE hmn k)` in `Fin n`. -/
noncomputable def fullObjectiveHessian (x : EuclideanSpace ℝ (Fin ℓ)) (ρ : Equiv.Perm (Fin n))
    (Q : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin ℓ) (Fin ℓ) ℝ :=
  let hAx := isHermitian_affineMatrix hA₀ hA x
  let Jr := jacobianMatrix A (firstCols hmn Q)
  let r := residual hA₀ hA hmn lamStar x ρ
  Jrᵀ * Jr + Matrix.of fun a b ↦ 2 * ∑ k : Fin m, r k *
    ∑ t ∈ Finset.univ.erase (Fin.castLE hmn k),
      (⟪colVec Q t, (A a).toEuclideanLin (colVec Q (Fin.castLE hmn k))⟫_ℝ *
        ⟪colVec Q t, (A b).toEuclideanLin (colVec Q (Fin.castLE hmn k))⟫_ℝ) /
      (orderedEig hAx (ρ (Fin.castLE hmn k)) - orderedEig hAx (ρ t))

theorem fullObjectiveHessian_def (x : EuclideanSpace ℝ (Fin ℓ)) (ρ : Equiv.Perm (Fin n))
    (Q : Matrix (Fin n) (Fin n) ℝ) :
    fullObjectiveHessian hA₀ hA hmn lamStar x ρ Q =
      let hAx := isHermitian_affineMatrix hA₀ hA x
      let Jr := jacobianMatrix A (firstCols hmn Q)
      let r := residual hA₀ hA hmn lamStar x ρ
      Jrᵀ * Jr + Matrix.of fun a b ↦ 2 * ∑ k : Fin m, r k *
        ∑ t ∈ Finset.univ.erase (Fin.castLE hmn k),
          (⟪colVec Q t, (A a).toEuclideanLin (colVec Q (Fin.castLE hmn k))⟫_ℝ *
            ⟪colVec Q t, (A b).toEuclideanLin (colVec Q (Fin.castLE hmn k))⟫_ℝ) /
          (orderedEig hAx (ρ (Fin.castLE hmn k)) - orderedEig hAx (ρ t)) := rfl

@[simp, grind =] theorem fullObjectiveHessian_apply (x : EuclideanSpace ℝ (Fin ℓ))
    (ρ : Equiv.Perm (Fin n)) (Q : Matrix (Fin n) (Fin n) ℝ) (a b : Fin ℓ) :
    fullObjectiveHessian hA₀ hA hmn lamStar x ρ Q a b =
      ((jacobianMatrix A (firstCols hmn Q))ᵀ * jacobianMatrix A (firstCols hmn Q)) a b +
        2 * ∑ k : Fin m, residual hA₀ hA hmn lamStar x ρ k *
          ∑ t ∈ Finset.univ.erase (Fin.castLE hmn k),
            (⟪colVec Q t, (A a).toEuclideanLin (colVec Q (Fin.castLE hmn k))⟫_ℝ *
              ⟪colVec Q t, (A b).toEuclideanLin (colVec Q (Fin.castLE hmn k))⟫_ℝ) /
            (orderedEig (isHermitian_affineMatrix hA₀ hA x) (ρ (Fin.castLE hmn k)) -
              orderedEig (isHermitian_affineMatrix hA₀ hA x) (ρ t)) := rfl

/-- When `m = n`, `truncObjectiveHessian` and `fullObjectiveHessian` coincide identically. -/
theorem truncObjectiveHessian_eq_fullObjectiveHessian_of_eq (hnn : n ≤ n) (lamStar : Fin n → ℝ)
    (x : EuclideanSpace ℝ (Fin ℓ)) (ρ : Equiv.Perm (Fin n)) (Q : Matrix (Fin n) (Fin n) ℝ) :
    truncObjectiveHessian hA₀ hA hnn lamStar x ρ Q =
      fullObjectiveHessian hA₀ hA hnn lamStar x ρ Q := by
  ext a b
  simp

/-- The truncated objective Hessian `truncObjectiveHessian` is symmetric. -/
theorem isSymm_truncObjectiveHessian (x : EuclideanSpace ℝ (Fin ℓ)) (ρ : Equiv.Perm (Fin n))
    (Q : Matrix (Fin n) (Fin n) ℝ) :
    (truncObjectiveHessian hA₀ hA hmn lamStar x ρ Q).IsSymm := by
  ext a b
  rw [Matrix.transpose_apply, truncObjectiveHessian_apply, truncObjectiveHessian_apply]
  congr 1
  · simp only [Matrix.mul_apply, Matrix.transpose_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  · congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [mul_comm (⟪colVec Q _, (A b).toEuclideanLin _⟫_ℝ)]

/-- The full objective Hessian `fullObjectiveHessian` is symmetric. -/
theorem isSymm_fullObjectiveHessian (x : EuclideanSpace ℝ (Fin ℓ)) (ρ : Equiv.Perm (Fin n))
    (Q : Matrix (Fin n) (Fin n) ℝ) :
    (fullObjectiveHessian hA₀ hA hmn lamStar x ρ Q).IsSymm := by
  ext a b
  rw [Matrix.transpose_apply, fullObjectiveHessian_apply, fullObjectiveHessian_apply]
  congr 1
  · simp only [Matrix.mul_apply, Matrix.transpose_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  · congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [mul_comm (⟪colVec Q t, (A b).toEuclideanLin _⟫_ℝ)]

private lemma inner_transpose_mul_self_toEuclideanLin (Jr : Matrix (Fin m) (Fin ℓ) ℝ)
    (v : EuclideanSpace ℝ (Fin ℓ)) :
    ⟪v, (Jrᵀ * Jr).toEuclideanLin v⟫_ℝ = ‖Jr.toEuclideanLin v‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [PiLp.inner_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    Matrix.mul_apply, Matrix.transpose_apply, RCLike.inner_apply, conj_trivial]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  conv_lhs =>
    rw [Finset.sum_comm]
    arg 2; ext b
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun a _ ↦
    Finset.sum_congr rfl fun b _ ↦ by ring

private lemma inner_colVec_linearMatrix_eq_sum (A : Fin ℓ → Matrix (Fin n) (Fin n) ℝ)
    (u w : EuclideanSpace ℝ (Fin n)) (v : EuclideanSpace ℝ (Fin ℓ)) :
    ⟪u, (linearMatrix A v).toEuclideanLin w⟫_ℝ =
      ∑ a : Fin ℓ, v a * ⟪u, (A a).toEuclideanLin w⟫_ℝ := by
  have hlin : (linearMatrix A v).toEuclideanLin w =
      ∑ a : Fin ℓ, v a • (A a).toEuclideanLin w := by
    ext r
    simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul,
      linearMatrix_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hlin, inner_sum]
  exact Finset.sum_congr rfl fun a _ ↦ by rw [real_inner_smul_right]

private lemma sum_mul_inner_mul_inner_eq (A : Fin ℓ → Matrix (Fin n) (Fin n) ℝ)
    (u w : EuclideanSpace ℝ (Fin n)) (v : EuclideanSpace ℝ (Fin ℓ)) :
    ∑ a : Fin ℓ, (∑ b : Fin ℓ,
      (⟪u, (A a).toEuclideanLin w⟫_ℝ * ⟪u, (A b).toEuclideanLin w⟫_ℝ) * v.ofLp b) * v.ofLp a =
      ⟪u, (linearMatrix A v).toEuclideanLin w⟫_ℝ ^ 2 := by
  rw [sq, inner_colVec_linearMatrix_eq_sum]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring

private lemma inner_of_curvature_matrix {ι : Type*} (x : EuclideanSpace ℝ (Fin ℓ))
    (ρ : Equiv.Perm (Fin n)) (S : Fin m → Finset ι)
    (q : Fin m → ι → EuclideanSpace ℝ (Fin n)) (c : Fin m → ι → ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (v : EuclideanSpace ℝ (Fin ℓ)) :
    ⟪v, Matrix.toEuclideanLin (Matrix.of fun a b : Fin ℓ ↦
      2 * ∑ k : Fin m, residual hA₀ hA hmn lamStar x ρ k * ∑ t ∈ S k,
        (⟪q k t, (A a).toEuclideanLin (colVec Q (Fin.castLE hmn k))⟫_ℝ *
          ⟪q k t, (A b).toEuclideanLin (colVec Q (Fin.castLE hmn k))⟫_ℝ) / c k t) v⟫_ℝ =
      2 * ∑ k : Fin m, residual hA₀ hA hmn lamStar x ρ k * ∑ t ∈ S k,
        ⟪q k t, (linearMatrix A v).toEuclideanLin (colVec Q (Fin.castLE hmn k))⟫_ℝ ^ 2 /
          c k t := by
  conv_lhs => rw [PiLp.inner_apply, Matrix.toLpLin_apply]
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, RCLike.inner_apply, conj_trivial]
  simp_rw [Finset.mul_sum, Finset.sum_mul, div_eq_mul_inv]
  conv_lhs =>
    rw [Finset.sum_comm]; arg 2; ext b; rw [Finset.sum_comm]; arg 2; ext k; rw [Finset.sum_comm]
  conv_lhs =>
    rw [Finset.sum_comm]; arg 2; ext k; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
  have hinner_sq := sum_mul_inner_mul_inner_eq A (q k t) (colVec Q (Fin.castLE hmn k)) v
  calc ∑ b : Fin ℓ, ∑ a : Fin ℓ,
        2 * (residual hA₀ hA hmn lamStar x ρ k *
          ((⟪q k t, (A a).toEuclideanLin (colVec Q (Fin.castLE hmn k))⟫_ℝ *
            ⟪q k t, (A b).toEuclideanLin (colVec Q (Fin.castLE hmn k))⟫_ℝ) * (c k t)⁻¹)) *
        v.ofLp b * v.ofLp a
      = 2 * (residual hA₀ hA hmn lamStar x ρ k *
          ((∑ a : Fin ℓ, (∑ b : Fin ℓ,
            (⟪q k t, (A a).toEuclideanLin (colVec Q (Fin.castLE hmn k))⟫_ℝ *
              ⟪q k t, (A b).toEuclideanLin (colVec Q (Fin.castLE hmn k))⟫_ℝ) * v.ofLp b) *
            v.ofLp a) * (c k t)⁻¹)) := by
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
    _ = _ := by rw [hinner_sq]

private lemma inner_colVec_linearMatrix_symm (hA : ∀ i, (A i).IsHermitian)
    (v : EuclideanSpace ℝ (Fin ℓ)) (u w : EuclideanSpace ℝ (Fin n)) :
    ⟪u, (linearMatrix A v).toEuclideanLin w⟫_ℝ = ⟪w, (linearMatrix A v).toEuclideanLin u⟫_ℝ := by
  rw [real_inner_comm]
  exact Matrix.isSymmetric_toEuclideanLin_iff.mpr (isHermitian_linearMatrix hA v) w u

private lemma sum_offDiag_pair_fin {m : ℕ} (f : Fin m → Fin m → ℝ) :
    ∑ k : Fin m, ∑ t ∈ Finset.univ.erase k, f k t =
      ∑ k : Fin m, ∑ t ∈ Finset.univ.filter (fun t : Fin m ↦ t < k), (f k t + f t k) := by
  classical
  have herase : ∀ k : Fin m,
      ∑ t ∈ Finset.univ.erase k, f k t =
        (∑ t ∈ Finset.univ.filter (fun t : Fin m ↦ t < k), f k t) +
          ∑ t ∈ Finset.univ.filter (fun t : Fin m ↦ k < t), f k t := by
    intro k
    have hdisj : Disjoint (Finset.univ.filter (fun t : Fin m ↦ t < k))
        (Finset.univ.filter (fun t : Fin m ↦ k < t)) :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ lt_asymm h1 h2
    have hunion : Finset.univ.filter (fun t : Fin m ↦ t < k) ∪
        Finset.univ.filter (fun t : Fin m ↦ k < t) = Finset.univ.erase k := by
      ext t
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_erase, and_true]
      exact ⟨fun h ↦ h.elim ne_of_lt ne_of_gt, fun h ↦ lt_or_gt_of_ne h⟩
    rw [← hunion, Finset.sum_union hdisj]
  simp_rw [herase, Finset.sum_add_distrib]
  congr 1
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]

private lemma paired_curvature_coeff (lk lt lsk lst : ℝ) :
    (lk - lsk) / (lk - lt) + (lt - lst) / (lt - lk) =
      ((lk - lt) - (lsk - lst)) / (lk - lt) := by
  have hneg : lt - lk = -(lk - lt) := by ring
  rw [hneg, div_neg, ← sub_eq_add_neg, div_sub_div_same]
  congr 1; ring

private lemma sum_offDiag_curvature_eq (x : EuclideanSpace ℝ (Fin ℓ)) (ρ : Equiv.Perm (Fin n))
    (Q : Matrix (Fin n) (Fin n) ℝ) (v : EuclideanSpace ℝ (Fin ℓ)) :
    2 * ∑ k : Fin m, residual hA₀ hA hmn lamStar x ρ k * ∑ t ∈ Finset.univ.erase k,
        ⟪colVec Q (Fin.castLE hmn t),
          (linearMatrix A v).toEuclideanLin (colVec Q (Fin.castLE hmn k))⟫_ℝ ^ 2 /
        (orderedEig (isHermitian_affineMatrix hA₀ hA x) (ρ (Fin.castLE hmn k)) -
          orderedEig (isHermitian_affineMatrix hA₀ hA x) (ρ (Fin.castLE hmn t))) =
      2 * ∑ k : Fin m, ∑ t ∈ Finset.univ.filter (fun t : Fin m ↦ t < k),
        (((orderedEig (isHermitian_affineMatrix hA₀ hA x) (ρ (Fin.castLE hmn k)) -
            orderedEig (isHermitian_affineMatrix hA₀ hA x) (ρ (Fin.castLE hmn t))) -
          (lamStar k - lamStar t)) /
        (orderedEig (isHermitian_affineMatrix hA₀ hA x) (ρ (Fin.castLE hmn k)) -
          orderedEig (isHermitian_affineMatrix hA₀ hA x) (ρ (Fin.castLE hmn t)))) *
        ⟪colVec Q (Fin.castLE hmn t),
          (linearMatrix A v).toEuclideanLin (colVec Q (Fin.castLE hmn k))⟫_ℝ ^ 2 := by
  congr 1
  simp_rw [Finset.mul_sum]
  rw [sum_offDiag_pair_fin]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
  have hsym : ⟪colVec Q (Fin.castLE hmn k),
      (linearMatrix A v).toEuclideanLin (colVec Q (Fin.castLE hmn t))⟫_ℝ ^ 2 =
      ⟪colVec Q (Fin.castLE hmn t),
        (linearMatrix A v).toEuclideanLin (colVec Q (Fin.castLE hmn k))⟫_ℝ ^ 2 := by
    rw [inner_colVec_linearMatrix_symm hA]
  rw [hsym, residual_apply, residual_apply]
  have hcoeff := paired_curvature_coeff
    (orderedEig (isHermitian_affineMatrix hA₀ hA x) (ρ (Fin.castLE hmn k)))
    (orderedEig (isHermitian_affineMatrix hA₀ hA x) (ρ (Fin.castLE hmn t)))
    (lamStar k) (lamStar t)
  calc (orderedEig (isHermitian_affineMatrix hA₀ hA x) (ρ (Fin.castLE hmn k)) - lamStar k) *
        (⟪colVec Q (Fin.castLE hmn t),
            (linearMatrix A v).toEuclideanLin (colVec Q (Fin.castLE hmn k))⟫_ℝ ^ 2 /
          (orderedEig (isHermitian_affineMatrix hA₀ hA x) (ρ (Fin.castLE hmn k)) -
            orderedEig (isHermitian_affineMatrix hA₀ hA x) (ρ (Fin.castLE hmn t)))) +
      (orderedEig (isHermitian_affineMatrix hA₀ hA x) (ρ (Fin.castLE hmn t)) - lamStar t) *
        (⟪colVec Q (Fin.castLE hmn t),
            (linearMatrix A v).toEuclideanLin (colVec Q (Fin.castLE hmn k))⟫_ℝ ^ 2 /
          (orderedEig (isHermitian_affineMatrix hA₀ hA x) (ρ (Fin.castLE hmn t)) -
            orderedEig (isHermitian_affineMatrix hA₀ hA x) (ρ (Fin.castLE hmn k))))
    _ = ((orderedEig (isHermitian_affineMatrix hA₀ hA x) (ρ (Fin.castLE hmn k)) - lamStar k) /
          (orderedEig (isHermitian_affineMatrix hA₀ hA x) (ρ (Fin.castLE hmn k)) -
            orderedEig (isHermitian_affineMatrix hA₀ hA x) (ρ (Fin.castLE hmn t))) +
        (orderedEig (isHermitian_affineMatrix hA₀ hA x) (ρ (Fin.castLE hmn t)) - lamStar t) /
          (orderedEig (isHermitian_affineMatrix hA₀ hA x) (ρ (Fin.castLE hmn t)) -
            orderedEig (isHermitian_affineMatrix hA₀ hA x) (ρ (Fin.castLE hmn k)))) *
          ⟪colVec Q (Fin.castLE hmn t),
            (linearMatrix A v).toEuclideanLin (colVec Q (Fin.castLE hmn k))⟫_ℝ ^ 2 := by ring
    _ = _ := by rw [hcoeff]

/-- Quadratic form expansion of `truncObjectiveHessian` along `v`. -/
theorem inner_truncObjectiveHessian_self_eq (x : EuclideanSpace ℝ (Fin ℓ))
    (ρ : Equiv.Perm (Fin n)) (Q : Matrix (Fin n) (Fin n) ℝ) (v : EuclideanSpace ℝ (Fin ℓ)) :
    ⟪v, (truncObjectiveHessian hA₀ hA hmn lamStar x ρ Q).toEuclideanLin v⟫_ℝ =
      ‖(jacobianMatrix A (firstCols hmn Q)).toEuclideanLin v‖ ^ 2 +
        2 * ∑ k : Fin m, ∑ t ∈ Finset.univ.filter (fun t : Fin m ↦ t < k),
          (((orderedEig (isHermitian_affineMatrix hA₀ hA x) (ρ (Fin.castLE hmn k)) -
              orderedEig (isHermitian_affineMatrix hA₀ hA x) (ρ (Fin.castLE hmn t))) -
            (lamStar k - lamStar t)) /
          (orderedEig (isHermitian_affineMatrix hA₀ hA x) (ρ (Fin.castLE hmn k)) -
            orderedEig (isHermitian_affineMatrix hA₀ hA x) (ρ (Fin.castLE hmn t)))) *
          ⟪colVec Q (Fin.castLE hmn t),
            (linearMatrix A v).toEuclideanLin (colVec Q (Fin.castLE hmn k))⟫_ℝ ^ 2 := by
  have hsplit : (truncObjectiveHessian hA₀ hA hmn lamStar x ρ Q).toEuclideanLin v =
      ((jacobianMatrix A (firstCols hmn Q))ᵀ *
        jacobianMatrix A (firstCols hmn Q)).toEuclideanLin v +
        Matrix.toEuclideanLin (Matrix.of fun a b : Fin ℓ ↦
          2 * ∑ k : Fin m, residual hA₀ hA hmn lamStar x ρ k * ∑ t ∈ Finset.univ.erase k,
            (⟪colVec Q (Fin.castLE hmn t),
                (A a).toEuclideanLin (colVec Q (Fin.castLE hmn k))⟫_ℝ *
              ⟪colVec Q (Fin.castLE hmn t),
                (A b).toEuclideanLin (colVec Q (Fin.castLE hmn k))⟫_ℝ) /
            (orderedEig (isHermitian_affineMatrix hA₀ hA x) (ρ (Fin.castLE hmn k)) -
              orderedEig (isHermitian_affineMatrix hA₀ hA x) (ρ (Fin.castLE hmn t)))) v := by
    ext a
    simp only [WithLp.ofLp_add, Pi.add_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      truncObjectiveHessian_apply, Matrix.of_apply, add_mul, Finset.sum_add_distrib]
  rw [hsplit, inner_add_right, inner_transpose_mul_self_toEuclideanLin,
    inner_of_curvature_matrix hA₀ hA hmn lamStar x ρ (fun k ↦ Finset.univ.erase k)
      (fun _ t ↦ colVec Q (Fin.castLE hmn t))
      (fun k t ↦ orderedEig (isHermitian_affineMatrix hA₀ hA x) (ρ (Fin.castLE hmn k)) -
        orderedEig (isHermitian_affineMatrix hA₀ hA x) (ρ (Fin.castLE hmn t))) Q v,
    sum_offDiag_curvature_eq]

/-- Quadratic form expansion of `fullObjectiveHessian` along `v`, splitting indices in `Fin n`
into matched pairs `t < k < m` and unmatched pairs `k < m ≤ t`. -/
theorem inner_fullObjectiveHessian_self_eq (x : EuclideanSpace ℝ (Fin ℓ))
    (ρ : Equiv.Perm (Fin n)) (Q : Matrix (Fin n) (Fin n) ℝ) (v : EuclideanSpace ℝ (Fin ℓ)) :
    ⟪v, (fullObjectiveHessian hA₀ hA hmn lamStar x ρ Q).toEuclideanLin v⟫_ℝ =
      ‖(jacobianMatrix A (firstCols hmn Q)).toEuclideanLin v‖ ^ 2 +
        2 * ∑ k : Fin m, ∑ t ∈ Finset.univ.filter (fun t : Fin m ↦ t < k),
          (((orderedEig (isHermitian_affineMatrix hA₀ hA x) (ρ (Fin.castLE hmn k)) -
              orderedEig (isHermitian_affineMatrix hA₀ hA x) (ρ (Fin.castLE hmn t))) -
            (lamStar k - lamStar t)) /
          (orderedEig (isHermitian_affineMatrix hA₀ hA x) (ρ (Fin.castLE hmn k)) -
            orderedEig (isHermitian_affineMatrix hA₀ hA x) (ρ (Fin.castLE hmn t)))) *
          ⟪colVec Q (Fin.castLE hmn t),
            (linearMatrix A v).toEuclideanLin (colVec Q (Fin.castLE hmn k))⟫_ℝ ^ 2 +
        2 * ∑ k : Fin m, ∑ t ∈ Finset.univ.filter (fun t : Fin n ↦ m ≤ t.1),
          ((orderedEig (isHermitian_affineMatrix hA₀ hA x) (ρ (Fin.castLE hmn k)) - lamStar k) /
          (orderedEig (isHermitian_affineMatrix hA₀ hA x) (ρ (Fin.castLE hmn k)) -
            orderedEig (isHermitian_affineMatrix hA₀ hA x) (ρ t))) *
          ⟪colVec Q t, (linearMatrix A v).toEuclideanLin (colVec Q (Fin.castLE hmn k))⟫_ℝ ^ 2 := by
  classical
  have hsplit : (fullObjectiveHessian hA₀ hA hmn lamStar x ρ Q).toEuclideanLin v =
      ((jacobianMatrix A (firstCols hmn Q))ᵀ *
        jacobianMatrix A (firstCols hmn Q)).toEuclideanLin v +
        Matrix.toEuclideanLin (Matrix.of fun a b : Fin ℓ ↦
          2 * ∑ k : Fin m, residual hA₀ hA hmn lamStar x ρ k *
            ∑ t ∈ Finset.univ.erase (Fin.castLE hmn k),
              (⟪colVec Q t, (A a).toEuclideanLin (colVec Q (Fin.castLE hmn k))⟫_ℝ *
                ⟪colVec Q t, (A b).toEuclideanLin (colVec Q (Fin.castLE hmn k))⟫_ℝ) /
              (orderedEig (isHermitian_affineMatrix hA₀ hA x) (ρ (Fin.castLE hmn k)) -
                orderedEig (isHermitian_affineMatrix hA₀ hA x) (ρ t))) v := by
    ext a
    simp only [WithLp.ofLp_add, Pi.add_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      fullObjectiveHessian_apply, Matrix.of_apply, add_mul, Finset.sum_add_distrib]
  rw [hsplit, inner_add_right, inner_transpose_mul_self_toEuclideanLin, add_assoc,
    inner_of_curvature_matrix hA₀ hA hmn lamStar x ρ
      (fun k ↦ Finset.univ.erase (Fin.castLE hmn k)) (fun _ t ↦ colVec Q t)
      (fun k t ↦ orderedEig (isHermitian_affineMatrix hA₀ hA x) (ρ (Fin.castLE hmn k)) -
        orderedEig (isHermitian_affineMatrix hA₀ hA x) (ρ t)) Q v]
  congr 1
  have hpart : ∀ k : Fin m,
      ∑ t ∈ Finset.univ.erase (Fin.castLE hmn k),
          ⟪colVec Q t, (linearMatrix A v).toEuclideanLin (colVec Q (Fin.castLE hmn k))⟫_ℝ ^ 2 /
          (orderedEig (isHermitian_affineMatrix hA₀ hA x) (ρ (Fin.castLE hmn k)) -
            orderedEig (isHermitian_affineMatrix hA₀ hA x) (ρ t)) =
        (∑ t ∈ Finset.univ.erase k,
          ⟪colVec Q (Fin.castLE hmn t),
              (linearMatrix A v).toEuclideanLin (colVec Q (Fin.castLE hmn k))⟫_ℝ ^ 2 /
            (orderedEig (isHermitian_affineMatrix hA₀ hA x) (ρ (Fin.castLE hmn k)) -
              orderedEig (isHermitian_affineMatrix hA₀ hA x) (ρ (Fin.castLE hmn t)))) +
        ∑ t ∈ Finset.univ.filter (fun t : Fin n ↦ m ≤ t.1),
          ⟪colVec Q t, (linearMatrix A v).toEuclideanLin (colVec Q (Fin.castLE hmn k))⟫_ℝ ^ 2 /
          (orderedEig (isHermitian_affineMatrix hA₀ hA x) (ρ (Fin.castLE hmn k)) -
            orderedEig (isHermitian_affineMatrix hA₀ hA x) (ρ t)) := by
    intro k
    set S₁ := Finset.univ.filter (fun t : Fin n ↦ t ≠ Fin.castLE hmn k ∧ t.1 < m)
    set S₂ := Finset.univ.filter (fun t : Fin n ↦ m ≤ t.1)
    have hdisj : Disjoint S₁ S₂ := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ not_lt_of_ge h2 h1.2
    have hunion : S₁ ∪ S₂ = Finset.univ.erase (Fin.castLE hmn k) := by
      ext t
      simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_erase, and_true]
      refine ⟨fun h ↦ h.elim And.left fun hge heq ↦ ?_, fun hne ↦ ?_⟩
      · have hval := congrArg Fin.val heq; simp only [Fin.val_castLE] at hval; omega
      · by_cases hlt : t.1 < m
        · exact Or.inl ⟨hne, hlt⟩
        · exact Or.inr (not_lt.mp hlt)
    rw [← hunion, Finset.sum_union hdisj]
    congr 1
    refine Finset.sum_bij (fun (t : Fin n) (ht : t ∈ S₁) ↦
        (⟨t.1, (Finset.mem_filter.mp ht).2.2⟩ : Fin m)) ?_ ?_ ?_ ?_
    · intro t ht
      simp only [Finset.mem_erase, Finset.mem_univ, and_true]
      intro heq
      apply (Finset.mem_filter.mp ht).2.1
      exact Fin.ext (by simpa using congrArg Fin.val heq)
    · intro t₁ _ t₂ _ heq
      exact Fin.ext (by simpa using congrArg Fin.val heq)
    · intro t' ht'
      refine ⟨Fin.castLE hmn t', Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, t'.2⟩,
        Fin.ext rfl⟩
      intro heq
      exact (Finset.mem_erase.mp ht').1 (Fin.castLE_injective hmn heq)
    · intro t ht
      have hcast : Fin.castLE hmn (⟨t.1, (Finset.mem_filter.mp ht).2.2⟩ : Fin m) = t :=
        Fin.ext rfl
      rw [hcast]
  simp_rw [hpart, mul_add, Finset.sum_add_distrib, mul_add]
  congr 1
  · exact sum_offDiag_curvature_eq hA₀ hA hmn lamStar x ρ Q v
  · congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [residual_apply]; ring
end ObjectiveHessians

/-! ### Section 4: Lemma 4.1 (`B - H_F ≥ 0` in the Loewner Order) -/

section LoewnerBound
variable {n ℓ : ℕ} {A₀ : Matrix (Fin n) (Fin n) ℝ} {A : Fin ℓ → Matrix (Fin n) (Fin n) ℝ}

private lemma sum_inner_orthonormalBasis_sq
    (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    (w : EuclideanSpace ℝ (Fin n)) :
    ∑ j : Fin n, ⟪b j, w⟫_ℝ ^ 2 = ‖w‖ ^ 2 := by
  have hnorm : ‖b.repr w‖ ^ 2 = ‖w‖ ^ 2 := by rw [b.repr.norm_map]
  rw [← hnorm, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [OrthonormalBasis.repr_apply_apply, Real.norm_eq_abs, sq_abs]

/-- Orthonormal Frobenius identity `∑_{j, i} ⟪q_j, Ã(v) q_i⟫² = vᵀ B v` for an eigenbasis `Q`. -/
theorem sum_inner_colVec_linearMatrix_sq
    {hA₀ : A₀.IsHermitian} {hA : ∀ i, (A i).IsHermitian}
    {x : EuclideanSpace ℝ (Fin ℓ)} {ρ : Equiv.Perm (Fin n)} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : IsOrderedEigenbasis (affineMatrix A₀ A x) (isHermitian_affineMatrix hA₀ hA x) ρ Q)
    (v : EuclideanSpace ℝ (Fin ℓ)) :
    ∑ j : Fin n, ∑ i : Fin n,
      ⟪colVec Q j, (linearMatrix A v).toEuclideanLin (colVec Q i)⟫_ℝ ^ 2 =
    ⟪v, (gramMatrix A).toEuclideanLin v⟫_ℝ := by
  set b := hQ.orthonormalBasis
  set M := linearMatrix A v
  have h1 : ∑ j : Fin n, ∑ i : Fin n, ⟪colVec Q j, M.toEuclideanLin (colVec Q i)⟫_ℝ ^ 2 =
      ∑ i : Fin n, ‖M.toEuclideanLin (b i)‖ ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hb : ∀ j : Fin n, ⟪colVec Q j, M.toEuclideanLin (colVec Q i)⟫_ℝ ^ 2 =
        ⟪b j, M.toEuclideanLin (b i)⟫_ℝ ^ 2 := fun j ↦ by simp [b]
    simp_rw [hb]
    exact sum_inner_orthonormalBasis_sq b (M.toEuclideanLin (b i))
  have h2 : ∑ i : Fin n, ‖M.toEuclideanLin (b i)‖ ^ 2 =
      ∑ r : Fin n, ∑ s : Fin n, M r s ^ 2 := by
    simp_rw [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hrow : ∀ i : Fin n, (M.toEuclideanLin (b i) r) ^ 2 =
        ⟪b i, WithLp.toLp 2 (M r)⟫_ℝ ^ 2 := fun i ↦ by
      simp [PiLp.inner_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    simp_rw [hrow]
    rw [sum_inner_orthonormalBasis_sq b (WithLp.toLp 2 (M r)), EuclideanSpace.norm_sq_eq]
    simp [Real.norm_eq_abs, sq_abs]
  rw [h1, h2, inner_gramMatrix_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    Matrix.frobenius_real_inner_eq_sum_mul]
  exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ sq (M r s)

private lemma sum_full_sq_decomposition
    (hA₀ : A₀.IsHermitian) (hA : ∀ i, (A i).IsHermitian) {m : ℕ} (hmn : m ≤ n)
    (x : EuclideanSpace ℝ (Fin ℓ)) (ρ : Equiv.Perm (Fin n)) {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : IsOrderedEigenbasis (affineMatrix A₀ A x) (isHermitian_affineMatrix hA₀ hA x) ρ Q)
    (v : EuclideanSpace ℝ (Fin ℓ)) :
    ⟪v, (gramMatrix A).toEuclideanLin v⟫_ℝ =
      ‖(jacobianMatrix A (firstCols hmn Q)).toEuclideanLin v‖ ^ 2 +
        2 * ∑ k : Fin m, ∑ t ∈ Finset.univ.filter (fun t : Fin m ↦ t < k),
          ⟪colVec Q (Fin.castLE hmn t),
            (linearMatrix A v).toEuclideanLin (colVec Q (Fin.castLE hmn k))⟫_ℝ ^ 2 +
        2 * ∑ k : Fin m, ∑ t ∈ Finset.univ.filter (fun t : Fin n ↦ m ≤ t.1),
          ⟪colVec Q t, (linearMatrix A v).toEuclideanLin (colVec Q (Fin.castLE hmn k))⟫_ℝ ^ 2 +
        ∑ t₁ ∈ Finset.univ.filter (fun t : Fin n ↦ m ≤ t.1),
          ∑ t₂ ∈ Finset.univ.filter (fun t : Fin n ↦ m ≤ t.1),
            ⟪colVec Q t₂, (linearMatrix A v).toEuclideanLin (colVec Q t₁)⟫_ℝ ^ 2 := by
  classical
  rw [← sum_inner_colVec_linearMatrix_sq (hA₀ := hA₀) (hA := hA) hQ v]
  set g : Fin n → Fin n → ℝ :=
    fun j i ↦ ⟪colVec Q j, (linearMatrix A v).toEuclideanLin (colVec Q i)⟫_ℝ ^ 2
  have hsplit_fin : ∀ f : Fin n → ℝ,
      ∑ j : Fin n, f j =
        (∑ k : Fin m, f (Fin.castLE hmn k)) +
          ∑ t ∈ Finset.univ.filter (fun t : Fin n ↦ m ≤ t.1), f t := by
    intro f
    set S₁ := Finset.univ.filter (fun t : Fin n ↦ t.1 < m)
    set S₂ := Finset.univ.filter (fun t : Fin n ↦ m ≤ t.1)
    have hdisj : Disjoint S₁ S₂ := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ not_lt_of_ge h2 h1
    have hunion : S₁ ∪ S₂ = Finset.univ := by
      ext t
      simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact lt_or_ge t.1 m
    rw [← hunion, Finset.sum_union hdisj]
    congr 1
    refine (Finset.sum_bij (fun (k : Fin m) _ ↦ Fin.castLE hmn k) ?_ ?_ ?_ ?_).symm
    · intro k _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩
    · intro k₁ _ k₂ _ heq; exact Fin.castLE_injective hmn heq
    · intro t ht
      exact ⟨⟨t.1, (Finset.mem_filter.mp ht).2⟩, Finset.mem_univ _, Fin.ext rfl⟩
    · intro _ _; rfl
  rw [Finset.sum_comm, hsplit_fin (fun i ↦ ∑ j : Fin n, g j i)]
  simp_rw [hsplit_fin (fun j ↦ g j _), Finset.sum_add_distrib]
  have hdiag : ∑ k : Fin m, g (Fin.castLE hmn k) (Fin.castLE hmn k) =
      ‖(jacobianMatrix A (firstCols hmn Q)).toEuclideanLin v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [jacobianMatrix_toEuclideanLin_apply, colVec_firstCols, Real.norm_eq_abs, sq_abs]
  have hoff : ∑ k : Fin m, ∑ l : Fin m, g (Fin.castLE hmn l) (Fin.castLE hmn k) =
      ‖(jacobianMatrix A (firstCols hmn Q)).toEuclideanLin v‖ ^ 2 +
        2 * ∑ k : Fin m, ∑ t ∈ Finset.univ.filter (fun t : Fin m ↦ t < k),
          g (Fin.castLE hmn t) (Fin.castLE hmn k) := by
    have herase : ∀ k : Fin m,
        ∑ l : Fin m, g (Fin.castLE hmn l) (Fin.castLE hmn k) =
          g (Fin.castLE hmn k) (Fin.castLE hmn k) +
            ∑ l ∈ Finset.univ.erase k, g (Fin.castLE hmn l) (Fin.castLE hmn k) := fun k ↦
      (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)).symm
    simp_rw [herase, Finset.sum_add_distrib]
    rw [hdiag, sum_offDiag_pair_fin]
    congr 1
    rw [two_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hsym : g (Fin.castLE hmn k) (Fin.castLE hmn t) =
        g (Fin.castLE hmn t) (Fin.castLE hmn k) := by
      dsimp [g]; rw [inner_colVec_linearMatrix_symm hA]
    rw [hsym]
  have hcross : ∑ t ∈ Finset.univ.filter (fun t : Fin n ↦ m ≤ t.1),
        ∑ k : Fin m, g (Fin.castLE hmn k) t =
      ∑ k : Fin m, ∑ t ∈ Finset.univ.filter (fun t : Fin n ↦ m ≤ t.1),
        g t (Fin.castLE hmn k) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
    dsimp [g]; rw [inner_colVec_linearMatrix_symm hA]
  rw [hoff, hcross]; ring

private lemma sub_div_le_one_of_nonneg {d ds : ℝ} (hd : 0 ≤ d) (hds : 0 ≤ ds) :
    (d - ds) / d ≤ 1 := by
  rcases eq_or_lt_of_le hd with rfl | hpos
  · simp
  · rw [div_le_one hpos]; linarith

/-- Lemma 4.1 for the truncated objective Hessian: when both
`lamStar` and the matched eigenvalues of `A(x)` are sorted in nondecreasing order, `B - H_F` is
positive semidefinite. -/
theorem posSemidef_gramMatrix_sub_truncObjectiveHessian
    (hA₀ : A₀.IsHermitian) (hA : ∀ i, (A i).IsHermitian) {m : ℕ} (hmn : m ≤ n)
    {lamStar : Fin m → ℝ} (hlam : Monotone lamStar)
    {x : EuclideanSpace ℝ (Fin ℓ)} {ρ : Equiv.Perm (Fin n)} {Q : Matrix (Fin n) (Fin n) ℝ}
    (heig : Monotone (fun k : Fin m ↦
      orderedEig (isHermitian_affineMatrix hA₀ hA x) (ρ (Fin.castLE hmn k))))
    (hQ : IsOrderedEigenbasis (affineMatrix A₀ A x) (isHermitian_affineMatrix hA₀ hA x) ρ Q) :
    ((gramMatrix A) - truncObjectiveHessian hA₀ hA hmn lamStar x ρ Q).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_iff_isSymm.mpr
    ((isSymm_gramMatrix A).sub (isSymm_truncObjectiveHessian hA₀ hA hmn lamStar x ρ Q)),
    fun u ↦ ?_⟩
  set v : EuclideanSpace ℝ (Fin ℓ) := WithLp.toLp 2 u
  have hdot : star u ⬝ᵥ ((gramMatrix A) - truncObjectiveHessian hA₀ hA hmn lamStar x ρ Q) *ᵥ u =
      ⟪v, (gramMatrix A).toEuclideanLin v⟫_ℝ -
        ⟪v, (truncObjectiveHessian hA₀ hA hmn lamStar x ρ Q).toEuclideanLin v⟫_ℝ := by
    simp [v, PiLp.inner_apply, Matrix.toLpLin_apply, Matrix.sub_mulVec, dotProduct, mul_comm,
      mul_sub, Finset.sum_sub_distrib]
  rw [hdot, sub_nonneg, inner_truncObjectiveHessian_self_eq,
    sum_full_sq_decomposition hA₀ hA hmn x ρ hQ v]
  have hmatch :
      2 * ∑ k : Fin m, ∑ t ∈ Finset.univ.filter (fun t : Fin m ↦ t < k),
          (((orderedEig (isHermitian_affineMatrix hA₀ hA x) (ρ (Fin.castLE hmn k)) -
              orderedEig (isHermitian_affineMatrix hA₀ hA x) (ρ (Fin.castLE hmn t))) -
            (lamStar k - lamStar t)) /
          (orderedEig (isHermitian_affineMatrix hA₀ hA x) (ρ (Fin.castLE hmn k)) -
            orderedEig (isHermitian_affineMatrix hA₀ hA x) (ρ (Fin.castLE hmn t)))) *
          ⟪colVec Q (Fin.castLE hmn t),
            (linearMatrix A v).toEuclideanLin (colVec Q (Fin.castLE hmn k))⟫_ℝ ^ 2 ≤
        2 * ∑ k : Fin m, ∑ t ∈ Finset.univ.filter (fun t : Fin m ↦ t < k),
          ⟪colVec Q (Fin.castLE hmn t),
            (linearMatrix A v).toEuclideanLin (colVec Q (Fin.castLE hmn k))⟫_ℝ ^ 2 := by
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun t ht ↦ ?_)
      (by norm_num)
    have htk : t < k := (Finset.mem_filter.mp ht).2
    have hcoeff : ((orderedEig (isHermitian_affineMatrix hA₀ hA x) (ρ (Fin.castLE hmn k)) -
          orderedEig (isHermitian_affineMatrix hA₀ hA x) (ρ (Fin.castLE hmn t))) -
        (lamStar k - lamStar t)) /
      (orderedEig (isHermitian_affineMatrix hA₀ hA x) (ρ (Fin.castLE hmn k)) -
        orderedEig (isHermitian_affineMatrix hA₀ hA x) (ρ (Fin.castLE hmn t))) ≤ 1 :=
      sub_div_le_one_of_nonneg (sub_nonneg.mpr (heig htk.le)) (sub_nonneg.mpr (hlam htk.le))
    nlinarith [sq_nonneg ⟪colVec Q (Fin.castLE hmn t),
      (linearMatrix A v).toEuclideanLin (colVec Q (Fin.castLE hmn k))⟫_ℝ]
  have hrem1 : 0 ≤ 2 * ∑ k : Fin m, ∑ t ∈ Finset.univ.filter (fun t : Fin n ↦ m ≤ t.1),
      ⟪colVec Q t, (linearMatrix A v).toEuclideanLin (colVec Q (Fin.castLE hmn k))⟫_ℝ ^ 2 :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hrem2 : 0 ≤ ∑ t₁ ∈ Finset.univ.filter (fun t : Fin n ↦ m ≤ t.1),
      ∑ t₂ ∈ Finset.univ.filter (fun t : Fin n ↦ m ≤ t.1),
        ⟪colVec Q t₂, (linearMatrix A v).toEuclideanLin (colVec Q t₁)⟫_ℝ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  linarith

/-- Lemma 4.1 for the full objective Hessian: when `ρ` solves the
subordinate eigenvalue permutation problem (`IsOptimalPerm`) and `lamStar` is nondecreasing,
`B - H_F` is positive semidefinite. -/
theorem posSemidef_gramMatrix_sub_fullObjectiveHessian
    (hA₀ : A₀.IsHermitian) (hA : ∀ i, (A i).IsHermitian) {m : ℕ} (hmn : m ≤ n)
    {lamStar : Fin m → ℝ} (hlam : Monotone lamStar)
    {x : EuclideanSpace ℝ (Fin ℓ)} {ρ : Equiv.Perm (Fin n)} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hopt : IsOptimalPerm hA₀ hA hmn lamStar x ρ)
    (hQ : IsOrderedEigenbasis (affineMatrix A₀ A x) (isHermitian_affineMatrix hA₀ hA x) ρ Q) :
    ((gramMatrix A) - fullObjectiveHessian hA₀ hA hmn lamStar x ρ Q).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_iff_isSymm.mpr
    ((isSymm_gramMatrix A).sub (isSymm_fullObjectiveHessian hA₀ hA hmn lamStar x ρ Q)),
    fun u ↦ ?_⟩
  set v : EuclideanSpace ℝ (Fin ℓ) := WithLp.toLp 2 u
  have hdot : star u ⬝ᵥ ((gramMatrix A) - fullObjectiveHessian hA₀ hA hmn lamStar x ρ Q) *ᵥ u =
      ⟪v, (gramMatrix A).toEuclideanLin v⟫_ℝ -
        ⟪v, (fullObjectiveHessian hA₀ hA hmn lamStar x ρ Q).toEuclideanLin v⟫_ℝ := by
    simp [v, PiLp.inner_apply, Matrix.toLpLin_apply, Matrix.sub_mulVec, dotProduct, mul_comm,
      mul_sub, Finset.sum_sub_distrib]
  rw [hdot, sub_nonneg, inner_fullObjectiveHessian_self_eq,
    sum_full_sq_decomposition hA₀ hA hmn x ρ hQ v]
  have hmatch :
      2 * ∑ k : Fin m, ∑ t ∈ Finset.univ.filter (fun t : Fin m ↦ t < k),
          (((orderedEig (isHermitian_affineMatrix hA₀ hA x) (ρ (Fin.castLE hmn k)) -
              orderedEig (isHermitian_affineMatrix hA₀ hA x) (ρ (Fin.castLE hmn t))) -
            (lamStar k - lamStar t)) /
          (orderedEig (isHermitian_affineMatrix hA₀ hA x) (ρ (Fin.castLE hmn k)) -
            orderedEig (isHermitian_affineMatrix hA₀ hA x) (ρ (Fin.castLE hmn t)))) *
          ⟪colVec Q (Fin.castLE hmn t),
            (linearMatrix A v).toEuclideanLin (colVec Q (Fin.castLE hmn k))⟫_ℝ ^ 2 ≤
        2 * ∑ k : Fin m, ∑ t ∈ Finset.univ.filter (fun t : Fin m ↦ t < k),
          ⟪colVec Q (Fin.castLE hmn t),
            (linearMatrix A v).toEuclideanLin (colVec Q (Fin.castLE hmn k))⟫_ℝ ^ 2 := by
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun t ht ↦ ?_)
      (by norm_num)
    have htk : t < k := (Finset.mem_filter.mp ht).2
    have hdiv := hopt.div_orderedEig_sub_nonneg hlam htk
    have hcoeff : ((orderedEig (isHermitian_affineMatrix hA₀ hA x) (ρ (Fin.castLE hmn k)) -
          orderedEig (isHermitian_affineMatrix hA₀ hA x) (ρ (Fin.castLE hmn t))) -
        (lamStar k - lamStar t)) /
      (orderedEig (isHermitian_affineMatrix hA₀ hA x) (ρ (Fin.castLE hmn k)) -
        orderedEig (isHermitian_affineMatrix hA₀ hA x) (ρ (Fin.castLE hmn t))) ≤ 1 := by
      rcases eq_or_ne
        (orderedEig (isHermitian_affineMatrix hA₀ hA x) (ρ (Fin.castLE hmn k)))
        (orderedEig (isHermitian_affineMatrix hA₀ hA x) (ρ (Fin.castLE hmn t))) with heq | hne
      · simp [heq]
      · have hd : orderedEig (isHermitian_affineMatrix hA₀ hA x) (ρ (Fin.castLE hmn k)) -
            orderedEig (isHermitian_affineMatrix hA₀ hA x) (ρ (Fin.castLE hmn t)) ≠ 0 :=
          sub_ne_zero.mpr hne
        rw [sub_div, div_self hd]; linarith
    nlinarith [sq_nonneg ⟪colVec Q (Fin.castLE hmn t),
      (linearMatrix A v).toEuclideanLin (colVec Q (Fin.castLE hmn k))⟫_ℝ]
  have hunmatched :
      2 * ∑ k : Fin m, ∑ t ∈ Finset.univ.filter (fun t : Fin n ↦ m ≤ t.1),
          ((orderedEig (isHermitian_affineMatrix hA₀ hA x) (ρ (Fin.castLE hmn k)) - lamStar k) /
          (orderedEig (isHermitian_affineMatrix hA₀ hA x) (ρ (Fin.castLE hmn k)) -
            orderedEig (isHermitian_affineMatrix hA₀ hA x) (ρ t))) *
          ⟪colVec Q t, (linearMatrix A v).toEuclideanLin (colVec Q (Fin.castLE hmn k))⟫_ℝ ^ 2 ≤
        2 * ∑ k : Fin m, ∑ t ∈ Finset.univ.filter (fun t : Fin n ↦ m ≤ t.1),
          ⟪colVec Q t, (linearMatrix A v).toEuclideanLin (colVec Q (Fin.castLE hmn k))⟫_ℝ ^ 2 := by
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun t ht ↦ ?_)
      (by norm_num)
    have htm : m ≤ t.1 := (Finset.mem_filter.mp ht).2
    have hcoeff : (orderedEig (isHermitian_affineMatrix hA₀ hA x) (ρ (Fin.castLE hmn k)) -
        lamStar k) /
      (orderedEig (isHermitian_affineMatrix hA₀ hA x) (ρ (Fin.castLE hmn k)) -
        orderedEig (isHermitian_affineMatrix hA₀ hA x) (ρ t)) ≤ 1 := by
      rcases eq_or_ne
        (orderedEig (isHermitian_affineMatrix hA₀ hA x) (ρ (Fin.castLE hmn k)))
        (orderedEig (isHermitian_affineMatrix hA₀ hA x) (ρ t)) with heq | hne
      · simp [heq]
      · linarith [hopt.div_sub_unmatched_le_half k htm hne]
    nlinarith [sq_nonneg ⟪colVec Q t,
      (linearMatrix A v).toEuclideanLin (colVec Q (Fin.castLE hmn k))⟫_ℝ]
  have hrem : 0 ≤ ∑ t₁ ∈ Finset.univ.filter (fun t : Fin n ↦ m ≤ t.1),
      ∑ t₂ ∈ Finset.univ.filter (fun t : Fin n ↦ m ≤ t.1),
        ⟪colVec Q t₂, (linearMatrix A v).toEuclideanLin (colVec Q t₁)⟫_ℝ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  linarith
end LoewnerBound

/-! ### Section 4: Global Convergence, Quantitative Descent, and Asymptotic Stationarity -/

section GlobalConvergence
variable {n ℓ : ℕ} {A : Fin ℓ → Matrix (Fin n) (Fin n) ℝ}

private lemma gramMatrix_toEuclideanLin_inv (hli : LinearIndependent ℝ A)
    (v : EuclideanSpace ℝ (Fin ℓ)) :
    (gramMatrix A).toEuclideanLin ((gramMatrix A)⁻¹.toEuclideanLin v) = v := by
  change (Matrix.toLpLin 2 2 (gramMatrix A) ∘ₗ Matrix.toLpLin 2 2 (gramMatrix A)⁻¹) v = v
  rw [← Matrix.toLpLin_mul_same, Matrix.mul_nonsing_inv _ (isUnit_det_gramMatrix hli),
    Matrix.toLpLin_one, LinearMap.id_apply]

private lemma inner_gramMatrix_symm (u v : EuclideanSpace ℝ (Fin ℓ)) :
    ⟪u, (gramMatrix A).toEuclideanLin v⟫_ℝ = ⟪(gramMatrix A).toEuclideanLin u, v⟫_ℝ :=
  (Matrix.isSymmetric_toEuclideanLin_iff.mpr (isHermitian_gramMatrix A) u v).symm

private lemma inner_gramMatrix_inv_symm (hli : LinearIndependent ℝ A)
    (u v : EuclideanSpace ℝ (Fin ℓ)) :
    ⟪u, (gramMatrix A)⁻¹.toEuclideanLin v⟫_ℝ = ⟪(gramMatrix A)⁻¹.toEuclideanLin u, v⟫_ℝ :=
  (Matrix.isSymmetric_toEuclideanLin_iff.mpr (posDef_gramMatrix_inv hli).isHermitian u v).symm

private lemma inner_toEuclideanLin_le_gramMatrix_of_posSemidef {H : Matrix (Fin ℓ) (Fin ℓ) ℝ}
    (hH : ((gramMatrix A) - H).PosSemidef) (p : EuclideanSpace ℝ (Fin ℓ)) :
    ⟪p, H.toEuclideanLin p⟫_ℝ ≤ ⟪p, (gramMatrix A).toEuclideanLin p⟫_ℝ := by
  have hnonneg := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hH).2 (WithLp.ofLp p)
  have hdot : star (WithLp.ofLp p) ⬝ᵥ ((gramMatrix A) - H) *ᵥ (WithLp.ofLp p) =
      ⟪p, (gramMatrix A).toEuclideanLin p⟫_ℝ - ⟪p, H.toEuclideanLin p⟫_ℝ := by
    simp [PiLp.inner_apply, Matrix.toLpLin_apply, Matrix.sub_apply, Matrix.mulVec, dotProduct,
      mul_comm, mul_sub, Finset.sum_sub_distrib]
  linarith

/-- Positive definiteness of `B⁻¹` on nonzero gradients `g ≠ 0` under `LinearIndependent ℝ A`. -/
theorem inner_gramMatrix_inv_self_pos (hli : LinearIndependent ℝ A)
    {g : EuclideanSpace ℝ (Fin ℓ)} (hg : g ≠ 0) :
    0 < ⟪g, (gramMatrix A)⁻¹.toEuclideanLin g⟫_ℝ := by
  have hg' : WithLp.ofLp g ≠ 0 := fun h ↦ hg (by simpa using congrArg (WithLp.toLp 2) h)
  have hdot : star (WithLp.ofLp g) ⬝ᵥ (gramMatrix A)⁻¹ *ᵥ (WithLp.ofLp g) =
      ⟪g, (gramMatrix A)⁻¹.toEuclideanLin g⟫_ℝ := by
    simp [PiLp.inner_apply, Matrix.toLpLin_apply, dotProduct, mul_comm]
  rw [← hdot]
  exact (Matrix.posDef_iff_dotProduct_mulVec.mp (posDef_gramMatrix_inv hli)).2 hg'

/-- Nonnegativity of `⟪g, B⁻¹ g⟫_ℝ` for every `g` under `LinearIndependent ℝ A`. -/
theorem inner_gramMatrix_inv_self_nonneg (hli : LinearIndependent ℝ A)
    (g : EuclideanSpace ℝ (Fin ℓ)) :
    0 ≤ ⟪g, (gramMatrix A)⁻¹.toEuclideanLin g⟫_ℝ := by
  rcases eq_or_ne g 0 with rfl | hg
  · simp
  · exact (inner_gramMatrix_inv_self_pos hli hg).le

/-- Theorem 1.2: quantitative objective decrease
`F(x + p) ≤ F(x) - (1 / 2) gᵀ B⁻¹ g` for `p = -B⁻¹ g` whenever a second-order bound holds with
Hessian `H ≤ B`. -/
theorem descent_of_quadratic_hessian_bound (hli : LinearIndependent ℝ A)
    (F : EuclideanSpace ℝ (Fin ℓ) → ℝ) (x g p : EuclideanSpace ℝ (Fin ℓ))
    (H : Matrix (Fin ℓ) (Fin ℓ) ℝ) (hH : ((gramMatrix A) - H).PosSemidef)
    (hp : p = -(gramMatrix A)⁻¹.toEuclideanLin g)
    (hquad : F (x + p) ≤ F x + ⟪g, p⟫_ℝ + (1 / 2 : ℝ) * ⟪p, H.toEuclideanLin p⟫_ℝ) :
    F (x + p) ≤ F x - (1 / 2 : ℝ) * ⟪g, (gramMatrix A)⁻¹.toEuclideanLin g⟫_ℝ := by
  have hBp : (gramMatrix A).toEuclideanLin p = -g := by
    rw [hp, map_neg, gramMatrix_toEuclideanLin_inv hli]
  have hg_eq : g = -(gramMatrix A).toEuclideanLin p := by rw [hBp, neg_neg]
  have hgp : ⟪g, p⟫_ℝ = -⟪p, (gramMatrix A).toEuclideanLin p⟫_ℝ := by
    rw [hg_eq, inner_neg_left, inner_gramMatrix_symm]
  have hpBp : ⟪p, (gramMatrix A).toEuclideanLin p⟫_ℝ =
      ⟪g, (gramMatrix A)⁻¹.toEuclideanLin g⟫_ℝ := by
    rw [hBp, hp, inner_neg_left, inner_neg_right, neg_neg, inner_gramMatrix_inv_symm hli]
  have hpHp := inner_toEuclideanLin_le_gramMatrix_of_posSemidef hH p
  linarith

/-- Strict descent `F(x + p) < F(x)` of the RGD LP step whenever `g ≠ 0` and
`LinearIndependent ℝ A`. -/
theorem strict_descent_of_gradient_ne_zero (hli : LinearIndependent ℝ A)
    (F : EuclideanSpace ℝ (Fin ℓ) → ℝ) (x g p : EuclideanSpace ℝ (Fin ℓ))
    (H : Matrix (Fin ℓ) (Fin ℓ) ℝ) (hH : ((gramMatrix A) - H).PosSemidef)
    (hp : p = -(gramMatrix A)⁻¹.toEuclideanLin g)
    (hquad : F (x + p) ≤ F x + ⟪g, p⟫_ℝ + (1 / 2 : ℝ) * ⟪p, H.toEuclideanLin p⟫_ℝ)
    (hg : g ≠ 0) :
    F (x + p) < F x := by
  have hdesc := descent_of_quadratic_hessian_bound hli F x g p H hH hp hquad
  have hpos := inner_gramMatrix_inv_self_pos hli hg
  linarith

/-- Corollary 4.2 (`main.tex:503`): the doubled step `p = -2 B⁻¹ g` still satisfies
`F(x + p) ≤ F(x)` whenever a second-order bound holds with `H ≤ B`. -/
theorem doubled_step_descent (hli : LinearIndependent ℝ A)
    (F : EuclideanSpace ℝ (Fin ℓ) → ℝ) (x g p : EuclideanSpace ℝ (Fin ℓ))
    (H : Matrix (Fin ℓ) (Fin ℓ) ℝ) (hH : ((gramMatrix A) - H).PosSemidef)
    (hp : p = -(2 : ℝ) • (gramMatrix A)⁻¹.toEuclideanLin g)
    (hquad : F (x + p) ≤ F x + ⟪g, p⟫_ℝ + (1 / 2 : ℝ) * ⟪p, H.toEuclideanLin p⟫_ℝ) :
    F (x + p) ≤ F x := by
  have hBp : (gramMatrix A).toEuclideanLin p = -(2 : ℝ) • g := by
    rw [hp, map_smul, gramMatrix_toEuclideanLin_inv hli]
  have hg_eq : g = -(1 / 2 : ℝ) • (gramMatrix A).toEuclideanLin p := by
    rw [hBp, smul_smul]; norm_num
  have hgp : ⟪g, p⟫_ℝ = -(1 / 2 : ℝ) * ⟪p, (gramMatrix A).toEuclideanLin p⟫_ℝ := by
    rw [hg_eq, real_inner_smul_left, inner_gramMatrix_symm]
  have hpHp := inner_toEuclideanLin_le_gramMatrix_of_posSemidef hH p
  linarith

private lemma sum_gradient_gram_inv_le_two_sub (f : ℕ → ℝ) (g : ℕ → EuclideanSpace ℝ (Fin ℓ))
    (hdesc : ∀ k, f (k + 1) ≤ f k - (1 / 2 : ℝ) * ⟪g k, (gramMatrix A)⁻¹.toEuclideanLin (g k)⟫_ℝ)
    (N : ℕ) :
    ∑ k ∈ Finset.range N, ⟪g k, (gramMatrix A)⁻¹.toEuclideanLin (g k)⟫_ℝ ≤ 2 * (f 0 - f N) := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_range_succ]; linarith [hdesc N]

/-- Telescoping bound on the `B⁻¹`-energy of gradients along any sequence satisfying the
quantitative RGD LP descent inequality. -/
theorem sum_gradient_gram_inv_le (f : ℕ → ℝ) (g : ℕ → EuclideanSpace ℝ (Fin ℓ))
    (hf0 : ∀ k, 0 ≤ f k)
    (hdesc : ∀ k, f (k + 1) ≤ f k - (1 / 2 : ℝ) * ⟪g k, (gramMatrix A)⁻¹.toEuclideanLin (g k)⟫_ℝ)
    (N : ℕ) :
    ∑ k ∈ Finset.range N, ⟪g k, (gramMatrix A)⁻¹.toEuclideanLin (g k)⟫_ℝ ≤ 2 * f 0 := by
  linarith [sum_gradient_gram_inv_le_two_sub f g hdesc N, hf0 N]

private lemma exists_pos_mul_norm_sq_le_inner_gram_inv (hli : LinearIndependent ℝ A) [NeZero ℓ] :
    ∃ c > 0, ∀ v : EuclideanSpace ℝ (Fin ℓ),
      c * ‖v‖ ^ 2 ≤ ⟪v, (gramMatrix A)⁻¹.toEuclideanLin v⟫_ℝ := by
  have hne : (Metric.sphere (0 : EuclideanSpace ℝ (Fin ℓ)) 1).Nonempty :=
    NormedSpace.sphere_nonempty.mpr zero_le_one
  have hcomp : IsCompact (Metric.sphere (0 : EuclideanSpace ℝ (Fin ℓ)) 1) :=
    isCompact_sphere 0 1
  have hcont : Continuous fun u : EuclideanSpace ℝ (Fin ℓ) ↦
      ⟪u, (gramMatrix A)⁻¹.toEuclideanLin u⟫_ℝ :=
    continuous_id.inner (LinearMap.continuous_of_finiteDimensional _)
  obtain ⟨u₀, hu₀_mem, hu₀_min⟩ := hcomp.exists_isMinOn hne hcont.continuousOn
  have hu₀_norm : ‖u₀‖ = 1 := by simpa using hu₀_mem
  have hu₀_ne : u₀ ≠ 0 := fun h ↦ by simp [h] at hu₀_norm
  refine ⟨⟪u₀, (gramMatrix A)⁻¹.toEuclideanLin u₀⟫_ℝ,
    inner_gramMatrix_inv_self_pos hli hu₀_ne, fun v ↦ ?_⟩
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  · set u : EuclideanSpace ℝ (Fin ℓ) := ‖v‖⁻¹ • v
    have hu_mem : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin ℓ)) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr
        (norm_pos_iff.mpr hv)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
    have hle : ⟪u₀, (gramMatrix A)⁻¹.toEuclideanLin u₀⟫_ℝ ≤
        ⟪u, (gramMatrix A)⁻¹.toEuclideanLin u⟫_ℝ := hu₀_min hu_mem
    have hscale : ⟪u, (gramMatrix A)⁻¹.toEuclideanLin u⟫_ℝ =
        ‖v‖⁻¹ ^ 2 * ⟪v, (gramMatrix A)⁻¹.toEuclideanLin v⟫_ℝ := by
      simp only [u, map_smul, inner_smul_left, inner_smul_right, conj_trivial]; ring
    rw [hscale] at hle
    have hpos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
    have hmul := mul_le_mul_of_nonneg_right hle hpos.le
    have hcancel : ‖v‖⁻¹ ^ 2 * ⟪v, (gramMatrix A)⁻¹.toEuclideanLin v⟫_ℝ * ‖v‖ ^ 2 =
        ⟪v, (gramMatrix A)⁻¹.toEuclideanLin v⟫_ℝ := by
      have hv_ne : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
      field_simp
    linarith

/-- Asymptotic stationarity (`∇F(x^k) → 0`): any sequence of gradients satisfying the quantitative
descent bound on a nonnegative objective converges to `0` when `LinearIndependent ℝ A`. -/
theorem tendsto_gradient_eq_zero_of_descent (hli : LinearIndependent ℝ A)
    (f : ℕ → ℝ) (g : ℕ → EuclideanSpace ℝ (Fin ℓ))
    (hf0 : ∀ k, 0 ≤ f k)
    (hdesc : ∀ k, f (k + 1) ≤ f k - (1 / 2 : ℝ) * ⟪g k, (gramMatrix A)⁻¹.toEuclideanLin (g k)⟫_ℝ) :
    Filter.Tendsto g Filter.atTop (𝓝 0) := by
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
  · have hg0 : g = fun _ ↦ 0 := funext fun k ↦ Subsingleton.elim _ _
    rw [hg0]; exact tendsto_const_nhds
  · have : NeZero ℓ := ⟨Nat.ne_of_gt hℓ⟩
    have hsum : Summable fun k ↦ ⟪g k, (gramMatrix A)⁻¹.toEuclideanLin (g k)⟫_ℝ :=
      summable_of_sum_range_le (fun k ↦ inner_gramMatrix_inv_self_nonneg hli (g k))
        (sum_gradient_gram_inv_le f g hf0 hdesc)
    have htend_quad := hsum.tendsto_atTop_zero
    obtain ⟨c, hc_pos, hc_bound⟩ := exists_pos_mul_norm_sq_le_inner_gram_inv (A := A) hli
    have htend_scaled : Filter.Tendsto (fun k ↦ c * ‖g k‖ ^ 2) Filter.atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend_quad
        (fun k ↦ mul_nonneg hc_pos.le (sq_nonneg _)) (fun k ↦ hc_bound (g k))
    have htend_sq : Filter.Tendsto (fun k ↦ ‖g k‖ ^ 2) Filter.atTop (𝓝 0) := by
      simpa [hc_pos.ne'] using htend_scaled.const_mul c⁻¹
    have htend_norm : Filter.Tendsto (fun k ↦ ‖g k‖) Filter.atTop (𝓝 0) := by
      have hsqrt : Filter.Tendsto (fun k ↦ Real.sqrt (‖g k‖ ^ 2)) Filter.atTop (𝓝 (Real.sqrt 0)) :=
        (Real.continuous_sqrt.tendsto 0).comp htend_sq
      simpa [Real.sqrt_sq (norm_nonneg _)] using hsqrt
    exact tendsto_zero_iff_norm_tendsto_zero.mpr htend_norm
end GlobalConvergence

/-! ### Section 5: RGD LP Min, Sharpness Counterexamples, and Symmetric Toeplitz Example -/

section RGDLPMin
variable {n ℓ : ℕ} {A₀ : Matrix (Fin n) (Fin n) ℝ} {A : Fin ℓ → Matrix (Fin n) (Fin n) ℝ}
  (hA₀ : A₀.IsHermitian) (hA : ∀ i, (A i).IsHermitian) {m : ℕ} (hmn : m ≤ n)
  (lamStar : Fin m → ℝ)

/-- Single step of `RGD LP Min` (`main.tex:526`), targeting the `m` smallest eigenvalues
(`ρ = Equiv.refl (Fin n)`). -/
noncomputable def rgdLpMinStep (x : EuclideanSpace ℝ (Fin ℓ)) : EuclideanSpace ℝ (Fin ℓ) :=
  rgdLpStep hA₀ hA hmn lamStar x (Equiv.refl (Fin n))
    (firstCols hmn (orderedEigenbasis (affineMatrix A₀ A x)
      (isHermitian_affineMatrix hA₀ hA x) (Equiv.refl (Fin n))))

theorem rgdLpMinStep_def (x : EuclideanSpace ℝ (Fin ℓ)) :
    rgdLpMinStep hA₀ hA hmn lamStar x =
      rgdLpStep hA₀ hA hmn lamStar x (Equiv.refl (Fin n))
        (firstCols hmn (orderedEigenbasis (affineMatrix A₀ A x)
          (isHermitian_affineMatrix hA₀ hA x) (Equiv.refl (Fin n)))) := rfl

/-- Iterate sequence `x^0, x^1, ...` of `RGD LP Min` from initial guess `x₀`. -/
noncomputable def rgdLpMinIterate (x₀ : EuclideanSpace ℝ (Fin ℓ)) : ℕ → EuclideanSpace ℝ (Fin ℓ)
  | 0 => x₀
  | k + 1 => rgdLpMinStep hA₀ hA hmn lamStar (rgdLpMinIterate x₀ k)

@[simp, grind =] theorem rgdLpMinIterate_zero (x₀ : EuclideanSpace ℝ (Fin ℓ)) :
    rgdLpMinIterate hA₀ hA hmn lamStar x₀ 0 = x₀ := rfl

theorem rgdLpMinIterate_succ (x₀ : EuclideanSpace ℝ (Fin ℓ)) (k : ℕ) :
    rgdLpMinIterate hA₀ hA hmn lamStar x₀ (k + 1) =
      rgdLpMinStep hA₀ hA hmn lamStar (rgdLpMinIterate hA₀ hA hmn lamStar x₀ k) := rfl

private lemma perm_eq_refl_of_strictMono {n : ℕ} {ρ : Equiv.Perm (Fin n)} (hρ : StrictMono ρ) :
    ρ = Equiv.refl (Fin n) := by
  ext i
  have hge : ∀ k : ℕ, (hk : k < n) → k ≤ (ρ ⟨k, hk⟩).1 := by
    intro k
    induction k with
    | zero => intro _; exact Nat.zero_le _
    | succ k ih =>
      intro hk
      have hlt : (ρ ⟨k, Nat.lt_of_succ_lt hk⟩).1 < (ρ ⟨k + 1, hk⟩).1 :=
        hρ (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k))
      have hih := ih (Nat.lt_of_succ_lt hk)
      omega
  by_contra hne
  have hgt : i.1 < (ρ i).1 := lt_of_le_of_ne (hge i.1 i.2) (fun h ↦ hne h.symm)
  have hsum_lt : ∑ j : Fin n, j.1 < ∑ j : Fin n, (ρ j).1 :=
    Finset.sum_lt_sum (fun j _ ↦ hge j.1 j.2) ⟨i, Finset.mem_univ i, hgt⟩
  have hsum_eq : ∑ j : Fin n, (ρ j).1 = ∑ j : Fin n, j.1 :=
    Equiv.sum_comp ρ (fun j : Fin n ↦ j.1)
  omega

private lemma swap_sum_mul_diff {n : ℕ} (a b : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) (i j : Fin n)
    (hij : i ≠ j) :
    (∑ k : Fin n, a (((Equiv.swap i j).trans σ) k) * b k) - ∑ k : Fin n, a (σ k) * b k =
      (a (σ i) - a (σ j)) * (b j - b i) := by
  classical
  rw [← Finset.sum_sub_distrib, ← Finset.sum_subset (Finset.subset_univ ({i, j} : Finset _))]
  · rw [Finset.sum_pair hij]
    simp only [Equiv.trans_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
    ring
  · intro k _ hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    simp [Equiv.swap_apply_of_ne_of_ne hk.1 hk.2]

private lemma strictMono_sum_mul_lt {n : ℕ} {a b : Fin n → ℝ} (ha : StrictMono a)
    (hb : StrictMono b) {ρ : Equiv.Perm (Fin n)} (hρ : ρ ≠ Equiv.refl (Fin n)) :
    ∑ i : Fin n, a (ρ i) * b i < ∑ i : Fin n, a i * b i := by
  classical
  set Φ : Equiv.Perm (Fin n) → ℝ := fun σ ↦ ∑ i : Fin n, a (σ i) * b i
  obtain ⟨σ₀, _, hmax⟩ := Finset.exists_max_image Finset.univ Φ Finset.univ_nonempty
  have hσ₀ : σ₀ = Equiv.refl (Fin n) := by
    by_contra hne
    have hnot : ¬ StrictMono σ₀ := fun hsm ↦ hne (perm_eq_refl_of_strictMono hsm)
    simp only [StrictMono, not_forall, not_lt] at hnot
    obtain ⟨i, j, hij, hji⟩ := hnot
    have hlt_val : σ₀ j < σ₀ i := lt_of_le_of_ne hji (fun h ↦ ne_of_lt hij (σ₀.injective h.symm))
    have hdiff := swap_sum_mul_diff a b σ₀ i j (ne_of_lt hij)
    have hpos : 0 < Φ ((Equiv.swap i j).trans σ₀) - Φ σ₀ := by
      change (∑ k, _) - ∑ k, _ > 0
      rw [hdiff]; exact mul_pos (sub_pos.mpr (ha hlt_val)) (sub_pos.mpr (hb hij))
    linarith [hmax ((Equiv.swap i j).trans σ₀) (Finset.mem_univ _)]
  have hle := hmax ρ (Finset.mem_univ ρ)
  rw [hσ₀] at hle
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have hnot : ¬ StrictMono ρ := fun hsm ↦ hρ (perm_eq_refl_of_strictMono hsm)
  simp only [StrictMono, not_forall, not_lt] at hnot
  obtain ⟨i, j, hij, hji⟩ := hnot
  have hlt_val : ρ j < ρ i := lt_of_le_of_ne hji (fun h ↦ ne_of_lt hij (ρ.injective h.symm))
  have hdiff := swap_sum_mul_diff a b ρ i j (ne_of_lt hij)
  have hpos : 0 < Φ ((Equiv.swap i j).trans ρ) - Φ ρ := by
    change (∑ k, _) - ∑ k, _ > 0
    rw [hdiff]; exact mul_pos (sub_pos.mpr (ha hlt_val)) (sub_pos.mpr (hb hij))
  have hmaxρ := hmax ((Equiv.swap i j).trans ρ) (Finset.mem_univ _)
  rw [hσ₀] at hmaxρ
  dsimp [Φ] at heq hmaxρ hpos
  linarith

private lemma tendsto_finset_sum_nhds {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ) (l : ι → ℝ)
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) Filter.atTop (𝓝 (l i))) :
    Filter.Tendsto (fun k ↦ ∑ i ∈ s, f i k) Filter.atTop (𝓝 (∑ i ∈ s, l i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma monotone_sum_mul_le {n : ℕ} {a b : Fin n → ℝ} (ha : Monotone a) (hb : Monotone b)
    (ρ : Equiv.Perm (Fin n)) :
    ∑ i : Fin n, a (ρ i) * b i ≤ ∑ i : Fin n, a i * b i := by
  rcases eq_or_ne ρ (Equiv.refl (Fin n)) with rfl | hρ
  · exact le_rfl
  · let ε : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
    have hε_pos : ∀ k : ℕ, 0 < ε k := fun k ↦ by dsimp [ε]; positivity
    have hε_tend : Filter.Tendsto ε Filter.atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hseq : ∀ k : ℕ,
        ∑ i : Fin n, (a (ρ i) + ε k * ((ρ i).1 : ℝ)) * (b i + ε k * (i.1 : ℝ)) ≤
          ∑ i : Fin n, (a i + ε k * (i.1 : ℝ)) * (b i + ε k * (i.1 : ℝ)) := by
      intro k
      have ha_sm : StrictMono fun i : Fin n ↦ a i + ε k * (i.1 : ℝ) := fun i j hij ↦ by
        have hij' : (i.1 : ℝ) < (j.1 : ℝ) := Nat.cast_lt.mpr hij
        linarith [ha hij.le, mul_lt_mul_of_pos_left hij' (hε_pos k)]
      have hb_sm : StrictMono fun i : Fin n ↦ b i + ε k * (i.1 : ℝ) := fun i j hij ↦ by
        have hij' : (i.1 : ℝ) < (j.1 : ℝ) := Nat.cast_lt.mpr hij
        linarith [hb hij.le, mul_lt_mul_of_pos_left hij' (hε_pos k)]
      exact (strictMono_sum_mul_lt ha_sm hb_sm hρ).le
    have hlhs : Filter.Tendsto (fun k : ℕ ↦
        ∑ i : Fin n, (a (ρ i) + ε k * ((ρ i).1 : ℝ)) * (b i + ε k * (i.1 : ℝ)))
        Filter.atTop (𝓝 (∑ i : Fin n, a (ρ i) * b i)) := by
      refine tendsto_finset_sum_nhds Finset.univ _ _ fun i _ ↦ ?_
      have h1 : Filter.Tendsto (fun k ↦ a (ρ i) + ε k * ((ρ i).1 : ℝ)) Filter.atTop
          (𝓝 (a (ρ i))) := by simpa using tendsto_const_nhds.add (hε_tend.mul tendsto_const_nhds)
      have h2 : Filter.Tendsto (fun k ↦ b i + ε k * (i.1 : ℝ)) Filter.atTop (𝓝 (b i)) := by
        simpa using tendsto_const_nhds.add (hε_tend.mul tendsto_const_nhds)
      exact h1.mul h2
    have hrhs : Filter.Tendsto (fun k : ℕ ↦
        ∑ i : Fin n, (a i + ε k * (i.1 : ℝ)) * (b i + ε k * (i.1 : ℝ)))
        Filter.atTop (𝓝 (∑ i : Fin n, a i * b i)) := by
      refine tendsto_finset_sum_nhds Finset.univ _ _ fun i _ ↦ ?_
      have h1 : Filter.Tendsto (fun k ↦ a i + ε k * (i.1 : ℝ)) Filter.atTop (𝓝 (a i)) := by
        simpa using tendsto_const_nhds.add (hε_tend.mul tendsto_const_nhds)
      have h2 : Filter.Tendsto (fun k ↦ b i + ε k * (i.1 : ℝ)) Filter.atTop (𝓝 (b i)) := by
        simpa using tendsto_const_nhds.add (hε_tend.mul tendsto_const_nhds)
      exact h1.mul h2
    exact le_of_tendsto_of_tendsto hlhs hrhs (Filter.Eventually.of_forall hseq)

/-- When all eigenvalues are prescribed (`m = n`, `main.tex:576`) and `lamStar` is nondecreasing,
the identity permutation `Equiv.refl (Fin n)` solves the subordinate permutation problem at every
parameter vector `x`. -/
theorem isOptimalPerm_refl_of_eq (hnn : n ≤ n) {lamStar : Fin n → ℝ} (hlam : Monotone lamStar)
    (x : EuclideanSpace ℝ (Fin ℓ)) :
    IsOptimalPerm hA₀ hA hnn lamStar x (Equiv.refl (Fin n)) := by
  rw [isOptimalPerm_iff_sum_sq_le]
  intro ρ
  set a : Fin n → ℝ := orderedEig (isHermitian_affineMatrix hA₀ hA x)
  have hsq : ∑ i : Fin n, a (ρ i) ^ 2 = ∑ i : Fin n, a i ^ 2 :=
    Equiv.sum_comp ρ (fun i : Fin n ↦ a i ^ 2)
  have hmul := monotone_sum_mul_le (orderedEig_mono (isHermitian_affineMatrix hA₀ hA x)) hlam ρ
  have hdiff : ∑ i : Fin n, (a (ρ i) - lamStar i) ^ 2 - ∑ i : Fin n, (a i - lamStar i) ^ 2 =
      2 * (∑ i : Fin n, a i * lamStar i - ∑ i : Fin n, a (ρ i) * lamStar i) := by
    rw [← Finset.sum_sub_distrib]
    have hterm : ∑ i : Fin n, ((a (ρ i) - lamStar i) ^ 2 - (a i - lamStar i) ^ 2) =
        (∑ i : Fin n, a (ρ i) ^ 2 - ∑ i : Fin n, a i ^ 2) +
          2 * (∑ i : Fin n, a i * lamStar i - ∑ i : Fin n, a (ρ i) * lamStar i) := by
      simp_rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hterm, hsq]; ring
  simp only [Fin.castLE_rfl, Equiv.refl_apply, id_eq] at hdiff ⊢
  linarith

/-- When `m = n` and both `lamStar` and the eigenvalues of `A(x)` are strictly increasing,
`optimalPerm` equals `Equiv.refl (Fin n)`, so `rgdLpMinIterate`, `rgdLpIterate`, and `lpIterate`
coincide at every step (`main.tex:576`). -/
theorem rgdLpMinIterate_eq_rgdLpIterate_of_strictMono (hli : LinearIndependent ℝ A)
    (hnn : n ≤ n) {lamStar : Fin n → ℝ} (hlam : StrictMono lamStar)
    (heig : ∀ x : EuclideanSpace ℝ (Fin ℓ),
      StrictMono (orderedEig (isHermitian_affineMatrix hA₀ hA x)))
    (x₀ : EuclideanSpace ℝ (Fin ℓ)) (k : ℕ) :
    rgdLpMinIterate hA₀ hA hnn lamStar x₀ k = rgdLpIterate hA₀ hA hnn lamStar x₀ k ∧
      rgdLpIterate hA₀ hA hnn lamStar x₀ k = lpIterate hA₀ hA hnn lamStar x₀ k := by
  have hopt_unique : ∀ x : EuclideanSpace ℝ (Fin ℓ),
      optimalPerm hA₀ hA hnn lamStar x = Equiv.refl (Fin n) := by
    intro x
    by_contra hne
    have hopt := (isOptimalPerm_iff_sum_sq_le hA₀ hA hnn lamStar x _).mp
      (isOptimalPerm_optimalPerm hA₀ hA hnn lamStar x) (Equiv.refl (Fin n))
    set ρ := optimalPerm hA₀ hA hnn lamStar x
    set a : Fin n → ℝ := orderedEig (isHermitian_affineMatrix hA₀ hA x)
    have hsq : ∑ i : Fin n, a (ρ i) ^ 2 = ∑ i : Fin n, a i ^ 2 :=
      Equiv.sum_comp ρ (fun i : Fin n ↦ a i ^ 2)
    have hmul := strictMono_sum_mul_lt (heig x) hlam hne
    have hdiff : ∑ i : Fin n, (a (ρ i) - lamStar i) ^ 2 - ∑ i : Fin n, (a i - lamStar i) ^ 2 =
        2 * (∑ i : Fin n, a i * lamStar i - ∑ i : Fin n, a (ρ i) * lamStar i) := by
      rw [← Finset.sum_sub_distrib]
      have hterm : ∑ i : Fin n, ((a (ρ i) - lamStar i) ^ 2 - (a i - lamStar i) ^ 2) =
          (∑ i : Fin n, a (ρ i) ^ 2 - ∑ i : Fin n, a i ^ 2) +
            2 * (∑ i : Fin n, a i * lamStar i - ∑ i : Fin n, a (ρ i) * lamStar i) := by
        simp_rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hterm, hsq]; ring
    simp only [Fin.castLE_rfl, Equiv.refl_apply, id_eq] at hopt hdiff
    linarith
  refine ⟨?_, (lpIterate_eq_rgdLpIterate hA₀ hA hli hnn lamStar x₀ k).symm⟩
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [rgdLpMinIterate_succ, rgdLpIterate_succ]; dsimp only
    rw [← ih, rgdLpMinStep_def, hopt_unique]
end RGDLPMin

section SharpnessWitnesses

/-- The `2 × 2` diagonal matrix `diag(0, 1)` is Hermitian. -/
lemma isHermitian_twoByOne_A₀ :
    (Matrix.diagonal fun i : Fin 2 ↦ if i = 0 then (0 : ℝ) else 1).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (Matrix.isSymm_diagonal _)

/-- The `2 × 2` off-diagonal swap matrix `[[0, 1], [1, 0]]` is Hermitian. -/
lemma isHermitian_twoByOne_A :
    ∀ _ : Fin 1, (Matrix.of fun i j : Fin 2 ↦ if i = j then (0 : ℝ) else 1).IsHermitian :=
  fun _ ↦ by rw [Matrix.isHermitian_iff_isSymm]; ext i j; simp [eq_comm]

private lemma twoByOneWitness_setup (c : ℝ) :
    let A₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal fun i : Fin 2 ↦ if i = 0 then 0 else 1
    let A : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ :=
      fun _ ↦ Matrix.of fun i j ↦ if i = j then 0 else 1
    let lamStar : Fin 1 → ℝ := fun _ ↦ c
    let x : EuclideanSpace ℝ (Fin 1) := 0
    let hAx := isHermitian_affineMatrix isHermitian_twoByOne_A₀ isHermitian_twoByOne_A x
    let Q := orderedEigenbasis (affineMatrix A₀ A x) hAx (Equiv.refl (Fin 2))
    orderedEig hAx 0 = 0 ∧ orderedEig hAx 1 = 1 ∧
      fullObjectiveHessian isHermitian_twoByOne_A₀ isHermitian_twoByOne_A (by decide : 1 ≤ 2)
        lamStar x (Equiv.refl (Fin 2)) Q 0 0 = -2 * (0 - c) ∧
      truncObjectiveHessian isHermitian_twoByOne_A₀ isHermitian_twoByOne_A (by decide : 1 ≤ 2)
        lamStar x (Equiv.refl (Fin 2)) Q 0 0 = 0 := by
  intro A₀ A lamStar x hAx Q
  have hAx0 : affineMatrix A₀ A x = A₀ := affineMatrix_zero A₀ A
  have hd : Monotone (fun i : Fin 2 ↦ if i = 0 then (0 : ℝ) else 1) :=
    fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp at hij ⊢
  have heig0 : orderedEig hAx 0 = 0 := by
    rw [congrFun (orderedEig_congr hAx0 hAx isHermitian_twoByOne_A₀) 0,
      orderedEig_diagonal hd isHermitian_twoByOne_A₀ 0]
    rfl
  have heig1 : orderedEig hAx 1 = 1 := by
    rw [congrFun (orderedEig_congr hAx0 hAx isHermitian_twoByOne_A₀) 1,
      orderedEig_diagonal hd isHermitian_twoByOne_A₀ 1]
    rfl
  have hQ := isOrderedEigenbasis_orderedEigenbasis (affineMatrix A₀ A x) hAx (Equiv.refl (Fin 2))
  have he0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) (hQ.toEuclideanLin_colVec 0)
  have he1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) (hQ.toEuclideanLin_colVec 1)
  change (affineMatrix A₀ A x).toEuclideanLin (colVec Q 0) 1 =
      (orderedEig hAx ((Equiv.refl (Fin 2)) 0) • colVec Q 0) 1 at he0
  change (affineMatrix A₀ A x).toEuclideanLin (colVec Q 1) 0 =
      (orderedEig hAx ((Equiv.refl (Fin 2)) 1) • colVec Q 1) 0 at he1
  rw [Equiv.refl_apply, heig0, hAx0] at he0
  rw [Equiv.refl_apply, heig1, hAx0] at he1
  have hQ10 : Q 1 0 = 0 := by
    simpa [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, A₀] using he0
  have hQ01 : Q 0 1 = 0 := by
    simpa [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, A₀] using he1.symm
  have hQtQ : Qᵀ * Q = 1 := by
    simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Unitary.mem_iff.mp hQ.1).1
  have hnorm0 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) hQtQ
  have hnorm1 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 1 1) hQtQ
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, Matrix.one_apply_eq,
    hQ10, hQ01, mul_zero, add_zero, zero_add] at hnorm0 hnorm1
  have h00 : ⟪colVec Q 0, (A 0).toEuclideanLin (colVec Q 0)⟫_ℝ = 0 := by
    simp [PiLp.inner_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      A, hQ10]
  have h10 : ⟪colVec Q 1, (A 0).toEuclideanLin (colVec Q 0)⟫_ℝ ^ 2 = 1 := by
    have hinner : ⟪colVec Q 1, (A 0).toEuclideanLin (colVec Q 0)⟫_ℝ = Q 1 1 * Q 0 0 := by
      simp [PiLp.inner_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        A, hQ10]
      ring
    rw [hinner]
    have hsq0 : Q 0 0 * Q 0 0 = 1 := hnorm0
    have hsq1 : Q 1 1 * Q 1 1 = 1 := hnorm1
    calc (Q 1 1 * Q 0 0) ^ 2 = (Q 1 1 * Q 1 1) * (Q 0 0 * Q 0 0) := by ring
      _ = 1 := by rw [hsq1, hsq0]; norm_num
  have hjr : ((jacobianMatrix A (firstCols (m := 1) (by decide : 1 ≤ 2) Q))ᵀ *
      jacobianMatrix A (firstCols (m := 1) (by decide : 1 ≤ 2) Q)) 0 0 = 0 := by
    simp [Matrix.mul_apply, jacobianMatrix_apply, colVec_firstCols, h00]
  have hfull : fullObjectiveHessian isHermitian_twoByOne_A₀ isHermitian_twoByOne_A
      (m := 1) (by decide : 1 ≤ 2) lamStar x (Equiv.refl (Fin 2)) Q 0 0 = -2 * (0 - c) := by
    rw [fullObjectiveHessian_apply (m := 1), hjr]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, residual_apply,
      Equiv.refl_apply, Fin.castLE_zero, heig0, lamStar]
    have herase :
        Finset.univ.erase (0 : Fin 2) = ({1} : Finset (Fin 2)) := by
      ext t; fin_cases t <;> simp
    dsimp only [A] at h10
    rw [herase, Finset.sum_singleton]
    simp only [heig1, ← sq, h10]
    ring
  have htrunc : truncObjectiveHessian isHermitian_twoByOne_A₀ isHermitian_twoByOne_A
      (m := 1) (by decide : 1 ≤ 2) lamStar x (Equiv.refl (Fin 2)) Q 0 0 = 0 := by
    rw [truncObjectiveHessian_apply (m := 1), hjr]; simp
  exact ⟨heig0, heig1, hfull, htrunc⟩

/-- Sharpness witness for Lemma 4.1 when `m < n`: for `n = 2, m = 1, ℓ = 1`, `A₀ = diag(0, 1)`,
`A₁ = [[0, 1], [1, 0]]`, `lamStar = ![3]`, `x = 0`, and non-optimal `ρ = 1`, `B - H_F` has entry
`-4 < 0` and fails to be positive semidefinite. -/
theorem not_posSemidef_gramMatrix_sub_fullObjectiveHessian_of_fixed_perm :
    let A₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal fun i : Fin 2 ↦ if i = 0 then 0 else 1
    let A : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ :=
      fun _ ↦ Matrix.of fun i j ↦ if i = j then 0 else 1
    let Q := orderedEigenbasis (affineMatrix A₀ A (0 : EuclideanSpace ℝ (Fin 1)))
      (isHermitian_affineMatrix isHermitian_twoByOne_A₀ isHermitian_twoByOne_A 0)
      (Equiv.refl (Fin 2))
    ¬ ((gramMatrix A) - fullObjectiveHessian isHermitian_twoByOne_A₀ isHermitian_twoByOne_A
        (by decide : 1 ≤ 2) (fun _ ↦ 3) 0 (Equiv.refl (Fin 2)) Q).PosSemidef := by
  intro A₀ A Q hpsd
  obtain ⟨_, _, hfull, _⟩ := twoByOneWitness_setup 3
  have hgram : gramMatrix A 0 0 = 2 := by
    rw [gramMatrix_apply, Matrix.frobenius_real_inner_eq_sum_mul]
    simp [A, Fin.sum_univ_two]; norm_num
  have hneg := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2 (fun _ ↦ 1)
  simp only [dotProduct, Matrix.mulVec, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton, Pi.star_apply, star_trivial, mul_one, Matrix.sub_apply] at hneg
  linarith

/-- Witness distinguishing the displayed truncated Hessian (`\eqref{eqn:Hessian}`) from the full
objective Hessian when `m < n`: for `n = 2, m = 1, ℓ = 1`, `A₀ = diag(0, 1)`,
`A₁ = [[0, 1], [1, 0]]`, `lamStar = ![-1]`, `x = 0`, and optimal `ρ = 1`, `truncObjectiveHessian`
has `(0, 0)` entry `0` while `fullObjectiveHessian` has `(0, 0)` entry `-2 ≠ 0`. -/
theorem truncObjectiveHessian_ne_fullObjectiveHessian_witness :
    let A₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal fun i : Fin 2 ↦ if i = 0 then 0 else 1
    let A : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ :=
      fun _ ↦ Matrix.of fun i j ↦ if i = j then 0 else 1
    let Q := orderedEigenbasis (affineMatrix A₀ A (0 : EuclideanSpace ℝ (Fin 1)))
      (isHermitian_affineMatrix isHermitian_twoByOne_A₀ isHermitian_twoByOne_A 0)
      (Equiv.refl (Fin 2))
    IsOptimalPerm isHermitian_twoByOne_A₀ isHermitian_twoByOne_A (by decide : 1 ≤ 2)
        (fun _ ↦ -1) 0 (Equiv.refl (Fin 2)) ∧
      truncObjectiveHessian isHermitian_twoByOne_A₀ isHermitian_twoByOne_A (by decide : 1 ≤ 2)
        (fun _ ↦ -1) 0 (Equiv.refl (Fin 2)) Q 0 0 = 0 ∧
      fullObjectiveHessian isHermitian_twoByOne_A₀ isHermitian_twoByOne_A (by decide : 1 ≤ 2)
        (fun _ ↦ -1) 0 (Equiv.refl (Fin 2)) Q 0 0 = -2 := by
  intro A₀ A Q
  obtain ⟨heig0, heig1, hfull, htrunc⟩ := twoByOneWitness_setup (-1)
  have hopt : IsOptimalPerm isHermitian_twoByOne_A₀ isHermitian_twoByOne_A (by decide : 1 ≤ 2)
      (fun _ ↦ -1) 0 (Equiv.refl (Fin 2)) := by
    rw [isOptimalPerm_iff_sum_sq_le]
    intro ρ
    have h01 : ρ 0 = 0 ∨ ρ 0 = 1 :=
      (Fin.exists_fin_two (p := fun y ↦ ρ 0 = y)).mp ⟨ρ 0, rfl⟩
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Fin.castLE_zero,
      Equiv.refl_apply, heig0]
    rcases h01 with hp0 | hp1
    · rw [hp0, heig0]
    · rw [hp1, heig1]; norm_num
  exact ⟨hopt, htrunc, by linarith⟩
end SharpnessWitnesses

/-! ### Section 5, Example 1: Symmetric Toeplitz Band Basis -/

section ToeplitzExample

/-- Symmetric Toeplitz off-diagonal band basis matrices `A_k = ∑_{|r - s| = k + 1} e_r e_sᵀ`
for `k : Fin ℓ` (`\label{Ex. toeplitz}`, `main.tex:535`). -/
def toeplitzBandBasis (n ℓ : ℕ) (k : Fin ℓ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun (r s : Fin n) ↦ if Int.natAbs ((r : ℤ) - (s : ℤ)) = k.1 + 1 then 1 else 0

theorem toeplitzBandBasis_def (n ℓ : ℕ) (k : Fin ℓ) :
    toeplitzBandBasis n ℓ k =
      Matrix.of fun (r s : Fin n) ↦ if Int.natAbs ((r : ℤ) - (s : ℤ)) = k.1 + 1 then 1 else 0 :=
  rfl

@[simp, grind =] theorem toeplitzBandBasis_apply (n ℓ : ℕ) (k : Fin ℓ) (r s : Fin n) :
    toeplitzBandBasis n ℓ k r s = if Int.natAbs ((r : ℤ) - (s : ℤ)) = k.1 + 1 then 1 else 0 := rfl

/-- Every symmetric Toeplitz band basis matrix `toeplitzBandBasis n ℓ k` is Hermitian. -/
theorem isHermitian_toeplitzBandBasis (n ℓ : ℕ) (k : Fin ℓ) :
    (toeplitzBandBasis n ℓ k).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm]
  ext r s
  have habs : Int.natAbs ((s : ℤ) - (r : ℤ)) = Int.natAbs ((r : ℤ) - (s : ℤ)) := by
    rw [← Int.natAbs_neg, neg_sub]
  simp only [Matrix.transpose_apply, toeplitzBandBasis_apply, habs]

/-- When `ℓ < n`, the `ℓ` symmetric Toeplitz band matrices `toeplitzBandBasis n ℓ` are linearly
independent over `ℝ`. -/
theorem linearIndependent_toeplitzBandBasis {n ℓ : ℕ} (hℓn : ℓ < n) :
    LinearIndependent ℝ (toeplitzBandBasis n ℓ) := by
  refine Fintype.linearIndependent_iff.mpr fun g hg k ↦ ?_
  have hentry := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦
    M ⟨0, by omega⟩ ⟨k.1 + 1, by omega⟩) hg
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, toeplitzBandBasis_apply,
    Matrix.zero_apply] at hentry
  have habs : Int.natAbs (((0 : ℕ) : ℤ) - ((k.1 + 1 : ℕ) : ℤ)) = k.1 + 1 := by omega
  simp_rw [habs] at hentry
  rw [Finset.sum_eq_single k] at hentry
  · simpa using hentry
  · intro i _ hik
    have hne : k.1 + 1 ≠ i.1 + 1 := fun h ↦ hik (Fin.ext (by omega))
    simp only [hne, ↓reduceIte, mul_zero]
  · intro hk; exact (hk (Finset.mem_univ k)).elim

/-- Exact diagonal entries `B_{i, j} = δ_{i, j} · 2 (n - (i + 1))` of the Frobenius Gram matrix for
`toeplitzBandBasis n ℓ`. -/
@[grind =] theorem gramMatrix_toeplitzBandBasis_apply (n ℓ : ℕ) (i j : Fin ℓ) :
    gramMatrix (toeplitzBandBasis n ℓ) i j =
      if i = j then ((2 * (n - (i.1 + 1)) : ℕ) : ℝ) else 0 := by
  classical
  rw [gramMatrix_apply, Matrix.frobenius_real_inner_eq_sum_mul]
  split_ifs with hij
  · subst hij
    have hsplit : ∀ r : Fin n,
        ∑ s : Fin n, toeplitzBandBasis n ℓ i r s * toeplitzBandBasis n ℓ i r s =
          (if r.1 + (i.1 + 1) < n then (1 : ℝ) else 0) +
            (if i.1 + 1 ≤ r.1 then (1 : ℝ) else 0) := by
      intro r
      have hdisj : Disjoint (Finset.univ.filter (fun s : Fin n ↦ r.1 < s.1))
          (Finset.univ.filter (fun s : Fin n ↦ s.1 ≤ r.1)) :=
        Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ not_lt_of_ge h2 h1
      have hunion : Finset.univ.filter (fun s : Fin n ↦ r.1 < s.1) ∪
          Finset.univ.filter (fun s : Fin n ↦ s.1 ≤ r.1) = Finset.univ := by
        ext s; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact lt_or_ge r.1 s.1
      rw [← hunion, Finset.sum_union hdisj]
      congr 1
      · by_cases hlt : r.1 + (i.1 + 1) < n
        · simp only [hlt, ↓reduceIte]
          rw [Finset.sum_eq_single ⟨r.1 + (i.1 + 1), hlt⟩]
          · simp only [toeplitzBandBasis_apply]; split_ifs with h <;> [norm_num; omega]
          · intro s hs hne
            have hgt : r.1 < s.1 := (Finset.mem_filter.mp hs).2
            have hne' : s.1 ≠ r.1 + (i.1 + 1) := fun h ↦ hne (Fin.ext h)
            simp only [toeplitzBandBasis_apply]; split_ifs with h <;> [omega; ring]
          · intro hmem
            exfalso; apply hmem
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩
        · simp only [hlt, ↓reduceIte]
          refine Finset.sum_eq_zero fun s hs ↦ ?_
          have hgt : r.1 < s.1 := (Finset.mem_filter.mp hs).2
          simp only [toeplitzBandBasis_apply]; split_ifs with h <;> [omega; ring]
      · by_cases hge : i.1 + 1 ≤ r.1
        · simp only [hge, ↓reduceIte]
          rw [Finset.sum_eq_single ⟨r.1 - (i.1 + 1), by omega⟩]
          · simp only [toeplitzBandBasis_apply]; split_ifs with h <;> [norm_num; omega]
          · intro s hs hne
            have hle : s.1 ≤ r.1 := (Finset.mem_filter.mp hs).2
            have hne' : s.1 ≠ r.1 - (i.1 + 1) := fun h ↦ hne (Fin.ext h)
            simp only [toeplitzBandBasis_apply]; split_ifs with h <;> [omega; ring]
          · intro hmem
            exfalso; apply hmem
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩
        · simp only [hge, ↓reduceIte]
          refine Finset.sum_eq_zero fun s hs ↦ ?_
          have hle : s.1 ≤ r.1 := (Finset.mem_filter.mp hs).2
          simp only [toeplitzBandBasis_apply]; split_ifs with h <;> [omega; ring]
    simp_rw [hsplit, Finset.sum_add_distrib]
    have h1 : ∑ r : Fin n, (if r.1 + (i.1 + 1) < n then (1 : ℝ) else 0) =
        ((n - (i.1 + 1) : ℕ) : ℝ) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      congr 1
      have heq : (Finset.univ.filter fun r : Fin n ↦ r.1 + (i.1 + 1) < n) =
          Finset.univ.filter fun r : Fin n ↦ r.1 < n - (i.1 + 1) := by
        ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
      rw [heq]
      conv_rhs => rw [← Finset.card_range (n - (i.1 + 1))]
      refine Finset.card_bij (fun (r : Fin n) _ ↦ r.1) ?_ ?_ ?_
      · intro r hr; exact Finset.mem_range.mpr (Finset.mem_filter.mp hr).2
      · intro r₁ _ r₂ _ h; exact Fin.ext h
      · intro k hk
        have hkn : k < n := by have := Finset.mem_range.mp hk; omega
        exact ⟨⟨k, hkn⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hk⟩, rfl⟩
    have h2 : ∑ r : Fin n, (if i.1 + 1 ≤ r.1 then (1 : ℝ) else 0) =
        ((n - (i.1 + 1) : ℕ) : ℝ) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      congr 1
      conv_rhs => rw [← Finset.card_range (n - (i.1 + 1))]
      refine Finset.card_bij (fun (r : Fin n) _ ↦ r.1 - (i.1 + 1)) ?_ ?_ ?_
      · intro r hr
        have hle := (Finset.mem_filter.mp hr).2
        exact Finset.mem_range.mpr (by omega)
      · intro r₁ hr₁ r₂ hr₂ h
        have hle₁ := (Finset.mem_filter.mp hr₁).2
        have hle₂ := (Finset.mem_filter.mp hr₂).2
        exact Fin.ext (by omega)
      · intro k hk
        have hkn : k + (i.1 + 1) < n := by have := Finset.mem_range.mp hk; omega
        refine ⟨⟨k + (i.1 + 1), hkn⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, ?_⟩
        dsimp only; omega
    rw [h1, h2, ← Nat.cast_add, ← two_mul]
  · refine Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun s _ ↦ ?_
    have hne : i.1 + 1 ≠ j.1 + 1 := fun h ↦ hij (Fin.ext (by omega))
    simp only [toeplitzBandBasis_apply]
    split_ifs with h1 h2 <;> [omega; ring; ring; ring]

/-- Non-degenerate intended-domain witness for the symmetric Toeplitz LSIEP (`n = 3, ℓ = 2, m = 2`),
certifying linear independence, explicit diagonal Gram entries, and Loewner dominance
`B - H_F ≥ 0` for both the full and truncated Hessians. -/
theorem exists_toeplitz_lsiep_witness :
    let A := toeplitzBandBasis 3 2
    have hA₀ : (0 : Matrix (Fin 3) (Fin 3) ℝ).IsHermitian := Matrix.isHermitian_zero
    have hA : ∀ i, (A i).IsHermitian := isHermitian_toeplitzBandBasis 3 2
    let lamStar : Fin 2 → ℝ := ![-2, 0]
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let ρ := optimalPerm hA₀ hA (by decide : 2 ≤ 3) lamStar x
    let Q := orderedEigenbasis (affineMatrix 0 A x) (isHermitian_affineMatrix hA₀ hA x) ρ
    let Q₁ := orderedEigenbasis (affineMatrix 0 A x) (isHermitian_affineMatrix hA₀ hA x)
      (Equiv.refl (Fin 3))
    LinearIndependent ℝ A ∧ Monotone lamStar ∧
      gramMatrix A 0 0 = 4 ∧ gramMatrix A 1 1 = 2 ∧
      ((gramMatrix A) - fullObjectiveHessian hA₀ hA (by decide : 2 ≤ 3) lamStar x ρ Q).PosSemidef ∧
      ((gramMatrix A) - truncObjectiveHessian hA₀ hA (by decide : 2 ≤ 3) lamStar x
        (Equiv.refl (Fin 3)) Q₁).PosSemidef := by
  intro A hA₀ hA lamStar x ρ Q Q₁
  refine ⟨linearIndependent_toeplitzBandBasis (by decide : 2 < 3),
    fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [lamStar],
    by rw [gramMatrix_toeplitzBandBasis_apply]; norm_num,
    by rw [gramMatrix_toeplitzBandBasis_apply]; norm_num,
    posSemidef_gramMatrix_sub_fullObjectiveHessian hA₀ hA (by decide : 2 ≤ 3)
      (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [lamStar])
      (isOptimalPerm_optimalPerm hA₀ hA (by decide : 2 ≤ 3) lamStar x)
      (isOrderedEigenbasis_orderedEigenbasis _ _ ρ),
    posSemidef_gramMatrix_sub_truncObjectiveHessian hA₀ hA (by decide : 2 ≤ 3)
      (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [lamStar])
      (fun _ _ hij ↦ orderedEig_mono _ hij)
      (isOrderedEigenbasis_orderedEigenbasis _ _ (Equiv.refl (Fin 3)))⟩

end ToeplitzExample
end Papers.arxiv_2504_07809
end
