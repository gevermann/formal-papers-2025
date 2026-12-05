module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Syafiie, Aries Subiantoro, Vivi
   Andasari, Fernando Tadeo, "Systems of ODEs Parameters Estimation by Using Stochastic
   Newton-Raphson and Gradient Descent Methods", arXiv:2501.12856,
   https://arxiv.org/abs/2501.12856. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_12856.Defs
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Data.Fintype.Powerset
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Newton-Raphson, Gauss-Newton, and Stochastic Newton-Raphson Analysis

Formalization of the discrete derivative bounds and Section 2.1 convergence results from
`arXiv:2501.12856` (*Systems of ODEs Parameters Estimation by Using Stochastic Newton-Raphson and
Gradient Descent Methods* by S. Syafiie, A. Subiantoro, V. Andasari, and F. Tadeo):

1. **Discrete derivative bounds & polynomial exactness**: Lipschitz step-size bound
   `‖x_{d+1} - x_d‖ ≤ L * |t_{d+1} - t_d|`, boundedness of `discreteDeriv1`, and quadratic /
   uniform exactness of `discreteDeriv2`.
2. **Gauss-Newton least-squares optimality & Corollary 1.1**: characterization of the Gauss-Newton
   update `gaussNewtonStep J E a - a` via the normal equations `(Jᵀ * J) Δa = Jᵀ (-E)` as a
   Euclidean least-squares minimizer, and reduction to `squareNewtonStep` when `J` is square and
   invertible.
3. **Stochastic Newton-Raphson subset combinatorics**: exact cardinality
   `Fintype.card (SubsetIndex n r) = Nat.choose n r` and uniform sampling mass
   `(Nat.choose n r : ENNReal)⁻¹`.
4. **Theorem 1 (Quadratic convergence of Newton-Raphson)**: exact root-error identity,
   second-order Taylor remainder bound, inductive `O(q^{2^i - 1})` convergence rate, limit
   `a_i → a*`, and eventual linear contraction `‖a_{i+1} - a*‖ ≤ Ω ‖a_i - a*‖` for every `Ω > 0`.
5. **Un-normalized contraction bound counterexample**: explicit `1`-dimensional quadratic
   counterexample demonstrating that the un-normalized Eq. (19) contraction threshold fails.

## Main declarations

* `Papers.arxiv_2501_12856.norm_grid_step_le_of_lipschitz`,
  `Papers.arxiv_2501_12856.norm_discreteDeriv1_le`,
  `Papers.arxiv_2501_12856.discreteDeriv2_eq_fwdDiff2_quadratic`,
  `Papers.arxiv_2501_12856.discreteDeriv2_eq_fwdDiff2_uniform`.
* `Papers.arxiv_2501_12856.gaussNewtonStep_isLeastSquaresSol`,
  `Papers.arxiv_2501_12856.corollary_gaussNewtonStep_eq_squareNewtonStep`.
* `Papers.arxiv_2501_12856.card_subsetIndex`,
  `Papers.arxiv_2501_12856.snrUniformPMF_apply_eq_choose`.
* `Papers.arxiv_2501_12856.squareNewtonStep_sub_root`,
  `Papers.arxiv_2501_12856.norm_squareNewtonStep_sub_root_le`,
  `Papers.arxiv_2501_12856.theorem1_newton_quadratic_convergence`,
  `Papers.arxiv_2501_12856.theorem1_newton_quadratic_convergence_of_second_fderiv`.
* `Papers.arxiv_2501_12856.errata_theorem1_unnormalized_bound_counterexample`.

## Source correspondence

`MyArXivFirstArticle.tex` (`arXiv:2501.12856v1`):
* Section 2 (`\label{methodology}`, Eqs. (7), (12)): `norm_grid_step_le_of_lipschitz`,
  `norm_discreteDeriv1_le`, `discreteDeriv2_eq_fwdDiff2_quadratic`,
  `discreteDeriv2_eq_fwdDiff2_uniform`.
* Section 2.1 (Eqs. (15)–(16), labels `NR02`–`NR03`; Corollary 1.1, Eq. (27), `.tex` lines
  275–281): `gaussNewtonStep_isLeastSquaresSol`, `corollary_gaussNewtonStep_eq_squareNewtonStep`.
* Section 2.1 (Eq. (17), label `SNR01`, `.tex` lines 207–215): `card_subsetIndex`,
  `snrUniformPMF_apply_eq_choose`.
* Section 2.1 (Theorem 1, Eqs. (18)–(26), `.tex` lines 231–273): `squareNewtonStep_sub_root`,
  `norm_squareNewtonStep_sub_root_le`, `theorem1_newton_quadratic_convergence`,
  `theorem1_newton_quadratic_convergence_of_second_fderiv`.

Note on Theorem 1 (see `README.md`, Formalization Note 1, and
`errata_theorem1_unnormalized_bound_counterexample`): in Eq. (19) of `MyArXivFirstArticle.tex`,
the contraction threshold is stated using `|(∇_a g(a*))⁻¹|` and un-normalized quadratic
factors `μ_iᵀ H_j(a*) μ_i` (corresponding to an extra `|a_i - a*|²` introduced in Eq. (25)
with only one factor cancelled in Eq. (26) and the Taylor `1/2` factor omitted); for
`g(a) = a^2 - 1`, `a* = 1`, `a_0 = 3/4`, and `Ω = 5/64`, the inequality
`Ω > |g'(1)⁻¹ g''(1) μ_0²| = 1/16` holds while `|a_1 - a*| = 1/24 > (5/64) * |a_0 - a*|`.
-/

public section

open scoped Matrix NNReal RealInnerProductSpace

namespace Papers.arxiv_2501_12856

/-! ### 1. Discrete Derivative Bounds and Polynomial Exactness -/

section DiscreteDerivativeBounds

/-- Lipschitz grid-increment bound `‖x_{d+1} - x_d‖ ≤ L * |t_{d+1} - t_d|` (Section 2, Eq. (7))
whenever `x` samples an `L`-Lipschitz trajectory `X : ℝ → EuclideanSpace ℝ (Fin n)`. -/
theorem norm_grid_step_le_of_lipschitz {N n : ℕ} {L : ℝ≥0}
    {X : ℝ → EuclideanSpace ℝ (Fin n)} (hLip : LipschitzWith L X)
    (t : Fin N → ℝ) (x : Fin N → EuclideanSpace ℝ (Fin n))
    (hX : ∀ k : Fin N, X (t k) = x k) (d : Fin (N - 1)) :
    ‖x ⟨d.1 + 1, by omega⟩ - x ⟨d.1, by omega⟩‖ ≤
      (L : ℝ) * |t ⟨d.1 + 1, by omega⟩ - t ⟨d.1, by omega⟩| := by
  rw [← hX ⟨d.1 + 1, by omega⟩, ← hX ⟨d.1, by omega⟩, ← dist_eq_norm, ← Real.dist_eq]
  exact hLip.dist_le_mul (t ⟨d.1 + 1, by omega⟩) (t ⟨d.1, by omega⟩)

/-- Boundedness of the first-order forward discrete derivative `‖discreteDeriv1 t x d‖ ≤ L`
from the Lipschitz increment bound `‖x_{d+1} - x_d‖ ≤ L * |t_{d+1} - t_d|` at distinct grid
times. -/
theorem norm_discreteDeriv1_le {N n : ℕ} {L : ℝ}
    (t : Fin N → ℝ) (x : Fin N → EuclideanSpace ℝ (Fin n)) (d : Fin (N - 1))
    (ht : t ⟨d.1 + 1, by omega⟩ ≠ t ⟨d.1, by omega⟩)
    (hstep : ‖x ⟨d.1 + 1, by omega⟩ - x ⟨d.1, by omega⟩‖ ≤
      L * |t ⟨d.1 + 1, by omega⟩ - t ⟨d.1, by omega⟩|) :
    ‖discreteDeriv1 t x d‖ ≤ L := by
  rw [discreteDeriv1_apply, norm_smul, Real.norm_eq_abs, abs_inv]
  have hpos : 0 < |t ⟨d.1 + 1, by omega⟩ - t ⟨d.1, by omega⟩| :=
    abs_pos.mpr (sub_ne_zero.mpr ht)
  calc
    |t ⟨d.1 + 1, by omega⟩ - t ⟨d.1, by omega⟩|⁻¹ *
        ‖x ⟨d.1 + 1, by omega⟩ - x ⟨d.1, by omega⟩‖
      ≤ |t ⟨d.1 + 1, by omega⟩ - t ⟨d.1, by omega⟩|⁻¹ *
          (L * |t ⟨d.1 + 1, by omega⟩ - t ⟨d.1, by omega⟩|) := by gcongr
    _ = L := by field_simp [hpos.ne']

/-- Exactness of `discreteDeriv1` on affine trajectories `s ↦ c₀ + (s - t_d) • c₁`. -/
theorem discreteDeriv1_eq_fwdDiff1_affine {N n : ℕ}
    (t : Fin N → ℝ) (x : Fin N → EuclideanSpace ℝ (Fin n))
    (c₀ c₁ : EuclideanSpace ℝ (Fin n)) (d : Fin (N - 1))
    (hX : ∀ k : Fin N, c₀ + (t k - t ⟨d.1, by omega⟩) • c₁ = x k)
    (ht : t ⟨d.1 + 1, by omega⟩ ≠ t ⟨d.1, by omega⟩) :
    discreteDeriv1 t x d = c₁ := by
  rw [discreteDeriv1_eq_fwdDiff1 t x (fun s ↦ c₀ + (s - t ⟨d.1, by omega⟩) • c₁) hX d]
  exact NumericalAnalysis.fwdDiff1_affine c₀ c₁ ht

/-- Exactness of the three-point non-uniform discrete derivative `discreteDeriv2` on quadratic
trajectories `s ↦ c₀ + (s - t_d) • c₁ + (s - t_d)^2 • c₂` at pairwise distinct nodes
(Section 2, Eq. (12)). -/
theorem discreteDeriv2_eq_fwdDiff2_quadratic {N n : ℕ}
    (t : Fin N → ℝ) (x : Fin N → EuclideanSpace ℝ (Fin n))
    (c₀ c₁ c₂ : EuclideanSpace ℝ (Fin n)) (d : Fin (N - 2))
    (hX : ∀ k : Fin N,
      c₀ + (t k - t ⟨d.1, by omega⟩) • c₁ + ((t k - t ⟨d.1, by omega⟩) ^ 2) • c₂ = x k)
    (h01 : t ⟨d.1 + 1, by omega⟩ ≠ t ⟨d.1, by omega⟩)
    (h12 : t ⟨d.1 + 2, by omega⟩ ≠ t ⟨d.1 + 1, by omega⟩)
    (h02 : t ⟨d.1 + 2, by omega⟩ ≠ t ⟨d.1, by omega⟩) :
    discreteDeriv2 t x d = c₁ := by
  rw [discreteDeriv2_eq_fwdDiff2 t x
    (fun s ↦ c₀ + (s - t ⟨d.1, by omega⟩) • c₁ + ((s - t ⟨d.1, by omega⟩) ^ 2) • c₂) hX d]
  exact NumericalAnalysis.fwdDiff2_quadratic c₀ c₁ c₂ h01 h12 h02

/-- Reduction of `discreteDeriv2` on locally uniform nodes `t_{d+1} = t_d + h`,
`t_{d+2} = t_d + 2h` (`h ≠ 0`) to the standard three-point forward stencil
`(2h)⁻¹ • (-x_{d+2} + 4 • x_{d+1} - 3 • x_d)`. -/
theorem discreteDeriv2_eq_fwdDiff2_uniform {N n : ℕ}
    (t : Fin N → ℝ) (x : Fin N → EuclideanSpace ℝ (Fin n))
    (X : ℝ → EuclideanSpace ℝ (Fin n)) (hX : ∀ k : Fin N, X (t k) = x k)
    (d : Fin (N - 2)) {h : ℝ} (hh : h ≠ 0)
    (ht1 : t ⟨d.1 + 1, by omega⟩ = t ⟨d.1, by omega⟩ + h)
    (ht2 : t ⟨d.1 + 2, by omega⟩ = t ⟨d.1, by omega⟩ + 2 * h) :
    discreteDeriv2 t x d =
      (2 * h)⁻¹ • (-(x ⟨d.1 + 2, by omega⟩) + (4 : ℝ) • x ⟨d.1 + 1, by omega⟩ -
        (3 : ℝ) • x ⟨d.1, by omega⟩) := by
  rw [discreteDeriv2_eq_fwdDiff2 t x X hX d, ht1, ht2,
    NumericalAnalysis.fwdDiff2_uniform X _ hh, ← ht1, ← ht2, hX, hX, hX]

end DiscreteDerivativeBounds

/-! ### 2. Gauss-Newton Normal Equations and Square Newton-Raphson Reduction -/

section GaussNewtonOptimality

/-- The Gauss-Newton increment `Δa = gaussNewtonStep J E a - a` solves the coordinate normal
equations `(Jᵀ * J) *ᵥ Δa = Jᵀ *ᵥ (-E)` whenever `Jᵀ * J` is invertible. -/
theorem gaussNewtonStep_normal_mulVec {M m : ℕ}
    (J : Matrix (Fin M) (Fin m) ℝ) (hJ : IsUnit (Jᵀ * J))
    (E : EuclideanSpace ℝ (Fin M)) (a : EuclideanSpace ℝ (Fin m)) :
    (Jᵀ * J) *ᵥ (gaussNewtonStep J E a - a).ofLp = Jᵀ *ᵥ (-E).ofLp := by
  have hdet : IsUnit (Jᵀ * J).det := (Matrix.isUnit_iff_isUnit_det _).mp hJ
  have hsub : (gaussNewtonStep J E a - a).ofLp = -(((Jᵀ * J)⁻¹ * Jᵀ) *ᵥ E.ofLp) := by
    rw [gaussNewtonStep_apply, sub_sub_cancel_left]
    rfl
  rw [hsub, Matrix.mulVec_neg, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul, WithLp.ofLp_neg, Matrix.mulVec_neg]

/-- **Least-squares optimality of the Gauss-Newton step** (Section 2.1, Eqs. (15)–(16),
labels `NR02`–`NR03`):
when `Jᵀ * J` is nonsingular, `Δa = gaussNewtonStep J E a - a` is a Euclidean least-squares
minimizer of `‖J Δa - (-E)‖`. -/
theorem gaussNewtonStep_isLeastSquaresSol {M m : ℕ}
    (J : Matrix (Fin M) (Fin m) ℝ) (hJ : IsUnit (Jᵀ * J))
    (E : EuclideanSpace ℝ (Fin M)) (a : EuclideanSpace ℝ (Fin m)) :
    J.IsLeastSquaresSol (-E) (gaussNewtonStep J E a - a) := by
  rw [Matrix.isLeastSquaresSol_iff_normal_mulVec, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact gaussNewtonStep_normal_mulVec J hJ E a

/-- For a square nonsingular real matrix `J : Matrix (Fin m) (Fin m) ℝ`, the normal-equation
pseudoinverse `(Jᵀ * J)⁻¹ * Jᵀ` simplifies to `J⁻¹`. -/
theorem transpose_mul_self_inv_mul_transpose {m : ℕ}
    {J : Matrix (Fin m) (Fin m) ℝ} (hJ : IsUnit J) :
    (Jᵀ * J)⁻¹ * Jᵀ = J⁻¹ := by
  have hdetJ : IsUnit J.det := (Matrix.isUnit_iff_isUnit_det J).mp hJ
  have hdetJt : IsUnit Jᵀ.det := by simpa [Matrix.det_transpose] using hdetJ
  have hdetJtJ : IsUnit (Jᵀ * J).det := by rw [Matrix.det_mul]; exact hdetJt.mul hdetJ
  calc
    (Jᵀ * J)⁻¹ * Jᵀ
      = (Jᵀ * J)⁻¹ * (Jᵀ * (J * J⁻¹)) := by rw [Matrix.mul_nonsing_inv J hdetJ, Matrix.mul_one]
    _ = ((Jᵀ * J)⁻¹ * (Jᵀ * J)) * J⁻¹ := by simp only [Matrix.mul_assoc]
    _ = J⁻¹ := by rw [Matrix.nonsing_inv_mul _ hdetJtJ, Matrix.one_mul]

/-- **Corollary 1.1** (Section 2.1, Eq. (27), `.tex` lines 275–281): when `M = m` and `J` is
nonsingular, the
Gauss-Newton update `gaussNewtonStep J E a` reduces to `a - J⁻¹ E`. -/
theorem corollary_gaussNewtonStep_eq_squareNewtonStep {m : ℕ}
    {J : Matrix (Fin m) (Fin m) ℝ} (hJ : IsUnit J)
    (E : EuclideanSpace ℝ (Fin m)) (a : EuclideanSpace ℝ (Fin m)) :
    gaussNewtonStep J E a = a - J⁻¹.toEuclideanLin E := by
  rw [gaussNewtonStep_apply, transpose_mul_self_inv_mul_transpose hJ]

/-- Specialization of Corollary 1.1 to `J = jacobianMatrix g a` and `E = g a`, identifying
`gaussNewtonStep` with `squareNewtonStep`. -/
theorem corollary_gaussNewtonStep_eq_squareNewtonStep_jacobian {m : ℕ}
    (g : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (a : EuclideanSpace ℝ (Fin m)) (hJ : IsUnit (jacobianMatrix g a)) :
    gaussNewtonStep (jacobianMatrix g a) (g a) a =
      squareNewtonStep g (jacobianMatrix g) a := by
  rw [corollary_gaussNewtonStep_eq_squareNewtonStep hJ, squareNewtonStep_apply]

end GaussNewtonOptimality

/-! ### 3. Stochastic Newton-Raphson Subset Combinatorics -/

section SubsetCombinatorics

/-- The index set `SubsetIndex n r` of all `r`-element equation subsets of `{0, ..., n - 1}` has
cardinality `Nat.choose n r` (Section 2.1, `.tex` line 208). -/
theorem card_subsetIndex (n r : ℕ) :
    Fintype.card (SubsetIndex n r) = Nat.choose n r := by
  simp

/-- Under the uniform distribution `snrUniformPMF n r hr` (`r ≤ n`), every `r`-element subset `ρ`
is sampled with probability `(Nat.choose n r : ENNReal)⁻¹` (Section 2.1, `.tex` line 208). -/
theorem snrUniformPMF_apply_eq_choose (n r : ℕ) (hr : r ≤ n) (ρ : SubsetIndex n r) :
    snrUniformPMF n r hr ρ = (Nat.choose n r : ENNReal)⁻¹ := by
  rw [snrUniformPMF_apply, card_subsetIndex]

end SubsetCombinatorics

/-! ### 4. Theorem 1: Quadratic Convergence of Square Newton-Raphson -/

section QuadraticConvergence

private lemma euclideanSpace_eq_sum_single {m : ℕ} (v : EuclideanSpace ℝ (Fin m)) :
    v = ∑ l : Fin m, v l • EuclideanSpace.single l (1 : ℝ) := by
  ext j
  change v.ofLp j = (∑ l : Fin m, v.ofLp l • WithLp.toLp 2 (Pi.single l (1 : ℝ))).ofLp j
  simp [Pi.single_apply]

/-- The Euclidean linear map associated with `jacobianMatrix g a` agrees with the Fréchet
derivative `fderiv ℝ g a` on all vectors `v : EuclideanSpace ℝ (Fin m)`. -/
theorem jacobianMatrix_toEuclideanLin_eq_fderiv {m n : ℕ}
    (g : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (a v : EuclideanSpace ℝ (Fin m)) :
    (jacobianMatrix g a).toEuclideanLin v = fderiv ℝ g a v := by
  conv_lhs => rw [euclideanSpace_eq_sum_single v]
  conv_rhs => rw [euclideanSpace_eq_sum_single v]
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [map_smul, map_smul]
  congr 1
  ext j
  change ((jacobianMatrix g a) *ᵥ Pi.single l (1 : ℝ)) j =
    fderiv ℝ g a (EuclideanSpace.single l 1) j
  simp [Matrix.mulVec, dotProduct, Pi.single_apply, jacobianMatrix_apply]

/-- Second-order Taylor remainder bound on a closed ball `Metric.closedBall aStar R`: if `g` is
Fréchet differentiable on the ball and `‖fderiv ℝ (fderiv ℝ g) x‖ ≤ M_H` throughout the ball, then
`‖g aStar - g a + (jacobianMatrix g a).toEuclideanLin (a - aStar)‖ ≤`
`(1 / 2) * M_H * ‖a - aStar‖ ^ 2`. -/
theorem norm_taylor_remainder_le_of_second_fderiv_le {m n : ℕ}
    {g : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {aStar a : EuclideanSpace ℝ (Fin m)} {R M_H : ℝ}
    (hM_H : 0 ≤ M_H) (ha : a ∈ Metric.closedBall aStar R)
    (hg : ∀ x ∈ Metric.closedBall aStar R, DifferentiableAt ℝ g x)
    (hdg : ∀ x ∈ Metric.closedBall aStar R, DifferentiableAt ℝ (fderiv ℝ g) x)
    (hH : ∀ x ∈ Metric.closedBall aStar R, ‖fderiv ℝ (fderiv ℝ g) x‖ ≤ M_H) :
    ‖g aStar - g a + (jacobianMatrix g a).toEuclideanLin (a - aStar)‖ ≤
      (1 / 2 : ℝ) * M_H * ‖a - aStar‖ ^ 2 := by
  have haStar : aStar ∈ Metric.closedBall aStar R := by
    rw [Metric.mem_closedBall, dist_self]
    exact le_trans dist_nonneg (Metric.mem_closedBall.mp ha)
  have hconv : Convex ℝ (Metric.closedBall aStar R) := convex_closedBall aStar R
  have hlip : LipschitzOnWith ⟨M_H, hM_H⟩ (fderiv ℝ g) (Metric.closedBall aStar R) :=
    hconv.lipschitzOnWith_of_nnNorm_fderiv_le hdg (fun x hx ↦ hH x hx)
  set p : EuclideanSpace ℝ (Fin m) := aStar - a
  let φ : ℝ → EuclideanSpace ℝ (Fin n) := fun τ ↦ g (a + τ • p) - g a - τ • fderiv ℝ g a p
  have hφ1 : φ 1 = g aStar - g a + (jacobianMatrix g a).toEuclideanLin (a - aStar) := by
    have hp_neg : a - aStar = -p := by dsimp [p]; abel
    have h1 : a + (1 : ℝ) • p = aStar := by rw [one_smul]; dsimp [p]; exact add_sub_cancel a aStar
    dsimp [φ]
    rw [h1, one_smul, jacobianMatrix_toEuclideanLin_eq_fderiv, hp_neg, map_neg]
    abel
  rw [← hφ1]
  rcases eq_or_ne (φ 1) 0 with hφ0 | hφ_ne
  · rw [hφ0, norm_zero]
    positivity
  obtain ⟨ℓ, hℓ_norm, hℓ_apply⟩ := exists_dual_vector ℝ (φ 1) (norm_ne_zero_iff.mpr hφ_ne)
  let h : ℝ → ℝ := fun τ ↦ ℓ (φ τ) - (1 / 2 : ℝ) * M_H * ‖p‖ ^ 2 * τ ^ 2
  let h' : ℝ → ℝ := fun τ ↦
    ℓ ((fderiv ℝ g (a + τ • p) - fderiv ℝ g a) p) - M_H * ‖p‖ ^ 2 * τ
  have hseg : ∀ τ ∈ Set.Icc (0 : ℝ) 1, a + τ • p ∈ Metric.closedBall aStar R := by
    intro τ hτ
    have hcomb : a + τ • p = (1 - τ) • a + τ • aStar := by
      dsimp [p]
      module
    rw [hcomb]
    exact hconv ha haStar (sub_nonneg.mpr hτ.2) hτ.1 (sub_add_cancel 1 τ)
  have hφ_deriv : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt φ ((fderiv ℝ g (a + τ • p) - fderiv ℝ g a) p) (Set.Icc (0 : ℝ) 1) τ := by
    intro τ hτ
    have hline : HasDerivAt (fun t : ℝ ↦ a + t • p) p τ := by
      simpa only [id_eq, one_smul] using ((hasDerivAt_id τ).smul_const p).const_add a
    have h1 := ((hg (a + τ • p) (hseg τ hτ)).hasFDerivAt).comp_hasDerivAt τ hline
    have h2 : HasDerivAt (fun t : ℝ ↦ t • fderiv ℝ g a p) (fderiv ℝ g a p) τ := by
      simpa only [id_eq, one_smul] using (hasDerivAt_id τ).smul_const (fderiv ℝ g a p)
    exact ((h1.sub_const (g a)).sub h2).hasDerivWithinAt
  have hh_deriv : ∀ τ ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt h (h' τ) (Set.Icc (0 : ℝ) 1) τ := by
    intro τ hτ
    have h1 := ℓ.hasFDerivAt.comp_hasDerivWithinAt τ (hφ_deriv τ hτ)
    have hsq : HasDerivAt (fun t : ℝ ↦ t * t) (1 * τ + τ * 1) τ :=
      (hasDerivAt_id τ).mul (hasDerivAt_id τ)
    have h2 : HasDerivWithinAt (fun t : ℝ ↦ (1 / 2 : ℝ) * M_H * ‖p‖ ^ 2 * t ^ 2)
        (M_H * ‖p‖ ^ 2 * τ) (Set.Icc (0 : ℝ) 1) τ := by
      have hsq' : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * τ) τ := by
        simpa [sq, two_mul] using hsq
      refine (hsq'.const_mul ((1 / 2 : ℝ) * M_H * ‖p‖ ^ 2)).hasDerivWithinAt.congr_deriv ?_
      ring
    exact h1.sub h2
  have hh_nonpos : ∀ τ ∈ Set.Ioo (0 : ℝ) 1, h' τ ≤ 0 := by
    intro τ hτ
    have hτ_cc : τ ∈ Set.Icc (0 : ℝ) 1 := ⟨hτ.1.le, hτ.2.le⟩
    have hdist_op : ‖fderiv ℝ g (a + τ • p) - fderiv ℝ g a‖ ≤ M_H * (τ * ‖p‖) := by
      rw [← dist_eq_norm]
      calc
        dist (fderiv ℝ g (a + τ • p)) (fderiv ℝ g a)
          ≤ (⟨M_H, hM_H⟩ : ℝ≥0) * dist (a + τ • p) a :=
            hlip.dist_le_mul (a + τ • p) (hseg τ hτ_cc) a ha
        _ = M_H * (τ * ‖p‖) := by
            rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
              abs_of_nonneg hτ_cc.1]
    have hterm : ℓ ((fderiv ℝ g (a + τ • p) - fderiv ℝ g a) p) ≤ M_H * ‖p‖ ^ 2 * τ := by
      calc
        ℓ ((fderiv ℝ g (a + τ • p) - fderiv ℝ g a) p)
          ≤ ‖ℓ ((fderiv ℝ g (a + τ • p) - fderiv ℝ g a) p)‖ := le_abs_self _
        _ ≤ ‖ℓ‖ * ‖(fderiv ℝ g (a + τ • p) - fderiv ℝ g a) p‖ := ℓ.le_opNorm _
        _ ≤ 1 * (‖fderiv ℝ g (a + τ • p) - fderiv ℝ g a‖ * ‖p‖) :=
            mul_le_mul hℓ_norm.le (ContinuousLinearMap.le_opNorm _ p) (norm_nonneg _) zero_le_one
        _ ≤ 1 * ((M_H * (τ * ‖p‖)) * ‖p‖) := by gcongr
        _ = M_H * ‖p‖ ^ 2 * τ := by ring
    dsimp [h']
    linarith
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope h h' zero_lt_one
    (fun τ hτ ↦ (hh_deriv τ hτ).continuousWithinAt)
    (fun τ hτ ↦ (hh_deriv τ ⟨hτ.1.le, hτ.2.le⟩).hasDerivAt (Icc_mem_nhds hτ.1 hτ.2))
  have hh0 : h 0 = 0 := by simp [h, φ]
  have hle0 : h 1 ≤ 0 := by
    have hc_le := hh_nonpos c hc_mem
    rw [hc_eq, hh0, sub_zero, sub_zero, div_one] at hc_le
    exact hc_le
  have hp_norm : ‖p‖ = ‖a - aStar‖ := norm_sub_rev aStar a
  have hℓ_val : ℓ (φ 1) = ‖φ 1‖ := by simpa using hℓ_apply
  rw [← hℓ_val]
  have h1_le : ℓ (φ 1) - (1 / 2 : ℝ) * M_H * ‖p‖ ^ 2 * 1 ^ 2 ≤ 0 := hle0
  have hquad_eq :
      (1 / 2 : ℝ) * M_H * ‖p‖ ^ 2 * 1 ^ 2 = (1 / 2 : ℝ) * M_H * ‖a - aStar‖ ^ 2 := by
    rw [hp_norm]
    ring
  linarith [hquad_eq]

/-- **Exact root-error identity for square Newton-Raphson** (Section 2.1, Eq. (24)):
when `jacobianMatrix g a` is nonsingular and `g aStar = 0`,
`squareNewtonStep g (jacobianMatrix g) a - aStar =`
`(jacobianMatrix g a)⁻¹.toEuclideanLin`
`  (g aStar - g a + (jacobianMatrix g a).toEuclideanLin (a - aStar))`. -/
theorem squareNewtonStep_sub_root {m : ℕ}
    (g : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    {a aStar : EuclideanSpace ℝ (Fin m)}
    (hJ : IsUnit (jacobianMatrix g a)) (hroot : g aStar = 0) :
    squareNewtonStep g (jacobianMatrix g) a - aStar =
      (jacobianMatrix g a)⁻¹.toEuclideanLin
        (g aStar - g a + (jacobianMatrix g a).toEuclideanLin (a - aStar)) := by
  set J := jacobianMatrix g a
  have hdet : IsUnit J.det := (Matrix.isUnit_iff_isUnit_det J).mp hJ
  have hinv_lin : J⁻¹.toEuclideanLin (J.toEuclideanLin (a - aStar)) = a - aStar := by
    rw [Matrix.toEuclideanLin, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
      Matrix.nonsing_inv_mul J hdet, Matrix.toLpLin_one, LinearMap.id_apply]
  rw [squareNewtonStep_apply, hroot, zero_sub, map_add, map_neg, hinv_lin]
  abel

/-- **One-step quadratic error bound for square Newton-Raphson** (Section 2.1, Eq. (25)):
`‖squareNewtonStep g (jacobianMatrix g) a - aStar‖ ≤ ((1 / 2) * B_inv * M_H) * ‖a - aStar‖ ^ 2`. -/
theorem norm_squareNewtonStep_sub_root_le {m : ℕ}
    (g : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    {a aStar : EuclideanSpace ℝ (Fin m)} {B_inv M_H : ℝ}
    (hJ : IsUnit (jacobianMatrix g a)) (hroot : g aStar = 0)
    (hB : ‖(jacobianMatrix g a)⁻¹.toEuclideanLin.toContinuousLinearMap‖ ≤ B_inv)
    (hrem : ‖g aStar - g a + (jacobianMatrix g a).toEuclideanLin (a - aStar)‖ ≤
      (1 / 2 : ℝ) * M_H * ‖a - aStar‖ ^ 2) :
    ‖squareNewtonStep g (jacobianMatrix g) a - aStar‖ ≤
      ((1 / 2 : ℝ) * B_inv * M_H) * ‖a - aStar‖ ^ 2 := by
  have hB0 : 0 ≤ B_inv := le_trans (norm_nonneg _) hB
  rw [squareNewtonStep_sub_root g hJ hroot]
  calc
    ‖(jacobianMatrix g a)⁻¹.toEuclideanLin
        (g aStar - g a + (jacobianMatrix g a).toEuclideanLin (a - aStar))‖
      = ‖(jacobianMatrix g a)⁻¹.toEuclideanLin.toContinuousLinearMap
          (g aStar - g a + (jacobianMatrix g a).toEuclideanLin (a - aStar))‖ := rfl
    _ ≤ ‖(jacobianMatrix g a)⁻¹.toEuclideanLin.toContinuousLinearMap‖ *
          ‖g aStar - g a + (jacobianMatrix g a).toEuclideanLin (a - aStar)‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ B_inv * ((1 / 2 : ℝ) * M_H * ‖a - aStar‖ ^ 2) :=
        mul_le_mul hB hrem (norm_nonneg _) hB0
    _ = ((1 / 2 : ℝ) * B_inv * M_H) * ‖a - aStar‖ ^ 2 := by ring

/-- **Theorem 1: Quadratic Convergence of Newton-Raphson** (Section 2.1, Eqs. (18)–(26), `.tex`
lines 231–273):
if `C_NR = (1 / 2) * B_inv * M_H > 0` satisfies `C_NR * ‖a₀ - aStar‖ < 1` and the inverse
Jacobian and second-order Taylor remainder bounds hold on `Metric.closedBall aStar ‖a₀ - aStar‖`,
then the Newton-Raphson iterates `a_i = squareNewtonIter g a₀ i` satisfy:
1. `‖a_i - a*‖ ≤ (C_NR * ‖a₀ - a*‖) ^ (2 ^ i - 1) * ‖a₀ - a*‖` for every `i : ℕ`,
2. `a_i → a*` as `i → ∞`, and
3. for every `Ω > 0`, `‖a_{i+1} - a*‖ ≤ Ω * ‖a_i - a*‖` for all sufficiently large `i`. -/
theorem theorem1_newton_quadratic_convergence {m : ℕ}
    (g : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (a₀ aStar : EuclideanSpace ℝ (Fin m)) {B_inv M_H : ℝ}
    (hC_pos : 0 < (1 / 2 : ℝ) * B_inv * M_H)
    (hq : ((1 / 2 : ℝ) * B_inv * M_H) * ‖a₀ - aStar‖ < 1)
    (hroot : g aStar = 0)
    (hJ : ∀ x ∈ Metric.closedBall aStar ‖a₀ - aStar‖, IsUnit (jacobianMatrix g x))
    (hB : ∀ x ∈ Metric.closedBall aStar ‖a₀ - aStar‖,
      ‖(jacobianMatrix g x)⁻¹.toEuclideanLin.toContinuousLinearMap‖ ≤ B_inv)
    (hrem : ∀ x ∈ Metric.closedBall aStar ‖a₀ - aStar‖,
      ‖g aStar - g x + (jacobianMatrix g x).toEuclideanLin (x - aStar)‖ ≤
        (1 / 2 : ℝ) * M_H * ‖x - aStar‖ ^ 2) :
    (∀ i : ℕ, ‖squareNewtonIter g a₀ i - aStar‖ ≤
        (((1 / 2 : ℝ) * B_inv * M_H) * ‖a₀ - aStar‖) ^ (2 ^ i - 1) * ‖a₀ - aStar‖) ∧
      Filter.Tendsto (fun i ↦ squareNewtonIter g a₀ i) Filter.atTop (nhds aStar) ∧
      (∀ Ω > 0, ∀ᶠ i in Filter.atTop,
        ‖squareNewtonIter g a₀ (i + 1) - aStar‖ ≤ Ω * ‖squareNewtonIter g a₀ i - aStar‖) := by
  set C_NR : ℝ := (1 / 2 : ℝ) * B_inv * M_H
  set e₀ : ℝ := ‖a₀ - aStar‖
  set q : ℝ := C_NR * e₀
  have hq0 : 0 ≤ q := mul_nonneg hC_pos.le (norm_nonneg _)
  have hrate : ∀ i : ℕ, ‖squareNewtonIter g a₀ i - aStar‖ ≤ q ^ (2 ^ i - 1) * e₀ := by
    intro i
    induction i with
    | zero =>
      simp [e₀]
    | succ i ih =>
      have hpow_le : q ^ (2 ^ i - 1) ≤ 1 := pow_le_one₀ hq0 hq.le
      have hmem : squareNewtonIter g a₀ i ∈ Metric.closedBall aStar e₀ := by
        rw [Metric.mem_closedBall, dist_eq_norm]
        exact ih.trans (mul_le_of_le_one_left (norm_nonneg _) hpow_le)
      have hstep := norm_squareNewtonStep_sub_root_le g (hJ _ hmem) hroot (hB _ hmem) (hrem _ hmem)
      rw [squareNewtonIter_succ]
      have hexp : (2 ^ i - 1) * 2 + 1 = 2 ^ (i + 1) - 1 := by
        have h2i : 1 ≤ 2 ^ i := Nat.one_le_two_pow
        rw [pow_succ']
        omega
      calc
        ‖squareNewtonStep g (jacobianMatrix g) (squareNewtonIter g a₀ i) - aStar‖
          ≤ C_NR * ‖squareNewtonIter g a₀ i - aStar‖ ^ 2 := hstep
        _ ≤ C_NR * (q ^ (2 ^ i - 1) * e₀) ^ 2 := by gcongr
        _ = (q ^ (2 ^ i - 1)) ^ 2 * q * e₀ := by dsimp [q]; ring
        _ = q ^ ((2 ^ i - 1) * 2 + 1) * e₀ := by rw [← pow_mul, ← pow_succ]
        _ = q ^ (2 ^ (i + 1) - 1) * e₀ := by rw [hexp]
  have hmem_all : ∀ i : ℕ, squareNewtonIter g a₀ i ∈ Metric.closedBall aStar e₀ := by
    intro i
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact (hrate i).trans (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hq0 hq.le))
  have htendsto : Filter.Tendsto (fun i ↦ squareNewtonIter g a₀ i) Filter.atTop (nhds aStar) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun i ↦ ?_)
      (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq).mul_const e₀)
    have hle_exp : i ≤ 2 ^ i - 1 := by
      have hlt : i < 2 ^ i := Nat.lt_two_pow_self
      omega
    exact (hrate i).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hq0 hq.le hle_exp) (norm_nonneg _))
  refine ⟨hrate, htendsto, fun Ω hΩ ↦ ?_⟩
  have hnorm_zero : Filter.Tendsto
      (fun i ↦ C_NR * ‖squareNewtonIter g a₀ i - aStar‖) Filter.atTop (nhds 0) := by
    simpa using (tendsto_iff_norm_sub_tendsto_zero.mp htendsto).const_mul C_NR
  filter_upwards [(tendsto_order.1 hnorm_zero).2 Ω hΩ] with i hi
  have hmem := hmem_all i
  have hstep := norm_squareNewtonStep_sub_root_le g (hJ _ hmem) hroot (hB _ hmem) (hrem _ hmem)
  rw [squareNewtonIter_succ]
  calc
    ‖squareNewtonStep g (jacobianMatrix g) (squareNewtonIter g a₀ i) - aStar‖
      ≤ C_NR * ‖squareNewtonIter g a₀ i - aStar‖ ^ 2 := hstep
    _ = (C_NR * ‖squareNewtonIter g a₀ i - aStar‖) * ‖squareNewtonIter g a₀ i - aStar‖ := by ring
    _ ≤ Ω * ‖squareNewtonIter g a₀ i - aStar‖ :=
        mul_le_mul_of_nonneg_right hi.le (norm_nonneg _)

/-- **Theorem 1 (differentiability form)**: derives the second-order Taylor remainder hypothesis
of `theorem1_newton_quadratic_convergence` directly from Fréchet differentiability of `g` and
`fderiv ℝ g` with `‖fderiv ℝ (fderiv ℝ g) x‖ ≤ M_H` on `Metric.closedBall aStar ‖a₀ - aStar‖`. -/
theorem theorem1_newton_quadratic_convergence_of_second_fderiv {m : ℕ}
    (g : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (a₀ aStar : EuclideanSpace ℝ (Fin m)) {B_inv M_H : ℝ}
    (hB_pos : 0 < B_inv) (hM_pos : 0 < M_H)
    (hq : ((1 / 2 : ℝ) * B_inv * M_H) * ‖a₀ - aStar‖ < 1)
    (hroot : g aStar = 0)
    (hg : ∀ x ∈ Metric.closedBall aStar ‖a₀ - aStar‖, DifferentiableAt ℝ g x)
    (hdg : ∀ x ∈ Metric.closedBall aStar ‖a₀ - aStar‖, DifferentiableAt ℝ (fderiv ℝ g) x)
    (hH : ∀ x ∈ Metric.closedBall aStar ‖a₀ - aStar‖, ‖fderiv ℝ (fderiv ℝ g) x‖ ≤ M_H)
    (hJ : ∀ x ∈ Metric.closedBall aStar ‖a₀ - aStar‖, IsUnit (jacobianMatrix g x))
    (hB : ∀ x ∈ Metric.closedBall aStar ‖a₀ - aStar‖,
      ‖(jacobianMatrix g x)⁻¹.toEuclideanLin.toContinuousLinearMap‖ ≤ B_inv) :
    (∀ i : ℕ, ‖squareNewtonIter g a₀ i - aStar‖ ≤
        (((1 / 2 : ℝ) * B_inv * M_H) * ‖a₀ - aStar‖) ^ (2 ^ i - 1) * ‖a₀ - aStar‖) ∧
      Filter.Tendsto (fun i ↦ squareNewtonIter g a₀ i) Filter.atTop (nhds aStar) ∧
      (∀ Ω > 0, ∀ᶠ i in Filter.atTop,
        ‖squareNewtonIter g a₀ (i + 1) - aStar‖ ≤ Ω * ‖squareNewtonIter g a₀ i - aStar‖) :=
  theorem1_newton_quadratic_convergence g a₀ aStar (by positivity) hq hroot hJ hB
    (fun x hx ↦ norm_taylor_remainder_le_of_second_fderiv_le hM_pos.le hx hg hdg hH)

end QuadraticConvergence

/-! ### 5. Counterexample to Un-normalized Eq. (19) Contraction Threshold -/

section UnnormalizedThresholdCounterexample

private noncomputable def quadCounterexampleFn (a : EuclideanSpace ℝ (Fin 1)) :
    EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 fun _ : Fin 1 ↦ (a 0) ^ 2 - 1

private lemma hasFDerivAt_quadCounterexampleFn (a : EuclideanSpace ℝ (Fin 1)) :
    HasFDerivAt quadCounterexampleFn
      (((2 * a 0) •
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1))
          (EuclideanSpace.single (0 : Fin 1) 1))).smulRight
        (WithLp.toLp 2 fun _ : Fin 1 ↦ (1 : ℝ))) a := by
  let proj0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
    InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1))
      (EuclideanSpace.single (0 : Fin 1) 1)
  have hproj0 : ∀ x : EuclideanSpace ℝ (Fin 1), proj0 x = x 0 := by
    intro x
    simp [proj0, EuclideanSpace.inner_single_left]
  have hp : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) proj0 a := by
    have hfun : (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) = proj0 := funext fun x ↦ (hproj0 x).symm
    rw [hfun]
    exact proj0.hasFDerivAt
  have hscalar : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 1) ↦ (x 0) ^ 2 - 1)
      ((2 * a 0) • proj0) a := by
    have hmul : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0 * x 0)
        (a 0 • proj0 + a 0 • proj0) a := hp.mul hp
    have hsq : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 1) ↦ (x 0) ^ 2)
        ((2 * a 0) • proj0) a := by
      simpa only [sq, two_mul, add_smul] using hmul
    exact hsq.sub_const (1 : ℝ)
  have heq : quadCounterexampleFn =
      fun x : EuclideanSpace ℝ (Fin 1) ↦
        ((x 0) ^ 2 - 1) • (WithLp.toLp 2 fun _ : Fin 1 ↦ (1 : ℝ)) := by
    ext x j
    simp [quadCounterexampleFn]
  rw [heq]
  exact hscalar.smul_const (WithLp.toLp 2 fun _ : Fin 1 ↦ (1 : ℝ))

/-- **Counterexample to the un-normalized Eq. (19) bound**: for `m = 1`, `g(a) = a ^ 2 - 1`,
root `a* = 1`, iterate `a₀ = 3 / 4`, and `Ω = 5 / 64`, the un-normalized inequality
`Ω > (1 / 2) * |(1 / 4) * 2 * (1 / 4)|` holds, yet
`‖squareNewtonStep g (jacobianMatrix g) a₀ - a*‖ = 1 / 24 > (5 / 64) * ‖a₀ - a*‖`. -/
theorem errata_theorem1_unnormalized_bound_counterexample :
    ∃ (g : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (a₀ aStar : EuclideanSpace ℝ (Fin 1)) (Ω : ℝ),
      g aStar = 0 ∧
      IsUnit (jacobianMatrix g a₀) ∧
      Ω > (1 / 2 : ℝ) * |(1 / 4 : ℝ) * 2 * (1 / 4 : ℝ)| ∧
      ‖squareNewtonStep g (jacobianMatrix g) a₀ - aStar‖ = 1 / 24 ∧
      (5 / 64 : ℝ) * ‖a₀ - aStar‖ < ‖squareNewtonStep g (jacobianMatrix g) a₀ - aStar‖ := by
  let aStar : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
  let a₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (3 / 4 : ℝ)
  let Ω : ℝ := 5 / 64
  have hroot : quadCounterexampleFn aStar = 0 := by
    ext j
    simp [quadCounterexampleFn, aStar]
  have hjac : jacobianMatrix quadCounterexampleFn a₀ =
      Matrix.of fun (_ _ : Fin 1) ↦ (3 / 2 : ℝ) := by
    ext j l
    fin_cases j
    fin_cases l
    rw [jacobianMatrix_apply, (hasFDerivAt_quadCounterexampleFn a₀).fderiv]
    simp [a₀, ContinuousLinearMap.smulRight_apply]
    norm_num
  have hJ_unit : IsUnit (jacobianMatrix quadCounterexampleFn a₀) := by
    rw [Matrix.isUnit_iff_isUnit_det, hjac, Matrix.det_fin_one]
    norm_num
  have hJ_inv : (jacobianMatrix quadCounterexampleFn a₀)⁻¹ =
      Matrix.of fun (_ _ : Fin 1) ↦ (2 / 3 : ℝ) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [hjac]
    ext j l
    fin_cases j
    fin_cases l
    simp [Matrix.mul_apply]
  have ha₀_norm : ‖a₀ - aStar‖ = 1 / 4 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]
    simp [a₀, aStar]
    norm_num
  have hstep_norm : ‖squareNewtonStep quadCounterexampleFn
      (jacobianMatrix quadCounterexampleFn) a₀ - aStar‖ = 1 / 24 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]
    simp only [squareNewtonStep_apply, hJ_inv, PiLp.sub_apply, Matrix.toEuclideanLin,
      Matrix.toLpLin_apply]
    simp [quadCounterexampleFn, a₀, aStar, Matrix.mulVec, dotProduct]
    norm_num
  refine ⟨quadCounterexampleFn, a₀, aStar, Ω, hroot, hJ_unit, ?_, hstep_norm, ?_⟩
  · dsimp [Ω]
    norm_num
  · rw [ha₀_norm, hstep_norm]
    norm_num

end UnnormalizedThresholdCounterexample

end Papers.arxiv_2501_12856
