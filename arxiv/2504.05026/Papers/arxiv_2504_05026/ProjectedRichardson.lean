module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Eigel, Cosmas Heiß, Janina E.
   Schütte, "Multi-level Neural Networks for high-dimensional parametric obstacle problems",
   arXiv:2504.05026 (v1), https://arxiv.org/abs/2504.05026. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_05026.ObstacleProblem

/-!
# Projected Richardson Iteration and Spectral Contraction

This module formalizes Subsection 4.1 and the spectral
contraction analysis in Appendix A of Martin Eigel,
Cosmas Heiß, and Janina E. Schütte, *Multi-level Neural Networks for high-dimensional parametric
obstacle problems* (`arXiv:2504.05026v1`), under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Componentwise obstacle projection and Euclidean vs. energy norm equivalence**:
   * Pointwise projection `obstacleProj obs_vec x i = max (x i) (obs_vec i)`, idempotence
     (`obstacleProj_idem`), and 1-Lipschitz non-expansiveness in both the Chebyshev (`ℓ^∞`) norm
     (`abs_obstacleProj_sub_le`) and the Euclidean `ℓ^2` norm `l2NormVec`
     (`l2NormVec_obstacleProj_sub_le`).
   * Identification `l2NormVec x = ‖WithLp.toLp 2 x‖` (`l2NormVec_eq_norm_toLp`) and two-sided
     spectral norm equivalence
     `√λ_min(A) * l2NormVec x ≤ discreteEnergyNorm A x ≤ √λ_max(A) * l2NormVec x` for any
     symmetric positive definite matrix `A`
     (`sqrt_minEigenvalue_mul_l2NormVec_le_discreteEnergyNorm`,
     `discreteEnergyNorm_le_sqrt_maxEigenvalue_mul_l2NormVec`).
2. **Projected Richardson iteration and fixed-point characterization**:
   * Iteration step `projectedRichardsonStep A f_vec obs_vec ω u` and iterates
     `projectedRichardsonIter A f_vec obs_vec ω m` initialized at `obs_vec`.
   * Exact equivalence between discrete obstacle solutions `IsDiscreteObstacleSol A f_vec obs_vec u`
     and fixed points of `projectedRichardsonStep A f_vec obs_vec ω` for `0 < ω`
     (`isDiscreteObstacleSol_iff_projectedRichardsonStep_eq`,
     `projectedRichardsonStep_eq_self_of_sol`).
3. **Spectral contraction and parameter-independent damping**
   (`\label{lm: subspace contraction}` / `\label{theorem:omega>gamma}`):
   * Orthonormal eigenvector basis decomposition (`Matrix.IsHermitian.eigenvectorBasis`)
     establishing the sharp contraction factor `1 - ω * λ_min(A)` for `0 < ω ≤ λ_max(A)⁻¹` in
     both `l2NormVec` (`l2NormVec_one_sub_smul_mulVec_le`) and `discreteEnergyNorm A`
     (`discreteEnergyNorm_one_sub_smul_mulVec_le`).
   * Strict positive definiteness from positive diagonal quadratic form
     (`posDef_stiffnessMatrix_of_pos`) and parameter-uniform damping bound
     `0 < ω ≤ (C_ub * C_Vh ^ 2 * σ_max(M))⁻¹` (`damping_contraction_uniform`).
4. **Geometric convergence and logarithmic iteration count**:
   * Geometric decay `(1 - ω * λ_min(A)) ^ m` in `l2NormVec`
     (`l2NormVec_projectedRichardsonIter_sub_le`) and `√κ₂(A) * (1 - ω * λ_min(A)) ^ m` in
     `discreteEnergyNorm A` (`discreteEnergyNorm_projectedRichardsonIter_sub_le`), together with
     logarithmic iteration complexity `m ≥ log(ε / 2) / log γ` (`pow_le_of_log_div_log_le`,
     `pow_le_half_eps_of_log_div_log_le`).
-/

@[expose] public section

open Matrix
open scoped RealInnerProductSpace

namespace Papers.arxiv_2504_05026

/-! ### 1. Componentwise Obstacle Projection and Euclidean vs. Energy Norm Equivalence -/

section ProjectionAndNorms

variable {N : ℕ}

/-- Componentwise obstacle projection `(P_obs x)_i = max (x i) (obs_vec i)` onto
`{v : Fin N → ℝ | ∀ i, obs_vec i ≤ v i}`. -/
def obstacleProj (obs_vec x : Fin N → ℝ) : Fin N → ℝ :=
  fun i ↦ max (x i) (obs_vec i)

/-- Definitional unfolding of `obstacleProj`. -/
theorem obstacleProj_def (obs_vec x : Fin N → ℝ) :
    obstacleProj obs_vec x = fun i ↦ max (x i) (obs_vec i) :=
  rfl

/-- Coordinatewise evaluation of `obstacleProj`. -/
@[simp, grind =]
theorem obstacleProj_apply (obs_vec x : Fin N → ℝ) (i : Fin N) :
    obstacleProj obs_vec x i = max (x i) (obs_vec i) :=
  rfl

/-- Every coordinate of `obstacleProj obs_vec x` lies above or equal to `obs_vec`. -/
theorem obstacleProj_ge (obs_vec x : Fin N → ℝ) (i : Fin N) :
    obs_vec i ≤ obstacleProj obs_vec x i :=
  le_max_right _ _

/-- Every coordinate of `obstacleProj obs_vec x` lies above or equal to `x`. -/
theorem le_obstacleProj (obs_vec x : Fin N → ℝ) (i : Fin N) :
    x i ≤ obstacleProj obs_vec x i :=
  le_max_left _ _

/-- `obstacleProj obs_vec` fixes every vector `x` satisfying `∀ i, obs_vec i ≤ x i`. -/
theorem obstacleProj_eq_self {obs_vec x : Fin N → ℝ} (hx : ∀ i, obs_vec i ≤ x i) :
    obstacleProj obs_vec x = x := by
  ext i
  exact max_eq_left (hx i)

/-- Idempotence of `obstacleProj obs_vec`. -/
theorem obstacleProj_idem (obs_vec x : Fin N → ℝ) :
    obstacleProj obs_vec (obstacleProj obs_vec x) = obstacleProj obs_vec x :=
  obstacleProj_eq_self (obstacleProj_ge obs_vec x)

/-- Componentwise `1`-Lipschitz property of `obstacleProj obs_vec`:
`|max (x i) (obs_vec i) - max (y i) (obs_vec i)| ≤ |x i - y i|`. -/
theorem abs_obstacleProj_sub_le (obs_vec x y : Fin N → ℝ) (i : Fin N) :
    |obstacleProj obs_vec x i - obstacleProj obs_vec y i| ≤ |x i - y i| :=
  abs_max_sub_max_le_abs (x i) (y i) (obs_vec i)

/-- Euclidean `ℓ^2` norm `‖x‖_2 = √(∑ i, (x i)^2)` on coefficient vectors `Fin N → ℝ`. -/
noncomputable def l2NormVec (x : Fin N → ℝ) : ℝ :=
  Real.sqrt (∑ i : Fin N, x i ^ 2)

/-- Definitional unfolding of `l2NormVec`. -/
theorem l2NormVec_def (x : Fin N → ℝ) :
    l2NormVec x = Real.sqrt (∑ i : Fin N, x i ^ 2) :=
  rfl

/-- Nonnegativity of `l2NormVec`. -/
theorem l2NormVec_nonneg (x : Fin N → ℝ) : 0 ≤ l2NormVec x :=
  Real.sqrt_nonneg _

/-- Squared `l2NormVec` identity `l2NormVec x ^ 2 = ∑ i, x i ^ 2`. -/
theorem l2NormVec_sq (x : Fin N → ℝ) :
    l2NormVec x ^ 2 = ∑ i : Fin N, x i ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Identification of `l2NormVec x ^ 2` with the dot product `x ⬝ᵥ x`. -/
theorem l2NormVec_sq_eq_dotProduct (x : Fin N → ℝ) :
    l2NormVec x ^ 2 = dotProduct x x := by
  rw [l2NormVec_sq, dotProduct]
  exact Finset.sum_congr rfl fun i _ ↦ sq (x i)

/-- Exact identification of `l2NormVec x` with the norm on `EuclideanSpace ℝ (Fin N)`. -/
theorem l2NormVec_eq_norm_toLp (x : Fin N → ℝ) :
    l2NormVec x = ‖WithLp.toLp 2 x‖ := by
  have hsq : l2NormVec x ^ 2 = ‖WithLp.toLp 2 x‖ ^ 2 := by
    rw [l2NormVec_sq, EuclideanSpace.real_norm_sq_eq]
  nlinarith [l2NormVec_nonneg x, norm_nonneg (WithLp.toLp 2 x)]

/-- Euclidean `ℓ^2` norm of the zero vector. -/
@[simp]
theorem l2NormVec_zero : l2NormVec (0 : Fin N → ℝ) = 0 := by
  simp [l2NormVec_def]

/-- Euclidean `ℓ^2` `1`-Lipschitz contraction of `obstacleProj obs_vec`:
`l2NormVec (obstacleProj obs_vec x - obstacleProj obs_vec y) ≤ l2NormVec (x - y)`. -/
theorem l2NormVec_obstacleProj_sub_le (obs_vec x y : Fin N → ℝ) :
    l2NormVec (obstacleProj obs_vec x - obstacleProj obs_vec y) ≤ l2NormVec (x - y) := by
  rw [l2NormVec_def, l2NormVec_def]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
  simp only [Pi.sub_apply]
  have habs := abs_obstacleProj_sub_le obs_vec x y i
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs 2

private lemma dotProduct_mulVec_nonneg_of_posDef {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : A.PosDef) (x : Fin N → ℝ) : 0 ≤ dotProduct x (A *ᵥ x) := by
  by_cases hx : x = 0
  · simp [hx]
  · simpa only [star_trivial] using (hA.dotProduct_mulVec_pos hx).le

private lemma minEigenvalue_nonneg_of_posDef {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : A.PosDef) : 0 ≤ hA.isHermitian.isSymm.minEigenvalue := by
  cases isEmpty_or_nonempty (Fin N) with
  | inl hemp =>
    rw [IsSymm.minEigenvalue_def, Set.range_eq_empty_iff.mpr hemp, Real.sInf_empty]
  | inr hne => exact hA.isSymm_minEigenvalue_pos.le

private lemma maxEigenvalue_nonneg_of_posDef {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : A.PosDef) : 0 ≤ hA.isHermitian.isSymm.maxEigenvalue := by
  cases isEmpty_or_nonempty (Fin N) with
  | inl hemp =>
    rw [IsSymm.maxEigenvalue_def, Set.range_eq_empty_iff.mpr hemp, Real.sSup_empty]
  | inr hne => exact hA.maxEigenvalue_pos.le

/-- Lower spectral equivalence between the Euclidean `ℓ^2` norm and the `A`-energy norm for any
symmetric positive definite matrix `A`:
`√λ_min(A) * l2NormVec x ≤ discreteEnergyNorm A x`. -/
theorem sqrt_minEigenvalue_mul_l2NormVec_le_discreteEnergyNorm
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.PosDef) (x : Fin N → ℝ) :
    Real.sqrt hA.isHermitian.isSymm.minEigenvalue * l2NormVec x ≤ discreteEnergyNorm A x := by
  rw [discreteEnergyNorm_def, l2NormVec_def,
    ← Real.sqrt_mul (minEigenvalue_nonneg_of_posDef hA)]
  refine Real.sqrt_le_sqrt ?_
  have hdot : (∑ i : Fin N, x i ^ 2) = dotProduct x x := by
    rw [dotProduct]
    exact Finset.sum_congr rfl fun i _ ↦ sq (x i)
  rw [hdot]
  exact hA.isHermitian.isSymm.minEigenvalue_mul_dotProduct_le x

/-- Upper spectral equivalence between the `A`-energy norm and the Euclidean `ℓ^2` norm for any
symmetric positive definite matrix `A`:
`discreteEnergyNorm A x ≤ √λ_max(A) * l2NormVec x`. -/
theorem discreteEnergyNorm_le_sqrt_maxEigenvalue_mul_l2NormVec
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.PosDef) (x : Fin N → ℝ) :
    discreteEnergyNorm A x ≤ Real.sqrt hA.isHermitian.isSymm.maxEigenvalue * l2NormVec x := by
  rw [discreteEnergyNorm_def, l2NormVec_def,
    ← Real.sqrt_mul (maxEigenvalue_nonneg_of_posDef hA)]
  refine Real.sqrt_le_sqrt ?_
  have hdot : (∑ i : Fin N, x i ^ 2) = dotProduct x x := by
    rw [dotProduct]
    exact Finset.sum_congr rfl fun i _ ↦ sq (x i)
  rw [hdot]
  exact hA.isHermitian.isSymm.dotProduct_mulVec_le_maxEigenvalue_mul x

end ProjectionAndNorms

/-! ### 2. Projected Richardson Iteration and Fixed-Point Equivalence -/

section ProjectedRichardsonIter

variable {N : ℕ}

/-- One step of the projected Richardson iteration:
`u ↦ obstacleProj obs_vec (u + ω • (f_vec - A *ᵥ u))`. -/
def projectedRichardsonStep (A : Matrix (Fin N) (Fin N) ℝ)
    (f_vec obs_vec : Fin N → ℝ) (ω : ℝ) (u : Fin N → ℝ) : Fin N → ℝ :=
  obstacleProj obs_vec (u + ω • (f_vec - A *ᵥ u))

/-- Definitional unfolding of `projectedRichardsonStep`. -/
theorem projectedRichardsonStep_def (A : Matrix (Fin N) (Fin N) ℝ)
    (f_vec obs_vec : Fin N → ℝ) (ω : ℝ) (u : Fin N → ℝ) :
    projectedRichardsonStep A f_vec obs_vec ω u =
      obstacleProj obs_vec (u + ω • (f_vec - A *ᵥ u)) :=
  rfl

/-- Componentwise evaluation of `projectedRichardsonStep`. -/
@[simp, grind =]
theorem projectedRichardsonStep_apply (A : Matrix (Fin N) (Fin N) ℝ)
    (f_vec obs_vec : Fin N → ℝ) (ω : ℝ) (u : Fin N → ℝ) (i : Fin N) :
    projectedRichardsonStep A f_vec obs_vec ω u i =
      max (u i + ω * (f_vec i - (A *ᵥ u) i)) (obs_vec i) :=
  rfl

/-- Every coordinate of `projectedRichardsonStep` lies above or equal to the obstacle `obs_vec`. -/
theorem obstacle_le_projectedRichardsonStep (A : Matrix (Fin N) (Fin N) ℝ)
    (f_vec obs_vec : Fin N → ℝ) (ω : ℝ) (u : Fin N → ℝ) (i : Fin N) :
    obs_vec i ≤ projectedRichardsonStep A f_vec obs_vec ω u i :=
  le_max_right _ _

/-- `m`-step projected Richardson iteration initialized at `u^(0) = obs_vec`. -/
def projectedRichardsonIter (A : Matrix (Fin N) (Fin N) ℝ)
    (f_vec obs_vec : Fin N → ℝ) (ω : ℝ) : ℕ → (Fin N → ℝ)
  | 0 => obs_vec
  | k + 1 =>
      projectedRichardsonStep A f_vec obs_vec ω
        (projectedRichardsonIter A f_vec obs_vec ω k)

/-- Initial iterate `u^(0) = obs_vec` of `projectedRichardsonIter`. -/
@[simp]
theorem projectedRichardsonIter_zero (A : Matrix (Fin N) (Fin N) ℝ)
    (f_vec obs_vec : Fin N → ℝ) (ω : ℝ) :
    projectedRichardsonIter A f_vec obs_vec ω 0 = obs_vec :=
  rfl

/-- Inductive step `u^(k+1) = projectedRichardsonStep A f_vec obs_vec ω u^(k)`. -/
@[simp]
theorem projectedRichardsonIter_succ (A : Matrix (Fin N) (Fin N) ℝ)
    (f_vec obs_vec : Fin N → ℝ) (ω : ℝ) (k : ℕ) :
    projectedRichardsonIter A f_vec obs_vec ω (k + 1) =
      projectedRichardsonStep A f_vec obs_vec ω
        (projectedRichardsonIter A f_vec obs_vec ω k) :=
  rfl

/-- Every iterate `projectedRichardsonIter A f_vec obs_vec ω k` remains admissible above
`obs_vec`. -/
theorem obstacle_le_projectedRichardsonIter (A : Matrix (Fin N) (Fin N) ℝ)
    (f_vec obs_vec : Fin N → ℝ) (ω : ℝ) (k : ℕ) (i : Fin N) :
    obs_vec i ≤ projectedRichardsonIter A f_vec obs_vec ω k i := by
  cases k with
  | zero => exact le_rfl
  | succ k => exact obstacle_le_projectedRichardsonStep A f_vec obs_vec ω _ i

/-- Exact fixed-point characterization of discrete obstacle solutions (`0 < ω`):
`IsDiscreteObstacleSol A f_vec obs_vec u ↔ projectedRichardsonStep A f_vec obs_vec ω u = u`. -/
theorem isDiscreteObstacleSol_iff_projectedRichardsonStep_eq
    {A : Matrix (Fin N) (Fin N) ℝ} {f_vec obs_vec u : Fin N → ℝ} {ω : ℝ} (hω : 0 < ω) :
    IsDiscreteObstacleSol A f_vec obs_vec u ↔
      projectedRichardsonStep A f_vec obs_vec ω u = u := by
  rw [isDiscreteObstacleSol_iff_isLCPSolution, Complementarity.isLCPSolution_def,
    Complementarity.isNCPSolution_iff_max_eq (η := fun _ ↦ ω) (fun _ ↦ hω)]
  constructor
  · intro hmax
    ext i
    have hi := hmax i
    simp only [Pi.sub_apply, Pi.add_apply] at hi
    have harg : (u i - obs_vec i) - ω * ((A *ᵥ (u - obs_vec)) i + ((A *ᵥ obs_vec) i - f_vec i)) =
        (u i + ω * (f_vec i - (A *ᵥ u) i)) - obs_vec i := by
      rw [mulVec_sub]
      simp only [Pi.sub_apply]
      ring
    rw [harg] at hi
    rw [projectedRichardsonStep_apply]
    rcases le_total (u i + ω * (f_vec i - (A *ᵥ u) i)) (obs_vec i) with hle | hge
    · have hle0 : (u i + ω * (f_vec i - (A *ᵥ u) i)) - obs_vec i ≤ 0 := sub_nonpos.mpr hle
      rw [max_eq_right hle0] at hi
      rw [max_eq_right hle]
      linarith
    · have hge0 : 0 ≤ (u i + ω * (f_vec i - (A *ᵥ u) i)) - obs_vec i := sub_nonneg.mpr hge
      rw [max_eq_left hge0] at hi
      rw [max_eq_left hge]
      linarith
  · intro hfix i
    have hi := congrFun hfix i
    rw [projectedRichardsonStep_apply] at hi
    simp only [Pi.sub_apply, Pi.add_apply]
    have harg : (u i - obs_vec i) - ω * ((A *ᵥ (u - obs_vec)) i + ((A *ᵥ obs_vec) i - f_vec i)) =
        (u i + ω * (f_vec i - (A *ᵥ u) i)) - obs_vec i := by
      rw [mulVec_sub]
      simp only [Pi.sub_apply]
      ring
    rw [harg]
    rcases le_total (u i + ω * (f_vec i - (A *ᵥ u) i)) (obs_vec i) with hle | hge
    · rw [max_eq_right hle] at hi
      rw [max_eq_right (sub_nonpos.mpr hle), hi, sub_self]
    · rw [max_eq_left hge] at hi
      rw [max_eq_left (sub_nonneg.mpr hge), hi]

/-- Every discrete obstacle solution `u` is a fixed point of `projectedRichardsonStep` for
`0 < ω`. -/
theorem projectedRichardsonStep_eq_self_of_sol
    {A : Matrix (Fin N) (Fin N) ℝ} {f_vec obs_vec u : Fin N → ℝ} {ω : ℝ} (hω : 0 < ω)
    (hsol : IsDiscreteObstacleSol A f_vec obs_vec u) :
    projectedRichardsonStep A f_vec obs_vec ω u = u :=
  (isDiscreteObstacleSol_iff_projectedRichardsonStep_eq hω).mp hsol

end ProjectedRichardsonIter

/-! ### 3. Spectral Contraction and Parameter-Independent Damping -/

section SpectralContraction

private lemma spectral_richardson_expansions {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : A.PosDef) (ω : ℝ) (w : Fin N → ℝ) :
    let hH := hA.isHermitian
    let b := hH.eigenvectorBasis
    let x : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 w
    (∀ i : Fin N, 0 < hH.eigenvalues i ∧
      hH.isSymm.minEigenvalue ≤ hH.eigenvalues i ∧
      hH.eigenvalues i ≤ hH.isSymm.maxEigenvalue) ∧
    l2NormVec w ^ 2 = ∑ i : Fin N, (b.repr x i) ^ 2 ∧
    discreteEnergyNorm A w ^ 2 = ∑ i : Fin N, hH.eigenvalues i * (b.repr x i) ^ 2 ∧
    l2NormVec ((1 - ω • A) *ᵥ w) ^ 2 =
      ∑ i : Fin N, (1 - ω * hH.eigenvalues i) ^ 2 * (b.repr x i) ^ 2 ∧
    discreteEnergyNorm A ((1 - ω • A) *ᵥ w) ^ 2 =
      ∑ i : Fin N, hH.eigenvalues i * (1 - ω * hH.eigenvalues i) ^ 2 * (b.repr x i) ^ 2 := by
  intro hH b x
  have heig_bounds : ∀ i : Fin N, 0 < hH.eigenvalues i ∧
      hH.isSymm.minEigenvalue ≤ hH.eigenvalues i ∧
      hH.eigenvalues i ≤ hH.isSymm.maxEigenvalue := by
    intro i
    let vi : Fin N → ℝ := ⇑(b i)
    have hvi_norm : dotProduct vi vi = 1 := by
      calc dotProduct vi vi = ∑ j, (b i j) ^ 2 := by simp [vi, dotProduct, sq]
        _ = ‖b i‖ ^ 2 := (EuclideanSpace.real_norm_sq_eq _).symm
        _ = 1 := by rw [b.orthonormal.1 i, one_pow]
    have hvi_ne : vi ≠ 0 := fun h0 ↦ by simp [h0] at hvi_norm
    have hvi_eig : A *ᵥ vi = hH.eigenvalues i • vi := hH.mulVec_eigenvectorBasis i
    have hpos : 0 < hH.eigenvalues i := by
      have hp : 0 < dotProduct vi (A *ᵥ vi) := by
        simpa only [star_trivial] using hA.dotProduct_mulVec_pos hvi_ne
      rwa [hvi_eig, dotProduct_smul, smul_eq_mul, hvi_norm, mul_one] at hp
    have hmin : hH.isSymm.minEigenvalue ≤ hH.eigenvalues i := by
      rw [IsSymm.minEigenvalue_def]
      exact csInf_le (Set.finite_range _).bddBelow ⟨i, rfl⟩
    have hmax : hH.eigenvalues i ≤ hH.isSymm.maxEigenvalue := by
      rw [IsSymm.maxEigenvalue_def]
      exact le_csSup (Set.finite_range _).bddAbove ⟨i, rfl⟩
    exact ⟨hpos, hmin, hmax⟩
  have hx_sq : l2NormVec w ^ 2 = ∑ i : Fin N, (b.repr x i) ^ 2 := by
    calc l2NormVec w ^ 2 = ‖x‖ ^ 2 := by rw [l2NormVec_eq_norm_toLp]
      _ = ‖b.repr x‖ ^ 2 := by rw [LinearIsometryEquiv.norm_map]
      _ = ∑ i : Fin N, (b.repr x i) ^ 2 := EuclideanSpace.real_norm_sq_eq (b.repr x)
  have hrepr_A : ∀ u : Fin N → ℝ, ∀ i : Fin N,
      b.repr (WithLp.toLp 2 (A *ᵥ u)) i = hH.eigenvalues i * b.repr (WithLp.toLp 2 u) i := by
    intro u i
    rw [b.repr_apply_apply, b.repr_apply_apply]
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    rw [dotProduct_comm, ← hH.isSymm.dotProduct_mulVec_comm, hH.mulVec_eigenvectorBasis,
      dotProduct_smul, smul_eq_mul]
  have hA_quad : ∀ u : Fin N → ℝ,
      discreteEnergyNorm A u ^ 2 =
        ∑ i : Fin N, hH.eigenvalues i * (b.repr (WithLp.toLp 2 u) i) ^ 2 := by
    intro u
    rw [discreteEnergyNorm_def, Real.sq_sqrt (dotProduct_mulVec_nonneg_of_posDef hA u)]
    calc dotProduct u (A *ᵥ u)
        = ⟪WithLp.toLp 2 u, WithLp.toLp 2 (A *ᵥ u)⟫ := by
            rw [EuclideanSpace.inner_toLp_toLp, star_trivial, dotProduct_comm]
      _ = ⟪b.repr (WithLp.toLp 2 u), b.repr (WithLp.toLp 2 (A *ᵥ u))⟫ :=
            (b.repr.inner_map_map _ _).symm
      _ = ∑ i : Fin N, hH.eigenvalues i * (b.repr (WithLp.toLp 2 u) i) ^ 2 := by
            rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
            simp only [dotProduct, hrepr_A]
            exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hJ_toLp : WithLp.toLp 2 ((1 - ω • A) *ᵥ w) =
      x - ω • WithLp.toLp 2 (A *ᵥ w) := by
    ext i
    simp [x, sub_mulVec, one_mulVec, smul_mulVec]
  have hrepr_J : ∀ i : Fin N,
      b.repr (WithLp.toLp 2 ((1 - ω • A) *ᵥ w)) i =
        (1 - ω * hH.eigenvalues i) * b.repr x i := by
    intro i
    rw [hJ_toLp, map_sub, map_smul]
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    rw [hrepr_A w i]
    ring
  have hJ_l2 : l2NormVec ((1 - ω • A) *ᵥ w) ^ 2 =
      ∑ i : Fin N, (1 - ω * hH.eigenvalues i) ^ 2 * (b.repr x i) ^ 2 := by
    calc l2NormVec ((1 - ω • A) *ᵥ w) ^ 2
        = ‖WithLp.toLp 2 ((1 - ω • A) *ᵥ w)‖ ^ 2 := by rw [l2NormVec_eq_norm_toLp]
      _ = ‖b.repr (WithLp.toLp 2 ((1 - ω • A) *ᵥ w))‖ ^ 2 := by
            rw [LinearIsometryEquiv.norm_map]
      _ = ∑ i : Fin N, (b.repr (WithLp.toLp 2 ((1 - ω • A) *ᵥ w)) i) ^ 2 :=
            EuclideanSpace.real_norm_sq_eq _
      _ = ∑ i : Fin N, (1 - ω * hH.eigenvalues i) ^ 2 * (b.repr x i) ^ 2 := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [hrepr_J i, mul_pow]
  have hJ_en : discreteEnergyNorm A ((1 - ω • A) *ᵥ w) ^ 2 =
      ∑ i : Fin N, hH.eigenvalues i * (1 - ω * hH.eigenvalues i) ^ 2 * (b.repr x i) ^ 2 := by
    rw [hA_quad]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hrepr_J i]
    ring
  exact ⟨heig_bounds, hx_sq, hA_quad w, hJ_l2, hJ_en⟩

/-- For any symmetric positive definite `A` on a nonempty index type `Fin N` (`[NeZero N]`) and
damping parameter `0 < ω ≤ λ_max(A)⁻¹`, the contraction factor `γ = 1 - ω * λ_min(A)` satisfies
`0 ≤ γ < 1`. -/
theorem contractionFactor_nonneg_and_lt_one {N : ℕ} [NeZero N]
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.PosDef) {ω : ℝ}
    (hω_pos : 0 < ω) (hω_le : ω ≤ (hA.isHermitian.isSymm.maxEigenvalue)⁻¹) :
    0 ≤ 1 - ω * hA.isHermitian.isSymm.minEigenvalue ∧
      1 - ω * hA.isHermitian.isSymm.minEigenvalue < 1 := by
  have hmin_pos : 0 < hA.isHermitian.isSymm.minEigenvalue := hA.isSymm_minEigenvalue_pos
  have hmax_pos : 0 < hA.isHermitian.isSymm.maxEigenvalue := hA.maxEigenvalue_pos
  have hmin_le_max : hA.isHermitian.isSymm.minEigenvalue ≤ hA.isHermitian.isSymm.maxEigenvalue :=
    hA.isHermitian.isSymm.minEigenvalue_le_maxEigenvalue
  have hω_max : ω * hA.isHermitian.isSymm.maxEigenvalue ≤ 1 := by
    calc ω * hA.isHermitian.isSymm.maxEigenvalue
        ≤ (hA.isHermitian.isSymm.maxEigenvalue)⁻¹ * hA.isHermitian.isSymm.maxEigenvalue :=
          mul_le_mul_of_nonneg_right hω_le hmax_pos.le
      _ = 1 := inv_mul_cancel₀ hmax_pos.ne'
  have hω_min : ω * hA.isHermitian.isSymm.minEigenvalue ≤ 1 :=
    (mul_le_mul_of_nonneg_left hmin_le_max hω_pos.le).trans hω_max
  exact ⟨sub_nonneg.mpr hω_min, sub_lt_self 1 (mul_pos hω_pos hmin_pos)⟩

/-- Euclidean `ℓ^2` spectral contraction of the damped Richardson operator `I - ω A`:
for `hA : A.PosDef` and `0 < ω ≤ λ_max(A)⁻¹`,
`l2NormVec ((1 - ω • A) *ᵥ w) ≤ (1 - ω * λ_min(A)) * l2NormVec w`. -/
theorem l2NormVec_one_sub_smul_mulVec_le {N : ℕ}
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.PosDef) {ω : ℝ}
    (hω_pos : 0 < ω) (hω_le : ω ≤ (hA.isHermitian.isSymm.maxEigenvalue)⁻¹) (w : Fin N → ℝ) :
    l2NormVec ((1 - ω • A) *ᵥ w) ≤
      (1 - ω * hA.isHermitian.isSymm.minEigenvalue) * l2NormVec w := by
  cases isEmpty_or_nonempty (Fin N) with
  | inl hemp =>
    have hw0 : w = 0 := Subsingleton.elim w 0
    simp [hw0]
  | inr hne =>
    have : NeZero N := ⟨(Fin.pos_iff_nonempty.mpr hne).ne'⟩
    obtain ⟨hγ_nonneg, _⟩ := contractionFactor_nonneg_and_lt_one hA hω_pos hω_le
    obtain ⟨heig, hx_sq, _, hJ_l2, _⟩ := spectral_richardson_expansions hA ω w
    have hmax_pos : 0 < hA.isHermitian.isSymm.maxEigenvalue := hA.maxEigenvalue_pos
    have hsq : l2NormVec ((1 - ω • A) *ᵥ w) ^ 2 ≤
        ((1 - ω * hA.isHermitian.isSymm.minEigenvalue) * l2NormVec w) ^ 2 := by
      rw [hJ_l2, mul_pow, hx_sq, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      obtain ⟨_, hmin_i, hmax_i⟩ := heig i
      have h1 : 0 ≤ 1 - ω * hA.isHermitian.eigenvalues i := by
        have hle1 : ω * hA.isHermitian.eigenvalues i ≤ 1 := by
          calc ω * hA.isHermitian.eigenvalues i
              ≤ ω * hA.isHermitian.isSymm.maxEigenvalue :=
                mul_le_mul_of_nonneg_left hmax_i hω_pos.le
            _ ≤ (hA.isHermitian.isSymm.maxEigenvalue)⁻¹ *
                  hA.isHermitian.isSymm.maxEigenvalue :=
                  mul_le_mul_of_nonneg_right hω_le hmax_pos.le
            _ = 1 := inv_mul_cancel₀ hmax_pos.ne'
        linarith
      have h2 : 1 - ω * hA.isHermitian.eigenvalues i ≤
          1 - ω * hA.isHermitian.isSymm.minEigenvalue := by
        linarith [mul_le_mul_of_nonneg_left hmin_i hω_pos.le]
      have hsq_i := pow_le_pow_left₀ h1 h2 2
      exact mul_le_mul_of_nonneg_right hsq_i (sq_nonneg _)
    nlinarith [l2NormVec_nonneg ((1 - ω • A) *ᵥ w),
      mul_nonneg hγ_nonneg (l2NormVec_nonneg w)]

/-- Energy-norm spectral contraction of `I - ω A` (repaired Lemma `\ref{lm: subspace contraction}` /
`\label{theorem:omega>gamma}`): for `hA : A.PosDef` and `0 < ω ≤ λ_max(A)⁻¹`,
`discreteEnergyNorm A ((1 - ω • A) *ᵥ w) ≤ (1 - ω * λ_min(A)) * discreteEnergyNorm A w`. -/
theorem discreteEnergyNorm_one_sub_smul_mulVec_le {N : ℕ}
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.PosDef) {ω : ℝ}
    (hω_pos : 0 < ω) (hω_le : ω ≤ (hA.isHermitian.isSymm.maxEigenvalue)⁻¹) (w : Fin N → ℝ) :
    discreteEnergyNorm A ((1 - ω • A) *ᵥ w) ≤
      (1 - ω * hA.isHermitian.isSymm.minEigenvalue) * discreteEnergyNorm A w := by
  cases isEmpty_or_nonempty (Fin N) with
  | inl hemp =>
    have hw0 : w = 0 := Subsingleton.elim w 0
    simp [hw0, discreteEnergyNorm_def]
  | inr hne =>
    have : NeZero N := ⟨(Fin.pos_iff_nonempty.mpr hne).ne'⟩
    obtain ⟨hγ_nonneg, _⟩ := contractionFactor_nonneg_and_lt_one hA hω_pos hω_le
    obtain ⟨heig, _, hw_en, _, hJ_en⟩ := spectral_richardson_expansions hA ω w
    have hmax_pos : 0 < hA.isHermitian.isSymm.maxEigenvalue := hA.maxEigenvalue_pos
    have hsq : discreteEnergyNorm A ((1 - ω • A) *ᵥ w) ^ 2 ≤
        ((1 - ω * hA.isHermitian.isSymm.minEigenvalue) * discreteEnergyNorm A w) ^ 2 := by
      rw [hJ_en, mul_pow, hw_en, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      obtain ⟨hpos_i, hmin_i, hmax_i⟩ := heig i
      have h1 : 0 ≤ 1 - ω * hA.isHermitian.eigenvalues i := by
        have hle1 : ω * hA.isHermitian.eigenvalues i ≤ 1 := by
          calc ω * hA.isHermitian.eigenvalues i
              ≤ ω * hA.isHermitian.isSymm.maxEigenvalue :=
                mul_le_mul_of_nonneg_left hmax_i hω_pos.le
            _ ≤ (hA.isHermitian.isSymm.maxEigenvalue)⁻¹ *
                  hA.isHermitian.isSymm.maxEigenvalue :=
                  mul_le_mul_of_nonneg_right hω_le hmax_pos.le
            _ = 1 := inv_mul_cancel₀ hmax_pos.ne'
        linarith
      have h2 : 1 - ω * hA.isHermitian.eigenvalues i ≤
          1 - ω * hA.isHermitian.isSymm.minEigenvalue := by
        linarith [mul_le_mul_of_nonneg_left hmin_i hω_pos.le]
      have hsq_i := pow_le_pow_left₀ h1 h2 2
      have hmul_i : hA.isHermitian.eigenvalues i *
          (1 - ω * hA.isHermitian.eigenvalues i) ^ 2 ≤
          (1 - ω * hA.isHermitian.isSymm.minEigenvalue) ^ 2 *
            hA.isHermitian.eigenvalues i := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right hsq_i hpos_i.le
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hmul_i (sq_nonneg _)
    have hen_nonneg : 0 ≤ discreteEnergyNorm A ((1 - ω • A) *ᵥ w) := Real.sqrt_nonneg _
    have hw_nonneg : 0 ≤ discreteEnergyNorm A w := Real.sqrt_nonneg _
    nlinarith [mul_nonneg hγ_nonneg hw_nonneg]

/-- Symmetric positive definiteness of `stiffnessMatrix a_y basis` whenever `a_y` is symmetric
and strictly positive on all nonzero elements of `V_h` (matching the first step of Appendix A's
proof of Lemma `\ref{theorem:omega>gamma}`). -/
theorem posDef_stiffnessMatrix_of_pos {N : ℕ} {V_h : Type*} [AddCommGroup V_h] [Module ℝ V_h]
    {a_y : V_h →ₗ[ℝ] V_h →ₗ[ℝ] ℝ} (basis : Module.Basis (Fin N) ℝ V_h)
    (hsym : ∀ u v, a_y u v = a_y v u)
    (hpos : ∀ v : V_h, v ≠ 0 → 0 < a_y v v) :
    (stiffnessMatrix a_y basis).PosDef := by
  have hsymM : (stiffnessMatrix a_y basis).IsSymm := isSymm_stiffnessMatrix basis hsym
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.isHermitian_iff_isSymm.mpr hsymM)
    fun w hw ↦ ?_
  rw [star_trivial, stiffnessMatrix_def, Matrix.dotProduct_mulVec_galerkinStiffness, ← feExpand_def]
  exact hpos (feExpand basis w) fun h0 ↦
    hw (feExpand_injective basis (h0.trans (by simp [feExpand_def])))

/-- Parameter-independent damping bound (repaired Lemma `\ref{lemma:gamma}`):
under uniform upper ellipticity `a_y(v, v) ≤ C_ub ‖grad v‖_{L^2}^2`, reverse Poincaré inequality
`‖grad v‖_{L^2} ≤ C_{V_h} ‖ι_L2 v‖_{L^2}`, choosing
`0 < ω ≤ (C_ub * C_{V_h}^2 * σ_max(M))⁻¹` ensures `ω ≤ σ_max(A_y)⁻¹` and uniform contraction by
`1 - ω * σ_min(A_y)` in both `l2NormVec` and `discreteEnergyNorm (stiffnessMatrix a_y basis)`
for every parameter `y : Γ`. -/
theorem damping_contraction_uniform {N : ℕ} [NeZero N] {Γ V_h H_L2 G_h : Type*}
    [NormedAddCommGroup V_h] [NormedSpace ℝ V_h]
    [NormedAddCommGroup H_L2] [InnerProductSpace ℝ H_L2]
    [NormedAddCommGroup G_h] [NormedSpace ℝ G_h]
    {a : Γ → V_h →ₗ[ℝ] V_h →ₗ[ℝ] ℝ} {ι_L2 : V_h →ₗ[ℝ] H_L2} {grad : V_h →ₗ[ℝ] G_h}
    (basis : Module.Basis (Fin N) ℝ V_h)
    (hsym : ∀ y : Γ, ∀ u v : V_h, a y u v = a y v u)
    {α : ℝ} (hα : 0 < α) (hcoer : ∀ y : Γ, ∀ v : V_h, α * ‖v‖ ^ 2 ≤ a y v v)
    {C_ub C_Vh : ℝ} (hCub : 0 < C_ub)
    (hellip_hi : ∀ y : Γ, ∀ v : V_h, a y v v ≤ C_ub * ‖grad v‖ ^ 2)
    (hrev : IsReversePoincare ι_L2 grad C_Vh)
    {ω : ℝ} (hω_pos : 0 < ω)
    (hω_le : ω ≤ (C_ub * C_Vh ^ 2 * (Matrix.isSymm_gramMass ι_L2 basis).maxEigenvalue)⁻¹)
    (y : Γ) :
    let A_y := stiffnessMatrix (a y) basis
    let hA_y := posDef_stiffnessMatrix basis (hsym y) hα (hcoer y)
    ω ≤ (hA_y.isHermitian.isSymm.maxEigenvalue)⁻¹ ∧
    (0 ≤ 1 - ω * hA_y.isHermitian.isSymm.minEigenvalue ∧
      1 - ω * hA_y.isHermitian.isSymm.minEigenvalue < 1) ∧
    (∀ w : Fin N → ℝ,
      l2NormVec ((1 - ω • A_y) *ᵥ w) ≤
        (1 - ω * hA_y.isHermitian.isSymm.minEigenvalue) * l2NormVec w) ∧
    (∀ w : Fin N → ℝ,
      discreteEnergyNorm A_y ((1 - ω • A_y) *ᵥ w) ≤
        (1 - ω * hA_y.isHermitian.isSymm.minEigenvalue) * discreteEnergyNorm A_y w) := by
  intro A_y hA_y
  have hmax_le : hA_y.isHermitian.isSymm.maxEigenvalue ≤
      C_ub * C_Vh ^ 2 * (Matrix.isSymm_gramMass ι_L2 basis).maxEigenvalue :=
    maxEigenvalue_stiffnessMatrix_le basis (hsym y) hCub.le (hellip_hi y) hrev
  have hω_max : ω ≤ (hA_y.isHermitian.isSymm.maxEigenvalue)⁻¹ :=
    hω_le.trans (inv_anti₀ hA_y.maxEigenvalue_pos hmax_le)
  exact ⟨hω_max,
    contractionFactor_nonneg_and_lt_one hA_y hω_pos hω_max,
    fun w ↦ l2NormVec_one_sub_smul_mulVec_le hA_y hω_pos hω_max w,
    fun w ↦ discreteEnergyNorm_one_sub_smul_mulVec_le hA_y hω_pos hω_max w⟩

end SpectralContraction

/-! ### 4. Geometric Convergence of Projected Richardson and Iteration Complexity -/

section GeometricConvergence

variable {N : ℕ}

/-- One-step Euclidean `ℓ^2` contraction of `projectedRichardsonStep` toward the discrete obstacle
solution `u`:
`l2NormVec (projectedRichardsonStep A f_vec obs_vec ω v - u) ≤
  (1 - ω * λ_min(A)) * l2NormVec (v - u)`. -/
theorem l2NormVec_projectedRichardsonStep_sub_le
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.PosDef)
    {f_vec obs_vec u : Fin N → ℝ} {ω : ℝ}
    (hω_pos : 0 < ω) (hω_le : ω ≤ (hA.isHermitian.isSymm.maxEigenvalue)⁻¹)
    (hsol : IsDiscreteObstacleSol A f_vec obs_vec u) (v : Fin N → ℝ) :
    l2NormVec (projectedRichardsonStep A f_vec obs_vec ω v - u) ≤
      (1 - ω * hA.isHermitian.isSymm.minEigenvalue) * l2NormVec (v - u) := by
  have hfix : projectedRichardsonStep A f_vec obs_vec ω u = u :=
    projectedRichardsonStep_eq_self_of_sol hω_pos hsol
  have hlin : (v + ω • (f_vec - A *ᵥ v)) - (u + ω • (f_vec - A *ᵥ u)) =
      (1 - ω • A) *ᵥ (v - u) := by
    ext i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, sub_mulVec, one_mulVec,
      smul_mulVec, mulVec_sub]
    ring
  calc l2NormVec (projectedRichardsonStep A f_vec obs_vec ω v - u)
      = l2NormVec (obstacleProj obs_vec (v + ω • (f_vec - A *ᵥ v)) -
          obstacleProj obs_vec (u + ω • (f_vec - A *ᵥ u))) := by
          conv_lhs => rw [← hfix]
          rfl
    _ ≤ l2NormVec ((v + ω • (f_vec - A *ᵥ v)) - (u + ω • (f_vec - A *ᵥ u))) :=
          l2NormVec_obstacleProj_sub_le obs_vec _ _
    _ = l2NormVec ((1 - ω • A) *ᵥ (v - u)) := by rw [hlin]
    _ ≤ (1 - ω * hA.isHermitian.isSymm.minEigenvalue) * l2NormVec (v - u) :=
          l2NormVec_one_sub_smul_mulVec_le hA hω_pos hω_le (v - u)

/-- `m`-step geometric convergence of `projectedRichardsonIter` in the Euclidean `ℓ^2` norm:
`l2NormVec (projectedRichardsonIter A f_vec obs_vec ω m - u) ≤
  (1 - ω * λ_min(A))^m * l2NormVec (obs_vec - u)`. -/
theorem l2NormVec_projectedRichardsonIter_sub_le
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.PosDef)
    {f_vec obs_vec u : Fin N → ℝ} {ω : ℝ}
    (hω_pos : 0 < ω) (hω_le : ω ≤ (hA.isHermitian.isSymm.maxEigenvalue)⁻¹)
    (hsol : IsDiscreteObstacleSol A f_vec obs_vec u) (m : ℕ) :
    l2NormVec (projectedRichardsonIter A f_vec obs_vec ω m - u) ≤
      (1 - ω * hA.isHermitian.isSymm.minEigenvalue) ^ m * l2NormVec (obs_vec - u) := by
  cases isEmpty_or_nonempty (Fin N) with
  | inl hemp =>
    have h0 : projectedRichardsonIter A f_vec obs_vec ω m - u = 0 := Subsingleton.elim _ 0
    have h1 : obs_vec - u = 0 := Subsingleton.elim _ 0
    simp [h0, h1]
  | inr hne =>
    have : NeZero N := ⟨(Fin.pos_iff_nonempty.mpr hne).ne'⟩
    obtain ⟨hγ_nonneg, _⟩ := contractionFactor_nonneg_and_lt_one hA hω_pos hω_le
    induction m with
    | zero => simp
    | succ k ih =>
      calc l2NormVec (projectedRichardsonIter A f_vec obs_vec ω (k + 1) - u)
          = l2NormVec (projectedRichardsonStep A f_vec obs_vec ω
              (projectedRichardsonIter A f_vec obs_vec ω k) - u) := rfl
        _ ≤ (1 - ω * hA.isHermitian.isSymm.minEigenvalue) *
              l2NormVec (projectedRichardsonIter A f_vec obs_vec ω k - u) :=
              l2NormVec_projectedRichardsonStep_sub_le hA hω_pos hω_le hsol _
        _ ≤ (1 - ω * hA.isHermitian.isSymm.minEigenvalue) *
              ((1 - ω * hA.isHermitian.isSymm.minEigenvalue) ^ k * l2NormVec (obs_vec - u)) :=
              mul_le_mul_of_nonneg_left ih hγ_nonneg
        _ = (1 - ω * hA.isHermitian.isSymm.minEigenvalue) ^ (k + 1) * l2NormVec (obs_vec - u) := by
              rw [pow_succ', mul_assoc]

/-- `m`-step geometric convergence of `projectedRichardsonIter` in the discrete `A`-energy norm:
`discreteEnergyNorm A (projectedRichardsonIter A f_vec obs_vec ω m - u) ≤
  √κ₂(A) * (1 - ω * λ_min(A))^m * discreteEnergyNorm A (obs_vec - u)`. -/
theorem discreteEnergyNorm_projectedRichardsonIter_sub_le [NeZero N]
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.PosDef)
    {f_vec obs_vec u : Fin N → ℝ} {ω : ℝ}
    (hω_pos : 0 < ω) (hω_le : ω ≤ (hA.isHermitian.isSymm.maxEigenvalue)⁻¹)
    (hsol : IsDiscreteObstacleSol A f_vec obs_vec u) (m : ℕ) :
    discreteEnergyNorm A (projectedRichardsonIter A f_vec obs_vec ω m - u) ≤
      Real.sqrt hA.spectralCond * (1 - ω * hA.isHermitian.isSymm.minEigenvalue) ^ m *
        discreteEnergyNorm A (obs_vec - u) := by
  obtain ⟨hγ_nonneg, _⟩ := contractionFactor_nonneg_and_lt_one hA hω_pos hω_le
  have hmin_pos : 0 < hA.isHermitian.isSymm.minEigenvalue := hA.isSymm_minEigenvalue_pos
  have hmax_pos : 0 < hA.isHermitian.isSymm.maxEigenvalue := hA.maxEigenvalue_pos
  have hsqrt_min_pos : 0 < Real.sqrt hA.isHermitian.isSymm.minEigenvalue :=
    Real.sqrt_pos.mpr hmin_pos
  have hl2_init : l2NormVec (obs_vec - u) ≤
      discreteEnergyNorm A (obs_vec - u) / Real.sqrt hA.isHermitian.isSymm.minEigenvalue := by
    rw [le_div_iff₀' hsqrt_min_pos]
    exact sqrt_minEigenvalue_mul_l2NormVec_le_discreteEnergyNorm hA (obs_vec - u)
  have hgamma_pow_nonneg : 0 ≤ (1 - ω * hA.isHermitian.isSymm.minEigenvalue) ^ m :=
    pow_nonneg hγ_nonneg m
  calc discreteEnergyNorm A (projectedRichardsonIter A f_vec obs_vec ω m - u)
      ≤ Real.sqrt hA.isHermitian.isSymm.maxEigenvalue *
          l2NormVec (projectedRichardsonIter A f_vec obs_vec ω m - u) :=
          discreteEnergyNorm_le_sqrt_maxEigenvalue_mul_l2NormVec hA _
    _ ≤ Real.sqrt hA.isHermitian.isSymm.maxEigenvalue *
          ((1 - ω * hA.isHermitian.isSymm.minEigenvalue) ^ m * l2NormVec (obs_vec - u)) :=
          mul_le_mul_of_nonneg_left
            (l2NormVec_projectedRichardsonIter_sub_le hA hω_pos hω_le hsol m)
            (Real.sqrt_nonneg _)
    _ ≤ Real.sqrt hA.isHermitian.isSymm.maxEigenvalue *
          ((1 - ω * hA.isHermitian.isSymm.minEigenvalue) ^ m *
            (discreteEnergyNorm A (obs_vec - u) /
              Real.sqrt hA.isHermitian.isSymm.minEigenvalue)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hl2_init hgamma_pow_nonneg)
            (Real.sqrt_nonneg _)
    _ = (Real.sqrt hA.isHermitian.isSymm.maxEigenvalue /
          Real.sqrt hA.isHermitian.isSymm.minEigenvalue) *
          (1 - ω * hA.isHermitian.isSymm.minEigenvalue) ^ m *
          discreteEnergyNorm A (obs_vec - u) := by
          ring
    _ = Real.sqrt hA.spectralCond * (1 - ω * hA.isHermitian.isSymm.minEigenvalue) ^ m *
          discreteEnergyNorm A (obs_vec - u) := by
          rw [← Real.sqrt_div hmax_pos.le, PosDef.spectralCond_def]

/-- Combined a priori energy error bound for `m` projected Richardson steps (combining
`\label{eq: bound richardson}` and `\label{eq: bound on obs-u}`):
`‖u^(m) - u‖_{A_y} ≤ √κ₂(A_y) * (1 - ω * λ_min(A_y))^m *
  (C_{H^1} ‖f‖_{H^{-1}} + c_{H^1}^{-1} ‖obs_h‖_{H^1})`. -/
theorem discreteEnergyNorm_projectedRichardsonIter_sub_le_apriori [NeZero N]
    {V_h : Type*} [NormedAddCommGroup V_h] [NormedSpace ℝ V_h]
    {basis : Module.Basis (Fin N) ℝ V_h}
    {a_y : V_h →ₗ[ℝ] V_h →ₗ[ℝ] ℝ}
    (hsym : ∀ u v, a_y u v = a_y v u)
    {α : ℝ} (hα : 0 < α) (hcoer : ∀ v : V_h, α * ‖v‖ ^ 2 ≤ a_y v v)
    {c_H1 C_H1 : ℝ} (hcH1 : 0 < c_H1) (hCH1 : 0 ≤ C_H1)
    (hnorm_lo : ∀ v : V_h, c_H1 * energyNorm a_y v ≤ ‖v‖)
    (hnorm_hi : ∀ v : V_h, ‖v‖ ≤ C_H1 * energyNorm a_y v)
    (f : StrongDual ℝ V_h) {obs_vec u_vec : Fin N → ℝ}
    (hsol : IsDiscreteObstacleSol (stiffnessMatrix a_y basis)
      (fun i ↦ f (basis i)) obs_vec u_vec)
    {ω : ℝ} (hω_pos : 0 < ω)
    (hω_le : ω ≤
      ((posDef_stiffnessMatrix basis hsym hα hcoer).isHermitian.isSymm.maxEigenvalue)⁻¹)
    (m : ℕ) :
    let hA := posDef_stiffnessMatrix basis hsym hα hcoer
    discreteEnergyNorm (stiffnessMatrix a_y basis)
      (projectedRichardsonIter (stiffnessMatrix a_y basis)
        (fun i ↦ f (basis i)) obs_vec ω m - u_vec) ≤
      Real.sqrt hA.spectralCond * (1 - ω * hA.isHermitian.isSymm.minEigenvalue) ^ m *
        (C_H1 * dualHminus1Norm f + (1 / c_H1) * ‖feExpand basis obs_vec‖) := by
  intro hA
  have hnonneg : ∀ w : V_h, 0 ≤ a_y w w :=
    fun w ↦ le_trans (mul_nonneg hα.le (sq_nonneg _)) (hcoer w)
  have h1 := discreteEnergyNorm_projectedRichardsonIter_sub_le hA hω_pos hω_le hsol m
  have h2 := energyNorm_obs_sub_sol_le hsym hnonneg hcH1 hCH1 hnorm_lo hnorm_hi f hsol
  have hfactor_nonneg : 0 ≤ Real.sqrt hA.spectralCond *
      (1 - ω * hA.isHermitian.isSymm.minEigenvalue) ^ m := by
    obtain ⟨hγ_nonneg, _⟩ := contractionFactor_nonneg_and_lt_one hA hω_pos hω_le
    exact mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg hγ_nonneg m)
  exact h1.trans (mul_le_mul_of_nonneg_left h2 hfactor_nonneg)

/-- Logarithmic iteration threshold: for `0 < γ < 1`, `0 < δ`, and `m ≥ Real.log δ / Real.log γ`,
the geometric decay satisfies `γ ^ m ≤ δ`. -/
theorem pow_le_of_log_div_log_le {γ δ : ℝ} (hγ_pos : 0 < γ) (hγ_lt_one : γ < 1)
    (hδ : 0 < δ) {m : ℕ} (hm : Real.log δ / Real.log γ ≤ (m : ℝ)) :
    γ ^ m ≤ δ := by
  have hlog_neg : Real.log γ < 0 := Real.log_neg hγ_pos hγ_lt_one
  have hmul : (m : ℝ) * Real.log γ ≤ Real.log δ := (div_le_iff_of_neg hlog_neg).mp hm
  rw [← Real.log_pow] at hmul
  exact (Real.log_le_log_iff (pow_pos hγ_pos m) hδ).mp hmul

/-- Half-epsilon logarithmic iteration threshold (used in the proof of
`\cref{theorem: full CNN from richardson}`): for `0 < γ < 1`, `0 < ε`, and
`m ≥ Real.log (ε / 2) / Real.log γ`, the geometric decay satisfies `γ ^ m ≤ ε / 2`. -/
theorem pow_le_half_eps_of_log_div_log_le {γ ε : ℝ} (hγ_pos : 0 < γ) (hγ_lt_one : γ < 1)
    (hε : 0 < ε) {m : ℕ} (hm : Real.log (ε / 2) / Real.log γ ≤ (m : ℝ)) :
    γ ^ m ≤ ε / 2 :=
  pow_le_of_log_div_log_le hγ_pos hγ_lt_one (half_pos hε) hm

end GeometricConvergence

end Papers.arxiv_2504_05026
