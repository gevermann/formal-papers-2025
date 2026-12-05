module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Matthew Goeckner, Donovan Harcey, Rainier Q Pederson, Axel Niyonzima, and John Zweck,
"A generalized reduction scheme for the Stochastic Weighted Particle Method",
arXiv:2509.13259 (v1), https://arxiv.org/abs/2509.13259v1. Original paper copyright (c) 2025 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.Matrix.PosDef
public import Papers.arxiv_2509_13259.Defs

/-!
# Velocity Standardization, Affine Moment Invariance, and Rotation Sensitivity

This module formalizes the four-step velocity standardization procedure, its inverse
unstandardization transfer theorem, and the rotational distinction between axis-only and full
third-order moment preservation from Matthew Goeckner, Donovan Harcey, Rainier Q Pederson, Axel
Niyonzima, and John Zweck, *A generalized reduction scheme for the Stochastic Weighted Particle
Method* (`arXiv:2509.13259v1`).

Given a finite particle ensemble $(v_j, w_j)$ in `EuclideanSpace ℝ (Fin d)` with nonzero total
weight $M_0 = \sum_j w_j$ and positive-definite empirical covariance matrix $\Sigma$, the four-step
standardization normalizes the weights to sum to $1$, translates velocities by the empirical drift
velocity $\bar{v}$, rotates into the principal eigenvector frame of $\Sigma$, and rescales each
principal axis by the inverse principal standard deviation $\lambda_a^{-1/2}$. In both $2$D and
$3$D, the resulting standardized ensemble has unit total weight, zero first moments, unit pure
second moments, and zero mixed second moments.

We then prove that preserving all discrete velocity moments up to total order $K$ is invariant
under arbitrary affine transformations of velocity space together with scalar rescaling of weights.
Consequently, any reduced ensemble preserving moments up to order $K$ in the standardized reference
frame transfers via `unstandardizeVel` and multiplication by $M_0$ to a reduced ensemble preserving
all moments up to order $K$ in the original reference frame, while preserving strict weight
positivity whenever $M_0 > 0$. Finally, we formalize the 13-moment index set `k25MomentSet3D` of
scheme **K2.5** and prove both its invariance under diagonal scaling plus translation and the
existence of a proper $3$D rotation ($\det = 1$) under which two positive-weight standardized
ensembles with identical **K2.5** moments have distinct rotated $M_{300}$ moments because their
mixed third-order moments $M_{210}$ differ.

## Main declarations

- **Normalized weights, drift velocity, and covariance matrix**:
  - `normalizeWeights`, `totalWeight_normalizeWeights`, `normalizeWeights_pos`,
    `normalizeWeights_nonneg`, `unnormalize_normalizeWeights`.
  - `driftVelocity`, `driftVelocity_coord_eq_particleMoment`,
    `moment2D_sub_driftVelocity_first`, `moment3D_sub_driftVelocity_first`.
  - `covarianceMatrix`, `covarianceMatrix_isSymm`, `covarianceMatrix_isHermitian`,
    `covarianceMatrix_posSemidef`, `covarianceMatrix_posDef_of_span_eq_top`.
- **Standardized moment predicates and explicit 4-step standardization**:
  - `IsStandardized2D`, `IsStandardized3D`.
  - `principalStdDev`, `principalStdDev_pos`, `standardizeMatrix`, `unstandardizeMatrix`,
    `standardizeLinearEquiv`, `standardizeVel`, `unstandardizeVel`,
    `unstandardizeVel_standardizeVel`, `standardizeVel_unstandardizeVel`,
    `isStandardized2D_standardize`, `isStandardized3D_standardize`.
- **Affine invariance and unstandardization transfer**:
  - `preservesMomentsUpTo_affine`, `preservesMomentsUpTo_affine_equiv_iff`,
    `preservesMomentsUpTo_unstandardize`, `preservesMomentsUpTo_unstandardize_pos`.
- **Scheme K2.5 axis-only cubic moments under diagonal maps vs. rotations**:
  - `k25MomentSet3D`, `preservesMomentsOn_k25_diagonal_affine`,
    `exists_rotation_k25_not_preserves_m300`.

## Source correspondence

- `arXiv:2509.13259v1`, Section 2.2 (`\label{sec:StandardizedP}`, `MainArticle.tex`, lines
  476–478): `normalizeWeights`, `driftVelocity`, `covarianceMatrix`, `IsStandardized2D`,
  `IsStandardized3D`, `standardizeLinearEquiv`, `standardizeVel`, `unstandardizeVel`,
  `isStandardized2D_standardize`, `isStandardized3D_standardize`, `preservesMomentsUpTo_affine`,
  `preservesMomentsUpTo_unstandardize`, `preservesMomentsUpTo_unstandardize_pos`.
- `arXiv:2509.13259v1`, Section 3.2 and Section 3.2.1 (`MainArticle.tex`, lines 1027–1031 and
  1056–1061): `k25MomentSet3D`, `preservesMomentsOn_k25_diagonal_affine`,
  `exists_rotation_k25_not_preserves_m300`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2509_13259

open scoped Matrix

/-! ### Normalized weights, drift velocity, and empirical covariance matrix -/

/-- Normalize particle weights by dividing each weight by `totalWeight w`. -/
def normalizeWeights {ι : Type*} [Fintype ι] (w : ι → ℝ) : ι → ℝ :=
  fun j ↦ w j / totalWeight w

lemma normalizeWeights_def {ι : Type*} [Fintype ι] (w : ι → ℝ) :
    normalizeWeights w = fun j ↦ w j / totalWeight w := by rfl

@[simp, grind =]
lemma normalizeWeights_apply {ι : Type*} [Fintype ι] (w : ι → ℝ) (j : ι) :
    normalizeWeights w j = w j / totalWeight w := by rfl

/-- When `totalWeight w ≠ 0`, the normalized weights sum to `1`. -/
theorem totalWeight_normalizeWeights {ι : Type*} [Fintype ι] {w : ι → ℝ}
    (hw : totalWeight w ≠ 0) : totalWeight (normalizeWeights w) = 1 := by
  rw [totalWeight_def]
  simp only [normalizeWeights_apply, ← Finset.sum_div, ← totalWeight_def, div_self hw]

/-- Strictly positive weights on a nonempty ensemble normalize to strictly positive weights. -/
theorem normalizeWeights_pos {ι : Type*} [Fintype ι] [Nonempty ι] {w : ι → ℝ}
    (hw : ∀ j, 0 < w j) (j : ι) : 0 < normalizeWeights w j :=
  div_pos (hw j) (totalWeight_pos_of_pos hw)

/-- Nonnegative weights with positive total weight normalize to nonnegative weights. -/
theorem normalizeWeights_nonneg {ι : Type*} [Fintype ι] {w : ι → ℝ}
    (hw : ∀ j, 0 ≤ w j) (hsum : 0 < totalWeight w) (j : ι) : 0 ≤ normalizeWeights w j :=
  div_nonneg (hw j) hsum.le

/-- Multiplying `normalizeWeights w` by `totalWeight w` recovers `w` when `totalWeight w ≠ 0`. -/
theorem unnormalize_normalizeWeights {ι : Type*} [Fintype ι] {w : ι → ℝ}
    (hw : totalWeight w ≠ 0) : (fun j ↦ totalWeight w * normalizeWeights w j) = w := by
  ext j; rw [normalizeWeights_apply, mul_div_cancel₀ _ hw]

/-- Empirical drift (mean) velocity $\bar{v} = \sum_j (w_j / M_0) v_j$ of a weighted particle
ensemble. -/
def driftVelocity {ι : Type*} [Fintype ι] {d : ℕ}
    (v : ι → EuclideanSpace ℝ (Fin d)) (w : ι → ℝ) : EuclideanSpace ℝ (Fin d) :=
  ∑ j : ι, (w j / totalWeight w) • v j

lemma driftVelocity_def {ι : Type*} [Fintype ι] {d : ℕ}
    (v : ι → EuclideanSpace ℝ (Fin d)) (w : ι → ℝ) :
    driftVelocity v w = ∑ j : ι, (w j / totalWeight w) • v j := by rfl

@[simp, grind =]
lemma driftVelocity_apply {ι : Type*} [Fintype ι] {d : ℕ}
    (v : ι → EuclideanSpace ℝ (Fin d)) (w : ι → ℝ) (a : Fin d) :
    driftVelocity v w a = ∑ j : ι, (w j / totalWeight w) * v j a := by
  simp [driftVelocity]

private lemma monomialEval_single {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (a : Fin d) (r : ℕ) :
    monomialEval x (Pi.single a r) = (x a) ^ r := by
  rw [monomialEval_def, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a)]
  have hrest : ∏ b ∈ Finset.univ.erase a, (x b) ^ (Pi.single a r b) = 1 :=
    Finset.prod_eq_one fun b hb ↦ by
      rw [Pi.single_eq_of_ne (Finset.ne_of_mem_erase hb), pow_zero]
  rw [Pi.single_eq_same, hrest, mul_one]

/-- Coordinate `a` of `driftVelocity v w` equals the first moment along axis `a` divided by
`totalWeight w`. -/
theorem driftVelocity_coord_eq_particleMoment {ι : Type*} [Fintype ι] {d : ℕ}
    (v : ι → EuclideanSpace ℝ (Fin d)) (w : ι → ℝ) (a : Fin d) :
    driftVelocity v w a = particleMoment v w (Pi.single a 1) / totalWeight w := by
  rw [driftVelocity_apply, particleMoment_def, Finset.sum_div]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [monomialEval_single, pow_one, div_mul_eq_mul_div]

private lemma sum_normalizeWeights_smul_sub_driftVelocity {ι : Type*} [Fintype ι] {d : ℕ}
    (v : ι → EuclideanSpace ℝ (Fin d)) {w : ι → ℝ} (hw : totalWeight w ≠ 0) :
    (∑ j : ι, normalizeWeights w j • (v j - driftVelocity v w)) = 0 := by
  simp only [smul_sub, Finset.sum_sub_distrib, normalizeWeights_apply, ← Finset.sum_smul]
  rw [← driftVelocity_def, ← Finset.sum_div, ← totalWeight_def, div_self hw, one_smul, sub_self]

private lemma sum_normalizeWeights_linear_sub_driftVelocity {ι : Type*} [Fintype ι] {d : ℕ}
    (L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (v : ι → EuclideanSpace ℝ (Fin d)) {w : ι → ℝ} (hw : totalWeight w ≠ 0) (a : Fin d) :
    (∑ j : ι, normalizeWeights w j * L (v j - driftVelocity v w) a) = 0 := by
  have hvec : L (∑ j : ι, normalizeWeights w j • (v j - driftVelocity v w)) = 0 := by
    rw [sum_normalizeWeights_smul_sub_driftVelocity v hw, map_zero]
  simpa [map_sum, map_smul] using congr_arg (fun u : EuclideanSpace ℝ (Fin d) ↦ u a) hvec

/-- Subtracting `driftVelocity v w` and normalizing weights annihilates both 2D first-order moments
$M_{10}$ and $M_{01}$. -/
theorem moment2D_sub_driftVelocity_first {ι : Type*} [Fintype ι]
    (v : ι → EuclideanSpace ℝ (Fin 2)) {w : ι → ℝ} (hw : totalWeight w ≠ 0) :
    moment2D (fun j ↦ v j - driftVelocity v w) (normalizeWeights w) 1 0 = 0 ∧
      moment2D (fun j ↦ v j - driftVelocity v w) (normalizeWeights w) 0 1 = 0 := by
  simp only [moment2D_eq_sum, pow_one, pow_zero, mul_one, one_mul]
  exact ⟨sum_normalizeWeights_linear_sub_driftVelocity LinearMap.id v hw 0,
    sum_normalizeWeights_linear_sub_driftVelocity LinearMap.id v hw 1⟩

/-- Subtracting `driftVelocity v w` and normalizing weights annihilates all three 3D first-order
moments $M_{100}$, $M_{010}$, and $M_{001}$. -/
theorem moment3D_sub_driftVelocity_first {ι : Type*} [Fintype ι]
    (v : ι → EuclideanSpace ℝ (Fin 3)) {w : ι → ℝ} (hw : totalWeight w ≠ 0) :
    moment3D (fun j ↦ v j - driftVelocity v w) (normalizeWeights w) 1 0 0 = 0 ∧
      moment3D (fun j ↦ v j - driftVelocity v w) (normalizeWeights w) 0 1 0 = 0 ∧
      moment3D (fun j ↦ v j - driftVelocity v w) (normalizeWeights w) 0 0 1 = 0 := by
  simp only [moment3D_eq_sum, pow_one, pow_zero, mul_one, one_mul]
  exact ⟨sum_normalizeWeights_linear_sub_driftVelocity LinearMap.id v hw 0,
    sum_normalizeWeights_linear_sub_driftVelocity LinearMap.id v hw 1,
    sum_normalizeWeights_linear_sub_driftVelocity LinearMap.id v hw 2⟩

/-- Empirical velocity covariance matrix
$\Sigma_{a,b} = \sum_j (w_j / M_0) (v_{j,a} - \bar{v}_a)(v_{j,b} - \bar{v}_b)$. -/
def covarianceMatrix {ι : Type*} [Fintype ι] {d : ℕ}
    (v : ι → EuclideanSpace ℝ (Fin d)) (w : ι → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun a b ↦
    ∑ j : ι, (w j / totalWeight w) * (v j a - driftVelocity v w a) *
      (v j b - driftVelocity v w b)

lemma covarianceMatrix_def {ι : Type*} [Fintype ι] {d : ℕ}
    (v : ι → EuclideanSpace ℝ (Fin d)) (w : ι → ℝ) :
    covarianceMatrix v w = Matrix.of fun a b ↦
      ∑ j : ι, (w j / totalWeight w) * (v j a - driftVelocity v w a) *
        (v j b - driftVelocity v w b) := by rfl

@[simp, grind =]
lemma covarianceMatrix_apply {ι : Type*} [Fintype ι] {d : ℕ}
    (v : ι → EuclideanSpace ℝ (Fin d)) (w : ι → ℝ) (a b : Fin d) :
    covarianceMatrix v w a b =
      ∑ j : ι, (w j / totalWeight w) * (v j a - driftVelocity v w a) *
        (v j b - driftVelocity v w b) := by rfl

/-- The empirical covariance matrix is symmetric. -/
theorem covarianceMatrix_isSymm {ι : Type*} [Fintype ι] {d : ℕ}
    (v : ι → EuclideanSpace ℝ (Fin d)) (w : ι → ℝ) : (covarianceMatrix v w).IsSymm := by
  ext a b; simp only [Matrix.transpose_apply, covarianceMatrix_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Over `ℝ`, the empirical covariance matrix is Hermitian. -/
theorem covarianceMatrix_isHermitian {ι : Type*} [Fintype ι] {d : ℕ}
    (v : ι → EuclideanSpace ℝ (Fin d)) (w : ι → ℝ) : (covarianceMatrix v w).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (covarianceMatrix_isSymm v w)

private lemma dotProduct_covarianceMatrix_mulVec {ι : Type*} [Fintype ι] {d : ℕ}
    (v : ι → EuclideanSpace ℝ (Fin d)) (w : ι → ℝ) (x : Fin d → ℝ) :
    star x ⬝ᵥ (covarianceMatrix v w *ᵥ x) =
      ∑ j : ι, normalizeWeights w j *
        (∑ a : Fin d, (v j a - driftVelocity v w a) * x a) ^ 2 := by
  calc
    star x ⬝ᵥ (covarianceMatrix v w *ᵥ x)
      = ∑ a : Fin d, ∑ b : Fin d, ∑ j : ι,
          x a * (normalizeWeights w j * (v j a - driftVelocity v w a) *
            (v j b - driftVelocity v w b) * x b) := by
      simp only [dotProduct, Matrix.mulVec, star_trivial, covarianceMatrix_apply,
        normalizeWeights_apply, Finset.sum_mul, Finset.mul_sum]
    _ = ∑ a : Fin d, ∑ j : ι, ∑ b : Fin d,
          x a * (normalizeWeights w j * (v j a - driftVelocity v w a) *
            (v j b - driftVelocity v w b) * x b) :=
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ j : ι, ∑ a : Fin d, ∑ b : Fin d,
          x a * (normalizeWeights w j * (v j a - driftVelocity v w a) *
            (v j b - driftVelocity v w b) * x b) := Finset.sum_comm
    _ = ∑ j : ι, normalizeWeights w j *
          (∑ a : Fin d, (v j a - driftVelocity v w a) * x a) ^ 2 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      symm
      rw [sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [← mul_assoc, Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ ↦ by ring

/-- For nonnegative weights with positive total weight, `covarianceMatrix v w` is positive
semidefinite. -/
theorem covarianceMatrix_posSemidef {ι : Type*} [Fintype ι] {d : ℕ}
    (v : ι → EuclideanSpace ℝ (Fin d)) {w : ι → ℝ}
    (hw : ∀ j, 0 ≤ w j) (hsum : 0 < totalWeight w) :
    (covarianceMatrix v w).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (covarianceMatrix_isHermitian v w) fun x ↦ ?_
  rw [dotProduct_covarianceMatrix_mulVec]
  exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (normalizeWeights_nonneg hw hsum j) (sq_nonneg _)

/-- When all particle weights are strictly positive on a nonempty ensemble and the centered
velocities span `EuclideanSpace ℝ (Fin d)`, `covarianceMatrix v w` is strictly positive definite. -/
theorem covarianceMatrix_posDef_of_span_eq_top {ι : Type*} [Fintype ι] [Nonempty ι] {d : ℕ}
    {v : ι → EuclideanSpace ℝ (Fin d)} {w : ι → ℝ} (hw : ∀ j, 0 < w j)
    (hspan : Submodule.span ℝ (Set.range fun j ↦ v j - driftVelocity v w) = ⊤) :
    (covarianceMatrix v w).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (covarianceMatrix_isHermitian v w) fun x hx ↦ ?_
  rw [dotProduct_covarianceMatrix_mulVec]
  have hex : ∃ j : ι, ∑ a : Fin d, (v j a - driftVelocity v w a) * x a ≠ 0 := by
    by_contra! hall
    let φ : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ :=
      { toFun := fun u ↦ ∑ a : Fin d, u a * x a
        map_add' := fun u₁ u₂ ↦ by simp [add_mul, Finset.sum_add_distrib]
        map_smul' := fun c u ↦ by simp [mul_assoc, Finset.mul_sum] }
    have hle : Submodule.span ℝ (Set.range fun j ↦ v j - driftVelocity v w) ≤ LinearMap.ker φ := by
      rw [Submodule.span_le]; rintro _ ⟨j, rfl⟩; exact hall j
    rw [hspan] at hle
    have hsq : ∑ a : Fin d, x a * x a = 0 :=
      LinearMap.mem_ker.mp (hle (Submodule.mem_top : WithLp.toLp 2 x ∈ _))
    apply hx; ext a
    exact mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦
      mul_self_nonneg (x b)).mp hsq a (Finset.mem_univ a))
  obtain ⟨j₀, hj₀⟩ := hex
  exact Finset.sum_pos' (fun j _ ↦ mul_nonneg (normalizeWeights_pos hw j).le (sq_nonneg _))
    ⟨j₀, Finset.mem_univ j₀, mul_pos (normalizeWeights_pos hw j₀) (sq_pos_of_ne_zero hj₀)⟩

/-! ### Standardized moment predicates in 2D and 3D -/

/-- Predicate stating that a 2D weighted particle ensemble has standardized moments up to second
order: $M_{00} = 1$, $M_{10} = M_{01} = 0$, $M_{20} = M_{02} = 1$, and $M_{11} = 0$. -/
def IsStandardized2D {ι : Type*} [Fintype ι]
    (v : ι → EuclideanSpace ℝ (Fin 2)) (w : ι → ℝ) : Prop :=
  moment2D v w 0 0 = 1 ∧ moment2D v w 1 0 = 0 ∧ moment2D v w 0 1 = 0 ∧
    moment2D v w 2 0 = 1 ∧ moment2D v w 0 2 = 1 ∧ moment2D v w 1 1 = 0

lemma isStandardized2D_def {ι : Type*} [Fintype ι]
    (v : ι → EuclideanSpace ℝ (Fin 2)) (w : ι → ℝ) :
    IsStandardized2D v w =
      (moment2D v w 0 0 = 1 ∧ moment2D v w 1 0 = 0 ∧ moment2D v w 0 1 = 0 ∧
        moment2D v w 2 0 = 1 ∧ moment2D v w 0 2 = 1 ∧ moment2D v w 1 1 = 0) := by rfl

@[simp, grind =]
lemma isStandardized2D_iff {ι : Type*} [Fintype ι]
    {v : ι → EuclideanSpace ℝ (Fin 2)} {w : ι → ℝ} :
    IsStandardized2D v w ↔
      moment2D v w 0 0 = 1 ∧ moment2D v w 1 0 = 0 ∧ moment2D v w 0 1 = 0 ∧
        moment2D v w 2 0 = 1 ∧ moment2D v w 0 2 = 1 ∧ moment2D v w 1 1 = 0 := by rfl

/-- Predicate stating that a 3D weighted particle ensemble has standardized moments up to second
order: $M_{000} = 1$, $M_{100} = M_{010} = M_{001} = 0$, $M_{200} = M_{020} = M_{002} = 1$, and
$M_{110} = M_{101} = M_{011} = 0$. -/
def IsStandardized3D {ι : Type*} [Fintype ι]
    (v : ι → EuclideanSpace ℝ (Fin 3)) (w : ι → ℝ) : Prop :=
  moment3D v w 0 0 0 = 1 ∧
    moment3D v w 1 0 0 = 0 ∧ moment3D v w 0 1 0 = 0 ∧ moment3D v w 0 0 1 = 0 ∧
    moment3D v w 2 0 0 = 1 ∧ moment3D v w 0 2 0 = 1 ∧ moment3D v w 0 0 2 = 1 ∧
    moment3D v w 1 1 0 = 0 ∧ moment3D v w 1 0 1 = 0 ∧ moment3D v w 0 1 1 = 0

lemma isStandardized3D_def {ι : Type*} [Fintype ι]
    (v : ι → EuclideanSpace ℝ (Fin 3)) (w : ι → ℝ) :
    IsStandardized3D v w =
      (moment3D v w 0 0 0 = 1 ∧
        moment3D v w 1 0 0 = 0 ∧ moment3D v w 0 1 0 = 0 ∧ moment3D v w 0 0 1 = 0 ∧
        moment3D v w 2 0 0 = 1 ∧ moment3D v w 0 2 0 = 1 ∧ moment3D v w 0 0 2 = 1 ∧
        moment3D v w 1 1 0 = 0 ∧ moment3D v w 1 0 1 = 0 ∧ moment3D v w 0 1 1 = 0) := by rfl

@[simp, grind =]
lemma isStandardized3D_iff {ι : Type*} [Fintype ι]
    {v : ι → EuclideanSpace ℝ (Fin 3)} {w : ι → ℝ} :
    IsStandardized3D v w ↔
      moment3D v w 0 0 0 = 1 ∧
        moment3D v w 1 0 0 = 0 ∧ moment3D v w 0 1 0 = 0 ∧ moment3D v w 0 0 1 = 0 ∧
        moment3D v w 2 0 0 = 1 ∧ moment3D v w 0 2 0 = 1 ∧ moment3D v w 0 0 2 = 1 ∧
        moment3D v w 1 1 0 = 0 ∧ moment3D v w 1 0 1 = 0 ∧ moment3D v w 0 1 1 = 0 := by rfl

/-! ### Explicit 4-step standardization and inverse transformation -/

section Whitening

variable {ι : Type*} [Fintype ι] {d : ℕ}
  (v : ι → EuclideanSpace ℝ (Fin d)) (w : ι → ℝ) (hCov : (covarianceMatrix v w).PosDef)

/-- Principal standard deviation $\sqrt{\lambda_a} > 0$ along principal axis `a` of a positive
definite covariance matrix. -/
def principalStdDev (a : Fin d) : ℝ := √(hCov.1.eigenvalues a)

lemma principalStdDev_def (a : Fin d) : principalStdDev v w hCov a = √(hCov.1.eigenvalues a) := by
  rfl

/-- Every principal standard deviation of a positive definite covariance matrix is positive. -/
theorem principalStdDev_pos (a : Fin d) : 0 < principalStdDev v w hCov a :=
  Real.sqrt_pos.mpr (hCov.eigenvalues_pos a)

lemma principalStdDev_ne_zero (a : Fin d) : principalStdDev v w hCov a ≠ 0 :=
  (principalStdDev_pos v w hCov a).ne'

@[simp]
lemma principalStdDev_sq (a : Fin d) : principalStdDev v w hCov a ^ 2 = hCov.1.eigenvalues a :=
  Real.sq_sqrt (hCov.eigenvalues_pos a).le

/-- Forward whitening matrix $D^{-1} Q^{\mathsf{T}}$, where $Q$ is the orthogonal eigenvector matrix
of `covarianceMatrix v w` and $D = \mathrm{diag}(\sqrt{\lambda_a})$. -/
def standardizeMatrix : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.diagonal (fun a ↦ (principalStdDev v w hCov a)⁻¹) *
    ((hCov.1.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ))ᵀ

lemma standardizeMatrix_def :
    standardizeMatrix v w hCov =
      Matrix.diagonal (fun a ↦ (principalStdDev v w hCov a)⁻¹) *
        ((hCov.1.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ))ᵀ := by rfl

/-- Inverse whitening matrix $Q D$, reversing `standardizeMatrix`. -/
def unstandardizeMatrix : Matrix (Fin d) (Fin d) ℝ :=
  (hCov.1.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ) *
    Matrix.diagonal (principalStdDev v w hCov)

lemma unstandardizeMatrix_def :
    unstandardizeMatrix v w hCov =
      (hCov.1.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ) *
        Matrix.diagonal (principalStdDev v w hCov) := by rfl

private lemma standardizeMatrix_mul_unstandardizeMatrix :
    standardizeMatrix v w hCov * unstandardizeMatrix v w hCov = 1 := by
  have hQ : ((hCov.1.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ))ᵀ *
      (hCov.1.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ) = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using hCov.1.eigenvectorUnitary.2.1
  have hdiag : (fun a ↦ (principalStdDev v w hCov a)⁻¹ * principalStdDev v w hCov a) =
      fun _ ↦ 1 := by
    ext a; exact inv_mul_cancel₀ (principalStdDev_ne_zero v w hCov a)
  calc
    standardizeMatrix v w hCov * unstandardizeMatrix v w hCov
      = Matrix.diagonal (fun a ↦ (principalStdDev v w hCov a)⁻¹) *
          (((hCov.1.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ))ᵀ *
            (hCov.1.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)) *
          Matrix.diagonal (principalStdDev v w hCov) := by
      simp only [standardizeMatrix_def, unstandardizeMatrix_def, Matrix.mul_assoc]
    _ = 1 := by rw [hQ, Matrix.mul_one, Matrix.diagonal_mul_diagonal, hdiag, Matrix.diagonal_one]

private lemma unstandardizeMatrix_mul_standardizeMatrix :
    unstandardizeMatrix v w hCov * standardizeMatrix v w hCov = 1 := by
  have hQ : (hCov.1.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ) *
      ((hCov.1.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ))ᵀ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using hCov.1.eigenvectorUnitary.2.2
  have hdiag : (fun a ↦ principalStdDev v w hCov a * (principalStdDev v w hCov a)⁻¹) =
      fun _ ↦ 1 := by
    ext a; exact mul_inv_cancel₀ (principalStdDev_ne_zero v w hCov a)
  calc
    unstandardizeMatrix v w hCov * standardizeMatrix v w hCov
      = (hCov.1.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ) *
          (Matrix.diagonal (principalStdDev v w hCov) *
            Matrix.diagonal (fun a ↦ (principalStdDev v w hCov a)⁻¹)) *
          ((hCov.1.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ))ᵀ := by
      simp only [standardizeMatrix_def, unstandardizeMatrix_def, Matrix.mul_assoc]
    _ = 1 := by rw [Matrix.diagonal_mul_diagonal, hdiag, Matrix.diagonal_one, Matrix.mul_one, hQ]

/-- Invertible linear whitening transformation $u \mapsto D^{-1} Q^{\mathsf{T}} u$ on
`EuclideanSpace ℝ (Fin d)` associated with a positive definite covariance matrix. -/
def standardizeLinearEquiv : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
  LinearEquiv.ofLinearMap
    (Matrix.toEuclideanLin (standardizeMatrix v w hCov))
    (Matrix.toEuclideanLin (unstandardizeMatrix v w hCov))
    (by rw [← Matrix.toLpLin_mul_same, standardizeMatrix_mul_unstandardizeMatrix,
          Matrix.toLpLin_one])
    (by rw [← Matrix.toLpLin_mul_same, unstandardizeMatrix_mul_standardizeMatrix,
          Matrix.toLpLin_one])

lemma standardizeLinearEquiv_def :
    standardizeLinearEquiv v w hCov =
      LinearEquiv.ofLinearMap
        (Matrix.toEuclideanLin (standardizeMatrix v w hCov))
        (Matrix.toEuclideanLin (unstandardizeMatrix v w hCov))
        (by rw [← Matrix.toLpLin_mul_same, standardizeMatrix_mul_unstandardizeMatrix,
              Matrix.toLpLin_one])
        (by rw [← Matrix.toLpLin_mul_same, unstandardizeMatrix_mul_standardizeMatrix,
              Matrix.toLpLin_one]) := by rfl

lemma standardizeLinearEquiv_apply (u : EuclideanSpace ℝ (Fin d)) :
    standardizeLinearEquiv v w hCov u =
      Matrix.toEuclideanLin (standardizeMatrix v w hCov) u := by rfl

lemma standardizeLinearEquiv_symm_apply (u : EuclideanSpace ℝ (Fin d)) :
    (standardizeLinearEquiv v w hCov).symm u =
      Matrix.toEuclideanLin (unstandardizeMatrix v w hCov) u := by rfl

/-- Standardize a velocity vector `x` by subtracting `driftVelocity v w` and applying
`standardizeLinearEquiv v w hCov`. -/
def standardizeVel (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  standardizeLinearEquiv v w hCov (x - driftVelocity v w)

lemma standardizeVel_def (x : EuclideanSpace ℝ (Fin d)) :
    standardizeVel v w hCov x = standardizeLinearEquiv v w hCov (x - driftVelocity v w) := by rfl

/-- Transform a standardized velocity vector `y` back to the original reference frame via
$\bar{v} + (D^{-1} Q^{\mathsf{T}})^{-1} y$. -/
def unstandardizeVel (y : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  driftVelocity v w + (standardizeLinearEquiv v w hCov).symm y

lemma unstandardizeVel_def (y : EuclideanSpace ℝ (Fin d)) :
    unstandardizeVel v w hCov y = driftVelocity v w + (standardizeLinearEquiv v w hCov).symm y :=
  by rfl

/-- `unstandardizeVel` is a left inverse of `standardizeVel`. -/
@[simp, grind =]
theorem unstandardizeVel_standardizeVel (x : EuclideanSpace ℝ (Fin d)) :
    unstandardizeVel v w hCov (standardizeVel v w hCov x) = x := by
  rw [unstandardizeVel_def, standardizeVel_def, LinearEquiv.symm_apply_apply, add_sub_cancel]

/-- `standardizeVel` is a left inverse of `unstandardizeVel`. -/
@[simp, grind =]
theorem standardizeVel_unstandardizeVel (y : EuclideanSpace ℝ (Fin d)) :
    standardizeVel v w hCov (unstandardizeVel v w hCov y) = y := by
  rw [standardizeVel_def, unstandardizeVel_def, add_sub_cancel_left, LinearEquiv.apply_symm_apply]

private lemma standardizeMatrix_conj_covarianceMatrix :
    standardizeMatrix v w hCov * covarianceMatrix v w * (standardizeMatrix v w hCov)ᵀ = 1 := by
  have hspec :
      ((hCov.1.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ))ᵀ * covarianceMatrix v w *
        (hCov.1.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ) =
      Matrix.diagonal hCov.1.eigenvalues := by
    simpa [Unitary.conjStarAlgAut_star_apply, Matrix.star_eq_conjTranspose] using
      hCov.1.conjStarAlgAut_star_eigenvectorUnitary
  have hdiag :
      (fun a ↦ (principalStdDev v w hCov a)⁻¹ * hCov.1.eigenvalues a *
        (principalStdDev v w hCov a)⁻¹) = fun _ ↦ 1 := by
    ext a; have hne := principalStdDev_ne_zero v w hCov a
    rw [← principalStdDev_sq v w hCov a]; field_simp [hne]
  rw [standardizeMatrix_def, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.diagonal_transpose]
  calc
    Matrix.diagonal (fun a ↦ (principalStdDev v w hCov a)⁻¹) *
        ((hCov.1.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ))ᵀ * covarianceMatrix v w *
        ((hCov.1.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ) *
          Matrix.diagonal (fun a ↦ (principalStdDev v w hCov a)⁻¹))
      = Matrix.diagonal (fun a ↦ (principalStdDev v w hCov a)⁻¹) *
          (((hCov.1.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ))ᵀ * covarianceMatrix v w *
            (hCov.1.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)) *
          Matrix.diagonal (fun a ↦ (principalStdDev v w hCov a)⁻¹) := by
      simp only [Matrix.mul_assoc]
    _ = 1 := by
      rw [hspec, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal, hdiag,
        Matrix.diagonal_one]

private lemma sum_normalizeWeights_standardizeVel_mul (a b : Fin d) :
    (∑ j : ι, normalizeWeights w j *
      (standardizeVel v w hCov (v j) a * standardizeVel v w hCov (v j) b)) =
      (1 : Matrix (Fin d) (Fin d) ℝ) a b := by
  rw [← standardizeMatrix_conj_covarianceMatrix v w hCov, Matrix.mul_assoc]
  calc
    (∑ j : ι, normalizeWeights w j *
        (standardizeVel v w hCov (v j) a * standardizeVel v w hCov (v j) b))
      = ∑ j : ι, ∑ p : Fin d, ∑ q : Fin d,
          standardizeMatrix v w hCov a p *
            ((w j / totalWeight w) * (v j p - driftVelocity v w p) *
              (v j q - driftVelocity v w q)) *
            standardizeMatrix v w hCov b q := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [standardizeVel_def, standardizeLinearEquiv_apply, Matrix.toLpLin_apply,
        Matrix.mulVec, dotProduct, PiLp.sub_apply, normalizeWeights_apply, WithLp.ofLp_toLp]
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [← mul_assoc, Finset.mul_sum]
      exact Finset.sum_congr rfl fun q _ ↦ by ring
    _ = ∑ p : Fin d, ∑ j : ι, ∑ q : Fin d,
          standardizeMatrix v w hCov a p *
            ((w j / totalWeight w) * (v j p - driftVelocity v w p) *
              (v j q - driftVelocity v w q)) *
            standardizeMatrix v w hCov b q := Finset.sum_comm
    _ = ∑ p : Fin d, ∑ q : Fin d, ∑ j : ι,
          standardizeMatrix v w hCov a p *
            ((w j / totalWeight w) * (v j p - driftVelocity v w p) *
              (v j q - driftVelocity v w q)) *
            standardizeMatrix v w hCov b q :=
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = (standardizeMatrix v w hCov * (covarianceMatrix v w * (standardizeMatrix v w hCov)ᵀ))
          a b := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, covarianceMatrix_apply]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring

end Whitening

/-- Four-step standardization correctness in 2D: when `totalWeight w ≠ 0` and
`(covarianceMatrix v w).PosDef`, the standardized ensemble satisfies `IsStandardized2D`. -/
theorem isStandardized2D_standardize {ι : Type*} [Fintype ι]
    {v : ι → EuclideanSpace ℝ (Fin 2)} {w : ι → ℝ}
    (hw : totalWeight w ≠ 0) (hCov : (covarianceMatrix v w).PosDef) :
    IsStandardized2D (fun j ↦ standardizeVel v w hCov (v j)) (normalizeWeights w) := by
  rw [isStandardized2D_iff]
  have hfirst : ∀ a : Fin 2,
      (∑ j : ι, normalizeWeights w j * standardizeVel v w hCov (v j) a) = 0 :=
    fun a ↦ sum_normalizeWeights_linear_sub_driftVelocity
      (standardizeLinearEquiv v w hCov).toLinearMap v hw a
  refine ⟨by rw [moment2D_zero_zero, totalWeight_normalizeWeights hw],
    by simpa [moment2D_eq_sum] using hfirst 0,
    by simpa [moment2D_eq_sum] using hfirst 1,
    by simpa [moment2D_eq_sum, sq] using sum_normalizeWeights_standardizeVel_mul v w hCov 0 0,
    by simpa [moment2D_eq_sum, sq] using sum_normalizeWeights_standardizeVel_mul v w hCov 1 1,
    by simpa [moment2D_eq_sum] using sum_normalizeWeights_standardizeVel_mul v w hCov 0 1⟩

/-- Four-step standardization correctness in 3D: when `totalWeight w ≠ 0` and
`(covarianceMatrix v w).PosDef`, the standardized ensemble satisfies `IsStandardized3D`. -/
theorem isStandardized3D_standardize {ι : Type*} [Fintype ι]
    {v : ι → EuclideanSpace ℝ (Fin 3)} {w : ι → ℝ}
    (hw : totalWeight w ≠ 0) (hCov : (covarianceMatrix v w).PosDef) :
    IsStandardized3D (fun j ↦ standardizeVel v w hCov (v j)) (normalizeWeights w) := by
  rw [isStandardized3D_iff]
  have hfirst : ∀ a : Fin 3,
      (∑ j : ι, normalizeWeights w j * standardizeVel v w hCov (v j) a) = 0 :=
    fun a ↦ sum_normalizeWeights_linear_sub_driftVelocity
      (standardizeLinearEquiv v w hCov).toLinearMap v hw a
  refine ⟨by rw [moment3D_zero_zero_zero, totalWeight_normalizeWeights hw],
    by simpa [moment3D_eq_sum] using hfirst 0,
    by simpa [moment3D_eq_sum] using hfirst 1,
    by simpa [moment3D_eq_sum] using hfirst 2,
    by simpa [moment3D_eq_sum, sq] using sum_normalizeWeights_standardizeVel_mul v w hCov 0 0,
    by simpa [moment3D_eq_sum, sq] using sum_normalizeWeights_standardizeVel_mul v w hCov 1 1,
    by simpa [moment3D_eq_sum, sq] using sum_normalizeWeights_standardizeVel_mul v w hCov 2 2,
    by simpa [moment3D_eq_sum] using sum_normalizeWeights_standardizeVel_mul v w hCov 0 1,
    by simpa [moment3D_eq_sum] using sum_normalizeWeights_standardizeVel_mul v w hCov 0 2,
    by simpa [moment3D_eq_sum] using sum_normalizeWeights_standardizeVel_mul v w hCov 1 2⟩

/-! ### Affine invariance of full order-`≤ K` moment preservation -/

private def monomialSpan (d N : ℕ) : Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ) :=
  Submodule.span ℝ {f | ∃ m : Fin d → ℕ, momentOrder m ≤ N ∧ f = fun x ↦ monomialEval x m}

private lemma monomialSpan_mono {d N₁ N₂ : ℕ} (hN : N₁ ≤ N₂) :
    monomialSpan d N₁ ≤ monomialSpan d N₂ :=
  Submodule.span_mono fun _ ⟨m, hm, hf⟩ ↦ ⟨m, hm.trans hN, hf⟩

private lemma momentOrder_update_succ {d : ℕ} (m : Fin d → ℕ) (b : Fin d) :
    momentOrder (Function.update m b (m b + 1)) = momentOrder m + 1 := by
  rw [momentOrder_def, momentOrder_def,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ b),
    ← Finset.add_sum_erase Finset.univ m (Finset.mem_univ b), Function.update_self]
  have hrest : (∑ i ∈ Finset.univ.erase b, Function.update m b (m b + 1) i) =
      ∑ i ∈ Finset.univ.erase b, m i :=
    Finset.sum_congr rfl fun i hi ↦ Function.update_of_ne (Finset.ne_of_mem_erase hi) _ m
  rw [hrest]; omega

private lemma monomialEval_update_succ {d : ℕ} (x : EuclideanSpace ℝ (Fin d))
    (m : Fin d → ℕ) (b : Fin d) :
    monomialEval x (Function.update m b (m b + 1)) = x b * monomialEval x m := by
  rw [monomialEval_def, monomialEval_def,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ b),
    ← Finset.mul_prod_erase Finset.univ (fun i ↦ x i ^ m i) (Finset.mem_univ b),
    Function.update_self, pow_succ']
  have hrest : (∏ i ∈ Finset.univ.erase b, x i ^ Function.update m b (m b + 1) i) =
      ∏ i ∈ Finset.univ.erase b, x i ^ m i :=
    Finset.prod_congr rfl fun i hi ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [hrest, mul_assoc]

private lemma coord_mul_mem_monomialSpan {d N : ℕ} (b : Fin d)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : f ∈ monomialSpan d N) :
    (fun x ↦ x b * f x) ∈ monomialSpan d (N + 1) := by
  induction hf using Submodule.span_induction with
  | mem g hg =>
    rcases hg with ⟨m, hm, rfl⟩
    refine Submodule.subset_span ⟨Function.update m b (m b + 1), ?_, ?_⟩
    · rw [momentOrder_update_succ]; omega
    · ext x; exact (monomialEval_update_succ x m b).symm
  | zero =>
    have hz : (fun x : EuclideanSpace ℝ (Fin d) ↦ x b * (0 : EuclideanSpace ℝ (Fin d) → ℝ) x) =
        0 := by ext x; simp
    rw [hz]; exact (monomialSpan d (N + 1)).zero_mem
  | add g₁ g₂ _ _ ih₁ ih₂ =>
    have heq : (fun x : EuclideanSpace ℝ (Fin d) ↦ x b * (g₁ + g₂) x) =
        (fun x ↦ x b * g₁ x) + (fun x ↦ x b * g₂ x) := by ext x; simp [mul_add]
    rw [heq]; exact (monomialSpan d (N + 1)).add_mem ih₁ ih₂
  | smul r g _ ih =>
    have heq : (fun x : EuclideanSpace ℝ (Fin d) ↦ x b * (r • g) x) =
        r • (fun x ↦ x b * g x) := by ext x; simp [mul_left_comm]
    rw [heq]; exact (monomialSpan d (N + 1)).smul_mem r ih

private lemma affine_monomialEval_mem_monomialSpan {d : ℕ}
    (L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (c : EuclideanSpace ℝ (Fin d)) :
    ∀ (N : ℕ) (k : Fin d → ℕ), momentOrder k = N →
      (fun x ↦ monomialEval (c + L x) k) ∈ monomialSpan d N
  | 0, k, hk => by
    rw [momentOrder_eq_zero_iff.mp hk]
    exact Submodule.subset_span ⟨0, by simp, by ext x; simp⟩
  | N + 1, k, hk => by
    have hkne : k ≠ 0 := fun hk0 ↦ by rw [hk0, momentOrder_zero] at hk; exact Nat.noConfusion hk
    obtain ⟨a, hka⟩ := Function.ne_iff.mp hkne
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hka
    let k' : Fin d → ℕ := Function.update k a n
    have hupd : Function.update k' a (k' a + 1) = k := by
      ext i; by_cases hi : i = a
      · subst hi; simp [k', hn]
      · simp [k', hi]
    have hk' : momentOrder k' = N := by
      have hord := momentOrder_update_succ k' a; rw [hupd, hk] at hord; omega
    have ih := affine_monomialEval_mem_monomialSpan L c N k' hk'
    let A : Matrix (Fin d) (Fin d) ℝ := Matrix.toEuclideanLin.symm L
    have hLA : ∀ x : EuclideanSpace ℝ (Fin d), L x a = ∑ b : Fin d, A a b * x b := fun x ↦ by
      have hx : L x = Matrix.toEuclideanLin A x := by simp [A]
      rw [hx]; simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    have hexp : (fun x ↦ monomialEval (c + L x) k) =
        c a • (fun x ↦ monomialEval (c + L x) k') +
          ∑ b : Fin d, A a b • (fun x ↦ x b * monomialEval (c + L x) k') := by
      ext x; rw [← hupd, monomialEval_update_succ, PiLp.add_apply, hLA x, add_mul, Finset.sum_mul]
      simp [Finset.sum_apply, mul_assoc]
    rw [hexp]
    exact (monomialSpan d (N + 1)).add_mem
      ((monomialSpan d (N + 1)).smul_mem (c a) (monomialSpan_mono (Nat.le_succ N) ih))
      ((monomialSpan d (N + 1)).sum_mem fun b _ ↦
        (monomialSpan d (N + 1)).smul_mem (A a b) (coord_mul_mem_monomialSpan b ih))

private lemma sum_eq_of_mem_monomialSpan {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] {d K : ℕ}
    {uOrig : ι₁ → EuclideanSpace ℝ (Fin d)} {wOrig : ι₁ → ℝ}
    {uRed : ι₂ → EuclideanSpace ℝ (Fin d)} {wRed : ι₂ → ℝ}
    (h : PreservesMomentsUpTo K uOrig wOrig uRed wRed)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : f ∈ monomialSpan d K) :
    (∑ m : ι₂, wRed m * f (uRed m)) = ∑ j : ι₁, wOrig j * f (uOrig j) := by
  induction hf using Submodule.span_induction with
  | mem g hg =>
    rcases hg with ⟨m, hm, rfl⟩
    simpa only [particleMoment_def] using preservesMomentsUpTo_iff.mp h m hm
  | zero => simp
  | add g₁ g₂ _ _ ih₁ ih₂ =>
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, ih₁, ih₂]
  | smul r g _ ih =>
    have hl : (∑ m : ι₂, wRed m * (r * g (uRed m))) = r * ∑ m : ι₂, wRed m * g (uRed m) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hr : (∑ j : ι₁, wOrig j * (r * g (uOrig j))) = r * ∑ j : ι₁, wOrig j * g (uOrig j) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    simp only [Pi.smul_apply, smul_eq_mul, hl, hr, ih]

/-- Preserving all discrete velocity moments up to order $K$ is invariant under any affine map
$x \mapsto c + L(x)$ on `EuclideanSpace ℝ (Fin d)` together with scalar weight multiplication by
$M_0$. -/
theorem preservesMomentsUpTo_affine {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] {d : ℕ}
    (L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (c : EuclideanSpace ℝ (Fin d)) (M₀ : ℝ) {K : ℕ}
    {uOrig : ι₁ → EuclideanSpace ℝ (Fin d)} {wOrig : ι₁ → ℝ}
    {uRed : ι₂ → EuclideanSpace ℝ (Fin d)} {wRed : ι₂ → ℝ}
    (h : PreservesMomentsUpTo K uOrig wOrig uRed wRed) :
    PreservesMomentsUpTo K
      (fun j ↦ c + L (uOrig j)) (fun j ↦ M₀ * wOrig j)
      (fun m ↦ c + L (uRed m)) (fun m ↦ M₀ * wRed m) := by
  rw [preservesMomentsUpTo_iff]; intro k hk
  change particleMoment (fun m ↦ c + L (uRed m)) (M₀ • wRed) k =
    particleMoment (fun j ↦ c + L (uOrig j)) (M₀ • wOrig) k
  rw [particleMoment_smul_weights, particleMoment_smul_weights]; congr 1
  rw [particleMoment_def, particleMoment_def]
  exact sum_eq_of_mem_monomialSpan h
    (monomialSpan_mono hk (affine_monomialEval_mem_monomialSpan L c (momentOrder k) k rfl))

/-- An invertible affine transformation $x \mapsto c + e(x)$ and nonzero weight factor $M_0 \neq 0$
preserve `PreservesMomentsUpTo K` in both directions. -/
theorem preservesMomentsUpTo_affine_equiv_iff {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] {d : ℕ}
    (e : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (c : EuclideanSpace ℝ (Fin d)) {M₀ : ℝ} (hM₀ : M₀ ≠ 0) {K : ℕ}
    {uOrig : ι₁ → EuclideanSpace ℝ (Fin d)} {wOrig : ι₁ → ℝ}
    {uRed : ι₂ → EuclideanSpace ℝ (Fin d)} {wRed : ι₂ → ℝ} :
    PreservesMomentsUpTo K
      (fun j ↦ c + e (uOrig j)) (fun j ↦ M₀ * wOrig j)
      (fun m ↦ c + e (uRed m)) (fun m ↦ M₀ * wRed m) ↔
      PreservesMomentsUpTo K uOrig wOrig uRed wRed := by
  refine ⟨fun h ↦ ?_, preservesMomentsUpTo_affine e.toLinearMap c M₀⟩
  have hinv := preservesMomentsUpTo_affine e.symm.toLinearMap (-e.symm c) M₀⁻¹ h
  have hu₁ : (fun j ↦ -e.symm c + e.symm (c + e (uOrig j))) = uOrig := by ext j a; simp
  have hu₂ : (fun m ↦ -e.symm c + e.symm (c + e (uRed m))) = uRed := by ext m a; simp
  have hw₁ : (fun j ↦ M₀⁻¹ * (M₀ * wOrig j)) = wOrig := by
    ext j; rw [← mul_assoc, inv_mul_cancel₀ hM₀, one_mul]
  have hw₂ : (fun m ↦ M₀⁻¹ * (M₀ * wRed m)) = wRed := by
    ext m; rw [← mul_assoc, inv_mul_cancel₀ hM₀, one_mul]
  simpa only [LinearEquiv.coe_coe, hu₁, hu₂, hw₁, hw₂] using hinv

/-- Main unstandardization transfer theorem: if `(uRed, wRedStd)` preserves all moments up to order
$K$ of the standardized ensemble `(standardizeVel v w hCov ∘ v, normalizeWeights w)`, then
`(unstandardizeVel v w hCov ∘ uRed, totalWeight w * wRedStd)` preserves all moments up to order $K$
of the original ensemble `(v, w)`. -/
theorem preservesMomentsUpTo_unstandardize {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] {d K : ℕ}
    {v : ι₁ → EuclideanSpace ℝ (Fin d)} {w : ι₁ → ℝ}
    {uRed : ι₂ → EuclideanSpace ℝ (Fin d)} {wRedStd : ι₂ → ℝ}
    (hw : totalWeight w ≠ 0) (hCov : (covarianceMatrix v w).PosDef)
    (hPres : PreservesMomentsUpTo K
      (fun j ↦ standardizeVel v w hCov (v j)) (normalizeWeights w) uRed wRedStd) :
    PreservesMomentsUpTo K v w
      (fun m ↦ unstandardizeVel v w hCov (uRed m))
      (fun m ↦ totalWeight w * wRedStd m) := by
  have haff := preservesMomentsUpTo_affine
    (standardizeLinearEquiv v w hCov).symm.toLinearMap (driftVelocity v w) (totalWeight w) hPres
  have hvOrig :
      (fun j ↦ driftVelocity v w +
        (standardizeLinearEquiv v w hCov).symm (standardizeVel v w hCov (v j))) = v := by
    ext j a
    exact congr_arg (fun u : EuclideanSpace ℝ (Fin d) ↦ u a)
      (unstandardizeVel_standardizeVel v w hCov (v j))
  have huRed :
      (fun m ↦ driftVelocity v w + (standardizeLinearEquiv v w hCov).symm (uRed m)) =
        fun m ↦ unstandardizeVel v w hCov (uRed m) := rfl
  rw [LinearEquiv.coe_coe, hvOrig, unnormalize_normalizeWeights hw, huRed] at haff
  exact haff

/-- Positive-weight unstandardization transfer: when `0 < totalWeight w` and the standardized
reduced weights `wRedStd` are strictly positive, the unstandardized reduced ensemble has strictly
positive weights and preserves all moments up to order $K$ of `(v, w)`. -/
theorem preservesMomentsUpTo_unstandardize_pos {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] {d K : ℕ}
    {v : ι₁ → EuclideanSpace ℝ (Fin d)} {w : ι₁ → ℝ}
    {uRed : ι₂ → EuclideanSpace ℝ (Fin d)} {wRedStd : ι₂ → ℝ}
    (hw : 0 < totalWeight w) (hCov : (covarianceMatrix v w).PosDef)
    (hPres : PreservesMomentsUpTo K
      (fun j ↦ standardizeVel v w hCov (v j)) (normalizeWeights w) uRed wRedStd)
    (hwRed : ∀ m, 0 < wRedStd m) :
    (∀ m, 0 < totalWeight w * wRedStd m) ∧
      PreservesMomentsUpTo K v w
        (fun m ↦ unstandardizeVel v w hCov (uRed m))
        (fun m ↦ totalWeight w * wRedStd m) :=
  ⟨fun m ↦ mul_pos hw (hwRed m), preservesMomentsUpTo_unstandardize hw.ne' hCov hPres⟩

/-! ### Axis-only vs. full third-order tensor under rotation (Scheme K2.5 vs. K3) -/

/-- The 13-moment index set preserved by scheme **K2.5** in 3D: all moments of order at most $2$
together with the three pure-axis third-order moments $M_{300}$, $M_{030}$, and $M_{003}$. -/
def k25MomentSet3D : Set (Fin 3 → ℕ) :=
  {k | momentOrder k ≤ 2} ∪ {![3, 0, 0], ![0, 3, 0], ![0, 0, 3]}

lemma k25MomentSet3D_def :
    k25MomentSet3D = {k | momentOrder k ≤ 2} ∪ {![3, 0, 0], ![0, 3, 0], ![0, 0, 3]} := by rfl

@[simp, grind =]
lemma mem_k25MomentSet3D_iff {k : Fin 3 → ℕ} :
    k ∈ k25MomentSet3D ↔
      momentOrder k ≤ 2 ∨ k = ![3, 0, 0] ∨ k = ![0, 3, 0] ∨ k = ![0, 0, 3] := by
  simp only [k25MomentSet3D, Set.mem_union, Set.mem_ofPred_eq, Set.mem_insert_iff,
    Set.mem_singleton_iff]

private lemma single_three_mem_k25MomentSet3D (a : Fin 3) :
    Pi.single a 3 ∈ k25MomentSet3D := by
  rw [mem_k25MomentSet3D_iff]
  fin_cases a
  · exact Or.inr (Or.inl (by ext i; fin_cases i <;> rfl))
  · exact Or.inr (Or.inr (Or.inl (by ext i; fin_cases i <;> rfl)))
  · exact Or.inr (Or.inr (Or.inr (by ext i; fin_cases i <;> rfl)))

private lemma momentOrder_single_le (a : Fin 3) {r : ℕ} :
    momentOrder (Pi.single a r) ≤ r := by
  rw [momentOrder_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a)]
  have hrest : ∑ b ∈ Finset.univ.erase a, Pi.single a r b = 0 :=
    Finset.sum_eq_zero fun b hb ↦ Pi.single_eq_of_ne (Finset.ne_of_mem_erase hb) _
  rw [Pi.single_eq_same, hrest, add_zero]

private lemma particleMoment_diagonal_affine_single_three {ι : Type*} [Fintype ι]
    (L : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) (dScale : Fin 3 → ℝ)
    (hL : ∀ (x : EuclideanSpace ℝ (Fin 3)) (a : Fin 3), L x a = dScale a * x a)
    (c : EuclideanSpace ℝ (Fin 3)) (M₀ : ℝ)
    (u : ι → EuclideanSpace ℝ (Fin 3)) (w : ι → ℝ) (a : Fin 3) :
    particleMoment (fun j ↦ c + L (u j)) (fun j ↦ M₀ * w j) (Pi.single a 3) =
      M₀ * ((c a) ^ 3 * particleMoment u w 0 +
        3 * (c a) ^ 2 * dScale a * particleMoment u w (Pi.single a 1) +
        3 * c a * (dScale a) ^ 2 * particleMoment u w (Pi.single a 2) +
        (dScale a) ^ 3 * particleMoment u w (Pi.single a 3)) := by
  simp only [particleMoment_def, monomialEval_single, monomialEval_zero, PiLp.add_apply, hL]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Diagonal scaling plus translation (with no axis-mixing rotation) preserves
`PreservesMomentsOn k25MomentSet3D`. -/
theorem preservesMomentsOn_k25_diagonal_affine {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (L : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) (dScale : Fin 3 → ℝ)
    (hL : ∀ (x : EuclideanSpace ℝ (Fin 3)) (a : Fin 3), L x a = dScale a * x a)
    (c : EuclideanSpace ℝ (Fin 3)) (M₀ : ℝ)
    {uOrig : ι₁ → EuclideanSpace ℝ (Fin 3)} {wOrig : ι₁ → ℝ}
    {uRed : ι₂ → EuclideanSpace ℝ (Fin 3)} {wRed : ι₂ → ℝ}
    (h : PreservesMomentsOn k25MomentSet3D uOrig wOrig uRed wRed) :
    PreservesMomentsOn k25MomentSet3D
      (fun j ↦ c + L (uOrig j)) (fun j ↦ M₀ * wOrig j)
      (fun m ↦ c + L (uRed m)) (fun m ↦ M₀ * wRed m) := by
  have hOn := preservesMomentsOn_iff.mp h
  have hUpTo2 : PreservesMomentsUpTo 2 uOrig wOrig uRed wRed :=
    preservesMomentsUpTo_iff.mpr fun k hk ↦ hOn k (mem_k25MomentSet3D_iff.mpr (Or.inl hk))
  have hUp2 := preservesMomentsUpTo_iff.mp hUpTo2
  have hAff2 := preservesMomentsUpTo_iff.mp (preservesMomentsUpTo_affine L c M₀ hUpTo2)
  have hAxis : ∀ a : Fin 3,
      particleMoment (fun m ↦ c + L (uRed m)) (fun m ↦ M₀ * wRed m) (Pi.single a 3) =
        particleMoment (fun j ↦ c + L (uOrig j)) (fun j ↦ M₀ * wOrig j) (Pi.single a 3) := by
    intro a
    rw [particleMoment_diagonal_affine_single_three L dScale hL c M₀ uRed wRed a,
      particleMoment_diagonal_affine_single_three L dScale hL c M₀ uOrig wOrig a,
      hUp2 0 (by simp),
      hUp2 (Pi.single a 1) ((momentOrder_single_le a).trans (by decide)),
      hUp2 (Pi.single a 2) (momentOrder_single_le a),
      hOn (Pi.single a 3) (single_three_mem_k25MomentSet3D a)]
  rw [preservesMomentsOn_iff]
  intro k hk
  rcases mem_k25MomentSet3D_iff.mp hk with hk2 | rfl | rfl | rfl
  · exact hAff2 k hk2
  · have h0 : (![3, 0, 0] : Fin 3 → ℕ) = Pi.single 0 3 := by ext i; fin_cases i <;> rfl
    rw [h0]; exact hAxis 0
  · have h1 : (![0, 3, 0] : Fin 3 → ℕ) = Pi.single 1 3 := by ext i; fin_cases i <;> rfl
    rw [h1]; exact hAxis 1
  · have h2 : (![0, 0, 3] : Fin 3 → ℕ) = Pi.single 2 3 := by ext i; fin_cases i <;> rfl
    rw [h2]; exact hAxis 2

private def k25RotMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 3 / 5 | 0, 1 => -4 / 5 | 0, 2 => 0
    | 1, 0 => 4 / 5 | 1, 1 => 3 / 5  | 1, 2 => 0
    | 2, 0 => 0     | 2, 1 => 0      | 2, 2 => 1

private lemma k25RotMatrix_transpose_mul_self : k25RotMatrixᵀ * k25RotMatrix = 1 := by
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> norm_num [k25RotMatrix, Matrix.one_apply]

private lemma k25RotMatrix_mul_transpose_self : k25RotMatrix * k25RotMatrixᵀ = 1 := by
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> norm_num [k25RotMatrix, Matrix.one_apply]

private lemma k25RotMatrix_det : k25RotMatrix.det = 1 := by
  rw [Matrix.det_fin_three]; norm_num [k25RotMatrix]

private def k25Rotation : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toLinearEquiv :=
    LinearEquiv.ofLinearMap
      (Matrix.toEuclideanLin k25RotMatrix)
      (Matrix.toEuclideanLin k25RotMatrixᵀ)
      (by rw [← Matrix.toLpLin_mul_same, k25RotMatrix_mul_transpose_self, Matrix.toLpLin_one])
      (by rw [← Matrix.toLpLin_mul_same, k25RotMatrix_transpose_mul_self, Matrix.toLpLin_one])
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs, Fin.sum_univ_three, LinearEquiv.coe_ofLinearMap,
      Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, WithLp.ofLp_toLp, k25RotMatrix,
      Matrix.of_apply]
    ring

private def k25Vel₁ : Fin 6 → EuclideanSpace ℝ (Fin 3)
  | 0 => vel3 2 (-1) 0 | 1 => vel3 (-2) (-1) 0 | 2 => vel3 0 (-1) 0
  | 3 => vel3 0 1 2    | 4 => vel3 0 1 (-2)    | 5 => vel3 0 1 0

private def k25Vel₂ : Fin 6 → EuclideanSpace ℝ (Fin 3)
  | 0 => vel3 2 1 0 | 1 => vel3 (-2) 1 0 | 2 => vel3 0 1 0
  | 3 => vel3 0 (-1) 2 | 4 => vel3 0 (-1) (-2) | 5 => vel3 0 (-1) 0

private def k25Weights : Fin 6 → ℝ
  | 0 => 1 / 8 | 1 => 1 / 8 | 2 => 1 / 4
  | 3 => 1 / 8 | 4 => 1 / 8 | 5 => 1 / 4

private lemma fin6_sum_eq {f : Fin 6 → ℝ} :
    (∑ j : Fin 6, f j) = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 := by
  simp only [Fin.sum_univ_six]

/-- Under a non-axis-aligned proper 3D rotation ($\det = 1$), preserving all 13 moments of scheme
**K2.5** (`k25MomentSet3D`) on positive-weight standardized ensembles does not preserve the rotated
third-order moment $M_{300}$, because $(Q u)_x^3$ mixes $M_{300}, M_{210}, M_{120}, M_{030}$. -/
theorem exists_rotation_k25_not_preserves_m300 :
    ∃ (Q : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
      (u₁ u₂ : Fin 6 → EuclideanSpace ℝ (Fin 3)) (w₁ w₂ : Fin 6 → ℝ),
      LinearMap.det
        (Q.toLinearEquiv : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) = 1 ∧
      (∀ j, 0 < w₁ j) ∧ (∀ j, 0 < w₂ j) ∧
      IsStandardized3D u₁ w₁ ∧ IsStandardized3D u₂ w₂ ∧
      PreservesMomentsOn k25MomentSet3D u₁ w₁ u₂ w₂ ∧
      moment3D (fun j ↦ Q (u₂ j)) w₂ 3 0 0 ≠ moment3D (fun j ↦ Q (u₁ j)) w₁ 3 0 0 := by
  refine ⟨k25Rotation, k25Vel₁, k25Vel₂, k25Weights, k25Weights, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change LinearMap.det (Matrix.toEuclideanLin k25RotMatrix) = 1
    rw [LinearMap.det_toLpLin, k25RotMatrix_det]
  · intro j; fin_cases j <;> norm_num [k25Weights]
  · intro j; fin_cases j <;> norm_num [k25Weights]
  · rw [isStandardized3D_iff]
    simp only [moment3D_eq_sum, fin6_sum_eq, k25Vel₁, k25Weights, vel3_apply_zero,
      vel3_apply_one, vel3_apply_two]
    norm_num
  · rw [isStandardized3D_iff]
    simp only [moment3D_eq_sum, fin6_sum_eq, k25Vel₂, k25Weights, vel3_apply_zero,
      vel3_apply_one, vel3_apply_two]
    norm_num
  · rw [preservesMomentsOn_iff]
    intro k hk
    have hk_eq : k = ![k 0, k 1, k 2] := by ext i; fin_cases i <;> rfl
    rcases mem_k25MomentSet3D_iff.mp hk with hk2 | rfl | rfl | rfl
    · rw [hk_eq] at hk2 ⊢
      rw [momentOrder_fin3] at hk2
      rw [← moment3D_def, ← moment3D_def]
      have h0 : k 0 ≤ 2 := by omega
      have h1 : k 1 ≤ 2 := by omega
      have h2 : k 2 ≤ 2 := by omega
      interval_cases k 0 <;> interval_cases k 1 <;> interval_cases k 2
      all_goals
        first
        | omega
        | (simp only [moment3D_eq_sum, fin6_sum_eq, k25Vel₁, k25Vel₂, k25Weights,
            vel3_apply_zero, vel3_apply_one, vel3_apply_two]; norm_num)
    · rw [← moment3D_def, ← moment3D_def]
      simp only [moment3D_eq_sum, fin6_sum_eq, k25Vel₁, k25Vel₂, k25Weights,
        vel3_apply_zero, vel3_apply_one, vel3_apply_two]; norm_num
    · rw [← moment3D_def, ← moment3D_def]
      simp only [moment3D_eq_sum, fin6_sum_eq, k25Vel₁, k25Vel₂, k25Weights,
        vel3_apply_zero, vel3_apply_one, vel3_apply_two]; norm_num
    · rw [← moment3D_def, ← moment3D_def]
      simp only [moment3D_eq_sum, fin6_sum_eq, k25Vel₁, k25Vel₂, k25Weights,
        vel3_apply_zero, vel3_apply_one, vel3_apply_two]; norm_num
  · have hQ0 : ∀ x : EuclideanSpace ℝ (Fin 3), k25Rotation x 0 = 3 / 5 * x 0 - 4 / 5 * x 1 := by
      intro x
      change (Matrix.toEuclideanLin k25RotMatrix x) 0 = 3 / 5 * x 0 - 4 / 5 * x 1
      simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        WithLp.ofLp_toLp, k25RotMatrix, Matrix.of_apply]
      ring
    simp only [moment3D_eq_sum, pow_zero, mul_one, hQ0, fin6_sum_eq, k25Vel₁, k25Vel₂, k25Weights,
      vel3_apply_zero, vel3_apply_one]
    norm_num

end Papers.arxiv_2509_13259

end

end
