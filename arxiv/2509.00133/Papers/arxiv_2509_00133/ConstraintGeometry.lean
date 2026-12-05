module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dongwon Kim, Dongseok Lee, "Latent-Space
   Mean-Field Theory for Deep BitNet-like Training: Constrained Gradient Flows with Smooth
   Quantization and STE Limits", arXiv:2509.00133, https://arxiv.org/abs/2509.00133. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Normed

/-!
# Zero-Mean Constraint Geometry and Row-Wise Matrix Decomposition

This module formalizes Section 2.1 (`eq:alpha-def`, `eq:proj-def`, `lem:proj`) and the row-wise
weight matrix decomposition from Appendix A.1 of Dongwon Kim and Dongseok Lee, *Latent-Space
Mean-Field Theory for Deep BitNet-like Training: Constrained Gradient Flows with Smooth
Quantization and STE Limits* (`arXiv:2509.00133v1`).

Latent weight matrices live in `Matrix (Fin n) (Fin m) ℝ` equipped with the Frobenius norm via
`Matrix.Norms.Frobenius`, while row and activation vectors live in `EuclideanSpace ℝ (Fin m)`
carrying the Euclidean `L²` norm.

## Main declarations

* `onesMatrix`, `frobeniusInner`, `maxEntryNorm`, `vecMaxNorm`: all-ones weight matrix,
  Frobenius inner product, matrix entrywise supremum norm, and Euclidean-vector coordinate
  supremum norm.
* `frobenius_norm_sq`, `frobenius_norm_eq_sqrt`, `matrix_norm_le_of_abs_le`,
  `vec_norm_le_of_abs_le`: Frobenius and Euclidean `L²` norm identities and entrywise bounds.
* `layerMean`, `zeroMeanProj`, `meanConstraintSet`, `zeroMeanSubspace`, `meanShiftEquiv`:
  layer-mean linear functional `α(W)`, orthogonal zero-mean projection `P(W)`, affine
  mean-constraint hyperplanes `ℋ_c`, and Frobenius isometries `T_c : ℋ_0 ≃ᵢ ℋ_c`.
* `onesVec`, `rowMean`, `rowZeroMeanProj`, `rowZeroMeanCoord`: continuous linear row-vector
  counterparts on `EuclideanSpace ℝ (Fin m)`, Riesz representation, and operator norm `√(1 - m⁻¹)`.
* `rowVec`, `matrixOfRows`: row extraction and matrix assembly connecting matrix-level and
  row-wise representations.

## Source correspondence

* Section 2.1 (`eq:alpha-def`, `eq:proj-def`, `lem:proj`, lines 134–223): `layerMean`,
  `zeroMeanProj`, `meanConstraintSet`, `zeroMeanSubspace`, `layerMean_smul_ones_add_zeroMeanProj`,
  `frobeniusInner_ones_zeroMeanProj`, `frobeniusInner_zeroMeanProj_right`, `zeroMeanProj_idem`,
  `frobenius_norm_sq_eq_layerMean_add_zeroMeanProj`, `meanShiftEquiv`.
* Appendix A.1 (lines 985–994): `rowVec`, `matrixOfRows`, `layerMean_eq_avg_rowMean`,
  `frobenius_norm_sq_eq_sum_rowVec`.
-/

@[expose] public section

noncomputable section

open scoped Matrix.Norms.Frobenius

namespace Papers.arxiv_2509_00133

/-! ### Frobenius and Euclidean norm helpers -/

/-- Squared Frobenius norm `‖A‖_F² = ∑_{i, j} A_{i, j}²` on `Matrix (Fin n) (Fin m) ℝ`. -/
theorem frobenius_norm_sq {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) :
    ‖A‖ ^ 2 = ∑ i, ∑ j, (A i j) ^ 2 := by
  have hnn : 0 ≤ ∑ i : Fin n, ∑ j : Fin m, ‖A i j‖ ^ (2 : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt hnn]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]

/-- Frobenius norm formula `‖A‖_F = √(∑_{i, j} A_{i, j}²)` on `Matrix (Fin n) (Fin m) ℝ`. -/
theorem frobenius_norm_eq_sqrt {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) :
    ‖A‖ = √(∑ i, ∑ j, (A i j) ^ 2) := by
  rw [← frobenius_norm_sq, Real.sqrt_sq (norm_nonneg A)]

/-- Entrywise bound `|A_{i, j}| ≤ c` (`0 ≤ c`) implies `‖A‖_F ≤ √(n m) c`. -/
theorem matrix_norm_le_of_abs_le {n m : ℕ} {A : Matrix (Fin n) (Fin m) ℝ} {c : ℝ}
    (hc : 0 ≤ c) (h : ∀ i j, |A i j| ≤ c) : ‖A‖ ≤ √(n * m : ℝ) * c := by
  rw [← sq_le_sq₀ (norm_nonneg A) (mul_nonneg (Real.sqrt_nonneg _) hc), frobenius_norm_sq,
    mul_pow, Real.sq_sqrt (by positivity : 0 ≤ (n * m : ℝ))]
  calc
    ∑ i : Fin n, ∑ j : Fin m, (A i j) ^ 2 ≤ ∑ _i : Fin n, ∑ _j : Fin m, c ^ 2 :=
      Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (h i j) 2
    _ = (n * m : ℝ) * c ^ 2 := by simp [mul_assoc]

/-- Coordinatewise bound `|x_j| ≤ c` (`0 ≤ c`) implies `‖x‖_2 ≤ √m c` on `EuclideanSpace`. -/
theorem vec_norm_le_of_abs_le {m : ℕ} {x : EuclideanSpace ℝ (Fin m)} {c : ℝ}
    (hc : 0 ≤ c) (h : ∀ j, |x j| ≤ c) : ‖x‖ ≤ √(m : ℝ) * c := by
  rw [← sq_le_sq₀ (norm_nonneg x) (mul_nonneg (Real.sqrt_nonneg _) hc),
    EuclideanSpace.real_norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
  calc
    ∑ j : Fin m, (x j) ^ 2 ≤ ∑ _j : Fin m, c ^ 2 :=
      Finset.sum_le_sum fun j _ ↦ by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (h j) 2
    _ = (m : ℝ) * c ^ 2 := by simp

private lemma cast_mul_pos (n m : ℕ) [NeZero n] [NeZero m] : 0 < (n * m : ℝ) :=
  mul_pos (Nat.cast_pos.mpr (NeZero.pos n)) (Nat.cast_pos.mpr (NeZero.pos m))

/-! ### Section 2.1: Matrix norms, Frobenius inner product, and zero-mean projection -/

/-- The `n × m` all-ones matrix `𝟏_{n × m}` over `ℝ`. -/
def onesMatrix (n m : ℕ) : Matrix (Fin n) (Fin m) ℝ := Matrix.of fun _ _ ↦ 1

theorem onesMatrix_def (n m : ℕ) : onesMatrix n m = Matrix.of fun _ _ ↦ 1 := rfl

@[simp, grind =]
theorem onesMatrix_apply (n m : ℕ) (i : Fin n) (j : Fin m) : onesMatrix n m i j = 1 := rfl

/-- The squared Frobenius norm of the `n × m` all-ones matrix equals `n * m`. -/
theorem norm_onesMatrix_sq (n m : ℕ) : ‖onesMatrix n m‖ ^ 2 = (n * m : ℝ) := by
  simp [frobenius_norm_sq]

/-- The Frobenius norm of the `n × m` all-ones matrix equals `√(n * m)`. -/
@[simp]
theorem norm_onesMatrix (n m : ℕ) : ‖onesMatrix n m‖ = √(n * m : ℝ) := by
  simp [frobenius_norm_eq_sqrt]

/-- The Frobenius inner product `⟨A, B⟩ = ∑ i, ∑ j, A i j * B i j` on `n × m` real matrices. -/
def frobeniusInner {n m : ℕ} (A B : Matrix (Fin n) (Fin m) ℝ) : ℝ := ∑ i, ∑ j, A i j * B i j

theorem frobeniusInner_def {n m : ℕ} (A B : Matrix (Fin n) (Fin m) ℝ) :
    frobeniusInner A B = ∑ i, ∑ j, A i j * B i j := rfl

/-- Symmetry of the Frobenius inner product. -/
theorem frobeniusInner_comm {n m : ℕ} (A B : Matrix (Fin n) (Fin m) ℝ) :
    frobeniusInner A B = frobeniusInner B A := by simp only [frobeniusInner, mul_comm]

theorem frobeniusInner_add_left {n m : ℕ} (A₁ A₂ B : Matrix (Fin n) (Fin m) ℝ) :
    frobeniusInner (A₁ + A₂) B = frobeniusInner A₁ B + frobeniusInner A₂ B := by
  simp only [frobeniusInner, Matrix.add_apply, add_mul, Finset.sum_add_distrib]

theorem frobeniusInner_add_right {n m : ℕ} (A B₁ B₂ : Matrix (Fin n) (Fin m) ℝ) :
    frobeniusInner A (B₁ + B₂) = frobeniusInner A B₁ + frobeniusInner A B₂ := by
  simp only [frobeniusInner, Matrix.add_apply, mul_add, Finset.sum_add_distrib]

theorem frobeniusInner_sub_left {n m : ℕ} (A₁ A₂ B : Matrix (Fin n) (Fin m) ℝ) :
    frobeniusInner (A₁ - A₂) B = frobeniusInner A₁ B - frobeniusInner A₂ B := by
  simp only [frobeniusInner, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib]

theorem frobeniusInner_sub_right {n m : ℕ} (A B₁ B₂ : Matrix (Fin n) (Fin m) ℝ) :
    frobeniusInner A (B₁ - B₂) = frobeniusInner A B₁ - frobeniusInner A B₂ := by
  simp only [frobeniusInner, Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib]

theorem frobeniusInner_smul_left {n m : ℕ} (c : ℝ) (A B : Matrix (Fin n) (Fin m) ℝ) :
    frobeniusInner (c • A) B = c * frobeniusInner A B := by
  simp only [frobeniusInner, Matrix.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]

theorem frobeniusInner_smul_right {n m : ℕ} (c : ℝ) (A B : Matrix (Fin n) (Fin m) ℝ) :
    frobeniusInner A (c • B) = c * frobeniusInner A B := by
  rw [frobeniusInner_comm, frobeniusInner_smul_left, frobeniusInner_comm]

/-- The Frobenius inner product of a matrix with itself equals its squared Frobenius norm. -/
theorem frobeniusInner_self_eq_norm_sq {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) :
    frobeniusInner A A = ‖A‖ ^ 2 := by rw [frobenius_norm_sq, frobeniusInner]; simp only [sq]

@[simp]
theorem frobeniusInner_ones_self (n m : ℕ) :
    frobeniusInner (onesMatrix n m) (onesMatrix n m) = (n * m : ℝ) := by
  rw [frobeniusInner_self_eq_norm_sq, norm_onesMatrix_sq]

/-- Cauchy-Schwarz inequality for the Frobenius inner product and Frobenius norm. -/
theorem abs_frobeniusInner_le_mul_norm {n m : ℕ} (A B : Matrix (Fin n) (Fin m) ℝ) :
    |frobeniusInner A B| ≤ ‖A‖ * ‖B‖ := by
  let u : EuclideanSpace ℝ (Fin n × Fin m) := WithLp.toLp 2 fun p ↦ A p.1 p.2
  let v : EuclideanSpace ℝ (Fin n × Fin m) := WithLp.toLp 2 fun p ↦ B p.1 p.2
  have huv : inner ℝ u v = frobeniusInner A B := by
    simp only [u, v, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, frobeniusInner,
      ← Finset.univ_product_univ, Finset.sum_product, mul_comm]
  have hu : ‖u‖ = ‖A‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg u) (norm_nonneg A), EuclideanSpace.real_norm_sq_eq,
      frobenius_norm_sq, ← Finset.univ_product_univ, Finset.sum_product]
  have hv : ‖v‖ = ‖B‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg v) (norm_nonneg B), EuclideanSpace.real_norm_sq_eq,
      frobenius_norm_sq, ← Finset.univ_product_univ, Finset.sum_product]
  simpa only [huv, hu, hv] using abs_real_inner_le_norm u v

/-- Entrywise supremum norm `‖A‖_∞ = sup_{i, j} |A_{i, j}|` on `Matrix (Fin n) (Fin m) ℝ`. -/
def maxEntryNorm {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) : ℝ :=
  ‖fun p : Fin n × Fin m ↦ A p.1 p.2‖

theorem maxEntryNorm_def {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) :
    maxEntryNorm A = ‖fun p : Fin n × Fin m ↦ A p.1 p.2‖ := rfl

theorem maxEntryNorm_nonneg {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) : 0 ≤ maxEntryNorm A :=
  norm_nonneg _

/-- Every entry of `A` is bounded in absolute value by `maxEntryNorm A`. -/
theorem abs_apply_le_maxEntryNorm {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (i : Fin n)
    (j : Fin m) : |A i j| ≤ maxEntryNorm A := by
  rw [maxEntryNorm]
  simpa only [Real.norm_eq_abs] using norm_le_pi_norm (fun p : Fin n × Fin m ↦ A p.1 p.2) (i, j)

/-- Characterization of upper bounds on `maxEntryNorm A` for `0 ≤ r`. -/
theorem maxEntryNorm_le_iff {n m : ℕ} {A : Matrix (Fin n) (Fin m) ℝ} {r : ℝ} (hr : 0 ≤ r) :
    maxEntryNorm A ≤ r ↔ ∀ i j, |A i j| ≤ r := by
  rw [maxEntryNorm, pi_norm_le_iff_of_nonneg hr]; simp only [Prod.forall, Real.norm_eq_abs]

/-- Triangle inequality for `maxEntryNorm`. -/
theorem maxEntryNorm_add_le {n m : ℕ} (A B : Matrix (Fin n) (Fin m) ℝ) :
    maxEntryNorm (A + B) ≤ maxEntryNorm A + maxEntryNorm B :=
  norm_add_le (fun p : Fin n × Fin m ↦ A p.1 p.2) (fun p : Fin n × Fin m ↦ B p.1 p.2)

/-- Comparison between Frobenius and max-entry norms: `‖A‖_F ≤ √(n m) ‖A‖_∞`. -/
theorem norm_le_sqrt_mul_maxEntryNorm {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) :
    ‖A‖ ≤ √(n * m : ℝ) * maxEntryNorm A :=
  matrix_norm_le_of_abs_le (maxEntryNorm_nonneg A) (abs_apply_le_maxEntryNorm A)

/-- Coordinate supremum norm `‖x‖_∞ = sup_j |x_j|` on `EuclideanSpace ℝ (Fin m)`. -/
def vecMaxNorm {m : ℕ} (x : EuclideanSpace ℝ (Fin m)) : ℝ := ‖x.ofLp‖

theorem vecMaxNorm_def {m : ℕ} (x : EuclideanSpace ℝ (Fin m)) : vecMaxNorm x = ‖x.ofLp‖ := rfl

theorem vecMaxNorm_nonneg {m : ℕ} (x : EuclideanSpace ℝ (Fin m)) : 0 ≤ vecMaxNorm x :=
  norm_nonneg x.ofLp

/-- Every coordinate of `x` is bounded in absolute value by `vecMaxNorm x`. -/
theorem abs_apply_le_vecMaxNorm {m : ℕ} (x : EuclideanSpace ℝ (Fin m)) (j : Fin m) :
    |x j| ≤ vecMaxNorm x := by
  rw [vecMaxNorm]; simpa only [Real.norm_eq_abs] using norm_le_pi_norm x.ofLp j

/-- Characterization of upper bounds on `vecMaxNorm x` for `0 ≤ r`. -/
theorem vecMaxNorm_le_iff {m : ℕ} {x : EuclideanSpace ℝ (Fin m)} {r : ℝ} (hr : 0 ≤ r) :
    vecMaxNorm x ≤ r ↔ ∀ j, |x j| ≤ r := by
  rw [vecMaxNorm, pi_norm_le_iff_of_nonneg hr]; simp only [Real.norm_eq_abs]

/-- Bound `‖x - y‖_∞ ≤ ‖x - y‖_2` on `EuclideanSpace ℝ (Fin m)`. -/
theorem vecMaxNorm_sub_le_norm {m : ℕ} (x y : EuclideanSpace ℝ (Fin m)) :
    vecMaxNorm (x - y) ≤ ‖x - y‖ := by
  rw [vecMaxNorm_le_iff (norm_nonneg _)]; intro j
  rw [← sq_le_sq₀ (abs_nonneg _) (norm_nonneg _), sq_abs, EuclideanSpace.real_norm_sq_eq]
  exact Finset.single_le_sum (fun i _ ↦ sq_nonneg ((x - y) i)) (Finset.mem_univ j)

/-- `vecMaxNorm` is `1`-Lipschitz with respect to the Euclidean `L²` metric. -/
theorem lipschitzWith_vecMaxNorm (m : ℕ) :
    LipschitzWith 1 (vecMaxNorm : EuclideanSpace ℝ (Fin m) → ℝ) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm]
  exact (abs_norm_sub_norm_le x.ofLp y.ofLp).trans (vecMaxNorm_sub_le_norm x y)

/-- Comparison `‖x‖_2 ≤ √m ‖x‖_∞` on `EuclideanSpace ℝ (Fin m)`. -/
theorem norm_le_sqrt_mul_vecMaxNorm {m : ℕ} (x : EuclideanSpace ℝ (Fin m)) :
    ‖x‖ ≤ √(m : ℝ) * vecMaxNorm x :=
  vec_norm_le_of_abs_le (vecMaxNorm_nonneg x) (abs_apply_le_vecMaxNorm x)

/-- Layer mean functional `α(W) = (n m)⁻¹ ∑_{i, j} W_{i, j}` as a real-linear map. -/
def layerMean (n m : ℕ) : Matrix (Fin n) (Fin m) ℝ →ₗ[ℝ] ℝ where
  toFun W := (n * m : ℝ)⁻¹ * ∑ i, ∑ j, W i j
  map_add' _ _ := by simp only [Matrix.add_apply, Finset.sum_add_distrib, mul_add]
  map_smul' _ _ := by
    simp only [Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum, RingHom.id_apply]; ring

theorem layerMean_def (n m : ℕ) (W : Matrix (Fin n) (Fin m) ℝ) :
    layerMean n m W = (n * m : ℝ)⁻¹ * ∑ i, ∑ j, W i j := rfl

@[simp, grind =]
theorem layerMean_apply (n m : ℕ) (W : Matrix (Fin n) (Fin m) ℝ) :
    layerMean n m W = (n * m : ℝ)⁻¹ * ∑ i, ∑ j, W i j := rfl

/-- Representation of `layerMean` via the Frobenius inner product with `onesMatrix`. -/
theorem layerMean_eq_inv_mul_frobeniusInner_ones (n m : ℕ) (W : Matrix (Fin n) (Fin m) ℝ) :
    layerMean n m W = (n * m : ℝ)⁻¹ * frobeniusInner W (onesMatrix n m) := by
  simp [layerMean_apply, frobeniusInner]

/-- For nonempty matrix dimensions, the layer mean of the all-ones matrix is `1`. -/
theorem layerMean_onesMatrix (n m : ℕ) [NeZero n] [NeZero m] :
    layerMean n m (onesMatrix n m) = 1 := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hm : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  simp [layerMean_apply]; field_simp [hn, hm]

/-- The layer mean is bounded in absolute value by `maxEntryNorm W`. -/
theorem abs_layerMean_le_maxEntryNorm {n m : ℕ} [NeZero n] [NeZero m]
    (W : Matrix (Fin n) (Fin m) ℝ) : |layerMean n m W| ≤ maxEntryNorm W := by
  have hnm := cast_mul_pos n m
  rw [layerMean_apply, abs_mul, abs_of_pos (inv_pos.mpr hnm), inv_mul_le_iff₀ hnm]
  refine ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _)).trans ?_
  exact (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
    abs_apply_le_maxEntryNorm W i j).trans (by simp [mul_assoc])

/-- Linear projection `P(W) = W - α(W) 𝟏_{n × m}` onto the zero-mean matrix subspace. -/
def zeroMeanProj (n m : ℕ) : Matrix (Fin n) (Fin m) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin m) ℝ :=
  LinearMap.id - (layerMean n m).smulRight (onesMatrix n m)

theorem zeroMeanProj_def (n m : ℕ) :
    zeroMeanProj n m = LinearMap.id - (layerMean n m).smulRight (onesMatrix n m) := rfl

/-- Matrix-level formula `P(W) = W - α(W) • 𝟏_{n × m}`. -/
theorem zeroMeanProj_eq_sub (n m : ℕ) (W : Matrix (Fin n) (Fin m) ℝ) :
    zeroMeanProj n m W = W - layerMean n m W • onesMatrix n m := rfl

@[simp, grind =]
theorem zeroMeanProj_apply (n m : ℕ) (W : Matrix (Fin n) (Fin m) ℝ) (i : Fin n) (j : Fin m) :
    zeroMeanProj n m W i j = W i j - layerMean n m W := by simp [zeroMeanProj_eq_sub]

/-- For nonempty dimensions, the zero-mean projection annihilates the layer mean. -/
theorem layerMean_zeroMeanProj {n m : ℕ} [NeZero n] [NeZero m] (W : Matrix (Fin n) (Fin m) ℝ) :
    layerMean n m (zeroMeanProj n m W) = 0 := by
  rw [zeroMeanProj_eq_sub, map_sub, map_smul, layerMean_onesMatrix, smul_eq_mul, mul_one, sub_self]

/-- For nonempty dimensions, `zeroMeanProj` vanishes on `onesMatrix`. -/
@[simp]
theorem zeroMeanProj_onesMatrix (n m : ℕ) [NeZero n] [NeZero m] :
    zeroMeanProj n m (onesMatrix n m) = 0 := by
  rw [zeroMeanProj_eq_sub, layerMean_onesMatrix, one_smul, sub_self]

/-- Translation invariance of `zeroMeanProj` along multiples of `onesMatrix`. -/
@[simp]
theorem zeroMeanProj_add_smul_onesMatrix {n m : ℕ} [NeZero n] [NeZero m]
    (W : Matrix (Fin n) (Fin m) ℝ) (c : ℝ) :
    zeroMeanProj n m (W + c • onesMatrix n m) = zeroMeanProj n m W := by
  rw [map_add, map_smul, zeroMeanProj_onesMatrix, smul_zero, add_zero]

/-- Entrywise supremum bound `‖P(W)‖_∞ ≤ 2 ‖W‖_∞`. -/
theorem maxEntryNorm_zeroMeanProj_le {n m : ℕ} [NeZero n] [NeZero m]
    (W : Matrix (Fin n) (Fin m) ℝ) : maxEntryNorm (zeroMeanProj n m W) ≤ 2 * maxEntryNorm W := by
  rw [maxEntryNorm_le_iff (mul_nonneg zero_le_two (maxEntryNorm_nonneg W))]; intro i j
  rw [zeroMeanProj_apply]
  linarith [abs_sub (W i j) (layerMean n m W), abs_apply_le_maxEntryNorm W i j,
    abs_layerMean_le_maxEntryNorm W]

/-- Affine hyperplane `ℋ_c = {W | α(W) = c}` of `n × m` matrices with prescribed layer mean `c`. -/
def meanConstraintSet (n m : ℕ) (c : ℝ) : Set (Matrix (Fin n) (Fin m) ℝ) :=
  {W | layerMean n m W = c}

theorem meanConstraintSet_def (n m : ℕ) (c : ℝ) :
    meanConstraintSet n m c = {W | layerMean n m W = c} := rfl

@[simp, grind =]
theorem mem_meanConstraintSet_iff {n m : ℕ} {c : ℝ} {W : Matrix (Fin n) (Fin m) ℝ} :
    W ∈ meanConstraintSet n m c ↔ layerMean n m W = c := Iff.rfl

/-- Submodule `ℋ_0 = ker α` of `n × m` matrices with zero layer mean. -/
def zeroMeanSubspace (n m : ℕ) : Submodule ℝ (Matrix (Fin n) (Fin m) ℝ) :=
  LinearMap.ker (layerMean n m)

theorem zeroMeanSubspace_def (n m : ℕ) :
    zeroMeanSubspace n m = LinearMap.ker (layerMean n m) := rfl

@[simp, grind =]
theorem mem_zeroMeanSubspace_iff {n m : ℕ} {W : Matrix (Fin n) (Fin m) ℝ} :
    W ∈ zeroMeanSubspace n m ↔ layerMean n m W = 0 := Iff.rfl

/-- Coercion of `zeroMeanSubspace` agrees with `meanConstraintSet n m 0`. -/
@[simp]
theorem coe_zeroMeanSubspace (n m : ℕ) :
    (zeroMeanSubspace n m : Set (Matrix (Fin n) (Fin m) ℝ)) = meanConstraintSet n m 0 := rfl

/-- Orthogonal decomposition identity `α(W) 𝟏 + P(W) = W` (Lemma 2.1(i)). -/
theorem layerMean_smul_ones_add_zeroMeanProj {n m : ℕ} (W : Matrix (Fin n) (Fin m) ℝ) :
    layerMean n m W • onesMatrix n m + zeroMeanProj n m W = W := by
  rw [zeroMeanProj_eq_sub, add_sub_cancel]

/-- Frobenius orthogonality `⟨𝟏, P(W)⟩ = 0` between `onesMatrix` and `zeroMeanProj`
(Lemma 2.1(i)). -/
theorem frobeniusInner_ones_zeroMeanProj {n m : ℕ} [NeZero n] [NeZero m]
    (W : Matrix (Fin n) (Fin m) ℝ) :
    frobeniusInner (onesMatrix n m) (zeroMeanProj n m W) = 0 := by
  rw [frobeniusInner_comm, ← mul_eq_zero_iff_left (inv_ne_zero (cast_mul_pos n m).ne'),
    ← layerMean_eq_inv_mul_frobeniusInner_ones, layerMean_zeroMeanProj]

/-- Self-adjointness `⟨A, P(B)⟩ = ⟨P(A), B⟩` of `zeroMeanProj` for the Frobenius inner product
(Lemma 2.1(ii)). -/
theorem frobeniusInner_zeroMeanProj_right {n m : ℕ} [NeZero n] [NeZero m]
    (A B : Matrix (Fin n) (Fin m) ℝ) :
    frobeniusInner A (zeroMeanProj n m B) = frobeniusInner (zeroMeanProj n m A) B := by
  have hnm := (cast_mul_pos n m).ne'
  have hones : ∀ M : Matrix (Fin n) (Fin m) ℝ,
      frobeniusInner M (onesMatrix n m) = (n * m : ℝ) * layerMean n m M := fun M ↦ by
    rw [layerMean_eq_inv_mul_frobeniusInner_ones, ← mul_assoc, mul_inv_cancel₀ hnm, one_mul]
  rw [zeroMeanProj_eq_sub, zeroMeanProj_eq_sub, frobeniusInner_sub_right, frobeniusInner_sub_left,
    frobeniusInner_smul_right, frobeniusInner_smul_left, frobeniusInner_comm (onesMatrix n m) B,
    hones A, hones B]
  ring

/-- Idempotence `P(P(W)) = P(W)` of the zero-mean matrix projection (Lemma 2.1(ii)). -/
@[simp]
theorem zeroMeanProj_idem {n m : ℕ} [NeZero n] [NeZero m] (W : Matrix (Fin n) (Fin m) ℝ) :
    zeroMeanProj n m (zeroMeanProj n m W) = zeroMeanProj n m W := by
  rw [zeroMeanProj_eq_sub n m (zeroMeanProj n m W), layerMean_zeroMeanProj, zero_smul, sub_zero]

/-- Pythagorean Frobenius norm identity `‖W‖_F^2 = n m |α(W)|^2 + ‖P(W)‖_F^2`
(Lemma 2.1(iii)). -/
theorem frobenius_norm_sq_eq_layerMean_add_zeroMeanProj {n m : ℕ} [NeZero n] [NeZero m]
    (W : Matrix (Fin n) (Fin m) ℝ) :
    ‖W‖ ^ 2 = (n * m : ℝ) * |layerMean n m W| ^ 2 + ‖zeroMeanProj n m W‖ ^ 2 := by
  let U := layerMean n m W • onesMatrix n m
  let V := zeroMeanProj n m W
  have hUV : frobeniusInner U V = 0 := by
    rw [frobeniusInner_smul_left, frobeniusInner_ones_zeroMeanProj, mul_zero]
  have hVU : frobeniusInner V U = 0 := by rw [frobeniusInner_comm, hUV]
  have hUU : frobeniusInner U U = (n * m : ℝ) * |layerMean n m W| ^ 2 := by
    rw [frobeniusInner_smul_left, frobeniusInner_smul_right, frobeniusInner_ones_self, sq_abs]; ring
  calc
    ‖W‖ ^ 2 = frobeniusInner (U + V) (U + V) := by
      rw [layerMean_smul_ones_add_zeroMeanProj, frobeniusInner_self_eq_norm_sq]
    _ = (n * m : ℝ) * |layerMean n m W| ^ 2 + ‖V‖ ^ 2 := by
      rw [frobeniusInner_add_left, frobeniusInner_add_right, frobeniusInner_add_right, hUU, hUV,
        hVU, frobeniusInner_self_eq_norm_sq]; ring

/-- Contractivity `‖P(W)‖_F ≤ ‖W‖_F` of the zero-mean matrix projection. -/
theorem norm_zeroMeanProj_le {n m : ℕ} [NeZero n] [NeZero m] (W : Matrix (Fin n) (Fin m) ℝ) :
    ‖zeroMeanProj n m W‖ ≤ ‖W‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
    frobenius_norm_sq_eq_layerMean_add_zeroMeanProj W]
  exact le_add_of_nonneg_left (by positivity)

/-- Affine translation `W ↦ W + c 𝟏_{n × m}` is a Frobenius isometry `ℋ_0 ≃ᵢ ℋ_c`
(Lemma 2.1(iv)). -/
def meanShiftEquiv (n m : ℕ) [NeZero n] [NeZero m] (c : ℝ) :
    meanConstraintSet n m 0 ≃ᵢ meanConstraintSet n m c where
  toFun W := ⟨W.1 + c • onesMatrix n m, by
    rw [mem_meanConstraintSet_iff, map_add, map_smul, W.2, layerMean_onesMatrix, smul_eq_mul,
      mul_one, zero_add]⟩
  invFun W := ⟨W.1 - c • onesMatrix n m, by
    rw [mem_meanConstraintSet_iff, map_sub, map_smul, W.2, layerMean_onesMatrix, smul_eq_mul,
      mul_one, sub_self]⟩
  left_inv W := by ext1; simp
  right_inv W := by ext1; simp
  isometry_toFun := Isometry.of_dist_eq fun A B ↦ by
    change dist (A.1 + c • onesMatrix n m) (B.1 + c • onesMatrix n m) = dist A.1 B.1
    simp [dist_eq_norm]

@[simp]
theorem coe_meanShiftEquiv_apply (n m : ℕ) [NeZero n] [NeZero m] (c : ℝ)
    (W : meanConstraintSet n m 0) :
    (meanShiftEquiv n m c W : Matrix (Fin n) (Fin m) ℝ) = W.1 + c • onesMatrix n m := rfl

@[simp]
theorem coe_meanShiftEquiv_symm_apply (n m : ℕ) [NeZero n] [NeZero m] (c : ℝ)
    (W : meanConstraintSet n m c) :
    ((meanShiftEquiv n m c).symm W : Matrix (Fin n) (Fin m) ℝ) = W.1 - c • onesMatrix n m := rfl

/-! ### Row-vector counterparts on `EuclideanSpace ℝ (Fin m)` -/

/-- The all-ones vector `𝟏_m ∈ EuclideanSpace ℝ (Fin m)`. -/
def onesVec (m : ℕ) : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 fun _ ↦ 1

theorem onesVec_def (m : ℕ) : onesVec m = WithLp.toLp 2 fun _ ↦ 1 := rfl

@[simp, grind =] theorem onesVec_apply (m : ℕ) (j : Fin m) : onesVec m j = 1 := rfl

@[simp] theorem norm_onesVec (m : ℕ) : ‖onesVec m‖ = √(m : ℝ) := by simp [EuclideanSpace.norm_eq]

/-- Continuous linear row-mean functional `w ↦ m⁻¹ ∑_j w_j` on `EuclideanSpace ℝ (Fin m)`. -/
def rowMean (m : ℕ) : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ :=
  (m : ℝ)⁻¹ • ∑ j : Fin m, EuclideanSpace.proj j

theorem rowMean_def (m : ℕ) : rowMean m = (m : ℝ)⁻¹ • ∑ j : Fin m, EuclideanSpace.proj j := rfl

@[simp, grind =]
theorem rowMean_apply (m : ℕ) (w : EuclideanSpace ℝ (Fin m)) :
    rowMean m w = (m : ℝ)⁻¹ * ∑ j : Fin m, w j := by simp [rowMean]

/-- Inner-product representation of `rowMean` against `onesVec`. -/
theorem rowMean_eq_inv_mul_inner_onesVec (m : ℕ) (w : EuclideanSpace ℝ (Fin m)) :
    rowMean m w = (m : ℝ)⁻¹ * inner ℝ (onesVec m) w := by simp [rowMean_apply, PiLp.inner_apply]

/-- For nonempty row dimension, the row mean of `onesVec` is `1`. -/
theorem rowMean_onesVec (m : ℕ) [NeZero m] : rowMean m (onesVec m) = 1 := by
  have hm : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m); simp [rowMean_apply, hm]

/-- The row mean is bounded in absolute value by `vecMaxNorm w`. -/
theorem abs_rowMean_le_vecMaxNorm {m : ℕ} [NeZero m] (w : EuclideanSpace ℝ (Fin m)) :
    |rowMean m w| ≤ vecMaxNorm w := by
  have hm : 0 < (m : ℝ) := Nat.cast_pos.mpr (NeZero.pos m)
  rw [rowMean_apply, abs_mul, abs_of_pos (inv_pos.mpr hm), inv_mul_le_iff₀ hm]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum fun j _ ↦ abs_apply_le_vecMaxNorm w j).trans (by simp))

/-- Continuous linear projection `w ↦ w - rowMean m w • onesVec m` onto zero-mean row vectors. -/
def rowZeroMeanProj (m : ℕ) : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m)) - (rowMean m).smulRight (onesVec m)

theorem rowZeroMeanProj_def (m : ℕ) :
    rowZeroMeanProj m =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m)) - (rowMean m).smulRight (onesVec m) :=
  rfl

/-- Vector-level formula `rowZeroMeanProj m w = w - rowMean m w • onesVec m`. -/
theorem rowZeroMeanProj_eq_sub (m : ℕ) (w : EuclideanSpace ℝ (Fin m)) :
    rowZeroMeanProj m w = w - rowMean m w • onesVec m := rfl

@[simp, grind =]
theorem rowZeroMeanProj_apply (m : ℕ) (w : EuclideanSpace ℝ (Fin m)) (j : Fin m) :
    rowZeroMeanProj m w j = w j - rowMean m w := by simp [rowZeroMeanProj_eq_sub]

/-- For nonempty row dimension, `rowZeroMeanProj` annihilates `rowMean`. -/
theorem rowMean_rowZeroMeanProj {m : ℕ} [NeZero m] (w : EuclideanSpace ℝ (Fin m)) :
    rowMean m (rowZeroMeanProj m w) = 0 := by
  rw [rowZeroMeanProj_eq_sub, map_sub, map_smul, rowMean_onesVec, smul_eq_mul, mul_one, sub_self]

/-- Idempotence of the row zero-mean projection. -/
@[simp]
theorem rowZeroMeanProj_idem {m : ℕ} [NeZero m] (w : EuclideanSpace ℝ (Fin m)) :
    rowZeroMeanProj m (rowZeroMeanProj m w) = rowZeroMeanProj m w := by
  rw [rowZeroMeanProj_eq_sub m (rowZeroMeanProj m w), rowMean_rowZeroMeanProj, zero_smul, sub_zero]

/-- Self-adjointness of `rowZeroMeanProj` with respect to the Euclidean inner product. -/
theorem inner_rowZeroMeanProj_right {m : ℕ} [NeZero m] (u v : EuclideanSpace ℝ (Fin m)) :
    inner ℝ u (rowZeroMeanProj m v) = inner ℝ (rowZeroMeanProj m u) v := by
  have hm : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  have hones : ∀ w : EuclideanSpace ℝ (Fin m), inner ℝ (onesVec m) w = (m : ℝ) * rowMean m w :=
    fun w ↦ by rw [rowMean_eq_inv_mul_inner_onesVec, ← mul_assoc, mul_inv_cancel₀ hm, one_mul]
  rw [rowZeroMeanProj_eq_sub, rowZeroMeanProj_eq_sub, inner_sub_right, inner_sub_left,
    real_inner_smul_right, real_inner_smul_left, real_inner_comm (onesVec m) u, hones u, hones v]
  ring

/-- Euclidean contractivity `‖rowZeroMeanProj m w‖_2 ≤ ‖w‖_2`. -/
theorem norm_rowZeroMeanProj_le {m : ℕ} [NeZero m] (w : EuclideanSpace ℝ (Fin m)) :
    ‖rowZeroMeanProj m w‖ ≤ ‖w‖ := by
  have hm : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  have h0 : inner ℝ (onesVec m) (rowZeroMeanProj m w) = 0 := by
    rw [← mul_eq_zero_iff_left (inv_ne_zero hm), ← rowMean_eq_inv_mul_inner_onesVec,
      rowMean_rowZeroMeanProj]
  have horth : inner ℝ (rowMean m w • onesVec m) (rowZeroMeanProj m w) = 0 := by
    rw [real_inner_smul_left, h0, mul_zero]
  have hdecomp : rowMean m w • onesVec m + rowZeroMeanProj m w = w := by
    rw [rowZeroMeanProj_eq_sub, add_sub_cancel]
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  conv_rhs => rw [← hdecomp]
  rw [norm_add_sq_real, horth, mul_zero, add_zero]
  exact le_add_of_nonneg_left (sq_nonneg _)

/-- Coordinate supremum bound `‖rowZeroMeanProj m w‖_∞ ≤ 2 ‖w‖_∞`. -/
theorem vecMaxNorm_rowZeroMeanProj_le {m : ℕ} [NeZero m] (w : EuclideanSpace ℝ (Fin m)) :
    vecMaxNorm (rowZeroMeanProj m w) ≤ 2 * vecMaxNorm w := by
  rw [vecMaxNorm_le_iff (mul_nonneg zero_le_two (vecMaxNorm_nonneg w))]; intro j
  rw [rowZeroMeanProj_apply]
  linarith [abs_sub (w j) (rowMean m w), abs_apply_le_vecMaxNorm w j, abs_rowMean_le_vecMaxNorm w]

/-- Continuous linear functional extracting the `j`-th coordinate of `rowZeroMeanProj m w`. -/
def rowZeroMeanCoord (m : ℕ) (j : Fin m) : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ :=
  (EuclideanSpace.proj (𝕜 := ℝ) j).comp (rowZeroMeanProj m)

theorem rowZeroMeanCoord_def (m : ℕ) (j : Fin m) :
    rowZeroMeanCoord m j = (EuclideanSpace.proj (𝕜 := ℝ) j).comp (rowZeroMeanProj m) := rfl

@[simp, grind =]
theorem rowZeroMeanCoord_apply (m : ℕ) (j : Fin m) (w : EuclideanSpace ℝ (Fin m)) :
    rowZeroMeanCoord m j w = w j - rowMean m w := rowZeroMeanProj_apply m w j

/-- Riesz inner-product representation of `rowZeroMeanCoord m j`. -/
theorem rowZeroMeanCoord_eq_inner (m : ℕ) (j : Fin m) (w : EuclideanSpace ℝ (Fin m)) :
    rowZeroMeanCoord m j w =
      inner ℝ (WithLp.toLp 2 fun q : Fin m ↦ (if q = j then 1 else 0) - (m : ℝ)⁻¹) w := by
  rw [rowZeroMeanCoord_apply, rowMean_apply, PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ← Finset.sum_mul]
  ring

/-- The operator norm of `rowZeroMeanCoord m j` equals `√(1 - m⁻¹)`. -/
theorem norm_rowZeroMeanCoord (m : ℕ) (j : Fin m) :
    ‖rowZeroMeanCoord m j‖ = √(1 - (m : ℝ)⁻¹) := by
  let v : EuclideanSpace ℝ (Fin m) :=
    WithLp.toLp 2 fun q : Fin m ↦ (if q = j then (1 : ℝ) else 0) - (m : ℝ)⁻¹
  have hm_ne : (m : ℝ) ≠ 0 := (Nat.cast_pos.mpr j.pos).ne'
  have hv_sq : ‖v‖ ^ 2 = 1 - (m : ℝ)⁻¹ := by
    rw [EuclideanSpace.real_norm_sq_eq]
    have hterm : ∀ q : Fin m,
        ((if q = j then (1 : ℝ) else 0) - (m : ℝ)⁻¹) ^ 2 =
          (if q = j then (1 : ℝ) else 0) - 2 * (m : ℝ)⁻¹ * (if q = j then 1 else 0) +
            ((m : ℝ)⁻¹) ^ 2 := fun q ↦ by split_ifs <;> ring
    simp [v, hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    field_simp [hm_ne]; ring
  have hle : ‖rowZeroMeanCoord m j‖ ≤ ‖v‖ :=
    ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg v) fun w ↦ by
      rw [Real.norm_eq_abs, rowZeroMeanCoord_eq_inner]; exact abs_real_inner_le_norm v w
  have hge : ‖v‖ ≤ ‖rowZeroMeanCoord m j‖ := by
    by_cases hv0 : ‖v‖ = 0
    · rw [hv0]; exact norm_nonneg _
    · have hv_pos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg v) (Ne.symm hv0)
      have hvv : ‖v‖ ^ 2 ≤ ‖rowZeroMeanCoord m j‖ * ‖v‖ :=
        (real_inner_self_eq_norm_sq v).symm.trans_le <|
          (rowZeroMeanCoord_eq_inner m j v).symm.trans_le <|
            (le_abs_self _).trans ((rowZeroMeanCoord m j).le_opNorm v)
      nlinarith
  rw [le_antisymm hle hge, ← Real.sqrt_sq (norm_nonneg v), hv_sq]

/-- For `2 ≤ m`, `rowZeroMeanCoord m j` is a nonzero functional with strictly positive norm. -/
theorem norm_rowZeroMeanCoord_pos {m : ℕ} (hm : 2 ≤ m) (j : Fin m) :
    0 < ‖rowZeroMeanCoord m j‖ := by
  rw [norm_rowZeroMeanCoord]
  have hm2 : (2 : ℝ) ≤ m := Nat.ofNat_le_cast.mpr hm
  exact Real.sqrt_pos_of_pos (by linarith [inv_lt_one_of_one_lt₀ (by linarith : (1 : ℝ) < m)])

/-! ### Row-wise matrix representation (Appendix A.1) -/

/-- Extract the `i`-th row of `W : Matrix (Fin n) (Fin m) ℝ` as a vector in
`EuclideanSpace ℝ (Fin m)`. -/
def rowVec {n m : ℕ} (W : Matrix (Fin n) (Fin m) ℝ) (i : Fin n) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (W i)

theorem rowVec_def {n m : ℕ} (W : Matrix (Fin n) (Fin m) ℝ) (i : Fin n) :
    rowVec W i = WithLp.toLp 2 (W i) := rfl

@[simp, grind =]
theorem rowVec_apply {n m : ℕ} (W : Matrix (Fin n) (Fin m) ℝ) (i : Fin n) (j : Fin m) :
    rowVec W i j = W i j := rfl

/-- Assemble `n` row vectors `w : Fin n → EuclideanSpace ℝ (Fin m)` into an `n × m` matrix. -/
def matrixOfRows {n m : ℕ} (w : Fin n → EuclideanSpace ℝ (Fin m)) : Matrix (Fin n) (Fin m) ℝ :=
  Matrix.of fun i j ↦ w i j

theorem matrixOfRows_def {n m : ℕ} (w : Fin n → EuclideanSpace ℝ (Fin m)) :
    matrixOfRows w = Matrix.of fun i j ↦ w i j := rfl

@[simp, grind =]
theorem matrixOfRows_apply {n m : ℕ} (w : Fin n → EuclideanSpace ℝ (Fin m)) (i : Fin n)
    (j : Fin m) : matrixOfRows w i j = w i j := rfl

@[simp]
theorem rowVec_matrixOfRows {n m : ℕ} (w : Fin n → EuclideanSpace ℝ (Fin m)) (i : Fin n) :
    rowVec (matrixOfRows w) i = w i := by ext j; rfl

@[simp]
theorem matrixOfRows_rowVec {n m : ℕ} (W : Matrix (Fin n) (Fin m) ℝ) :
    matrixOfRows (rowVec W) = W := by ext i j; rfl

/-- The layer mean of a matrix equals the average of the row means of its rows. -/
theorem layerMean_eq_avg_rowMean {n m : ℕ} (W : Matrix (Fin n) (Fin m) ℝ) :
    layerMean n m W = (n : ℝ)⁻¹ * ∑ i : Fin n, rowMean m (rowVec W i) := by
  simp only [layerMean_apply, rowMean_apply, rowVec_apply, ← Finset.mul_sum, mul_inv, mul_assoc]

/-- The squared Frobenius norm of a matrix equals the sum of squared Euclidean norms of its rows. -/
theorem frobenius_norm_sq_eq_sum_rowVec {n m : ℕ} (W : Matrix (Fin n) (Fin m) ℝ) :
    ‖W‖ ^ 2 = ∑ i : Fin n, ‖rowVec W i‖ ^ 2 := by
  rw [frobenius_norm_sq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [EuclideanSpace.real_norm_sq_eq]; rfl

end Papers.arxiv_2509_00133
