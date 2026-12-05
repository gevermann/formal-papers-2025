module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonidas Gkimisis, Süleyman Yıldız,
   Peter Benner, Thomas Richter, "A CFL-type Condition and Theoretical Insights for
   Discrete-Time Sparse Full-Order Model Inference", arXiv:2505.01244,
   https://arxiv.org/abs/2505.01244v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.GershgorinDisc
public import PaperLib.LinearAlgebra.Matrix.PerronSensitivity
public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares

import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Discrete-Time Sparse Full-Order Model Formulation, Regularization, and Stability

This module formalizes Section 2 of Leonidas Gkimisis, Süleyman Yıldız,
Peter Benner, and Thomas Richter, *A CFL-type Condition and Theoretical Insights for Discrete-Time
Sparse Full-Order Model Inference* (`arXiv:2505.01244`):

1. **Quadratic and local-stencil discrete-time sFOM dynamics**: the full-order quadratic discrete
   update `\mathbf{u}^{k+1} = \mathbf{A}_d \mathbf{u}^k + \mathbf{H}_d(\mathbf{u}^k \otimes
   \mathbf{u}^k) + \mathbf{c}_d`, the local-support quadratic feature vector
   `\mathbf{f}(\mathbf{u}^k_{Q_i}) \in \mathbb{R}^{r_i^2 + r_i + 1}`, and exact agreement with
   the local stencil update `u_i^{k+1} = \mathbf{f}(\mathbf{u}^k_{Q_i})^\top \bm{\beta}_i`.
2. **Snapshot least-squares and data augmentation**: snapshot matrices `\mathcal{D}_i`, target
   vectors `\mathbf{d}_i`, the unregularized least-squares formulation (`Matrix.IsLeastSquaresSol`),
   and stacked multi-DOF data augmentation with additive objective decomposition.
3. **Gershgorin / `\ell_\infty`-norm stability and `\ell_2` regularization**: equivalence between
   the row-wise `\ell_1` bound `\|\bm{\beta}_i\|_1 \le 1` and induced `\ell_\infty`-norm
   contractivity, containment of all complex eigenvalues in the closed unit disk via Gershgorin's
   circle theorem, the `\ell_1`–`\ell_2` norm bound `\|\bm{\beta}\|_2 \le \|\bm{\beta}\|_1 \le
   \sqrt{d}\,\|\bm{\beta}\|_2`, global minimality of the Tikhonov regularized solution, and an
   explicit regularization threshold guaranteeing Gershgorin stability.

## Main declarations

- `Papers.arxiv_2505_01244.quadFeatureVec`, `Papers.arxiv_2505_01244.card_quadFeatureIndex`,
  `Papers.arxiv_2505_01244.quadFomStep`, `Papers.arxiv_2505_01244.localStencilStep`,
  `Papers.arxiv_2505_01244.quadFomStep_eq_localStencilStep`.
- `Papers.arxiv_2505_01244.snapshotMatrix`, `Papers.arxiv_2505_01244.targetVector`,
  `Papers.arxiv_2505_01244.augmentedSnapshotMatrix`,
  `Papers.arxiv_2505_01244.augmentedTargetVector`,
  `Papers.arxiv_2505_01244.augmented_residual_norm_sq`,
  `Papers.arxiv_2505_01244.isLeastSquaresSol_augmented_iff_normal_eq`.
- `Papers.arxiv_2505_01244.l2Norm_le_l1Norm`,
  `Papers.arxiv_2505_01244.l1Norm_le_sqrt_mul_l2Norm`,
  `Papers.arxiv_2505_01244.linftyOpNorm_le_one_iff_row_l1_le_one`,
  `Papers.arxiv_2505_01244.linftyOpNorm_le_one_of_row_l1_le_one`,
  `Papers.arxiv_2505_01244.pow_linftyOpNorm_le_one`,
  `Papers.arxiv_2505_01244.eigenvalue_norm_le_one_of_row_l1_le_one`,
  `Papers.arxiv_2505_01244.tikhonov_unique_minimizer`,
  `Papers.arxiv_2505_01244.tikhonov_row_l1_le_one`.

## Source correspondence

- `sFOM_v2.tex` (`arXiv:2505.01244`):
  - Eq. `\eqref{coefs_disc}`: `localStencilStep`.
  - Eqs. `\eqref{fom_structure_disc}`, `\eqref{fom_variables_i}`: `quadFeatureVec`,
    `card_quadFeatureIndex`, `quadFomStep`, `quadFomStep_eq_localStencilStep`.
  - Eqs. `\eqref{data_snapshots}`, `\eqref{LSform}`, `\eqref{daug}`: `snapshotMatrix`,
    `targetVector`, `augmentedSnapshotMatrix`, `augmentedTargetVector`,
    `augmented_residual_norm_sq`, `isLeastSquaresSol_augmented_iff_normal_eq`.
  - Eqs. `\eqref{LS_reg}`, `\eqref{eigs_discrete}`, `\eqref{GerSt}`, `\eqref{L1_L2}`:
    `l2Norm_le_l1Norm`, `l1Norm_le_sqrt_mul_l2Norm`, `linftyOpNorm_le_one_iff_row_l1_le_one`,
    `linftyOpNorm_le_one_of_row_l1_le_one`, `pow_linftyOpNorm_le_one`,
    `eigenvalue_norm_le_one_of_row_l1_le_one`, `tikhonov_unique_minimizer`,
    `tikhonov_row_l1_le_one`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2505_01244

open scoped Matrix InnerProductSpace

/-! ### Quadratic and local-stencil discrete-time sFOM formulation -/

section QuadModel

/-- Index type `Fin r ⊕ (Fin r × Fin r) ⊕ Unit` parameterizing linear, Kronecker-quadratic, and
constant features of a local stencil of size `r`. -/
abbrev QuadFeatureIndex (r : ℕ) : Type := Fin r ⊕ (Fin r × Fin r) ⊕ Unit

/-- The feature dimension of `QuadFeatureIndex r` equals `r ^ 2 + r + 1`. -/
theorem card_quadFeatureIndex (r : ℕ) :
    Fintype.card (QuadFeatureIndex r) = r ^ 2 + r + 1 := by
  simp only [QuadFeatureIndex, Fintype.card_sum, Fintype.card_fin, Fintype.card_prod,
    Fintype.card_unit]
  ring

/-- Local quadratic feature vector `\mathbf{f}(\mathbf{u}_{Q_i}) = [\mathbf{u}_{Q_i};
\mathbf{u}_{Q_i} \otimes \mathbf{u}_{Q_i}; 1]` for stencil values `uQ : Fin r → ℝ`. -/
@[expose] def quadFeatureVec {r : ℕ} (uQ : Fin r → ℝ) : QuadFeatureIndex r → ℝ
  | .inl a => uQ a
  | .inr (.inl (a, b)) => uQ a * uQ b
  | .inr (.inr ()) => 1

/-- Definitional expansion of `quadFeatureVec`. -/
theorem quadFeatureVec_def {r : ℕ} (uQ : Fin r → ℝ) :
    quadFeatureVec uQ = fun idx ↦ match idx with
      | .inl a => uQ a
      | .inr (.inl (a, b)) => uQ a * uQ b
      | .inr (.inr ()) => 1 := by
  ext idx
  rcases idx with a | ⟨a, b⟩ | ⟨⟩ <;> rfl

@[simp, grind =]
theorem quadFeatureVec_inl {r : ℕ} (uQ : Fin r → ℝ) (a : Fin r) :
    quadFeatureVec uQ (.inl a) = uQ a := rfl

@[simp, grind =]
theorem quadFeatureVec_inr_inl {r : ℕ} (uQ : Fin r → ℝ) (p : Fin r × Fin r) :
    quadFeatureVec uQ (.inr (.inl p)) = uQ p.1 * uQ p.2 := rfl

@[simp, grind =]
theorem quadFeatureVec_inr_inr {r : ℕ} (uQ : Fin r → ℝ) :
    quadFeatureVec uQ (.inr (.inr ())) = 1 := rfl

/-- Local discrete-time stencil update
`u_i^{k+1} = \mathbf{f}(\mathbf{u}^k_{Q_i})^\top \bm{\beta}_i`
for feature map `f` and local coefficient vector `β : p → ℝ`. -/
@[expose] def localStencilStep {p : Type*} [Fintype p] (f : p → ℝ) (β : p → ℝ) : ℝ :=
  dotProduct f β

/-- Definitional expansion of `localStencilStep`. -/
theorem localStencilStep_def {p : Type*} [Fintype p] (f : p → ℝ) (β : p → ℝ) :
    localStencilStep f β = ∑ j : p, f j * β j := rfl

/-- Full-order discrete-time quadratic state update
`\mathbf{u}^{k+1} = \mathbf{A}_d \mathbf{u}^k + \mathbf{H}_d(\mathbf{u}^k \otimes \mathbf{u}^k)
+ \mathbf{c}_d` on state index type `ι`. -/
@[expose] def quadFomStep {ι : Type*} [Fintype ι] (Ad : Matrix ι ι ℝ) (Hd : Matrix ι (ι × ι) ℝ)
    (cd : ι → ℝ) (u : ι → ℝ) (i : ι) : ℝ :=
  (Ad *ᵥ u) i + (Hd *ᵥ fun p : ι × ι ↦ u p.1 * u p.2) i + cd i

/-- Definitional expansion of `quadFomStep`. -/
theorem quadFomStep_def {ι : Type*} [Fintype ι] (Ad : Matrix ι ι ℝ) (Hd : Matrix ι (ι × ι) ℝ)
    (cd : ι → ℝ) (u : ι → ℝ) (i : ι) :
    quadFomStep Ad Hd cd u i =
      (∑ j : ι, Ad i j * u j) + (∑ p : ι × ι, Hd i p * (u p.1 * u p.2)) + cd i := rfl

/-- When row `i` of `Ad` and `Hd` is supported on the injective stencil embedding `q : Fin r ↪ ι`
with local weights `β`, the full-order quadratic step `quadFomStep` coincides identically with
`localStencilStep (quadFeatureVec (u ∘ q)) β`. -/
theorem quadFomStep_eq_localStencilStep {ι : Type*} [Fintype ι] {r : ℕ}
    (q : Fin r ↪ ι) (Ad : Matrix ι ι ℝ) (Hd : Matrix ι (ι × ι) ℝ) (cd : ι → ℝ)
    (β : QuadFeatureIndex r → ℝ) (i : ι)
    (hA_supp : ∀ j : ι, j ∉ Set.range q → Ad i j = 0)
    (hA_val : ∀ a : Fin r, Ad i (q a) = β (.inl a))
    (hH_supp : ∀ p : ι × ι, p.1 ∉ Set.range q ∨ p.2 ∉ Set.range q → Hd i p = 0)
    (hH_val : ∀ a b : Fin r, Hd i (q a, q b) = β (.inr (.inl (a, b))))
    (hc_val : cd i = β (.inr (.inr ())))
    (u : ι → ℝ) :
    quadFomStep Ad Hd cd u i = localStencilStep (quadFeatureVec (u ∘ q)) β := by
  classical
  have hlin : (∑ j : ι, Ad i j * u j) = ∑ a : Fin r, u (q a) * β (.inl a) := by
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image q))]
    · rw [Finset.sum_image (fun a _ b _ hab ↦ q.injective hab)]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [hA_val a, mul_comm]
    · intro j _ hj
      have hj' : j ∉ Set.range q := by
        simpa [Finset.mem_image] using hj
      rw [hA_supp j hj', zero_mul]
  let qProd : Fin r × Fin r ↪ ι × ι :=
    ⟨fun p ↦ (q p.1, q p.2), fun p₁ p₂ h ↦ by
      rcases Prod.mk.inj h with ⟨h1, h2⟩
      exact Prod.ext (q.injective h1) (q.injective h2)⟩
  have hquad : (∑ p : ι × ι, Hd i p * (u p.1 * u p.2)) =
      ∑ p : Fin r × Fin r, (u (q p.1) * u (q p.2)) * β (.inr (.inl p)) := by
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image qProd))]
    · rw [Finset.sum_image (fun p₁ _ p₂ _ hp ↦ qProd.injective hp)]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      change Hd i (q p.1, q p.2) * (u (q p.1) * u (q p.2)) = _
      rw [hH_val p.1 p.2, mul_comm]
    · intro p _ hp
      have hp' : p.1 ∉ Set.range q ∨ p.2 ∉ Set.range q := by
        by_contra hboth
        push Not at hboth
        rcases hboth with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
        apply hp
        refine Finset.mem_image.mpr ⟨(a, b), Finset.mem_univ _, ?_⟩
        exact Prod.ext ha hb
      rw [hH_supp p hp', zero_mul]
  rw [quadFomStep_def, localStencilStep_def, Fintype.sum_sum_type, Fintype.sum_sum_type,
    Fintype.sum_unique (ι := Unit), hlin, hquad, hc_val]
  simp only [Function.comp_apply, quadFeatureVec_inl, quadFeatureVec_inr_inl,
    quadFeatureVec_inr_inr, PUnit.default_eq_unit, one_mul]
  ring

end QuadModel

/-! ### Snapshot matrices, least squares, and data augmentation -/

section SnapshotLS

/-- Snapshot matrix `\mathcal{D}_i \in \mathbb{R}^{N \times p}` whose `k`-th row is the feature
vector `feat k` evaluated at snapshot `k : Fin N`. -/
@[expose] def snapshotMatrix {N : ℕ} {p : Type*} (feat : Fin N → p → ℝ) : Matrix (Fin N) p ℝ :=
  Matrix.of fun k j ↦ feat k j

/-- Definitional entry of `snapshotMatrix`. -/
@[simp, grind =]
theorem snapshotMatrix_apply {N : ℕ} {p : Type*} (feat : Fin N → p → ℝ) (k : Fin N) (j : p) :
    snapshotMatrix feat k j = feat k j := rfl

/-- Target vector `\mathbf{d}_i \in \mathrm{EuclideanSpace}\;\mathbb{R}\;(\mathrm{Fin}\;N)`
storing next-step state values `nextVal k` for `k : Fin N`. -/
@[expose] noncomputable def targetVector {N : ℕ} (nextVal : Fin N → ℝ) :
    EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 nextVal

/-- Coordinate evaluation of `targetVector`. -/
@[simp, grind =]
theorem targetVector_apply {N : ℕ} (nextVal : Fin N → ℝ) (k : Fin N) :
    targetVector nextVal k = nextVal k := rfl

/-- Stacked data-augmented snapshot matrix `\mathcal{D}_\alpha \in \mathbb{R}^{(M \times N) \times
p}` formed by concatenating snapshot matrices `D s` across `s : Fin M`. -/
@[expose] def augmentedSnapshotMatrix {M N : ℕ} {p : Type*} (D : Fin M → Matrix (Fin N) p ℝ) :
    Matrix (Fin M × Fin N) p ℝ :=
  Matrix.of fun sk j ↦ D sk.1 sk.2 j

/-- Coordinate evaluation of `augmentedSnapshotMatrix`. -/
@[simp, grind =]
theorem augmentedSnapshotMatrix_apply {M N : ℕ} {p : Type*} (D : Fin M → Matrix (Fin N) p ℝ)
    (s : Fin M) (k : Fin N) (j : p) :
    augmentedSnapshotMatrix D (s, k) j = D s k j := rfl

/-- Stacked data-augmented target vector `\mathbf{d}_\alpha` across `s : Fin M`. -/
@[expose] noncomputable def augmentedTargetVector {M N : ℕ}
    (d : Fin M → EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin M × Fin N) :=
  WithLp.toLp 2 fun sk : Fin M × Fin N ↦ d sk.1 sk.2

/-- Coordinate evaluation of `augmentedTargetVector`. -/
@[simp, grind =]
theorem augmentedTargetVector_apply {M N : ℕ} (d : Fin M → EuclideanSpace ℝ (Fin N))
    (s : Fin M) (k : Fin N) :
    augmentedTargetVector d (s, k) = d s k := rfl

/-- The squared Euclidean residual of the data-augmented system decomposes additively across the
`M` stacked DOF blocks: `\|\mathcal{D}_\alpha \bm{\beta} - \mathbf{d}_\alpha\|_2^2 = \sum_s
\|\mathcal{D}_{\alpha_s} \bm{\beta} - \mathbf{d}_{\alpha_s}\|_2^2`. -/
theorem augmented_residual_norm_sq {M N : ℕ} {p : Type*} [Fintype p] [DecidableEq p]
    (D : Fin M → Matrix (Fin N) p ℝ) (d : Fin M → EuclideanSpace ℝ (Fin N))
    (β : EuclideanSpace ℝ p) :
    ‖(augmentedSnapshotMatrix D).toEuclideanLin β - augmentedTargetVector d‖ ^ 2 =
      ∑ s : Fin M, ‖(D s).toEuclideanLin β - d s‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

/-- Normal-equations characterization for the data-augmented least-squares problem. -/
theorem isLeastSquaresSol_augmented_iff_normal_eq {M N : ℕ} {p : Type*} [Fintype p]
    [DecidableEq p] (D : Fin M → Matrix (Fin N) p ℝ) (d : Fin M → EuclideanSpace ℝ (Fin N))
    (β : EuclideanSpace ℝ p) :
    (augmentedSnapshotMatrix D).IsLeastSquaresSol (augmentedTargetVector d) β ↔
      (∑ s : Fin M, (D s)ᵀ * D s).toEuclideanLin β =
        WithLp.toLp 2 (fun j : p ↦ ∑ s : Fin M, ((D s)ᵀ *ᵥ (d s).ofLp) j) := by
  rw [Matrix.isLeastSquaresSol_iff_normal_mulVec, ← (WithLp.ofLp_injective 2).eq_iff,
    funext_iff, funext_iff]
  refine forall_congr' fun j ↦ ?_
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec,
    dotProduct, Matrix.sum_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.conjTranspose_apply, star_trivial,
    augmentedSnapshotMatrix_apply, augmentedTargetVector_apply, Fintype.sum_prod_type]

end SnapshotLS

/-! ### `\ell_1`–`\ell_2` norm bounds, Gershgorin stability, and Tikhonov guarantees -/

section StabilityAndRegularization

/-- Lower `\ell_1`–`\ell_2` norm bound `\|\bm{\beta}\|_2 \le \|\bm{\beta}\|_1` on
`EuclideanSpace ℝ ι`. -/
theorem l2Norm_le_l1Norm {ι : Type*} [Fintype ι] (β : EuclideanSpace ℝ ι) :
    ‖β‖ ≤ ∑ j : ι, |β j| := by
  refine (sq_le_sq₀ (norm_nonneg β)
    (Finset.sum_nonneg fun j _ ↦ abs_nonneg (β j))).mp ?_
  rw [EuclideanSpace.norm_sq_eq]
  have hsq : ∀ j : ι, ‖β j‖ ^ 2 = |β j| ^ 2 := fun j ↦ by rw [Real.norm_eq_abs]
  simp_rw [hsq]
  exact Finset.sum_sq_le_sq_sum_of_nonneg fun j _ ↦ abs_nonneg (β j)

/-- Upper `\ell_1`–`\ell_2` norm bound `\|\bm{\beta}\|_1 \le \sqrt{|\iota|}\,\|\bm{\beta}\|_2`
on `EuclideanSpace ℝ ι` (Eq. `\eqref{L1_L2}`). -/
theorem l1Norm_le_sqrt_mul_l2Norm {ι : Type*} [Fintype ι] (β : EuclideanSpace ℝ ι) :
    ∑ j : ι, |β j| ≤ Real.sqrt (Fintype.card ι) * ‖β‖ := by
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset ι) (fun _ ↦ (1 : ℝ))
    (fun j ↦ |β j|)
  have h1 : (∑ _ : ι, (1 : ℝ) ^ 2) = Fintype.card ι := by simp
  have h2 : (∑ j : ι, |β j| ^ 2) = ‖β‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Real.norm_eq_abs]
  rw [h1, h2, Real.sqrt_sq (norm_nonneg β)] at hcs
  simpa only [one_mul] using hcs

/-- Induced `\ell_\infty`-norm contractivity `\|\mathbf{A}\|_\infty \le 1` is equivalent to the
row-wise `\ell_1` bound `\|\bm{\beta}_i\|_1 \le 1` for all rows `i` (Eq. `\eqref{GerSt}`). -/
theorem linftyOpNorm_le_one_iff_row_l1_le_one {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) :
    A.linftyOpNorm ≤ 1 ↔ ∀ i : ι, ∑ j : ι, |A i j| ≤ 1 := by
  rcases isEmpty_or_nonempty ι with _ | _
  · simp [Matrix.linftyOpNorm_def]
  · rw [Matrix.linftyOpNorm_eq_sup'_rowSum,
      Finset.sup'_le_iff Finset.univ_nonempty (fun i : ι ↦ ∑ j : ι, |A i j|)]
    exact ⟨fun h i ↦ h i (Finset.mem_univ i), fun h i _ ↦ h i⟩

/-- If every row of `A : Matrix ι ι ℝ` has `\ell_1` norm at most `1` (Eq. `\eqref{GerSt}`), then
`A` has induced `\ell_\infty` operator norm at most `1`. -/
theorem linftyOpNorm_le_one_of_row_l1_le_one {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ)
    (hrow : ∀ i : ι, ∑ j : ι, |A i j| ≤ 1) :
    A.linftyOpNorm ≤ 1 :=
  (linftyOpNorm_le_one_iff_row_l1_le_one A).mpr hrow

/-- Under the row-wise `\ell_1` bound `\|\bm{\beta}_i\|_1 \le 1`, every power `A ^ k` has induced
`\ell_\infty` operator norm at most `1` (discrete-time maximum-norm stability). -/
theorem pow_linftyOpNorm_le_one {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    (hrow : ∀ i : ι, ∑ j : ι, |A i j| ≤ 1) (k : ℕ) :
    (A ^ k).linftyOpNorm ≤ 1 := by
  rcases eq_or_ne k 0 with rfl | hk
  · rw [pow_zero]
    refine linftyOpNorm_le_one_of_row_l1_le_one 1 fun i ↦ ?_
    simp [Matrix.one_apply, apply_ite abs]
  · let _ : NormedRing (Matrix ι ι ℝ) := Matrix.linftyOpNormedRing
    have hA : ‖A‖ ≤ 1 := by
      rw [← Matrix.linftyOpNorm_eq_norm]
      exact linftyOpNorm_le_one_of_row_l1_le_one A hrow
    rw [Matrix.linftyOpNorm_eq_norm]
    exact (norm_pow_le' A (Nat.pos_of_ne_zero hk)).trans (pow_le_one₀ (norm_nonneg A) hA)

/-- **Sufficient Gershgorin stability theorem (Eqs. `\eqref{eigs_discrete}`, `\eqref{GerSt}`)**:
if every row of `A : Matrix ι ι ℝ` satisfies `\sum_j |A i j| \le 1`, then every complex eigenvalue
`μ : ℂ` of `A` lies in the closed unit disk `‖μ‖ \le 1`. -/
theorem eigenvalue_norm_le_one_of_row_l1_le_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (hrow : ∀ i : ι, ∑ j : ι, |A i j| ≤ 1) {μ : ℂ}
    (hμ : Module.End.HasEigenvalue (Matrix.toLin' (A.map Complex.ofReal)) μ) :
    ‖μ‖ ≤ 1 := by
  obtain ⟨i, hi⟩ := Matrix.exists_mem_gershgorinDisc_of_hasEigenvalue hμ
  rw [Matrix.mem_gershgorinDisc_iff, Matrix.map_apply] at hi
  have hdiag : ‖μ‖ ≤ ‖μ - (A i i : ℂ)‖ + |(A i i : ℝ)| := by
    calc ‖μ‖ = ‖(μ - (A i i : ℂ)) + (A i i : ℂ)‖ := by ring_nf
      _ ≤ ‖μ - (A i i : ℂ)‖ + ‖(A i i : ℂ)‖ := norm_add_le _ _
      _ = ‖μ - (A i i : ℂ)‖ + |(A i i : ℝ)| := by rw [Complex.norm_real, Real.norm_eq_abs]
  have hoff : (A.map Complex.ofReal).offDiagRowSum i = A.offDiagRowSum i := by
    simp only [Matrix.offDiagRowSum_def, Matrix.map_apply, Complex.norm_real, Real.norm_eq_abs]
  have hsum : |(A i i : ℝ)| + A.offDiagRowSum i = ∑ j : ι, |A i j| := by
    rw [Matrix.offDiagRowSum_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    simp [Real.norm_eq_abs]
  have hrow_i := hrow i
  linarith

/-- **Unique global minimizer of the `l_2`-regularized LS problem (Eq. `\eqref{LS_reg}`)**:
for `0 < η`, `\bm{\beta}_i(\eta) = (\mathcal{D}_i^\top \mathcal{D}_i + \eta I)^{-1}
\mathcal{D}_i^\top \mathbf{d}_i` is the unique global minimizer of
`\|\mathcal{D}_i \bm{\beta}_i - \mathbf{d}_i\|_2^2 + \eta \|\bm{\beta}_i\|_2^2`. -/
theorem tikhonov_unique_minimizer {N d : ℕ} (D : Matrix (Fin N) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin N)) {η : ℝ} (hη : 0 < η) :
    let β := (D.tikhonovMatrix η).toEuclideanLin b
    (∀ y : EuclideanSpace ℝ (Fin d), D.tikhonovObjective b η β ≤ D.tikhonovObjective b η y) ∧
      ∀ y : EuclideanSpace ℝ (Fin d),
        D.tikhonovObjective b η y = D.tikhonovObjective b η β → y = β := by
  intro β
  refine ⟨fun y ↦ (Matrix.isLeast_tikhonovObjective D b hη).2 ⟨y, rfl⟩, fun y hy ↦ ?_⟩
  exact (Matrix.tikhonovObjective_eq_iff D b hη y).mp hy

open scoped Matrix.Norms.L2Operator in
/-- **Tikhonov regularization stability guarantee (Eqs. `\eqref{LS_reg}`, `\eqref{GerSt}`,
`\eqref{L1_L2}`)**: for `0 < η`, the Tikhonov regularized solution
`\bm{\beta}_i(\eta) = (\mathcal{D}_i^\top \mathcal{D}_i + \eta I)^{-1} \mathcal{D}_i^\top
\mathbf{d}_i` satisfies
`\|\bm{\beta}_i(\eta)\|_1 \le \sqrt{d}\,\|\mathbf{d}_i\|_2 / (2\sqrt{\eta})`,
so choosing `\eta \ge d \|\mathbf{d}_i\|_2^2 / 4` guarantees the sufficient Gershgorin
stability condition `\|\bm{\beta}_i(\eta)\|_1 \le 1`. -/
theorem tikhonov_row_l1_le_one {N d : ℕ} (D : Matrix (Fin N) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin N)) {η : ℝ} (hη : 0 < η)
    (hreg : (d : ℝ) * ‖b‖ ^ 2 ≤ 4 * η) :
    let β := (D.tikhonovMatrix η).toEuclideanLin b
    ∑ j : Fin d, |β j| ≤ 1 := by
  intro β
  have hl1 : ∑ j : Fin d, |β j| ≤ Real.sqrt d * ‖β‖ := by
    simpa [Fintype.card_fin] using l1Norm_le_sqrt_mul_l2Norm β
  have hop : ‖D.tikhonovMatrix η‖ ≤ 1 / (2 * Real.sqrt η) :=
    Matrix.l2_opNorm_tikhonovMatrix_le D hη
  have hβ_norm : ‖β‖ ≤ (1 / (2 * Real.sqrt η)) * ‖b‖ := by
    dsimp [β]
    calc ‖(D.tikhonovMatrix η).toEuclideanLin b‖
        = ‖((Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap)
            (D.tikhonovMatrix η)) b‖ := rfl
      _ ≤ ‖(Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap)
            (D.tikhonovMatrix η)‖ * ‖b‖ := ContinuousLinearMap.le_opNorm _ _
      _ = ‖D.tikhonovMatrix η‖ * ‖b‖ := by rw [← Matrix.l2_opNorm_def]
      _ ≤ (1 / (2 * Real.sqrt η)) * ‖b‖ := mul_le_mul_of_nonneg_right hop (norm_nonneg b)
  have hprod : Real.sqrt d * ((1 / (2 * Real.sqrt η)) * ‖b‖) ≤ 1 := by
    have hsqrt_pos : 0 < 2 * Real.sqrt η := mul_pos two_pos (Real.sqrt_pos.mpr hη)
    have hrew : Real.sqrt d * ((1 / (2 * Real.sqrt η)) * ‖b‖) =
        (Real.sqrt d * ‖b‖) / (2 * Real.sqrt η) := by ring
    rw [hrew, div_le_one hsqrt_pos]
    refine (sq_le_sq₀ (mul_nonneg (Real.sqrt_nonneg d) (norm_nonneg b)) hsqrt_pos.le).mp ?_
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d), mul_pow, Real.sq_sqrt hη.le]
    linarith
  exact hl1.trans ((mul_le_mul_of_nonneg_left hβ_norm (Real.sqrt_nonneg d)).trans hprod)

end StabilityAndRegularization

end Papers.arxiv_2505_01244
