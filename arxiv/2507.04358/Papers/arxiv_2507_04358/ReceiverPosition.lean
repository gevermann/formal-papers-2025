module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Y. Alfakih, "A note on Global
   Positioning System (GPS) and Euclidean distance matrices", arXiv:2507.04358 (v1),
   https://arxiv.org/abs/2507.04358. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_04358.FourSatellites

import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Receiver Position Recovery and End-to-End Benchmarks

This module formalizes the closed-form recovery of the GPS receiver position `q` from the optimal
squared-distance vector `y*`, the column-space and Gale-matrix solvability characterizations, the
norm-consistency identities, and concrete three-dimensional four- and five-satellite benchmarks for
A. Y. Alfakih, *"A Note on Global Positioning System (GPS) and Euclidean Distance Matrices"*
(`arXiv:2507.04358v1`), under standard Lean axioms.

Once an optimal self-consistent vector `y*` of the Euclidean distance matrix (EDM) projection
problem is obtained, adjoining `q` to the satellite configuration `p` yields an `(n + 1) × (n + 1)`
Gram matrix and bordered EDM whose off-diagonal block produces the linear-quadratic system
`2 P q = ‖q‖² e + b - y*`. Left-multiplying by `Pᵀ` and `eᵀ` under an origin-centered affinely
spanning satellite configuration recovers `q = (1 / 2) (Pᵀ P)⁻¹ Pᵀ (b - y*)` (`receiverPos`) and
`‖q‖² = (1 / n) eᵀ (y* - b)`, whose mutual consistency follows from `κ_n(y*) = 0` and the
Moore–Penrose identity `B† = P (Pᵀ P)⁻² Pᵀ`.

## Main declarations

- `configMatrix_finCases_zero`, `configMatrix_finCases_succ`, `configMatrix_mulVec_apply`,
  `gramMatrix_finCases_zero_zero`, `gramMatrix_finCases_zero_succ`,
  `gramMatrix_finCases_succ_zero`, `gramMatrix_finCases_succ_succ`, `gramMatrix_finCases`,
  `diag_gramMatrix_finCases`: block structure of the augmented `(n + 1) × (n + 1)` configuration
  and Gram matrices for `Fin.cases q p`.
- `augmentedEDM_eq_distMatrix_finCases_iff`,
  `distMatrix_finCases_eq_vecMulVec_sub_two_gramMatrix`,
  `augmentedEDM_eq_vecMulVec_sub_two_gramMatrix_finCases_iff`: exact characterization and rank-one
  outer-product expansion of the bordered `(n + 1) × (n + 1)` EDM.
- `eqq_iff_forall_norm_sub_sq`, `augmentedEDM_eq_distMatrix_finCases_iff_eqq`: equivalence between
  the receiver equation `2 P q = ‖q‖² e + b - y*` and exact geometric squared distances
  `y*_i = ‖p_i - q‖²`.
- `colSpaceWithOnes`, `mem_colSpaceWithOnes_iff`,
  `kappa_of_sub_diag_eq_configMatrix_mulVec_add_smul`,
  `exists_eqq_iff_mem_colSpaceWithOnes_and_kappa`,
  `exists_eqq_iff_mem_colSpaceWithOnes_of_kappa_eq_zero`,
  `colSpaceWithOnes_eq_top_of_card_eq`, `colSpaceWithOnes_four_eq_top`,
  `mem_colSpaceWithOnes_iff_gale`, `diag_sub_mem_colSpaceWithOnes_of_isSelfConsistent`,
  `gale_transpose_mulVec_diag_sub_eq_zero_of_isSelfConsistent`,
  `kappa_eq_zero_of_isSelfConsistent`, `isSelfConsistent_iff_mem_colSpaceWithOnes_and_kappa`:
  augmented column space `col([P  e])`, solvability condition `(*)`, triviality for `n = r + 1`,
  and Gale-matrix duality.
- `receiverPos_eq_of_eqq`, `norm_sq_eq_of_eqq`, `norm_sq_receiverPos_eq_pinv_quad`,
  `norm_sq_receiverPos_eq_of_kappa_eq_zero`,
  `forall_norm_sub_receiverPos_sq_eq_of_isSelfConsistent`,
  `augmentedEDM_eq_distMatrix_finCases_receiverPos_of_isSelfConsistent`,
  `isOptimalNLP_receiverPos_of_isOptimalGPS`,
  `nlpObjective_receiverPos_lt_of_unique_isOptimalGPS`,
  `eq_receiverPos_of_isOptimalNLP_of_unique_isOptimalGPS`,
  `isOptimalNLP_receiverPos_optimalY4_of_secularG4_eq_zero`: closed-form recovery of `q`, norm
  consistency via `B.pinv` and `κ_n(y*) = 0`, exact distance reconstruction, and global optimality
  (with strict uniqueness) for the unconstrained nonlinear least-squares problem.
- `benchmarkP4`, `benchmarkQ4`, `benchmarkD4`, `benchmarkDm4Bias`, `benchmarkDm4`, `benchmarkS4`,
  `benchmarkMu4`, `const_bias_benchmarkDm4Bias`, `optimalY4_benchmarkDm4_eq_benchmarkD4`,
  `receiverPos_benchmarkD4_eq_benchmarkQ4`, `isOptimalGPS_benchmarkDm4_benchmarkD4`,
  `isOptimalNLP_benchmarkDm4_benchmarkQ4`: concrete 3D tetrahedral four-satellite benchmark
  verifying clock-bias recovery, secular QCQP range denoising, exact receiver recovery, and strict
  global optimality.
- `benchmarkP5`, `benchmarkZ5`, `benchmarkQ5`, `benchmarkY5`, `benchmarkDm5`,
  `isGaleMatrix_benchmarkZ5`, `receiverPos_benchmarkY5_eq_benchmarkQ5`,
  `isOptimalGPS_benchmarkDm5_benchmarkY5`, `isOptimalNLP_benchmarkDm5_benchmarkQ5`: concrete 3D
  square-pyramid five-satellite benchmark verifying Gale-space projection, exact receiver recovery,
  and strict global optimality.

## Source correspondence

Corresponds to Section 5 (`Determining the Position of the Receiver q`, lines 728–779) of
`gps.tex` (`arXiv:2507.04358v1`), together with end-to-end 3D
benchmarks for Sections 3.1, 4, and 5:
- Lines 731–747 (`\label{DB}`): `gramMatrix_finCases`, `diag_gramMatrix_finCases`,
  `augmentedEDM_eq_distMatrix_finCases_iff`, `distMatrix_finCases_eq_vecMulVec_sub_two_gramMatrix`,
  `augmentedEDM_eq_vecMulVec_sub_two_gramMatrix_finCases_iff`.
- Lines 748–751 (`\label{eqq}`): `eqq_iff_forall_norm_sub_sq`,
  `augmentedEDM_eq_distMatrix_finCases_iff_eqq`.
- Lines 752–761 (condition `(*)`, `\label{defZ}`, `\label{prob3n}`): `colSpaceWithOnes`,
  `mem_colSpaceWithOnes_iff`, `exists_eqq_iff_mem_colSpaceWithOnes_and_kappa`,
  `exists_eqq_iff_mem_colSpaceWithOnes_of_kappa_eq_zero`, `colSpaceWithOnes_eq_top_of_card_eq`,
  `mem_colSpaceWithOnes_iff_gale`, `diag_sub_mem_colSpaceWithOnes_of_isSelfConsistent`,
  `gale_transpose_mulVec_diag_sub_eq_zero_of_isSelfConsistent`.
- Lines 763–778 (`\label{feq1}`, `\label{feq2}`): `receiverPos_eq_of_eqq`, `norm_sq_eq_of_eqq`,
  `norm_sq_receiverPos_eq_pinv_quad`, `norm_sq_receiverPos_eq_of_kappa_eq_zero`,
  `forall_norm_sub_receiverPos_sq_eq_of_isSelfConsistent`,
  `isOptimalNLP_receiverPos_of_isOptimalGPS`.
-/

public section

open scoped Matrix RealInnerProductSpace

namespace Papers.arxiv_2507_04358

private lemma norm_sq_eq_dotProduct_ofLp {m : ℕ} (x : EuclideanSpace ℝ (Fin m)) :
    ‖x‖ ^ 2 = dotProduct x.ofLp x.ofLp := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
  simp [dotProduct, sq]

private lemma inv_eq_of_mul_eq_one {m : ℕ} {A B : Matrix (Fin m) (Fin m) ℝ}
    (hAB : A * B = 1) : A⁻¹ = B := by
  have hunit : IsUnit A := isUnit_iff_exists_inv.mpr ⟨B, hAB⟩
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hunit
  calc A⁻¹ = A⁻¹ * (A * B) := by rw [hAB, Matrix.mul_one]
    _ = (A⁻¹ * A) * B := by rw [Matrix.mul_assoc]
    _ = B := by rw [Matrix.nonsing_inv_mul A hdet, Matrix.one_mul]

/-! ### Augmented `(n + 1) × (n + 1)` configuration, Gram matrix, and bordered EDM -/

/-- Row `0` of `configMatrix (Fin.cases q p)` consists of the coordinates of the receiver `q`. -/
theorem configMatrix_finCases_zero {n r : ℕ}
    (p : Fin n → EuclideanSpace ℝ (Fin r)) (q : EuclideanSpace ℝ (Fin r)) (j : Fin r) :
    configMatrix (Fin.cases q p) 0 j = q.ofLp j := by
  simp [configMatrix_apply]

/-- Row `i.succ` of `configMatrix (Fin.cases q p)` agrees with row `i` of `configMatrix p`. -/
theorem configMatrix_finCases_succ {n r : ℕ}
    (p : Fin n → EuclideanSpace ℝ (Fin r)) (q : EuclideanSpace ℝ (Fin r))
    (i : Fin n) (j : Fin r) :
    configMatrix (Fin.cases q p) i.succ j = configMatrix p i j := by
  simp [configMatrix_apply]

/-- Coordinate `i` of `configMatrix p *ᵥ q.ofLp` equals the inner product `⟪p i, q⟫`. -/
@[simp, grind =] theorem configMatrix_mulVec_apply {n r : ℕ}
    (p : Fin n → EuclideanSpace ℝ (Fin r)) (q : EuclideanSpace ℝ (Fin r)) (i : Fin n) :
    (configMatrix p *ᵥ q.ofLp) i = ⟪p i, q⟫ := by
  simp [Matrix.mulVec, dotProduct, PiLp.inner_apply, mul_comm]

/-- Top-left `(0, 0)` entry of `gramMatrix (Fin.cases q p)` equals `‖q‖ ^ 2`. -/
theorem gramMatrix_finCases_zero_zero {n r : ℕ}
    (p : Fin n → EuclideanSpace ℝ (Fin r)) (q : EuclideanSpace ℝ (Fin r)) :
    gramMatrix (Fin.cases q p) 0 0 = ‖q‖ ^ 2 := by
  simp [gramMatrix_apply]

/-- Entry `(0, j.succ)` of `gramMatrix (Fin.cases q p)` equals `⟪q, p j⟫`. -/
theorem gramMatrix_finCases_zero_succ {n r : ℕ}
    (p : Fin n → EuclideanSpace ℝ (Fin r)) (q : EuclideanSpace ℝ (Fin r)) (j : Fin n) :
    gramMatrix (Fin.cases q p) 0 j.succ = ⟪q, p j⟫ := by
  simp [gramMatrix_apply]

/-- Entry `(i.succ, 0)` of `gramMatrix (Fin.cases q p)` equals `⟪p i, q⟫`. -/
theorem gramMatrix_finCases_succ_zero {n r : ℕ}
    (p : Fin n → EuclideanSpace ℝ (Fin r)) (q : EuclideanSpace ℝ (Fin r)) (i : Fin n) :
    gramMatrix (Fin.cases q p) i.succ 0 = ⟪p i, q⟫ := by
  simp [gramMatrix_apply]

/-- Entry `(i.succ, j.succ)` of `gramMatrix (Fin.cases q p)` equals `gramMatrix p i j`. -/
theorem gramMatrix_finCases_succ_succ {n r : ℕ}
    (p : Fin n → EuclideanSpace ℝ (Fin r)) (q : EuclideanSpace ℝ (Fin r)) (i j : Fin n) :
    gramMatrix (Fin.cases q p) i.succ j.succ = gramMatrix p i j := by
  simp [gramMatrix_apply]

/-- Full `(1 + n) × (1 + n)` block decomposition of the augmented Gram matrix
`gramMatrix (Fin.cases q p)` with top-left entry `‖q‖ ^ 2`, border inner products `⟪q, p j⟫` and
`⟪p i, q⟫`, and trailing block `gramMatrix p`. -/
theorem gramMatrix_finCases {n r : ℕ} (p : Fin n → EuclideanSpace ℝ (Fin r))
    (q : EuclideanSpace ℝ (Fin r)) :
    gramMatrix (Fin.cases q p) =
      Matrix.of fun i j ↦
        Fin.cases (Fin.cases (‖q‖ ^ 2) (fun j' ↦ ⟪q, p j'⟫) j)
          (fun i' ↦ Fin.cases ⟪p i', q⟫ (fun j' ↦ gramMatrix p i' j') j) i := by
  ext i j
  refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j <;> simp

/-- Diagonal vector of the augmented Gram matrix `gramMatrix (Fin.cases q p)`: entry `0` is
`‖q‖ ^ 2` and entry `i.succ` is `Matrix.diag (gramMatrix p) i`. -/
theorem diag_gramMatrix_finCases {n r : ℕ} (p : Fin n → EuclideanSpace ℝ (Fin r))
    (q : EuclideanSpace ℝ (Fin r)) :
    Matrix.diag (gramMatrix (Fin.cases q p)) =
      Fin.cases (‖q‖ ^ 2) (Matrix.diag (gramMatrix p)) := by
  ext i
  refine Fin.cases ?_ (fun i' ↦ ?_) i <;> simp

/-- The bordered matrix `augmentedEDM (distMatrix p) y` coincides with the augmented distance
matrix `distMatrix (Fin.cases q p)` if and only if `y i = ‖p i - q‖ ^ 2` for every satellite `i`. -/
theorem augmentedEDM_eq_distMatrix_finCases_iff {n r : ℕ}
    (p : Fin n → EuclideanSpace ℝ (Fin r)) (q : EuclideanSpace ℝ (Fin r))
    (y : EuclideanSpace ℝ (Fin n)) :
    augmentedEDM (distMatrix p) y = distMatrix (Fin.cases q p) ↔
      ∀ i : Fin n, y.ofLp i = ‖p i - q‖ ^ 2 := by
  refine ⟨fun h i ↦ ?_, fun h ↦ ?_⟩
  · simpa using congr_fun (congr_fun h i.succ) 0
  · ext i j
    refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
    · simp
    · simp [h j', norm_sub_rev]
    · simp [h i']
    · simp

/-- Outer-product Gram expansion of `distMatrix (Fin.cases q p)` in terms of `onesVec (n + 1)`,
`Fin.cases (‖q‖ ^ 2) (Matrix.diag (gramMatrix p))`, and `gramMatrix (Fin.cases q p)`. -/
theorem distMatrix_finCases_eq_vecMulVec_sub_two_gramMatrix {n r : ℕ}
    (p : Fin n → EuclideanSpace ℝ (Fin r)) (q : EuclideanSpace ℝ (Fin r)) :
    distMatrix (Fin.cases q p) =
      Matrix.vecMulVec (onesVec (n + 1)) (Fin.cases (‖q‖ ^ 2) (Matrix.diag (gramMatrix p))) +
        Matrix.vecMulVec (Fin.cases (‖q‖ ^ 2) (Matrix.diag (gramMatrix p))) (onesVec (n + 1)) -
        (2 : ℝ) • gramMatrix (Fin.cases q p) := by
  rw [distMatrix_eq_vecMulVec_sub_two_gramMatrix (Fin.cases q p), diag_gramMatrix_finCases,
    add_comm (Matrix.vecMulVec _ (onesVec (n + 1)))]

/-- Outer-product Gram characterization of `augmentedEDM (distMatrix p) y`: the bordered matrix
equals `[1 ; e] [‖q‖²  bᵀ] + [‖q‖² ; b] [1  eᵀ] - 2 gramMatrix (Fin.cases q p)` if and only if
`y i = ‖p i - q‖ ^ 2` for all `i`. -/
theorem augmentedEDM_eq_vecMulVec_sub_two_gramMatrix_finCases_iff {n r : ℕ}
    (p : Fin n → EuclideanSpace ℝ (Fin r)) (q : EuclideanSpace ℝ (Fin r))
    (y : EuclideanSpace ℝ (Fin n)) :
    augmentedEDM (distMatrix p) y =
      Matrix.vecMulVec (onesVec (n + 1)) (Fin.cases (‖q‖ ^ 2) (Matrix.diag (gramMatrix p))) +
        Matrix.vecMulVec (Fin.cases (‖q‖ ^ 2) (Matrix.diag (gramMatrix p))) (onesVec (n + 1)) -
        (2 : ℝ) • gramMatrix (Fin.cases q p) ↔
      ∀ i : Fin n, y.ofLp i = ‖p i - q‖ ^ 2 := by
  rw [← distMatrix_finCases_eq_vecMulVec_sub_two_gramMatrix,
    augmentedEDM_eq_distMatrix_finCases_iff]

/-! ### Fundamental receiver equation `2 P q = ‖q‖² e + b - y*` -/

/-- **Fundamental receiver equation characterization.** For any satellite configuration `p`,
receiver candidate `q`, and vector `yStar`, the vector equation
`2 • (configMatrix p *ᵥ q.ofLp) = ‖q‖ ^ 2 • onesVec n + Matrix.diag (gramMatrix p) - yStar.ofLp`
holds if and only if `yStar i = ‖p i - q‖ ^ 2` for every `i : Fin n`. -/
theorem eqq_iff_forall_norm_sub_sq {n r : ℕ}
    (p : Fin n → EuclideanSpace ℝ (Fin r)) (q : EuclideanSpace ℝ (Fin r))
    (yStar : EuclideanSpace ℝ (Fin n)) :
    (2 : ℝ) • (configMatrix p *ᵥ q.ofLp) =
        ‖q‖ ^ 2 • onesVec n + Matrix.diag (gramMatrix p) - yStar.ofLp ↔
      ∀ i : Fin n, yStar.ofLp i = ‖p i - q‖ ^ 2 := by
  rw [funext_iff]
  refine forall_congr' fun i ↦ ?_
  simp only [Pi.smul_apply, smul_eq_mul, configMatrix_mulVec_apply, Pi.sub_apply, Pi.add_apply,
    onesVec_apply, mul_one, diag_gramMatrix_apply, norm_sub_sq_real]
  constructor <;> intro h <;> linarith

/-- Equivalence between the bordered EDM identity `augmentedEDM (distMatrix p) yStar =
distMatrix (Fin.cases q p)` and the receiver equation `2 P q = ‖q‖² e + b - y*`. -/
theorem augmentedEDM_eq_distMatrix_finCases_iff_eqq {n r : ℕ}
    (p : Fin n → EuclideanSpace ℝ (Fin r)) (q : EuclideanSpace ℝ (Fin r))
    (yStar : EuclideanSpace ℝ (Fin n)) :
    augmentedEDM (distMatrix p) yStar = distMatrix (Fin.cases q p) ↔
      (2 : ℝ) • (configMatrix p *ᵥ q.ofLp) =
        ‖q‖ ^ 2 • onesVec n + Matrix.diag (gramMatrix p) - yStar.ofLp := by
  rw [augmentedEDM_eq_distMatrix_finCases_iff, eqq_iff_forall_norm_sub_sq]

/-! ### Augmented column space `col([P  e])`, solvability condition `(*)`, and Gale duality -/

/-- Column space of the augmented `n × (r + 1)` matrix `[P  e]` obtained by adjoining the all-ones
column `onesVec n` to `P : Matrix (Fin n) (Fin r) ℝ`. -/
def colSpaceWithOnes {n r : ℕ} (P : Matrix (Fin n) (Fin r) ℝ) : Submodule ℝ (Fin n → ℝ) :=
  LinearMap.range (Matrix.fromCols P (Matrix.replicateCol (Fin 1) (onesVec n))).mulVecLin

/-- Definitional unfolding of `colSpaceWithOnes`. -/
theorem colSpaceWithOnes_def {n r : ℕ} (P : Matrix (Fin n) (Fin r) ℝ) :
    colSpaceWithOnes P =
      LinearMap.range (Matrix.fromCols P (Matrix.replicateCol (Fin 1) (onesVec n))).mulVecLin := by
  rfl

/-- Membership in `colSpaceWithOnes P`: a vector `v : Fin n → ℝ` lies in `colSpaceWithOnes P` if
and only if `v = P *ᵥ x + s • onesVec n` for some `x : Fin r → ℝ` and `s : ℝ`. -/
@[simp, grind =] theorem mem_colSpaceWithOnes_iff {n r : ℕ}
    {P : Matrix (Fin n) (Fin r) ℝ} {v : Fin n → ℝ} :
    v ∈ colSpaceWithOnes P ↔ ∃ (x : Fin r → ℝ) (s : ℝ), v = P *ᵥ x + s • onesVec n := by
  rw [colSpaceWithOnes_def, LinearMap.mem_range]
  constructor
  · rintro ⟨w, rfl⟩
    refine ⟨fun j ↦ w (Sum.inl j), w (Sum.inr 0), ?_⟩
    ext i
    simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, mul_comm]
  · rintro ⟨x, s, rfl⟩
    refine ⟨Sum.elim x (fun _ ↦ s), ?_⟩
    ext i
    simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, mul_comm]

/-- Evaluation of `kappa n (gramMatrix p) y` on any vector decomposed as
`y - b = configMatrix p *ᵥ x + s • onesVec n` under `IsCenteredSpanningConfig p`:
`kappa n (gramMatrix p) y = 4 * s - dotProduct x x`. -/
theorem kappa_of_sub_diag_eq_configMatrix_mulVec_add_smul {n r : ℕ}
    {p : Fin n → EuclideanSpace ℝ (Fin r)} (hp : IsCenteredSpanningConfig p)
    {y : EuclideanSpace ℝ (Fin n)} {x : Fin r → ℝ} {s : ℝ}
    (hy : y.ofLp - Matrix.diag (gramMatrix p) = configMatrix p *ᵥ x + s • onesVec n) :
    kappa n (gramMatrix p) y = 4 * s - dotProduct x x := by
  let P := configMatrix p
  let B := gramMatrix p
  have hn0 : (n : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (by have := card_pos_of_isCenteredSpanningConfig hp; omega)
  have hPTe : Pᵀ *ᵥ onesVec n = 0 := (isCenteredSpanningConfig_iff.mp hp).2
  have hdet : IsUnit (Pᵀ * P).det :=
    (Matrix.isUnit_iff_isUnit_det (Pᵀ * P)).mp (isUnit_transpose_mul_configMatrix hp)
  have hePx : dotProduct (onesVec n) (P *ᵥ x) = 0 := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hPTe, zero_dotProduct]
  have hlin : (4 / (n : ℝ)) * dotProduct (onesVec n) (P *ᵥ x + s • onesVec n) = 4 * s := by
    rw [dotProduct_add, hePx, zero_add, dotProduct_smul, dotProduct_onesVec_self, smul_eq_mul]
    field_simp [hn0]
  have hBpinv_Px : B.pinv *ᵥ (P *ᵥ x) = P *ᵥ ((Pᵀ * P)⁻¹ *ᵥ x) := by
    dsimp [B, P]
    rw [pinv_gramMatrix_eq_configMatrix hp, sq]
    calc (configMatrix p * (((configMatrix p)ᵀ * configMatrix p)⁻¹ *
            ((configMatrix p)ᵀ * configMatrix p)⁻¹) * (configMatrix p)ᵀ) *ᵥ (configMatrix p *ᵥ x)
        = (configMatrix p * ((configMatrix p)ᵀ * configMatrix p)⁻¹) *ᵥ
            ((((configMatrix p)ᵀ * configMatrix p)⁻¹ * ((configMatrix p)ᵀ * configMatrix p)) *ᵥ
              x) := by
              simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = configMatrix p *ᵥ (((configMatrix p)ᵀ * configMatrix p)⁻¹ *ᵥ x) := by
              rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec, ← Matrix.mulVec_mulVec]
  have hBpinv_u : B.pinv *ᵥ (P *ᵥ x + s • onesVec n) = P *ᵥ ((Pᵀ * P)⁻¹ *ᵥ x) := by
    rw [Matrix.mulVec_add, hBpinv_Px, Matrix.mulVec_smul,
      pinv_gramMatrix_mulVec_onesVec hp, smul_zero, add_zero]
  have heP : dotProduct (onesVec n) (P *ᵥ ((Pᵀ * P)⁻¹ *ᵥ x)) = 0 := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hPTe, zero_dotProduct]
  have hxP : dotProduct (P *ᵥ x) (P *ᵥ ((Pᵀ * P)⁻¹ *ᵥ x)) = dotProduct x x := by
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    calc dotProduct (Pᵀ *ᵥ (P *ᵥ ((Pᵀ * P)⁻¹ *ᵥ x))) x
        = dotProduct (((Pᵀ * P) * (Pᵀ * P)⁻¹) *ᵥ x) x := by
            simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = dotProduct x x := by rw [Matrix.mul_nonsing_inv (Pᵀ * P) hdet, Matrix.one_mulVec]
  have hquad :
      dotProduct (P *ᵥ x + s • onesVec n) (B.pinv *ᵥ (P *ᵥ x + s • onesVec n)) =
        dotProduct x x := by
    rw [hBpinv_u, add_dotProduct, smul_dotProduct, heP, smul_zero, add_zero, hxP]
  rw [kappa_def, hy]
  change (4 / (n : ℝ)) * dotProduct (onesVec n) (P *ᵥ x + s • onesVec n) -
    dotProduct (P *ᵥ x + s • onesVec n) (B.pinv *ᵥ (P *ᵥ x + s • onesVec n)) =
    4 * s - dotProduct x x
  rw [hlin, hquad]

/-- **Unconditional solvability characterization of `2 P q = ‖q‖² e + b - y*`.** For an
origin-centered affinely spanning satellite configuration `p`, there exists a receiver position
`q` solving `2 P q = ‖q‖² e + b - y*` if and only if `b - y* ∈ colSpaceWithOnes P` and
`kappa n (gramMatrix p) yStar = 0`. -/
theorem exists_eqq_iff_mem_colSpaceWithOnes_and_kappa {n r : ℕ}
    {p : Fin n → EuclideanSpace ℝ (Fin r)} (hp : IsCenteredSpanningConfig p)
    (yStar : EuclideanSpace ℝ (Fin n)) :
    (∃ q : EuclideanSpace ℝ (Fin r),
        (2 : ℝ) • (configMatrix p *ᵥ q.ofLp) =
          ‖q‖ ^ 2 • onesVec n + Matrix.diag (gramMatrix p) - yStar.ofLp) ↔
      Matrix.diag (gramMatrix p) - yStar.ofLp ∈ colSpaceWithOnes (configMatrix p) ∧
        kappa n (gramMatrix p) yStar = 0 := by
  let P := configMatrix p
  let B := gramMatrix p
  constructor
  · rintro ⟨q, hq⟩
    have hbm : Matrix.diag B - yStar.ofLp = P *ᵥ ((2 : ℝ) • q.ofLp) + (- ‖q‖ ^ 2) • onesVec n := by
      ext i
      have hi := congr_fun hq i
      simp only [P, B, Matrix.mulVec_smul, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, neg_mul] at hi ⊢
      linarith
    have hyb : yStar.ofLp - Matrix.diag B = P *ᵥ (- ((2 : ℝ) • q.ofLp)) + ‖q‖ ^ 2 • onesVec n := by
      ext i
      have hi := congr_fun hbm i
      simp only [Matrix.mulVec_neg, Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Pi.smul_apply,
        smul_eq_mul, neg_mul] at hi ⊢
      linarith
    refine ⟨mem_colSpaceWithOnes_iff.mpr ⟨(2 : ℝ) • q.ofLp, - ‖q‖ ^ 2, hbm⟩, ?_⟩
    rw [kappa_of_sub_diag_eq_configMatrix_mulVec_add_smul hp hyb, neg_dotProduct, dotProduct_neg,
      neg_neg, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      ← norm_sq_eq_dotProduct_ofLp]
    ring
  · rintro ⟨hmem, hκ⟩
    obtain ⟨x, s, hbm⟩ := mem_colSpaceWithOnes_iff.mp hmem
    have hyb : yStar.ofLp - Matrix.diag B = P *ᵥ (- x) + (- s) • onesVec n := by
      ext i
      have hi := congr_fun hbm i
      simp only [P, B, Matrix.mulVec_neg, Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Pi.smul_apply,
        smul_eq_mul, neg_mul] at hi ⊢
      linarith
    have hκ_eq := kappa_of_sub_diag_eq_configMatrix_mulVec_add_smul hp hyb
    rw [hκ, neg_dotProduct, dotProduct_neg, neg_neg] at hκ_eq
    let q : EuclideanSpace ℝ (Fin r) := WithLp.toLp 2 ((1 / 2 : ℝ) • x)
    have hq_norm : ‖q‖ ^ 2 = (1 / 4 : ℝ) * dotProduct x x := by
      rw [norm_sq_eq_dotProduct_ofLp]
      simp only [q, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      ring
    have hs_eq : s = - ‖q‖ ^ 2 := by linarith
    refine ⟨q, ?_⟩
    have h2q : (2 : ℝ) • (P *ᵥ q.ofLp) = P *ᵥ x := by
      simp [q, Matrix.mulVec_smul, smul_smul]
    ext i
    have hi := congr_fun hbm i
    have h2qi := congr_fun h2q i
    simp only [P, hs_eq, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      neg_mul] at hi h2qi ⊢
    linarith

/-- **Column-space solvability condition `(*)` under `κ_n(y*) = 0`.** For an origin-centered
affinely spanning configuration `p` and any `yStar` satisfying `kappa n (gramMatrix p) yStar = 0`,
`2 P q = ‖q‖² e + b - y*` admits a solution `q` if and only if
`Matrix.diag (gramMatrix p) - yStar.ofLp ∈ colSpaceWithOnes (configMatrix p)`. -/
theorem exists_eqq_iff_mem_colSpaceWithOnes_of_kappa_eq_zero {n r : ℕ}
    {p : Fin n → EuclideanSpace ℝ (Fin r)} (hp : IsCenteredSpanningConfig p)
    {yStar : EuclideanSpace ℝ (Fin n)} (hκ : kappa n (gramMatrix p) yStar = 0) :
    (∃ q : EuclideanSpace ℝ (Fin r),
        (2 : ℝ) • (configMatrix p *ᵥ q.ofLp) =
          ‖q‖ ^ 2 • onesVec n + Matrix.diag (gramMatrix p) - yStar.ofLp) ↔
      Matrix.diag (gramMatrix p) - yStar.ofLp ∈ colSpaceWithOnes (configMatrix p) := by
  simp [exists_eqq_iff_mem_colSpaceWithOnes_and_kappa hp, hκ]

/-- When `n = r + 1`, the augmented column space `colSpaceWithOnes (configMatrix p)` spans the
entire ambient vector space `Fin n → ℝ`. -/
theorem colSpaceWithOnes_eq_top_of_card_eq {n r : ℕ}
    {p : Fin n → EuclideanSpace ℝ (Fin r)} (hp : IsCenteredSpanningConfig p) (hn : n = r + 1) :
    colSpaceWithOnes (configMatrix p) = ⊤ := by
  rw [eq_top_iff]
  intro v _
  rw [mem_colSpaceWithOnes_iff]
  exact exists_eq_configMatrix_mulVec_add_smul_onesVec_of_card_eq hp hn v

/-- For four affinely spanning origin-centered satellites in `ℝ³`, `col([P  e])` spans all of
`Fin 4 → ℝ`, so condition `(*)` holds trivially. -/
theorem colSpaceWithOnes_four_eq_top
    {p : Fin 4 → EuclideanSpace ℝ (Fin 3)} (hp : IsCenteredSpanningConfig p) :
    colSpaceWithOnes (configMatrix p) = ⊤ :=
  colSpaceWithOnes_eq_top_of_card_eq hp rfl

/-- **Gale characterization of `colSpaceWithOnes`.** For any Gale matrix `Z` of `P`, a vector `v`
lies in `colSpaceWithOnes P` if and only if `Zᵀ *ᵥ v = 0`. -/
theorem mem_colSpaceWithOnes_iff_gale {n r : ℕ} {P : Matrix (Fin n) (Fin r) ℝ}
    {Z : Matrix (Fin n) (Fin (n - 1 - r)) ℝ} (hZ : IsGaleMatrix P Z) (v : Fin n → ℝ) :
    v ∈ colSpaceWithOnes P ↔ Zᵀ *ᵥ v = 0 := by
  rw [mem_colSpaceWithOnes_iff, hZ.transpose_mulVec_eq_zero_iff]

/-- **Column-space and `κ_n` characterization of self-consistency.** Under
`IsCenteredSpanningConfig p`, `yStar` is self-consistent for `(distMatrix p, r)` if and only if
`Matrix.diag (gramMatrix p) - yStar.ofLp ∈ colSpaceWithOnes (configMatrix p)` and
`kappa n (gramMatrix p) yStar = 0`. -/
theorem isSelfConsistent_iff_mem_colSpaceWithOnes_and_kappa {n r : ℕ}
    {p : Fin n → EuclideanSpace ℝ (Fin r)} (hp : IsCenteredSpanningConfig p)
    (yStar : EuclideanSpace ℝ (Fin n)) :
    IsSelfConsistent (distMatrix p) r yStar ↔
      Matrix.diag (gramMatrix p) - yStar.ofLp ∈ colSpaceWithOnes (configMatrix p) ∧
        kappa n (gramMatrix p) yStar = 0 := by
  rw [isSelfConsistent_distMatrix_iff_exists_point (isCenteredSpanningConfig_iff.mp hp).1,
    ← exists_eqq_iff_mem_colSpaceWithOnes_and_kappa hp]
  exact exists_congr fun q ↦ (eqq_iff_forall_norm_sub_sq p q yStar).symm

/-- Every self-consistent squared-distance vector `yStar` satisfies the column-space condition
`Matrix.diag (gramMatrix p) - yStar.ofLp ∈ colSpaceWithOnes (configMatrix p)`. -/
theorem diag_sub_mem_colSpaceWithOnes_of_isSelfConsistent {n r : ℕ}
    {p : Fin n → EuclideanSpace ℝ (Fin r)} (hp : IsCenteredSpanningConfig p)
    {yStar : EuclideanSpace ℝ (Fin n)} (hy : IsSelfConsistent (distMatrix p) r yStar) :
    Matrix.diag (gramMatrix p) - yStar.ofLp ∈ colSpaceWithOnes (configMatrix p) :=
  ((isSelfConsistent_iff_mem_colSpaceWithOnes_and_kappa hp yStar).mp hy).1

/-- Every self-consistent squared-distance vector `yStar` satisfies `Zᵀ (b - y*) = 0` for any Gale
matrix `Z` of `configMatrix p`. -/
theorem gale_transpose_mulVec_diag_sub_eq_zero_of_isSelfConsistent {n r : ℕ}
    {p : Fin n → EuclideanSpace ℝ (Fin r)} (hp : IsCenteredSpanningConfig p)
    {Z : Matrix (Fin n) (Fin (n - 1 - r)) ℝ} (hZ : IsGaleMatrix (configMatrix p) Z)
    {yStar : EuclideanSpace ℝ (Fin n)} (hy : IsSelfConsistent (distMatrix p) r yStar) :
    Zᵀ *ᵥ (Matrix.diag (gramMatrix p) - yStar.ofLp) = 0 :=
  (mem_colSpaceWithOnes_iff_gale hZ _).mp
    (diag_sub_mem_colSpaceWithOnes_of_isSelfConsistent hp hy)

/-- Every self-consistent squared-distance vector `yStar` satisfies
`kappa n (gramMatrix p) yStar = 0`. -/
theorem kappa_eq_zero_of_isSelfConsistent {n r : ℕ}
    {p : Fin n → EuclideanSpace ℝ (Fin r)} (hp : IsCenteredSpanningConfig p)
    {yStar : EuclideanSpace ℝ (Fin n)} (hy : IsSelfConsistent (distMatrix p) r yStar) :
    kappa n (gramMatrix p) yStar = 0 :=
  ((isSelfConsistent_iff_mem_colSpaceWithOnes_and_kappa hp yStar).mp hy).2

/-! ### Closed-form receiver recovery, norm consistency, and nonlinear least squares -/

/-- **Closed-form receiver position formula.** Under `IsCenteredSpanningConfig p`, left-multiplying
`2 P q = ‖q‖² e + b - y*` by `Pᵀ` uniquely recovers
`q = receiverPos (configMatrix p) (gramMatrix p) yStar`. -/
theorem receiverPos_eq_of_eqq {n r : ℕ}
    {p : Fin n → EuclideanSpace ℝ (Fin r)} (hp : IsCenteredSpanningConfig p)
    {q : EuclideanSpace ℝ (Fin r)} {yStar : EuclideanSpace ℝ (Fin n)}
    (heqq :
      (2 : ℝ) • (configMatrix p *ᵥ q.ofLp) =
        ‖q‖ ^ 2 • onesVec n + Matrix.diag (gramMatrix p) - yStar.ofLp) :
    q = receiverPos (configMatrix p) (gramMatrix p) yStar := by
  let P := configMatrix p
  let B := gramMatrix p
  have hPTe : Pᵀ *ᵥ onesVec n = 0 := (isCenteredSpanningConfig_iff.mp hp).2
  have hdet : IsUnit (Pᵀ * P).det :=
    (Matrix.isUnit_iff_isUnit_det (Pᵀ * P)).mp (isUnit_transpose_mul_configMatrix hp)
  have hPT : (2 : ℝ) • ((Pᵀ * P) *ᵥ q.ofLp) = Pᵀ *ᵥ (Matrix.diag B - yStar.ofLp) := by
    have hmul := congr_arg (Pᵀ *ᵥ ·) heqq
    have hadd :
        ‖q‖ ^ 2 • onesVec n + Matrix.diag B - yStar.ofLp =
          ‖q‖ ^ 2 • onesVec n + (Matrix.diag B - yStar.ofLp) := by
      ext i; simp [add_sub_assoc]
    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, hadd, Matrix.mulVec_add,
      Matrix.mulVec_smul, hPTe, smul_zero, zero_add] at hmul
    exact hmul
  apply WithLp.ofLp_injective
  rw [ofLp_receiverPos, ← hPT, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul (Pᵀ * P) hdet, Matrix.one_mulVec, smul_smul]
  norm_num

/-- **Receiver squared-norm formula.** Under `IsCenteredSpanningConfig p`, left-multiplying
`2 P q = ‖q‖² e + b - y*` by `eᵀ` yields
`‖q‖ ^ 2 = (1 / n) * dotProduct (onesVec n) (yStar.ofLp - Matrix.diag (gramMatrix p))`. -/
theorem norm_sq_eq_of_eqq {n r : ℕ}
    {p : Fin n → EuclideanSpace ℝ (Fin r)} (hp : IsCenteredSpanningConfig p)
    {q : EuclideanSpace ℝ (Fin r)} {yStar : EuclideanSpace ℝ (Fin n)}
    (heqq :
      (2 : ℝ) • (configMatrix p *ᵥ q.ofLp) =
        ‖q‖ ^ 2 • onesVec n + Matrix.diag (gramMatrix p) - yStar.ofLp) :
    ‖q‖ ^ 2 = (1 / (n : ℝ)) * dotProduct (onesVec n) (yStar.ofLp - Matrix.diag (gramMatrix p)) := by
  let P := configMatrix p
  let B := gramMatrix p
  have hn0 : (n : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (by have := card_pos_of_isCenteredSpanningConfig hp; omega)
  have hPTe : Pᵀ *ᵥ onesVec n = 0 := (isCenteredSpanningConfig_iff.mp hp).2
  have hdot := congr_arg (dotProduct (onesVec n)) heqq
  have hrhs :
      dotProduct (onesVec n) (‖q‖ ^ 2 • onesVec n + Matrix.diag B - yStar.ofLp) =
        ‖q‖ ^ 2 * (n : ℝ) - dotProduct (onesVec n) (yStar.ofLp - Matrix.diag B) := by
    rw [dotProduct_sub, dotProduct_add, dotProduct_smul, dotProduct_onesVec_self,
      dotProduct_sub, smul_eq_mul]
    ring
  rw [dotProduct_smul, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hPTe,
    zero_dotProduct, smul_zero, hrhs] at hdot
  have hmul : ‖q‖ ^ 2 * (n : ℝ) = dotProduct (onesVec n) (yStar.ofLp - Matrix.diag B) := by
    linarith
  calc ‖q‖ ^ 2 = (‖q‖ ^ 2 * (n : ℝ)) / (n : ℝ) := by rw [mul_div_cancel_right₀ _ hn0]
    _ = (1 / (n : ℝ)) * dotProduct (onesVec n) (yStar.ofLp - Matrix.diag B) := by
        rw [hmul, one_div_mul_eq_div]

/-- **Moore–Penrose quadratic identity for `‖receiverPos‖²`.** Under `IsCenteredSpanningConfig p`,
`‖receiverPos (configMatrix p) (gramMatrix p) yStar‖ ^ 2` equals
`(1 / 4) (b - y*)ᵀ B† (b - y*)`. -/
theorem norm_sq_receiverPos_eq_pinv_quad {n r : ℕ}
    {p : Fin n → EuclideanSpace ℝ (Fin r)} (hp : IsCenteredSpanningConfig p)
    (yStar : EuclideanSpace ℝ (Fin n)) :
    ‖receiverPos (configMatrix p) (gramMatrix p) yStar‖ ^ 2 =
      (1 / 4 : ℝ) *
        dotProduct (Matrix.diag (gramMatrix p) - yStar.ofLp)
          ((gramMatrix p).pinv *ᵥ (Matrix.diag (gramMatrix p) - yStar.ofLp)) := by
  let P := configMatrix p
  let B := gramMatrix p
  let u : Fin n → ℝ := Matrix.diag B - yStar.ofLp
  have hPTP_symm : (Pᵀ * P)ᵀ = Pᵀ * P := by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  have hinv_symm : ((Pᵀ * P)⁻¹)ᵀ = (Pᵀ * P)⁻¹ := by
    have h := Matrix.transpose_nonsing_inv (Pᵀ * P)
    rwa [hPTP_symm] at h
  rw [norm_sq_eq_dotProduct_ofLp, ofLp_receiverPos]
  change dotProduct ((1 / 2 : ℝ) • ((Pᵀ * P)⁻¹ *ᵥ (Pᵀ *ᵥ u)))
      ((1 / 2 : ℝ) • ((Pᵀ * P)⁻¹ *ᵥ (Pᵀ *ᵥ u))) =
    (1 / 4 : ℝ) * dotProduct u (B.pinv *ᵥ u)
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  have hinner :
      dotProduct ((Pᵀ * P)⁻¹ *ᵥ (Pᵀ *ᵥ u)) ((Pᵀ * P)⁻¹ *ᵥ (Pᵀ *ᵥ u)) =
        dotProduct u (B.pinv *ᵥ u) := by
    dsimp [B, P]
    rw [pinv_gramMatrix_eq_configMatrix hp, sq]
    calc dotProduct ((Pᵀ * P)⁻¹ *ᵥ (Pᵀ *ᵥ u)) ((Pᵀ * P)⁻¹ *ᵥ (Pᵀ *ᵥ u))
        = dotProduct ((Pᵀ * P)⁻¹ *ᵥ ((Pᵀ * P)⁻¹ *ᵥ (Pᵀ *ᵥ u))) (Pᵀ *ᵥ u) := by
            rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hinv_symm]
      _ = dotProduct u (P *ᵥ ((Pᵀ * P)⁻¹ *ᵥ ((Pᵀ * P)⁻¹ *ᵥ (Pᵀ *ᵥ u)))) := by
            rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose,
              dotProduct_comm]
      _ = dotProduct u
            ((P * ((Pᵀ * P)⁻¹ * (Pᵀ * P)⁻¹) * Pᵀ) *ᵥ u) := by
            simp only [Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
  rw [hinner]
  ring

/-- **Consistency between the position and norm formulas under `κ_n(y*) = 0`.** For an
origin-centered affinely spanning configuration `p` and any `yStar` satisfying
`kappa n (gramMatrix p) yStar = 0`, the closed-form estimator `q = receiverPos P B yStar` satisfies
`‖q‖ ^ 2 = (1 / n) * dotProduct (onesVec n) (yStar.ofLp - Matrix.diag (gramMatrix p))`. -/
theorem norm_sq_receiverPos_eq_of_kappa_eq_zero {n r : ℕ}
    {p : Fin n → EuclideanSpace ℝ (Fin r)} (hp : IsCenteredSpanningConfig p)
    {yStar : EuclideanSpace ℝ (Fin n)} (hκ : kappa n (gramMatrix p) yStar = 0) :
    ‖receiverPos (configMatrix p) (gramMatrix p) yStar‖ ^ 2 =
      (1 / (n : ℝ)) * dotProduct (onesVec n) (yStar.ofLp - Matrix.diag (gramMatrix p)) := by
  rw [norm_sq_receiverPos_eq_pinv_quad hp yStar]
  have hneg :
      Matrix.diag (gramMatrix p) - yStar.ofLp = - (yStar.ofLp - Matrix.diag (gramMatrix p)) := by
    ext i; simp
  have hfour : (4 / (n : ℝ)) = 4 * (1 / (n : ℝ)) := by ring
  rw [hneg, Matrix.mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg]
  rw [kappa_def, hfour] at hκ
  linarith

/-- **Exact squared-distance recovery from a self-consistent vector.** Under
`IsCenteredSpanningConfig p` and `IsSelfConsistent (distMatrix p) r yStar`, the recovered position
`receiverPos (configMatrix p) (gramMatrix p) yStar` reproduces every squared distance
`‖p i - receiverPos (configMatrix p) (gramMatrix p) yStar‖ ^ 2 = yStar i`. -/
theorem forall_norm_sub_receiverPos_sq_eq_of_isSelfConsistent {n r : ℕ}
    {p : Fin n → EuclideanSpace ℝ (Fin r)} (hp : IsCenteredSpanningConfig p)
    {yStar : EuclideanSpace ℝ (Fin n)} (hy : IsSelfConsistent (distMatrix p) r yStar) (i : Fin n) :
    ‖p i - receiverPos (configMatrix p) (gramMatrix p) yStar‖ ^ 2 = yStar.ofLp i := by
  obtain ⟨q, hq⟩ :=
    (isSelfConsistent_distMatrix_iff_exists_point (isCenteredSpanningConfig_iff.mp hp).1 yStar).mp
      hy
  have heqq := (eqq_iff_forall_norm_sub_sq p q yStar).mpr hq
  rw [← receiverPos_eq_of_eqq hp heqq, hq i]

/-- **Bordered EDM reconstruction from `receiverPos`.** Under `IsCenteredSpanningConfig p` and
`IsSelfConsistent (distMatrix p) r yStar`, `augmentedEDM (distMatrix p) yStar` equals
`distMatrix (Fin.cases (receiverPos (configMatrix p) (gramMatrix p) yStar) p)`. -/
theorem augmentedEDM_eq_distMatrix_finCases_receiverPos_of_isSelfConsistent {n r : ℕ}
    {p : Fin n → EuclideanSpace ℝ (Fin r)} (hp : IsCenteredSpanningConfig p)
    {yStar : EuclideanSpace ℝ (Fin n)} (hy : IsSelfConsistent (distMatrix p) r yStar) :
    augmentedEDM (distMatrix p) yStar =
      distMatrix (Fin.cases (receiverPos (configMatrix p) (gramMatrix p) yStar) p) := by
  rw [augmentedEDM_eq_distMatrix_finCases_iff]
  exact fun i ↦ (forall_norm_sub_receiverPos_sq_eq_of_isSelfConsistent hp hy i).symm

/-- **Global optimality of `receiverPos` for unconstrained nonlinear least squares.** Under
`IsCenteredSpanningConfig p`, if `yStar` solves `IsOptimalGPS (distMatrix p) r dm yStar`, then
`receiverPos (configMatrix p) (gramMatrix p) yStar` globally minimizes `nlpObjective p dm`. -/
theorem isOptimalNLP_receiverPos_of_isOptimalGPS {n r : ℕ}
    {p : Fin n → EuclideanSpace ℝ (Fin r)} (hp : IsCenteredSpanningConfig p)
    {dm yStar : EuclideanSpace ℝ (Fin n)} (hopt : IsOptimalGPS (distMatrix p) r dm yStar) :
    IsOptimalNLP p dm (receiverPos (configMatrix p) (gramMatrix p) yStar) := by
  let qStar := receiverPos (configMatrix p) (gramMatrix p) yStar
  have hy_eq : WithLp.toLp 2 (fun i ↦ ‖p i - qStar‖ ^ 2) = yStar := by
    ext i
    exact forall_norm_sub_receiverPos_sq_eq_of_isSelfConsistent hp (isOptimalGPS_iff.mp hopt).1 i
  rw [isOptimalNLP_iff_isOptimalGPS (isCenteredSpanningConfig_iff.mp hp).1 dm qStar, hy_eq]
  exact hopt

/-- **Strict global uniqueness of `receiverPos` for nonlinear least squares.** Under
`IsCenteredSpanningConfig p`, if `yStar` is the strictly unique global optimal solution of
`IsOptimalGPS (distMatrix p) r dm`, then `qStar = receiverPos (configMatrix p) (gramMatrix p) yStar`
satisfies `nlpObjective p dm qStar < nlpObjective p dm q` for every `q ≠ qStar`. -/
theorem nlpObjective_receiverPos_lt_of_unique_isOptimalGPS {n r : ℕ}
    {p : Fin n → EuclideanSpace ℝ (Fin r)} (hp : IsCenteredSpanningConfig p)
    {dm yStar : EuclideanSpace ℝ (Fin n)}
    (hopt : IsOptimalGPS (distMatrix p) r dm yStar)
    (huniq : ∀ y : EuclideanSpace ℝ (Fin n),
      IsSelfConsistent (distMatrix p) r y → y ≠ yStar →
        gpsObjective dm yStar < gpsObjective dm y)
    {q : EuclideanSpace ℝ (Fin r)}
    (hq : q ≠ receiverPos (configMatrix p) (gramMatrix p) yStar) :
    nlpObjective p dm (receiverPos (configMatrix p) (gramMatrix p) yStar) <
      nlpObjective p dm q := by
  let qStar := receiverPos (configMatrix p) (gramMatrix p) yStar
  have hspan : affineSpan ℝ (Set.range p) = ⊤ := (isCenteredSpanningConfig_iff.mp hp).1
  have hyStar_eq : WithLp.toLp 2 (fun i ↦ ‖p i - qStar‖ ^ 2) = yStar := by
    ext i
    exact forall_norm_sub_receiverPos_sq_eq_of_isSelfConsistent hp (isOptimalGPS_iff.mp hopt).1 i
  let y : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i ↦ ‖p i - q‖ ^ 2)
  have hy : IsSelfConsistent (distMatrix p) r y :=
    (isSelfConsistent_distMatrix_iff_exists_point hspan y).mpr ⟨q, fun _ ↦ rfl⟩
  have hy_ne : y ≠ yStar := by
    intro heq
    apply hq
    refine eq_of_forall_norm_sub_sq_eq hspan fun i ↦ ?_
    have hi := congr_fun (congr_arg WithLp.ofLp (heq.trans hyStar_eq.symm)) i
    simpa [y] using hi
  have hlt := huniq y hy hy_ne
  rwa [← hyStar_eq, gpsObjective_toLp_norm_sub_sq_eq_nlpObjective,
    gpsObjective_toLp_norm_sub_sq_eq_nlpObjective] at hlt

/-- Any global minimizer of `nlpObjective p dm` coincides with
`receiverPos (configMatrix p) (gramMatrix p) yStar` whenever `yStar` is the strictly unique global
optimal solution of `IsOptimalGPS (distMatrix p) r dm`. -/
theorem eq_receiverPos_of_isOptimalNLP_of_unique_isOptimalGPS {n r : ℕ}
    {p : Fin n → EuclideanSpace ℝ (Fin r)} (hp : IsCenteredSpanningConfig p)
    {dm yStar : EuclideanSpace ℝ (Fin n)}
    (hopt : IsOptimalGPS (distMatrix p) r dm yStar)
    (huniq : ∀ y : EuclideanSpace ℝ (Fin n),
      IsSelfConsistent (distMatrix p) r y → y ≠ yStar →
        gpsObjective dm yStar < gpsObjective dm y)
    {q : EuclideanSpace ℝ (Fin r)} (hqNLP : IsOptimalNLP p dm q) :
    q = receiverPos (configMatrix p) (gramMatrix p) yStar := by
  by_contra hne
  have hlt := nlpObjective_receiverPos_lt_of_unique_isOptimalGPS hp hopt huniq hne
  have hle := (isOptimalNLP_iff.mp hqNLP) (receiverPos (configMatrix p) (gramMatrix p) yStar)
  linarith

/-- **End-to-end four-satellite receiver optimality and strict uniqueness.** Under
`IsCenteredSpanningConfig p`, `IsPinvSpectralBasis4 (gramMatrix p) S μ`, and a secular root
`lamStar < 1 / μ 0` of `secularG4`, `receiverPos` applied to `optimalY4` is the strictly unique
global minimizer of `nlpObjective p dm`. -/
theorem isOptimalNLP_receiverPos_optimalY4_of_secularG4_eq_zero
    {p : Fin 4 → EuclideanSpace ℝ (Fin 3)} (hp : IsCenteredSpanningConfig p)
    {S : Matrix (Fin 4) (Fin 4) ℝ} {μ : Fin 4 → ℝ}
    (hSpec : IsPinvSpectralBasis4 (gramMatrix p) S μ)
    (dm : EuclideanSpace ℝ (Fin 4)) {lamStar : ℝ}
    (hlam : lamStar < 1 / μ 0)
    (hroot :
      secularG4 μ (spectralCoeff4 (gramMatrix p) S μ dm) (kappa 4 (gramMatrix p) dm) lamStar = 0) :
    let yStar := optimalY4 S μ (spectralCoeff4 (gramMatrix p) S μ dm) dm lamStar
    let qStar := receiverPos (configMatrix p) (gramMatrix p) yStar
    IsOptimalNLP p dm qStar ∧
      ∀ q : EuclideanSpace ℝ (Fin 3),
        q ≠ qStar → nlpObjective p dm qStar < nlpObjective p dm q := by
  intro yStar qStar
  obtain ⟨hopt, huniq⟩ := isOptimalGPS_optimalY4_of_secularG4_eq_zero hp hSpec dm hlam hroot
  exact ⟨isOptimalNLP_receiverPos_of_isOptimalGPS hp hopt,
    fun _ hne ↦ nlpObjective_receiverPos_lt_of_unique_isOptimalGPS hp hopt huniq hne⟩

/-! ### Concrete 3D four-satellite tetrahedral benchmark (`n = 4, r = 3`) -/

/-- Origin-centered regular tetrahedral four-satellite configuration in `ℝ³` with vertices
`(1, 1, 1)`, `(1, -1, -1)`, `(-1, 1, -1)`, and `(-1, -1, 1)`. -/
def benchmarkP4 : Fin 4 → EuclideanSpace ℝ (Fin 3) :=
  fun i ↦ WithLp.toLp 2 (![![1, 1, 1], ![1, -1, -1], ![-1, 1, -1], ![-1, -1, 1]] i)

/-- Definitional unfolding of `benchmarkP4`. -/
theorem benchmarkP4_def :
    benchmarkP4 =
      fun i ↦ WithLp.toLp 2 (![![1, 1, 1], ![1, -1, -1], ![-1, 1, -1], ![-1, -1, 1]] i) := by
  rfl

/-- Nonzero 3D receiver position `q_4 = (1, 2, -1)` for the four-satellite benchmark. -/
def benchmarkQ4 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 2, -1]

/-- Definitional unfolding of `benchmarkQ4`. -/
theorem benchmarkQ4_def : benchmarkQ4 = WithLp.toLp 2 ![1, 2, -1] := by rfl

/-- Exact squared geometric distance vector `d_4 = (5, 9, 5, 17)` from `benchmarkQ4` to
`benchmarkP4`. -/
def benchmarkD4 : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![5, 9, 5, 17]

/-- Definitional unfolding of `benchmarkD4`. -/
theorem benchmarkD4_def : benchmarkD4 = WithLp.toLp 2 ![5, 9, 5, 17] := by rfl

/-- Constant-clock-bias squared pseudorange vector `dm_{4,bias} = d_4 + 3 e = (8, 12, 8, 20)` with
clock bias `δ = 3`. -/
def benchmarkDm4Bias : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![8, 12, 8, 20]

/-- Definitional unfolding of `benchmarkDm4Bias`. -/
theorem benchmarkDm4Bias_def : benchmarkDm4Bias = WithLp.toLp 2 ![8, 12, 8, 20] := by rfl

/-- Non-uniform noisy squared pseudorange vector `dm_4 = (8, 10, 8, 14)` for the four-satellite
secular QCQP benchmark. -/
def benchmarkDm4 : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![8, 10, 8, 14]

/-- Definitional unfolding of `benchmarkDm4`. -/
theorem benchmarkDm4_def : benchmarkDm4 = WithLp.toLp 2 ![8, 10, 8, 14] := by rfl

/-- Explicit rational Hadamard orthogonal eigenbasis `S_4` of `(gramMatrix benchmarkP4).pinv`. -/
noncomputable def benchmarkS4 : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of
    ![![1 / 2, 1 / 2, 1 / 2, 1 / 2],
      ![1 / 2, - (1 / 2), - (1 / 2), 1 / 2],
      ![- (1 / 2), 1 / 2, - (1 / 2), 1 / 2],
      ![- (1 / 2), - (1 / 2), 1 / 2, 1 / 2]]

/-- Definitional unfolding of `benchmarkS4`. -/
theorem benchmarkS4_def :
    benchmarkS4 =
      Matrix.of
        ![![1 / 2, 1 / 2, 1 / 2, 1 / 2],
          ![1 / 2, - (1 / 2), - (1 / 2), 1 / 2],
          ![- (1 / 2), 1 / 2, - (1 / 2), 1 / 2],
          ![- (1 / 2), - (1 / 2), 1 / 2, 1 / 2]] := by
  rfl

/-- Ordered eigenvalue vector `(1/4, 1/4, 1/4, 0)` of `(gramMatrix benchmarkP4).pinv`. -/
noncomputable def benchmarkMu4 : Fin 4 → ℝ := ![1 / 4, 1 / 4, 1 / 4, 0]

/-- Definitional unfolding of `benchmarkMu4`. -/
theorem benchmarkMu4_def : benchmarkMu4 = ![1 / 4, 1 / 4, 1 / 4, 0] := by rfl

/-- `benchmarkP4` is an origin-centered affinely spanning configuration in `ℝ³`. -/
theorem isCenteredSpanningConfig_benchmarkP4 : IsCenteredSpanningConfig benchmarkP4 := by
  have hsum : (configMatrix benchmarkP4)ᵀ *ᵥ onesVec 4 = 0 := by
    ext j
    fin_cases j <;>
      simp [benchmarkP4, configMatrix_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  have hspan : affineSpan ℝ (Set.range benchmarkP4) = ⊤ := by
    rw [AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty ℝ _ _
        (Set.range_nonempty benchmarkP4),
      vectorSpan_range_eq_span_range_vsub_right ℝ benchmarkP4 0, eq_top_iff]
    intro v _
    have hv : v =
        ((v.ofLp 0 - v.ofLp 1 - v.ofLp 2) / 4) • (benchmarkP4 1 -ᵥ benchmarkP4 0) +
          ((- v.ofLp 0 + v.ofLp 1 - v.ofLp 2) / 4) • (benchmarkP4 2 -ᵥ benchmarkP4 0) +
          ((- v.ofLp 0 - v.ofLp 1 + v.ofLp 2) / 4) • (benchmarkP4 3 -ᵥ benchmarkP4 0) := by
      ext j
      fin_cases j <;> simp [benchmarkP4] <;> ring
    rw [hv]
    refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_ <;>
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  exact isCenteredSpanningConfig_iff.mpr ⟨hspan, hsum⟩

private lemma transpose_mul_configMatrix_benchmarkP4 :
    (configMatrix benchmarkP4)ᵀ * configMatrix benchmarkP4 =
      (4 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [benchmarkP4, configMatrix_apply, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num

private lemma inv_transpose_mul_configMatrix_benchmarkP4 :
    ((configMatrix benchmarkP4)ᵀ * configMatrix benchmarkP4)⁻¹ =
      (1 / 4 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  refine inv_eq_of_mul_eq_one ?_
  rw [transpose_mul_configMatrix_benchmarkP4, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, smul_smul]
  norm_num

private lemma diag_gramMatrix_benchmarkP4 :
    Matrix.diag (gramMatrix benchmarkP4) = ![3, 3, 3, 3] := by
  ext i
  rw [diag_gramMatrix_apply, norm_sq_eq_dotProduct_ofLp]
  fin_cases i <;>
    simp [benchmarkP4, dotProduct, Fin.sum_univ_three] <;> norm_num

/-- Every coordinate `i` of `benchmarkD4` equals the exact squared distance
`‖benchmarkP4 i - benchmarkQ4‖ ^ 2`. -/
theorem benchmarkD4_eq_norm_sub_sq (i : Fin 4) :
    benchmarkD4.ofLp i = ‖benchmarkP4 i - benchmarkQ4‖ ^ 2 := by
  rw [norm_sq_eq_dotProduct_ofLp]
  fin_cases i <;>
    simp [benchmarkD4, benchmarkP4, benchmarkQ4, dotProduct, Fin.sum_univ_three] <;> norm_num

/-- `benchmarkD4` is self-consistent for `(distMatrix benchmarkP4, 3)`. -/
theorem isSelfConsistent_benchmarkD4 : IsSelfConsistent (distMatrix benchmarkP4) 3 benchmarkD4 :=
  (isSelfConsistent_distMatrix_iff_exists_point
    (isCenteredSpanningConfig_iff.mp isCenteredSpanningConfig_benchmarkP4).1 benchmarkD4).mpr
    ⟨benchmarkQ4, benchmarkD4_eq_norm_sub_sq⟩

/-- Decomposition `benchmarkDm4Bias = benchmarkD4 + 3 • onesEuclidean 4` with clock bias `δ = 3`. -/
theorem benchmarkDm4Bias_eq_add_bias :
    benchmarkDm4Bias = benchmarkD4 + (3 : ℝ) • onesEuclidean 4 := by
  ext i
  fin_cases i <;> simp [benchmarkDm4Bias, benchmarkD4, onesEuclidean_apply] <;> norm_num

/-- **Four-satellite clock-bias recovery on `benchmarkDm4Bias`.** Applying
`const_bias_eq_quarter_kappa_four` recovers the exact clock bias `3` as
`(1 / 4) * kappa 4 (gramMatrix benchmarkP4) benchmarkDm4Bias`, and `benchmarkDm4Bias` is faulty. -/
theorem const_bias_benchmarkDm4Bias :
    (3 : ℝ) = (1 / 4 : ℝ) * kappa 4 (gramMatrix benchmarkP4) benchmarkDm4Bias ∧
      IsFaulty (distMatrix benchmarkP4) 3 benchmarkDm4Bias := by
  have hbias : (3 : ℝ) = (1 / 4 : ℝ) * kappa 4 (gramMatrix benchmarkP4) benchmarkDm4Bias :=
    const_bias_eq_quarter_kappa_four isCenteredSpanningConfig_benchmarkP4
      isSelfConsistent_benchmarkD4 benchmarkDm4Bias_eq_add_bias
  refine ⟨hbias, ?_⟩
  rw [isFaulty_iff, isSelfConsistent_four_iff_kappa_eq_zero isCenteredSpanningConfig_benchmarkP4]
  linarith

private lemma vecMul_diagonal_eq {m : ℕ} (v d : Fin m → ℝ) :
    v ᵥ* Matrix.diagonal d = fun j ↦ v j * d j := by
  ext j
  simp [Matrix.vecMul, dotProduct, Matrix.diagonal_apply]

/-- `(benchmarkS4, benchmarkMu4)` is an ordered orthogonal spectral basis of
`(gramMatrix benchmarkP4).pinv`. -/
theorem isPinvSpectralBasis4_benchmarkP4 :
    IsPinvSpectralBasis4 (gramMatrix benchmarkP4) benchmarkS4 benchmarkMu4 := by
  have hSTS : benchmarkS4ᵀ * benchmarkS4 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [benchmarkS4, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num
  have hSST : benchmarkS4 * benchmarkS4ᵀ = 1 := mul_eq_one_comm.mp hSTS
  have hpinv :
      (gramMatrix benchmarkP4).pinv =
        benchmarkS4 * Matrix.diagonal benchmarkMu4 * benchmarkS4ᵀ := by
    rw [pinv_gramMatrix_eq_configMatrix isCenteredSpanningConfig_benchmarkP4,
      inv_transpose_mul_configMatrix_benchmarkP4]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [benchmarkP4, benchmarkS4, benchmarkMu4, configMatrix_apply, sq, Matrix.mul_apply,
        vecMul_diagonal_eq, Fin.sum_univ_three, Fin.sum_univ_four] <;> norm_num
  refine isPinvSpectralBasis4_iff.mpr ⟨hSTS, hSST, hpinv, ?_, ?_, ?_, ?_, ?_⟩
  · simp [benchmarkMu4]
  · simp [benchmarkMu4]
  · simp [benchmarkMu4]
  · simp [benchmarkMu4]
  · ext i
    fin_cases i <;> simp [benchmarkS4, onesVec_apply]

private lemma spectralCoeff4_benchmarkDm4 :
    spectralCoeff4 (gramMatrix benchmarkP4) benchmarkS4 benchmarkMu4 benchmarkDm4 =
      ![1 / 2, 1, - (1 / 2), 1] := by
  ext i
  rw [spectralCoeff4_apply, diag_gramMatrix_benchmarkP4]
  fin_cases i <;>
    simp [benchmarkS4, benchmarkMu4, benchmarkDm4, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
      onesVec_apply] <;> norm_num

private lemma kappa_four_benchmarkDm4 :
    kappa 4 (gramMatrix benchmarkP4) benchmarkDm4 = 22 := by
  have hpinv := (isPinvSpectralBasis4_iff.mp isPinvSpectralBasis4_benchmarkP4).2.2.1
  rw [kappa_four_eq, hpinv, diag_gramMatrix_benchmarkP4]
  simp [benchmarkS4, benchmarkMu4, benchmarkDm4, Matrix.mulVec, Matrix.mul_apply,
    vecMul_diagonal_eq, dotProduct, Fin.sum_univ_four, onesVec_apply]
  norm_num

/-- For `benchmarkDm4`, `lamStar = 2 < 1 / benchmarkMu4 0 = 4` is the exact secular root of
`secularG4`. -/
theorem secularG4_benchmarkDm4_two_eq_zero :
    (2 : ℝ) < 1 / benchmarkMu4 0 ∧
      secularG4 benchmarkMu4
        (spectralCoeff4 (gramMatrix benchmarkP4) benchmarkS4 benchmarkMu4 benchmarkDm4)
        (kappa 4 (gramMatrix benchmarkP4) benchmarkDm4) 2 = 0 := by
  refine ⟨by simp [benchmarkMu4]; norm_num, ?_⟩
  rw [spectralCoeff4_benchmarkDm4, kappa_four_benchmarkDm4, secularG4_def, secularH4_def]
  simp [benchmarkMu4, Fin.sum_univ_three]
  norm_num

/-- Evaluating `optimalY4` at the secular root `lamStar = 2` denoises
`benchmarkDm4 = (8, 10, 8, 14)` to the exact geometric squared-distance vector
`benchmarkD4 = (5, 9, 5, 17)`. -/
theorem optimalY4_benchmarkDm4_eq_benchmarkD4 :
    optimalY4 benchmarkS4 benchmarkMu4
      (spectralCoeff4 (gramMatrix benchmarkP4) benchmarkS4 benchmarkMu4 benchmarkDm4)
      benchmarkDm4 2 = benchmarkD4 := by
  have hinv :
      (1 - (2 : ℝ) • Matrix.diagonal benchmarkMu4)⁻¹ = Matrix.diagonal ![2, 2, 2, 1] := by
    refine inv_eq_of_mul_eq_one ?_
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [benchmarkMu4, Matrix.mul_apply, Matrix.diagonal_apply] <;> norm_num
  have hw :
      (1 - (2 : ℝ) • Matrix.diagonal benchmarkMu4)⁻¹ *ᵥ ![1 / 2, 1, - (1 / 2), 1] =
        ![1, 2, -1, 1] := by
    rw [hinv]
    ext j
    fin_cases j <;> simp [Matrix.mulVec, dotProduct, Matrix.diagonal_apply]
  ext i
  rw [ofLp_optimalY4, spectralCoeff4_benchmarkDm4, hw]
  fin_cases i <;>
    simp [benchmarkS4, benchmarkDm4, benchmarkD4] <;> norm_num

/-- Applying `receiverPos` to `benchmarkD4` recovers the exact 3D receiver position
`benchmarkQ4 = (1, 2, -1)`. -/
theorem receiverPos_benchmarkD4_eq_benchmarkQ4 :
    receiverPos (configMatrix benchmarkP4) (gramMatrix benchmarkP4) benchmarkD4 = benchmarkQ4 := by
  ext j
  rw [ofLp_receiverPos, inv_transpose_mul_configMatrix_benchmarkP4, diag_gramMatrix_benchmarkP4]
  fin_cases j <;>
    simp [benchmarkP4, benchmarkD4, benchmarkQ4, configMatrix_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_four] <;> norm_num

/-- `benchmarkD4` is the strictly unique global optimal solution of
`IsOptimalGPS (distMatrix benchmarkP4) 3 benchmarkDm4`. -/
theorem isOptimalGPS_benchmarkDm4_benchmarkD4 :
    IsOptimalGPS (distMatrix benchmarkP4) 3 benchmarkDm4 benchmarkD4 ∧
      ∀ y : EuclideanSpace ℝ (Fin 4),
        IsSelfConsistent (distMatrix benchmarkP4) 3 y → y ≠ benchmarkD4 →
          gpsObjective benchmarkDm4 benchmarkD4 < gpsObjective benchmarkDm4 y := by
  obtain ⟨hlam, hroot⟩ := secularG4_benchmarkDm4_two_eq_zero
  have hres := isOptimalGPS_optimalY4_of_secularG4_eq_zero isCenteredSpanningConfig_benchmarkP4
    isPinvSpectralBasis4_benchmarkP4 benchmarkDm4 hlam hroot
  simpa only [optimalY4_benchmarkDm4_eq_benchmarkD4] using hres

/-- `benchmarkQ4 = (1, 2, -1)` is the strictly unique global minimizer of the unconstrained
nonlinear least-squares problem `nlpObjective benchmarkP4 benchmarkDm4`. -/
theorem isOptimalNLP_benchmarkDm4_benchmarkQ4 :
    IsOptimalNLP benchmarkP4 benchmarkDm4 benchmarkQ4 ∧
      ∀ q : EuclideanSpace ℝ (Fin 3), q ≠ benchmarkQ4 →
        nlpObjective benchmarkP4 benchmarkDm4 benchmarkQ4 <
          nlpObjective benchmarkP4 benchmarkDm4 q := by
  obtain ⟨hopt, huniq⟩ := isOptimalGPS_benchmarkDm4_benchmarkD4
  rw [← receiverPos_benchmarkD4_eq_benchmarkQ4]
  exact ⟨isOptimalNLP_receiverPos_of_isOptimalGPS isCenteredSpanningConfig_benchmarkP4 hopt,
    fun _ hne ↦ nlpObjective_receiverPos_lt_of_unique_isOptimalGPS
      isCenteredSpanningConfig_benchmarkP4 hopt huniq hne⟩

/-! ### Concrete 3D five-satellite square-pyramid benchmark (`n = 5, r = 3`) -/

/-- Origin-centered five-satellite square-pyramid configuration in `ℝ³` with base vertices
`(2, 0, 1)`, `(-2, 0, 1)`, `(0, 2, 1)`, `(0, -2, 1)` and apex `(0, 0, -4)`. -/
def benchmarkP5 : Fin 5 → EuclideanSpace ℝ (Fin 3) :=
  fun i ↦ WithLp.toLp 2 (![![2, 0, 1], ![-2, 0, 1], ![0, 2, 1], ![0, -2, 1], ![0, 0, -4]] i)

/-- Definitional unfolding of `benchmarkP5`. -/
theorem benchmarkP5_def :
    benchmarkP5 =
      fun i ↦
        WithLp.toLp 2 (![![2, 0, 1], ![-2, 0, 1], ![0, 2, 1], ![0, -2, 1], ![0, 0, -4]] i) := by
  rfl

/-- Explicit `5 × 1` Gale matrix `[1, 1, -1, -1, 0]ᵀ` spanning
`galeSpace (configMatrix benchmarkP5)`. -/
def benchmarkZ5 : Matrix (Fin 5) (Fin (5 - 1 - 3)) ℝ :=
  Matrix.replicateCol (Fin 1) ![1, 1, -1, -1, 0]

/-- Definitional unfolding of `benchmarkZ5`. -/
theorem benchmarkZ5_def :
    benchmarkZ5 = Matrix.replicateCol (Fin 1) ![1, 1, -1, -1, 0] := by
  rfl

/-- Nonzero 3D receiver position `q_5 = (1, 1, 0)` for the five-satellite benchmark. -/
def benchmarkQ5 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 1, 0]

/-- Definitional unfolding of `benchmarkQ5`. -/
theorem benchmarkQ5_def : benchmarkQ5 = WithLp.toLp 2 ![1, 1, 0] := by rfl

/-- Exact self-consistent squared-distance vector `y_5 = (3, 11, 3, 11, 18)` from `benchmarkQ5` to
`benchmarkP5`. -/
def benchmarkY5 : EuclideanSpace ℝ (Fin 5) := WithLp.toLp 2 ![3, 11, 3, 11, 18]

/-- Definitional unfolding of `benchmarkY5`. -/
theorem benchmarkY5_def : benchmarkY5 = WithLp.toLp 2 ![3, 11, 3, 11, 18] := by rfl

/-- Noisy squared-pseudorange vector `dm_5 = (4, 12, 2, 10, 18)` obtained by perturbing
`benchmarkY5` along the Gale direction `(1, 1, -1, -1, 0)`. -/
def benchmarkDm5 : EuclideanSpace ℝ (Fin 5) := WithLp.toLp 2 ![4, 12, 2, 10, 18]

/-- Definitional unfolding of `benchmarkDm5`. -/
theorem benchmarkDm5_def : benchmarkDm5 = WithLp.toLp 2 ![4, 12, 2, 10, 18] := by rfl

/-- `benchmarkP5` is an origin-centered affinely spanning configuration in `ℝ³`. -/
theorem isCenteredSpanningConfig_benchmarkP5 : IsCenteredSpanningConfig benchmarkP5 := by
  have hsum : (configMatrix benchmarkP5)ᵀ *ᵥ onesVec 5 = 0 := by
    ext j
    fin_cases j <;>
      simp [benchmarkP5, configMatrix_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_five]
    norm_num
  have hspan : affineSpan ℝ (Set.range benchmarkP5) = ⊤ := by
    rw [AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty ℝ _ _
        (Set.range_nonempty benchmarkP5),
      vectorSpan_range_eq_span_range_vsub_right ℝ benchmarkP5 4, eq_top_iff]
    intro v _
    have hv : v =
        ((v.ofLp 0) / 4 + (v.ofLp 2) / 10) • (benchmarkP5 0 -ᵥ benchmarkP5 4) +
          ((- (v.ofLp 0) / 4) + (v.ofLp 2) / 10) • (benchmarkP5 1 -ᵥ benchmarkP5 4) +
          ((v.ofLp 1) / 4) • (benchmarkP5 2 -ᵥ benchmarkP5 4) +
          (- (v.ofLp 1) / 4) • (benchmarkP5 3 -ᵥ benchmarkP5 4) := by
      ext j
      fin_cases j <;> simp [benchmarkP5] <;> ring
    rw [hv]
    refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_) ?_ <;>
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  exact isCenteredSpanningConfig_iff.mpr ⟨hspan, hsum⟩

private lemma transpose_mul_configMatrix_benchmarkP5 :
    (configMatrix benchmarkP5)ᵀ * configMatrix benchmarkP5 = Matrix.diagonal ![8, 8, 20] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [benchmarkP5, configMatrix_apply, Matrix.mul_apply, Fin.sum_univ_five] <;> norm_num

private lemma inv_transpose_mul_configMatrix_benchmarkP5 :
    ((configMatrix benchmarkP5)ᵀ * configMatrix benchmarkP5)⁻¹ =
      Matrix.diagonal ![1 / 8, 1 / 8, 1 / 20] := by
  refine inv_eq_of_mul_eq_one ?_
  rw [transpose_mul_configMatrix_benchmarkP5]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.diagonal_apply]

private lemma diag_gramMatrix_benchmarkP5 :
    Matrix.diag (gramMatrix benchmarkP5) = ![5, 5, 5, 5, 16] := by
  ext i
  rw [diag_gramMatrix_apply, norm_sq_eq_dotProduct_ofLp]
  fin_cases i <;>
    simp [benchmarkP5, dotProduct, Fin.sum_univ_three] <;> norm_num

/-- `benchmarkZ5` is a genuine `5 × 1` Gale matrix for `configMatrix benchmarkP5`. -/
theorem isGaleMatrix_benchmarkZ5 : IsGaleMatrix (configMatrix benchmarkP5) benchmarkZ5 := by
  let j0 : Fin (5 - 1 - 3) := ⟨0, by decide⟩
  have hcard : Fintype.card (Fin (5 - 1 - 3)) = 1 := by decide
  have hli : LinearIndependent ℝ (fun j i ↦ benchmarkZ5 i j) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    have h0 : ∑ k : Fin (5 - 1 - 3), c k * benchmarkZ5 0 k = 0 := by
      simpa using congr_fun hc 0
    have hj : j = j0 := Fin.ext (by omega)
    subst hj
    have hsum : ∑ k : Fin (5 - 1 - 3), c k * benchmarkZ5 0 k = c j0 * benchmarkZ5 0 j0 :=
      Finset.sum_eq_single j0 (fun k _ hk ↦ absurd (Fin.ext (by omega) : k = j0) hk)
        (fun h ↦ absurd (Finset.mem_univ j0) h)
    rw [hsum] at h0
    have h1 : benchmarkZ5 0 j0 = 1 := rfl
    rw [h1, mul_one] at h0
    exact h0
  have hz_mem : (![1, 1, -1, -1, 0] : Fin 5 → ℝ) ∈ galeSpace (configMatrix benchmarkP5) := by
    rw [mem_galeSpace_iff]
    refine ⟨?_, ?_⟩
    · ext j
      fin_cases j <;>
        simp [benchmarkP5, configMatrix_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_five]
    · simp [dotProduct, Fin.sum_univ_five]
  refine isGaleMatrix_iff.mpr ⟨hli, Submodule.eq_of_le_of_finrank_eq ?_ ?_⟩
  · rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact hz_mem
  · rw [finrank_span_eq_card hli, hcard,
      finrank_galeSpace isCenteredSpanningConfig_benchmarkP5]

/-- Every coordinate `i` of `benchmarkY5` equals `‖benchmarkP5 i - benchmarkQ5‖ ^ 2`. -/
theorem benchmarkY5_eq_norm_sub_sq (i : Fin 5) :
    benchmarkY5.ofLp i = ‖benchmarkP5 i - benchmarkQ5‖ ^ 2 := by
  rw [norm_sq_eq_dotProduct_ofLp]
  fin_cases i <;>
    simp [benchmarkY5, benchmarkP5, benchmarkQ5, dotProduct, Fin.sum_univ_three] <;> norm_num

/-- `benchmarkY5` is self-consistent for `(distMatrix benchmarkP5, 3)`. -/
theorem isSelfConsistent_benchmarkY5 : IsSelfConsistent (distMatrix benchmarkP5) 3 benchmarkY5 :=
  (isSelfConsistent_distMatrix_iff_exists_point
    (isCenteredSpanningConfig_iff.mp isCenteredSpanningConfig_benchmarkP5).1 benchmarkY5).mpr
    ⟨benchmarkQ5, benchmarkY5_eq_norm_sub_sq⟩

/-- Applying `receiverPos` to `benchmarkY5` recovers `benchmarkQ5 = (1, 1, 0)` and reconstructs all
five exact squared distances. -/
theorem receiverPos_benchmarkY5_eq_benchmarkQ5 :
    receiverPos (configMatrix benchmarkP5) (gramMatrix benchmarkP5) benchmarkY5 = benchmarkQ5 ∧
      ∀ i : Fin 5,
        ‖benchmarkP5 i -
            receiverPos (configMatrix benchmarkP5) (gramMatrix benchmarkP5) benchmarkY5‖ ^ 2 =
          benchmarkY5.ofLp i := by
  have hrec :
      receiverPos (configMatrix benchmarkP5) (gramMatrix benchmarkP5) benchmarkY5 =
        benchmarkQ5 := by
    ext j
    rw [ofLp_receiverPos, inv_transpose_mul_configMatrix_benchmarkP5, diag_gramMatrix_benchmarkP5]
    fin_cases j <;>
      simp [benchmarkP5, benchmarkY5, benchmarkQ5, configMatrix_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_five] <;> norm_num
  exact ⟨hrec,
    forall_norm_sub_receiverPos_sq_eq_of_isSelfConsistent isCenteredSpanningConfig_benchmarkP5
      isSelfConsistent_benchmarkY5⟩

/-- `benchmarkDm5` is faulty (`IsFaulty`) despite having `kappa 5 (gramMatrix benchmarkP5) = 0`,
demonstrating that for `n = 5` the Gale orthogonality constraint `Zᵀ (b - dm) = 0` is essential. -/
theorem isFaulty_and_kappa_zero_benchmarkDm5 :
    IsFaulty (distMatrix benchmarkP5) 3 benchmarkDm5 ∧
      kappa 5 (gramMatrix benchmarkP5) benchmarkDm5 = 0 := by
  refine ⟨?_, ?_⟩
  · rw [isFaulty_iff]
    intro hsc
    have hZ0 := gale_transpose_mulVec_diag_sub_eq_zero_of_isSelfConsistent
      isCenteredSpanningConfig_benchmarkP5 isGaleMatrix_benchmarkZ5 hsc
    have h0 := congr_fun hZ0 ⟨0, by decide⟩
    rw [diag_gramMatrix_benchmarkP5] at h0
    simp [benchmarkZ5, benchmarkDm5, Matrix.mulVec, dotProduct, Fin.sum_univ_five] at h0
    norm_num at h0
  · have hPTe : (configMatrix benchmarkP5)ᵀ *ᵥ (benchmarkDm5.ofLp - benchmarkY5.ofLp) = 0 := by
      ext j
      fin_cases j <;>
        (simp [benchmarkP5, benchmarkDm5, benchmarkY5, configMatrix_apply, Matrix.mulVec,
          dotProduct, Fin.sum_univ_five]; norm_num)
    have hBpinv_diff :
        (gramMatrix benchmarkP5).pinv *ᵥ (benchmarkDm5.ofLp - benchmarkY5.ofLp) = 0 := by
      rw [pinv_gramMatrix_eq_configMatrix isCenteredSpanningConfig_benchmarkP5,
        ← Matrix.mulVec_mulVec, hPTe, Matrix.mulVec_zero]
    have hshift :
        benchmarkDm5.ofLp - Matrix.diag (gramMatrix benchmarkP5) =
          (benchmarkY5.ofLp - Matrix.diag (gramMatrix benchmarkP5)) +
            (benchmarkDm5.ofLp - benchmarkY5.ofLp) := by
      ext i; simp
    have he_diff : dotProduct (onesVec 5) (benchmarkDm5.ofLp - benchmarkY5.ofLp) = 0 := by
      simp [benchmarkDm5, benchmarkY5, dotProduct, Fin.sum_univ_five]
      norm_num
    have hsymm := isSymm_pinv_gramMatrix benchmarkP5
    have hcross :
        dotProduct (benchmarkDm5.ofLp - benchmarkY5.ofLp)
          ((gramMatrix benchmarkP5).pinv *ᵥ
            (benchmarkY5.ofLp - Matrix.diag (gramMatrix benchmarkP5))) = 0 := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsymm.eq, hBpinv_diff,
        zero_dotProduct]
    rw [kappa_def, hshift, dotProduct_add, he_diff, add_zero, Matrix.mulVec_add, hBpinv_diff,
      add_zero, add_dotProduct, hcross, add_zero, ← kappa_def]
    exact kappa_eq_zero_of_isSelfConsistent isCenteredSpanningConfig_benchmarkP5
      isSelfConsistent_benchmarkY5

/-- **Five-satellite noisy pseudorange optimality via Gale orthogonality.** `benchmarkY5` is the
strictly unique global optimal solution of `IsOptimalGPS (distMatrix benchmarkP5) 3 benchmarkDm5`,
with optimal residual `gpsObjective benchmarkDm5 benchmarkY5 = 4`. -/
theorem isOptimalGPS_benchmarkDm5_benchmarkY5 :
    IsOptimalGPS (distMatrix benchmarkP5) 3 benchmarkDm5 benchmarkY5 ∧
      gpsObjective benchmarkDm5 benchmarkY5 = 4 ∧
      ∀ y : EuclideanSpace ℝ (Fin 5),
        IsSelfConsistent (distMatrix benchmarkP5) 3 y → y ≠ benchmarkY5 →
          gpsObjective benchmarkDm5 benchmarkY5 < gpsObjective benchmarkDm5 y := by
  have hobj5 : gpsObjective benchmarkDm5 benchmarkY5 = 4 := by
    rw [gpsObjective_def, norm_sq_eq_dotProduct_ofLp]
    simp [benchmarkDm5, benchmarkY5, dotProduct, Fin.sum_univ_five]
    norm_num
  have hpyth :
      ∀ y : EuclideanSpace ℝ (Fin 5),
        IsSelfConsistent (distMatrix benchmarkP5) 3 y →
          gpsObjective benchmarkDm5 y = ‖y - benchmarkY5‖ ^ 2 + 4 := by
    intro y hy
    have hZ_y := congr_fun (gale_transpose_mulVec_diag_sub_eq_zero_of_isSelfConsistent
      isCenteredSpanningConfig_benchmarkP5 isGaleMatrix_benchmarkZ5 hy) ⟨0, by decide⟩
    have hZ_y5 := congr_fun (gale_transpose_mulVec_diag_sub_eq_zero_of_isSelfConsistent
      isCenteredSpanningConfig_benchmarkP5 isGaleMatrix_benchmarkZ5 isSelfConsistent_benchmarkY5)
      ⟨0, by decide⟩
    rw [diag_gramMatrix_benchmarkP5] at hZ_y hZ_y5
    simp [benchmarkZ5, benchmarkY5, Matrix.mulVec, dotProduct, Fin.sum_univ_five] at hZ_y hZ_y5
    have hortho : ⟪y - benchmarkY5, benchmarkY5 - benchmarkDm5⟫ = 0 := by
      rw [PiLp.inner_apply]
      simp [Fin.sum_univ_five, benchmarkY5, benchmarkDm5]
      linarith
    have hsplit : y - benchmarkDm5 = (y - benchmarkY5) + (benchmarkY5 - benchmarkDm5) := by abel
    have hnorm_z : ‖benchmarkY5 - benchmarkDm5‖ ^ 2 = 4 := by
      rwa [← gpsObjective_def]
    rw [gpsObjective_def, hsplit, norm_add_sq_real, hortho, mul_zero, add_zero, hnorm_z]
  refine ⟨isOptimalGPS_iff.mpr ⟨isSelfConsistent_benchmarkY5, fun y hy ↦ ?_⟩, hobj5,
    fun y hy hne ↦ ?_⟩
  · rw [hobj5, hpyth y hy]
    linarith [sq_nonneg ‖y - benchmarkY5‖]
  · have hpos : 0 < ‖y - benchmarkY5‖ ^ 2 :=
      sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne))
    rw [hobj5, hpyth y hy]
    linarith

/-- `benchmarkQ5 = (1, 1, 0)` is the strictly unique global minimizer of the unconstrained
nonlinear least-squares problem `nlpObjective benchmarkP5 benchmarkDm5`. -/
theorem isOptimalNLP_benchmarkDm5_benchmarkQ5 :
    IsOptimalNLP benchmarkP5 benchmarkDm5 benchmarkQ5 ∧
      ∀ q : EuclideanSpace ℝ (Fin 3), q ≠ benchmarkQ5 →
        nlpObjective benchmarkP5 benchmarkDm5 benchmarkQ5 <
          nlpObjective benchmarkP5 benchmarkDm5 q := by
  obtain ⟨hopt, _, huniq⟩ := isOptimalGPS_benchmarkDm5_benchmarkY5
  rw [← receiverPos_benchmarkY5_eq_benchmarkQ5.1]
  exact ⟨isOptimalNLP_receiverPos_of_isOptimalGPS isCenteredSpanningConfig_benchmarkP5 hopt,
    fun _ hne ↦ nlpObjective_receiverPos_lt_of_unique_isOptimalGPS
      isCenteredSpanningConfig_benchmarkP5 hopt huniq hne⟩

end Papers.arxiv_2507_04358
