/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zehua Lai, Lek-Heng Lim, Ke Ye, "Euclidean
   Distance Degree in Manifold Optimization", arXiv:2502.10336,
   https://arxiv.org/abs/2502.10336v1, DOI: https://doi.org/10.1137/25m1735032. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.CompactSVD
public import PaperLib.LinearAlgebra.Matrix.ComplexSymmetric
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Disc
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Papers.arxiv_2502_10336.EuclideanDistance

/-!
# Euclidean Distance Degree of Stiefel Manifolds (Cholesky Model)

Formalization of Section 2 `(iii)` and Section 5 of Lai, Lim, and Ye (`arXiv:2502.10336`):

1. **Cholesky model (`stiefelVariety`, `stiefelVariety_realLocus_iff`,
   `stiefelVariety_complexLocus_iff`, `stiefelNormalSpace_iff`)**: for `B ∈ Sym^2_{++}(ℝ^k)`
   (`B.PosDef`), the affine matrix variety `V_B(k, n) = { X ∈ ℝ^{n × k} : Xᵀ X = B }`, its
   complex locus `{ X ∈ ℂ^{n × k} : Xᵀ X = B }` (with transpose rather than conjugate transpose),
   and its algebraic normal space `{ X Z : Z ∈ Sym^2(K^k) }`.
2. **Symmetric positive definite square root (`posDefSqrt`, `posDefSqrt_mul_self`,
   `posDefSqrt_isUnit`)**: spectral construction `B^{1/2} = Q diag(√b_1, …, √b_k) Qᵀ` satisfying
   `(B^{1/2})ᵀ = B^{1/2}` and `(B^{1/2})^2 = B`.
3. **Real and complex stationary points and ED degree (`stiefel_real_stationary_points`,
   `stiefel_real_stationary_points_card`, `stiefel_complex_stationary_points`,
   `stiefel_hasZariskiGenericEDDegree`, `stiefel_edDegree`)**:
   * **Proposition 5.1 & Theorem 5.2**: exact closed-form parametrization of all `2^k` real and
     complex stationary points via the singular value decomposition of `A B^{1/2}`, together with
     `ED(V_B(k, n)) = 2^k` (independent of `B ∈ Sym^2_{++}(ℝ^k)`) and the special cases
     `ED(O_n(ℝ)) = 2^n` (`k = n, B = I_n`) and `ED(𝕊^{n-1}) = 2` (`k = 1, B = 1`).
   * **Corollary 5.3 (`stiefel_stationary_points_real`)**: for generic `A ∈ ℝ^{n × k}`, all `2^k`
     complex stationary points are real.
   * **Corollary 5.4 (`stiefel_nearest_point`)**: unique global minimizer of `‖A - X‖` on
     `V_B(k, n)` given by `U [I_k; 0] Vᵀ B^{1/2}`.
   * Explicit counterexample (`stiefel_svd_formula_counterexample`) showing why the SVD must be
     taken on `A B^{1/2}` rather than `A Q` when `B` is non-scalar.

## Main declarations

* `stiefelVariety`, `stiefelVariety_realLocus_iff`, `stiefelVariety_complexLocus_iff`,
  `stiefelNormalSpace_iff`, `stiefel_isStationaryPoint_iff`.
* `posDefSqrt`, `posDefSqrt_isSymm`, `posDefSqrt_mul_self`, `posDefSqrt_isUnit`.
* `stiefel_real_stationary_points`, `stiefel_real_stationary_points_card` (Proposition 5.1).
* `stiefel_complex_stationary_points`, `stiefel_hasZariskiGenericEDDegree`, `stiefel_edDegree`,
  `orthogonalGroup_edDegree`, `sphere_edDegree` (Theorem 5.2).
* `stiefel_stationary_points_real` (Corollary 5.3).
* `stiefel_nearest_point` (Corollary 5.4).
* `stiefel_svd_formula_counterexample`, `stiefel_svd_formula_counterexample_isGeneric`,
  `stiefel_nondegenerate_witness`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2502.10336`):
* Section `\label{sec:man}`, item `\label{it:chol}` (`stiefelVariety`).
* Section `\label{sec:St}`, Proposition `\label{prop:Stiefel real stationary points}`
  (`stiefel_real_stationary_points`), Theorem `\label{thm:Stiefl EDdegree}`
  (`stiefel_edDegree`), Corollary `\label{cor:st}` (`stiefel_stationary_points_real`),
  Corollary `\label{cor:bestSt}` (`stiefel_nearest_point`).

## Formalization notes

* Proposition 5.1 and Corollary 5.4 take the SVD of `A Q` (`A Q = U [Σ; 0] Vᵀ`) and write
  `X = U [diag(ε_i √b_i); 0] Vᵀ Qᵀ`, which does not satisfy `Xᵀ X = B` unless `V` commutes with
  `diag(b_1, …, b_k)`. Taking the SVD of `A B^{1/2}` (`A B^{1/2} = U [C; 0] Vᵀ`) gives the
  exact stationary points `U [diag(ε_i); 0] Vᵀ B^{1/2}` and minimizer `U [I_k; 0] Vᵀ B^{1/2}`.
  See `Papers/arxiv_2502_10336/README.md` (`## Formalization Notes`).
-/

@[expose] public section

open scoped Matrix BigOperators

namespace Papers.arxiv_2502_10336

/-! ### 1. Cholesky model of the Stiefel manifold and its normal space -/

section StiefelVariety

/-- The `(i, j)` defining polynomial `(Xᵀ X)_{ij} - B_{ij}` of the Cholesky Stiefel model
`V_B(k, n) = { X ∈ ℝ^{n × k} : Xᵀ X = B }`. -/
noncomputable def stiefelPoly {k n : ℕ} (B : Matrix (Fin k) (Fin k) ℝ) (i j : Fin k) :
    MvPolynomial (Fin n × Fin k) ℝ :=
  (∑ r : Fin n, MvPolynomial.X (r, i) * MvPolynomial.X (r, j)) - MvPolynomial.C (B i j)

/-- Real affine matrix variety `V_B(k, n) = { X ∈ ℝ^{n × k} : Xᵀ X = B }` from Section 2 `(iii)`
of `arXiv:2502.10336`. -/
noncomputable def stiefelVariety {k n : ℕ} (B : Matrix (Fin k) (Fin k) ℝ) :
    RealMatrixVariety (Fin n) (Fin k) where
  polys := (Finset.univ ×ˢ Finset.univ).image fun idx ↦ stiefelPoly B idx.1 idx.2

private theorem eval_stiefelPoly {k n : ℕ} {K : Type*} [CommRing K] [Algebra ℝ K]
    (B : Matrix (Fin k) (Fin k) ℝ) (i j : Fin k) (X : Matrix (Fin n) (Fin k) K) :
    MvPolynomial.eval₂ (algebraMap ℝ K) (fun q : Fin n × Fin k ↦ X q.1 q.2)
        (stiefelPoly B i j) =
      (Xᵀ * X) i j - algebraMap ℝ K (B i j) := by
  rw [← MvPolynomial.coe_eval₂Hom, stiefelPoly, map_sub, map_sum]
  simp only [map_mul, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X, MvPolynomial.eval₂_C,
    Matrix.mul_apply, Matrix.transpose_apply]

/-- Characterization of the real locus `(stiefelVariety B).realLocus`: `Xᵀ * X = B`. -/
theorem stiefelVariety_realLocus_iff {k n : ℕ} (B : Matrix (Fin k) (Fin k) ℝ)
    (X : Matrix (Fin n) (Fin k) ℝ) :
    X ∈ (stiefelVariety B).realLocus ↔ Xᵀ * X = B := by
  simp only [RealMatrixVariety.realLocus_def, Set.mem_ofPred_eq,
    stiefelVariety, Finset.mem_image, Finset.mem_product, Finset.mem_univ, true_and,
    forall_exists_index, forall_apply_eq_imp_iff]
  have hev : ∀ i j : Fin k,
      MvPolynomial.eval (fun q : Fin n × Fin k ↦ X q.1 q.2) (stiefelPoly B i j) =
        (Xᵀ * X) i j - B i j := by
    intro i j
    have h := eval_stiefelPoly (K := ℝ) B i j X
    simp only [Algebra.algebraMap_self, MvPolynomial.eval₂_id] at h
    exact h
  constructor
  · intro h
    ext i j
    have hij := h (i, j)
    rw [hev i j, sub_eq_zero] at hij
    exact hij
  · rintro rfl idx
    rw [hev idx.1 idx.2, sub_self]

/-- Characterization of the complex locus `(stiefelVariety B).complexLocus`:
`Xᵀ * X = B.map (algebraMap ℝ ℂ)` (with transpose `Xᵀ`, not conjugate transpose). -/
theorem stiefelVariety_complexLocus_iff {k n : ℕ} (B : Matrix (Fin k) (Fin k) ℝ)
    (X : Matrix (Fin n) (Fin k) ℂ) :
    X ∈ (stiefelVariety B).complexLocus ↔ Xᵀ * X = B.map (algebraMap ℝ ℂ) := by
  simp only [RealMatrixVariety.complexLocus_def, Set.mem_ofPred_eq,
    stiefelVariety, Finset.mem_image, Finset.mem_product, Finset.mem_univ, true_and,
    forall_exists_index, forall_apply_eq_imp_iff]
  have hev : ∀ i j : Fin k,
      MvPolynomial.eval (fun q : Fin n × Fin k ↦ X q.1 q.2)
        ((stiefelPoly B i j).map (algebraMap ℝ ℂ)) =
        (Xᵀ * X) i j - algebraMap ℝ ℂ (B i j) := by
    intro i j
    rw [MvPolynomial.eval_map]
    exact eval_stiefelPoly (K := ℂ) B i j X
  constructor
  · intro h
    ext i j
    have hij := h (i, j)
    rw [hev i j, sub_eq_zero] at hij
    exact hij
  · intro h idx
    rw [hev idx.1 idx.2, h, Matrix.map_apply, sub_self]

private theorem polyGradient_stiefelPoly {k n : ℕ} {K : Type*} [CommRing K] [Algebra ℝ K]
    (B : Matrix (Fin k) (Fin k) ℝ) (i j : Fin k) (X : Matrix (Fin n) (Fin k) K) :
    polyGradient (stiefelPoly B i j) X =
      X * (Matrix.single j i (1 : K) + Matrix.single i j (1 : K)) := by
  ext r c
  simp only [polyGradient_apply, stiefelPoly, map_sub, map_sum,
    Derivation.leibniz, MvPolynomial.pderiv_X, MvPolynomial.pderiv_C, Pi.single_apply,
    Prod.mk.injEq, smul_eq_mul, MvPolynomial.eval_map, MvPolynomial.eval₂_add,
    MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, MvPolynomial.eval₂_one,
    MvPolynomial.eval₂_zero, apply_ite (MvPolynomial.eval₂ (algebraMap ℝ K)
      (fun p : Fin n × Fin k ↦ X p.1 p.2)),
    Matrix.mul_apply, Matrix.add_apply, Matrix.single_apply]
  have hsum1 : ∑ x : Fin n,
      (X x i * (if x = r ∧ j = c then (1 : K) else 0) +
        X x j * (if x = r ∧ i = c then (1 : K) else 0)) =
      (if j = c then X r i else 0) + (if i = c then X r j else 0) := by
    rw [Finset.sum_add_distrib, Finset.sum_eq_single r, Finset.sum_eq_single r]
    · simp
    · intro x _ hx; simp [hx]
    · intro hm; exact absurd (Finset.mem_univ r) hm
    · intro x _ hx; simp [hx]
    · intro hm; exact absurd (Finset.mem_univ r) hm
  have hsum2 : ∑ x : Fin k,
      X r x * ((if j = x ∧ i = c then (1 : K) else 0) +
        (if i = x ∧ j = c then (1 : K) else 0)) =
      (if i = c then X r j else 0) + (if j = c then X r i else 0) := by
    simp_rw [mul_add]
    rw [Finset.sum_add_distrib, Finset.sum_eq_single j, Finset.sum_eq_single i]
    · simp
    · intro x _ hx; simp [Ne.symm hx]
    · intro hm; exact absurd (Finset.mem_univ i) hm
    · intro x _ hx; simp [Ne.symm hx]
    · intro hm; exact absurd (Finset.mem_univ j) hm
  rw [hsum1, sub_zero, hsum2, add_comm]

/-- Exact characterization of the algebraic normal space `normalSpace (stiefelVariety B) X` over
any field `K` of characteristic zero: `W ∈ normalSpace (stiefelVariety B) X` iff `W = X * Z`
for some symmetric matrix `Z ∈ Sym^2(K^k)` (`Zᵀ = Z`). -/
theorem stiefelNormalSpace_iff {k n : ℕ} {K : Type*} [Field K] [CharZero K] [Algebra ℝ K]
    (B : Matrix (Fin k) (Fin k) ℝ) (X W : Matrix (Fin n) (Fin k) K) :
    W ∈ normalSpace (stiefelVariety B) X ↔
      ∃ Z : Matrix (Fin k) (Fin k) K, Zᵀ = Z ∧ W = X * Z := by
  constructor
  · intro hW
    rw [normalSpace_def] at hW
    refine Submodule.span_induction
      (p := fun U _ ↦ ∃ Z : Matrix (Fin k) (Fin k) K, Zᵀ = Z ∧ U = X * Z)
      ?_ ?_ ?_ ?_ hW
    · rintro _ ⟨f, hf, rfl⟩
      simp only [stiefelVariety, Finset.coe_image, Finset.coe_product, Finset.coe_univ,
        Set.univ_prod_univ, Set.mem_image, Set.mem_univ, true_and] at hf
      obtain ⟨⟨i, j⟩, rfl⟩ := hf
      dsimp only
      rw [polyGradient_stiefelPoly]
      refine ⟨Matrix.single j i (1 : K) + Matrix.single i j (1 : K), ?_, rfl⟩
      rw [Matrix.transpose_add, Matrix.transpose_single, Matrix.transpose_single, add_comm]
    · exact ⟨0, by simp, by simp⟩
    · rintro _ _ _ _ ⟨Z₁, hZ₁, rfl⟩ ⟨Z₂, hZ₂, rfl⟩
      exact ⟨Z₁ + Z₂, by rw [Matrix.transpose_add, hZ₁, hZ₂], by rw [Matrix.mul_add]⟩
    · rintro c _ _ ⟨Z, hZ, rfl⟩
      exact ⟨c • Z, by rw [Matrix.transpose_smul, hZ], by rw [Matrix.mul_smul]⟩
  · rintro ⟨Z, hZ, rfl⟩
    have h2 : (2 : K) ≠ 0 := two_ne_zero
    have hZ_expand : Z =
        ∑ i : Fin k, ∑ j : Fin k,
          ((2 : K)⁻¹ * Z i j) • (Matrix.single j i (1 : K) + Matrix.single i j 1) := by
      ext a c
      simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.single_apply,
        smul_eq_mul, mul_add, Finset.sum_add_distrib]
      have hs1 : ∑ i : Fin k, ∑ j : Fin k,
          ((2 : K)⁻¹ * Z i j) * (if j = a ∧ i = c then (1 : K) else 0) =
          (2 : K)⁻¹ * Z c a := by
        rw [Finset.sum_comm]
        simp [ite_and]
      have hs2 : ∑ i : Fin k, ∑ j : Fin k,
          ((2 : K)⁻¹ * Z i j) * (if i = a ∧ j = c then (1 : K) else 0) =
          (2 : K)⁻¹ * Z a c := by
        simp [ite_and]
      have hsym : Z c a = Z a c := congrFun (congrFun hZ a) c
      rw [hs1, hs2, hsym]
      calc Z a c = ((2 : K)⁻¹ * (2 : K)) * Z a c := by rw [inv_mul_cancel₀ h2, one_mul]
        _ = (2 : K)⁻¹ * Z a c + (2 : K)⁻¹ * Z a c := by ring
    rw [hZ_expand, Matrix.mul_sum]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    rw [Matrix.mul_sum]
    refine Submodule.sum_mem _ fun j _ ↦ ?_
    rw [Matrix.mul_smul, ← polyGradient_stiefelPoly B i j X]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨stiefelPoly B i j, ?_, rfl⟩)
    simp [stiefelVariety]

/-- Stationarity criterion on `stiefelVariety B`: `IsStationaryPoint (stiefelVariety B) A X`
holds iff `X * (1 + Z) = A` for some symmetric matrix `Z : Matrix (Fin k) (Fin k) K`
(`Zᵀ = Z`). -/
theorem stiefel_isStationaryPoint_iff {k n : ℕ} {K : Type*} [Field K] [CharZero K] [Algebra ℝ K]
    (B : Matrix (Fin k) (Fin k) ℝ) (A X : Matrix (Fin n) (Fin k) K) :
    IsStationaryPoint (stiefelVariety B) A X ↔
      ∃ Z : Matrix (Fin k) (Fin k) K, Zᵀ = Z ∧ X * (1 + Z) = A := by
  rw [IsStationaryPoint_def, stiefelNormalSpace_iff]
  constructor
  · rintro ⟨Z', hZ', hdiff⟩
    refine ⟨-Z', by rw [Matrix.transpose_neg, hZ'], ?_⟩
    rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_neg, ← hdiff]
    abel
  · rintro ⟨Z, hZ, hAZ⟩
    refine ⟨-Z, by rw [Matrix.transpose_neg, hZ], ?_⟩
    rw [← hAZ, Matrix.mul_add, Matrix.mul_one, Matrix.mul_neg]
    abel

end StiefelVariety

/-! ### 2. Symmetric positive definite square root `B^{1/2}` -/

section PosDefSqrt

/-- Symmetric positive definite square root `B^{1/2} = Q diag(√b_1, …, √b_k) Qᵀ` constructed
from the orthogonal spectral decomposition of `B ∈ Sym^2_{++}(ℝ^k)`. -/
noncomputable def posDefSqrt {k : ℕ} {B : Matrix (Fin k) (Fin k) ℝ} (hB : B.PosDef) :
    Matrix (Fin k) (Fin k) ℝ :=
  let Q : Matrix (Fin k) (Fin k) ℝ :=
    (hB.isHermitian.eigenvectorUnitary : Matrix (Fin k) (Fin k) ℝ)
  Q * Matrix.diagonal (fun i ↦ Real.sqrt (hB.isHermitian.eigenvalues i)) * Qᵀ

theorem posDefSqrt_isSymm {k : ℕ} {B : Matrix (Fin k) (Fin k) ℝ} (hB : B.PosDef) :
    (posDefSqrt hB).IsSymm := by
  dsimp only [posDefSqrt]
  have hdiag : (Matrix.diagonal fun i ↦ Real.sqrt (hB.isHermitian.eigenvalues i))ᵀ =
      Matrix.diagonal fun i ↦ Real.sqrt (hB.isHermitian.eigenvalues i) := by
    ext i j
    simp only [Matrix.transpose_apply, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij; rfl
    · simp [hij, Ne.symm hij]
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    hdiag, Matrix.mul_assoc]

theorem posDefSqrt_mul_self {k : ℕ} {B : Matrix (Fin k) (Fin k) ℝ} (hB : B.PosDef) :
    posDefSqrt hB * posDefSqrt hB = B := by
  have hherm := hB.isHermitian
  let Q : Matrix (Fin k) (Fin k) ℝ := (hherm.eigenvectorUnitary : Matrix (Fin k) (Fin k) ℝ)
  have hQtQ : Qᵀ * Q = 1 := by
    have hstar : star Q = Qᵀ := rfl
    rw [← hstar]
    exact Unitary.coe_star_mul_self hherm.eigenvectorUnitary
  have hspec : B = Q * Matrix.diagonal hherm.eigenvalues * Qᵀ := by
    have hs := hherm.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply, ← Unitary.coe_star] at hs
    exact hs
  dsimp only [posDefSqrt]
  change (Q * Matrix.diagonal (fun i ↦ Real.sqrt (hherm.eigenvalues i)) * Qᵀ) *
      (Q * Matrix.diagonal (fun i ↦ Real.sqrt (hherm.eigenvalues i)) * Qᵀ) = B
  calc (Q * Matrix.diagonal (fun i ↦ Real.sqrt (hherm.eigenvalues i)) * Qᵀ) *
        (Q * Matrix.diagonal (fun i ↦ Real.sqrt (hherm.eigenvalues i)) * Qᵀ)
      = Q * Matrix.diagonal (fun i ↦ Real.sqrt (hherm.eigenvalues i)) * (Qᵀ * Q) *
          Matrix.diagonal (fun i ↦ Real.sqrt (hherm.eigenvalues i)) * Qᵀ := by
        simp only [Matrix.mul_assoc]
    _ = Q * (Matrix.diagonal (fun i ↦ Real.sqrt (hherm.eigenvalues i)) *
          Matrix.diagonal (fun i ↦ Real.sqrt (hherm.eigenvalues i))) * Qᵀ := by
        rw [hQtQ, Matrix.mul_one]
        simp only [Matrix.mul_assoc]
    _ = Q * Matrix.diagonal hherm.eigenvalues * Qᵀ := by
        rw [Matrix.diagonal_mul_diagonal]
        congr 1; congr 1
        ext i j
        simp only [Matrix.diagonal_apply]
        split_ifs with hij
        · subst hij; exact Real.mul_self_sqrt (le_of_lt (hB.eigenvalues_pos i))
        · rfl
    _ = B := hspec.symm

theorem posDefSqrt_isUnit {k : ℕ} {B : Matrix (Fin k) (Fin k) ℝ} (hB : B.PosDef) :
    IsUnit (posDefSqrt hB) := by
  rw [Matrix.isUnit_iff_isUnit_det]
  refine Ne.isUnit fun hdet ↦ ?_
  have hsq : (posDefSqrt hB * posDefSqrt hB).det = B.det :=
    congrArg Matrix.det (posDefSqrt_mul_self hB)
  rw [Matrix.det_mul, hdet, mul_zero] at hsq
  exact (ne_of_gt hB.det_pos) hsq.symm

end PosDefSqrt

/-! ### 3. Sign matrices and unified stationary-point solver on `V_B(k, n)` -/

section StationaryPoints

/-- Rectangular `n × k` sign matrix `[diag(±1, …, ±1); 0]` indexed by `ε : Fin k → Bool`
(`true ↦ 1`, `false ↦ -1`). -/
def signRectMatrix {k : ℕ} (n : ℕ) (R : Type*) [Zero R] [One R] [Neg R] (ε : Fin k → Bool) :
    Matrix (Fin n) (Fin k) R :=
  Matrix.of fun i j ↦ if i.1 = j.1 then (if ε j then 1 else -1) else 0

private theorem signRectMatrix_injective {k n : ℕ} (hk : k ≤ n)
    {R : Type*} [Ring R] [CharZero R] :
    Function.Injective (signRectMatrix (k := k) n R) := by
  intro ε₁ ε₂ h
  ext j
  have hj := congrFun (congrFun h ⟨j.1, Nat.lt_of_lt_of_le j.2 hk⟩) j
  simp only [signRectMatrix, Matrix.of_apply, ↓reduceIte] at hj
  cases h1 : ε₁ j <;> cases h2 : ε₂ j <;> simp only [h1, h2, ↓reduceIte, Bool.false_eq_true] at hj
  · rfl
  · exact absurd hj (by norm_num)
  · exact absurd hj.symm (by norm_num)
  · rfl

/-- Unified characterization of stationary points of `δ_A` on `stiefelVariety B` over any field
`K` of characteristic zero (`K = ℝ` or `K = ℂ`): if `D : Matrix.FullSVD n k` is a full SVD of
`A * posDefSqrt hB` whose leading `k` singular values are strictly positive and distinct, then
`X` with `Xᵀ * X = B.map (algebraMap ℝ K)` is a stationary point of `δ_A` if and only if
`X = (D.U * signRectMatrix n ℝ ε * D.Vᵀ * posDefSqrt hB).map (algebraMap ℝ K)` for a unique
`ε : Fin k → Bool`. -/
theorem stiefel_stationary_points_of_fullSVD {k n : ℕ} (hk : k ≤ n)
    {K : Type*} [Field K] [CharZero K] [Algebra ℝ K]
    {B : Matrix (Fin k) (Fin k) ℝ} (hB : B.PosDef)
    {A : Matrix (Fin n) (Fin k) ℝ} {D : Matrix.FullSVD n k}
    (hD : D.IsFullSVD (A * posDefSqrt hB))
    (hc_pos : ∀ i : Fin k,
      0 < D.s ⟨i.1, Nat.lt_min.2 ⟨Nat.lt_of_lt_of_le i.2 hk, i.2⟩⟩)
    (hc_inj : Function.Injective fun i : Fin k ↦
      D.s ⟨i.1, Nat.lt_min.2 ⟨Nat.lt_of_lt_of_le i.2 hk, i.2⟩⟩)
    (X : Matrix (Fin n) (Fin k) K) :
    (Xᵀ * X = B.map (algebraMap ℝ K) ∧
        IsStationaryPoint (stiefelVariety B) (A.map (algebraMap ℝ K)) X) ↔
      ∃ ε : Fin k → Bool,
        X = (D.U * signRectMatrix n ℝ ε * D.Vᵀ * posDefSqrt hB).map (algebraMap ℝ K) := by
  set B_half : Matrix (Fin k) (Fin k) ℝ := posDefSqrt hB
  let c : Fin k → ℝ := fun i ↦ D.s ⟨i.1, Nat.lt_min.2 ⟨Nat.lt_of_lt_of_le i.2 hk, i.2⟩⟩
  set B_K : Matrix (Fin k) (Fin k) K := B.map (algebraMap ℝ K)
  set Bh_K : Matrix (Fin k) (Fin k) K := B_half.map (algebraMap ℝ K)
  set U_K : Matrix (Fin n) (Fin n) K := D.U.map (algebraMap ℝ K)
  set V_K : Matrix (Fin k) (Fin k) K := D.V.map (algebraMap ℝ K)
  set S_K : Matrix (Fin n) (Fin k) K := D.sigmaMatrix.map (algebraMap ℝ K)
  have hBh_mul : Bh_K * Bh_K = B_K := by
    have hm := congrArg (fun M : Matrix (Fin k) (Fin k) ℝ ↦ M.map (algebraMap ℝ K))
      (posDefSqrt_mul_self hB)
    rw [Matrix.map_mul] at hm
    exact hm
  have hBh_symm : Bh_Kᵀ = Bh_K := by
    have hm := congrArg (fun M : Matrix (Fin k) (Fin k) ℝ ↦ M.map (algebraMap ℝ K))
      (posDefSqrt_isSymm hB).eq
    rw [Matrix.transpose_map] at hm
    exact hm
  have hBh_unit : IsUnit Bh_K := by
    obtain ⟨u, hu⟩ := posDefSqrt_isUnit hB
    have hu' : (u : Matrix (Fin k) (Fin k) ℝ) = B_half := hu
    refine ⟨⟨Bh_K, (↑u⁻¹ : Matrix (Fin k) (Fin k) ℝ).map (algebraMap ℝ K), ?_, ?_⟩, rfl⟩
    · rw [← Matrix.map_mul, ← hu', Units.mul_inv]; ext i j; simp [Matrix.one_apply, apply_ite]
    · rw [← Matrix.map_mul, ← hu', Units.inv_mul]; ext i j; simp [Matrix.one_apply, apply_ite]
  obtain ⟨uBh, huBh⟩ := hBh_unit
  let Bhi_K : Matrix (Fin k) (Fin k) K := ↑uBh⁻¹
  have hBh_inv : Bh_K * Bhi_K = 1 := by rw [← huBh]; exact Units.mul_inv uBh
  have hBhi_Bh : Bhi_K * Bh_K = 1 := by rw [← huBh]; exact Units.inv_mul uBh
  have hBhi_symm : Bhi_Kᵀ = Bhi_K := by
    have huBh_unit : IsUnit Bh_K := ⟨uBh, huBh⟩
    refine huBh_unit.mul_left_cancel ?_
    calc Bh_K * Bhi_Kᵀ = (Bhi_K * Bh_K)ᵀ := by rw [Matrix.transpose_mul, hBh_symm]
      _ = 1 := by rw [hBhi_Bh, Matrix.transpose_one]
      _ = Bh_K * Bhi_K := hBh_inv.symm
  have hU_orth : U_K ∈ Matrix.orthogonalGroup (Fin n) K := by
    rw [Matrix.mem_orthogonalGroup_iff]
    have hm := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M.map (algebraMap ℝ K))
      ((Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hD.1)
    rw [Matrix.map_mul, Matrix.transpose_map] at hm
    rw [hm]; ext i j; simp [Matrix.one_apply, apply_ite]
  have hV_orth : V_K ∈ Matrix.orthogonalGroup (Fin k) K := by
    rw [Matrix.mem_orthogonalGroup_iff]
    have hm := congrArg (fun M : Matrix (Fin k) (Fin k) ℝ ↦ M.map (algebraMap ℝ K))
      ((Matrix.mem_orthogonalGroup_iff (Fin k) ℝ).mp hD.2.1)
    rw [Matrix.map_mul, Matrix.transpose_map] at hm
    rw [hm]; ext i j; simp [Matrix.one_apply, apply_ite]
  have hUtU : U_Kᵀ * U_K = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) K).mp hU_orth
  have hUUt : U_K * U_Kᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin n) K).mp hU_orth
  have hVtV : V_Kᵀ * V_K = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin k) K).mp hV_orth
  have hVVt : V_K * V_Kᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin k) K).mp hV_orth
  have hA_svd : A.map (algebraMap ℝ K) * Bh_K = U_K * S_K * V_Kᵀ := by
    have hm := congrArg (fun M : Matrix (Fin n) (Fin k) ℝ ↦ M.map (algebraMap ℝ K)) hD.2.2.2.2
    rw [Matrix.map_mul, Matrix.FullSVD.eval_def, Matrix.map_mul, Matrix.map_mul,
      Matrix.transpose_map] at hm
    exact hm
  constructor
  · rintro ⟨hmem, hstat⟩
    rw [stiefel_isStationaryPoint_iff] at hstat
    obtain ⟨Z, hZ_symm, hXZA⟩ := hstat
    let Y : Matrix (Fin n) (Fin k) K := U_Kᵀ * X * Bhi_K * V_K
    have hX_Y : X = U_K * Y * V_Kᵀ * Bh_K := by
      dsimp only [Y]
      calc X = (U_K * U_Kᵀ) * X * (Bhi_K * Bh_K) := by
            rw [hUUt, hBhi_Bh, Matrix.one_mul, Matrix.mul_one]
        _ = U_K * (U_Kᵀ * X * Bhi_K) * (V_K * V_Kᵀ) * Bh_K := by
            rw [hVVt, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = U_K * (U_Kᵀ * X * Bhi_K * V_K) * V_Kᵀ * Bh_K := by
            simp only [Matrix.mul_assoc]
    have hYtY : Yᵀ * Y = 1 := by
      dsimp only [Y]
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul,
        Matrix.transpose_transpose, hBhi_symm]
      calc V_Kᵀ * (Bhi_K * (Xᵀ * U_K)) * (U_Kᵀ * X * Bhi_K * V_K)
          = V_Kᵀ * Bhi_K * (Xᵀ * (U_K * U_Kᵀ) * X) * Bhi_K * V_K := by
            simp only [Matrix.mul_assoc]
        _ = V_Kᵀ * (Bhi_K * B_K * Bhi_K) * V_K := by
            rw [hUUt, Matrix.mul_one, hmem]; simp only [Matrix.mul_assoc]
        _ = V_Kᵀ * ((Bhi_K * Bh_K) * (Bh_K * Bhi_K)) * V_K := by
            rw [← hBh_mul]; simp only [Matrix.mul_assoc]
        _ = 1 := by
            rw [hBhi_Bh, hBh_inv, Matrix.one_mul, Matrix.mul_one, hVtV]
    let Z' : Matrix (Fin k) (Fin k) K := V_Kᵀ * Bh_K * (1 + Z) * Bh_K * V_K
    have hZ'_symm : Z'ᵀ = Z' := by
      dsimp only [Z']
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul,
        Matrix.transpose_transpose, Matrix.transpose_add, Matrix.transpose_one, hZ_symm, hBh_symm]
      simp only [Matrix.mul_assoc]
    have hYZ' : Y * Z' = S_K := by
      have h1 : (U_K * Y * V_Kᵀ * Bh_K) * (1 + Z) * Bh_K = U_K * S_K * V_Kᵀ := by
        rw [← hX_Y, hXZA, hA_svd]
      have h2 := congrArg (fun M ↦ U_Kᵀ * M * V_K) h1
      dsimp only [Z']
      calc Y * (V_Kᵀ * Bh_K * (1 + Z) * Bh_K * V_K)
          = (U_Kᵀ * U_K) * Y * V_Kᵀ * Bh_K * (1 + Z) * Bh_K * V_K := by
            rw [hUtU, Matrix.one_mul]; simp only [Matrix.mul_assoc]
        _ = U_Kᵀ * ((U_K * Y * V_Kᵀ * Bh_K) * (1 + Z) * Bh_K) * V_K := by
            simp only [Matrix.mul_assoc]
        _ = U_Kᵀ * (U_K * S_K * V_Kᵀ) * V_K := h2
        _ = (U_Kᵀ * U_K) * S_K * (V_Kᵀ * V_K) := by simp only [Matrix.mul_assoc]
        _ = S_K := by rw [hUtU, hVtV, Matrix.one_mul, Matrix.mul_one]
    let Y₁ : Matrix (Fin k) (Fin k) K := Y.submatrix (Fin.castLE hk) id
    let C_K : Matrix (Fin k) (Fin k) K := Matrix.diagonal fun i ↦ algebraMap ℝ K (c i)
    have hY₁Z' : Y₁ * Z' = C_K := by
      ext i j
      have hij := congrFun (congrFun hYZ' (Fin.castLE hk i)) j
      simp only [Y₁, Matrix.submatrix_apply, id_eq, Matrix.mul_apply] at hij ⊢
      rw [hij]
      by_cases hij_eq : i = j
      · subst hij_eq
        simp [C_K, S_K, c, Matrix.FullSVD.sigmaMatrix_apply]
      · have hne : i.1 ≠ j.1 := fun h ↦ hij_eq (Fin.ext h)
        simp [C_K, S_K, Matrix.FullSVD.sigmaMatrix_apply, hij_eq, hne]
    have hC_unit : IsUnit C_K := by
      rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal, isUnit_iff_ne_zero,
        Finset.prod_ne_zero_iff]
      intro i _
      exact (map_ne_zero_iff (algebraMap ℝ K) (algebraMap ℝ K).injective).2
        (ne_of_gt (hc_pos i))
    obtain ⟨uC, huC⟩ := hC_unit
    have hY₁Z'_invC : Y₁ * (Z' * (↑uC⁻¹ : Matrix (Fin k) (Fin k) K)) = 1 := by
      rw [← Matrix.mul_assoc, hY₁Z', ← huC, Units.mul_inv]
    have hY₁_unit : IsUnit Y₁ := by
      have hdet_prod : Y₁.det * (Z' * (↑uC⁻¹ : Matrix (Fin k) (Fin k) K)).det = 1 := by
        rw [← Matrix.det_mul, hY₁Z'_invC, Matrix.det_one]
      have hdet_unit : IsUnit Y₁.det := isUnit_iff_exists_inv.mpr ⟨_, hdet_prod⟩
      exact (Matrix.isUnit_iff_isUnit_det Y₁).2 hdet_unit
    obtain ⟨uY₁, huY₁⟩ := hY₁_unit
    have hZ'_eq_invC : Z' = (↑uY₁⁻¹ : Matrix (Fin k) (Fin k) K) * C_K := by
      calc Z' = ((↑uY₁⁻¹ : Matrix (Fin k) (Fin k) K) * Y₁) * Z' := by
            rw [← huY₁, Units.inv_mul, Matrix.one_mul]
        _ = (↑uY₁⁻¹ : Matrix (Fin k) (Fin k) K) * (Y₁ * Z') := by rw [Matrix.mul_assoc]
        _ = (↑uY₁⁻¹ : Matrix (Fin k) (Fin k) K) * C_K := by rw [hY₁Z']
    have hZ'_unit : IsUnit Z' := by
      rw [hZ'_eq_invC, ← huC]
      exact (Units.isUnit uY₁⁻¹).mul (Units.isUnit uC)
    obtain ⟨uZ', huZ'⟩ := hZ'_unit
    have hY_bottom : ∀ (i : Fin n), ¬i.1 < k → ∀ j : Fin k, Y i j = 0 := by
      intro i hi j
      have hrow : ∀ l : Fin k, (Y * Z') i l = 0 := by
        intro l
        have hil := congrFun (congrFun hYZ' i) l
        have hne : i.1 ≠ l.1 := fun h ↦ hi (h ▸ l.2)
        simpa [S_K, Matrix.FullSVD.sigmaMatrix_apply, hne] using hil
      let Z'i : Matrix (Fin k) (Fin k) K := ↑uZ'⁻¹
      have hmul_inv : (Y * Z' * Z'i) i j = 0 := by
        simp only [Matrix.mul_apply]
        refine Finset.sum_eq_zero fun l _ ↦ ?_
        have hrowl := hrow l
        simp only [Matrix.mul_apply] at hrowl
        rw [hrowl, zero_mul]
      have hid : Y * Z' * Z'i = Y := by
        dsimp only [Z'i]
        rw [Matrix.mul_assoc, ← huZ', Units.mul_inv, Matrix.mul_one]
      rwa [hid] at hmul_inv
    have hY₁tY₁ : Y₁ᵀ * Y₁ = 1 := by
      ext i j
      have hij := congrFun (congrFun hYtY i) j
      simp only [Y₁, Matrix.submatrix_apply, id_eq, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.one_apply] at hij ⊢
      have hsum_split : ∑ r : Fin n, Y r i * Y r j =
          ∑ r : Fin k, Y (Fin.castLE hk r) i * Y (Fin.castLE hk r) j := by
        rw [← Finset.sum_subset (s₁ := Finset.univ.image (Fin.castLE hk)) (Finset.subset_univ _)]
        · rw [Finset.sum_image fun _ _ _ _ hab ↦ Fin.castLE_injective hk hab]
        · intro r _ hr
          have hnot : ¬r.1 < k := fun hlt ↦
            hr (Finset.mem_image.2 ⟨⟨r.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
          rw [hY_bottom r hnot i, zero_mul]
      rw [← hsum_split]
      exact hij
    have hY₁_inv : (↑uY₁⁻¹ : Matrix (Fin k) (Fin k) K) = Y₁ᵀ := by
      calc (↑uY₁⁻¹ : Matrix (Fin k) (Fin k) K)
          = (Y₁ᵀ * Y₁) * (↑uY₁⁻¹ : Matrix (Fin k) (Fin k) K) := by rw [hY₁tY₁, Matrix.one_mul]
        _ = Y₁ᵀ * (Y₁ * (↑uY₁⁻¹ : Matrix (Fin k) (Fin k) K)) := by rw [Matrix.mul_assoc]
        _ = Y₁ᵀ := by rw [← huY₁, Units.mul_inv, Matrix.mul_one]
    have hZ'_eq : Z' = Y₁ᵀ * C_K := by
      rw [hZ'_eq_invC, hY₁_inv]
    have hC_symm : C_Kᵀ = C_K := by
      ext i j
      simp only [C_K, Matrix.transpose_apply, Matrix.diagonal_apply]
      by_cases hij : i = j
      · subst hij; rfl
      · simp [hij, Ne.symm hij]
    have hCY₁ : C_K * Y₁ = Y₁ᵀ * C_K := by
      calc C_K * Y₁ = (Y₁ᵀ * C_K)ᵀ := by
              rw [Matrix.transpose_mul, Matrix.transpose_transpose, hC_symm]
        _ = Z'ᵀ := by rw [hZ'_eq]
        _ = Z' := hZ'_symm
        _ = Y₁ᵀ * C_K := hZ'_eq
    have hY₁Y₁t : Y₁ * Y₁ᵀ = 1 := by
      rw [← hY₁_inv, ← huY₁]; exact Units.mul_inv uY₁
    have hY₁C : Y₁ * C_K = C_K * Y₁ᵀ := by
      calc Y₁ * C_K = Y₁ * C_K * (Y₁ * Y₁ᵀ) := by rw [hY₁Y₁t, Matrix.mul_one]
        _ = Y₁ * (C_K * Y₁) * Y₁ᵀ := by simp only [Matrix.mul_assoc]
        _ = Y₁ * (Y₁ᵀ * C_K) * Y₁ᵀ := by rw [hCY₁]
        _ = (Y₁ * Y₁ᵀ) * C_K * Y₁ᵀ := by simp only [Matrix.mul_assoc]
        _ = C_K * Y₁ᵀ := by rw [hY₁Y₁t, Matrix.one_mul]
    have hY₁_comm_C2 : Y₁ * (C_K * C_K) = (C_K * C_K) * Y₁ := by
      calc Y₁ * (C_K * C_K) = (Y₁ * C_K) * C_K := (Matrix.mul_assoc _ _ _).symm
        _ = (C_K * Y₁ᵀ) * C_K := by rw [hY₁C]
        _ = C_K * (Y₁ᵀ * C_K) := Matrix.mul_assoc _ _ _
        _ = C_K * (C_K * Y₁) := by rw [← hCY₁]
        _ = (C_K * C_K) * Y₁ := (Matrix.mul_assoc _ _ _).symm
    have hY₁_diag : ∀ i j : Fin k, i ≠ j → Y₁ i j = 0 := by
      intro i j hij
      have hcomm_ij := congrFun (congrFun hY₁_comm_C2 i) j
      simp only [C_K, Matrix.diagonal_mul_diagonal, Matrix.mul_apply, Matrix.diagonal_apply]
        at hcomm_ij
      conv_lhs at hcomm_ij =>
        rw [Finset.sum_eq_single j
          (fun w _ hwj ↦ by simp [hwj])
          (fun hm ↦ absurd (Finset.mem_univ j) hm)]
      conv_rhs at hcomm_ij =>
        rw [Finset.sum_eq_single i
          (fun w _ hwi ↦ by simp [Ne.symm hwi])
          (fun hm ↦ absurd (Finset.mem_univ i) hm)]
      simp only [↓reduceIte] at hcomm_ij
      have hdiff :
          (algebraMap ℝ K (c j ^ 2) - algebraMap ℝ K (c i ^ 2)) * Y₁ i j = 0 := by
        simp only [map_pow]
        linear_combination hcomm_ij
      have hne_sq : c j ^ 2 ≠ c i ^ 2 := by
        intro hsq
        have heq_abs : |c j| = |c i| := (sq_eq_sq_iff_abs_eq_abs (c j) (c i)).1 hsq
        rw [abs_of_pos (hc_pos j), abs_of_pos (hc_pos i)] at heq_abs
        exact hij (hc_inj heq_abs).symm
      exact (mul_eq_zero.mp hdiff).resolve_left
        (sub_ne_zero.2 fun h ↦ hne_sq ((algebraMap ℝ K).injective h))
    have hY₁_sq : ∀ i : Fin k, Y₁ i i = 1 ∨ Y₁ i i = -1 := by
      intro i
      have hii := congrFun (congrFun hY₁tY₁ i) i
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, ↓reduceIte] at hii
      rw [Finset.sum_eq_single i] at hii
      · exact sq_eq_one_iff.1 (by linear_combination hii)
      · intro w _ hwi; simp [hY₁_diag w i hwi]
      · intro hm; exact absurd (Finset.mem_univ i) hm
    classical
    let ε : Fin k → Bool := fun i ↦ decide (Y₁ i i = 1)
    refine ⟨ε, ?_⟩
    rw [hX_Y, Matrix.map_mul, Matrix.map_mul, Matrix.map_mul]
    congr 1; congr 1; congr 1
    ext i j
    simp only [signRectMatrix, Matrix.map_apply, Matrix.of_apply, ε]
    by_cases hij : i.1 = j.1
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hij h)]
      have hi_eq : i = Fin.castLE hk j := Fin.ext hij
      subst hi_eq
      change Y₁ j j = _
      rcases hY₁_sq j with h1 | hm1
      · simp [h1]
      · have hne1 : (-1 : K) ≠ 1 := by norm_num
        simp [hm1, hne1]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hij), map_zero]
      by_cases hlt : i.1 < k
      · exact hY₁_diag ⟨i.1, hlt⟩ j (fun h ↦ hij (congrArg Fin.val h))
      · exact hY_bottom i hlt j
  · rintro ⟨ε, rfl⟩
    let E : Matrix (Fin n) (Fin k) ℝ := signRectMatrix n ℝ ε
    let E_K : Matrix (Fin n) (Fin k) K := E.map (algebraMap ℝ K)
    have hEtE : Eᵀ * E = 1 := by
      ext i j
      simp only [E, signRectMatrix, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
        Matrix.one_apply]
      rw [Finset.sum_eq_single ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩]
      · simp only [↓reduceIte]
        by_cases hij : i = j
        · subst hij; cases ε i <;> simp
        · have hne : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
          simp [hij, hne]
      · intro r _ hr
        have hne : r.1 ≠ i.1 := fun h ↦ hr (Fin.ext h)
        simp [hne]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    have hEtE_K : E_Kᵀ * E_K = 1 := by
      have hm := congrArg (fun M : Matrix (Fin k) (Fin k) ℝ ↦ M.map (algebraMap ℝ K)) hEtE
      rw [Matrix.map_mul, Matrix.transpose_map] at hm
      rw [hm]; ext i j; simp [Matrix.one_apply, apply_ite]
    have hmap_X : (D.U * E * D.Vᵀ * B_half).map (algebraMap ℝ K) =
        U_K * E_K * V_Kᵀ * Bh_K := by
      rw [Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map]
    rw [hmap_X]
    refine ⟨?_, ?_⟩
    · rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul,
        Matrix.transpose_transpose, hBh_symm]
      calc Bh_K * (V_K * (E_Kᵀ * U_Kᵀ)) * (U_K * E_K * V_Kᵀ * Bh_K)
          = Bh_K * V_K * E_Kᵀ * (U_Kᵀ * U_K) * E_K * V_Kᵀ * Bh_K := by
            simp only [Matrix.mul_assoc]
        _ = Bh_K * V_K * (E_Kᵀ * E_K) * V_Kᵀ * Bh_K := by
            rw [hUtU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = Bh_K * (V_K * V_Kᵀ) * Bh_K := by
            rw [hEtE_K, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = B_K := by
            rw [hVVt, Matrix.mul_one, hBh_mul]
    · rw [stiefel_isStationaryPoint_iff]
      let C_K : Matrix (Fin k) (Fin k) K := Matrix.diagonal fun i ↦ algebraMap ℝ K (c i)
      let E₁ : Matrix (Fin k) (Fin k) K := Matrix.diagonal fun i ↦ if ε i then 1 else -1
      have hES : E_K * (E₁ * C_K) = S_K := by
        ext i j
        simp only [E_K, E, E₁, C_K, S_K, signRectMatrix, Matrix.diagonal_mul_diagonal,
          Matrix.mul_apply, Matrix.map_apply, Matrix.of_apply, Matrix.diagonal_apply,
          Matrix.FullSVD.sigmaMatrix_apply, c]
        rw [Finset.sum_eq_single j]
        · simp only [↓reduceIte]
          split_ifs with hij hε
          · have hs : (⟨j.1, Nat.lt_min.2 ⟨Nat.lt_of_lt_of_le j.2 hk, j.2⟩⟩ : Fin (min n k)) =
                ⟨i.1, Nat.lt_min.2 ⟨i.2, hij ▸ j.2⟩⟩ := Fin.ext hij.symm
            simp [hs]
          · have hs : (⟨j.1, Nat.lt_min.2 ⟨Nat.lt_of_lt_of_le j.2 hk, j.2⟩⟩ : Fin (min n k)) =
                ⟨i.1, Nat.lt_min.2 ⟨i.2, hij ▸ j.2⟩⟩ := Fin.ext hij.symm
            simp [hs]
          · simp
          · simp
        · intro r _ hr; simp [hr]
        · intro hm; exact absurd (Finset.mem_univ j) hm
      let Z : Matrix (Fin k) (Fin k) K := Bhi_K * V_K * (E₁ * C_K) * V_Kᵀ * Bhi_K - 1
      refine ⟨Z, ?_, ?_⟩
      · dsimp only [Z]
        have hE₁_symm : E₁ᵀ = E₁ := by
          ext u v; simp only [E₁, Matrix.transpose_apply, Matrix.diagonal_apply]
          split_ifs with h1 h2 <;> simp_all
        have hCK_symm : C_Kᵀ = C_K := by
          ext u v; simp only [C_K, Matrix.transpose_apply, Matrix.diagonal_apply]
          split_ifs with h1 h2 <;> simp_all
        have hEC_comm : C_K * E₁ = E₁ * C_K := by
          ext u v
          simp only [C_K, E₁, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, mul_comm]
        rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul, Matrix.transpose_mul,
          Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul,
          hCK_symm, hE₁_symm, hBhi_symm]
        calc Bhi_K * (V_K * (C_K * E₁ * (V_Kᵀ * Bhi_K))) - 1
            = Bhi_K * (V_K * ((E₁ * C_K) * (V_Kᵀ * Bhi_K))) - 1 := by rw [hEC_comm]
          _ = Bhi_K * V_K * (E₁ * C_K) * V_Kᵀ * Bhi_K - 1 := by simp only [Matrix.mul_assoc]
      · have h1Z : 1 + Z = Bhi_K * V_K * (E₁ * C_K) * V_Kᵀ * Bhi_K := by
          dsimp only [Z]; abel
        rw [h1Z]
        calc (U_K * E_K * V_Kᵀ * Bh_K) * (Bhi_K * V_K * (E₁ * C_K) * V_Kᵀ * Bhi_K)
            = U_K * E_K * V_Kᵀ * (Bh_K * Bhi_K) * V_K * (E₁ * C_K) * V_Kᵀ * Bhi_K := by
              simp only [Matrix.mul_assoc]
          _ = U_K * E_K * (V_Kᵀ * V_K) * (E₁ * C_K) * V_Kᵀ * Bhi_K := by
              rw [hBh_inv, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = U_K * (E_K * (E₁ * C_K)) * V_Kᵀ * Bhi_K := by
              rw [hVtV, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = (U_K * S_K * V_Kᵀ) * Bhi_K := by rw [hES]
          _ = (A.map (algebraMap ℝ K) * Bh_K) * Bhi_K := by rw [← hA_svd]
          _ = A.map (algebraMap ℝ K) := by rw [Matrix.mul_assoc, hBh_inv, Matrix.mul_one]

/-- **Proposition 5.1 (Part 1) of `arXiv:2502.10336`**: For `B ∈ Sym^2_{++}(ℝ^k)` (`hB : B.PosDef`)
and `A ∈ ℝ^{n × k}` (`k ≤ n`) such that `A * posDefSqrt hB` has strictly positive, distinct
singular values in a full SVD `D`, the real stationary points of `δ_A` on `V_B(k, n)` are
precisely the `2^k` matrices `D.U * signRectMatrix n ℝ ε * D.Vᵀ * posDefSqrt hB`
(`ε : Fin k → Bool`). -/
theorem stiefel_real_stationary_points {k n : ℕ} (hk : k ≤ n)
    {B : Matrix (Fin k) (Fin k) ℝ} (hB : B.PosDef)
    {A : Matrix (Fin n) (Fin k) ℝ} {D : Matrix.FullSVD n k}
    (hD : D.IsFullSVD (A * posDefSqrt hB))
    (hc_pos : ∀ i : Fin k,
      0 < D.s ⟨i.1, Nat.lt_min.2 ⟨Nat.lt_of_lt_of_le i.2 hk, i.2⟩⟩)
    (hc_inj : Function.Injective fun i : Fin k ↦
      D.s ⟨i.1, Nat.lt_min.2 ⟨Nat.lt_of_lt_of_le i.2 hk, i.2⟩⟩)
    (X : Matrix (Fin n) (Fin k) ℝ) :
    X ∈ realStationaryPoints (stiefelVariety B) A ↔
      ∃ ε : Fin k → Bool,
        X = D.U * signRectMatrix n ℝ ε * D.Vᵀ * posDefSqrt hB := by
  have h := stiefel_stationary_points_of_fullSVD (K := ℝ) hk hB hD hc_pos hc_inj X
  have hA_id : A.map (algebraMap ℝ ℝ) = A := by ext i j; simp
  have hB_id : B.map (algebraMap ℝ ℝ) = B := by ext i j; simp
  rw [hA_id, hB_id] at h
  rw [realStationaryPoints_def, Set.mem_ofPred_eq, stiefelVariety_realLocus_iff, h]
  refine ⟨?_, ?_⟩
  · rintro ⟨ε, rfl⟩; refine ⟨ε, ?_⟩; ext i j; simp
  · rintro ⟨ε, rfl⟩; refine ⟨ε, ?_⟩; ext i j; simp

/-- **Proposition 5.1 (Part 2) of `arXiv:2502.10336`**: The number of distinct real stationary
points of `δ_A` on `V_B(k, n)` is `2^k`. -/
theorem stiefel_real_stationary_points_card {k n : ℕ} (hk : k ≤ n)
    {B : Matrix (Fin k) (Fin k) ℝ} (hB : B.PosDef)
    {A : Matrix (Fin n) (Fin k) ℝ} {D : Matrix.FullSVD n k}
    (hD : D.IsFullSVD (A * posDefSqrt hB))
    (hc_pos : ∀ i : Fin k,
      0 < D.s ⟨i.1, Nat.lt_min.2 ⟨Nat.lt_of_lt_of_le i.2 hk, i.2⟩⟩)
    (hc_inj : Function.Injective fun i : Fin k ↦
      D.s ⟨i.1, Nat.lt_min.2 ⟨Nat.lt_of_lt_of_le i.2 hk, i.2⟩⟩) :
    (realStationaryPoints (stiefelVariety B) A).Finite ∧
      (realStationaryPoints (stiefelVariety B) A).ncard = 2 ^ k := by
  classical
  let φ : (Fin k → Bool) → Matrix (Fin n) (Fin k) ℝ :=
    fun ε ↦ D.U * signRectMatrix n ℝ ε * D.Vᵀ * posDefSqrt hB
  have hset : realStationaryPoints (stiefelVariety B) A = Set.range φ := by
    ext X
    rw [stiefel_real_stationary_points hk hB hD hc_pos hc_inj X, Set.mem_range]
    exact ⟨fun ⟨ε, hε⟩ ↦ ⟨ε, hε.symm⟩, fun ⟨ε, hε⟩ ↦ ⟨ε, hε.symm⟩⟩
  have hUtU : D.Uᵀ * D.U = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hD.1
  have hVtV : D.Vᵀ * D.V = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin k) ℝ).mp hD.2.1
  obtain ⟨uBh, huBh⟩ := posDefSqrt_isUnit hB
  have hφ_inj : Function.Injective φ := by
    intro ε₁ ε₂ h
    have h1 : D.U * signRectMatrix n ℝ ε₁ * D.Vᵀ = D.U * signRectMatrix n ℝ ε₂ * D.Vᵀ := by
      have h' := congrArg
        (fun M : Matrix (Fin n) (Fin k) ℝ ↦ M * (↑uBh⁻¹ : Matrix (Fin k) (Fin k) ℝ)) h
      dsimp only [φ] at h'
      simp only [← huBh, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one] at h'
      simpa only [Matrix.mul_assoc] using h'
    have h2 : D.U * signRectMatrix n ℝ ε₁ = D.U * signRectMatrix n ℝ ε₂ := by
      have h' := congrArg (fun M : Matrix (Fin n) (Fin k) ℝ ↦ M * D.V) h1
      simp only [Matrix.mul_assoc, hVtV, Matrix.mul_one] at h'
      simpa only [Matrix.mul_assoc] using h'
    have h3 : signRectMatrix n ℝ ε₁ = signRectMatrix n ℝ ε₂ := by
      have h' := congrArg (fun M : Matrix (Fin n) (Fin k) ℝ ↦ D.Uᵀ * M) h2
      simp only [← Matrix.mul_assoc, hUtU, Matrix.one_mul] at h'
      simpa only [Matrix.mul_assoc] using h'
    exact signRectMatrix_injective hk h3
  rw [hset]
  refine ⟨Set.finite_range φ, ?_⟩
  rw [Set.ncard_range_of_injective hφ_inj, Nat.card_eq_fintype_card, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin]

end StationaryPoints

/-! ### 4. Theorem 5.2, Corollary 5.3, Corollary 5.4 & Counterexample -/

section StiefelEDDegreeAndNearestPoint

private theorem ringHom_map_matrix_discr_stiefel {n : ℕ} {R S : Type*}
    [CommRing R] [Nontrivial R] [CommRing S] [Nontrivial S]
    (φ : R →+* S) (M : Matrix (Fin n) (Fin n) R) :
    φ M.discr = (M.map φ).discr := by
  have hdeg_map : (Polynomial.map φ M.charpoly).natDegree = M.charpoly.natDegree := by
    rw [← Matrix.charpoly_map, Matrix.charpoly_natDegree_eq_dim, Matrix.charpoly_natDegree_eq_dim]
  rw [Matrix.discr, Matrix.discr, Matrix.charpoly_map]
  generalize M.charpoly = P at hdeg_map ⊢
  simp only [Polynomial.discr, map_mul, map_pow, map_neg, map_one, hdeg_map, RingHom.map_det]
  congr 1
  have hdet_eq : ∀ {m₁ m₂ : ℕ} (hm : m₁ = m₂) (A : Matrix (Fin m₁) (Fin m₁) S)
      (B : Matrix (Fin m₂) (Fin m₂) S),
      (∀ i j : Fin m₁, A i j = B ⟨i.1, hm ▸ i.2⟩ ⟨j.1, hm ▸ j.2⟩) → A.det = B.det := by
    intro m₁ m₂ hm A B hAB
    subst hm
    congr 1
    exact Matrix.ext hAB
  refine hdet_eq (by omega) _ _ fun i j ↦ ?_
  simp only [RingHom.mapMatrix_apply, Polynomial.sylvesterDeriv, Polynomial.sylvester,
    Matrix.map_apply, Fin.addCases]
  split_ifs with hdeg0 hdeg0' hdeg0'
  · simp
  · exact absurd (hdeg_map.trans hdeg0) hdeg0'
  · exact absurd (hdeg_map.symm.trans hdeg0') hdeg0
  · simp only [Matrix.updateRow_apply, Matrix.of_apply, Set.mem_Icc, Fin.ext_iff, Fin.val_castLT,
      Fin.val_subNat, Fin.val_cast, Polynomial.coeff_map, Polynomial.coeff_derivative, hdeg_map]
    split_ifs <;> simp

/-- **Theorem 5.2 (Part 1) of `arXiv:2502.10336`**: For any `A ∈ ℝ^{n × k}` (`k ≤ n`) whose
weighted matrix `A * posDefSqrt hB` has strictly positive, distinct singular values, the complex
stationary points of `δ_A` on `V_B(k, n)^ℂ` are precisely the complexifications of the `2^k` real
stationary points. -/
theorem stiefel_complex_stationary_points {k n : ℕ} (hk : k ≤ n)
    {B : Matrix (Fin k) (Fin k) ℝ} (hB : B.PosDef)
    {A : Matrix (Fin n) (Fin k) ℝ} {D : Matrix.FullSVD n k}
    (hD : D.IsFullSVD (A * posDefSqrt hB))
    (hc_pos : ∀ i : Fin k,
      0 < D.s ⟨i.1, Nat.lt_min.2 ⟨Nat.lt_of_lt_of_le i.2 hk, i.2⟩⟩)
    (hc_inj : Function.Injective fun i : Fin k ↦
      D.s ⟨i.1, Nat.lt_min.2 ⟨Nat.lt_of_lt_of_le i.2 hk, i.2⟩⟩)
    (X : Matrix (Fin n) (Fin k) ℂ) :
    X ∈ complexStationaryPoints (stiefelVariety B) A ↔
      ∃ ε : Fin k → Bool,
        X = (D.U * signRectMatrix n ℝ ε * D.Vᵀ * posDefSqrt hB).map (algebraMap ℝ ℂ) := by
  rw [complexStationaryPoints_def, Set.mem_ofPred_eq, stiefelVariety_complexLocus_iff]
  exact stiefel_stationary_points_of_fullSVD (K := ℂ) hk hB hD hc_pos hc_inj X

private theorem fullSVD_gram_eq_conj_diagonal {k n : ℕ} (hk : k ≤ n)
    {M : Matrix (Fin n) (Fin k) ℝ} {D : Matrix.FullSVD n k} (hD : D.IsFullSVD M) :
    let c : Fin k → ℝ := fun i ↦ D.s ⟨i.1, Nat.lt_min.2 ⟨Nat.lt_of_lt_of_le i.2 hk, i.2⟩⟩
    Mᵀ * M = D.V * Matrix.diagonal (fun i ↦ c i ^ 2) * D.Vᵀ := by
  intro c
  have hUtU : D.Uᵀ * D.U = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hD.1
  have hStS : D.sigmaMatrixᵀ * D.sigmaMatrix = Matrix.diagonal (fun i : Fin k ↦ c i ^ 2) := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.FullSVD.sigmaMatrix_apply,
      Matrix.diagonal_apply, c]
    rw [Finset.sum_eq_single ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩]
    · by_cases hij : i = j
      · subst hij; simp [sq]
      · have hne : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
        simp [hij, hne]
    · intro r _ hr
      have hne : r.1 ≠ i.1 := fun h ↦ hr (Fin.ext h)
      simp [hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  calc Mᵀ * M = (D.U * D.sigmaMatrix * D.Vᵀ)ᵀ * (D.U * D.sigmaMatrix * D.Vᵀ) := by
        rw [hD.2.2.2.2, Matrix.FullSVD.eval_def]
    _ = D.V * D.sigmaMatrixᵀ * (D.Uᵀ * D.U) * D.sigmaMatrix * D.Vᵀ := by
        rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
        simp only [Matrix.mul_assoc]
    _ = D.V * (D.sigmaMatrixᵀ * D.sigmaMatrix) * D.Vᵀ := by
        rw [hUtU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = D.V * Matrix.diagonal (fun i ↦ c i ^ 2) * D.Vᵀ := by rw [hStS]

/-- Zariski-generic ED degree witness for `stiefelVariety B` (`HasZariskiGenericEDDegree`). -/
theorem stiefel_hasZariskiGenericEDDegree {k n : ℕ} (hk : k ≤ n)
    {B : Matrix (Fin k) (Fin k) ℝ} (hB : B.PosDef) :
    HasZariskiGenericEDDegree (stiefelVariety (n := n) B) (2 ^ k) := by
  classical
  let Bh : Matrix (Fin k) (Fin k) ℝ := posDefSqrt hB
  let M_gen : Matrix (Fin n) (Fin k) (MvPolynomial (Fin n × Fin k) ℝ) :=
    (Matrix.of fun (r : Fin n) (c : Fin k) ↦ MvPolynomial.X (r, c)) * Bh.map MvPolynomial.C
  let G_gen : Matrix (Fin k) (Fin k) (MvPolynomial (Fin n × Fin k) ℝ) := M_genᵀ * M_gen
  refine ⟨G_gen.det * G_gen.discr, ?_, ?_⟩
  · intro hg0
    obtain ⟨uBh, huBh⟩ := posDefSqrt_isUnit hB
    let S₀ : Matrix (Fin n) (Fin k) ℝ :=
      Matrix.of fun (r : Fin n) (c : Fin k) ↦ if r.1 = c.1 then (c.1 + 1 : ℝ) else 0
    let A₀ : Matrix (Fin n) (Fin k) ℝ := S₀ * (↑uBh⁻¹ : Matrix (Fin k) (Fin k) ℝ)
    have hev_M : M_gen.map (MvPolynomial.eval (fun q : Fin n × Fin k ↦ A₀ q.1 q.2)) = S₀ := by
      have h1 : M_gen.map (MvPolynomial.eval (fun q : Fin n × Fin k ↦ A₀ q.1 q.2)) =
          A₀ * Bh := by
        dsimp only [M_gen]
        rw [Matrix.map_mul]
        congr 1
        · ext r c; simp
        · ext r c; simp
      rw [h1]
      dsimp only [A₀, Bh]
      calc (S₀ * (↑uBh⁻¹ : Matrix (Fin k) (Fin k) ℝ)) * posDefSqrt hB
          = S₀ * ((↑uBh⁻¹ : Matrix (Fin k) (Fin k) ℝ) * ↑uBh) := by
            rw [huBh]; simp only [Matrix.mul_assoc]
        _ = S₀ := by rw [Units.inv_mul, Matrix.mul_one]
    have hev_G : G_gen.map (MvPolynomial.eval (fun q : Fin n × Fin k ↦ A₀ q.1 q.2)) =
        Matrix.diagonal (fun i : Fin k ↦ ((i.1 + 1 : ℝ)) ^ 2) := by
      dsimp only [G_gen]
      rw [Matrix.map_mul, Matrix.transpose_map, hev_M]
      ext i j
      simp only [S₀, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
        Matrix.diagonal_apply]
      rw [Finset.sum_eq_single ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩]
      · simp only [↓reduceIte]
        by_cases hij : i = j
        · subst hij; simp; ring
        · have hne : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
          simp [hij, hne]
      · intro r _ hr
        have hne : r.1 ≠ i.1 := fun h ↦ hr (Fin.ext h)
        simp [hne]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    have hg_ev := congrArg (MvPolynomial.eval (fun q : Fin n × Fin k ↦ A₀ q.1 q.2)) hg0
    have hdet_ev0 : MvPolynomial.eval (fun q : Fin n × Fin k ↦ A₀ q.1 q.2) G_gen.det =
        (G_gen.map (MvPolynomial.eval (fun q : Fin n × Fin k ↦ A₀ q.1 q.2))).det :=
      RingHom.map_det _ G_gen
    rw [map_mul, map_zero, hdet_ev0, ringHom_map_matrix_discr_stiefel, hev_G,
      Matrix.det_diagonal] at hg_ev
    rcases mul_eq_zero.1 hg_ev with hdet0 | hdiscr0
    · obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.1 hdet0
      have hpos : (0 : ℝ) < ((i.1 + 1 : ℝ)) ^ 2 := by positivity
      exact (ne_of_gt hpos) hi
    · rcases Nat.eq_zero_or_pos k with hk0 | hkpos
      · subst hk0
        have hchar1 : (Matrix.diagonal (fun i : Fin 0 ↦ ((i.1 + 1 : ℝ)) ^ 2)).charpoly = 1 := by
          rw [Matrix.charpoly_diagonal, Finset.univ_eq_empty, Finset.prod_empty]
        rw [Matrix.discr, hchar1] at hdiscr0
        simp [Polynomial.discr, Polynomial.sylvesterDeriv] at hdiscr0
      · have hsep :
            (Matrix.diagonal (fun i : Fin k ↦ ((i.1 + 1 : ℝ)) ^ 2)).charpoly.Separable := by
          rw [Matrix.charpoly_diagonal, Polynomial.separable_prod_X_sub_C_iff]
          intro i j hij
          have hsq : ((i.1 + 1 : ℝ)) ^ 2 = ((j.1 + 1 : ℝ)) ^ 2 := by simpa using hij
          have habs : |(i.1 + 1 : ℝ)| = |(j.1 + 1 : ℝ)| :=
            (sq_eq_sq_iff_abs_eq_abs ((i.1 + 1 : ℝ)) ((j.1 + 1 : ℝ))).1 hsq
          rw [abs_of_pos (by positivity), abs_of_pos (by positivity)] at habs
          have hnat : i.1 = j.1 := by exact_mod_cast (add_right_cancel habs)
          exact Fin.ext hnat
        have hdeg :
            0 < (Matrix.diagonal (fun i : Fin k ↦ ((i.1 + 1 : ℝ)) ^ 2)).charpoly.degree := by
          rw [Polynomial.degree_eq_natDegree (Matrix.charpoly_monic _).ne_zero,
            Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
          exact Nat.cast_pos.2 hkpos
        have hres := Polynomial.resultant_deriv hdeg
        have hcop : IsUnit (Polynomial.resultant
            (Matrix.diagonal (fun i : Fin k ↦ ((i.1 + 1 : ℝ)) ^ 2)).charpoly
            (Matrix.diagonal (fun i : Fin k ↦ ((i.1 + 1 : ℝ)) ^ 2)).charpoly.derivative) :=
          (Polynomial.isUnit_resultant_iff_isCoprime (Matrix.charpoly_monic _)).2 hsep
        change (Matrix.diagonal (fun i : Fin k ↦ ((i.1 + 1 : ℝ)) ^ 2)).charpoly.discr = 0
          at hdiscr0
        rw [Polynomial.natDegree_derivative, hres, hdiscr0, mul_zero, isUnit_zero_iff] at hcop
        exact zero_ne_one hcop
  · intro A hA_ne
    let M : Matrix (Fin n) (Fin k) ℝ := A * Bh
    let G : Matrix (Fin k) (Fin k) ℝ := Mᵀ * M
    have hev_M : M_gen.map (MvPolynomial.eval (fun q : Fin n × Fin k ↦ A q.1 q.2)) = M := by
      change M_gen.map (MvPolynomial.eval (fun q : Fin n × Fin k ↦ A q.1 q.2)) = A * Bh
      dsimp only [M_gen]
      rw [Matrix.map_mul]
      congr 1 <;> (ext r c; simp)
    have hev_G : G_gen.map (MvPolynomial.eval (fun q : Fin n × Fin k ↦ A q.1 q.2)) = G := by
      change G_gen.map (MvPolynomial.eval (fun q : Fin n × Fin k ↦ A q.1 q.2)) = Mᵀ * M
      dsimp only [G_gen]
      rw [Matrix.map_mul, Matrix.transpose_map, hev_M]
    have hprod_ne : G.det * G.discr ≠ 0 := by
      have hdet_ev1 : MvPolynomial.eval (fun q : Fin n × Fin k ↦ A q.1 q.2) G_gen.det =
          (G_gen.map (MvPolynomial.eval (fun q : Fin n × Fin k ↦ A q.1 q.2))).det :=
        RingHom.map_det _ G_gen
      have hg_ev : MvPolynomial.eval (fun q : Fin n × Fin k ↦ A q.1 q.2)
          (G_gen.det * G_gen.discr) = G.det * G.discr := by
        rw [map_mul, hdet_ev1, ringHom_map_matrix_discr_stiefel, hev_G]
      rwa [← hg_ev]
    have hdet_ne : G.det ≠ 0 := (mul_ne_zero_iff.1 hprod_ne).1
    have hdiscr_ne : G.discr ≠ 0 := (mul_ne_zero_iff.1 hprod_ne).2
    obtain ⟨D, hD⟩ := Matrix.exists_fullSVD M
    let c : Fin k → ℝ := fun i ↦ D.s ⟨i.1, Nat.lt_min.2 ⟨Nat.lt_of_lt_of_le i.2 hk, i.2⟩⟩
    have hG_diag : G = D.V * Matrix.diagonal (fun i ↦ c i ^ 2) * D.Vᵀ :=
      fullSVD_gram_eq_conj_diagonal hk hD
    have hVtV : D.Vᵀ * D.V = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin k) ℝ).mp hD.2.1
    have hG_char : G.charpoly = ∏ i : Fin k, (Polynomial.X - Polynomial.C (c i ^ 2)) := by
      have hassoc : G = D.V * (Matrix.diagonal (fun i ↦ c i ^ 2) * D.Vᵀ) := by
        rw [hG_diag, Matrix.mul_assoc]
      rw [hassoc, Matrix.charpoly_mul_comm, Matrix.mul_assoc, hVtV, Matrix.mul_one,
        Matrix.charpoly_diagonal]
    have hc_pos : ∀ i : Fin k, 0 < c i := by
      intro i
      have hG_det : G.det = ∏ j : Fin k, c j ^ 2 := by
        rw [hG_diag, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
          Matrix.det_diagonal]
        have hvv := congrArg Matrix.det ((Matrix.mem_orthogonalGroup_iff (Fin k) ℝ).mp hD.2.1)
        rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at hvv
        calc D.V.det * (∏ j : Fin k, c j ^ 2) * D.V.det
            = (D.V.det * D.V.det) * (∏ j : Fin k, c j ^ 2) := by ring
          _ = ∏ j : Fin k, c j ^ 2 := by rw [hvv, one_mul]
      have hne0 : c i ≠ 0 := by
        intro h0
        have hp0 : ∏ j : Fin k, c j ^ 2 = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i) (by simp [h0])
        exact hdet_ne (hG_det.trans hp0)
      exact lt_of_le_of_ne (hD.2.2.1 _) hne0.symm
    have hc_inj : Function.Injective c := by
      rcases Nat.eq_zero_or_pos k with hk0 | hkpos
      · subst hk0; intro i; exact Fin.elim0 i
      · have hdeg : 0 < G.charpoly.degree := by
          rw [Polynomial.degree_eq_natDegree (Matrix.charpoly_monic _).ne_zero,
            Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
          exact Nat.cast_pos.2 hkpos
        have hres := Polynomial.resultant_deriv hdeg
        have hlc : G.charpoly.leadingCoeff = 1 := Matrix.charpoly_monic _
        have hunit : IsUnit (Polynomial.resultant G.charpoly G.charpoly.derivative) := by
          rw [Polynomial.natDegree_derivative, hres, hlc, mul_one]
          exact IsUnit.mul (IsUnit.pow _ isUnit_neg_one) (Ne.isUnit hdiscr_ne)
        have hsep : G.charpoly.Separable :=
          (Polynomial.isUnit_resultant_iff_isCoprime (Matrix.charpoly_monic _)).1 hunit
        rw [hG_char, Polynomial.separable_prod_X_sub_C_iff] at hsep
        intro i j hij
        exact hsep (congrArg (fun x : ℝ ↦ x ^ 2) hij)
    let mapℂ : Matrix (Fin n) (Fin k) ℝ → Matrix (Fin n) (Fin k) ℂ :=
      fun X ↦ X.map (algebraMap ℝ ℂ)
    have hmap_inj : Function.Injective mapℂ := by
      intro X₁ X₂ h
      ext r s
      exact (algebraMap ℝ ℂ).injective (congrFun (congrFun h r) s)
    have himg : complexStationaryPoints (stiefelVariety B) A =
        mapℂ '' realStationaryPoints (stiefelVariety B) A := by
      ext X
      rw [stiefel_complex_stationary_points hk hB hD hc_pos hc_inj]
      simp only [Set.mem_image, stiefel_real_stationary_points hk hB hD hc_pos hc_inj]
      constructor
      · rintro ⟨ε, rfl⟩; exact ⟨_, ⟨ε, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨ε, rfl⟩, rfl⟩; exact ⟨ε, rfl⟩
    obtain ⟨hfin, hcard⟩ := stiefel_real_stationary_points_card hk hB hD hc_pos hc_inj
    rw [himg]
    exact ⟨hfin.image mapℂ, (Set.ncard_image_of_injective _ hmap_inj).trans hcard⟩

/-- **Theorem 5.2 (Part 2) of `arXiv:2502.10336`**: For `k ≤ n` and `B ∈ Sym^2_{++}(ℝ^k)`
(`hB : B.PosDef`), `ED(V_B(k, n)) = 2^k`. -/
theorem stiefel_edDegree {k n : ℕ} (hk : k ≤ n)
    {B : Matrix (Fin k) (Fin k) ℝ} (hB : B.PosDef) :
    edDegree (stiefelVariety (n := n) B) = 2 ^ k :=
  edDegree_eq_of_hasZariskiGenericEDDegree (stiefel_hasZariskiGenericEDDegree hk hB)

private theorem posDef_one_real (n : ℕ) : (1 : Matrix (Fin n) (Fin n) ℝ).PosDef := by
  refine ⟨Matrix.isHermitian_one, fun x hx ↦ ?_⟩
  have hex : ∃ i : Fin n, x i ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hx (Finsupp.ext hall)
  obtain ⟨i, hi⟩ := hex
  have hsum : (x.sum fun i xi ↦ x.sum fun j xj ↦
      star xi * (1 : Matrix (Fin n) (Fin n) ℝ) i j * xj) =
      ∑ j : Fin n, x j * x j := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hba; simp [Ne.symm hba]
    · intro hm; exact absurd (Finset.mem_univ a) hm
  rw [hsum]
  exact Finset.sum_pos' (fun j _ ↦ mul_self_nonneg (x j)) ⟨i, Finset.mem_univ i, mul_self_pos.2 hi⟩

/-- Special case `k = n, B = I_n` of Theorem 5.2 (`arXiv:2502.10336`, Section 5):
`ED(O_n(ℝ)) = 2^n`. -/
theorem orthogonalGroup_edDegree (n : ℕ) :
    edDegree (stiefelVariety (n := n) (1 : Matrix (Fin n) (Fin n) ℝ)) = 2 ^ n :=
  stiefel_edDegree (le_refl n) (posDef_one_real n)

/-- Special case `k = 1, B = I_1` of Theorem 5.2 (`arXiv:2502.10336`, Section 5):
`ED(𝕊^{n-1}) = 2` for `1 ≤ n`. -/
theorem sphere_edDegree {n : ℕ} (hn : 1 ≤ n) :
    edDegree (stiefelVariety (n := n) (1 : Matrix (Fin 1) (Fin 1) ℝ)) = 2 := by
  simpa using stiefel_edDegree hn (posDef_one_real 1)

/-- **Corollary 5.3 of `arXiv:2502.10336`**: For `A ∈ ℝ^{n × k}` (`k ≤ n`) such that
`A * posDefSqrt hB` has strictly positive, distinct singular values, every complex stationary
point of `δ_A : V_B(k, n)^ℂ → ℂ` is real. -/
theorem stiefel_stationary_points_real {k n : ℕ} (hk : k ≤ n)
    {B : Matrix (Fin k) (Fin k) ℝ} (hB : B.PosDef)
    {A : Matrix (Fin n) (Fin k) ℝ} {D : Matrix.FullSVD n k}
    (hD : D.IsFullSVD (A * posDefSqrt hB))
    (hc_pos : ∀ i : Fin k,
      0 < D.s ⟨i.1, Nat.lt_min.2 ⟨Nat.lt_of_lt_of_le i.2 hk, i.2⟩⟩)
    (hc_inj : Function.Injective fun i : Fin k ↦
      D.s ⟨i.1, Nat.lt_min.2 ⟨Nat.lt_of_lt_of_le i.2 hk, i.2⟩⟩) :
    complexStationaryPoints (stiefelVariety B) A ⊆
      (fun M : Matrix (Fin n) (Fin k) ℝ ↦ M.map (algebraMap ℝ ℂ)) ''
        (stiefelVariety B).realLocus := by
  intro X hX
  rw [stiefel_complex_stationary_points hk hB hD hc_pos hc_inj] at hX
  obtain ⟨ε, rfl⟩ := hX
  refine ⟨D.U * signRectMatrix n ℝ ε * D.Vᵀ * posDefSqrt hB, ?_, rfl⟩
  have hreal := (stiefel_real_stationary_points hk hB hD hc_pos hc_inj
    (D.U * signRectMatrix n ℝ ε * D.Vᵀ * posDefSqrt hB)).2 ⟨ε, rfl⟩
  exact hreal.1

/-- **Corollary 5.4 of `arXiv:2502.10336` (Nearest point on a Stiefel manifold)**:
Let `B ∈ Sym^2_{++}(ℝ^k)` (`hB : B.PosDef`) and `A ∈ ℝ^{n × k}` (`k ≤ n`) be such that
`A * posDefSqrt hB = D.U * D.sigmaMatrix * D.Vᵀ` has strictly positive leading `k` singular
values. Then `X_* = D.U * [I_k; 0] * D.Vᵀ * posDefSqrt hB` is the unique global minimizer of
`‖A - X‖²` (`frobeniusSq (A - X)`) over `X ∈ (stiefelVariety B).realLocus`. -/
theorem stiefel_nearest_point {k n : ℕ} (hk : k ≤ n)
    {B : Matrix (Fin k) (Fin k) ℝ} (hB : B.PosDef)
    {A : Matrix (Fin n) (Fin k) ℝ} {D : Matrix.FullSVD n k}
    (hD : D.IsFullSVD (A * posDefSqrt hB))
    (hc_pos : ∀ i : Fin k,
      0 < D.s ⟨i.1, Nat.lt_min.2 ⟨Nat.lt_of_lt_of_le i.2 hk, i.2⟩⟩) :
    let X₀ := D.U * signRectMatrix n ℝ (fun _ : Fin k ↦ true) * D.Vᵀ * posDefSqrt hB
    X₀ ∈ (stiefelVariety B).realLocus ∧
      ∀ X ∈ (stiefelVariety B).realLocus,
        frobeniusSq (A - X₀) ≤ frobeniusSq (A - X) ∧
          (frobeniusSq (A - X₀) = frobeniusSq (A - X) → X = X₀) := by
  intro X₀
  set Bh : Matrix (Fin k) (Fin k) ℝ := posDefSqrt hB
  let c : Fin k → ℝ := fun i ↦ D.s ⟨i.1, Nat.lt_min.2 ⟨Nat.lt_of_lt_of_le i.2 hk, i.2⟩⟩
  let I_nk : Matrix (Fin n) (Fin k) ℝ := signRectMatrix n ℝ (fun _ : Fin k ↦ true)
  obtain ⟨uBh, huBh⟩ := posDefSqrt_isUnit hB
  have huBh' : (uBh : Matrix (Fin k) (Fin k) ℝ) = Bh := huBh
  let Bhi : Matrix (Fin k) (Fin k) ℝ := ↑uBh⁻¹
  have hBh_mul : Bh * Bh = B := posDefSqrt_mul_self hB
  have hBh_inv : Bh * Bhi = 1 := by rw [← huBh']; exact Units.mul_inv uBh
  have hBhi_Bh : Bhi * Bh = 1 := by rw [← huBh']; exact Units.inv_mul uBh
  have hBhi_symm : Bhiᵀ = Bhi := by
    have huBh_unit : IsUnit Bh := ⟨uBh, huBh'⟩
    refine huBh_unit.mul_left_cancel ?_
    calc Bh * Bhiᵀ = (Bhi * Bh)ᵀ := by rw [Matrix.transpose_mul, (posDefSqrt_isSymm hB).eq]
      _ = 1 := by rw [hBhi_Bh, Matrix.transpose_one]
      _ = Bh * Bhi := hBh_inv.symm
  have hUtU : D.Uᵀ * D.U = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hD.1
  have hUUt : D.U * D.Uᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hD.1
  have hVtV : D.Vᵀ * D.V = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin k) ℝ).mp hD.2.1
  have hVVt : D.V * D.Vᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin k) ℝ).mp hD.2.1
  have hInk_gram : I_nkᵀ * I_nk = 1 := by
    ext i j
    simp only [I_nk, signRectMatrix, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
      Matrix.one_apply, ↓reduceIte]
    rw [Finset.sum_eq_single ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩]
    · simp only [↓reduceIte]
      by_cases hij : i = j
      · subst hij; simp
      · have hne : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
        simp [hij, hne]
    · intro r _ hr
      have hne : r.1 ≠ i.1 := fun h ↦ hr (Fin.ext h)
      simp [hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hX₀_mem : X₀ ∈ (stiefelVariety B).realLocus := by
    rw [stiefelVariety_realLocus_iff]
    dsimp only [X₀]
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, (posDefSqrt_isSymm hB).eq]
    calc Bh * (D.V * (I_nkᵀ * D.Uᵀ)) * (D.U * I_nk * D.Vᵀ * Bh)
        = Bh * D.V * I_nkᵀ * (D.Uᵀ * D.U) * I_nk * D.Vᵀ * Bh := by simp only [Matrix.mul_assoc]
      _ = Bh * D.V * (I_nkᵀ * I_nk) * D.Vᵀ * Bh := by
          rw [hUtU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = Bh * (D.V * D.Vᵀ) * Bh := by rw [hInk_gram, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = B := by rw [hVVt, Matrix.mul_one, hBh_mul]
  have hdist_formula : ∀ X ∈ (stiefelVariety B).realLocus,
      frobeniusSq (A - X) =
        frobeniusSq A + B.trace -
          2 * ∑ i : Fin k, c i * (D.Uᵀ * X * Bhi * D.V) (Fin.castLE hk i) i := by
    intro X hX
    rw [stiefelVariety_realLocus_iff] at hX
    rw [frobeniusSq_sub, frobeniusSq_eq_trace_transpose_mul (X := X), hX]
    have htr : frobeniusInner A X =
        ∑ i : Fin k, c i * (D.Uᵀ * X * Bhi * D.V) (Fin.castLE hk i) i := by
      have hA_eq : A = D.U * D.sigmaMatrix * D.Vᵀ * Bhi := by
        calc A = A * (Bh * Bhi) := by rw [hBh_inv, Matrix.mul_one]
          _ = (A * Bh) * Bhi := by simp only [Matrix.mul_assoc]
          _ = D.U * D.sigmaMatrix * D.Vᵀ * Bhi := by rw [hD.2.2.2.2, Matrix.FullSVD.eval_def]
      rw [frobeniusInner_eq_trace_transpose_mul, hA_eq, Matrix.transpose_mul,
        Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hBhi_symm]
      have hcyc : ((Bhi * (D.V * (D.sigmaMatrixᵀ * D.Uᵀ))) * X).trace =
          (D.sigmaMatrixᵀ * (D.Uᵀ * X * Bhi * D.V)).trace := by
        calc ((Bhi * (D.V * (D.sigmaMatrixᵀ * D.Uᵀ))) * X).trace
            = ((Bhi * D.V) * (D.sigmaMatrixᵀ * (D.Uᵀ * X))).trace := by
              congr 1; simp only [Matrix.mul_assoc]
          _ = ((D.sigmaMatrixᵀ * (D.Uᵀ * X)) * (Bhi * D.V)).trace := Matrix.trace_mul_comm _ _
          _ = (D.sigmaMatrixᵀ * (D.Uᵀ * X * Bhi * D.V)).trace := by
              congr 1; simp only [Matrix.mul_assoc]
      rw [hcyc]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Matrix.transpose_apply, Matrix.FullSVD.sigmaMatrix_apply, c]
      rw [Finset.sum_eq_single (Fin.castLE hk i)]
      · simp
      · intro r _ hr
        have hne : r.1 ≠ i.1 := fun h ↦ hr (Fin.ext h)
        simp [hne]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [htr]
    ring
  have hY₀ : D.Uᵀ * X₀ * Bhi * D.V = I_nk := by
    dsimp only [X₀]
    calc D.Uᵀ * (D.U * I_nk * D.Vᵀ * Bh) * Bhi * D.V
        = (D.Uᵀ * D.U) * I_nk * D.Vᵀ * (Bh * Bhi) * D.V := by simp only [Matrix.mul_assoc]
      _ = I_nk * (D.Vᵀ * D.V) := by
          rw [hUtU, hBh_inv, Matrix.one_mul, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = I_nk := by rw [hVtV, Matrix.mul_one]
  refine ⟨hX₀_mem, ?_⟩
  intro X hX
  have hX_gram := (stiefelVariety_realLocus_iff B X).1 hX
  let Y : Matrix (Fin n) (Fin k) ℝ := D.Uᵀ * X * Bhi * D.V
  have hYtY : Yᵀ * Y = 1 := by
    dsimp only [Y]
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, hBhi_symm]
    calc D.Vᵀ * (Bhi * (Xᵀ * D.U)) * (D.Uᵀ * X * Bhi * D.V)
        = D.Vᵀ * Bhi * (Xᵀ * (D.U * D.Uᵀ) * X) * Bhi * D.V := by simp only [Matrix.mul_assoc]
      _ = D.Vᵀ * (Bhi * B * Bhi) * D.V := by
          rw [hUUt, Matrix.mul_one, hX_gram]; simp only [Matrix.mul_assoc]
      _ = D.Vᵀ * ((Bhi * Bh) * (Bh * Bhi)) * D.V := by
          rw [← hBh_mul]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hBhi_Bh, hBh_inv, Matrix.one_mul, Matrix.mul_one, hVtV]
  have hcol_norm : ∀ i : Fin k, ∑ r : Fin n, Y r i ^ 2 = 1 := by
    intro i
    have hii := congrFun (congrFun hYtY i) i
    simpa [Matrix.mul_apply, sq] using hii
  have hdiag_le : ∀ i : Fin k, Y (Fin.castLE hk i) i ≤ 1 := by
    intro i
    have hsq_le : Y (Fin.castLE hk i) i ^ 2 ≤ 1 := by
      rw [← hcol_norm i]
      exact Finset.single_le_sum (fun r _ ↦ sq_nonneg (Y r i)) (Finset.mem_univ _)
    nlinarith [sq_nonneg (Y (Fin.castLE hk i) i - 1)]
  have hY₀_diag : ∀ i : Fin k, (D.Uᵀ * X₀ * Bhi * D.V) (Fin.castLE hk i) i = 1 := by
    intro i; rw [hY₀]; simp [I_nk, signRectMatrix]
  have hsum_le : ∑ i : Fin k, c i * Y (Fin.castLE hk i) i ≤
      ∑ i : Fin k, c i * (D.Uᵀ * X₀ * Bhi * D.V) (Fin.castLE hk i) i := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [hY₀_diag i, mul_one]
    exact mul_le_of_le_one_right (le_of_lt (hc_pos i)) (hdiag_le i)
  refine ⟨by rw [hdist_formula X₀ hX₀_mem, hdist_formula X hX]; linarith, ?_⟩
  intro heq
  rw [hdist_formula X₀ hX₀_mem, hdist_formula X hX] at heq
  have hsum_eq : ∑ i : Fin k, c i * Y (Fin.castLE hk i) i =
      ∑ i : Fin k, c i * (D.Uᵀ * X₀ * Bhi * D.V) (Fin.castLE hk i) i := by linarith
  have hterm_eq : ∀ i : Fin k, c i * Y (Fin.castLE hk i) i = c i * 1 := by
    have hall := (Finset.sum_eq_sum_iff_of_le (fun i _ ↦ ?_)).1 hsum_eq
    · intro i
      have hi := hall i (Finset.mem_univ i)
      rwa [hY₀_diag i] at hi
    · rw [hY₀_diag i, mul_one]
      exact mul_le_of_le_one_right (le_of_lt (hc_pos i)) (hdiag_le i)
  have hY_diag1 : ∀ i : Fin k, Y (Fin.castLE hk i) i = 1 := fun i ↦
    mul_left_cancel₀ (ne_of_gt (hc_pos i)) (hterm_eq i)
  have hY_eq_Ink : Y = I_nk := by
    ext r i
    by_cases hr : r = Fin.castLE hk i
    · subst hr; rw [hY_diag1 i]; simp [I_nk, signRectMatrix]
    · have hrest : ∑ s ∈ Finset.univ.erase (Fin.castLE hk i), Y s i ^ 2 = 0 := by
        have hadd := Finset.add_sum_erase Finset.univ (fun s : Fin n ↦ Y s i ^ 2)
          (Finset.mem_univ (Fin.castLE hk i))
        rw [hcol_norm i, hY_diag1 i, one_pow] at hadd
        linarith
      have hsq0 := (Finset.sum_eq_zero_iff_of_nonneg (fun s _ ↦ sq_nonneg (Y s i))).1 hrest r
        (Finset.mem_erase.2 ⟨hr, Finset.mem_univ r⟩)
      rw [sq_eq_zero_iff.1 hsq0]
      have hne : r.1 ≠ i.1 := fun h ↦ hr (Fin.ext h)
      simp [I_nk, signRectMatrix, hne]
  calc X = (D.U * D.Uᵀ) * X * (Bhi * Bh) := by
        rw [hUUt, hBhi_Bh, Matrix.one_mul, Matrix.mul_one]
    _ = (D.U * D.Uᵀ) * X * Bhi * (D.V * D.Vᵀ) * Bh := by
        rw [hVVt, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = D.U * Y * D.Vᵀ * Bh := by
        dsimp only [Y]; simp only [Matrix.mul_assoc]
    _ = X₀ := by rw [hY_eq_Ink]

private theorem posDef_diag41 : (Matrix.diagonal (![4, 1] : Fin 2 → ℝ)).PosDef := by
  refine ⟨Matrix.isHermitian_diagonal _, fun x hx ↦ ?_⟩
  have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
    by_contra hall; push Not at hall
    exact hx (Finsupp.ext fun i ↦ by fin_cases i <;> [exact hall.1; exact hall.2])
  have hsum : (x.sum fun i xi ↦ x.sum fun j xj ↦
      star xi * Matrix.diagonal (![4, 1] : Fin 2 → ℝ) i j * xj) =
      4 * (x 0 * x 0) + 1 * (x 1 * x 1) := by
    simp [Finsupp.sum_fintype, Fin.sum_univ_two, mul_assoc]; ring
  rw [hsum]
  rcases hne with h0 | h1
  · linarith [mul_self_pos.2 h0, mul_self_nonneg (x 1)]
  · linarith [mul_self_nonneg (x 0), mul_self_pos.2 h1]

private theorem swap2_mem_orthogonalGroup :
    (Matrix.of fun i j : Fin 2 ↦ if i ≠ j then (1 : ℝ) else 0) ∈
      Matrix.orthogonalGroup (Fin 2) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private theorem posDefSqrt_diag41 (hB : (Matrix.diagonal (![4, 1] : Fin 2 → ℝ)).PosDef) :
    posDefSqrt hB = Matrix.diagonal ![2, 1] := by
  set S : Matrix (Fin 2) (Fin 2) ℝ := posDefSqrt hB
  have hsymm : S 1 0 = S 0 1 := congrFun (congrFun (posDefSqrt_isSymm hB).eq 0) 1
  have hdiag_pos : ∀ i : Fin 2, 0 < S i i := by
    intro i
    let Q : Matrix (Fin 2) (Fin 2) ℝ :=
      (hB.isHermitian.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℝ)
    have hQQt : Q * Qᵀ = 1 := Unitary.coe_mul_star_self hB.isHermitian.eigenvectorUnitary
    have hrow : ∑ r : Fin 2, Q i r * Q i r = 1 := by
      simpa [Matrix.mul_apply, Matrix.transpose_apply] using congrFun (congrFun hQQt i) i
    have hex : ∃ r : Fin 2, Q i r ≠ 0 := by
      by_contra hall; push Not at hall
      have h0 : ∑ r : Fin 2, Q i r * Q i r = 0 := Finset.sum_eq_zero fun r _ ↦ by simp [hall r]
      linarith
    have hSii : S i i =
        ∑ r : Fin 2, Real.sqrt (hB.isHermitian.eigenvalues r) * (Q i r * Q i r) := by
      dsimp only [S, posDefSqrt, Q]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.sum_eq_single r]
      · simp only [↓reduceIte]; ring
      · intro s _ hsr; simp [hsr]
      · intro hm; exact absurd (Finset.mem_univ r) hm
    obtain ⟨r, hr⟩ := hex
    rw [hSii]
    exact Finset.sum_pos' (fun s _ ↦ mul_nonneg (Real.sqrt_nonneg _) (mul_self_nonneg _))
      ⟨r, Finset.mem_univ r, mul_pos (Real.sqrt_pos.2 (hB.eigenvalues_pos r)) (mul_self_pos.2 hr)⟩
  have hsq : S * S = Matrix.diagonal ![4, 1] := posDefSqrt_mul_self hB
  have h01 : S 0 0 * S 0 1 + S 0 1 * S 1 1 = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hsq 0) 1
  have h00 : S 0 0 * S 0 0 + S 0 1 * S 1 0 = 4 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hsq 0) 0
  have h11 : S 1 0 * S 0 1 + S 1 1 * S 1 1 = 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hsq 1) 1
  have hS01 : S 0 1 = 0 := by nlinarith [hdiag_pos 0, hdiag_pos 1]
  have hS10 : S 1 0 = 0 := hsymm.trans hS01
  have hS00 : S 0 0 = 2 := by nlinarith [hdiag_pos 0]
  have hS11 : S 1 1 = 1 := by nlinarith [hdiag_pos 1]
  ext i j; fin_cases i <;> fin_cases j <;> simp [hS00, hS01, hS10, hS11]

/-- **Counterexample for Proposition 5.1 / Corollary 5.4 using SVD of `A Q` instead of
`A B^{1/2}`**: For `k = n = 2`, `B = diag(4, 1) ∈ Sym^2_{++}(ℝ^2)` (`Q = I_2`, `b_1 = 4 > b_2 = 1`),
and `A = [[0, 3], [1, 0]] = I_2 diag(3, 1) Vᵀ` with `V = [[0, 1], [1, 0]] ∈ O_2(ℝ)` (singular
values `a_1 = 3 > a_2 = 1 > 0` satisfying `√b_1 a_1 = 6 ≠ 1 = √b_2 a_2`), none of the matrices
`X_ε = I_2 diag(2 ε_1, ε_2) Vᵀ` (`ε_1, ε_2 ∈ {-1, 1}`) satisfies `X_εᵀ X_ε = B`
(since `X_εᵀ X_ε = diag(1, 4) ≠ diag(4, 1)`). -/
theorem stiefel_svd_formula_counterexample :
    let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![4, 1]
    let V : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j : Fin 2 ↦ if i ≠ j then (1 : ℝ) else 0
    let A : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 1 then (3 : ℝ) else if i = 1 ∧ j = 0 then 1 else 0
    B.PosDef ∧
      V ∈ Matrix.orthogonalGroup (Fin 2) ℝ ∧
      A * (1 : Matrix (Fin 2) (Fin 2) ℝ) =
        (1 : Matrix (Fin 2) (Fin 2) ℝ) * Matrix.diagonal ![3, 1] * Vᵀ ∧
      Real.sqrt (B 0 0) * 3 ≠ Real.sqrt (B 1 1) * 1 ∧
      ∀ ε : Fin 2 → Bool,
        let X_ε := (1 : Matrix (Fin 2) (Fin 2) ℝ) *
          Matrix.diagonal (fun i : Fin 2 ↦
            (if ε i then (1 : ℝ) else -1) * ![Real.sqrt (B 0 0), Real.sqrt (B 1 1)] i) * Vᵀ
        X_ε ∉ (stiefelVariety B).realLocus := by
  intro B V A
  have hsqrt4 : Real.sqrt (B 0 0) = 2 := by
    simp only [B, Matrix.diagonal_apply_eq, Matrix.cons_val_zero]
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsqrt1 : Real.sqrt (B 1 1) = 1 := by
    simp only [B, Matrix.diagonal_apply_eq, Matrix.cons_val_one, Matrix.cons_val_zero]
    exact Real.sqrt_one
  refine ⟨posDef_diag41, swap2_mem_orthogonalGroup, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [A, V, Matrix.mul_apply, Fin.sum_univ_two]
  · rw [hsqrt4, hsqrt1]; norm_num
  · intro ε X_ε hmem
    rw [stiefelVariety_realLocus_iff] at hmem
    have h00 := congrFun (congrFun hmem (0 : Fin 2)) (0 : Fin 2)
    simp only [X_ε, B, V, Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply,
      Matrix.of_apply, Fin.sum_univ_two, Matrix.cons_val_zero] at h00
    cases h1 : ε 1 <;> simp [h1] at h00

/-- The counterexample `(B, A)` in `stiefel_svd_formula_counterexample` is generic in the sense of
Proposition 5.1 and Theorem 5.2: `B = diag(4, 1)` is positive definite, `A * posDefSqrt hB` admits
a full SVD with strictly positive, distinct singular values `3 > 2 > 0`, and its Gram matrix has
positive determinant and separable characteristic polynomial. -/
theorem stiefel_svd_formula_counterexample_isGeneric :
    let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![4, 1]
    let A : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 1 then (3 : ℝ) else if i = 1 ∧ j = 0 then 1 else 0
    ∃ (hB : B.PosDef) (D : Matrix.FullSVD 2 2),
      D.IsFullSVD (A * posDefSqrt hB) ∧
      (∀ i : Fin 2, 0 < D.s ⟨i.1, Nat.lt_min.2 ⟨Nat.lt_of_lt_of_le i.2 (le_refl 2), i.2⟩⟩) ∧
      Function.Injective (fun i : Fin 2 ↦
        D.s ⟨i.1, Nat.lt_min.2 ⟨Nat.lt_of_lt_of_le i.2 (le_refl 2), i.2⟩⟩) ∧
      0 < ((A * posDefSqrt hB)ᵀ * (A * posDefSqrt hB)).det ∧
      ((A * posDefSqrt hB)ᵀ * (A * posDefSqrt hB)).charpoly.Separable := by
  intro B A
  let V : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j : Fin 2 ↦ if i ≠ j then (1 : ℝ) else 0
  let D : Matrix.FullSVD 2 2 := ⟨1, fun i ↦ if i.1 = 0 then (3 : ℝ) else 2, V⟩
  have hB : B.PosDef := posDef_diag41
  have hBh : posDefSqrt hB = Matrix.diagonal ![2, 1] := posDefSqrt_diag41 hB
  have hG : (A * posDefSqrt hB)ᵀ * (A * posDefSqrt hB) = Matrix.diagonal ![4, 9] := by
    rw [hBh]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  refine ⟨hB, D, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Matrix.FullSVD.isFullSVD_iff, hBh]
    refine ⟨OneMemClass.one_mem _, swap2_mem_orthogonalGroup, ?_, ?_, ?_⟩
    · intro i; fin_cases i <;> norm_num [D]
    · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [D]; norm_num
    · rw [Matrix.FullSVD.eval_def]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [A, D, V, Matrix.mul_apply, Matrix.FullSVD.sigmaMatrix_apply, Fin.sum_univ_two]
  · intro i; fin_cases i <;> norm_num [D]
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [D]
  · rw [hG, Matrix.det_diagonal, Fin.prod_univ_two]; norm_num
  · rw [hG, Matrix.charpoly_diagonal, Polynomial.separable_prod_X_sub_C_iff]
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all

/-- Non-degenerate joint-hypothesis witness for `k = 2, n = 3` and non-scalar positive definite
`B = diag(4, 1)`: `A * posDefSqrt hB` has strictly positive, distinct singular values `3 > 2 > 0`,
instantiating `stiefel_real_stationary_points_card` (`ncard = 4`) and `stiefel_nearest_point`. -/
theorem stiefel_nondegenerate_witness :
    let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![4, 1]
    let A : Matrix (Fin 3) (Fin 2) ℝ :=
      Matrix.of fun i j ↦
        if i.1 = 0 ∧ j.1 = 1 then (3 : ℝ) else if i.1 = 1 ∧ j.1 = 0 then 1 else 0
    ∃ (hB : B.PosDef) (D : Matrix.FullSVD 3 2),
      D.IsFullSVD (A * posDefSqrt hB) ∧
      (∀ i : Fin 2, 0 < D.s ⟨i.1, Nat.lt_min.2 ⟨Nat.lt_of_lt_of_le i.2 (by decide), i.2⟩⟩) ∧
      Function.Injective (fun i : Fin 2 ↦
        D.s ⟨i.1, Nat.lt_min.2 ⟨Nat.lt_of_lt_of_le i.2 (by decide), i.2⟩⟩) ∧
      (realStationaryPoints (stiefelVariety B) A).Finite ∧
      (realStationaryPoints (stiefelVariety B) A).ncard = 4 ∧
      let X₀ := D.U * signRectMatrix 3 ℝ (fun _ : Fin 2 ↦ true) * D.Vᵀ * posDefSqrt hB
      X₀ ∈ (stiefelVariety B).realLocus ∧
        ∀ X ∈ (stiefelVariety B).realLocus,
          frobeniusSq (A - X₀) ≤ frobeniusSq (A - X) ∧
            (frobeniusSq (A - X₀) = frobeniusSq (A - X) → X = X₀) := by
  intro B A
  let V : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j : Fin 2 ↦ if i ≠ j then (1 : ℝ) else 0
  let D : Matrix.FullSVD 3 2 := ⟨1, fun i ↦ if i.1 = 0 then (3 : ℝ) else 2, V⟩
  have hB : B.PosDef := posDef_diag41
  have hBh : posDefSqrt hB = Matrix.diagonal ![2, 1] := posDefSqrt_diag41 hB
  have hD : D.IsFullSVD (A * posDefSqrt hB) := by
    rw [Matrix.FullSVD.isFullSVD_iff, hBh]
    refine ⟨OneMemClass.one_mem _, swap2_mem_orthogonalGroup, ?_, ?_, ?_⟩
    · intro i; fin_cases i <;> norm_num [D]
    · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [D]; norm_num
    · rw [Matrix.FullSVD.eval_def]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [A, D, V, Matrix.mul_apply, Matrix.FullSVD.sigmaMatrix_apply, Fin.sum_univ_two]
  have hc_pos :
      ∀ i : Fin 2, 0 < D.s ⟨i.1, Nat.lt_min.2 ⟨Nat.lt_of_lt_of_le i.2 (by decide), i.2⟩⟩ := by
    intro i; fin_cases i <;> norm_num [D]
  have hc_inj : Function.Injective (fun i : Fin 2 ↦
      D.s ⟨i.1, Nat.lt_min.2 ⟨Nat.lt_of_lt_of_le i.2 (by decide), i.2⟩⟩) := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [D]
  have hcard := stiefel_real_stationary_points_card (by decide : 2 ≤ 3) hB hD hc_pos hc_inj
  have hnear := stiefel_nearest_point (by decide : 2 ≤ 3) hB hD hc_pos
  exact ⟨hB, D, hD, hc_pos, hc_inj, hcard.1, by simpa using hcard.2, hnear⟩

end StiefelEDDegreeAndNearestPoint

end Papers.arxiv_2502_10336
