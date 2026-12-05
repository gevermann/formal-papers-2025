module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Malena Sabaté Landman, Silvia Gazzola, "New
   flexible and inexact Golub-Kahan algorithms for inverse problems", arXiv:2510.18865 (v1),
   https://arxiv.org/abs/2510.18865. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_18865.Defs
public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.Arnoldi

/-!
# Flexible and Inexact Golub-Kahan Factorizations, MGS Realization, and Krylov Subspaces

Formalizes the flexible and inexact Golub-Kahan factorizations, constructive Modified Gram-Schmidt
realization, Lanczos-like relations, Krylov subspace identities, and inexact Arnoldi comparison
from `arXiv:2510.18865v1` under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2510.18865».inner_aggPrecMatrix_sub_last_of_mem_colRange`,
  `Papers.«arxiv-2510.18865».isFlexibleGK1_iff_isFlexibleGK2`,
  `Papers.«arxiv-2510.18865».isFlexibleGK1_iff_isInexactGK`,
  `Papers.«arxiv-2510.18865».isFlexibleGK2_iff_isInexactGK`.
- `Papers.«arxiv-2510.18865».fgkUMat`, `Papers.«arxiv-2510.18865».fgkVMat`,
  `Papers.«arxiv-2510.18865».fgkMMat`, `Papers.«arxiv-2510.18865».fgkTMat`,
  `Papers.«arxiv-2510.18865».fgk_realization`.
- `Papers.«arxiv-2510.18865».IsFlexibleGK2.lanczos_mul_firstCols`,
  `Papers.«arxiv-2510.18865».IsInexactGK.lanczos_mul_firstCols`,
  `Papers.«arxiv-2510.18865».krylovSubspace_aggPrecMatrix_eq_inexact`,
  `Papers.«arxiv-2510.18865».colRange_firstCols_eq_krylovSubspace_aggPrecMatrix`,
  `Papers.«arxiv-2510.18865».colRange_firstCols_eq_krylovSubspace_inexact`.
- `Papers.«arxiv-2510.18865».add_arnoldiPerturbMatrix_mul_firstCols`,
  `Papers.«arxiv-2510.18865».exists_isFlexibleGK1_lanczos_ne_inexactArnoldi_fin_two`.

## Source correspondence

- `main_arXive.tex` (`arXiv:2510.18865v1`):
  Section `\label{sect: factorizations}`, equations `\label{eq:FGK_1}`, `\label{eq:FGK_2}`,
  `\label{defRkbar}`, Algorithm `\label{alg: FGK}`, equations `\label{eq:iGK}`,
  `\label{eq:errors1}`, `\label{def: RV_k}`, `\label{eq:iLanczos}`, and
  Remark `\label{rem: iArnoldi}`.

## Formalization notes

Exact Krylov subspace equality in Eq. (2.6) requires standard non-breakdown positivity of
diagonal/subdiagonal entries, while the subspace inclusion and coincidence of the flexible and
inexact Krylov subspaces hold unconditionally.
-/

public section

namespace Papers.arxiv_2510_18865

open Matrix
open scoped Matrix InnerProductSpace RealInnerProductSpace

private lemma toEuclideanLin_mul_apply {I K L : Type*} [Fintype K] [DecidableEq K]
    [Fintype L] [DecidableEq L] (A : Matrix I K ℝ) (B : Matrix K L ℝ) (v : EuclideanSpace ℝ L) :
    (A * B).toEuclideanLin v = A.toEuclideanLin (B.toEuclideanLin v) := by
  apply WithLp.ofLp_injective 2; ext i; simp [toEuclideanLin, toLpLin_apply, Matrix.mulVec_mulVec]

private lemma transpose_mul_self_of_isUnitaryCols {I J : Type*} [Fintype I] [DecidableEq J]
    {W : Matrix I J ℝ} (hW : W.IsUnitaryCols) : Wᵀ * W = 1 := by
  simpa [Matrix.isUnitaryCols_iff, conjTranspose_eq_transpose_of_trivial] using hW

/-! ### 1. Orthonormal range projection, discrepancy expansion, and FGK/iGK equivalence -/

section Equivalence
variable {m n J : Type*} {k : ℕ} {A : Matrix m n ℝ} {uHat : EuclideanSpace ℝ m}
  {Rlast : Matrix m m ℝ} {Rinv : Fin (k + 1) → Matrix m m ℝ}
  {U : Matrix m (Fin (k + 1)) ℝ} {V : Matrix n (Fin (k + 1)) ℝ}
  {M : Matrix (Fin (k + 1)) (Fin k) ℝ} {T : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ}

/-- Applying `P.toEuclideanLin` to a coordinate vector expands it in the columns `colVec P j`. -/
theorem toEuclideanLin_eq_sum_smul_colVec [Fintype J] [DecidableEq J] (P : Matrix m J ℝ)
    (c : EuclideanSpace ℝ J) : P.toEuclideanLin c = ∑ j : J, c.ofLp j • colVec P j := by
  apply WithLp.ofLp_injective 2; ext r
  simp [toEuclideanLin, toLpLin_apply, mulVec, dotProduct, mul_comm]

/-- Every column `colVec P j` belongs to `colRange P`. -/
theorem colVec_mem_colRange [Fintype J] [DecidableEq J] (P : Matrix m J ℝ) (j : J) :
    colVec P j ∈ colRange P :=
  mem_colRange_iff.mpr ⟨EuclideanSpace.single j 1, toEuclideanLin_single_eq_colVec P j⟩

/-- `colRange P` coincides with the linear span of the Euclidean columns `colVec P j`. -/
theorem colRange_eq_span_colVec [Fintype J] [DecidableEq J] (P : Matrix m J ℝ) :
    colRange P = Submodule.span ℝ (Set.range (colVec P)) := by
  refine le_antisymm (fun u hu ↦ ?_) (Submodule.span_le.mpr fun _ ⟨j, hj⟩ ↦ hj ▸
    colVec_mem_colRange P j)
  rcases mem_colRange_iff.mp hu with ⟨c, rfl⟩; rw [toEuclideanLin_eq_sum_smul_colVec]
  exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

private lemma mul_transpose_eq_sum_vecMulVec [Fintype J] (W : Matrix m J ℝ) :
    W * Wᵀ = ∑ i : J, Matrix.vecMulVec (fun r ↦ W r i) (fun s ↦ W s i) := by
  ext r s; simp [Matrix.mul_apply, Matrix.sum_apply, Matrix.vecMulVec_apply]

private lemma vecMulVec_col_toEuclideanLin [Fintype m] [DecidableEq m] (W : Matrix m J ℝ) (i : J)
    (u : EuclideanSpace ℝ m) :
    (Matrix.vecMulVec (fun r ↦ W r i) (fun s ↦ W s i)).toEuclideanLin u =
      ⟪colVec W i, u⟫_ℝ • colVec W i := by
  apply WithLp.ofLp_injective 2; ext r; rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [toEuclideanLin, toLpLin_apply, mulVec, dotProduct, Matrix.vecMulVec_apply,
    PiLp.smul_apply, smul_eq_mul, colVec_ofLp_apply, star_trivial, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- When `W` has orthonormal columns, $W W^\top$ acts as the identity on $\mathcal{R}(W)$. -/
theorem mul_transpose_toEuclideanLin_eq_self_of_mem_colRange [Fintype m] [DecidableEq m]
    [Fintype J] [DecidableEq J] {W : Matrix m J ℝ} (hW : W.IsUnitaryCols)
    {u : EuclideanSpace ℝ m} (hu : u ∈ colRange W) : (W * Wᵀ).toEuclideanLin u = u := by
  rcases mem_colRange_iff.mp hu with ⟨c, rfl⟩
  rw [← toEuclideanLin_mul_apply, Matrix.mul_assoc, transpose_mul_self_of_isUnitaryCols hW,
    Matrix.mul_one]

/-- Orthogonal basis expansion $u = \sum_i \langle w_i, u \rangle w_i$ on $\mathcal{R}(W)$. -/
theorem eq_sum_inner_colVec_smul_of_mem_colRange [Fintype m] [Fintype J] [DecidableEq J]
    {W : Matrix m J ℝ} (hW : W.IsUnitaryCols) {u : EuclideanSpace ℝ m} (hu : u ∈ colRange W) :
    u = ∑ i : J, ⟪colVec W i, u⟫_ℝ • colVec W i := by
  rcases mem_colRange_iff.mp hu with ⟨c, rfl⟩
  have hcoord (i : J) : ⟪colVec W i, W.toEuclideanLin c⟫_ℝ = c.ofLp i := by
    rw [toEuclideanLin_eq_sum_smul_colVec, inner_sum]
    have hterm (j : J) : ⟪colVec W i, c.ofLp j • colVec W j⟫_ℝ =
        if i = j then c.ofLp j else 0 := by
      rw [inner_smul_right, inner_colVec_colVec, transpose_mul_self_of_isUnitaryCols hW,
        Matrix.one_apply]; split_ifs <;> ring
    simp [hterm]
  simp_rw [hcoord]; exact toEuclideanLin_eq_sum_smul_colVec W c

/-- When `W` has orthonormal columns, $\sum_i w_i w_i^\top$ fixes every $u \in \mathcal{R}(W)$. -/
theorem sum_vecMulVec_toEuclideanLin_eq_self_of_mem_colRange [Fintype m] [DecidableEq m]
    [Fintype J] [DecidableEq J] {W : Matrix m J ℝ} (hW : W.IsUnitaryCols)
    {u : EuclideanSpace ℝ m} (hu : u ∈ colRange W) :
    (∑ i : J, Matrix.vecMulVec (fun r ↦ W r i) (fun s ↦ W s i)).toEuclideanLin u = u :=
  mul_transpose_eq_sum_vecMulVec W ▸ mul_transpose_toEuclideanLin_eq_self_of_mem_colRange hW hu

/-- Action of $\bar{R}_{k+1} - R_{k+1}^{-1}$ on $u \in \mathcal{R}(U)$ for orthonormal `U`. -/
theorem aggPrecMatrix_sub_last_toEuclideanLin_of_mem_colRange [Fintype m] [DecidableEq m]
    (Rinv : Fin (k + 1) → Matrix m m ℝ) (hU : U.IsUnitaryCols)
    {u : EuclideanSpace ℝ m} (hu : u ∈ colRange U) :
    (aggPrecMatrix Rinv U - Rinv (Fin.last k)).toEuclideanLin u =
      ∑ i : Fin (k + 1), ⟪colVec U i, u⟫_ℝ •
        (precErrorMatrix Rinv i).toEuclideanLin (colVec U i) := by
  rw [map_sub, LinearMap.sub_apply, aggPrecMatrix_def, map_sum, LinearMap.sum_apply]
  conv_lhs => rhs; rw [eq_sum_inner_colVec_smul_of_mem_colRange hU hu, map_sum]
  rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by
    rw [toEuclideanLin_mul_apply, vecMulVec_col_toEuclideanLin, map_smul, map_smul,
      precErrorMatrix_def, map_sub, LinearMap.sub_apply, smul_sub]

/-- Quadratic preconditioner discrepancy identity on $\mathcal{R}(U)$. -/
theorem inner_aggPrecMatrix_sub_last_of_mem_colRange [Fintype m] [DecidableEq m]
    (Rinv : Fin (k + 1) → Matrix m m ℝ) (hU : U.IsUnitaryCols)
    {u : EuclideanSpace ℝ m} (hu : u ∈ colRange U) :
    ⟪u, (aggPrecMatrix Rinv U - Rinv (Fin.last k)).toEuclideanLin u⟫_ℝ =
      ∑ i : Fin (k + 1),
        ⟪u, (precErrorMatrix Rinv i).toEuclideanLin (colVec U i)⟫_ℝ * ⟪colVec U i, u⟫_ℝ := by
  rw [aggPrecMatrix_sub_last_toEuclideanLin_of_mem_colRange Rinv hU hu, inner_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [inner_smul_right, mul_comm]

/-- Unconditional equivalence between `IsFlexibleGK1` and `IsFlexibleGK2`. -/
theorem isFlexibleGK1_iff_isFlexibleGK2 [Fintype m] [Fintype n] :
    IsFlexibleGK1 A uHat Rinv U V M T ↔ IsFlexibleGK2 A uHat Rinv U V M T := by
  rw [isFlexibleGK1_def, isFlexibleGK2_def]
  refine and_congr_right fun _ ↦ and_congr_right fun hU ↦ ?_
  rw [Matrix.mul_assoc, aggPrecMatrix_mul_eq_precondCols Rinv hU]

/-- Decomposition of $(A + \mathcal{E}_{k+1}^{(k)})^\top R_{k+1}^{-1}$ under symmetry. -/
theorem add_inexactPerturbMatrix_transpose_mul_eq [Fintype m] [DecidableEq m] (A : Matrix m n ℝ)
    (hRlast : Rlast.IsSymm) (hSymm : ∀ i, (Rinv i).IsSymm)
    (hInv : Rlast * Rinv (Fin.last k) = 1) (U : Matrix m (Fin (k + 1)) ℝ) :
    (A + inexactPerturbMatrix A Rlast Rinv U)ᵀ * Rinv (Fin.last k) =
      Aᵀ * aggPrecMatrix Rinv U + Aᵀ * Rinv (Fin.last k) * (1 - U * Uᵀ) := by
  rw [Matrix.transpose_add, Matrix.add_mul,
    inexactPerturbMatrix_transpose_mul A hRlast hSymm hInv U]
  have hsum : (∑ i : Fin (k + 1),
        precErrorMatrix Rinv i * Matrix.vecMulVec (fun r ↦ U r i) (fun s ↦ U s i)) =
      aggPrecMatrix Rinv U - Rinv (Fin.last k) * (U * Uᵀ) := by
    rw [aggPrecMatrix_def, mul_transpose_eq_sum_vecMulVec, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [precErrorMatrix_def, Matrix.sub_mul]
  rw [hsum, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc]; abel

/-- Identity $(A + \mathcal{E}_{k+1}^{(k)})^\top R_{k+1}^{-1} U = A^\top Y_{k+1}$. -/
theorem add_inexactPerturbMatrix_transpose_mul_mul_eq_precondCols [Fintype m] [DecidableEq m]
    (A : Matrix m n ℝ) (hRlast : Rlast.IsSymm) (hSymm : ∀ i, (Rinv i).IsSymm)
    (hInv : Rlast * Rinv (Fin.last k) = 1) (hU : U.IsUnitaryCols) :
    (A + inexactPerturbMatrix A Rlast Rinv U)ᵀ * Rinv (Fin.last k) * U =
      Aᵀ * precondCols Rinv U := by
  rw [add_inexactPerturbMatrix_transpose_mul_eq A hRlast hSymm hInv U, Matrix.add_mul,
    Matrix.mul_assoc (Aᵀ * Rinv (Fin.last k)), Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc U,
    transpose_mul_self_of_isUnitaryCols hU, Matrix.mul_one, sub_self, Matrix.mul_zero, add_zero,
    Matrix.mul_assoc, aggPrecMatrix_mul_eq_precondCols Rinv hU]

/-- On $\mathcal{R}(U)$, $(A + \mathcal{E}_{k+1}^{(k)})^\top R_{k+1}^{-1}$ agrees with
$A^\top \bar{R}_{k+1}$. -/
theorem add_inexactPerturbMatrix_transpose_mul_toEuclideanLin_of_mem_colRange
    [Fintype m] [DecidableEq m] (A : Matrix m n ℝ) (hRlast : Rlast.IsSymm)
    (hSymm : ∀ i, (Rinv i).IsSymm) (hInv : Rlast * Rinv (Fin.last k) = 1)
    (hU : U.IsUnitaryCols) {u : EuclideanSpace ℝ m} (hu : u ∈ colRange U) :
    ((A + inexactPerturbMatrix A Rlast Rinv U)ᵀ * Rinv (Fin.last k)).toEuclideanLin u =
      (Aᵀ * aggPrecMatrix Rinv U).toEuclideanLin u := by
  rw [add_inexactPerturbMatrix_transpose_mul_eq A hRlast hSymm hInv U, map_add,
    LinearMap.add_apply, toEuclideanLin_mul_apply (Aᵀ * Rinv (Fin.last k)), map_sub,
    LinearMap.sub_apply, show (1 : Matrix m m ℝ).toEuclideanLin u = u by
      apply WithLp.ofLp_injective 2; ext i; simp [toEuclideanLin],
    mul_transpose_toEuclideanLin_eq_self_of_mem_colRange hU hu, sub_self, map_zero, add_zero]

/-- Equivalence `IsFlexibleGK1 ↔ IsInexactGK` under symmetric preconditioners. -/
theorem isFlexibleGK1_iff_isInexactGK [Fintype m] [DecidableEq m] [Fintype n]
    (hRlast : Rlast.IsSymm) (hSymm : ∀ i, (Rinv i).IsSymm)
    (hInv : Rlast * Rinv (Fin.last k) = 1) :
    IsFlexibleGK1 A uHat Rinv U V M T ↔ IsInexactGK A uHat Rlast Rinv U V M T := by
  rw [isFlexibleGK1_def, isInexactGK_def]
  refine and_congr_right fun _ ↦ and_congr_right fun hU ↦ ?_
  rw [add_inexactPerturbMatrix_transpose_mul_mul_eq_precondCols A hRlast hSymm hInv hU]

/-- Equivalence `IsFlexibleGK2 ↔ IsInexactGK` under symmetric preconditioners. -/
theorem isFlexibleGK2_iff_isInexactGK [Fintype m] [DecidableEq m] [Fintype n]
    (hRlast : Rlast.IsSymm) (hSymm : ∀ i, (Rinv i).IsSymm)
    (hInv : Rlast * Rinv (Fin.last k) = 1) :
    IsFlexibleGK2 A uHat Rinv U V M T ↔ IsInexactGK A uHat Rlast Rinv U V M T :=
  isFlexibleGK1_iff_isFlexibleGK2.symm.trans (isFlexibleGK1_iff_isInexactGK hRlast hSymm hInv)

/-- SPD specialization of `isFlexibleGK1_iff_isInexactGK` when $R_{k+1}^{-1} = (R_{k+1})^{-1}$. -/
theorem isFlexibleGK1_iff_isInexactGK_of_posDef [Fintype m] [DecidableEq m] [Fintype n]
    (hPos : Rlast.PosDef) (hSymm : ∀ i, (Rinv i).IsSymm) (hLast : Rinv (Fin.last k) = Rlast⁻¹) :
    IsFlexibleGK1 A uHat Rinv U V M T ↔ IsInexactGK A uHat Rlast Rinv U V M T :=
  isFlexibleGK1_iff_isInexactGK (Matrix.isHermitian_iff_isSymm.mp hPos.isHermitian) hSymm
    (hLast ▸ Matrix.mul_nonsing_inv Rlast (isUnit_iff_ne_zero.mpr hPos.det_pos.ne'))

/-- SPD specialization of `isFlexibleGK2_iff_isInexactGK` when $R_{k+1}^{-1} = (R_{k+1})^{-1}$. -/
theorem isFlexibleGK2_iff_isInexactGK_of_posDef [Fintype m] [DecidableEq m] [Fintype n]
    (hPos : Rlast.PosDef) (hSymm : ∀ i, (Rinv i).IsSymm) (hLast : Rinv (Fin.last k) = Rlast⁻¹) :
    IsFlexibleGK2 A uHat Rinv U V M T ↔ IsInexactGK A uHat Rlast Rinv U V M T :=
  isFlexibleGK1_iff_isFlexibleGK2.symm.trans
    (isFlexibleGK1_iff_isInexactGK_of_posDef hPos hSymm hLast)

end Equivalence

/-! ### 2. Constructive Modified Gram-Schmidt flexible Golub-Kahan algorithm -/

private lemma matrix_eq_of_colVec_eq {I J : Type*} {X Y : Matrix I J ℝ}
    (h : ∀ j : J, colVec X j = colVec Y j) : X = Y := by
  ext r j; simpa [colVec_ofLp_apply] using congr_arg (fun v : EuclideanSpace ℝ I ↦ v.ofLp r) (h j)

private lemma colVec_mul_eq {I K J : Type*} [Fintype K] (X : Matrix I K ℝ) (Y : Matrix K J ℝ)
    (j : J) : colVec (X * Y) j = ∑ r : K, Y r j • colVec X r := by
  apply WithLp.ofLp_injective 2; ext i; simp [Matrix.mul_apply, mul_comm]

private lemma colVec_firstCols_eq {I : Type*} {k : ℕ} (W : Matrix I (Fin (k + 1)) ℝ) (s : Fin k) :
    colVec W.firstCols s = colVec W s.castSucc := by
  apply WithLp.ofLp_injective 2; ext r; simp [Matrix.firstCols_apply]

private lemma sum_fin_split_prefix {E : Type*} [AddCommMonoid E] {N L : ℕ} (hL : L < N)
    (g : Fin N → E) (hzero : ∀ r : Fin N, L < (r : ℕ) → g r = 0) :
    (∑ r : Fin N, g r) = (∑ s : Fin L, g ⟨s, Nat.lt_trans s.isLt hL⟩) + g ⟨L, hL⟩ := by
  let f : Fin (L + 1) → Fin N := Fin.castLE hL
  have hinj : Set.InjOn f ↑(Finset.univ : Finset (Fin (L + 1))) :=
    fun _ _ _ _ h ↦ Fin.ext (by simpa [f] using congr_arg Fin.val h)
  have hsub : (∑ r : Fin N, g r) = ∑ r ∈ Finset.univ.image f, g r := by
    symm; refine Finset.sum_subset (Finset.subset_univ _) fun r _ hr ↦ hzero r ?_
    by_contra hle; exact hr (Finset.mem_image.mpr
      ⟨⟨r, Nat.lt_succ_of_le (Nat.not_lt.mp hle)⟩, Finset.mem_univ _, Fin.ext rfl⟩)
  rw [hsub, Finset.sum_image hinj, Fin.sum_univ_castSucc]; rfl

private lemma norm_inv_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}
    (hx : x ≠ 0) : ‖‖x‖⁻¹ • x‖ = 1 := by
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

private lemma orthonormal_of_prefix_mgs {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {N : ℕ} {q : Fin N → E} (hnorm : ∀ j : Fin N, ‖q j‖ = 1)
    (hstep : ∀ j : Fin N, Orthonormal ℝ (q ∘ Fin.castLE j.isLt.le) →
      ∀ s : Fin (j : ℕ), ⟪(q ∘ Fin.castLE j.isLt.le) s, q j⟫_ℝ = 0) : Orthonormal ℝ q := by
  suffices ∀ (m : ℕ) (hm : m ≤ N), Orthonormal ℝ (q ∘ Fin.castLE hm) from this N le_rfl
  intro m; induction m with
  | zero => intro _; exact ⟨fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  | succ r ih =>
    intro hm; have hPrev := ih (Nat.le_of_succ_le hm)
    refine ⟨fun _ ↦ hnorm _, fun {a b} hab ↦ ?_⟩
    wlog hlt : (a : ℕ) < (b : ℕ) generalizing a b
    · rw [real_inner_comm]
      exact this hab.symm (Nat.lt_of_le_of_ne (Nat.not_lt.mp hlt) fun h ↦ hab (Fin.ext h.symm))
    cases b using Fin.lastCases with
    | cast t =>
      exact @hPrev.2 ⟨a, hlt.trans t.isLt⟩ t fun h ↦
        (Nat.ne_of_lt hlt) (by simpa using congr_arg Fin.val h)
    | last => exact hstep ⟨r, Nat.lt_of_lt_of_le (Nat.lt_succ_self r) hm⟩ hPrev ⟨a, hlt⟩

private lemma isUnitaryCols_of_orthonormal {I J : Type*} [Fintype I] [DecidableEq J]
    {q : J → EuclideanSpace ℝ I} (hq : Orthonormal ℝ q) :
    (Matrix.of fun r j ↦ (q j).ofLp r).IsUnitaryCols := by
  rw [Matrix.isUnitaryCols_iff, conjTranspose_eq_transpose_of_trivial]; ext i j
  rw [← inner_colVec_colVec, Matrix.one_apply]
  have hcol (l : J) : colVec (Matrix.of fun r j ↦ (q j).ofLp r) l = q l := by
    apply WithLp.ofLp_injective 2; ext r; simp
  rw [hcol, hcol]; split_ifs with hij
  · subst hij; rw [real_inner_self_eq_norm_sq, hq.1 i, one_pow]
  · exact hq.2 hij

private lemma mgs_full_sum {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {N L : ℕ}
    (hL : L < N) (q : Fin N → E) (w : E) (c : Fin N → ℝ)
    (hpre : ∀ s : Fin L, c ⟨s, s.isLt.trans hL⟩ =
      InnerProductSpace.mgsCoeff ℝ (q ∘ Fin.castLE hL.le) w s)
    (hdiag : c ⟨L, hL⟩ • q ⟨L, hL⟩ = InnerProductSpace.mgsFinalRes ℝ (q ∘ Fin.castLE hL.le) w)
    (hzero : ∀ r : Fin N, L < (r : ℕ) → c r = 0) : w = ∑ r : Fin N, c r • q r := by
  rw [sum_fin_split_prefix hL (fun r ↦ c r • q r) fun r hr ↦ by rw [hzero r hr, zero_smul],
    hdiag, Finset.sum_congr rfl fun s _ ↦ by rw [hpre s]]
  exact InnerProductSpace.eq_sum_mgsCoeff_smul_add_mgsFinalRes ℝ (q ∘ Fin.castLE hL.le) w

section FGKAlgorithm
variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] {k : ℕ}
  (A : Matrix m n ℝ) (uHat : EuclideanSpace ℝ m) (Rinv : Fin (k + 1) → Matrix m m ℝ)

/-- Coupled vector sequence $(u_j, v_j)_{j \le k}$ of the MGS flexible Golub-Kahan process. -/
noncomputable def fgkPair (j : Fin (k + 1)) : EuclideanSpace ℝ m × EuclideanSpace ℝ n :=
  let uNext : EuclideanSpace ℝ m :=
    if hj : (j : ℕ) = 0 then ‖uHat‖⁻¹ • uHat else
      let i : Fin k := ⟨(j : ℕ) - 1, Nat.sub_lt_right_of_lt_add (Nat.pos_of_ne_zero hj) j.isLt⟩
      let uRes := InnerProductSpace.mgsFinalRes ℝ
        (fun s : Fin ((i : ℕ) + 1) ↦ (fgkPair (Fin.castLE i.succ.isLt.le s)).1)
        (A.toEuclideanLin (fgkPair i.castSucc).2)
      ‖uRes‖⁻¹ • uRes
  let vRes := InnerProductSpace.mgsFinalRes ℝ
    (fun s : Fin (j : ℕ) ↦ (fgkPair (Fin.castLE j.isLt.le s)).2)
    (Aᵀ.toEuclideanLin ((Rinv j).toEuclideanLin uNext))
  (uNext, ‖vRes‖⁻¹ • vRes)
termination_by (j : ℕ)
decreasing_by
  · exact Nat.lt_of_lt_of_le s.isLt (Nat.sub_add_cancel (Nat.pos_of_ne_zero hj) ▸ le_rfl)
  · exact Nat.sub_lt (Nat.pos_of_ne_zero hj) Nat.one_pos
  · exact s.isLt

/-- Left basis vector $u_j \in \mathbb{R}^m$ of the MGS flexible Golub-Kahan algorithm. -/
noncomputable def fgkUVec (j : Fin (k + 1)) : EuclideanSpace ℝ m := (fgkPair A uHat Rinv j).1
theorem fgkUVec_def (j : Fin (k + 1)) : fgkUVec A uHat Rinv j = (fgkPair A uHat Rinv j).1 := by rfl
/-- Right basis vector $v_j \in \mathbb{R}^n$ of the MGS flexible Golub-Kahan algorithm. -/
noncomputable def fgkVVec (j : Fin (k + 1)) : EuclideanSpace ℝ n := (fgkPair A uHat Rinv j).2
theorem fgkVVec_def (j : Fin (k + 1)) : fgkVVec A uHat Rinv j = (fgkPair A uHat Rinv j).2 := by rfl
/-- Preconditioned vector $y_j = R_j^{-1} u_j \in \mathbb{R}^m$ at step $j$. -/
noncomputable def fgkYVec (j : Fin (k + 1)) : EuclideanSpace ℝ m :=
  (Rinv j).toEuclideanLin (fgkUVec A uHat Rinv j)
theorem fgkYVec_def (j : Fin (k + 1)) :
    fgkYVec A uHat Rinv j = (Rinv j).toEuclideanLin (fgkUVec A uHat Rinv j) := by rfl
/-- Unnormalized MGS residual of $A v_i$ against $(u_0, \dots, u_i)$ at step $i$. -/
noncomputable def fgkURes (i : Fin k) : EuclideanSpace ℝ m :=
  InnerProductSpace.mgsFinalRes ℝ (fgkUVec A uHat Rinv ∘ Fin.castLE i.succ.isLt.le)
    (A.toEuclideanLin (fgkVVec A uHat Rinv i.castSucc))
theorem fgkURes_def (i : Fin k) : fgkURes A uHat Rinv i =
    InnerProductSpace.mgsFinalRes ℝ (fgkUVec A uHat Rinv ∘ Fin.castLE i.succ.isLt.le)
      (A.toEuclideanLin (fgkVVec A uHat Rinv i.castSucc)) := by rfl
/-- Unnormalized MGS residual of $A^\top y_j$ against $(v_0, \dots, v_{j-1})$ at index $j$. -/
noncomputable def fgkVRes (j : Fin (k + 1)) : EuclideanSpace ℝ n :=
  InnerProductSpace.mgsFinalRes ℝ (fgkVVec A uHat Rinv ∘ Fin.castLE j.isLt.le)
    (Aᵀ.toEuclideanLin (fgkYVec A uHat Rinv j))
theorem fgkVRes_def (j : Fin (k + 1)) : fgkVRes A uHat Rinv j =
    InnerProductSpace.mgsFinalRes ℝ (fgkVVec A uHat Rinv ∘ Fin.castLE j.isLt.le)
      (Aᵀ.toEuclideanLin (fgkYVec A uHat Rinv j)) := by rfl

@[simp, grind =] theorem fgkUVec_zero : fgkUVec A uHat Rinv 0 = ‖uHat‖⁻¹ • uHat := by
  rw [fgkUVec_def, fgkPair]; simp
@[simp, grind =] theorem fgkUVec_succ (i : Fin k) :
    fgkUVec A uHat Rinv i.succ = ‖fgkURes A uHat Rinv i‖⁻¹ • fgkURes A uHat Rinv i := by
  rw [fgkUVec_def, fgkPair]; simp [fgkURes_def, fgkUVec_def, fgkVVec_def, Function.comp_def]
@[simp, grind =] theorem fgkVRes_zero :
    fgkVRes A uHat Rinv 0 = Aᵀ.toEuclideanLin (fgkYVec A uHat Rinv 0) :=
  InnerProductSpace.mgsFinalRes_zero_length ℝ _ _
private lemma fgkVVec_eq (j : Fin (k + 1)) :
    fgkVVec A uHat Rinv j = ‖fgkVRes A uHat Rinv j‖⁻¹ • fgkVRes A uHat Rinv j := by
  have hu : (fgkPair A uHat Rinv j).1 = fgkUVec A uHat Rinv j := rfl
  conv_lhs => rw [fgkVVec_def, fgkPair]
  conv at hu => lhs; rw [fgkPair]
  dsimp only at hu ⊢; rw [hu]; rfl

/-- Assembled $(k+1)$-column left basis matrix $U_{k+1} \in \mathbb{R}^{m \times (k+1)}$. -/
noncomputable def fgkUMat : Matrix m (Fin (k + 1)) ℝ :=
  Matrix.of fun r j ↦ (fgkUVec A uHat Rinv j).ofLp r
theorem fgkUMat_def :
    fgkUMat A uHat Rinv = Matrix.of fun r j ↦ (fgkUVec A uHat Rinv j).ofLp r := by rfl
@[simp, grind =] theorem fgkUMat_apply (r : m) (j : Fin (k + 1)) :
    fgkUMat A uHat Rinv r j = (fgkUVec A uHat Rinv j).ofLp r := by rfl
@[simp, grind =] theorem colVec_fgkUMat (j : Fin (k + 1)) :
    colVec (fgkUMat A uHat Rinv) j = fgkUVec A uHat Rinv j := by
  apply WithLp.ofLp_injective 2; ext r; simp

/-- Assembled $(k+1)$-column right basis matrix $V_{k+1} \in \mathbb{R}^{n \times (k+1)}$. -/
noncomputable def fgkVMat : Matrix n (Fin (k + 1)) ℝ :=
  Matrix.of fun r j ↦ (fgkVVec A uHat Rinv j).ofLp r
theorem fgkVMat_def :
    fgkVMat A uHat Rinv = Matrix.of fun r j ↦ (fgkVVec A uHat Rinv j).ofLp r := by rfl
@[simp, grind =] theorem fgkVMat_apply (r : n) (j : Fin (k + 1)) :
    fgkVMat A uHat Rinv r j = (fgkVVec A uHat Rinv j).ofLp r := by rfl
@[simp, grind =] theorem colVec_fgkVMat (j : Fin (k + 1)) :
    colVec (fgkVMat A uHat Rinv) j = fgkVVec A uHat Rinv j := by
  apply WithLp.ofLp_injective 2; ext r; simp

/-- Assembled $(k+1) \times k$ rectangular upper-Hessenberg matrix $M_k$ of MGS coefficients. -/
noncomputable def fgkMMat : Matrix (Fin (k + 1)) (Fin k) ℝ := Matrix.of fun r i ↦
  if hr : (r : ℕ) < (i : ℕ) + 1 then
    InnerProductSpace.mgsCoeff ℝ (fgkUVec A uHat Rinv ∘ Fin.castLE i.succ.isLt.le)
      (A.toEuclideanLin (fgkVVec A uHat Rinv i.castSucc)) ⟨r, hr⟩
  else if (r : ℕ) = (i : ℕ) + 1 then ‖fgkURes A uHat Rinv i‖ else 0
theorem fgkMMat_def : fgkMMat A uHat Rinv = Matrix.of fun (r : Fin (k + 1)) (i : Fin k) ↦
    if hr : (r : ℕ) < (i : ℕ) + 1 then
      InnerProductSpace.mgsCoeff ℝ (fgkUVec A uHat Rinv ∘ Fin.castLE i.succ.isLt.le)
        (A.toEuclideanLin (fgkVVec A uHat Rinv i.castSucc)) ⟨r, hr⟩
    else if (r : ℕ) = (i : ℕ) + 1 then ‖fgkURes A uHat Rinv i‖ else 0 := by rfl
@[simp, grind =] theorem fgkMMat_apply (r : Fin (k + 1)) (i : Fin k) : fgkMMat A uHat Rinv r i =
    if hr : (r : ℕ) < (i : ℕ) + 1 then
      InnerProductSpace.mgsCoeff ℝ (fgkUVec A uHat Rinv ∘ Fin.castLE i.succ.isLt.le)
        (A.toEuclideanLin (fgkVVec A uHat Rinv i.castSucc)) ⟨r, hr⟩
    else if (r : ℕ) = (i : ℕ) + 1 then ‖fgkURes A uHat Rinv i‖ else 0 := by rfl
@[grind =] theorem fgkMMat_apply_succ_self (i : Fin k) :
    fgkMMat A uHat Rinv i.succ i = ‖fgkURes A uHat Rinv i‖ := by simp [fgkMMat_apply]
private lemma isRectUpperHessenberg_fgkMMat : (fgkMMat A uHat Rinv).IsRectUpperHessenberg := by
  rw [Matrix.isRectUpperHessenberg_iff]; intro r i hri; rw [fgkMMat_apply]
  simp [show ¬ (r : ℕ) < (i : ℕ) + 1 by omega, show (r : ℕ) ≠ (i : ℕ) + 1 by omega]

/-- Assembled $(k+1) \times (k+1)$ upper-triangular matrix $T_{k+1}$ of MGS coefficients. -/
noncomputable def fgkTMat : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ := Matrix.of fun r j ↦
  if hr : (r : ℕ) < (j : ℕ) then
    InnerProductSpace.mgsCoeff ℝ (fgkVVec A uHat Rinv ∘ Fin.castLE j.isLt.le)
      (Aᵀ.toEuclideanLin (fgkYVec A uHat Rinv j)) ⟨r, hr⟩
  else if (r : ℕ) = (j : ℕ) then ‖fgkVRes A uHat Rinv j‖ else 0
theorem fgkTMat_def : fgkTMat A uHat Rinv = Matrix.of fun (r j : Fin (k + 1)) ↦
    if hr : (r : ℕ) < (j : ℕ) then
      InnerProductSpace.mgsCoeff ℝ (fgkVVec A uHat Rinv ∘ Fin.castLE j.isLt.le)
        (Aᵀ.toEuclideanLin (fgkYVec A uHat Rinv j)) ⟨r, hr⟩
    else if (r : ℕ) = (j : ℕ) then ‖fgkVRes A uHat Rinv j‖ else 0 := by rfl
@[simp, grind =] theorem fgkTMat_apply (r j : Fin (k + 1)) : fgkTMat A uHat Rinv r j =
    if hr : (r : ℕ) < (j : ℕ) then
      InnerProductSpace.mgsCoeff ℝ (fgkVVec A uHat Rinv ∘ Fin.castLE j.isLt.le)
        (Aᵀ.toEuclideanLin (fgkYVec A uHat Rinv j)) ⟨r, hr⟩
    else if (r : ℕ) = (j : ℕ) then ‖fgkVRes A uHat Rinv j‖ else 0 := by rfl
@[grind =] theorem fgkTMat_apply_self (j : Fin (k + 1)) :
    fgkTMat A uHat Rinv j j = ‖fgkVRes A uHat Rinv j‖ := by simp [fgkTMat_apply]
private lemma blockTriangular_fgkTMat : (fgkTMat A uHat Rinv).BlockTriangular id := by
  intro r j hrj; change (j : ℕ) < (r : ℕ) at hrj; rw [fgkTMat_apply]
  simp [show ¬ (r : ℕ) < (j : ℕ) by omega, show (r : ℕ) ≠ (j : ℕ) by omega]

/-- Constructive realization of `IsFlexibleGK1` and `IsFlexibleGK2` via sequential Modified
Gram-Schmidt under non-breakdown, with positive subdiagonal and diagonal entries. -/
theorem fgk_realization {uHat : EuclideanSpace ℝ m} (huHat : uHat ≠ 0)
    (hv₀ : Aᵀ.toEuclideanLin (fgkYVec A uHat Rinv 0) ≠ 0)
    (huRes : ∀ i : Fin k, fgkURes A uHat Rinv i ≠ 0)
    (hvRes : ∀ i : Fin k, fgkVRes A uHat Rinv i.succ ≠ 0) :
    IsFlexibleGK1 A uHat Rinv (fgkUMat A uHat Rinv) (fgkVMat A uHat Rinv)
        (fgkMMat A uHat Rinv) (fgkTMat A uHat Rinv) ∧
      IsFlexibleGK2 A uHat Rinv (fgkUMat A uHat Rinv) (fgkVMat A uHat Rinv)
        (fgkMMat A uHat Rinv) (fgkTMat A uHat Rinv) ∧
      (∀ i : Fin k, 0 < fgkMMat A uHat Rinv i.succ i) ∧
      (∀ j : Fin (k + 1), 0 < fgkTMat A uHat Rinv j j) := by
  have hvAll (j : Fin (k + 1)) : fgkVRes A uHat Rinv j ≠ 0 := by
    cases j using Fin.cases with | zero => simpa using hv₀ | succ i => exact hvRes i
  have hU_ortho : Orthonormal ℝ (fgkUVec A uHat Rinv) :=
    orthonormal_of_prefix_mgs
      (fun j ↦ by cases j using Fin.cases with
        | zero => rw [fgkUVec_zero]; exact norm_inv_smul huHat
        | succ i => rw [fgkUVec_succ]; exact norm_inv_smul (huRes i))
      (fun j hPrev s ↦ by cases j using Fin.cases with
        | zero => exact s.elim0
        | succ i => rw [fgkUVec_succ, inner_smul_right, fgkURes_def,
            InnerProductSpace.inner_mgsFinalRes_eq_zero hPrev _ s, mul_zero])
  have hV_ortho : Orthonormal ℝ (fgkVVec A uHat Rinv) :=
    orthonormal_of_prefix_mgs (fun j ↦ by rw [fgkVVec_eq]; exact norm_inv_smul (hvAll j))
      (fun j hPrev s ↦ by rw [fgkVVec_eq A uHat Rinv j, inner_smul_right, fgkVRes_def,
        InnerProductSpace.inner_mgsFinalRes_eq_zero hPrev _ s, mul_zero])
  have hInit : ‖uHat‖ • colVec (fgkUMat A uHat Rinv) 0 = uHat := by
    rw [colVec_fgkUMat, fgkUVec_zero, smul_smul,
      mul_inv_cancel₀ (norm_ne_zero_iff.mpr huHat), one_smul]
  have hAV : A * (fgkVMat A uHat Rinv).firstCols = fgkUMat A uHat Rinv * fgkMMat A uHat Rinv :=
    matrix_eq_of_colVec_eq fun i ↦ by
      rw [← toEuclideanLin_single_eq_colVec, toEuclideanLin_mul_apply,
        toEuclideanLin_single_eq_colVec, colVec_firstCols_eq, colVec_fgkVMat, colVec_mul_eq]
      simp_rw [colVec_fgkUMat]
      exact mgs_full_sum i.succ.isLt (fgkUVec A uHat Rinv) _ (fun r ↦ fgkMMat A uHat Rinv r i)
        (fun s ↦ by
          rw [fgkMMat_apply]; split_ifs with hr _ <;> first | rfl | exact absurd s.isLt hr)
        (by rw [fgkMMat_apply_succ_self, fgkUVec_succ, smul_smul,
              mul_inv_cancel₀ (norm_ne_zero_iff.mpr (huRes i)), one_smul, fgkURes_def])
        (fun r hr ↦ Matrix.isRectUpperHessenberg_iff.mp
          (isRectUpperHessenberg_fgkMMat A uHat Rinv) r i hr)
  have hATY : Aᵀ * precondCols Rinv (fgkUMat A uHat Rinv) =
      fgkVMat A uHat Rinv * fgkTMat A uHat Rinv :=
    matrix_eq_of_colVec_eq fun j ↦ by
      rw [← toEuclideanLin_single_eq_colVec, toEuclideanLin_mul_apply,
        toEuclideanLin_single_eq_colVec, colVec_precondCols, colVec_fgkUMat, ← fgkYVec_def,
        colVec_mul_eq]
      simp_rw [colVec_fgkVMat]
      exact mgs_full_sum j.isLt (fgkVVec A uHat Rinv) _ (fun r ↦ fgkTMat A uHat Rinv r j)
        (fun s ↦ by
          rw [fgkTMat_apply]; split_ifs with hr _ <;> first | rfl | exact absurd s.isLt hr)
        (by rw [fgkTMat_apply_self, fgkVVec_eq, smul_smul,
              mul_inv_cancel₀ (norm_ne_zero_iff.mpr (hvAll j)), one_smul, fgkVRes_def])
        (fun r hr ↦ blockTriangular_fgkTMat A uHat Rinv (Fin.lt_def.mpr hr))
  have hFGK1 : IsFlexibleGK1 A uHat Rinv (fgkUMat A uHat Rinv) (fgkVMat A uHat Rinv)
      (fgkMMat A uHat Rinv) (fgkTMat A uHat Rinv) :=
    (isFlexibleGK1_def _ _ _ _ _ _ _).mpr ⟨hInit, isUnitaryCols_of_orthonormal hU_ortho,
      isUnitaryCols_of_orthonormal hV_ortho, isRectUpperHessenberg_fgkMMat A uHat Rinv,
      blockTriangular_fgkTMat A uHat Rinv, hAV, hATY⟩
  exact ⟨hFGK1, isFlexibleGK1_iff_isFlexibleGK2.mp hFGK1,
    fun i ↦ by rw [fgkMMat_apply_succ_self]; exact norm_pos_iff.mpr (huRes i),
    fun j ↦ by rw [fgkTMat_apply_self]; exact norm_pos_iff.mpr (hvAll j)⟩

end FGKAlgorithm

/-! ### 3. Flexible/inexact Lanczos-like relations and Krylov subspaces -/

section LanczosRelations
variable {m n : Type*} {k : ℕ} {A : Matrix m n ℝ} {uHat : EuclideanSpace ℝ m}
  {Rlast : Matrix m m ℝ} {Rinv : Fin (k + 1) → Matrix m m ℝ}
  {U : Matrix m (Fin (k + 1)) ℝ} {V : Matrix n (Fin (k + 1)) ℝ}
  {M : Matrix (Fin (k + 1)) (Fin k) ℝ} {T : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ}

/-- `lanczosHessenberg T M` is rectangular upper Hessenberg for upper-triangular `T` and
rectangular upper-Hessenberg `M`. -/
theorem isRectUpperHessenberg_lanczosHessenberg (hT : T.BlockTriangular id)
    (hM : M.IsRectUpperHessenberg) : (lanczosHessenberg T M).IsRectUpperHessenberg := by
  rw [Matrix.isRectUpperHessenberg_iff]; intro i j hij
  rw [lanczosHessenberg_apply, Matrix.mul_apply]; refine Finset.sum_eq_zero fun l _ ↦ ?_
  rcases lt_or_ge (l : ℕ) (i : ℕ) with hli | hil
  · rw [hT (show id l < id i from Fin.lt_def.mpr hli), zero_mul]
  · rw [Matrix.isRectUpperHessenberg_iff.mp hM l j (by omega), mul_zero]

/-- Subdiagonal entry formula $[\widehat{H}_k]_{j+1, j} = [T_{k+1}]_{j+1, j+1} [M_k]_{j+1, j}$. -/
theorem lanczosHessenberg_apply_succ_self (hT : T.BlockTriangular id)
    (hM : M.IsRectUpperHessenberg) (j : Fin k) :
    lanczosHessenberg T M j.succ j = T j.succ j.succ * M j.succ j := by
  rw [lanczosHessenberg_apply, Matrix.mul_apply]
  refine Finset.sum_eq_single j.succ (fun l _ hlj ↦ ?_) (fun h ↦ absurd (Finset.mem_univ _) h)
  rcases lt_trichotomy (l : ℕ) (j.succ : ℕ) with hlt | heq | hgt
  · rw [hT (show id l < id j.succ from Fin.lt_def.mpr hlt), zero_mul]
  · exact absurd (Fin.ext heq) hlj
  · rw [Matrix.isRectUpperHessenberg_iff.mp hM l j (by simp at hgt; omega), mul_zero]

/-- Flexible Lanczos-like relation $(A^\top \bar{R}_{k+1} A) V_k = V_{k+1} \widehat{H}_k$. -/
theorem IsFlexibleGK2.lanczos_mul_firstCols [Fintype m] [Fintype n]
    (h : IsFlexibleGK2 A uHat Rinv U V M T) :
    (Aᵀ * aggPrecMatrix Rinv U * A) * V.firstCols = V * lanczosHessenberg T M := by
  rcases (isFlexibleGK2_def A uHat Rinv U V M T).mp h with ⟨_, _, _, _, _, hAV, hAU⟩
  rw [Matrix.mul_assoc (Aᵀ * aggPrecMatrix Rinv U), hAV, ← Matrix.mul_assoc, hAU,
    Matrix.mul_assoc, lanczosHessenberg_def]

/-- `IsFlexibleGK2` induces `Matrix.IsRectArnoldi` for $A^\top \bar{R}_{k+1} A$. -/
theorem IsFlexibleGK2.isRectArnoldi [Fintype m] [Fintype n]
    (h : IsFlexibleGK2 A uHat Rinv U V M T) :
    (Aᵀ * aggPrecMatrix Rinv U * A).IsRectArnoldi V (lanczosHessenberg T M) := by
  rcases (isFlexibleGK2_def A uHat Rinv U V M T).mp h with ⟨_, _, hV, hM, hT, _, _⟩
  exact Matrix.isRectArnoldi_iff.mpr
    ⟨hV, isRectUpperHessenberg_lanczosHessenberg hT hM, h.lanczos_mul_firstCols⟩

/-- Flexible Lanczos-like relation derived from `IsFlexibleGK1`. -/
theorem IsFlexibleGK1.lanczos_mul_firstCols [Fintype m] [Fintype n]
    (h : IsFlexibleGK1 A uHat Rinv U V M T) :
    (Aᵀ * aggPrecMatrix Rinv U * A) * V.firstCols = V * lanczosHessenberg T M :=
  (isFlexibleGK1_iff_isFlexibleGK2.mp h).lanczos_mul_firstCols

/-- `IsFlexibleGK1` induces `Matrix.IsRectArnoldi` for $A^\top \bar{R}_{k+1} A$. -/
theorem IsFlexibleGK1.isRectArnoldi [Fintype m] [Fintype n]
    (h : IsFlexibleGK1 A uHat Rinv U V M T) :
    (Aᵀ * aggPrecMatrix Rinv U * A).IsRectArnoldi V (lanczosHessenberg T M) :=
  (isFlexibleGK1_iff_isFlexibleGK2.mp h).isRectArnoldi

/-- Inexact Lanczos-like relation
$((A + \mathcal{E}_{k+1}^{(k)})^\top R_{k+1}^{-1} A) V_k = V_{k+1} \widehat{H}_k$. -/
theorem IsInexactGK.lanczos_mul_firstCols [Fintype m] [Fintype n]
    (h : IsInexactGK A uHat Rlast Rinv U V M T) :
    ((A + inexactPerturbMatrix A Rlast Rinv U)ᵀ * Rinv (Fin.last k) * A) * V.firstCols =
      V * lanczosHessenberg T M := by
  rcases (isInexactGK_def A uHat Rlast Rinv U V M T).mp h with ⟨_, _, _, _, _, hAV, hAU⟩
  rw [Matrix.mul_assoc (_ * Rinv (Fin.last k)), hAV, ← Matrix.mul_assoc, hAU,
    Matrix.mul_assoc, lanczosHessenberg_def]

/-- `IsInexactGK` induces `Matrix.IsRectArnoldi` for
$(A + \mathcal{E}_{k+1}^{(k)})^\top R_{k+1}^{-1} A$. -/
theorem IsInexactGK.isRectArnoldi [Fintype m] [Fintype n]
    (h : IsInexactGK A uHat Rlast Rinv U V M T) :
    ((A + inexactPerturbMatrix A Rlast Rinv U)ᵀ * Rinv (Fin.last k) * A).IsRectArnoldi
      V (lanczosHessenberg T M) := by
  rcases (isInexactGK_def A uHat Rlast Rinv U V M T).mp h with ⟨_, _, hV, hM, hT, _, _⟩
  exact Matrix.isRectArnoldi_iff.mpr
    ⟨hV, isRectUpperHessenberg_lanczosHessenberg hT hM, h.lanczos_mul_firstCols⟩

private lemma init_vec_eq_smul_colVec_zero [Fintype m] [DecidableEq m] [Fintype n]
    (hFGK : IsFlexibleGK1 A uHat Rinv U V M T) :
    (Aᵀ * aggPrecMatrix Rinv U).toEuclideanLin uHat = (‖uHat‖ * T 0 0) • colVec V 0 := by
  rcases (isFlexibleGK2_def A uHat Rinv U V M T).mp (isFlexibleGK1_iff_isFlexibleGK2.mp hFGK) with
    ⟨hInit, _, _, _, hT, _, hAU⟩
  conv_lhs => rw [show uHat = U.toEuclideanLin (‖uHat‖ • EuclideanSpace.single 0 1) by
    rw [map_smul, toEuclideanLin_single_eq_colVec, hInit]]
  rw [← toEuclideanLin_mul_apply, hAU, map_smul, toEuclideanLin_single_eq_colVec, colVec_mul_eq,
    Finset.sum_eq_single (0 : Fin (k + 1)), smul_smul]
  · intro j _ hj0
    simp [hT (Fin.lt_def.mpr (Nat.pos_of_ne_zero fun h0 ↦ hj0 (Fin.ext h0)) : id (0 : _) < id j)]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma lanczos_apply_colVec_firstCols [Fintype m] [Fintype n] [DecidableEq n]
    (hFGK : IsFlexibleGK1 A uHat Rinv U V M T) (s : Fin k) (hs1 : (s : ℕ) + 1 < k) :
    (Aᵀ * aggPrecMatrix Rinv U * A).toEuclideanLin (colVec V.firstCols s) =
      (∑ r : Fin ((s : ℕ) + 1), lanczosHessenberg T M (Fin.castLE s.succ.isLt.le r) s •
        colVec V.firstCols ⟨r, r.isLt.trans hs1⟩) +
      lanczosHessenberg T M s.succ s • colVec V.firstCols ⟨(s : ℕ) + 1, hs1⟩ := by
  have hFGK2 := isFlexibleGK1_iff_isFlexibleGK2.mp hFGK
  rcases (isFlexibleGK2_def A uHat Rinv U V M T).mp hFGK2 with ⟨_, _, _, hM, hT, _, _⟩
  rw [← toEuclideanLin_single_eq_colVec V.firstCols s, ← toEuclideanLin_mul_apply,
    hFGK2.lanczos_mul_firstCols, toEuclideanLin_single_eq_colVec, colVec_mul_eq,
    sum_fin_split_prefix s.succ.isLt
      (fun i ↦ lanczosHessenberg T M i s • colVec V i) fun i hi ↦ by
        rw [Matrix.isRectUpperHessenberg_iff.mp (isRectUpperHessenberg_lanczosHessenberg hT hM)
          i s hi, zero_smul]]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ ↦ ?_) ?_ <;>
    exact (by rw [colVec_firstCols_eq]; rfl)

private lemma pow_aggPrecMatrix_mem_prefix [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (hFGK : IsFlexibleGK1 A uHat Rinv U V M T) (j : ℕ) (hj : j < k) :
    (((Aᵀ * aggPrecMatrix Rinv U * A).toEuclideanLin ^ j)
        ((Aᵀ * aggPrecMatrix Rinv U).toEuclideanLin uHat)) ∈
      Submodule.span ℝ (colVec V.firstCols '' {s : Fin k | (s : ℕ) ≤ j}) := by
  induction j with
  | zero =>
    change (Aᵀ * aggPrecMatrix Rinv U).toEuclideanLin uHat ∈ _
    rw [init_vec_eq_smul_colVec_zero hFGK, show colVec V 0 = colVec V.firstCols ⟨0, hj⟩ by
      rw [colVec_firstCols_eq]; congr 1]
    exact Submodule.smul_mem _ _
      (Submodule.subset_span ⟨⟨0, hj⟩, show ((⟨0, hj⟩ : Fin k) : ℕ) ≤ 0 from le_rfl, rfl⟩)
  | succ j ih =>
    rw [pow_succ']; change (Aᵀ * aggPrecMatrix Rinv U * A).toEuclideanLin _ ∈ _
    refine Submodule.span_induction ?_ (by simp)
      (fun x y _ _ hx hy ↦ by rw [map_add]; exact add_mem hx hy)
      (fun c x _ hx ↦ by rw [map_smul]; exact Submodule.smul_mem _ c hx) (ih (by omega))
    rintro _ ⟨s, hsj, rfl⟩; have hs1 : (s : ℕ) + 1 < k := by dsimp at hsj; omega
    rw [lanczos_apply_colVec_firstCols hFGK s hs1]
    exact add_mem
      (Submodule.sum_mem _ fun r _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span
        ⟨⟨r, r.isLt.trans hs1⟩, by dsimp at hsj ⊢; have := r.isLt; omega, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span
        ⟨⟨(s : ℕ) + 1, hs1⟩, by dsimp at hsj ⊢; omega, rfl⟩))

/-- Unconditional inclusion $\mathcal{K}_k(A^\top \bar{R}_{k+1} A, A^\top \bar{R}_{k+1} \hat{u})
\subseteq \mathcal{R}(V_k)$ under `IsFlexibleGK1`. -/
theorem krylovSubspace_aggPrecMatrix_le_colRange_firstCols [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (hFGK : IsFlexibleGK1 A uHat Rinv U V M T) :
    Module.End.krylovSubspace (Aᵀ * aggPrecMatrix Rinv U * A).toEuclideanLin
      ((Aᵀ * aggPrecMatrix Rinv U).toEuclideanLin uHat) k ≤ colRange V.firstCols := by
  rw [Module.End.krylovSubspace_def, Submodule.span_le]; rintro _ ⟨j, hj : j < k, rfl⟩
  exact (Submodule.span_le.mpr (by rintro _ ⟨s, _, rfl⟩; exact colVec_mem_colRange V.firstCols s))
    (pow_aggPrecMatrix_mem_prefix hFGK j hj)

/-- Unconditional coincidence of the flexible and inexact normal-equations Krylov subspaces. -/
theorem krylovSubspace_aggPrecMatrix_eq_inexact [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (hRlast : Rlast.IsSymm) (hSymm : ∀ i, (Rinv i).IsSymm)
    (hInv : Rlast * Rinv (Fin.last k) = 1) (hFGK : IsFlexibleGK1 A uHat Rinv U V M T) :
    Module.End.krylovSubspace (Aᵀ * aggPrecMatrix Rinv U * A).toEuclideanLin
        ((Aᵀ * aggPrecMatrix Rinv U).toEuclideanLin uHat) k =
      Module.End.krylovSubspace
        ((A + inexactPerturbMatrix A Rlast Rinv U)ᵀ * Rinv (Fin.last k) * A).toEuclideanLin
        (((A + inexactPerturbMatrix A Rlast Rinv U)ᵀ * Rinv (Fin.last k)).toEuclideanLin uHat)
        k := by
  have hiGK := (isFlexibleGK1_iff_isInexactGK hRlast hSymm hInv).mp hFGK
  rcases (isFlexibleGK1_def A uHat Rinv U V M T).mp hFGK with ⟨hInit, hU, _, _, _, _, _⟩
  have huMem : uHat ∈ colRange U := mem_colRange_iff.mpr
    ⟨‖uHat‖ • EuclideanSpace.single 0 1, by rw [map_smul, toEuclideanLin_single_eq_colVec, hInit]⟩
  have hb := add_inexactPerturbMatrix_transpose_mul_toEuclideanLin_of_mem_colRange
    A hRlast hSymm hInv hU huMem
  let L₁ := (Aᵀ * aggPrecMatrix Rinv U * A).toEuclideanLin
  let L₂ := ((A + inexactPerturbMatrix A Rlast Rinv U)ᵀ * Rinv (Fin.last k) * A).toEuclideanLin
  have hIter : ∀ j < k, (L₁ ^ j) ((Aᵀ * aggPrecMatrix Rinv U).toEuclideanLin uHat) =
      (L₂ ^ j) (((A + inexactPerturbMatrix A Rlast Rinv U)ᵀ *
        Rinv (Fin.last k)).toEuclideanLin uHat) := by
    intro j hj; induction j with
    | zero => exact hb.symm
    | succ j ih =>
      rcases mem_colRange_iff.mp ((Submodule.span_le.mpr
        (by rintro _ ⟨s, _, rfl⟩; exact colVec_mem_colRange V.firstCols s))
        (pow_aggPrecMatrix_mem_prefix hFGK j (by omega))) with ⟨c, hc⟩
      have hOn : L₁ (V.firstCols.toEuclideanLin c) = L₂ (V.firstCols.toEuclideanLin c) := by
        dsimp only [L₁, L₂]; rw [← toEuclideanLin_mul_apply, ← toEuclideanLin_mul_apply,
          hFGK.lanczos_mul_firstCols, hiGK.lanczos_mul_firstCols]
      rw [pow_succ', pow_succ']; exact (hc ▸ hOn).trans (congr_arg _ (ih (by omega)))
  rw [Module.End.krylovSubspace_def, Module.End.krylovSubspace_def]; congr 1; ext x
  simp only [Set.mem_image, Set.mem_Iio]
  exact ⟨fun ⟨j, hj, hx⟩ ↦ ⟨j, hj, by rwa [← hIter j hj]⟩,
    fun ⟨j, hj, hx⟩ ↦ ⟨j, hj, by rwa [hIter j hj]⟩⟩

/-- Unconditional inclusion of the inexact Krylov subspace into $\mathcal{R}(V_k)$. -/
theorem krylovSubspace_inexact_le_colRange_firstCols [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (hRlast : Rlast.IsSymm) (hSymm : ∀ i, (Rinv i).IsSymm)
    (hInv : Rlast * Rinv (Fin.last k) = 1) (hFGK : IsFlexibleGK1 A uHat Rinv U V M T) :
    Module.End.krylovSubspace
      ((A + inexactPerturbMatrix A Rlast Rinv U)ᵀ * Rinv (Fin.last k) * A).toEuclideanLin
      (((A + inexactPerturbMatrix A Rlast Rinv U)ᵀ * Rinv (Fin.last k)).toEuclideanLin uHat)
      k ≤ colRange V.firstCols := by
  rw [← krylovSubspace_aggPrecMatrix_eq_inexact hRlast hSymm hInv hFGK]
  exact krylovSubspace_aggPrecMatrix_le_colRange_firstCols hFGK

/-- Exact Krylov subspace characterization $\mathcal{R}(V_k) =
\mathcal{K}_k(A^\top \bar{R}_{k+1} A, A^\top \bar{R}_{k+1} \hat{u})$ under non-breakdown. -/
theorem colRange_firstCols_eq_krylovSubspace_aggPrecMatrix [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (hFGK : IsFlexibleGK1 A uHat Rinv U V M T) (huHat : uHat ≠ 0)
    (hTdiag : ∀ i : Fin k, T i.castSucc i.castSucc ≠ 0)
    (hMsub : ∀ j : Fin k, (j : ℕ) + 1 < k → M j.succ j ≠ 0) :
    colRange V.firstCols =
      Module.End.krylovSubspace (Aᵀ * aggPrecMatrix Rinv U * A).toEuclideanLin
        ((Aᵀ * aggPrecMatrix Rinv U).toEuclideanLin uHat) k := by
  rcases (isFlexibleGK1_def A uHat Rinv U V M T).mp hFGK with ⟨_, _, _, hM, hT, _, _⟩
  let L := (Aᵀ * aggPrecMatrix Rinv U * A).toEuclideanLin
  let b := (Aᵀ * aggPrecMatrix Rinv U).toEuclideanLin uHat
  have hUnSmul {S : Submodule ℝ (EuclideanSpace ℝ n)} {c : ℝ} {x : EuclideanSpace ℝ n}
      (hc : c ≠ 0) (hx : c • x ∈ S) : x ∈ S := by
    simpa [smul_smul, inv_mul_cancel₀ hc] using S.smul_mem c⁻¹ hx
  have hMapSucc (r : ℕ) {x : EuclideanSpace ℝ n} (hx : x ∈ Module.End.krylovSubspace L b r) :
      L x ∈ Module.End.krylovSubspace L b (r + 1) := by
    refine (show Module.End.krylovSubspace L b r ≤
      (Module.End.krylovSubspace L b (r + 1)).comap L from ?_) hx
    rw [Module.End.krylovSubspace_def, Submodule.span_le]; rintro _ ⟨q, hq : q < r, rfl⟩
    change L ((L ^ q) b) ∈ Module.End.krylovSubspace L b (r + 1)
    rw [show L ((L ^ q) b) = (L ^ (q + 1)) b by rw [pow_succ']; rfl]
    exact Module.End.pow_apply_mem_krylovSubspace L b (Nat.succ_lt_succ hq)
  have hPrefix : ∀ (j : ℕ) (hj : j < k) (r : ℕ) (hr : r ≤ j),
      colVec V.firstCols ⟨r, Nat.lt_of_le_of_lt hr hj⟩ ∈
        Module.End.krylovSubspace L b (j + 1) := by
    intro j; induction j with
    | zero =>
      intro hj r hr; obtain rfl := Nat.le_zero.mp hr
      have hb_eq : b = (‖uHat‖ * T (⟨0, hj⟩ : Fin k).castSucc (⟨0, hj⟩ : Fin k).castSucc) •
          colVec V.firstCols ⟨0, hj⟩ := by
        have h1 := init_vec_eq_smul_colVec_zero hFGK
        have hV0 : colVec V 0 = colVec V.firstCols ⟨0, hj⟩ := by rw [colVec_firstCols_eq]; congr 1
        rwa [hV0] at h1
      exact hUnSmul (mul_ne_zero (norm_ne_zero_iff.mpr huHat) (hTdiag ⟨0, hj⟩))
        (hb_eq ▸ Module.End.mem_krylovSubspace_self (f := L) (v := b) le_rfl)
    | succ j ih =>
      intro hj1 r hr; have hj : j < k := by omega
      rcases Nat.of_le_succ hr with hrj | rfl
      · exact Module.End.krylovSubspace_mono L b (Nat.le_succ _) (ih hj r hrj)
      · let jf : Fin k := ⟨j, hj⟩
        have hSumMem : (∑ q : Fin (j + 1),
            lanczosHessenberg T M (Fin.castLE jf.succ.isLt.le q) jf •
              colVec V.firstCols ⟨q, q.isLt.trans hj1⟩) ∈
                Module.End.krylovSubspace L b (j + 2) :=
          Submodule.sum_mem _ fun q _ ↦ Submodule.smul_mem _ _
            (Module.End.krylovSubspace_mono L b (Nat.le_succ _)
              (ih hj q (Nat.le_of_lt_succ q.isLt)))
        have hDiff : lanczosHessenberg T M jf.succ jf • colVec V.firstCols ⟨j + 1, hj1⟩ ∈
            Module.End.krylovSubspace L b (j + 2) := by
          have hsub := sub_mem (hMapSucc (j + 1) (ih hj j le_rfl)) hSumMem
          change L (colVec V.firstCols jf) - _ ∈ _ at hsub
          rwa [lanczos_apply_colVec_firstCols hFGK jf hj1, add_sub_cancel_left] at hsub
        have hSubNe : lanczosHessenberg T M jf.succ jf ≠ 0 := by
          rw [lanczosHessenberg_apply_succ_self hT hM jf, show T jf.succ jf.succ =
            T (⟨j + 1, hj1⟩ : Fin k).castSucc (⟨j + 1, hj1⟩ : Fin k).castSucc by congr 1]
          exact mul_ne_zero (hTdiag ⟨j + 1, hj1⟩) (hMsub jf hj1)
        exact hUnSmul hSubNe hDiff
  apply le_antisymm _ (krylovSubspace_aggPrecMatrix_le_colRange_firstCols hFGK)
  rw [colRange_eq_span_colVec, Submodule.span_le]; rintro _ ⟨s, rfl⟩
  exact Module.End.krylovSubspace_mono L b s.isLt (hPrefix s s.isLt s le_rfl)

/-- Exact inexact Krylov subspace characterization under non-breakdown. -/
theorem colRange_firstCols_eq_krylovSubspace_inexact [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (hRlast : Rlast.IsSymm) (hSymm : ∀ i, (Rinv i).IsSymm)
    (hInv : Rlast * Rinv (Fin.last k) = 1) (hFGK : IsFlexibleGK1 A uHat Rinv U V M T)
    (huHat : uHat ≠ 0) (hTdiag : ∀ i : Fin k, T i.castSucc i.castSucc ≠ 0)
    (hMsub : ∀ j : Fin k, (j : ℕ) + 1 < k → M j.succ j ≠ 0) :
    colRange V.firstCols =
      Module.End.krylovSubspace
        ((A + inexactPerturbMatrix A Rlast Rinv U)ᵀ * Rinv (Fin.last k) * A).toEuclideanLin
        (((A + inexactPerturbMatrix A Rlast Rinv U)ᵀ * Rinv (Fin.last k)).toEuclideanLin uHat)
        k := by
  rw [← krylovSubspace_aggPrecMatrix_eq_inexact hRlast hSymm hInv hFGK]
  exact colRange_firstCols_eq_krylovSubspace_aggPrecMatrix hFGK huHat hTdiag hMsub

end LanczosRelations

/-! ### 4. Inexact Arnoldi comparison -/

section InexactArnoldiComparison
variable {m n : Type*} [Fintype m] [Fintype n]

/-- Action of $\widetilde{\mathcal{E}}_k^{(k)}$ on `V.firstCols` for orthonormal `V`. -/
theorem arnoldiPerturbMatrix_mul_firstCols {k : ℕ} (A : Matrix m n ℝ)
    (Rinv : Fin (k + 1) → Matrix m m ℝ) {V : Matrix n (Fin (k + 1)) ℝ} (hV : V.IsUnitaryCols) :
    arnoldiPerturbMatrix A Rinv V * V.firstCols =
      Matrix.of fun r (j : Fin k) ↦
        ((Aᵀ * precErrorMatrix Rinv j.castSucc * A) *ᵥ fun s ↦ V s j.castSucc) r := by
  classical
  have hVtV := transpose_mul_self_of_isUnitaryCols hV
  refine matrix_eq_of_colVec_eq fun j ↦ ?_
  rw [← toEuclideanLin_single_eq_colVec, toEuclideanLin_mul_apply,
    toEuclideanLin_single_eq_colVec, colVec_firstCols_eq, arnoldiPerturbMatrix_def,
    toEuclideanLin_mul_apply, map_sum, LinearMap.sum_apply]
  have hterm (i : Fin k) :
      (precErrorMatrix Rinv i.castSucc * A *
        Matrix.vecMulVec (fun r ↦ V r i.castSucc) (fun s ↦ V s i.castSucc)).toEuclideanLin
          (colVec V j.castSucc) =
      if i = j then (precErrorMatrix Rinv j.castSucc * A).toEuclideanLin (colVec V j.castSucc)
      else 0 := by
    rw [toEuclideanLin_mul_apply, vecMulVec_col_toEuclideanLin, inner_colVec_colVec, hVtV,
      Matrix.one_apply]
    simp only [(Fin.castSucc_injective k).eq_iff]
    split_ifs with hij <;> [subst hij; skip] <;> simp
  simp_rw [hterm]; simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    ← toEuclideanLin_mul_apply, ← Matrix.mul_assoc]
  have hof : (colVec V j.castSucc).ofLp = fun s ↦ V s j.castSucc :=
    funext (colVec_ofLp_apply V j.castSucc)
  apply WithLp.ofLp_injective 2; ext r
  simp [toEuclideanLin, toLpLin_apply, hof, Matrix.mul_assoc]

/-- Columnwise identity $(A^\top R_{k+1}^{-1} A + \widetilde{\mathcal{E}}_k^{(k)}) V_k =
[A^\top R_1^{-1} A v_1, \dots, A^\top R_k^{-1} A v_k]$ when `V` has orthonormal columns. -/
theorem add_arnoldiPerturbMatrix_mul_firstCols {k : ℕ} (A : Matrix m n ℝ)
    (Rinv : Fin (k + 1) → Matrix m m ℝ) {V : Matrix n (Fin (k + 1)) ℝ} (hV : V.IsUnitaryCols) :
    (Aᵀ * Rinv (Fin.last k) * A + arnoldiPerturbMatrix A Rinv V) * V.firstCols =
      Matrix.of fun r (j : Fin k) ↦
        ((Aᵀ * Rinv j.castSucc * A) *ᵥ fun s ↦ V s j.castSucc) r := by
  rw [Matrix.add_mul, arnoldiPerturbMatrix_mul_firstCols A Rinv hV]; ext r j
  have h1 : ((Aᵀ * Rinv (Fin.last k) * A) * V.firstCols) r j =
      ((Aᵀ * Rinv (Fin.last k) * A) *ᵥ fun s ↦ V s j.castSucc) r := by
    simp [Matrix.mul_apply, mulVec, dotProduct, Matrix.firstCols_apply]
  have h2 : Aᵀ * Rinv (Fin.last k) * A + Aᵀ * precErrorMatrix Rinv j.castSucc * A =
      Aᵀ * Rinv j.castSucc * A := by
    rw [precErrorMatrix_def, Matrix.mul_sub, Matrix.sub_mul]; abel
  rw [Matrix.add_apply, h1, Matrix.of_apply, Matrix.of_apply, ← Pi.add_apply,
    ← Matrix.add_mulVec, h2]

/-- Concrete `Fin 2` (`k = 1`) witness with SPD diagonal preconditioners satisfying
`IsFlexibleGK1` where $(A^\top \bar{R}_2 A) V_1 \ne
(A^\top R_2^{-1} A + \widetilde{\mathcal{E}}_1^{(1)}) V_1$. -/
theorem exists_isFlexibleGK1_lanczos_ne_inexactArnoldi_fin_two :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (uHat : EuclideanSpace ℝ (Fin 2))
      (Rinv : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) (U V : Matrix (Fin 2) (Fin 2) ℝ)
      (M : Matrix (Fin 2) (Fin 1) ℝ) (T : Matrix (Fin 2) (Fin 2) ℝ),
      (∀ i : Fin 2, (∃ d : Fin 2 → ℝ, Rinv i = Matrix.diagonal d) ∧ (Rinv i).PosDef) ∧
      IsFlexibleGK1 A uHat Rinv U V M T ∧
      (Aᵀ * aggPrecMatrix Rinv U * A) * V.firstCols ≠
        (Aᵀ * Rinv (Fin.last 1) * A + arnoldiPerturbMatrix A Rinv V) * V.firstCols := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![1, 1]]
  let uHat : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let Rinv : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
    ![Matrix.diagonal ![1, 1], Matrix.diagonal ![1, 2]]
  let M : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
  let T : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 2], ![0, 2]]
  have hUnit : (1 : Matrix (Fin 2) (Fin 2) ℝ).IsUnitaryCols := by
    rw [Matrix.isUnitaryCols_iff]; simp
  have hFGK1 : IsFlexibleGK1 A uHat Rinv 1 1 M T := by
    rw [isFlexibleGK1_def]; refine ⟨?_, hUnit, hUnit, ?_, ?_, ?_, ?_⟩
    · rw [show ‖uHat‖ = 1 by simp [uHat], one_smul]; apply WithLp.ofLp_injective 2; ext i
      fin_cases i <;> simp [uHat, colVec_ofLp_apply, EuclideanSpace.single]
    · rw [Matrix.isRectUpperHessenberg_iff]; intro i j hij
      fin_cases i <;> fin_cases j <;> simp at hij
    · intro i j hij; change (j : ℕ) < (i : ℕ) at hij
      fin_cases i <;> fin_cases j <;> simp [T] at hij ⊢
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [A, M, Matrix.mul_apply, Matrix.firstCols_apply, Matrix.one_apply]
    · ext i j; fin_cases i <;> fin_cases j <;> simp [A, Rinv, T, precondCols_apply,
        Matrix.mul_apply, mulVec, dotProduct, Fin.sum_univ_two]
  refine ⟨A, uHat, Rinv, 1, 1, M, T, fun i ↦ ?_, hFGK1, fun hEq ↦ ?_⟩
  · fin_cases i <;> exact ⟨⟨_, rfl⟩, Matrix.PosDef.diagonal fun j ↦ by fin_cases j <;> norm_num⟩
  · rw [hFGK1.lanczos_mul_firstCols, add_arnoldiPerturbMatrix_mul_firstCols A Rinv hUnit] at hEq
    have h00 := congr_fun (congr_fun hEq 0) 0
    simp [T, M, A, Rinv, lanczosHessenberg_apply, Matrix.mul_apply, Matrix.one_apply,
      mulVec, dotProduct, Fin.sum_univ_two] at h00

end InexactArnoldiComparison

end Papers.arxiv_2510_18865
