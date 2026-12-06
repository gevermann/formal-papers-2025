module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuexin Cao, Yibei Li, Zhuo Zou, Xiaoming
   Hu, "Inverse Continuous-Time Linear Quadratic Regulator: From Control Cost Matrix to Entire
   Cost Reconstruction", arXiv:2510.04083, https://arxiv.org/abs/2510.04083. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import PaperLib.Optimization.Control.Riccati.ContinuousFiniteHorizon
public import Mathlib.Algebra.Order.Star.Real

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Preliminaries and Problem Formulations for Continuous-Time Inverse LQR

Linear-algebraic, spectral, and differential-equation preliminaries for continuous-time
finite-horizon inverse linear quadratic regulation (LQR): real pseudoinverse and rank-nullspace
helpers, orthogonal direct-sum decomposition, Cayley–Hamilton span reduction, pointwise
admissibility and Jameson–Kreindler solvability, spectral/rank transfer between `K * B` and
`B * K`, and solution-set formulations for inverse LQR problems.

## Main declarations

- `Papers.«arxiv-2510.04083».isSymm_pinv`, `Papers.«arxiv-2510.04083».posSemidef_pinv`,
  `Papers.«arxiv-2510.04083».mul_pinv_mul_eq_self_of_range_le`,
  `Papers.«arxiv-2510.04083».range_mulVecLin_eq_of_le_of_rank_eq`,
  `Papers.«arxiv-2510.04083».mul_pinv_mul_eq_of_range_eq`,
  `Papers.«arxiv-2510.04083».mul_pinv_mul_eq_self_of_rank_eq`,
  `Papers.«arxiv-2510.04083».ker_mulVecLin_eq_of_le_of_rank_eq`,
  `Papers.«arxiv-2510.04083».mul_eq_zero_of_mul_mul_eq_zero_of_rank_eq`,
  `Papers.«arxiv-2510.04083».isCompl_range_mulVecLin_ker_transpose`,
  `Papers.«arxiv-2510.04083».existsUnique_add_range_ker_transpose`,
  `Papers.«arxiv-2510.04083».pow_mem_span_range_fin`,
  `Papers.«arxiv-2510.04083».pow_mem_span_range_fin_of_le`.
- `Papers.«arxiv-2510.04083».HasRealEigenbasis`, `Papers.«arxiv-2510.04083».HasNonposEigenvalues`,
  `Papers.«arxiv-2510.04083».IsAdmissibleGainAt`,
  `Papers.«arxiv-2510.04083».IsStrictAdmissibleGainAt`,
  `Papers.«arxiv-2510.04083».exists_posDef_posSemidef_feedbackEq_iff`,
  `Papers.«arxiv-2510.04083».exists_posDef_posDef_feedbackEq_iff`,
  `Papers.«arxiv-2510.04083».forall_isAdmissibleGainAt_of_const_feedbackEq`.
- `Papers.«arxiv-2510.04083».exists_neg_eigenvectors_of_isAdmissibleGainAt`,
  `Papers.«arxiv-2510.04083».properties_BK_of_eigenbasis`,
  `Papers.«arxiv-2510.04083».hasRealEigenbasis_mul_comm_of_isAdmissibleGainAt`,
  `Papers.«arxiv-2510.04083».hasNonposEigenvalues_mul_comm_of_isAdmissibleGainAt`,
  `Papers.«arxiv-2510.04083».rank_mul_comm_of_isAdmissibleGainAt`.
- `Papers.«arxiv-2510.04083».symmAdmissibleR`, `Papers.«arxiv-2510.04083».IsGeneratedFeedback`,
  `Papers.«arxiv-2510.04083».problem1aSolutions`, `Papers.«arxiv-2510.04083».problem1bSolutions`,
  `Papers.«arxiv-2510.04083».problem2aQSolutions`,
  `Papers.«arxiv-2510.04083».problem2aFSolutions`, `Papers.«arxiv-2510.04083».problem2bSolutions`,
  `Papers.«arxiv-2510.04083».mem_problem1aSolutions_iff_isGeneratedFeedback`.

## Source correspondence

Corresponds to `arXiv:2510.04083v1` (`jssc-module.tex`):
- `Lemma 2.1` (`jssc-module.tex:198`): `HasRealEigenbasis`, `HasNonposEigenvalues`,
  `IsAdmissibleGainAt`, `IsStrictAdmissibleGainAt`, `exists_posDef_posSemidef_feedbackEq_iff`,
  `exists_posDef_posDef_feedbackEq_iff`, `forall_isAdmissibleGainAt_of_const_feedbackEq`.
- `Problem 2.2` (`jssc-module.tex:213`): `problem1aSolutions`, `problem1bSolutions`,
  `mem_problem1aSolutions_iff_isGeneratedFeedback`.
- `Problem 2.3` (`jssc-module.tex:227`): `symmAdmissibleR`, `problem2aQSolutions`,
  `problem2aFSolutions`,
  `problem2bSolutions`.
- `Proposition 3.3` (`jssc-module.tex:327`) & Appendix A (`jssc-module.tex:1114`):
  `exists_neg_eigenvectors_of_isAdmissibleGainAt`, `properties_BK_of_eigenbasis`,
  `hasRealEigenbasis_mul_comm_of_isAdmissibleGainAt`,
  `hasNonposEigenvalues_mul_comm_of_isAdmissibleGainAt`, `rank_mul_comm_of_isAdmissibleGainAt`.
- `Lemma 3.4` (`jssc-module.tex:342`): `isCompl_range_mulVecLin_ker_transpose`,
  `existsUnique_add_range_ker_transpose`.
- `Lemma 4.1` (`jssc-module.tex:561`): `pow_mem_span_range_fin`, `pow_mem_span_range_fin_of_le`.
-/

public section

open Matrix

namespace Papers.arxiv_2510_04083

private lemma transpose_mulVec_dotProduct {n m : Type*} [Fintype n] [Fintype m]
    (M : Matrix n m ℝ) (x : n → ℝ) (y : m → ℝ) : Mᵀ *ᵥ x ⬝ᵥ y = x ⬝ᵥ (M *ᵥ y) := by
  rw [dotProduct_mulVec, ← vecMul_transpose, transpose_transpose]

private lemma mul_eq_mul_diagonal_iff {m : Type*} [Fintype m] [DecidableEq m]
    (M V : Matrix m m ℝ) (d : m → ℝ) :
    M * V = V * diagonal d ↔ ∀ j, M *ᵥ V.col j = d j • V.col j := by
  constructor
  · intro h j; ext i; have hij := congrFun₂ h i j
    rw [Matrix.mul_diagonal] at hij
    simpa [Matrix.mul_apply, mulVec, dotProduct, col_apply, mul_comm] using hij
  · intro h; ext i j; have hcol := congrFun (h j) i
    rw [Matrix.mul_diagonal]
    simpa [Matrix.mul_apply, mulVec, dotProduct, col_apply, mul_comm] using hcol

private lemma spectral_real_factors {m : Type*} [Fintype m] [DecidableEq m]
    {M : Matrix m m ℝ} (hM : M.IsHermitian) :
    let U : Matrix m m ℝ := hM.eigenvectorUnitary
    U * Uᵀ = 1 ∧ Uᵀ * U = 1 ∧ IsUnit U ∧ M = U * diagonal hM.eigenvalues * Uᵀ := by
  intro U
  have h1 : U * Uᵀ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_mul_star_self hM.eigenvectorUnitary
  have h2 : Uᵀ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self hM.eigenvectorUnitary
  exact ⟨h1, h2, Units.isUnit ⟨U, Uᵀ, h1, h2⟩, by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial] using hM.spectral_theorem⟩

/-! ### 1. Real Moore–Penrose Pseudoinverse, Rank-Nullspace, and Orthogonal Complements -/

section PinvAndRankHelpers

/-- The Moore–Penrose pseudoinverse of a real symmetric matrix is symmetric. -/
theorem isSymm_pinv {m : Type*} [Fintype m] {A : Matrix m m ℝ} (hA : A.IsSymm) :
    A.pinv.IsSymm := by
  change A.pinvᵀ = A.pinv
  rw [← conjTranspose_eq_transpose_of_trivial, ← pinv_conjTranspose,
    conjTranspose_eq_transpose_of_trivial, hA.eq]

/-- The Moore–Penrose pseudoinverse of a real positive semidefinite matrix is positive
semidefinite. -/
theorem posSemidef_pinv {m : Type*} [Fintype m] {A : Matrix m m ℝ} (hA : A.PosSemidef) :
    A.pinv.PosSemidef := by
  have hsymm : A.pinvᴴ = A.pinv := by rw [← pinv_conjTranspose, hA.isHermitian.eq]
  rw [show A.pinv = A.pinvᴴ * A * A.pinv by rw [hsymm, pinv_mul_self_mul_pinv]]
  exact hA.conjTranspose_mul_mul_same A.pinv

/-- Left projection identity for the Moore–Penrose pseudoinverse: if the column space of `C` is
contained in the column space of `A`, then `A * A.pinv * C = C`. -/
theorem mul_pinv_mul_eq_self_of_range_le {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    {A : Matrix m n ℝ} {C : Matrix m p ℝ}
    (h : LinearMap.range C.mulVecLin ≤ LinearMap.range A.mulVecLin) :
    A * A.pinv * C = C := by
  classical
  apply Matrix.ext_of_mulVec_single; intro j
  obtain ⟨x, hx⟩ := h ⟨Pi.single j 1, rfl⟩
  simp only [mulVecLin_apply] at hx
  rw [← mulVec_mulVec, ← hx, mulVec_mulVec, mul_pinv_mul_self]

/-- Subspace range equality from inclusion and equal matrix rank. -/
theorem range_mulVecLin_eq_of_le_of_rank_eq {m n p : Type*} [Fintype n] [Fintype p]
    {A : Matrix m n ℝ} {C : Matrix m p ℝ}
    (hle : LinearMap.range A.mulVecLin ≤ LinearMap.range C.mulVecLin)
    (hrank : A.rank = C.rank) :
    LinearMap.range A.mulVecLin = LinearMap.range C.mulVecLin :=
  Submodule.eq_of_le_of_finrank_eq hle (by simpa only [Matrix.rank] using hrank)

/-- Left projection identity `A * A.pinv * C = C` whenever `A` and `C` share the same column
space. -/
theorem mul_pinv_mul_eq_of_range_eq {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    {A : Matrix m n ℝ} {C : Matrix m p ℝ}
    (heq : LinearMap.range A.mulVecLin = LinearMap.range C.mulVecLin) :
    A * A.pinv * C = C :=
  mul_pinv_mul_eq_self_of_range_le heq.symm.le

/-- Left projection identity `A * A.pinv * C = C` from `range A ≤ range C` and `A.rank = C.rank`.
-/
theorem mul_pinv_mul_eq_self_of_rank_eq {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    {A : Matrix m n ℝ} {C : Matrix m p ℝ}
    (hle : LinearMap.range A.mulVecLin ≤ LinearMap.range C.mulVecLin)
    (hrank : A.rank = C.rank) :
    A * A.pinv * C = C :=
  mul_pinv_mul_eq_of_range_eq (range_mulVecLin_eq_of_le_of_rank_eq hle hrank)

/-- Right-factor specialization of `mul_pinv_mul_eq_self_of_rank_eq`: if `(C * M).rank = C.rank`,
then `(C * M) * (C * M).pinv * C = C`. -/
theorem mul_mul_pinv_mul_eq_self_of_rank_eq {m p n : Type*} [Fintype m] [Fintype p] [Fintype n]
    (C : Matrix m p ℝ) (M : Matrix p n ℝ) (hrank : (C * M).rank = C.rank) :
    (C * M) * (C * M).pinv * C = C := by
  refine mul_pinv_mul_eq_self_of_rank_eq ?_ hrank
  rw [mulVecLin_mul]
  exact LinearMap.range_comp_le_range M.mulVecLin C.mulVecLin

/-- Kernel equality from kernel inclusion and equal matrix rank. -/
theorem ker_mulVecLin_eq_of_le_of_rank_eq {m n p : Type*} [Fintype n]
    {A : Matrix m n ℝ} {C : Matrix p n ℝ}
    (hle : LinearMap.ker A.mulVecLin ≤ LinearMap.ker C.mulVecLin) (hrank : C.rank = A.rank) :
    LinearMap.ker C.mulVecLin = LinearMap.ker A.mulVecLin := by
  have hA := A.mulVecLin.finrank_range_add_finrank_ker
  have hC := C.mulVecLin.finrank_range_add_finrank_ker
  rw [← Matrix.rank, Module.finrank_fintype_fun_eq_card] at hA hC
  rw [hrank] at hC
  exact (Submodule.eq_of_le_of_finrank_eq hle (by omega)).symm

/-- Rank-preserving left cancellation from zero: if `(C * A).rank = A.rank` and `C * A * M = 0`,
then `A * M = 0`. -/
theorem mul_eq_zero_of_mul_mul_eq_zero_of_rank_eq {m n p q : Type*} [Fintype m] [Fintype n]
    {C : Matrix p m ℝ} {A : Matrix m n ℝ} {M : Matrix n q ℝ}
    (hrank : (C * A).rank = A.rank) (hzero : C * A * M = 0) : A * M = 0 := by
  have hle : LinearMap.ker A.mulVecLin ≤ LinearMap.ker (C * A).mulVecLin := fun x hx ↦ by
    rw [LinearMap.mem_ker, mulVecLin_apply] at hx ⊢
    rw [← mulVec_mulVec, hx, mulVec_zero]
  have hker := ker_mulVecLin_eq_of_le_of_rank_eq hle hrank
  ext i j
  have hcol : M.col j ∈ LinearMap.ker (C * A).mulVecLin := by
    rw [LinearMap.mem_ker, mulVecLin_apply]; ext r
    simpa [Matrix.mul_apply, mulVec, dotProduct, col_apply] using congrFun₂ hzero r j
  rw [hker, LinearMap.mem_ker, mulVecLin_apply] at hcol
  simpa [Matrix.mul_apply, mulVec, dotProduct, col_apply] using congrFun hcol i

/-- Characterization of `LinearMap.ker Aᵀ.mulVecLin` as the dot-product orthogonal complement of
`LinearMap.range A.mulVecLin`. -/
theorem mem_ker_transpose_iff_forall_dotProduct_eq_zero {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix m n ℝ} {v : m → ℝ} :
    v ∈ LinearMap.ker Aᵀ.mulVecLin ↔ ∀ u ∈ LinearMap.range A.mulVecLin, u ⬝ᵥ v = 0 := by
  constructor
  · rintro hv _ ⟨y, rfl⟩
    rw [LinearMap.mem_ker, mulVecLin_apply] at hv
    rw [mulVecLin_apply, dotProduct_comm _ v, ← transpose_mulVec_dotProduct, hv, zero_dotProduct]
  · intro h
    rw [LinearMap.mem_ker, mulVecLin_apply, ← dotProduct_self_eq_zero]
    have h0 := h (A *ᵥ (Aᵀ *ᵥ v)) ⟨Aᵀ *ᵥ v, rfl⟩
    rwa [dotProduct_comm _ v, ← transpose_mulVec_dotProduct, dotProduct_comm] at h0

/-- **Orthogonal complement decomposition** (Lemma 3.4, `jssc-module.tex:342`): for any real
matrix `A`, `LinearMap.range A.mulVecLin` and `LinearMap.ker Aᵀ.mulVecLin` are complementary
subspaces. -/
theorem isCompl_range_mulVecLin_ker_transpose {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) :
    IsCompl (LinearMap.range A.mulVecLin) (LinearMap.ker Aᵀ.mulVecLin) := by
  have h := (isCompl_ker_mulVecLin_range_mulVecLin_conjTranspose Aᵀ).symm
  rwa [conjTranspose_eq_transpose_of_trivial, transpose_transpose] at h

/-- **Unique direct-sum decomposition** (Lemma 3.4, `jssc-module.tex:342`): every vector
`x : m → ℝ` decomposes uniquely as `p.1 + p.2` with `p.1 ∈ LinearMap.range A.mulVecLin` and
`p.2 ∈ LinearMap.ker Aᵀ.mulVecLin`. -/
theorem existsUnique_add_range_ker_transpose {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (x : m → ℝ) :
    ∃! p : (m → ℝ) × (m → ℝ),
      p.1 ∈ LinearMap.range A.mulVecLin ∧ p.2 ∈ LinearMap.ker Aᵀ.mulVecLin ∧ x = p.1 + p.2 := by
  have hcompl := isCompl_range_mulVecLin_ker_transpose A
  have hx : x ∈ LinearMap.range A.mulVecLin ⊔ LinearMap.ker Aᵀ.mulVecLin :=
    hcompl.codisjoint.eq_top ▸ Submodule.mem_top
  obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp hx
  refine ⟨(u, v), ⟨hu, hv, huv.symm⟩, ?_⟩
  rintro ⟨u', v'⟩ ⟨hu', hv', huv'⟩
  have hdiff : u' - u = v - v' := by
    ext i; have hi := congrFun (huv.trans huv') i; dsimp at hi ⊢; linarith
  have hbot : u' - u ∈ LinearMap.range A.mulVecLin ⊓ LinearMap.ker Aᵀ.mulVecLin :=
    ⟨Submodule.sub_mem _ hu' hu, hdiff ▸ Submodule.sub_mem _ hv hv'⟩
  rw [hcompl.disjoint.eq_bot, Submodule.mem_bot] at hbot
  exact Prod.ext (sub_eq_zero.mp hbot)
    (sub_eq_zero.mp (by rw [hbot] at hdiff; exact hdiff.symm)).symm

end PinvAndRankHelpers

/-! ### 2. Cayley–Hamilton Span Reduction -/

section CayleyHamilton

/-- **Cayley–Hamilton span reduction** (Lemma 4.1, `jssc-module.tex:561`): every matrix power
`A ^ k` lies in the ℝ-linear span of `{A ^ j | j : Fin n}`. -/
theorem pow_mem_span_range_fin {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    A ^ k ∈ Submodule.span ℝ (Set.range fun j : Fin n ↦ A ^ (j : ℕ)) := by
  let S : Set (Matrix (Fin n) (Fin n) ℝ) := Set.range fun j : Fin n ↦ A ^ (j : ℕ)
  rw [Matrix.pow_eq_aeval_mod_charpoly A k]
  set r : Polynomial ℝ := Polynomial.X ^ k %ₘ A.charpoly
  rw [Polynomial.as_sum_support_C_mul_X_pow r, map_sum]
  refine Submodule.sum_mem (Submodule.span ℝ S) fun d hd ↦ ?_
  have hr0 : r ≠ 0 := fun hr_zero ↦ by
    rw [hr_zero, Polynomial.support_zero] at hd; exact Finset.notMem_empty d hd
  have hdeg := Polynomial.degree_modByMonic_lt (Polynomial.X ^ k) A.charpoly_monic
  rw [Matrix.charpoly_degree_eq_dim, Fintype.card_fin, Polynomial.degree_eq_natDegree hr0] at hdeg
  have hd_lt : d < n := lt_of_le_of_lt (Polynomial.le_natDegree_of_mem_supp d hd)
    (Nat.cast_lt.mp (WithBot.coe_lt_coe.mp hdeg))
  rw [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X, Algebra.algebraMap_eq_smul_one,
    Matrix.smul_mul, Matrix.one_mul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨d, hd_lt⟩, rfl⟩)

/-- **Cayley–Hamilton span reduction for `n ≤ k`** (Lemma 4.1, `jssc-module.tex:561`). -/
theorem pow_mem_span_range_fin_of_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) {k : ℕ}
    (hk : n ≤ k) :
    A ^ k ∈ Submodule.span ℝ (Set.range fun j : Fin n ↦ A ^ (j : ℕ)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  induction m with
  | zero => simpa only [add_zero] using pow_mem_span_range_fin A n
  | succ m ih =>
    rw [← add_assoc, pow_succ']
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp ih
    rw [← hc, Matrix.mul_sum]
    refine Submodule.sum_mem _ fun j _ ↦ ?_
    rw [Matrix.mul_smul, ← pow_succ']
    by_cases hlt : (j : ℕ) + 1 < n
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨(j : ℕ) + 1, hlt⟩, rfl⟩)
    · rw [show (j : ℕ) + 1 = n by omega]
      exact Submodule.smul_mem _ _ (pow_mem_span_range_fin A n)

end CayleyHamilton

/-! ### 3. Admissibility Conditions and Pointwise Feedback Solvability (Lemma 2.1) -/

section AdmissibilityAndLemma1

variable {n m : ℕ}

/-- Condition `(A1)` of Lemma 2.1: a real `m × m` matrix `M` has `m` linearly independent real
eigenvectors. -/
@[expose] def HasRealEigenbasis (M : Matrix (Fin m) (Fin m) ℝ) : Prop :=
  ∃ v : Fin m → (Fin m → ℝ), LinearIndependent ℝ v ∧ ∀ i, ∃ μ : ℝ, M *ᵥ v i = μ • v i

/-- Definitional formula for `Papers.«arxiv-2510.04083».HasRealEigenbasis`. -/
theorem hasRealEigenbasis_def (M : Matrix (Fin m) (Fin m) ℝ) : HasRealEigenbasis M =
    (∃ v : Fin m → (Fin m → ℝ), LinearIndependent ℝ v ∧ ∀ i, ∃ μ : ℝ, M *ᵥ v i = μ • v i) := rfl

@[simp, grind =]
theorem hasRealEigenbasis_iff {M : Matrix (Fin m) (Fin m) ℝ} : HasRealEigenbasis M ↔
    ∃ v : Fin m → (Fin m → ℝ), LinearIndependent ℝ v ∧ ∀ i, ∃ μ : ℝ, M *ᵥ v i = μ • v i := Iff.rfl

/-- `HasRealEigenbasis M` holds iff `M * V = V * diagonal d` for some invertible `V` and
`d : Fin m → ℝ`. -/
theorem hasRealEigenbasis_iff_exists_isUnit_diagonal {M : Matrix (Fin m) (Fin m) ℝ} :
    HasRealEigenbasis M ↔
      ∃ (V : Matrix (Fin m) (Fin m) ℝ) (d : Fin m → ℝ), IsUnit V ∧ M * V = V * diagonal d := by
  classical
  constructor
  · rintro ⟨v, hv, heig⟩; choose d hd using heig
    let V : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j ↦ v j i
    have hVcol : V.col = v := by ext j i; rfl
    exact ⟨V, d, Matrix.linearIndependent_col_iff_isUnit.mp (hVcol ▸ hv),
      (mul_eq_mul_diagonal_iff M V d).mpr fun j ↦ by simpa [hVcol] using hd j⟩
  · rintro ⟨V, d, hV, hMV⟩
    exact ⟨V.col, Matrix.linearIndependent_col_iff_isUnit.mpr hV,
      fun j ↦ ⟨d j, (mul_eq_mul_diagonal_iff M V d).mp hMV j⟩⟩

/-- Condition `(A2)` of Lemma 2.1: every real eigenvalue of `M` is nonpositive. -/
@[expose] def HasNonposEigenvalues (M : Matrix (Fin m) (Fin m) ℝ) : Prop :=
  ∀ (μ : ℝ) (v : Fin m → ℝ), v ≠ 0 → M *ᵥ v = μ • v → μ ≤ 0

/-- Definitional formula for `Papers.«arxiv-2510.04083».HasNonposEigenvalues`. -/
theorem hasNonposEigenvalues_def (M : Matrix (Fin m) (Fin m) ℝ) : HasNonposEigenvalues M =
    (∀ (μ : ℝ) (v : Fin m → ℝ), v ≠ 0 → M *ᵥ v = μ • v → μ ≤ 0) := rfl

@[simp, grind =]
theorem hasNonposEigenvalues_iff {M : Matrix (Fin m) (Fin m) ℝ} : HasNonposEigenvalues M ↔
    ∀ (μ : ℝ) (v : Fin m → ℝ), v ≠ 0 → M *ᵥ v = μ • v → μ ≤ 0 := Iff.rfl

/-- For `M * V = V * diagonal d` with `IsUnit V`, `HasNonposEigenvalues M` holds iff `∀ i, d i ≤ 0`.
-/
theorem hasNonposEigenvalues_iff_diagonal {M V : Matrix (Fin m) (Fin m) ℝ} {d : Fin m → ℝ}
    (hV : IsUnit V) (hMV : M * V = V * diagonal d) : HasNonposEigenvalues M ↔ ∀ i, d i ≤ 0 := by
  classical
  have hdet : IsUnit V.det := (isUnit_iff_isUnit_det V).mp hV
  constructor
  · intro h i
    exact h (d i) (V.col i) ((Matrix.linearIndependent_col_iff_isUnit.mpr hV).ne_zero i)
      ((mul_eq_mul_diagonal_iff M V d).mp hMV i)
  · intro hd μ v hv hMv
    let w : Fin m → ℝ := V⁻¹ *ᵥ v
    have hVw : V *ᵥ w = v := by rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, one_mulVec]
    have hw_ne : w ≠ 0 := fun hw0 ↦ hv (by rw [← hVw, hw0, mulVec_zero])
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hw_ne
    have hdiag : V⁻¹ * M * V = diagonal d := by
      rw [Matrix.mul_assoc, hMV, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]
    have h1 : (V⁻¹ * M * V) *ᵥ w = μ • w := by
      calc (V⁻¹ * M * V) *ᵥ w = V⁻¹ *ᵥ (M *ᵥ (V *ᵥ w)) := by
            simp only [Matrix.mul_assoc, mulVec_mulVec]
        _ = μ • w := by rw [hVw, hMv, mulVec_smul]
    rw [hdiag] at h1
    have h2 := congrFun h1 i
    simp only [mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at h2
    exact (mul_right_cancel₀ hi h2.symm) ▸ hd i

/-- Under `HasRealEigenbasis M`, `HasNonposEigenvalues M` is equivalent to every complex
eigenvalue in `spectrum ℂ (M.map (algebraMap ℝ ℂ))` being a nonpositive real number. -/
theorem hasNonposEigenvalues_iff_complex_spectrum {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : HasRealEigenbasis M) : HasNonposEigenvalues M ↔
      ∀ z ∈ spectrum ℂ (M.map (algebraMap ℝ ℂ)), z.re ≤ 0 ∧ z.im = 0 := by
  classical
  obtain ⟨V, d, hV, hMV⟩ := hasRealEigenbasis_iff_exists_isUnit_diagonal.mp hM
  have hdet : IsUnit V.det := (isUnit_iff_isUnit_det V).mp hV
  have hchar : M.charpoly = (diagonal d).charpoly := by
    have hMeq : M = (V * diagonal d) * V⁻¹ := by
      rw [← hMV, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one]
    conv_lhs => rw [hMeq]
    rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]
  have hspec : ∀ z : ℂ, z ∈ spectrum ℂ (M.map (algebraMap ℝ ℂ)) ↔
      ∃ i : Fin m, z = algebraMap ℝ ℂ (d i) := fun z ↦ by
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.charpoly_map, hchar,
      Matrix.charpoly_diagonal, Polynomial.map_prod]
    simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, Polynomial.IsRoot.def,
      Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      Finset.prod_eq_zero_iff, Finset.mem_univ, true_and, sub_eq_zero]
  rw [hasNonposEigenvalues_iff_diagonal hV hMV]
  exact ⟨fun hd z hz ↦ let ⟨i, hi⟩ := (hspec z).mp hz; ⟨by simpa [hi] using hd i, by simp [hi]⟩,
    fun hz i ↦ by simpa using (hz _ ((hspec _).mpr ⟨i, rfl⟩)).1⟩

/-- Pointwise admissibility conditions `(A1)`–`(A3)` of Lemma 2.1 for `(B, K)`:
`K * B` has a real eigenbasis, nonpositive eigenvalues, and `(K * B).rank = K.rank`. -/
@[expose]
def IsAdmissibleGainAt (B : Matrix (Fin n) (Fin m) ℝ) (K : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  HasRealEigenbasis (K * B) ∧ HasNonposEigenvalues (K * B) ∧ (K * B).rank = K.rank

/-- Definitional formula for `Papers.«arxiv-2510.04083».IsAdmissibleGainAt`. -/
theorem isAdmissibleGainAt_def (B : Matrix (Fin n) (Fin m) ℝ) (K : Matrix (Fin m) (Fin n) ℝ) :
    IsAdmissibleGainAt B K =
      (HasRealEigenbasis (K * B) ∧ HasNonposEigenvalues (K * B) ∧ (K * B).rank = K.rank) := rfl

@[simp, grind =]
theorem isAdmissibleGainAt_iff {B : Matrix (Fin n) (Fin m) ℝ} {K : Matrix (Fin m) (Fin n) ℝ} :
    IsAdmissibleGainAt B K ↔
      HasRealEigenbasis (K * B) ∧ HasNonposEigenvalues (K * B) ∧ (K * B).rank = K.rank := Iff.rfl

/-- Strengthened pointwise admissibility condition of Lemma 2.1 ensuring positive definite `P`:
`IsAdmissibleGainAt B K` together with `K.rank = B.rank`. -/
@[expose] def IsStrictAdmissibleGainAt (B : Matrix (Fin n) (Fin m) ℝ)
    (K : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  IsAdmissibleGainAt B K ∧ K.rank = B.rank

/-- Definitional formula for `Papers.«arxiv-2510.04083».IsStrictAdmissibleGainAt`. -/
theorem isStrictAdmissibleGainAt_def (B : Matrix (Fin n) (Fin m) ℝ)
    (K : Matrix (Fin m) (Fin n) ℝ) :
    IsStrictAdmissibleGainAt B K = (IsAdmissibleGainAt B K ∧ K.rank = B.rank) := rfl

@[simp, grind =]
theorem isStrictAdmissibleGainAt_iff {B : Matrix (Fin n) (Fin m) ℝ}
    {K : Matrix (Fin m) (Fin n) ℝ} :
    IsStrictAdmissibleGainAt B K ↔ IsAdmissibleGainAt B K ∧ K.rank = B.rank := Iff.rfl

private lemma isAdmissibleGainAt_of_posDef_posSemidef {n m : ℕ}
    {B : Matrix (Fin n) (Fin m) ℝ} {K : Matrix (Fin m) (Fin n) ℝ}
    {R : Matrix (Fin m) (Fin m) ℝ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hR : R.PosDef) (hP : P.PosSemidef) (hEq : Bᵀ * P = -R * K) :
    IsAdmissibleGainAt B K := by
  classical
  have hRinv : R⁻¹.PosDef := hR.inv
  have hRunit : IsUnit R.det := (isUnit_iff_isUnit_det R).mp hR.isUnit
  have hM : (Bᵀ * P * B).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hP.conjTranspose_mul_mul_same B
  have hKB : K * B = -(R⁻¹ * (Bᵀ * P * B)) := by
    have h1 := congrArg (fun X ↦ R⁻¹ * X * B) hEq
    rw [Matrix.neg_mul, Matrix.mul_neg, Matrix.neg_mul, ← Matrix.mul_assoc R⁻¹ R K,
      Matrix.nonsing_inv_mul _ hRunit, Matrix.one_mul] at h1
    simpa [Matrix.mul_assoc] using (congrArg (-·) h1).symm
  let U : Matrix (Fin m) (Fin m) ℝ := hRinv.isHermitian.eigenvectorUnitary
  obtain ⟨_, _, hU_unit, hRinv_spec⟩ := spectral_real_factors hRinv.isHermitian
  let lamR : Fin m → ℝ := fun i ↦ Real.sqrt (hRinv.isHermitian.eigenvalues i)
  let W : Matrix (Fin m) (Fin m) ℝ := U * diagonal lamR
  have hW_unit : IsUnit W := by
    rw [isUnit_iff_isUnit_det, det_mul, det_diagonal]
    exact ((isUnit_iff_isUnit_det U).mp hU_unit).mul (Ne.isUnit
      (Finset.prod_ne_zero_iff.mpr fun i _ ↦ (Real.sqrt_pos.mpr (hRinv.eigenvalues_pos i)).ne'))
  have hW_det : IsUnit W.det := (isUnit_iff_isUnit_det W).mp hW_unit
  have hWWT : W * Wᵀ = R⁻¹ := by
    have hdiag : diagonal lamR * diagonal lamR = diagonal hRinv.isHermitian.eigenvalues := by
      rw [diagonal_mul_diagonal]; congr 1; ext i
      exact Real.mul_self_sqrt (hRinv.eigenvalues_pos i).le
    calc W * Wᵀ = U * (diagonal lamR * diagonal lamR) * Uᵀ := by
          simp only [W, transpose_mul, diagonal_transpose, Matrix.mul_assoc]
      _ = U * diagonal hRinv.isHermitian.eigenvalues * Uᵀ := by rw [hdiag]
      _ = R⁻¹ := hRinv_spec.symm
  let A_sym : Matrix (Fin m) (Fin m) ℝ := Wᵀ * (Bᵀ * P * B) * W
  have hA_psd : A_sym.PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hM.conjTranspose_mul_mul_same W
  let eigA : Fin m → ℝ := hA_psd.isHermitian.eigenvalues
  let Q : Matrix (Fin m) (Fin m) ℝ := hA_psd.isHermitian.eigenvectorUnitary
  obtain ⟨_, hQ_star', hQ_unit, hAsym_spec⟩ := spectral_real_factors hA_psd.isHermitian
  let V : Matrix (Fin m) (Fin m) ℝ := W * Q
  let d : Fin m → ℝ := fun i ↦ -eigA i
  have hV_unit : IsUnit V := hW_unit.mul hQ_unit
  have hKB_eq : K * B = -(W * A_sym * W⁻¹) := by
    calc K * B = -((W * Wᵀ) * (Bᵀ * P * B) * (W * W⁻¹)) := by
          rw [hKB, hWWT, Matrix.mul_nonsing_inv _ hW_det, Matrix.mul_one]
      _ = -(W * A_sym * W⁻¹) := by simp only [A_sym, Matrix.mul_assoc]
  have hKBV : (K * B) * V = V * diagonal d := by
    calc (K * B) * (W * Q) = -(W * A_sym * (W⁻¹ * W) * Q) := by
          rw [hKB_eq]; simp only [Matrix.neg_mul, Matrix.mul_assoc]
      _ = -(W * (Q * diagonal eigA * Qᵀ) * Q) := by
          rw [Matrix.nonsing_inv_mul _ hW_det, Matrix.mul_one]; nth_rw 1 [hAsym_spec]
      _ = -(W * Q * diagonal eigA * (Qᵀ * Q)) := by simp only [Matrix.mul_assoc]
      _ = (W * Q) * (-diagonal eigA) := by
          rw [show Qᵀ * Q = 1 from hQ_star', Matrix.mul_one, Matrix.mul_neg]
      _ = V * diagonal d := by congr 1; ext i j; by_cases hij : i = j <;> simp [d, hij]
  have hker_eq : LinearMap.ker (Bᵀ * P * B).mulVecLin = LinearMap.ker (P * B).mulVecLin := by
    refine le_antisymm ?_ ?_
    · intro x hx
      rw [LinearMap.mem_ker, mulVecLin_apply] at hx ⊢
      have hdot : (B *ᵥ x) ⬝ᵥ (P *ᵥ (B *ᵥ x)) = 0 := by
        calc (B *ᵥ x) ⬝ᵥ (P *ᵥ (B *ᵥ x)) = (P *ᵥ (B *ᵥ x)) ⬝ᵥ (B *ᵥ x) := dotProduct_comm _ _
          _ = Bᵀ *ᵥ (P *ᵥ (B *ᵥ x)) ⬝ᵥ x := (transpose_mulVec_dotProduct B _ x).symm
          _ = x ⬝ᵥ ((Bᵀ * P * B) *ᵥ x) := by
                rw [dotProduct_comm, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]
          _ = 0 := by rw [hx, dotProduct_zero]
      have hPx : P *ᵥ (B *ᵥ x) = 0 := by
        simpa only [star_trivial] using
          hP.dotProduct_mulVec_zero_iff.mp (by simpa only [star_trivial] using hdot)
      rwa [← mulVec_mulVec]
    · intro x hx
      rw [LinearMap.mem_ker, mulVecLin_apply] at hx ⊢
      rw [Matrix.mul_assoc, ← mulVec_mulVec, hx, mulVec_zero]
  have hrank_eq : (Bᵀ * P * B).rank = (P * B).rank := by
    have h1 := (Bᵀ * P * B).mulVecLin.finrank_range_add_finrank_ker
    have h2 := (P * B).mulVecLin.finrank_range_add_finrank_ker
    rw [← Matrix.rank] at h1 h2; rw [hker_eq] at h1; omega
  have hrank : (K * B).rank = K.rank := by
    have hPB : (P * B).rank = (Bᵀ * P).rank := by
      rw [← rank_transpose, transpose_mul, hP.isHermitian.isSymm.eq]
    calc (K * B).rank = (R⁻¹ * (Bᵀ * P * B)).rank := by rw [hKB, rank_neg]
      _ = (Bᵀ * P * B).rank :=
            rank_mul_eq_right_of_isUnit_det R⁻¹ _ (isUnit_nonsing_inv_det R hRunit)
      _ = (Bᵀ * P).rank := hrank_eq.trans hPB
      _ = (R * K).rank := by rw [hEq, Matrix.neg_mul, rank_neg]
      _ = K.rank := rank_mul_eq_right_of_isUnit_det R K hRunit
  exact ⟨hasRealEigenbasis_iff_exists_isUnit_diagonal.mpr ⟨V, d, hV_unit, hKBV⟩,
    (hasNonposEigenvalues_iff_diagonal hV_unit hKBV).mpr
      (fun i ↦ neg_nonpos.mpr (hA_psd.eigenvalues_nonneg i)), hrank⟩

private lemma exists_posDef_posSemidef_of_isAdmissibleGainAt {n m : ℕ}
    {B : Matrix (Fin n) (Fin m) ℝ} {K : Matrix (Fin m) (Fin n) ℝ}
    (hAdm : IsAdmissibleGainAt B K) :
    ∃ (R : Matrix (Fin m) (Fin m) ℝ) (P : Matrix (Fin n) (Fin n) ℝ),
      R.PosDef ∧ P.PosSemidef ∧ Bᵀ * P = -R * K := by
  classical
  obtain ⟨hReal, hNonpos, hrank⟩ := hAdm
  obtain ⟨V, d, hV, hKBV⟩ := hasRealEigenbasis_iff_exists_isUnit_diagonal.mp hReal
  have hd : ∀ i, d i ≤ 0 := (hasNonposEigenvalues_iff_diagonal hV hKBV).mp hNonpos
  have hVdet : IsUnit V.det := (isUnit_iff_isUnit_det V).mp hV
  have hVVT : (V * Vᵀ).PosDef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      PosDef.mul_conjTranspose_self V (Matrix.vecMul_injective_iff_isUnit.mpr hV)
  let R : Matrix (Fin m) (Fin m) ℝ := (V * Vᵀ)⁻¹
  have hR : R.PosDef := hVVT.inv
  have hRunit : IsUnit R.det := (isUnit_iff_isUnit_det R).mp hR.isUnit
  have hVTinv : Vᵀ⁻¹ = (V⁻¹)ᵀ :=
    inv_eq_right_inv (by rw [← transpose_mul, Matrix.nonsing_inv_mul _ hVdet, transpose_one])
  have hRKB : R * K * B = -(Vᵀ⁻¹ * diagonal (-d) * V⁻¹) := by
    have hKB : K * B = V * diagonal d * V⁻¹ := by
      rw [← hKBV, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hVdet, Matrix.mul_one]
    have hdiag_neg : -diagonal d = diagonal (-d) := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    calc R * K * B = (Vᵀ⁻¹ * V⁻¹) * (V * diagonal d * V⁻¹) := by
          rw [Matrix.mul_assoc, show R = Vᵀ⁻¹ * V⁻¹ from Matrix.mul_inv_rev V Vᵀ, hKB]
      _ = Vᵀ⁻¹ * (V⁻¹ * V) * diagonal d * V⁻¹ := by simp only [Matrix.mul_assoc]
      _ = Vᵀ⁻¹ * diagonal d * V⁻¹ := by rw [Matrix.nonsing_inv_mul _ hVdet, Matrix.mul_one]
      _ = -(Vᵀ⁻¹ * diagonal (-d) * V⁻¹) := by
          rw [← hdiag_neg, Matrix.mul_neg, Matrix.neg_mul, neg_neg]
  let S : Matrix (Fin m) (Fin m) ℝ := -(R * K * B)
  have hS_psd : S.PosSemidef := by
    have hS_eq : S = (V⁻¹)ᴴ * diagonal (-d) * V⁻¹ := by
      rw [show S = Vᵀ⁻¹ * diagonal (-d) * V⁻¹ by simp [S, hRKB],
        conjTranspose_eq_transpose_of_trivial, hVTinv]
    rw [hS_eq]
    exact (PosSemidef.diagonal fun i ↦ neg_nonneg.mpr (hd i)).conjTranspose_mul_mul_same V⁻¹
  let P₀ : Matrix (Fin n) (Fin n) ℝ := (R * K)ᵀ * S.pinv * (R * K)
  have hP₀ : P₀.PosSemidef := by
    simpa only [P₀, conjTranspose_eq_transpose_of_trivial] using
      (posSemidef_pinv hS_psd).conjTranspose_mul_mul_same (R * K)
  have hSRK : S * S.pinv * (R * K) = R * K := by
    refine mul_pinv_mul_eq_self_of_rank_eq ?_ ?_
    · rw [show S = (R * K) * (-B) by simp only [S, Matrix.mul_neg, Matrix.mul_assoc], mulVecLin_mul]
      exact LinearMap.range_comp_le_range (-B).mulVecLin (R * K).mulVecLin
    · calc S.rank = (R * (K * B)).rank := by
            rw [show S = -(R * (K * B)) by simp only [S, Matrix.mul_assoc], rank_neg]
        _ = (K * B).rank := rank_mul_eq_right_of_isUnit_det R _ hRunit
        _ = (R * K).rank := hrank.trans (rank_mul_eq_right_of_isUnit_det R K hRunit).symm
  have hBtP₀ : Bᵀ * P₀ = -R * K := by
    have hRKB_T : (R * K * B)ᵀ = -S := by
      rw [show R * K * B = -S by simp [S], transpose_neg, hS_psd.isHermitian.isSymm.eq]
    calc Bᵀ * P₀ = (R * K * B)ᵀ * S.pinv * (R * K) := by
          simp only [P₀, transpose_mul, Matrix.mul_assoc]
      _ = -(S * S.pinv * (R * K)) := by rw [hRKB_T, Matrix.neg_mul, Matrix.neg_mul]
      _ = -R * K := by rw [hSRK, Matrix.neg_mul]
  exact ⟨R, P₀, hR, hP₀, hBtP₀⟩

/-- **Pointwise solvability of `Bᵀ * P = -R * K` for `R ≻ 0`, `P ≽ 0`**
(Lemma 2.1, `jssc-module.tex:198`). -/
theorem exists_posDef_posSemidef_feedbackEq_iff {n m : ℕ}
    (B : Matrix (Fin n) (Fin m) ℝ) (K : Matrix (Fin m) (Fin n) ℝ) :
    (∃ (R : Matrix (Fin m) (Fin m) ℝ) (P : Matrix (Fin n) (Fin n) ℝ),
      R.PosDef ∧ P.PosSemidef ∧ Bᵀ * P = -R * K) ↔ IsAdmissibleGainAt B K :=
  ⟨fun ⟨_, _, hR, hP, hEq⟩ ↦ isAdmissibleGainAt_of_posDef_posSemidef hR hP hEq,
    exists_posDef_posSemidef_of_isAdmissibleGainAt⟩

/-- **Pointwise solvability of `Bᵀ * P = -R * K` for `R ≻ 0`, `P ≻ 0`**
(Lemma 2.1, `jssc-module.tex:198`). -/
theorem exists_posDef_posDef_feedbackEq_iff {n m : ℕ}
    (B : Matrix (Fin n) (Fin m) ℝ) (K : Matrix (Fin m) (Fin n) ℝ) :
    (∃ (R : Matrix (Fin m) (Fin m) ℝ) (P : Matrix (Fin n) (Fin n) ℝ),
      R.PosDef ∧ P.PosDef ∧ Bᵀ * P = -R * K) ↔ IsStrictAdmissibleGainAt B K := by
  classical
  constructor
  · rintro ⟨R, P, hR, hP, hEq⟩
    have hRunit : IsUnit R.det := (isUnit_iff_isUnit_det R).mp hR.isUnit
    have hPunit : IsUnit P.det := (isUnit_iff_isUnit_det P).mp hP.isUnit
    have hrank : K.rank = B.rank := by
      calc K.rank = (-R * K).rank := by
            rw [Matrix.neg_mul, rank_neg, rank_mul_eq_right_of_isUnit_det R K hRunit]
        _ = (Bᵀ * P).rank := by rw [hEq]
        _ = B.rank := (rank_mul_eq_left_of_isUnit_det P Bᵀ hPunit).trans (rank_transpose B)
    exact ⟨isAdmissibleGainAt_of_posDef_posSemidef hR hP.posSemidef hEq, hrank⟩
  · rintro ⟨hAdm, hKB_rank⟩
    obtain ⟨R, P₀, hR, hP₀, hEq⟩ := exists_posDef_posSemidef_of_isAdmissibleGainAt hAdm
    let E : Matrix (Fin n) (Fin n) ℝ := 1 - B * B.pinv
    have hE_herm : E.IsHermitian := by
      simpa only [E] using isHermitian_one.sub (isHermitian_mul_pinv B)
    have hE_idem : E * E = E := by
      simp only [E, Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_one]
      rw [show B * B.pinv * (B * B.pinv) = B * B.pinv by rw [← Matrix.mul_assoc, mul_pinv_mul_self]]
      abel
    have hE_psd : E.PosSemidef := by
      rw [show E = Eᴴ * E by rw [hE_herm.eq, hE_idem]]
      exact posSemidef_conjTranspose_mul_self E
    have hBtE : Bᵀ * E = 0 := by
      simp only [E, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc]
      have hnorm := conjTranspose_mul_self_mul_pinv B
      rw [conjTranspose_eq_transpose_of_trivial] at hnorm
      rw [hnorm, sub_self]
    let P : Matrix (Fin n) (Fin n) ℝ := P₀ + E
    have hker_eq : LinearMap.ker (K * B).mulVecLin = LinearMap.ker B.mulVecLin := by
      refine ker_mulVecLin_eq_of_le_of_rank_eq (fun x hx ↦ ?_) (hAdm.2.2.trans hKB_rank)
      rw [LinearMap.mem_ker, mulVecLin_apply] at hx ⊢
      rw [← mulVec_mulVec, hx, mulVec_zero]
    have hP_inj : Function.Injective P.mulVec := by
      intro x y hxy; rw [← sub_eq_zero]; set z := x - y
      have hPz : P *ᵥ z = 0 := by rw [mulVec_sub, hxy, sub_self]
      have hsum : z ⬝ᵥ (P₀ *ᵥ z) + z ⬝ᵥ (E *ᵥ z) = 0 := by
        rw [← dotProduct_add, ← add_mulVec]; exact hPz ▸ dotProduct_zero z
      have h1 : 0 ≤ z ⬝ᵥ (P₀ *ᵥ z) := by
        simpa only [star_trivial] using hP₀.dotProduct_mulVec_nonneg z
      have h2 : 0 ≤ z ⬝ᵥ (E *ᵥ z) := by
        simpa only [star_trivial] using hE_psd.dotProduct_mulVec_nonneg z
      have hP₀z : P₀ *ᵥ z = 0 := by
        simpa only [star_trivial] using hP₀.dotProduct_mulVec_zero_iff.mp
          (by simpa only [star_trivial] using show z ⬝ᵥ (P₀ *ᵥ z) = 0 by linarith)
      have hEz : E *ᵥ z = 0 := by
        simpa only [star_trivial] using hE_psd.dotProduct_mulVec_zero_iff.mp
          (by simpa only [star_trivial] using show z ⬝ᵥ (E *ᵥ z) = 0 by linarith)
      have hz_range : z = B *ᵥ (B.pinv *ᵥ z) :=
        sub_eq_zero.mp (by simpa [E, sub_mulVec, one_mulVec, mulVec_mulVec] using hEz)
      have hRKz : (R * K) *ᵥ z = 0 := by
        simpa [Matrix.neg_mul, neg_mulVec] using show (-R * K) *ᵥ z = 0 by
          rw [← hEq, ← mulVec_mulVec, hP₀z, mulVec_zero]
      have hKz : K *ᵥ z = 0 := by
        have hRunit : IsUnit R.det := (isUnit_iff_isUnit_det R).mp hR.isUnit
        simpa [mulVec_mulVec, ← Matrix.mul_assoc R⁻¹ R K, Matrix.nonsing_inv_mul _ hRunit] using
          congrArg (R⁻¹ *ᵥ ·) hRKz
      have hKBz : B.pinv *ᵥ z ∈ LinearMap.ker (K * B).mulVecLin := by
        rw [LinearMap.mem_ker, mulVecLin_apply, ← mulVec_mulVec, ← hz_range, hKz]
      rw [hker_eq, LinearMap.mem_ker, mulVecLin_apply] at hKBz
      rw [hz_range, hKBz]
    exact ⟨R, P, hR, (hP₀.add hE_psd).posDef_iff_mulVec_injective.mpr hP_inj,
      by rw [Matrix.mul_add, hEq, hBtE, add_zero]⟩

/-- Trajectory necessity for Lemma 2.1: if a constant `R ≻ 0` and positive semidefinite trajectory
`P(t)` satisfy `Bᵀ * P(t) = -R * K(t)` on `[t₀, t_f]`, then `IsAdmissibleGainAt B (K t)` holds
at every `t ∈ [t₀, t_f]`. -/
theorem forall_isAdmissibleGainAt_of_const_feedbackEq {n m : ℕ}
    {B : Matrix (Fin n) (Fin m) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    {P : ℝ → Matrix (Fin n) (Fin n) ℝ} {K : ℝ → Matrix (Fin m) (Fin n) ℝ}
    {t₀ t_f : ℝ} (hR : R.PosDef)
    (hP : ∀ t ∈ Set.Icc t₀ t_f, (P t).PosSemidef ∧ Bᵀ * P t = -R * K t) :
    ∀ t ∈ Set.Icc t₀ t_f, IsAdmissibleGainAt B (K t) := fun t ht ↦
  (exists_posDef_posSemidef_feedbackEq_iff B (K t)).mp
    ⟨R, P t, hR, (hP t ht).1, (hP t ht).2⟩

end AdmissibilityAndLemma1

/-! ### 4. Spectral and Rank Properties of `B * K` (Proposition 3.3) -/

section Proposition1

/-- Existence of `r = (K * B).rank` linearly independent eigenvectors of `K * B` with strictly
negative eigenvalues and `n - r` linearly independent kernel vectors of `K`, assuming
`IsAdmissibleGainAt B K`. -/
theorem exists_neg_eigenvectors_of_isAdmissibleGainAt {n m : ℕ}
    {B : Matrix (Fin n) (Fin m) ℝ} {K : Matrix (Fin m) (Fin n) ℝ}
    (hAdm : IsAdmissibleGainAt B K) :
    ∃ (v : Fin (K * B).rank → (Fin m → ℝ)) (lam : Fin (K * B).rank → ℝ)
      (w : Fin (n - (K * B).rank) → (Fin n → ℝ)),
      LinearIndependent ℝ v ∧ (∀ i, lam i < 0) ∧
        (∀ i, (K * B) *ᵥ v i = lam i • v i) ∧
        LinearIndependent ℝ w ∧ (∀ j, K *ᵥ w j = 0) := by
  classical
  obtain ⟨hReal, hNonpos, hrank⟩ := hAdm
  obtain ⟨V, d, hV, hKBV⟩ := hasRealEigenbasis_iff_exists_isUnit_diagonal.mp hReal
  have hd : ∀ j, d j ≤ 0 := (hasNonposEigenvalues_iff_diagonal hV hKBV).mp hNonpos
  have hVdet : IsUnit V.det := (isUnit_iff_isUnit_det V).mp hV
  have hrank_diag : (K * B).rank = Fintype.card { j : Fin m // d j < 0 } := by
    have h1 : (K * B).rank = (diagonal d).rank := by
      calc (K * B).rank = ((K * B) * V).rank := (rank_mul_eq_left_of_isUnit_det V _ hVdet).symm
        _ = (diagonal d).rank := by rw [hKBV, rank_mul_eq_right_of_isUnit_det V _ hVdet]
    rw [h1, Matrix.rank_diagonal]
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun j ↦
      ⟨fun hne ↦ lt_of_le_of_ne (hd j) hne, ne_of_lt⟩)
  let e : Fin (K * B).rank ≃ { j : Fin m // d j < 0 } :=
    Fintype.equivOfCardEq (by simp [hrank_diag])
  have hker_dim : Module.finrank ℝ (LinearMap.ker K.mulVecLin) = n - (K * B).rank := by
    have hk := K.mulVecLin.finrank_range_add_finrank_ker
    rw [← Matrix.rank, Module.finrank_fintype_fun_eq_card, Fintype.card_fin, ← hrank] at hk
    omega
  let b := Module.finBasisOfFinrankEq ℝ (LinearMap.ker K.mulVecLin) hker_dim
  exact ⟨fun i ↦ V.col (e i).1, fun i ↦ d (e i).1, fun j ↦ (b j : Fin n → ℝ),
    (Matrix.linearIndependent_col_iff_isUnit.mpr hV).comp _
      (Subtype.val_injective.comp e.injective),
    fun i ↦ (e i).2,
    fun i ↦ by simpa using (mul_eq_mul_diagonal_iff (K * B) V d).mp hKBV (e i).1,
    b.linearIndependent.map' (Submodule.subtype _) (Submodule.ker_subtype _),
    fun j ↦ LinearMap.mem_ker.mp (b j).2⟩

private lemma diag_BK_of_eigenbasis {n m : ℕ}
    {B : Matrix (Fin n) (Fin m) ℝ} {K : Matrix (Fin m) (Fin n) ℝ}
    (hAdm : IsAdmissibleGainAt B K)
    {v : Fin (K * B).rank → (Fin m → ℝ)} {lam : Fin (K * B).rank → ℝ}
    {w : Fin (n - (K * B).rank) → (Fin n → ℝ)}
    (h1 : ∀ i, (B * K) *ᵥ (B *ᵥ v i) = lam i • (B *ᵥ v i))
    (h2 : ∀ j, (B * K) *ᵥ w j = 0)
    (h3 : LinearIndependent ℝ (Sum.elim (fun i ↦ B *ᵥ v i) w)) :
    ∃ (U : Matrix (Fin n) (Fin n) ℝ) (mu : Fin n → ℝ),
      IsUnit U ∧ (B * K) * U = U * diagonal mu ∧
      (∀ k, mu k = 0 ∨ ∃ i, mu k = lam i) ∧
      Fintype.card { k : Fin n // mu k ≠ 0 } =
        Fintype.card { p : Fin (K * B).rank ⊕ Fin (n - (K * B).rank) // Sum.elim lam 0 p ≠ 0 } ∧
      HasRealEigenbasis (B * K) := by
  classical
  have hr_le : (K * B).rank ≤ n := hAdm.2.2 ▸ K.rank_le_width
  let e : Fin n ≃ Fin (K * B).rank ⊕ Fin (n - (K * B).rank) :=
    (finCongr (Nat.add_sub_of_le hr_le).symm).trans finSumFinEquiv.symm
  let u : Fin n → (Fin n → ℝ) := Sum.elim (fun i ↦ B *ᵥ v i) w ∘ e
  let mu : Fin n → ℝ := Sum.elim lam 0 ∘ e
  have hu : LinearIndependent ℝ u := h3.comp e e.injective
  have hueig : ∀ k, (B * K) *ᵥ u k = mu k • u k := fun k ↦ by
    dsimp only [u, mu, Function.comp_apply]
    cases e k with
    | inl i => exact h1 i
    | inr j => simp [h2 j]
  let U : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun r c ↦ u c r
  have hUcol : U.col = u := by ext c r; rfl
  have hU : IsUnit U := Matrix.linearIndependent_col_iff_isUnit.mp (hUcol ▸ hu)
  have hBKU : (B * K) * U = U * diagonal mu :=
    (mul_eq_mul_diagonal_iff (B * K) U mu).mpr fun c ↦ by simpa [hUcol] using hueig c
  refine ⟨U, mu, hU, hBKU, ?_, Fintype.card_congr (Equiv.subtypeEquiv e fun _ ↦ Iff.rfl),
    ⟨u, hu, fun k ↦ ⟨mu k, hueig k⟩⟩⟩
  intro k; dsimp only [mu, Function.comp_apply]
  cases e k with
  | inl i => exact Or.inr ⟨i, rfl⟩
  | inr _ => exact Or.inl rfl

private lemma properties_BK_aux {n m : ℕ}
    {B : Matrix (Fin n) (Fin m) ℝ} {K : Matrix (Fin m) (Fin n) ℝ}
    {v : Fin (K * B).rank → (Fin m → ℝ)} {lam : Fin (K * B).rank → ℝ}
    {w : Fin (n - (K * B).rank) → (Fin n → ℝ)}
    (hv : LinearIndependent ℝ v) (hlam : ∀ i, lam i < 0)
    (heig : ∀ i, (K * B) *ᵥ v i = lam i • v i)
    (hw : LinearIndependent ℝ w) (hw_ker : ∀ j, K *ᵥ w j = 0) :
    (∀ i, (B * K) *ᵥ (B *ᵥ v i) = lam i • (B *ᵥ v i) ∧ B *ᵥ v i ≠ 0) ∧
      (∀ j, (B * K) *ᵥ w j = 0) ∧
      LinearIndependent ℝ (Sum.elim (fun i ↦ B *ᵥ v i) w) := by
  have h1 : ∀ i, (B * K) *ᵥ (B *ᵥ v i) = lam i • (B *ᵥ v i) ∧ B *ᵥ v i ≠ 0 := fun i ↦ by
    refine ⟨by rw [← mulVec_mulVec, mulVec_mulVec (v i) K B, heig i, mulVec_smul], fun hBvi ↦ ?_⟩
    have hzero : lam i • v i = 0 := by rw [← heig i, ← mulVec_mulVec, hBvi, mulVec_zero]
    rcases smul_eq_zero.mp hzero with hlam0 | hv0
    · exact (hlam i).ne hlam0
    · exact hv.ne_zero i hv0
  have h2 : ∀ j, (B * K) *ᵥ w j = 0 := fun j ↦ by
    rw [← mulVec_mulVec, hw_ker j, mulVec_zero]
  have h3 : LinearIndependent ℝ (Sum.elim (fun i ↦ B *ᵥ v i) w) := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    have hK : K *ᵥ (∑ x, c x • Sum.elim (fun i ↦ B *ᵥ v i) w x) = 0 := by rw [hc, mulVec_zero]
    rw [mulVec_sum, Fintype.sum_sum_type] at hK
    simp only [Sum.elim_inl, Sum.elim_inr] at hK
    have hsum1 : ∑ i, K *ᵥ (c (Sum.inl i) • (B *ᵥ v i)) =
        ∑ i, (c (Sum.inl i) * lam i) • v i :=
      Finset.sum_congr rfl fun i _ ↦ by rw [mulVec_smul, mulVec_mulVec, heig i, smul_smul]
    have hsum2 : ∑ j, K *ᵥ (c (Sum.inr j) • w j) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by rw [mulVec_smul, hw_ker j, smul_zero]
    rw [hsum1, hsum2, add_zero] at hK
    have hc_inl : ∀ i, c (Sum.inl i) = 0 := fun i ↦
      (mul_eq_zero.mp (Fintype.linearIndependent_iff.mp hv _ hK i)).resolve_right (hlam i).ne
    have hc_inr : ∀ j, c (Sum.inr j) = 0 := by
      have hw_sum : ∑ j, c (Sum.inr j) • w j = 0 := by
        rw [Fintype.sum_sum_type] at hc; simp only [Sum.elim_inl, Sum.elim_inr] at hc
        have hzero1 : ∑ i, c (Sum.inl i) • (B *ᵥ v i) = 0 :=
          Finset.sum_eq_zero fun i _ ↦ by rw [hc_inl i, zero_smul]
        simpa [hzero1] using hc
      exact Fintype.linearIndependent_iff.mp hw _ hw_sum
    rintro (i | j)
    · exact hc_inl i
    · exact hc_inr j
  exact ⟨h1, h2, h3⟩

/-- **Spectral and rank properties of `B * K`** (Proposition 3.3, `jssc-module.tex:327`): given
`IsAdmissibleGainAt B K`, any `r = (K * B).rank` linearly independent eigenvectors `v i` of
`K * B` with negative eigenvalues `lam i < 0` and any `n - r` linearly independent kernel vectors
`w j` of `K` yield a full eigenbasis `(B *ᵥ v i, w j)` of `B * K` with `(B * K).rank = r`. -/
theorem properties_BK_of_eigenbasis {n m : ℕ}
    {B : Matrix (Fin n) (Fin m) ℝ} {K : Matrix (Fin m) (Fin n) ℝ}
    (hAdm : IsAdmissibleGainAt B K)
    {v : Fin (K * B).rank → (Fin m → ℝ)} {lam : Fin (K * B).rank → ℝ}
    {w : Fin (n - (K * B).rank) → (Fin n → ℝ)}
    (hv : LinearIndependent ℝ v) (hlam : ∀ i, lam i < 0)
    (heig : ∀ i, (K * B) *ᵥ v i = lam i • v i)
    (hw : LinearIndependent ℝ w) (hw_ker : ∀ j, K *ᵥ w j = 0) :
    (∀ i, (B * K) *ᵥ (B *ᵥ v i) = lam i • (B *ᵥ v i) ∧ B *ᵥ v i ≠ 0) ∧
      (∀ j, (B * K) *ᵥ w j = 0) ∧
      LinearIndependent ℝ (Sum.elim (fun i ↦ B *ᵥ v i) w) ∧
      HasRealEigenbasis (B * K) ∧
      (B * K).rank = (K * B).rank := by
  classical
  obtain ⟨h1, h2, h3⟩ := properties_BK_aux hv hlam heig hw hw_ker
  obtain ⟨U, mu, hU, hBKU, _, hcard, hRealBK⟩ :=
    diag_BK_of_eigenbasis hAdm (fun i ↦ (h1 i).1) h2 h3
  have hUdet : IsUnit U.det := (isUnit_iff_isUnit_det U).mp hU
  have hrankBK : (B * K).rank = (K * B).rank := by
    have hdiag : (B * K).rank = (diagonal mu).rank := by
      calc (B * K).rank = ((B * K) * U).rank := (rank_mul_eq_left_of_isUnit_det U _ hUdet).symm
        _ = (diagonal mu).rank := by rw [hBKU, rank_mul_eq_right_of_isUnit_det U _ hUdet]
    rw [hdiag, Matrix.rank_diagonal, hcard]
    have hcard2 :
        Fintype.card { p : Fin (K * B).rank ⊕ Fin (n - (K * B).rank) // Sum.elim lam 0 p ≠ 0 } =
          Fintype.card (Fin (K * B).rank) := by
      refine Fintype.card_congr ⟨fun p ↦ match p with
        | ⟨Sum.inl i, _⟩ => i
        | ⟨Sum.inr _, hj⟩ => False.elim (hj rfl),
        fun i ↦ ⟨Sum.inl i, (hlam i).ne⟩, ?_, fun _ ↦ rfl⟩
      rintro ⟨i | _, h⟩
      · rfl
      · exact False.elim (h rfl)
    simpa only [Fintype.card_fin] using hcard2
  exact ⟨h1, h2, h3, hRealBK, hrankBK⟩

/-- Under `IsAdmissibleGainAt B K`, `B * K` has `n` linearly independent real eigenvectors. -/
theorem hasRealEigenbasis_mul_comm_of_isAdmissibleGainAt {n m : ℕ}
    {B : Matrix (Fin n) (Fin m) ℝ} {K : Matrix (Fin m) (Fin n) ℝ}
    (hAdm : IsAdmissibleGainAt B K) :
    HasRealEigenbasis (B * K) := by
  obtain ⟨v, lam, w, hv, hlam, heig, hw, hw_ker⟩ :=
    exists_neg_eigenvectors_of_isAdmissibleGainAt hAdm
  exact (properties_BK_of_eigenbasis hAdm hv hlam heig hw hw_ker).2.2.2.1

/-- Under `IsAdmissibleGainAt B K`, every real eigenvalue of `B * K` is nonpositive. -/
theorem hasNonposEigenvalues_mul_comm_of_isAdmissibleGainAt {n m : ℕ}
    {B : Matrix (Fin n) (Fin m) ℝ} {K : Matrix (Fin m) (Fin n) ℝ}
    (hAdm : IsAdmissibleGainAt B K) :
    HasNonposEigenvalues (B * K) := by
  obtain ⟨v, lam, w, hv, hlam, heig, hw, hw_ker⟩ :=
    exists_neg_eigenvectors_of_isAdmissibleGainAt hAdm
  obtain ⟨h1, h2, h3⟩ := properties_BK_aux hv hlam heig hw hw_ker
  obtain ⟨U, mu, hU, hBKU, hmu, _, _⟩ := diag_BK_of_eigenbasis hAdm (fun i ↦ (h1 i).1) h2 h3
  refine (hasNonposEigenvalues_iff_diagonal hU hBKU).mpr fun k ↦ ?_
  rcases hmu k with h0 | ⟨i, hi⟩
  · exact h0.le
  · exact hi ▸ (hlam i).le

/-- Under `IsAdmissibleGainAt B K`, `(B * K).rank = (K * B).rank` unconditionally (covering both
`r = 0` and `1 ≤ r`). -/
theorem rank_mul_comm_of_isAdmissibleGainAt {n m : ℕ}
    {B : Matrix (Fin n) (Fin m) ℝ} {K : Matrix (Fin m) (Fin n) ℝ}
    (hAdm : IsAdmissibleGainAt B K) :
    (B * K).rank = (K * B).rank := by
  obtain ⟨v, lam, w, hv, hlam, heig, hw, hw_ker⟩ :=
    exists_neg_eigenvectors_of_isAdmissibleGainAt hAdm
  exact (properties_BK_of_eigenbasis hAdm hv hlam heig hw hw_ker).2.2.2.2

end Proposition1

/-! ### 5. Problem Formulations (`Problem 1` and `Problem 2`) -/

section ProblemFormulations

variable {n m : ℕ}

/-- The set $\mathcal{R}_s$ of symmetric-admissible control cost matrices `R ≻ 0` satisfying
`(R * K t * B).IsSymm` on `[t₀, t_f]`. -/
@[expose] def symmAdmissibleR (B : Matrix (Fin n) (Fin m) ℝ) (K : ℝ → Matrix (Fin m) (Fin n) ℝ)
    (t₀ t_f : ℝ) : Set (Matrix (Fin m) (Fin m) ℝ) :=
  { R | R.PosDef ∧ ∀ t ∈ Set.Icc t₀ t_f, (R * K t * B).IsSymm }

/-- Definitional formula for `Papers.«arxiv-2510.04083».symmAdmissibleR`. -/
theorem symmAdmissibleR_def (B : Matrix (Fin n) (Fin m) ℝ) (K : ℝ → Matrix (Fin m) (Fin n) ℝ)
    (t₀ t_f : ℝ) : symmAdmissibleR B K t₀ t_f =
      { R | R.PosDef ∧ ∀ t ∈ Set.Icc t₀ t_f, (R * K t * B).IsSymm } := rfl

@[simp, grind =]
theorem mem_symmAdmissibleR_iff {B : Matrix (Fin n) (Fin m) ℝ}
    {K : ℝ → Matrix (Fin m) (Fin n) ℝ} {t₀ t_f : ℝ} {R : Matrix (Fin m) (Fin m) ℝ} :
    R ∈ symmAdmissibleR B K t₀ t_f ↔
      R.PosDef ∧ ∀ t ∈ Set.Icc t₀ t_f, (R * K t * B).IsSymm := Iff.rfl

/-- Equivalent equality form `R * K t * B = Bᵀ * (K t)ᵀ * R` for membership in
`symmAdmissibleR`. -/
theorem mem_symmAdmissibleR_iff_eq_transpose {B : Matrix (Fin n) (Fin m) ℝ}
    {K : ℝ → Matrix (Fin m) (Fin n) ℝ} {t₀ t_f : ℝ} {R : Matrix (Fin m) (Fin m) ℝ} :
    R ∈ symmAdmissibleR B K t₀ t_f ↔
      R.PosDef ∧ ∀ t ∈ Set.Icc t₀ t_f, R * K t * B = Bᵀ * (K t)ᵀ * R := by
  rw [mem_symmAdmissibleR_iff]
  refine and_congr_right fun hR ↦ forall₂_congr fun t _ ↦ ?_
  rw [IsSymm, transpose_mul, transpose_mul, hR.isHermitian.isSymm.eq, Matrix.mul_assoc,
    Matrix.mul_assoc, eq_comm]

/-- Predicate asserting that cost matrices `(Q, F, R)` with `Q ≽ 0`, `F ≽ 0`, `R ≻ 0` generate
the feedback trajectory `K(t)` on `[t₀, t_f]` via `Bᵀ * P(t) = -R * K(t)` for the canonical DRE
solution `P = matrixDRESol A B Q R F t₀ t_f`. -/
@[expose] def IsGeneratedFeedback (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q F : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (K : ℝ → Matrix (Fin m) (Fin n) ℝ) (t₀ t_f : ℝ) : Prop :=
  Q.PosSemidef ∧ F.PosSemidef ∧ R.PosDef ∧
    ∀ t ∈ Set.Icc t₀ t_f, Bᵀ * matrixDRESol A B Q R F t₀ t_f t = -R * K t

/-- Definitional formula for `Papers.«arxiv-2510.04083».IsGeneratedFeedback`. -/
theorem isGeneratedFeedback_def (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q F : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (K : ℝ → Matrix (Fin m) (Fin n) ℝ) (t₀ t_f : ℝ) : IsGeneratedFeedback A B Q F R K t₀ t_f =
      (Q.PosSemidef ∧ F.PosSemidef ∧ R.PosDef ∧
        ∀ t ∈ Set.Icc t₀ t_f, Bᵀ * matrixDRESol A B Q R F t₀ t_f t = -R * K t) := rfl

@[simp, grind =]
theorem isGeneratedFeedback_iff {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {Q F : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    {K : ℝ → Matrix (Fin m) (Fin n) ℝ} {t₀ t_f : ℝ} :
    IsGeneratedFeedback A B Q F R K t₀ t_f ↔
      Q.PosSemidef ∧ F.PosSemidef ∧ R.PosDef ∧
        ∀ t ∈ Set.Icc t₀ t_f, Bᵀ * matrixDRESol A B Q R F t₀ t_f t = -R * K t := Iff.rfl

/-- Equivalent explicit feedback form `K t = -(R⁻¹ * Bᵀ * matrixDRESol A B Q R F t₀ t_f t)` for
`IsGeneratedFeedback`. -/
theorem isGeneratedFeedback_iff_eq_neg_inv_mul {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} {Q F : Matrix (Fin n) (Fin n) ℝ}
    {R : Matrix (Fin m) (Fin m) ℝ} {K : ℝ → Matrix (Fin m) (Fin n) ℝ} {t₀ t_f : ℝ} :
    IsGeneratedFeedback A B Q F R K t₀ t_f ↔
      Q.PosSemidef ∧ F.PosSemidef ∧ R.PosDef ∧
        ∀ t ∈ Set.Icc t₀ t_f, K t = -(R⁻¹ * Bᵀ * matrixDRESol A B Q R F t₀ t_f t) := by
  classical
  rw [isGeneratedFeedback_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun hR ↦
    forall₂_congr fun t _ ↦ ?_
  have hRunit : IsUnit R.det := (isUnit_iff_isUnit_det R).mp hR.isUnit
  constructor
  · intro h
    have hmul := congrArg (R⁻¹ * ·) h
    rw [Matrix.neg_mul, Matrix.mul_neg, ← Matrix.mul_assoc R⁻¹ R (K t),
      Matrix.nonsing_inv_mul _ hRunit, Matrix.one_mul] at hmul
    rw [Matrix.mul_assoc, hmul, neg_neg]
  · intro h
    rw [h, Matrix.neg_mul, Matrix.mul_neg, ← Matrix.mul_assoc R, ← Matrix.mul_assoc R,
      Matrix.mul_nonsing_inv _ hRunit, Matrix.one_mul, neg_neg]

/-- Any `R` generating `K` via `(Q, F, R)` lies in `symmAdmissibleR B K t₀ t_f`. -/
theorem IsGeneratedFeedback.mem_symmAdmissibleR {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} {Q F : Matrix (Fin n) (Fin n) ℝ}
    {R : Matrix (Fin m) (Fin m) ℝ} {K : ℝ → Matrix (Fin m) (Fin n) ℝ} {t₀ t_f : ℝ}
    (h : IsGeneratedFeedback A B Q F R K t₀ t_f) : R ∈ symmAdmissibleR B K t₀ t_f := by
  rcases (isGeneratedFeedback_iff.mp h) with ⟨hQ, hF, hR, hEq⟩
  refine ⟨hR, fun t ht ↦ ?_⟩
  by_cases hle : t₀ ≤ t_f
  · have hPsymm : (matrixDRESol A B Q R F t₀ t_f t).IsSymm :=
      isSymm_matrixDRESol hle hQ hR hF t ht
    have hRKB : R * K t * B = -(Bᵀ * matrixDRESol A B Q R F t₀ t_f t * B) := by
      simpa [Matrix.neg_mul, Matrix.mul_neg] using (congrArg (-· * B) (hEq t ht)).symm
    rw [hRKB, IsSymm, transpose_neg, transpose_mul, transpose_mul, transpose_transpose,
      hPsymm.eq, Matrix.mul_assoc]
  · exact absurd (ht.1.trans ht.2) hle

/-- Any `IsGeneratedFeedback` triple forces `IsAdmissibleGainAt B (K t)` at every
`t ∈ Set.Icc t₀ t_f`. -/
theorem IsGeneratedFeedback.forall_isAdmissibleGainAt {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} {Q F : Matrix (Fin n) (Fin n) ℝ}
    {R : Matrix (Fin m) (Fin m) ℝ} {K : ℝ → Matrix (Fin m) (Fin n) ℝ} {t₀ t_f : ℝ}
    (h : IsGeneratedFeedback A B Q F R K t₀ t_f) :
    ∀ t ∈ Set.Icc t₀ t_f, IsAdmissibleGainAt B (K t) := by
  rcases (isGeneratedFeedback_iff.mp h) with ⟨hQ, hF, hR, hEq⟩
  intro t ht
  by_cases hle : t₀ ≤ t_f
  · exact forall_isAdmissibleGainAt_of_const_feedbackEq hR
      (fun s hs ↦ ⟨posSemidef_matrixDRESol hle hQ hR hF s hs, hEq s hs⟩) t ht
  · exact absurd (ht.1.trans ht.2) hle

/-- Solution set for Problem 1a (Problem 2.2, `jssc-module.tex:213`): positive definite
matrices `R` matching `Bᵀ * backwardSylvesterSol A Q B K F t₀ t_f t = -R * K t` on `[t₀, t_f]`.
-/
@[expose] def problem1aSolutions (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q F : Matrix (Fin n) (Fin n) ℝ) (K : ℝ → Matrix (Fin m) (Fin n) ℝ) (t₀ t_f : ℝ) :
    Set (Matrix (Fin m) (Fin m) ℝ) :=
  { R | R.PosDef ∧
    ∀ t ∈ Set.Icc t₀ t_f, Bᵀ * backwardSylvesterSol A Q B K F t₀ t_f t = -R * K t }

/-- Definitional formula for `Papers.«arxiv-2510.04083».problem1aSolutions`. -/
theorem problem1aSolutions_def (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q F : Matrix (Fin n) (Fin n) ℝ) (K : ℝ → Matrix (Fin m) (Fin n) ℝ) (t₀ t_f : ℝ) :
    problem1aSolutions A B Q F K t₀ t_f = { R | R.PosDef ∧
      ∀ t ∈ Set.Icc t₀ t_f, Bᵀ * backwardSylvesterSol A Q B K F t₀ t_f t = -R * K t } := rfl

@[simp, grind =]
theorem mem_problem1aSolutions_iff {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {Q F : Matrix (Fin n) (Fin n) ℝ} {K : ℝ → Matrix (Fin m) (Fin n) ℝ} {t₀ t_f : ℝ}
    {R : Matrix (Fin m) (Fin m) ℝ} : R ∈ problem1aSolutions A B Q F K t₀ t_f ↔
      R.PosDef ∧
        ∀ t ∈ Set.Icc t₀ t_f, Bᵀ * backwardSylvesterSol A Q B K F t₀ t_f t = -R * K t := Iff.rfl

/-- Under `t₀ ≤ t_f`, `Q ≽ 0`, `F ≽ 0`, and continuous `K` on `[t₀, t_f]`, `problem1aSolutions`
coincides with the set of `R` satisfying `IsGeneratedFeedback A B Q F R K t₀ t_f`. -/
theorem mem_problem1aSolutions_iff_isGeneratedFeedback {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} {Q F : Matrix (Fin n) (Fin n) ℝ}
    {K : ℝ → Matrix (Fin m) (Fin n) ℝ} {t₀ t_f : ℝ} (ht : t₀ ≤ t_f)
    (hQ : Q.PosSemidef) (hF : F.PosSemidef) (hK : ContinuousOn K (Set.Icc t₀ t_f))
    {R : Matrix (Fin m) (Fin m) ℝ} :
    R ∈ problem1aSolutions A B Q F K t₀ t_f ↔ IsGeneratedFeedback A B Q F R K t₀ t_f := by
  classical
  constructor
  · rintro ⟨hR, hEq⟩
    have heq_sol := eqOn_matrixDRESol_of_isBackwardSylvesterOn ht hQ hR hF
      (isBackwardSylvesterOn_backwardSylvesterSol ht hK) hEq backwardSylvesterSol_end
    exact ⟨hQ, hF, hR, fun t ht_mem ↦ by rw [← heq_sol ht_mem]; exact hEq t ht_mem⟩
  · intro hGen
    rcases (isGeneratedFeedback_iff.mp hGen) with ⟨_, _, hR, hEq⟩
    have hRunit : IsUnit R.det := (isUnit_iff_isUnit_det R).mp hR.isUnit
    have hPdre : IsMatrixDREOn A B Q R (matrixDRESol A B Q R F t₀ t_f) t₀ t_f :=
      isMatrixDREOn_matrixDRESol ht hQ hR hF
    have hPsylv_dre : IsBackwardSylvesterOn A Q B K
        (matrixDRESol A B Q R F t₀ t_f) t₀ t_f := by
      rw [isBackwardSylvesterOn_iff]; intro t ht_mem
      have hKt : R⁻¹ * Bᵀ * matrixDRESol A B Q R F t₀ t_f t = -K t := by
        have hmul := congrArg (R⁻¹ * ·) (hEq t ht_mem)
        rw [Matrix.neg_mul, Matrix.mul_neg, ← Matrix.mul_assoc R⁻¹ R (K t),
          Matrix.nonsing_inv_mul _ hRunit, Matrix.one_mul] at hmul
        rw [Matrix.mul_assoc, hmul]
      open scoped Matrix.Norms.Elementwise in
      refine (hPdre t ht_mem).congr_deriv ?_
      rw [matrixDRERHS_def]
      have hquad : matrixDRESol A B Q R F t₀ t_f t * B * R⁻¹ * Bᵀ *
          matrixDRESol A B Q R F t₀ t_f t =
          -(matrixDRESol A B Q R F t₀ t_f t * (B * K t)) := by
        calc matrixDRESol A B Q R F t₀ t_f t * B * R⁻¹ * Bᵀ *
              matrixDRESol A B Q R F t₀ t_f t
            = matrixDRESol A B Q R F t₀ t_f t * B *
                (R⁻¹ * Bᵀ * matrixDRESol A B Q R F t₀ t_f t) := by simp only [Matrix.mul_assoc]
          _ = -(matrixDRESol A B Q R F t₀ t_f t * (B * K t)) := by
                rw [hKt]; simp only [Matrix.mul_neg, Matrix.mul_assoc]
      rw [hquad, Matrix.mul_add]; abel
    have heq_sylv := eqOn_backwardSylvesterSol ht hK matrixDRESol_end hPsylv_dre
    exact ⟨hR, fun t ht_mem ↦ by rw [← heq_sylv ht_mem]; exact hEq t ht_mem⟩

/-- Solution set for Problem 1b (Problem 2.2, `jssc-module.tex:213`): positive definite
matrices `R` compatible with given terminal cost `F` for some `Q ≽ 0`. -/
@[expose] def problem1bSolutions (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (F : Matrix (Fin n) (Fin n) ℝ) (K : ℝ → Matrix (Fin m) (Fin n) ℝ) (t₀ t_f : ℝ) :
    Set (Matrix (Fin m) (Fin m) ℝ) :=
  { R | ∃ Q, IsGeneratedFeedback A B Q F R K t₀ t_f }

/-- Definitional formula for `Papers.«arxiv-2510.04083».problem1bSolutions`. -/
theorem problem1bSolutions_def (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (F : Matrix (Fin n) (Fin n) ℝ) (K : ℝ → Matrix (Fin m) (Fin n) ℝ) (t₀ t_f : ℝ) :
    problem1bSolutions A B F K t₀ t_f = { R | ∃ Q, IsGeneratedFeedback A B Q F R K t₀ t_f } := rfl

@[simp, grind =]
theorem mem_problem1bSolutions_iff {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {F : Matrix (Fin n) (Fin n) ℝ} {K : ℝ → Matrix (Fin m) (Fin n) ℝ} {t₀ t_f : ℝ}
    {R : Matrix (Fin m) (Fin m) ℝ} :
    R ∈ problem1bSolutions A B F K t₀ t_f ↔ ∃ Q, IsGeneratedFeedback A B Q F R K t₀ t_f := Iff.rfl

/-- Solution set for Problem 2a (Problem 2.3, `jssc-module.tex:227`), recovering `Q ≽ 0` from given
`R` and `F`. -/
@[expose] def problem2aQSolutions (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (F : Matrix (Fin n) (Fin n) ℝ)
    (K : ℝ → Matrix (Fin m) (Fin n) ℝ) (t₀ t_f : ℝ) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  { Q | IsGeneratedFeedback A B Q F R K t₀ t_f }

/-- Definitional formula for `Papers.«arxiv-2510.04083».problem2aQSolutions`. -/
theorem problem2aQSolutions_def (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (F : Matrix (Fin n) (Fin n) ℝ)
    (K : ℝ → Matrix (Fin m) (Fin n) ℝ) (t₀ t_f : ℝ) :
    problem2aQSolutions A B R F K t₀ t_f = { Q | IsGeneratedFeedback A B Q F R K t₀ t_f } := rfl

@[simp, grind =]
theorem mem_problem2aQSolutions_iff {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {R : Matrix (Fin m) (Fin m) ℝ} {F : Matrix (Fin n) (Fin n) ℝ}
    {K : ℝ → Matrix (Fin m) (Fin n) ℝ} {t₀ t_f : ℝ} {Q : Matrix (Fin n) (Fin n) ℝ} :
    Q ∈ problem2aQSolutions A B R F K t₀ t_f ↔ IsGeneratedFeedback A B Q F R K t₀ t_f := Iff.rfl

/-- Solution set for Problem 2a (Problem 2.3, `jssc-module.tex:227`), recovering `F ≽ 0` from given
`R` and `Q`. -/
@[expose] def problem2aFSolutions (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ)
    (K : ℝ → Matrix (Fin m) (Fin n) ℝ) (t₀ t_f : ℝ) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  { F | IsGeneratedFeedback A B Q F R K t₀ t_f }

/-- Definitional formula for `Papers.«arxiv-2510.04083».problem2aFSolutions`. -/
theorem problem2aFSolutions_def (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ)
    (K : ℝ → Matrix (Fin m) (Fin n) ℝ) (t₀ t_f : ℝ) :
    problem2aFSolutions A B R Q K t₀ t_f = { F | IsGeneratedFeedback A B Q F R K t₀ t_f } := rfl

@[simp, grind =]
theorem mem_problem2aFSolutions_iff {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {R : Matrix (Fin m) (Fin m) ℝ} {Q : Matrix (Fin n) (Fin n) ℝ}
    {K : ℝ → Matrix (Fin m) (Fin n) ℝ} {t₀ t_f : ℝ} {F : Matrix (Fin n) (Fin n) ℝ} :
    F ∈ problem2aFSolutions A B R Q K t₀ t_f ↔ IsGeneratedFeedback A B Q F R K t₀ t_f := Iff.rfl

/-- Solution set for Problem 2b (Problem 2.3, `jssc-module.tex:227`), jointly recovering `(Q, F)`
from
given `R`. -/
@[expose] def problem2bSolutions (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (K : ℝ → Matrix (Fin m) (Fin n) ℝ) (t₀ t_f : ℝ) :
    Set (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ) :=
  { p | IsGeneratedFeedback A B p.1 p.2 R K t₀ t_f }

/-- Definitional formula for `Papers.«arxiv-2510.04083».problem2bSolutions`. -/
theorem problem2bSolutions_def (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (K : ℝ → Matrix (Fin m) (Fin n) ℝ) (t₀ t_f : ℝ) :
    problem2bSolutions A B R K t₀ t_f = { p | IsGeneratedFeedback A B p.1 p.2 R K t₀ t_f } := rfl

@[simp, grind =]
theorem mem_problem2bSolutions_iff {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {R : Matrix (Fin m) (Fin m) ℝ} {K : ℝ → Matrix (Fin m) (Fin n) ℝ} {t₀ t_f : ℝ}
    {p : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ} :
    p ∈ problem2bSolutions A B R K t₀ t_f ↔ IsGeneratedFeedback A B p.1 p.2 R K t₀ t_f := Iff.rfl

end ProblemFormulations

/-! ### 6. Concrete `Fin 2` Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Concrete `Fin 2` non-vacuity and sharpness witnesses for admissibility and generated feedback:
1. `(I₂, -I₂)` satisfies `IsStrictAdmissibleGainAt`.
2. A rank-1 pair `(B₁, K₁)` satisfies `IsAdmissibleGainAt` but fails `IsStrictAdmissibleGainAt`.
3. `(I₂, I₂)` fails `IsAdmissibleGainAt` (positive eigenvalue `+1`).
4. The closed-loop rotation witness from `Matrix.backwardSylvester_fin2_witness` satisfies
   `IsGeneratedFeedback`, lies in `problem1aSolutions`, and induces `R = I₂ ∈ symmAdmissibleR`. -/
theorem inverseLQR_preliminaries_fin2_witnesses :
    let B₁ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let K₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![(-1 : ℝ), 0]
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
      if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0
    let K : ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
      fun t ↦ -((2 - t)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ))
    IsStrictAdmissibleGainAt (1 : Matrix (Fin 2) (Fin 2) ℝ) (-1) ∧
      (IsAdmissibleGainAt B₁ K₁ ∧ ¬ IsStrictAdmissibleGainAt B₁ K₁) ∧
      ¬ IsAdmissibleGainAt (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 ∧
      (IsGeneratedFeedback A 1 0 1 1 K 0 1 ∧
        (1 : Matrix (Fin 2) (Fin 2) ℝ) ∈ problem1aSolutions A 1 0 1 K 0 1 ∧
        (1 : Matrix (Fin 2) (Fin 2) ℝ) ∈ symmAdmissibleR (1 : Matrix (Fin 2) (Fin 2) ℝ) K 0 1) := by
  intro B₁ K₁ A K
  have hStrict : IsStrictAdmissibleGainAt (1 : Matrix (Fin 2) (Fin 2) ℝ) (-1) := by
    rw [← exists_posDef_posDef_feedbackEq_iff (1 : Matrix (Fin 2) (Fin 2) ℝ) (-1)]
    exact ⟨1, 1, PosDef.one, PosDef.one, by simp⟩
  have hRank1Adm : IsAdmissibleGainAt B₁ K₁ := by
    rw [← exists_posDef_posSemidef_feedbackEq_iff B₁ K₁]
    refine ⟨1, Matrix.diagonal ![(1 : ℝ), 0], PosDef.one,
      PosSemidef.diagonal (fun i ↦ by fin_cases i <;> norm_num), ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [B₁, K₁]
  have hRank1NotStrict : ¬ IsStrictAdmissibleGainAt B₁ K₁ := by
    rintro ⟨_, hrank⟩
    have hK₁ : K₁.rank = 1 := by
      simp only [K₁, Matrix.rank_diagonal, Fintype.card_subtype]
      have hs : (Finset.univ.filter fun i : Fin 2 ↦ (![(-1 : ℝ), 0] i) ≠ 0) = {0} := by
        ext i; fin_cases i <;> simp
      rw [hs, Finset.card_singleton]
    have hB₁ : B₁.rank = 2 := by simp [B₁]
    omega
  have hBad : ¬ IsAdmissibleGainAt (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 := by
    rintro ⟨_, hNonpos, _⟩
    have hle := hNonpos 1 ![1, 0] (fun h ↦ by simpa using congrFun h 0) (by simp)
    norm_num at hle
  obtain ⟨_, _, _, hEqDRE⟩ := Matrix.backwardSylvester_fin2_witness
  have hGen : IsGeneratedFeedback A 1 0 1 1 K 0 1 := by
    refine ⟨PosSemidef.zero, PosDef.one.posSemidef, PosDef.one, fun t ht ↦ ?_⟩
    have hPeq := (hEqDRE ht).symm
    dsimp only at hPeq
    rw [Matrix.transpose_one, Matrix.one_mul, Matrix.neg_mul, Matrix.one_mul, hPeq]
    simp [K]
  have hCont : ContinuousOn K (Set.Icc (0 : ℝ) 1) := by
    have hinv : ContinuousOn (fun t : ℝ ↦ (2 - t)⁻¹) (Set.Icc (0 : ℝ) 1) :=
      ((continuousOn_const (c := (2 : ℝ))).sub continuousOn_id).inv₀
        fun t ht ↦ show (2 : ℝ) - t ≠ 0 by linarith [ht.2]
    exact (hinv.smul continuousOn_const).neg
  have hP1a : (1 : Matrix (Fin 2) (Fin 2) ℝ) ∈ problem1aSolutions A 1 0 1 K 0 1 :=
    (mem_problem1aSolutions_iff_isGeneratedFeedback zero_le_one PosSemidef.zero
      PosDef.one.posSemidef hCont).mpr hGen
  exact ⟨hStrict, ⟨hRank1Adm, hRank1NotStrict⟩, hBad, hGen, hP1a, hGen.mem_symmAdmissibleR⟩

end Witnesses

end Papers.arxiv_2510_04083
