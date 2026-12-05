module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Jon Ryu, Samuel Zhou, Gregory W.
   Wornell, "Revisiting Orbital Minimization Method for Neural Operator Decomposition",
   arXiv:2510.21952 (v1), https://arxiv.org/abs/2510.21952. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_21952.Defs
public import Mathlib.Analysis.Matrix.Spectrum
public import PaperLib.Optimization.Conic.SymmFrobenius
public import PaperLib.Optimization.Conic.RankOneDecomp
public import TauCeti.Analysis.InnerProductSpace.KyFan
public import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import Mathlib.Analysis.Matrix.Order

/-!
# Consistency of the Matrix OMM-$p$ Objective and Multicolumn Rayleigh Quotients

This module formalizes the variational characterization of the top-$k$ eigensubspace via the
constrained and unconstrained multicolumn Rayleigh quotient problems, the universal minimum value of
the matrix OMM-$p$ objective for positive semidefinite matrices, counterexamples to the literal
subspace-equality statement in the rank-deficient and degenerate-eigenvalue regimes, and sharp
repairs characterizing OMM-$p$ global minimizers.

All declarations live in `namespace Papers.«arxiv-2510.21952»` and use standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2510.21952».topEigenvalueSum`: sum of the largest `k` eigenvalues of a real
  symmetric/Hermitian matrix in nonincreasing order.
* `Papers.«arxiv-2510.21952».exists_ordered_orthonormal_eigenbasis`: existence of an orthonormal
  eigenbasis ordered to match `Matrix.IsHermitian.eigenvalues₀`.
* `Papers.«arxiv-2510.21952».rayleighTraceObj_le_topEigenvalueSum`,
  `Papers.«arxiv-2510.21952».isGreatest_rayleighTraceObj`,
  `Papers.«arxiv-2510.21952».rayleighTraceObj_unconstrained_le`,
  `Papers.«arxiv-2510.21952».isGreatest_rayleighTraceObj_unconstrained`: Ky Fan upper bound and
  attainment for constrained and unconstrained multicolumn Rayleigh quotients.
* `Papers.«arxiv-2510.21952».ommObj_sub_tail_ge`,
  `Papers.«arxiv-2510.21952».topEigenvalueSum_min_le_ommObj`,
  `Papers.«arxiv-2510.21952».isLeast_ommObj`: tail lower bound and universal global minimum of
  `ommObj` for all PSD matrices and all `p ≥ 1`.
* `Papers.«arxiv-2510.21952».thm_main_second_claim_counterexample_rank_lt`,
  `Papers.«arxiv-2510.21952».thm_main_second_claim_counterexample_degenerate`: counterexamples
  showing that the literal prefix-projection identity fails when `A.rank < k` or `λ_k = λ_{k+1}`.
* `Papers.«arxiv-2510.21952».ommObj_eq_min_iff_proj_of_le_rank`,
  `Papers.«arxiv-2510.21952».ommObj_eq_min_iff_eq_topProj_of_gap`,
  `Papers.«arxiv-2510.21952».ommObj_eq_min_iff_mul_eq_of_rank_le`,
  `Papers.«arxiv-2510.21952».exists_matrix_omm_nonvacuous_witness`: sharp characterizations of
  OMM-$p$ minimizers for `k ≤ A.rank`, under a spectral gap, and for `A.rank ≤ k`, plus a
  non-vacuous non-diagonal witness.

## Source correspondence

Formalizes Section 2.1 (`eq:multicol_rayleigh`, `eq:multicol_rayleigh_unconstrained`), Section
2.2.2 (`thm:main`), and Appendix A.2 of `neurips_2025.tex`
(`arXiv:2510.21952v1`).
-/

public section

noncomputable section

namespace Papers.arxiv_2510_21952

open Matrix Finset
open scoped InnerProductSpace

/-! ### 1. Top Eigenvalue Sums and Orthonormal Eigenbases -/

section EigenvalueSums

/-- Sum of the largest `k` eigenvalues of a Hermitian matrix `A` in nonincreasing order
`hA.eigenvalues₀`. -/
def topEigenvalueSum {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card ι) ↦ (i : ℕ) < k),
    hA.eigenvalues₀ i

/-- Definitional unfolding for `topEigenvalueSum`. -/
theorem topEigenvalueSum_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (k : ℕ) :
    topEigenvalueSum hA k =
      ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card ι) ↦ (i : ℕ) < k),
        hA.eigenvalues₀ i :=
  (rfl)

/-- The top-`0` eigenvalue sum vanishes. -/
@[simp]
theorem topEigenvalueSum_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    topEigenvalueSum hA 0 = 0 := by
  simp [topEigenvalueSum_def]

/-- For a positive semidefinite matrix `A`, truncating `k` at `A.rank` does not change
`topEigenvalueSum`. -/
theorem topEigenvalueSum_min_rank {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosSemidef) (k : ℕ) :
    topEigenvalueSum hA.isHermitian (min k A.rank) = topEigenvalueSum hA.isHermitian k := by
  rw [topEigenvalueSum_def, topEigenvalueSum_def]
  refine Finset.sum_subset (fun i hi ↦ ?_) ?_
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact lt_of_lt_of_le hi (Nat.min_le_left _ _)
  · intro i hi hni
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi hni
    have hle : A.rank ≤ (i : ℕ) := by omega
    exact hA.eigenvalues₀_eq_zero_of_rank_le le_rfl i hle

/-- The sum of all sorted eigenvalues of a real Hermitian matrix equals its trace. -/
private lemma sum_eigenvalues₀_eq_trace {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    ∑ i : Fin (Fintype.card ι), hA.eigenvalues₀ i = A.trace := by
  rw [hA.trace_eq_sum_eigenvalues]
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
  exact Fintype.sum_equiv e (fun i ↦ hA.eigenvalues₀ i) (fun j ↦ hA.eigenvalues j) fun i ↦
    (hA.eigenvalues_apply_equivOfCardEq i).symm

/-- For a positive semidefinite matrix `A` with `A.rank ≤ k`, `topEigenvalueSum hA.isHermitian k`
equals `A.trace`. -/
theorem topEigenvalueSum_eq_trace_of_rank_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosSemidef) {k : ℕ} (hk : A.rank ≤ k) :
    topEigenvalueSum hA.isHermitian k = A.trace := by
  rw [topEigenvalueSum_def, ← sum_eigenvalues₀_eq_trace hA.isHermitian]
  refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
  exact hA.eigenvalues₀_eq_zero_of_rank_le hk i hi

/-- For a positive semidefinite matrix `A`, `topEigenvalueSum` is nonnegative. -/
theorem topEigenvalueSum_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosSemidef) (k : ℕ) :
    0 ≤ topEigenvalueSum hA.isHermitian k := by
  rw [topEigenvalueSum_def]
  exact Finset.sum_nonneg fun i _ ↦ hA.eigenvalues₀_nonneg i

/-- Every real Hermitian matrix admits an orthonormal eigenbasis ordered to match
`hA.eigenvalues₀`. -/
theorem exists_ordered_orthonormal_eigenbasis {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    ∃ w : Fin (Fintype.card ι) → (ι → ℝ),
      (∀ i j, w i ⬝ᵥ w j = if i = j then 1 else 0) ∧
        ∀ i, A *ᵥ w i = hA.eigenvalues₀ i • w i := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
  refine ⟨fun i ↦ ⇑(hA.eigenvectorBasis (e i)), fun i j ↦ ?_, fun i ↦ ?_⟩
  · have horth := (orthonormal_iff_ite.mp hA.eigenvectorBasis.orthonormal) (e j) (e i)
    have hinner :
        ⟪hA.eigenvectorBasis (e j), hA.eigenvectorBasis (e i)⟫_ℝ =
          ⇑(hA.eigenvectorBasis (e i)) ⬝ᵥ ⇑(hA.eigenvectorBasis (e j)) := by
      simp [EuclideanSpace.inner_eq_star_dotProduct]
    rw [hinner] at horth
    simpa [e.apply_eq_iff_eq, eq_comm] using horth
  · rw [hA.mulVec_eigenvectorBasis (e i), hA.eigenvalues_apply_equivOfCardEq i]

end EigenvalueSums

section OrthonormalBasisMatrixHelpers

private lemma filter_lt_card_eq_min (n k : ℕ) :
    (Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < k)).card = min k n := by
  calc (Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < k)).card
      = (Finset.univ : Finset (Fin (min k n))).card :=
          Finset.card_bij
            (fun i hi ↦ ⟨i.1, lt_min (Finset.mem_filter.mp hi).2 i.2⟩)
            (fun _ _ ↦ Finset.mem_univ _)
            (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
            (fun j _ ↦ ⟨⟨j.1, lt_of_lt_of_le j.2 (min_le_right _ _)⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_lt_of_le j.2 (min_le_left _ _)⟩,
              Fin.ext rfl⟩)
    _ = min k n := by simp

private lemma sum_filter_lt_eq_sum_castLE {n k : ℕ} (hk : k ≤ n) (f : Fin n → ℝ) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < k), f i =
      ∑ j : Fin k, f (Fin.castLE hk j) := by
  symm
  refine Finset.sum_bij (fun j _ ↦ Fin.castLE hk j)
    (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩)
    (fun _ _ _ _ h ↦ Fin.castLE_injective hk h) ?_ (fun _ _ ↦ rfl)
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact ⟨⟨i.1, hi⟩, Finset.mem_univ _, Fin.ext rfl⟩

private lemma basisMat_mul_transpose {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : Fin (Fintype.card ι) → (ι → ℝ))
    (hw : ∀ i j, w i ⬝ᵥ w j = if i = j then 1 else 0) :
    let W : Matrix ι (Fin (Fintype.card ι)) ℝ := Matrix.of fun r i ↦ w i r
    Wᵀ * W = 1 ∧ W * Wᵀ = 1 := by
  intro W
  have hWTW : Wᵀ * W = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply]
    exact hw i j
  have hWWT : W * Wᵀ = 1 :=
    (Matrix.mul_eq_one_comm_of_card_eq _ _ _ (Fintype.card_fin (Fintype.card ι))).mp hWTW
  exact ⟨hWTW, hWWT⟩

private lemma trace_eq_sum_dotProduct_basis {ι : Type*} [Fintype ι]
    (w : Fin (Fintype.card ι) → (ι → ℝ))
    (hw : ∀ i j, w i ⬝ᵥ w j = if i = j then 1 else 0)
    (B : Matrix ι ι ℝ) :
    B.trace = ∑ i : Fin (Fintype.card ι), w i ⬝ᵥ (B *ᵥ w i) := by
  classical
  let W : Matrix ι (Fin (Fintype.card ι)) ℝ := Matrix.of fun r i ↦ w i r
  have hWWT := (basisMat_mul_transpose w hw).2
  calc B.trace
      = (B * (W * Wᵀ)).trace := by rw [hWWT, Matrix.mul_one]
    _ = (Wᵀ * B * W).trace := by rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
    _ = ∑ i : Fin (Fintype.card ι), w i ⬝ᵥ (B *ᵥ w i) := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
          dotProduct, Matrix.mulVec, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ by
          dsimp only [W, Matrix.of_apply]
          ring

private lemma dotProduct_self_eq_sum_basis {ι : Type*} [Fintype ι]
    (w : Fin (Fintype.card ι) → (ι → ℝ))
    (hw : ∀ i j, w i ⬝ᵥ w j = if i = j then 1 else 0) (v : ι → ℝ) :
    v ⬝ᵥ v = ∑ i : Fin (Fintype.card ι), (w i ⬝ᵥ v) ^ 2 := by
  classical
  let W : Matrix ι (Fin (Fintype.card ι)) ℝ := Matrix.of fun r i ↦ w i r
  have hWWT := (basisMat_mul_transpose w hw).2
  calc v ⬝ᵥ v
      = v ⬝ᵥ ((W * Wᵀ) *ᵥ v) := by rw [hWWT, Matrix.one_mulVec]
    _ = (Wᵀ *ᵥ v) ⬝ᵥ (Wᵀ *ᵥ v) := by
        rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    _ = ∑ i : Fin (Fintype.card ι), (w i ⬝ᵥ v) ^ 2 := by
        simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Matrix.of_apply, sq, W]

private lemma dotProduct_mulVec_eq_sum_eigenvalues₀ {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (w : Fin (Fintype.card ι) → (ι → ℝ))
    (hw_orth : ∀ i j, w i ⬝ᵥ w j = if i = j then 1 else 0)
    (hw_eig : ∀ i, A *ᵥ w i = hA.eigenvalues₀ i • w i) (v : ι → ℝ) :
    v ⬝ᵥ (A *ᵥ v) = ∑ i : Fin (Fintype.card ι), hA.eigenvalues₀ i * (w i ⬝ᵥ v) ^ 2 := by
  let W : Matrix ι (Fin (Fintype.card ι)) ℝ := Matrix.of fun r i ↦ w i r
  have hWWT := (basisMat_mul_transpose w hw_orth).2
  have hv_exp : v = ∑ i : Fin (Fintype.card ι), (w i ⬝ᵥ v) • w i := by
    calc v = (W * Wᵀ) *ᵥ v := by rw [hWWT, Matrix.one_mulVec]
      _ = W *ᵥ (Wᵀ *ᵥ v) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = ∑ i : Fin (Fintype.card ι), (w i ⬝ᵥ v) • w i := by
          ext r
          simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply,
            Finset.sum_apply, Pi.smul_apply, smul_eq_mul, W]
          exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_comm]
  have hAv_exp : A *ᵥ v =
      ∑ i : Fin (Fintype.card ι), (hA.eigenvalues₀ i * (w i ⬝ᵥ v)) • w i := by
    conv_lhs => rw [hv_exp, Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.mulVec_smul, hw_eig i, smul_smul, mul_comm]
  rw [hAv_exp]
  simp only [dotProduct_sum, dotProduct_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [dotProduct_comm, sq, mul_assoc]

private lemma eq_of_mulVec_basis_eq {ι : Type*} [Fintype ι]
    (w : Fin (Fintype.card ι) → (ι → ℝ))
    (hw : ∀ i j, w i ⬝ᵥ w j = if i = j then 1 else 0)
    {B₁ B₂ : Matrix ι ι ℝ} (h : ∀ i, B₁ *ᵥ w i = B₂ *ᵥ w i) :
    B₁ = B₂ := by
  classical
  let W : Matrix ι (Fin (Fintype.card ι)) ℝ := Matrix.of fun r i ↦ w i r
  have hWWT := (basisMat_mul_transpose w hw).2
  have hmul : B₁ * W = B₂ * W := by
    ext r i
    have hi := congrFun (h i) r
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, W] using hi
  calc B₁ = B₁ * (W * Wᵀ) := by rw [hWWT, Matrix.mul_one]
    _ = (B₁ * W) * Wᵀ := (Matrix.mul_assoc _ _ _).symm
    _ = (B₂ * W) * Wᵀ := by rw [hmul]
    _ = B₂ * (W * Wᵀ) := Matrix.mul_assoc _ _ _
    _ = B₂ := by rw [hWWT, Matrix.mul_one]

private lemma eigenvalues₀_pos_of_lt_rank {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosSemidef) {i : Fin (Fintype.card ι)} (hi : (i : ℕ) < A.rank) :
    0 < hA.isHermitian.eigenvalues₀ i := by
  by_contra hle
  have hnonpos : hA.isHermitian.eigenvalues₀ i ≤ 0 := not_lt.mp hle
  have hzero : ∀ j : Fin (Fintype.card ι), (i : ℕ) ≤ (j : ℕ) →
      hA.isHermitian.eigenvalues₀ j = 0 := fun j hij ↦ by
    have hj_le := hA.isHermitian.eigenvalues₀_antitone hij
    exact le_antisymm (hj_le.trans hnonpos) (hA.eigenvalues₀_nonneg j)
  have hrank : A.rank ≤ (i : ℕ) := (hA.rank_le_iff_eigenvalues₀_eq_zero (i : ℕ)).mpr hzero
  omega

private lemma symm_pow_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (v : ι → ℝ) {μ : ℝ} (hv : M *ᵥ v = μ • v) (m : ℕ) :
    (M ^ m) *ᵥ v = (μ ^ m) • v := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hv, smul_smul,
        pow_succ', mul_comm]

private lemma isSymm_pow {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.IsSymm) (m : ℕ) : (M ^ m).IsSymm := by
  induction m with
  | zero => simp [Matrix.IsSymm]
  | succ m ih =>
      rw [Matrix.IsSymm]
      calc ((M ^ (m + 1))ᵀ)
          = (M ^ m * M)ᵀ := by rw [pow_succ]
        _ = Mᵀ * (M ^ m)ᵀ := Matrix.transpose_mul _ _
        _ = M * M ^ m := by rw [hM.eq, ih.eq]
        _ = M ^ (m + 1) := (pow_succ' M m).symm

private lemma dotProduct_symm_mulVec_left {ι : Type*} [Fintype ι]
    {M : Matrix ι ι ℝ} (hM : M.IsSymm) (u v : ι → ℝ) :
    u ⬝ᵥ (M *ᵥ v) = (M *ᵥ u) ⬝ᵥ v := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hM.eq]

end OrthonormalBasisMatrixHelpers

/-! ### 2. Multicolumn Rayleigh Quotient -/

section MulticolumnRayleigh

/-- **Ky Fan trace upper bound for orthonormal frames** (`eq:multicol_rayleigh`): if `A` is
real symmetric and `V : Matrix ι (Fin k) ℝ` has orthonormal columns (`Vᵀ * V = 1`), then
`\mathrm{tr}(V^T A V)` is at most the sum of the largest `k` eigenvalues of `A`. -/
theorem rayleighTraceObj_le_topEigenvalueSum {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsSymm) {k : ℕ} {V : Matrix ι (Fin k) ℝ}
    (hV : Vᵀ * V = 1) :
    rayleighTraceObj A V ≤ topEigenvalueSum (Matrix.isHermitian_iff_isSymm.mpr hA) k := by
  let hAH : A.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hA
  let u : Fin k → EuclideanSpace ℝ ι := fun j ↦ WithLp.toLp 2 (fun i ↦ V i j)
  have hu : Orthonormal ℝ u := by
    rw [orthonormal_iff_ite]
    intro j₁ j₂
    have hinner : ⟪u j₁, u j₂⟫_ℝ = (Vᵀ * V) j₂ j₁ := by
      simp only [u, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
        Matrix.mul_apply, Matrix.transpose_apply]
    rw [hinner, hV, Matrix.one_apply]
    simp [eq_comm]
  have hkf :=
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr hAH).sum_re_inner_apply_self_le_sum_eigenvalues
      finrank_euclideanSpace hu
  have hsum :
      ∑ j : Fin k, RCLike.re ⟪A.toEuclideanLin (u j), u j⟫_ℝ = rayleighTraceObj A V := by
    rw [rayleighTraceObj_def]
    simp only [RCLike.re_to_real, Matrix.toLpLin_apply,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Matrix.trace,
      Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, u]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    calc ∑ i : ι, V i j * ∑ l : ι, A i l * V l j
        = ∑ i : ι, ∑ l : ι, V i j * A i l * V l j := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun l _ ↦ by ring
      _ = ∑ l : ι, ∑ i : ι, V i j * A i l * V l j := Finset.sum_comm
      _ = ∑ l : ι, (∑ i : ι, V i j * A i l) * V l j :=
            Finset.sum_congr rfl fun l _ ↦ (Finset.sum_mul _ _ _).symm
  rw [hsum, Fintype.card_fin] at hkf
  exact hkf

/-- **Variational characterization of the top-`k` eigenvalue sum** (`eq:multicol_rayleigh`): for
real symmetric `A` and `k ≤ \mathrm{card}(\iota)`, the maximum of `\mathrm{tr}(V^T A V)` over
`V^T V = I_k` is `topEigenvalueSum`. -/
theorem isGreatest_rayleighTraceObj {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsSymm) {k : ℕ} (hk : k ≤ Fintype.card ι) :
    IsGreatest
      {r : ℝ | ∃ V : Matrix ι (Fin k) ℝ, Vᵀ * V = 1 ∧ rayleighTraceObj A V = r}
      (topEigenvalueSum (Matrix.isHermitian_iff_isSymm.mpr hA) k) := by
  let hAH : A.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hA
  refine ⟨?_, ?_⟩
  · obtain ⟨w, hw_orth, hw_eig⟩ := exists_ordered_orthonormal_eigenbasis hAH
    let V : Matrix ι (Fin k) ℝ := Matrix.of fun r j ↦ w (Fin.castLE hk j) r
    refine ⟨V, ?_, ?_⟩
    · ext j₁ j₂
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply, V]
      simpa [dotProduct] using hw_orth (Fin.castLE hk j₁) (Fin.castLE hk j₂)
    · rw [rayleighTraceObj_def]
      have htr : (Vᵀ * A * V).trace = ∑ j : Fin k, hAH.eigenvalues₀ (Fin.castLE hk j) := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
          Matrix.of_apply, V]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hdot :
            (∑ x : ι, (∑ y : ι, w (Fin.castLE hk j) y * A y x) * w (Fin.castLE hk j) x) =
              w (Fin.castLE hk j) ⬝ᵥ (A *ᵥ w (Fin.castLE hk j)) := by
          simp only [dotProduct, Matrix.mulVec, Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ by ring
        rw [hdot, hw_eig (Fin.castLE hk j), dotProduct_smul, smul_eq_mul,
          hw_orth (Fin.castLE hk j) (Fin.castLE hk j)]
        simp
      rw [htr, topEigenvalueSum_def, sum_filter_lt_eq_sum_castLE hk]
  · rintro r ⟨V, hV, rfl⟩
    exact rayleighTraceObj_le_topEigenvalueSum hA hV

/-- **Unconstrained multicolumn Rayleigh quotient bound** (`eq:multicol_rayleigh_unconstrained`):
for real symmetric `A` and any `V : Matrix ι (Fin k) ℝ` with `IsUnit (V^T V)`,
`\mathrm{tr}((V^T V)^{-1} V^T A V)` is bounded above by `topEigenvalueSum`. -/
theorem rayleighTraceObj_unconstrained_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsSymm) {k : ℕ} {V : Matrix ι (Fin k) ℝ}
    (hV : IsUnit (Vᵀ * V)) :
    ((Vᵀ * V)⁻¹ * (Vᵀ * A * V)).trace ≤
      topEigenvalueSum (Matrix.isHermitian_iff_isSymm.mpr hA) k := by
  classical
  open scoped MatrixOrder in
  let S : Matrix (Fin k) (Fin k) ℝ := Vᵀ * V
  have hS_psd : S.PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self V
  have hSinv_psd : S⁻¹.PosSemidef := hS_psd.inv
  let R : Matrix (Fin k) (Fin k) ℝ := CFC.sqrt S⁻¹
  have hR_herm : R.IsHermitian := (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg S⁻¹)).isHermitian
  have hR_sq : R * R = S⁻¹ := CFC.sqrt_mul_sqrt_self S⁻¹ hSinv_psd.nonneg
  have hS_det : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hV
  have hS_mul_inv : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S hS_det
  have hS_inv_mul : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S hS_det
  have hR_comm : S * R = R * S := by
    have h1 : R * (R * S) = 1 := by rw [← Matrix.mul_assoc, hR_sq, hS_inv_mul]
    have h2 : (S * R) * R = 1 := by rw [Matrix.mul_assoc, hR_sq, hS_mul_inv]
    calc S * R = (S * R) * 1 := (Matrix.mul_one _).symm
      _ = (S * R) * (R * (R * S)) := by rw [h1]
      _ = ((S * R) * R) * (R * S) := by simp only [Matrix.mul_assoc]
      _ = 1 * (R * S) := by rw [h2]
      _ = R * S := Matrix.one_mul _
  let U : Matrix ι (Fin k) ℝ := V * R
  have hU : Uᵀ * U = 1 := by
    calc (V * R)ᵀ * (V * R)
        = Rᵀ * (Vᵀ * V) * R := by simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = R * S * R := by rw [Matrix.isHermitian_iff_isSymm.mp hR_herm]
      _ = (S * R) * R := by rw [← hR_comm]
      _ = S * (R * R) := Matrix.mul_assoc _ _ _
      _ = S * S⁻¹ := by rw [hR_sq]
      _ = 1 := hS_mul_inv
  have htr : rayleighTraceObj A U = (S⁻¹ * (Vᵀ * A * V)).trace := by
    rw [rayleighTraceObj_def]
    calc ((V * R)ᵀ * A * (V * R)).trace
        = (R * (Vᵀ * A * V) * R).trace := by
            rw [Matrix.transpose_mul, Matrix.isHermitian_iff_isSymm.mp hR_herm]
            simp only [Matrix.mul_assoc]
      _ = ((R * R) * (Vᵀ * A * V)).trace := by
            rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc]
      _ = (S⁻¹ * (Vᵀ * A * V)).trace := by rw [hR_sq]
  simpa [htr] using rayleighTraceObj_le_topEigenvalueSum hA hU

/-- **Variational characterization of the top-`k` eigenvalue sum via the unconstrained
multicolumn Rayleigh quotient** (`eq:multicol_rayleigh_unconstrained`): for real symmetric `A` and
`k ≤ \mathrm{card}(\iota)`, the maximum of `\mathrm{tr}((V^T V)^{-1} V^T A V)` over
`V : Matrix ι (Fin k) ℝ` with `IsUnit (V^T V)` is `topEigenvalueSum`. -/
theorem isGreatest_rayleighTraceObj_unconstrained {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsSymm) {k : ℕ} (hk : k ≤ Fintype.card ι) :
    IsGreatest
      {r : ℝ | ∃ V : Matrix ι (Fin k) ℝ,
        IsUnit (Vᵀ * V) ∧ ((Vᵀ * V)⁻¹ * (Vᵀ * A * V)).trace = r}
      (topEigenvalueSum (Matrix.isHermitian_iff_isSymm.mpr hA) k) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨V, hV_orth, hV_val⟩ := (isGreatest_rayleighTraceObj hA hk).1
    refine ⟨V, ?_, ?_⟩
    · rw [hV_orth]
      exact isUnit_one
    · rw [hV_orth, inv_one, Matrix.one_mul, ← rayleighTraceObj_def, hV_val]
  · rintro r ⟨V, hV, rfl⟩
    exact rayleighTraceObj_unconstrained_le hA hV

end MulticolumnRayleigh

/-! ### 3. Universal Consistency of OMM-$p$ Minimum Value -/

section OmmMinimum

private lemma sum_vecMulVec_mulVec {ι : Type*} [Fintype ι]
    (w : Fin (Fintype.card ι) → (ι → ℝ))
    (hw_orth : ∀ i j, w i ⬝ᵥ w j = if i = j then 1 else 0)
    (k : ℕ) (l : Fin (Fintype.card ι)) :
    (∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card ι) ↦ (i : ℕ) < k),
        Matrix.vecMulVec (w i) (w i)) *ᵥ w l =
      if (l : ℕ) < k then w l else 0 := by
  rw [Matrix.sum_mulVec]
  have hterm (i : Fin (Fintype.card ι)) :
      Matrix.vecMulVec (w i) (w i) *ᵥ w l = if i = l then w i else 0 := by
    rw [Matrix.vecMulVec_mulVec, hw_orth i l]
    split_ifs <;> simp
  simp_rw [hterm]
  by_cases hl : (l : ℕ) < k
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hl h), Finset.sum_eq_single l]
    · simp
    · intro i _ hil; simp [hil]
    · intro hmem; exfalso; exact hmem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl⟩)
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hl)]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hil : i ≠ l := fun h ↦ hl (h ▸ (Finset.mem_filter.mp hi).2)
    simp [hil]

private lemma kyFan_weight_eq_zero_of_lt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) {k : ℕ} (hk0 : 0 < k) (hk_card : k ≤ Fintype.card ι)
    (s : Fin (Fintype.card ι) → ℝ) (hs0 : ∀ j, 0 ≤ s j) (hs1 : ∀ j, s j ≤ 1)
    (hsum : ∑ j : Fin (Fintype.card ι), s j = (k : ℝ))
    (hlam : ∑ j : Fin (Fintype.card ι), hA.eigenvalues₀ j * s j = topEigenvalueSum hA k) :
    ∀ j : Fin (Fintype.card ι),
      hA.eigenvalues₀ j <
        hA.eigenvalues₀ ⟨k - 1, lt_of_lt_of_le (Nat.sub_lt hk0 zero_lt_one) hk_card⟩ →
      s j = 0 := by
  intro j hlt
  let idxStar : Fin (Fintype.card ι) :=
    ⟨k - 1, lt_of_lt_of_le (Nat.sub_lt hk0 zero_lt_one) hk_card⟩
  let lam := hA.eigenvalues₀
  let lamStar := lam idxStar
  let f : Fin (Fintype.card ι) → ℝ := fun x ↦
    (lam x - lamStar) * (if (x : ℕ) < k then 1 - s x else -s x)
  have hf_nonneg : ∀ x, 0 ≤ f x := fun x ↦ by
    dsimp [f]
    split_ifs with hx
    · exact mul_nonneg (sub_nonneg.mpr (hA.eigenvalues₀_antitone
        (Fin.mk_le_mk.mpr (by omega)))) (sub_nonneg.mpr (hs1 x))
    · have hle : lam x ≤ lamStar := hA.eigenvalues₀_antitone (Fin.mk_le_mk.mpr (by omega))
      nlinarith [hs0 x]
  have hf_sum : ∑ x : Fin (Fintype.card ι), f x = 0 := by
    have hid : ∀ x : Fin (Fintype.card ι),
        f x = (if (x : ℕ) < k then lam x - lamStar else 0) -
          (lam x * s x - lamStar * s x) := fun x ↦ by
      dsimp [f]
      split_ifs <;> ring
    simp_rw [hid, Finset.sum_sub_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      ← Finset.mul_sum]
    have htop :
        ∑ x ∈ Finset.univ.filter (fun x : Fin (Fintype.card ι) ↦ (x : ℕ) < k),
            (lam x - lamStar) =
          topEigenvalueSum hA k - (k : ℝ) * lamStar := by
      rw [Finset.sum_sub_distrib, topEigenvalueSum_def, Finset.sum_const, nsmul_eq_mul,
        filter_lt_card_eq_min, Nat.min_eq_left hk_card]
    rw [htop, hlam, hsum]
    ring
  have hf_zero : f j = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦ hf_nonneg x).mp hf_sum j (Finset.mem_univ j)
  have hj_ge : ¬ (j : ℕ) < k := fun hj_lt ↦ by
    have hge : lamStar ≤ lam j := hA.eigenvalues₀_antitone (Fin.mk_le_mk.mpr (by omega))
    exact not_lt.mpr hge hlt
  have hfj : (lam j - lamStar) * (-s j) = 0 := by simpa [f, hj_ge] using hf_zero
  nlinarith

private lemma ommObj_eq_sum_eigenbasis_sub {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} {k p : ℕ} (V : Matrix ι (Fin k) ℝ)
    (u : Fin (Fintype.card ι) → (ι → ℝ))
    (hu_orth : ∀ i j, u i ⬝ᵥ u j = if i = j then 1 else 0)
    (hu_eig : ∀ i, (V * Vᵀ) *ᵥ u i =
      (Matrix.posSemidef_self_mul_conjTranspose V).isHermitian.eigenvalues₀ i • u i) :
    ommObj p A V =
      (∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card ι) ↦ (i : ℕ) < k),
        (1 - (Matrix.posSemidef_self_mul_conjTranspose V).isHermitian.eigenvalues₀ i) ^ (2 * p) *
          (u i ⬝ᵥ (A *ᵥ u i))) -
      ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card ι) ↦ (i : ℕ) < k),
        u i ⬝ᵥ (A *ᵥ u i) := by
  let G : Matrix ι ι ℝ := V * Vᵀ
  let μ := (Matrix.posSemidef_self_mul_conjTranspose V).isHermitian.eigenvalues₀
  have hG_psd : G.PosSemidef := Matrix.posSemidef_self_mul_conjTranspose V
  have hGrank : G.rank ≤ k :=
    (Matrix.rank_mul_le_left V Vᵀ).trans (V.rank_le_card_width.trans_eq (Fintype.card_fin k))
  have hM_symm : ((1 - G) ^ (2 * p)).IsSymm :=
    isSymm_pow ((Matrix.isSymm_one).sub (Matrix.isHermitian_iff_isSymm.mp hG_psd.isHermitian))
      (2 * p)
  have htr_M : ((1 - G) ^ (2 * p) * A).trace =
      ∑ i : Fin (Fintype.card ι), (1 - μ i) ^ (2 * p) * (u i ⬝ᵥ (A *ᵥ u i)) := by
    rw [trace_eq_sum_dotProduct_basis u hu_orth]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Matrix.mulVec_mulVec, dotProduct_symm_mulVec_left hM_symm]
    have heig1 : (1 - G) *ᵥ u i = (1 - μ i) • u i := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, hu_eig i, sub_smul, one_smul]
    rw [symm_pow_mulVec (1 - G) (u i) heig1 (2 * p), smul_dotProduct, smul_eq_mul]
  have htr_A : A.trace = ∑ i : Fin (Fintype.card ι), u i ⬝ᵥ (A *ᵥ u i) :=
    trace_eq_sum_dotProduct_basis u hu_orth A
  rw [ommObj_def, htr_M, htr_A]
  have hsplit (f : Fin (Fintype.card ι) → ℝ) :
      ∑ i : Fin (Fintype.card ι), f i =
        (∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card ι) ↦ (i : ℕ) < k), f i) +
        ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card ι) ↦ ¬ (i : ℕ) < k), f i := by
    symm
    exact Finset.sum_filter_add_sum_filter_not _ _ _
  rw [hsplit (fun i ↦ (1 - μ i) ^ (2 * p) * (u i ⬝ᵥ (A *ᵥ u i))), hsplit]
  have htail :
      ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card ι) ↦ ¬ (i : ℕ) < k),
        (1 - μ i) ^ (2 * p) * (u i ⬝ᵥ (A *ᵥ u i)) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card ι) ↦ ¬ (i : ℕ) < k),
        u i ⬝ᵥ (A *ᵥ u i) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hge : k ≤ (i : ℕ) := not_lt.mp (Finset.mem_filter.mp hi).2
    have hμ0 : μ i = 0 := hG_psd.eigenvalues₀_eq_zero_of_rank_le hGrank i hge
    simp [hμ0]
  rw [htail]
  ring

private lemma sum_filter_dotProduct_le_topEigenvalueSum {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (k : ℕ)
    (u : Fin (Fintype.card ι) → (ι → ℝ))
    (hu_orth : ∀ i j, u i ⬝ᵥ u j = if i = j then 1 else 0) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card ι) ↦ (i : ℕ) < k),
        u i ⬝ᵥ (A *ᵥ u i) ≤
      topEigenvalueSum hA k := by
  let S := {i : Fin (Fintype.card ι) // (i : ℕ) < k}
  let v : S → EuclideanSpace ℝ ι := fun i ↦ WithLp.toLp 2 (u i.1)
  have hv : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    intro i j
    have hinner : ⟪v i, v j⟫_ℝ = u i.1 ⬝ᵥ u j.1 := by
      simp [v, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    rw [hinner, hu_orth i.1 j.1]
    by_cases hij : i = j
    · subst hij; simp
    · have hne : i.1 ≠ j.1 := fun h ↦ hij (Subtype.ext h)
      simp [hij, hne]
  have hkf :=
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA).sum_re_inner_apply_self_le_sum_eigenvalues
      finrank_euclideanSpace hv
  have hlhs :
      ∑ i : S, RCLike.re ⟪A.toEuclideanLin (v i), v i⟫_ℝ =
        ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card ι) ↦ (i : ℕ) < k),
          u i ⬝ᵥ (A *ᵥ u i) := by
    refine (Finset.sum_bij (fun (i : S) _ ↦ i.1)
      (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun i hi ↦ ⟨⟨i, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, rfl⟩)
      fun i _ ↦ ?_)
    simp [v, Matrix.toLpLin_apply, EuclideanSpace.inner_eq_star_dotProduct]
  have hcard : Fintype.card S = min k (Fintype.card ι) := by
    rw [Fintype.card_subtype]
    exact filter_lt_card_eq_min (Fintype.card ι) k
  have hrhs :
      (∑ j ∈ Finset.univ.filter (fun j : Fin (Fintype.card ι) ↦ (j : ℕ) < Fintype.card S),
          (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA).eigenvalues
            finrank_euclideanSpace j) =
        topEigenvalueSum hA k := by
    rw [topEigenvalueSum_def, hcard]
    congr 1
    ext j
    simp [lt_min_iff]
  rw [hlhs, hrhs] at hkf
  exact hkf

/-- **Lower bound for the matrix OMM-$p$ objective**: for every positive semidefinite `A`, `1 ≤ p`,
and `V : Matrix ι (Fin k) ℝ`, `-topEigenvalueSum hA.isHermitian (min k A.rank) ≤ ommObj p A V`. -/
theorem topEigenvalueSum_min_le_ommObj {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosSemidef) {k p : ℕ} (_hp : 1 ≤ p)
    (V : Matrix ι (Fin k) ℝ) :
    -topEigenvalueSum hA.isHermitian (min k A.rank) ≤ ommObj p A V := by
  have hG_psd := Matrix.posSemidef_self_mul_conjTranspose V
  obtain ⟨u, hu_orth, hu_eig⟩ := exists_ordered_orthonormal_eigenbasis hG_psd.isHermitian
  have heq := ommObj_eq_sum_eigenbasis_sub (p := p) (A := A) V u hu_orth hu_eig
  have hSG_nonneg :
      0 ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card ι) ↦ (i : ℕ) < k),
        (1 - (Matrix.posSemidef_self_mul_conjTranspose V).isHermitian.eigenvalues₀ i) ^ (2 * p) *
          (u i ⬝ᵥ (A *ᵥ u i)) := by
    refine Finset.sum_nonneg fun i _ ↦ mul_nonneg ?_ (hA.dotProduct_mulVec_nonneg (u i))
    rw [mul_comm, pow_mul]
    exact sq_nonneg _
  have hRG_le :
      ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card ι) ↦ (i : ℕ) < k),
          u i ⬝ᵥ (A *ᵥ u i) ≤
        topEigenvalueSum hA.isHermitian k :=
    sum_filter_dotProduct_le_topEigenvalueSum hA.isHermitian k u hu_orth
  rw [topEigenvalueSum_min_rank hA k, heq]
  linarith

/-- **Tail-eigenvalue lower bound for the matrix OMM-$p$ objective**: for every positive
semidefinite `A`, `1 ≤ p`, and `V : Matrix ι (Fin k) ℝ`, subtracting `A.trace` from the tail
eigenvalue sum `\sum_{i \ge k} \lambda_i` lower-bounds `ommObj p A V` (equivalently,
`\mathrm{tr}((I_d - V V^T)^{2p} A) \ge \sum_{i \ge k} \lambda_i`). -/
theorem ommObj_sub_tail_ge {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosSemidef) {k p : ℕ} (hp : 1 ≤ p)
    (V : Matrix ι (Fin k) ℝ) :
    (∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card ι) ↦ k ≤ (i : ℕ)),
        hA.isHermitian.eigenvalues₀ i) - A.trace ≤ ommObj p A V := by
  have hsplit :
      A.trace = topEigenvalueSum hA.isHermitian k +
        ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card ι) ↦ k ≤ (i : ℕ)),
          hA.isHermitian.eigenvalues₀ i := by
    rw [← sum_eigenvalues₀_eq_trace hA.isHermitian, topEigenvalueSum_def,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun i : Fin (Fintype.card ι) ↦ (i : ℕ) < k)]
    congr 1
    refine Finset.sum_congr (by ext i; simp [not_lt]) fun _ _ ↦ rfl
  have hlow := topEigenvalueSum_min_le_ommObj hA hp V
  rw [topEigenvalueSum_min_rank hA k] at hlow
  linarith

/-- **Universal consistency of the OMM-$p$ minimum value**: for every positive semidefinite `A`,
`k : ℕ`, and `1 ≤ p`, the global minimum of `ommObj p A` over `Matrix ι (Fin k) ℝ` is
`-topEigenvalueSum hA.isHermitian (min k A.rank)`. -/
theorem isLeast_ommObj {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosSemidef) (k : ℕ) {p : ℕ} (hp : 1 ≤ p) :
    IsLeast (Set.range (ommObj p A : Matrix ι (Fin k) ℝ → ℝ))
      (-topEigenvalueSum hA.isHermitian (min k A.rank)) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨w, hw_orth, hw_eig⟩ := exists_ordered_orthonormal_eigenbasis hA.isHermitian
    let V : Matrix ι (Fin k) ℝ := Matrix.of fun r j ↦
      if hj : (j : ℕ) < Fintype.card ι then w ⟨j, hj⟩ r else 0
    refine ⟨V, ?_⟩
    let G := V * Vᵀ
    have hG_eq : G =
        ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card ι) ↦ (i : ℕ) < k),
          Matrix.vecMulVec (w i) (w i) := by
      ext r s
      simp only [G, Matrix.mul_apply, Matrix.transpose_apply, Matrix.sum_apply,
        Matrix.vecMulVec_apply]
      have hV_mul (j : Fin k) :
          V r j * V s j =
            if hj : (j : ℕ) < Fintype.card ι then w ⟨j, hj⟩ r * w ⟨j, hj⟩ s else 0 := by
        dsimp only [V, Matrix.of_apply]; split_ifs <;> simp
      simp_rw [hV_mul]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun j : Fin k ↦ (j : ℕ) < Fintype.card ι)]
      have hzero :
          ∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ ¬ (j : ℕ) < Fintype.card ι),
            (if hj : (j : ℕ) < Fintype.card ι then w ⟨j, hj⟩ r * w ⟨j, hj⟩ s else 0) = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by simp [(Finset.mem_filter.mp hj).2]
      rw [hzero, add_zero]
      exact Finset.sum_bij (fun j hj ↦ ⟨j.1, (Finset.mem_filter.mp hj).2⟩)
        (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩)
        (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
        (fun i hi ↦ ⟨⟨i.1, (Finset.mem_filter.mp hi).2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩, Fin.ext rfl⟩)
        fun j hj ↦ by simp [(Finset.mem_filter.mp hj).2]
    have hG_mulVec (l : Fin (Fintype.card ι)) :
        G *ᵥ w l = if (l : ℕ) < k then w l else 0 :=
      hG_eq ▸ sum_vecMulVec_mulVec w hw_orth k l
    have h1G_pow (l : Fin (Fintype.card ι)) :
        ((1 - G) ^ (2 * p)) *ᵥ w l = if (l : ℕ) < k then 0 else w l := by
      have h1G : (1 - G) *ᵥ w l = (if (l : ℕ) < k then (0 : ℝ) else 1) • w l := by
        rw [Matrix.sub_mulVec, Matrix.one_mulVec, hG_mulVec l]; split_ifs <;> simp
      rw [symm_pow_mulVec (1 - G) (w l) h1G (2 * p)]
      have h2p : 2 * p ≠ 0 := by omega
      split_ifs <;> simp [h2p]
    have hM_symm : ((1 - G) ^ (2 * p)).IsSymm :=
      isSymm_pow ((Matrix.isSymm_one).sub
        (Matrix.isHermitian_iff_isSymm.mp (Matrix.posSemidef_self_mul_conjTranspose V).isHermitian))
        (2 * p)
    have htr_M : ((1 - G) ^ (2 * p) * A).trace =
        ∑ l ∈ Finset.univ.filter (fun l : Fin (Fintype.card ι) ↦ ¬ (l : ℕ) < k),
          hA.isHermitian.eigenvalues₀ l := by
      rw [trace_eq_sum_dotProduct_basis w hw_orth]
      calc ∑ l : Fin (Fintype.card ι), w l ⬝ᵥ (((1 - G) ^ (2 * p) * A) *ᵥ w l)
          = ∑ l : Fin (Fintype.card ι), (((1 - G) ^ (2 * p)) *ᵥ w l) ⬝ᵥ (A *ᵥ w l) :=
              Finset.sum_congr rfl fun l _ ↦ by
                rw [← Matrix.mulVec_mulVec, dotProduct_symm_mulVec_left hM_symm]
        _ = ∑ l : Fin (Fintype.card ι),
              if (l : ℕ) < k then 0 else hA.isHermitian.eigenvalues₀ l :=
              Finset.sum_congr rfl fun l _ ↦ by
                rw [h1G_pow l, hw_eig l]; split_ifs <;> simp [dotProduct_smul, hw_orth l l]
        _ = ∑ l ∈ Finset.univ.filter (fun l : Fin (Fintype.card ι) ↦ ¬ (l : ℕ) < k),
              hA.isHermitian.eigenvalues₀ l := by
              rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
                (fun l : Fin (Fintype.card ι) ↦ (l : ℕ) < k)]
              rw [Finset.sum_eq_zero (fun l hl ↦ by simp [(Finset.mem_filter.mp hl).2]), zero_add]
              exact Finset.sum_congr rfl fun l hl ↦ by simp [(Finset.mem_filter.mp hl).2]
    rw [ommObj_def]
    change ((1 - G) ^ (2 * p) * A).trace - A.trace = _
    rw [htr_M, ← sum_eigenvalues₀_eq_trace hA.isHermitian,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun l : Fin (Fintype.card ι) ↦ (l : ℕ) < k),
      topEigenvalueSum_min_rank hA k, topEigenvalueSum_def]
    ring
  · rintro r ⟨V, rfl⟩
    exact topEigenvalueSum_min_le_ommObj hA hp V

end OmmMinimum

/-! ### 4. Counterexamples and Sharp Repairs for Minimizer Subspaces -/

section CounterexamplesAndRepairs

/-- Counterexample showing that the literal prefix-projection identity fails when `A.rank < k`:
for `d = k = 2`, `A = \mathrm{diag}(1, 0)` has rank `1`, and `V^\star` with first column zero and
second column `e_1` achieves the global minimum `-1` of `ommObj p A`, yet
`V_{1:1}^\star (V_{1:1}^\star)^T = 0 ≠ w_0 w_0^T` for every ordered orthonormal eigenbasis `w`.
-/
theorem thm_main_second_claim_counterexample_rank_lt {p : ℕ} (hp : 1 ≤ p) :
    (Matrix.diagonal (![1, 0] : Fin 2 → ℝ)).PosSemidef ∧
      (Matrix.diagonal (![1, 0] : Fin 2 → ℝ)).rank = 1 ∧
      ∃ Vstar : Matrix (Fin 2) (Fin 2) ℝ,
        IsLeast (Set.range (ommObj p (Matrix.diagonal (![1, 0] : Fin 2 → ℝ)) :
            Matrix (Fin 2) (Fin 2) ℝ → ℝ))
          (ommObj p (Matrix.diagonal (![1, 0] : Fin 2 → ℝ)) Vstar) ∧
        ommObj p (Matrix.diagonal (![1, 0] : Fin 2 → ℝ)) Vstar = -1 ∧
        Vstar.prefixCols (by decide : 1 ≤ 2) * (Vstar.prefixCols (by decide : 1 ≤ 2))ᵀ ≠
          Matrix.diagonal (![1, 0] : Fin 2 → ℝ) ∧
        ∀ (hA : (Matrix.diagonal (![1, 0] : Fin 2 → ℝ)).PosSemidef)
          (w : Fin 2 → (Fin 2 → ℝ)),
          (∀ i j, w i ⬝ᵥ w j = if i = j then 1 else 0) →
          (∀ i, Matrix.diagonal (![1, 0] : Fin 2 → ℝ) *ᵥ w i =
            hA.isHermitian.eigenvalues₀ i • w i) →
          Vstar.prefixCols (by decide : 1 ≤ 2) * (Vstar.prefixCols (by decide : 1 ≤ 2))ᵀ ≠
            Matrix.vecMulVec (w 0) (w 0) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal (![1, 0] : Fin 2 → ℝ)
  have hA_psd : A.PosSemidef :=
    Matrix.posSemidef_diagonal_iff.mpr (Fin.forall_fin_two.mpr ⟨by norm_num, by norm_num⟩)
  have hA_rank : A.rank = 1 := by
    rw [Matrix.rank_diagonal, Fintype.card_subtype]
    have hf : Finset.univ.filter (fun i : Fin 2 ↦ (![1, 0] : Fin 2 → ℝ) i ≠ 0) = {0} := by
      ext i; fin_cases i <;> simp
    rw [hf, Finset.card_singleton]
  let Vstar : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![0, 0]]
  have hVV : Vstar * Vstarᵀ = Matrix.diagonal (![1, 0] : Fin 2 → ℝ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Vstar, Matrix.mul_apply, Fin.sum_univ_two]
  have h1VV_pow : (1 - Vstar * Vstarᵀ) ^ (2 * p) = Matrix.diagonal (![0, 1] : Fin 2 → ℝ) := by
    have hbase : (1 : Matrix (Fin 2) (Fin 2) ℝ) - Vstar * Vstarᵀ =
        Matrix.diagonal (![0, 1] : Fin 2 → ℝ) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [hVV]
    rw [hbase, Matrix.diagonal_pow]
    have h2p : 2 * p ≠ 0 := by omega
    congr 1; ext i; fin_cases i <;> simp [h2p]
  have hval : ommObj p A Vstar = -1 := by
    rw [ommObj_def, h1VV_pow]
    have hmul : Matrix.diagonal (![0, 1] : Fin 2 → ℝ) * A = 0 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply, Fin.sum_univ_two]
    have htr : A.trace = 1 := by simp [A, Matrix.trace, Fin.sum_univ_two]
    rw [hmul, Matrix.trace_zero, htr]; ring
  have hmin_eq : -topEigenvalueSum hA_psd.isHermitian (min 2 A.rank) = -1 := by
    have htr : A.trace = 1 := by simp [A, Matrix.trace, Fin.sum_univ_two]
    rw [topEigenvalueSum_min_rank hA_psd 2,
      topEigenvalueSum_eq_trace_of_rank_le hA_psd (by rw [hA_rank]; decide), htr]
  have hleast : IsLeast (Set.range (ommObj p A : Matrix (Fin 2) (Fin 2) ℝ → ℝ))
      (ommObj p A Vstar) := by
    rw [hval, ← hmin_eq]; exact isLeast_ommObj hA_psd 2 hp
  have hpref0 :
      Vstar.prefixCols (by decide : 1 ≤ 2) * (Vstar.prefixCols (by decide : 1 ≤ 2))ᵀ = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Vstar, Matrix.mul_apply]
  refine ⟨hA_psd, hA_rank, Vstar, hleast, hval, ?_, ?_⟩
  · rw [hpref0]
    intro h
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h
    norm_num at h00
  · intro hA w hw_orth hw_eig
    have he1 : hA.isHermitian.eigenvalues₀ 1 = 0 :=
      hA.eigenvalues₀_eq_zero_of_rank_le hA_rank.le 1 le_rfl
    have hsum :
        hA.isHermitian.eigenvalues₀ 0 + hA.isHermitian.eigenvalues₀ 1 = A.trace :=
      (Fin.sum_univ_two _).symm.trans (sum_eigenvalues₀_eq_trace hA.isHermitian)
    have htr : A.trace = 1 := by simp [A, Matrix.trace, Fin.sum_univ_two]
    have he0 : hA.isHermitian.eigenvalues₀ 0 = 1 := by linarith
    have hw0_eig := hw_eig 0
    change Matrix.diagonal (![1, 0] : Fin 2 → ℝ) *ᵥ w 0 =
      hA.isHermitian.eigenvalues₀ 0 • w 0 at hw0_eig
    rw [he0, one_smul] at hw0_eig
    have hw01 : w 0 1 = 0 := by
      have h1 := congrFun hw0_eig 1
      simpa [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h1.symm
    have hw00_sq : w 0 0 * w 0 0 = 1 := by
      have hd := hw_orth 0 0
      simpa [dotProduct, Fin.sum_univ_two, hw01] using hd
    rw [hpref0]
    intro h
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h
    simp [Matrix.vecMulVec_apply, hw00_sq] at h00

/-- Counterexample showing that degenerate eigenvalues violate the literal uniqueness claim:
for `d = 2`, `k = 1`, and `A = I_2`, the standard basis `W = I_2` is an ordered orthonormal
eigenbasis with `w_0 w_0^T = \mathrm{diag}(1, 0)`, while `V^\star = [0, 1]^T` also minimizes
`ommObj p A` with `V^\star (V^\star)^T = \mathrm{diag}(0, 1) ≠ \mathrm{diag}(1, 0)`. -/
theorem thm_main_second_claim_counterexample_degenerate {p : ℕ} (hp : 1 ≤ p) :
    (1 : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef ∧
      (1 : Matrix (Fin 2) (Fin 2) ℝ).rank = 2 ∧
      IsLeast (Set.range (ommObj p (1 : Matrix (Fin 2) (Fin 2) ℝ) :
          Matrix (Fin 2) (Fin 1) ℝ → ℝ))
        (ommObj p (1 : Matrix (Fin 2) (Fin 2) ℝ) (Matrix.of ![![0], ![1]])) ∧
      ommObj p (1 : Matrix (Fin 2) (Fin 2) ℝ) (Matrix.of ![![0], ![1]]) = -1 ∧
      (Matrix.of ![![0], ![1]] : Matrix (Fin 2) (Fin 1) ℝ) *
          (Matrix.of ![![0], ![1]] : Matrix (Fin 2) (Fin 1) ℝ)ᵀ ≠
        Matrix.diagonal (![1, 0] : Fin 2 → ℝ) ∧
      ∃ w : Fin 2 → (Fin 2 → ℝ),
        (∀ i j, w i ⬝ᵥ w j = if i = j then 1 else 0) ∧
        (∀ i, (1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ w i =
          (Matrix.PosSemidef.one (n := Fin 2) (R := ℝ)).isHermitian.eigenvalues₀ i • w i) ∧
        Matrix.vecMulVec (w 0) (w 0) = Matrix.diagonal (![1, 0] : Fin 2 → ℝ) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := 1
  have hA_psd : A.PosSemidef := Matrix.PosSemidef.one
  have hA_rank : A.rank = 2 := by rw [Matrix.rank_one, Fintype.card_fin]
  let Vstar : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![0], ![1]]
  have hVV : Vstar * Vstarᵀ = Matrix.diagonal (![0, 1] : Fin 2 → ℝ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Vstar, Matrix.mul_apply]
  have h1VV_pow : (1 - Vstar * Vstarᵀ) ^ (2 * p) = Matrix.diagonal (![1, 0] : Fin 2 → ℝ) := by
    have hbase : (1 : Matrix (Fin 2) (Fin 2) ℝ) - Vstar * Vstarᵀ =
        Matrix.diagonal (![1, 0] : Fin 2 → ℝ) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [hVV]
    rw [hbase, Matrix.diagonal_pow]
    have h2p : 2 * p ≠ 0 := by omega
    congr 1; ext i; fin_cases i <;> simp [h2p]
  have hval : ommObj p A Vstar = -1 := by
    rw [ommObj_def, h1VV_pow, Matrix.mul_one]
    have htr : A.trace = 2 := by simp [A, Matrix.trace]
    have htrd : (Matrix.diagonal (![1, 0] : Fin 2 → ℝ)).trace = 1 := by
      simp [Matrix.trace, Fin.sum_univ_two]
    rw [htrd, htr]; ring
  have heig1 : ∀ i : Fin 2, hA_psd.isHermitian.eigenvalues₀ i = 1 := by
    obtain ⟨u, hu_orth, hu_eig⟩ := exists_ordered_orthonormal_eigenbasis hA_psd.isHermitian
    intro i
    have hdot := hu_eig i
    rw [Matrix.one_mulVec] at hdot
    have hne : u i ≠ 0 := fun h ↦ by
      have hd : u i ⬝ᵥ u i = (1 : ℝ) := by
        have h' := hu_orth (Fin.cast (Fintype.card_fin 2).symm i)
          (Fin.cast (Fintype.card_fin 2).symm i)
        rw [ite_eq_left_iff.mpr fun hne ↦ absurd rfl hne] at h'
        exact h'
      rw [h, zero_dotProduct] at hd
      exact one_ne_zero hd.symm
    have heq : (1 : ℝ) • u i = hA_psd.isHermitian.eigenvalues₀ i • u i := by simpa using hdot
    exact (smul_left_injective ℝ hne heq).symm
  have hmin_eq : -topEigenvalueSum hA_psd.isHermitian (min 1 A.rank) = -1 := by
    rw [topEigenvalueSum_min_rank hA_psd 1, topEigenvalueSum_def]
    have hfilt :
        Finset.univ.filter (fun i : Fin (Fintype.card (Fin 2)) ↦ (i : ℕ) < 1) = {0} := by
      ext i; fin_cases i <;> simp
    rw [hfilt, Finset.sum_singleton]
    exact neg_inj.mpr (heig1 0)
  have hleast : IsLeast (Set.range (ommObj p A : Matrix (Fin 2) (Fin 1) ℝ → ℝ))
      (ommObj p A Vstar) := by
    rw [hval, ← hmin_eq]; exact isLeast_ommObj hA_psd 1 hp
  refine ⟨hA_psd, hA_rank, hleast, hval, ?_, ?_⟩
  · rw [hVV]
    intro h
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h
    norm_num at h00
  · refine ⟨fun i ↦ if i = 0 then ![1, 0] else ![0, 1], ?_, ?_, ?_⟩
    · intro i j
      fin_cases i <;> fin_cases j <;> simp [dotProduct, Fin.sum_univ_two]
    · intro i
      rw [Matrix.one_mulVec, heig1 i, one_smul]
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.vecMulVec_apply]

/-- **Sharp projection characterization of OMM-$p$ minimizers for `k ≤ A.rank`**: when `A` is
positive semidefinite, `1 ≤ p`, and `k ≤ A.rank`, `V^\star` achieves the global minimum
`-topEigenvalueSum hA.isHermitian k` iff `V^\star (V^\star)^T` is an orthogonal projection of
rank `k` satisfying `\mathrm{tr}((V^\star (V^\star)^T) A) = topEigenvalueSum hA.isHermitian k`. -/
theorem ommObj_eq_min_iff_proj_of_le_rank {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosSemidef) {k p : ℕ} (hp : 1 ≤ p) (hk : k ≤ A.rank)
    (Vstar : Matrix ι (Fin k) ℝ) :
    ommObj p A Vstar = -topEigenvalueSum hA.isHermitian k ↔
      (Vstar * Vstarᵀ) * (Vstar * Vstarᵀ) = Vstar * Vstarᵀ ∧
        (Vstar * Vstarᵀ).trace = (k : ℝ) ∧
        ((Vstar * Vstarᵀ) * A).trace = topEigenvalueSum hA.isHermitian k := by
  let G : Matrix ι ι ℝ := Vstar * Vstarᵀ
  constructor
  · intro hmin
    have hG_psd : G.PosSemidef := Matrix.posSemidef_self_mul_conjTranspose Vstar
    have hGrank : G.rank ≤ k :=
      (Matrix.rank_mul_le_left Vstar Vstarᵀ).trans
        (Vstar.rank_le_card_width.trans_eq (Fintype.card_fin k))
    obtain ⟨u, hu_orth, hu_eig⟩ := exists_ordered_orthonormal_eigenbasis hG_psd.isHermitian
    let μ := hG_psd.isHermitian.eigenvalues₀
    have heq :
        ommObj p A Vstar =
          (∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card ι) ↦ (i : ℕ) < k),
            (1 - μ i) ^ (2 * p) * (u i ⬝ᵥ (A *ᵥ u i))) -
          ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card ι) ↦ (i : ℕ) < k),
            u i ⬝ᵥ (A *ᵥ u i) :=
      ommObj_eq_sum_eigenbasis_sub (p := p) (A := A) Vstar u hu_orth hu_eig
    have hSG_nonneg :
        0 ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card ι) ↦ (i : ℕ) < k),
          (1 - μ i) ^ (2 * p) * (u i ⬝ᵥ (A *ᵥ u i)) := by
      refine Finset.sum_nonneg fun i _ ↦ mul_nonneg ?_ (hA.dotProduct_mulVec_nonneg (u i))
      rw [mul_comm, pow_mul]
      exact sq_nonneg _
    have hRG_le :
        ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card ι) ↦ (i : ℕ) < k),
            u i ⬝ᵥ (A *ᵥ u i) ≤
          topEigenvalueSum hA.isHermitian k :=
      sum_filter_dotProduct_le_topEigenvalueSum hA.isHermitian k u hu_orth
    have hSG_zero :
        ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card ι) ↦ (i : ℕ) < k),
          (1 - μ i) ^ (2 * p) * (u i ⬝ᵥ (A *ᵥ u i)) = 0 := by
      linarith
    have hRG_eq :
        ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card ι) ↦ (i : ℕ) < k),
            u i ⬝ᵥ (A *ᵥ u i) =
          topEigenvalueSum hA.isHermitian k := by
      linarith
    have hk_card : k ≤ Fintype.card ι := hk.trans A.rank_le_card_width
    have hμ_one : ∀ i : Fin (Fintype.card ι), (i : ℕ) < k → μ i = 1 := by
      by_cases hk0 : k = 0
      · intro i hi; omega
      · have hk_pos : 0 < k := Nat.pos_of_ne_zero hk0
        let idxStar : Fin (Fintype.card ι) := ⟨k - 1, by omega⟩
        let lamStar : ℝ := hA.isHermitian.eigenvalues₀ idxStar
        have hlamStar_pos : 0 < lamStar :=
          eigenvalues₀_pos_of_lt_rank hA (by dsimp [idxStar]; omega)
        obtain ⟨w, hw_orth, hw_eig⟩ := exists_ordered_orthonormal_eigenbasis hA.isHermitian
        let lam := hA.isHermitian.eigenvalues₀
        let s : Fin (Fintype.card ι) → ℝ := fun j ↦
          ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card ι) ↦ (i : ℕ) < k),
            (w j ⬝ᵥ u i) ^ 2
        have hs_nonneg : ∀ j, 0 ≤ s j := fun j ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        have hs_le_one : ∀ j, s j ≤ 1 := fun j ↦ by
          have hcomm : ∀ i, (w j ⬝ᵥ u i) ^ 2 = (u i ⬝ᵥ w j) ^ 2 := fun i ↦ by rw [dotProduct_comm]
          calc s j ≤ ∑ i : Fin (Fintype.card ι), (u i ⬝ᵥ w j) ^ 2 := by
                simp_rw [s, hcomm]
                exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                  fun _ _ _ ↦ sq_nonneg _
            _ = w j ⬝ᵥ w j := (dotProduct_self_eq_sum_basis u hu_orth (w j)).symm
            _ = 1 := by rw [hw_orth j j]; simp
        have hs_sum : ∑ j : Fin (Fintype.card ι), s j = (k : ℝ) := by
          calc ∑ j : Fin (Fintype.card ι), s j
              = ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card ι) ↦ (i : ℕ) < k),
                  ∑ j : Fin (Fintype.card ι), (w j ⬝ᵥ u i) ^ 2 := Finset.sum_comm
            _ = ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card ι) ↦ (i : ℕ) < k),
                  (1 : ℝ) := Finset.sum_congr rfl fun i _ ↦ by
                    rw [← dotProduct_self_eq_sum_basis w hw_orth (u i), hu_orth i i]; simp
            _ = (k : ℝ) := by
                rw [Finset.sum_const, nsmul_eq_mul, mul_one, filter_lt_card_eq_min,
                  Nat.min_eq_left hk_card]
        have hRG_s :
            ∑ j : Fin (Fintype.card ι), lam j * s j = topEigenvalueSum hA.isHermitian k := by
          calc ∑ j : Fin (Fintype.card ι), lam j * s j
              = ∑ j : Fin (Fintype.card ι),
                  ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card ι) ↦ (i : ℕ) < k),
                    lam j * (w j ⬝ᵥ u i) ^ 2 :=
                Finset.sum_congr rfl fun j _ ↦ Finset.mul_sum _ _ _
            _ = ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card ι) ↦ (i : ℕ) < k),
                  ∑ j : Fin (Fintype.card ι), lam j * (w j ⬝ᵥ u i) ^ 2 := Finset.sum_comm
            _ = ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card ι) ↦ (i : ℕ) < k),
                  u i ⬝ᵥ (A *ᵥ u i) :=
                Finset.sum_congr rfl fun i _ ↦
                  (dotProduct_mulVec_eq_sum_eigenvalues₀ hA.isHermitian w hw_orth hw_eig
                    (u i)).symm
            _ = topEigenvalueSum hA.isHermitian k := hRG_eq
        have hs_lt_zero := kyFan_weight_eq_zero_of_lt hA.isHermitian hk_pos hk_card s
          hs_nonneg hs_le_one hs_sum hRG_s
        have hcoeff_zero : ∀ i j : Fin (Fintype.card ι), (i : ℕ) < k →
            lam j < lamStar → w j ⬝ᵥ u i = 0 := fun i j hi hlt ↦ by
          have hsj0 : s j = 0 := hs_lt_zero j hlt
          have hterm0 : (w j ⬝ᵥ u i) ^ 2 = 0 :=
            (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦ sq_nonneg (w j ⬝ᵥ u x)).mp hsj0 i
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
          exact sq_eq_zero_iff.mp hterm0
        intro i hi
        have hquad_pos : 0 < u i ⬝ᵥ (A *ᵥ u i) := by
          rw [dotProduct_mulVec_eq_sum_eigenvalues₀ hA.isHermitian w hw_orth hw_eig (u i)]
          have hge :
              ∑ j : Fin (Fintype.card ι), lamStar * (w j ⬝ᵥ u i) ^ 2 ≤
                ∑ j : Fin (Fintype.card ι), lam j * (w j ⬝ᵥ u i) ^ 2 := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            by_cases hlt : lam j < lamStar
            · simp [hcoeff_zero i j hi hlt]
            · exact mul_le_mul_of_nonneg_right (not_lt.mp hlt) (sq_nonneg _)
          have hsum_lamStar :
              ∑ j : Fin (Fintype.card ι), lamStar * (w j ⬝ᵥ u i) ^ 2 = lamStar := by
            rw [← Finset.mul_sum, ← dotProduct_self_eq_sum_basis w hw_orth (u i), hu_orth i i]
            simp
          linarith
        have hterm0 : (1 - μ i) ^ (2 * p) * (u i ⬝ᵥ (A *ᵥ u i)) = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦
            mul_nonneg (by rw [mul_comm, pow_mul]; exact sq_nonneg _)
              (hA.dotProduct_mulVec_nonneg (u x))).mp hSG_zero i
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
        have hpow0 : (1 - μ i) ^ (2 * p) = 0 := (mul_eq_zero.mp hterm0).resolve_right hquad_pos.ne'
        have h1μ0 : 1 - μ i = 0 := (pow_eq_zero_iff (by omega : 2 * p ≠ 0)).mp hpow0
        linarith
    have hμ_idem : ∀ i : Fin (Fintype.card ι), μ i * μ i = μ i := fun i ↦ by
      by_cases hi : (i : ℕ) < k
      · simp [hμ_one i hi]
      · simp [μ, hG_psd.eigenvalues₀_eq_zero_of_rank_le hGrank i (not_lt.mp hi)]
    have hGG : G * G = G := by
      refine eq_of_mulVec_basis_eq u hu_orth fun i ↦ ?_
      rw [← Matrix.mulVec_mulVec, hu_eig i, Matrix.mulVec_smul, hu_eig i, smul_smul, hμ_idem i]
    have hG_tr : G.trace = (k : ℝ) := by
      rw [trace_eq_sum_dotProduct_basis u hu_orth G]
      calc ∑ i : Fin (Fintype.card ι), u i ⬝ᵥ (G *ᵥ u i)
          = ∑ i : Fin (Fintype.card ι), μ i :=
              Finset.sum_congr rfl fun i _ ↦ by
                dsimp only [μ]
                rw [hu_eig i, dotProduct_smul, smul_eq_mul, hu_orth i i]; simp
        _ = ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card ι) ↦ (i : ℕ) < k), (1 : ℝ) := by
              rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
                (fun i : Fin (Fintype.card ι) ↦ (i : ℕ) < k)]
              rw [Finset.sum_eq_zero (fun i hi ↦
                hG_psd.eigenvalues₀_eq_zero_of_rank_le hGrank i
                  (not_lt.mp (Finset.mem_filter.mp hi).2)), add_zero]
              exact Finset.sum_congr rfl fun i hi ↦ hμ_one i (Finset.mem_filter.mp hi).2
        _ = (k : ℝ) := by
              rw [Finset.sum_const, nsmul_eq_mul, mul_one, filter_lt_card_eq_min,
                Nat.min_eq_left hk_card]
    have hGA_tr : (G * A).trace = topEigenvalueSum hA.isHermitian k := by
      have hG_symm : G.IsSymm := Matrix.isHermitian_iff_isSymm.mp hG_psd.isHermitian
      rw [trace_eq_sum_dotProduct_basis u hu_orth (G * A)]
      calc ∑ i : Fin (Fintype.card ι), u i ⬝ᵥ ((G * A) *ᵥ u i)
          = ∑ i : Fin (Fintype.card ι), μ i * (u i ⬝ᵥ (A *ᵥ u i)) :=
              Finset.sum_congr rfl fun i _ ↦ by
                rw [← Matrix.mulVec_mulVec, dotProduct_symm_mulVec_left hG_symm, hu_eig i,
                  smul_dotProduct, smul_eq_mul]
        _ = ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card ι) ↦ (i : ℕ) < k),
              u i ⬝ᵥ (A *ᵥ u i) := by
              rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
                (fun i : Fin (Fintype.card ι) ↦ (i : ℕ) < k)]
              have htail :
                  ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card ι) ↦ ¬ (i : ℕ) < k),
                    μ i * (u i ⬝ᵥ (A *ᵥ u i)) = 0 :=
                Finset.sum_eq_zero fun i hi ↦ by
                  dsimp only [μ]
                  rw [hG_psd.eigenvalues₀_eq_zero_of_rank_le hGrank i
                    (not_lt.mp (Finset.mem_filter.mp hi).2), zero_mul]
              rw [htail, add_zero]
              exact Finset.sum_congr rfl fun i hi ↦ by
                rw [hμ_one i (Finset.mem_filter.mp hi).2, one_mul]
        _ = topEigenvalueSum hA.isHermitian k := hRG_eq
    exact ⟨hGG, hG_tr, hGA_tr⟩
  · rintro ⟨hGG, _, hGA_tr⟩
    have h1G_idem : (1 - G) * (1 - G) = 1 - G := by
      calc (1 - G) * (1 - G) = 1 - G - G + G * G := by noncomm_ring
        _ = 1 - G := by rw [hGG]; noncomm_ring
    have h1G_pow : (1 - G) ^ (2 * p) = 1 - G := by
      have hidem_pow : ∀ m : ℕ, 1 ≤ m → (1 - G) ^ m = 1 - G := fun m hm ↦ by
        induction m with
        | zero => omega
        | succ m ih =>
            rcases eq_or_lt_of_le (Nat.le_of_lt_succ hm) with rfl | hm1
            · simp
            · rw [pow_succ, ih hm1, h1G_idem]
      exact hidem_pow (2 * p) (by omega)
    rw [ommObj_def]
    change ((1 - G) ^ (2 * p) * A).trace - A.trace = -topEigenvalueSum hA.isHermitian k
    rw [h1G_pow, Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, hGA_tr]
    ring

/-- **Spectral-gap uniqueness of the OMM-$p$ minimizer projection**: when `A` is positive
semidefinite, `1 ≤ p`, `k ≤ A.rank`, and `λ_k < λ_{k-1}` (whenever `0 < k < d`), `V^\star`
minimizes `ommObj p A` iff `V^\star (V^\star)^T` equals the orthogonal projection onto the top-`k`
eigenspace spanned by `w_0, ..., w_{k-1}`. -/
theorem ommObj_eq_min_iff_eq_topProj_of_gap {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosSemidef) {k p : ℕ} (hp : 1 ≤ p) (hk : k ≤ A.rank)
    (hgap : ∀ hlt : k < Fintype.card ι, ∀ _hk0 : 0 < k,
      hA.isHermitian.eigenvalues₀ ⟨k, hlt⟩ <
        hA.isHermitian.eigenvalues₀ ⟨k - 1, lt_of_le_of_lt (Nat.sub_le _ _) hlt⟩)
    (w : Fin (Fintype.card ι) → (ι → ℝ))
    (hw_orth : ∀ i j, w i ⬝ᵥ w j = if i = j then 1 else 0)
    (hw_eig : ∀ i, A *ᵥ w i = hA.isHermitian.eigenvalues₀ i • w i)
    (Vstar : Matrix ι (Fin k) ℝ) :
    ommObj p A Vstar = -topEigenvalueSum hA.isHermitian k ↔
      Vstar * Vstarᵀ =
        ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card ι) ↦ (i : ℕ) < k),
          Matrix.vecMulVec (w i) (w i) := by
  let G := Vstar * Vstarᵀ
  let Ptop : Matrix ι ι ℝ :=
    ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card ι) ↦ (i : ℕ) < k),
      Matrix.vecMulVec (w i) (w i)
  have hk_card : k ≤ Fintype.card ι := hk.trans A.rank_le_card_width
  rw [ommObj_eq_min_iff_proj_of_le_rank hA hp hk Vstar]
  constructor
  · rintro ⟨hGG, hG_tr, hGA_tr⟩
    have hG_psd : G.PosSemidef := Matrix.posSemidef_self_mul_conjTranspose Vstar
    have hG_symm : G.IsSymm := Matrix.isHermitian_iff_isSymm.mp hG_psd.isHermitian
    have h1G_symm : (1 - G).IsSymm := Matrix.isSymm_one.sub hG_symm
    have h1G_psd : (1 - G).PosSemidef := by
      have hfac : 1 - G = (1 - G)ᴴ * (1 - G) := by
        rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
          Matrix.conjTranspose_eq_transpose_of_trivial, hG_symm.eq]
        calc 1 - G = 1 - G - G + G * G := by rw [hGG]; noncomm_ring
          _ = (1 - G) * (1 - G) := by noncomm_ring
      exact hfac ▸ Matrix.posSemidef_conjTranspose_mul_self (1 - G)
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · have hG0 : G = 0 := hG_psd.trace_eq_zero_iff.mp <| by
        dsimp only [G]
        rw [hG_tr, Nat.cast_zero]
      rw [show Vstar * Vstarᵀ = G from rfl, hG0]
      simp
    · rcases eq_or_lt_of_le hk_card with hk_eq | hk_lt
      · have h1G_zero : 1 - G = 0 := h1G_psd.trace_eq_zero_iff.mp <| by
          rw [Matrix.trace_sub, Matrix.trace_one, hG_tr, hk_eq, sub_self]
        have hG1 : G = 1 := (sub_eq_zero.mp h1G_zero).symm
        have hP1 : Ptop = 1 := by
          dsimp [Ptop]
          rw [show Finset.univ.filter (fun i : Fin (Fintype.card ι) ↦ (i : ℕ) < k) = Finset.univ
            from by ext i; simp; omega]
          ext r s
          have hWWT := (basisMat_mul_transpose w hw_orth).2
          simpa [Matrix.sum_apply, Matrix.vecMulVec_apply, Matrix.mul_apply,
            Matrix.transpose_apply, Matrix.of_apply] using congrFun (congrFun hWWT r) s
        exact hG1.trans hP1.symm
      · let s : Fin (Fintype.card ι) → ℝ := fun j ↦ w j ⬝ᵥ (G *ᵥ w j)
        have hs_nonneg : ∀ j, 0 ≤ s j := fun j ↦ hG_psd.dotProduct_mulVec_nonneg (w j)
        have hs_le_one : ∀ j, s j ≤ 1 := fun j ↦ by
          have hnonneg := h1G_psd.dotProduct_mulVec_nonneg (w j)
          simp only [star_trivial, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub] at hnonneg
          rw [hw_orth j j] at hnonneg
          simp only [↓reduceIte] at hnonneg
          linarith
        have hs_sum : ∑ j : Fin (Fintype.card ι), s j = (k : ℝ) :=
          (trace_eq_sum_dotProduct_basis w hw_orth G).symm.trans hG_tr
        have hs_lam :
            ∑ j : Fin (Fintype.card ι), hA.isHermitian.eigenvalues₀ j * s j =
              topEigenvalueSum hA.isHermitian k := by
          calc ∑ j : Fin (Fintype.card ι), hA.isHermitian.eigenvalues₀ j * s j
              = ∑ j : Fin (Fintype.card ι), w j ⬝ᵥ ((G * A) *ᵥ w j) :=
                  Finset.sum_congr rfl fun j _ ↦ by
                    conv_rhs => rw [← Matrix.mulVec_mulVec]
                    rw [hw_eig j, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
            _ = (G * A).trace := (trace_eq_sum_dotProduct_basis w hw_orth (G * A)).symm
            _ = topEigenvalueSum hA.isHermitian k := hGA_tr
        have hs_lt_zero := kyFan_weight_eq_zero_of_lt hA.isHermitian hk0 hk_card s
          hs_nonneg hs_le_one hs_sum hs_lam
        have hs_ge : ∀ j : Fin (Fintype.card ι), ¬ (j : ℕ) < k → s j = 0 := fun j hj ↦ by
          have hlt_k :
              hA.isHermitian.eigenvalues₀ ⟨k, hk_lt⟩ <
                hA.isHermitian.eigenvalues₀
                  ⟨k - 1, lt_of_lt_of_le (Nat.sub_lt hk0 zero_lt_one) hk_card⟩ :=
            hgap hk_lt hk0
          have hle_j :
              hA.isHermitian.eigenvalues₀ j ≤ hA.isHermitian.eigenvalues₀ ⟨k, hk_lt⟩ :=
            hA.isHermitian.eigenvalues₀_antitone
              (show (⟨k, hk_lt⟩ : Fin (Fintype.card ι)) ≤ j from not_lt.mp hj)
          exact hs_lt_zero j (hle_j.trans_lt hlt_k)
        have hs_lt : ∀ j : Fin (Fintype.card ι), (j : ℕ) < k → s j = 1 := by
          have hsum_tail :
              ∑ j ∈ Finset.univ.filter (fun j : Fin (Fintype.card ι) ↦ ¬ (j : ℕ) < k), s j = 0 :=
            Finset.sum_eq_zero fun j hj ↦ hs_ge j (Finset.mem_filter.mp hj).2
          have hsum_head :
              ∑ j ∈ Finset.univ.filter (fun j : Fin (Fintype.card ι) ↦ (j : ℕ) < k),
                  (1 - s j) = 0 := by
            rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
              filter_lt_card_eq_min, Nat.min_eq_left hk_card]
            have htot := hs_sum
            rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
              (fun j : Fin (Fintype.card ι) ↦ (j : ℕ) < k), hsum_tail, add_zero] at htot
            linarith
          intro j hj
          have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦ sub_nonneg.mpr (hs_le_one x)).mp
            hsum_head j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)
          linarith
        have hP_mulVec (j : Fin (Fintype.card ι)) :
            Ptop *ᵥ w j = if (j : ℕ) < k then w j else 0 :=
          sum_vecMulVec_mulVec w hw_orth k j
        refine eq_of_mulVec_basis_eq w hw_orth fun j ↦ ?_
        rw [hP_mulVec j]
        by_cases hj : (j : ℕ) < k
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hj h)]
          have hnorm : ((1 - G) *ᵥ w j) ⬝ᵥ ((1 - G) *ᵥ w j) = 0 := by
            calc ((1 - G) *ᵥ w j) ⬝ᵥ ((1 - G) *ᵥ w j)
                = w j ⬝ᵥ (((1 - G) * (1 - G)) *ᵥ w j) := by
                    rw [← dotProduct_symm_mulVec_left h1G_symm, Matrix.mulVec_mulVec]
              _ = w j ⬝ᵥ ((1 - G) *ᵥ w j) := by
                    have hsq : (1 - G) * (1 - G) = 1 - G := by
                      calc (1 - G) * (1 - G) = 1 - G - G + G * G := by noncomm_ring
                        _ = 1 - G := by rw [hGG]; noncomm_ring
                    rw [hsq]
              _ = 1 - s j := by
                    rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, hw_orth j j]
                    simp [s]
              _ = 0 := by rw [hs_lt j hj, sub_self]
          have hvec0 : (1 - G) *ᵥ w j = 0 := by
            ext r
            exact mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦
              mul_self_nonneg _).mp hnorm r (Finset.mem_univ r))
          rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at hvec0
          exact hvec0.symm
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hj)]
          have hnorm : (G *ᵥ w j) ⬝ᵥ (G *ᵥ w j) = 0 := by
            calc (G *ᵥ w j) ⬝ᵥ (G *ᵥ w j)
                = w j ⬝ᵥ ((G * G) *ᵥ w j) := by
                    rw [← dotProduct_symm_mulVec_left hG_symm, Matrix.mulVec_mulVec]
              _ = s j := by rw [hGG]
              _ = 0 := hs_ge j hj
          ext r
          exact mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦
            mul_self_nonneg _).mp hnorm r (Finset.mem_univ r))
  · intro hGP
    have hP_mul (i j : Fin (Fintype.card ι)) :
        Matrix.vecMulVec (w i) (w i) * Matrix.vecMulVec (w j) (w j) =
          if i = j then Matrix.vecMulVec (w i) (w i) else 0 := by
      ext r s
      simp only [Matrix.mul_apply, Matrix.vecMulVec_apply]
      calc ∑ x : ι, (w i r * w i x) * (w j x * w j s)
          = w i r * (w i ⬝ᵥ w j) * w j s := by
              simp only [dotProduct, Finset.mul_sum, Finset.sum_mul]
              exact Finset.sum_congr rfl fun x _ ↦ by ring
        _ = (if i = j then Matrix.vecMulVec (w i) (w i) else 0) r s := by
              rw [hw_orth i j]; split_ifs with h <;> simp [h, Matrix.vecMulVec_apply]
    have hPP : Ptop * Ptop = Ptop := by
      dsimp [Ptop]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mul_sum]
      simp_rw [hP_mul]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [Ne.symm hji]
      · intro hmem; exact absurd hi hmem
    have hP_tr : Ptop.trace = (k : ℝ) := by
      dsimp [Ptop]
      rw [Matrix.trace_sum]
      calc ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card ι) ↦ (i : ℕ) < k),
              (Matrix.vecMulVec (w i) (w i)).trace
          = ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card ι) ↦ (i : ℕ) < k), (1 : ℝ) :=
              Finset.sum_congr rfl fun i _ ↦ by
                have htr1 : (Matrix.vecMulVec (w i) (w i)).trace = w i ⬝ᵥ w i := by
                  simp [Matrix.trace, Matrix.vecMulVec_apply, dotProduct]
                rw [htr1, hw_orth i i]; simp
        _ = (k : ℝ) := by
              rw [Finset.sum_const, nsmul_eq_mul, mul_one, filter_lt_card_eq_min,
                Nat.min_eq_left hk_card]
    have hPA_tr : (Ptop * A).trace = topEigenvalueSum hA.isHermitian k := by
      dsimp [Ptop]
      rw [Finset.sum_mul, Matrix.trace_sum, topEigenvalueSum_def]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hdot : (Matrix.vecMulVec (w i) (w i) * A).trace = w i ⬝ᵥ (A *ᵥ w i) := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
          dotProduct, Matrix.mulVec, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ by
          rw [(Matrix.isHermitian_iff_isSymm.mp hA.isHermitian).apply s r]; ring
      rw [hdot, hw_eig i, dotProduct_smul, smul_eq_mul, hw_orth i i]; simp
    rw [show Vstar * Vstarᵀ = Ptop from hGP]
    exact ⟨hPP, hP_tr, hPA_tr⟩

private lemma symm_pow_two_pow_mul_eq_zero_imp {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.IsSymm) (B : Matrix ι ι ℝ) (t : ℕ)
    (h : M ^ (2 ^ t) * B = 0) :
    M * B = 0 := by
  induction t generalizing M B with
  | zero => simpa using h
  | succ t ih =>
      have hsq : (M ^ (2 ^ t)) * (M ^ (2 ^ t) * B) = 0 := by
        rw [← Matrix.mul_assoc, ← pow_add, ← two_mul, ← pow_succ']; exact h
      have hM_symm : (M ^ (2 ^ t)).IsSymm := isSymm_pow hM (2 ^ t)
      have hgram : ((M ^ (2 ^ t) * B)ᴴ * (M ^ (2 ^ t) * B)).trace = 0 := by
        rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul, hM_symm.eq,
          Matrix.mul_assoc, hsq, Matrix.mul_zero, Matrix.trace_zero]
      have hhalf : M ^ (2 ^ t) * B = 0 := Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp hgram
      exact ih hM B hhalf

/-- **Range characterization of OMM-$p$ minimizers for `A.rank ≤ k`**: when `A` is positive
semidefinite, `1 ≤ p`, and `A.rank ≤ k`, `V^\star` achieves the global minimum iff
`V^\star (V^\star)^T A = A`. -/
theorem ommObj_eq_min_iff_mul_eq_of_rank_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosSemidef) {k p : ℕ} (hp : 1 ≤ p) (hrank : A.rank ≤ k)
    (Vstar : Matrix ι (Fin k) ℝ) :
    ommObj p A Vstar = -topEigenvalueSum hA.isHermitian (min k A.rank) ↔
      Vstar * Vstarᵀ * A = A := by
  let G : Matrix ι ι ℝ := Vstar * Vstarᵀ
  have hmin : topEigenvalueSum hA.isHermitian (min k A.rank) = A.trace := by
    rw [Nat.min_eq_right hrank]; exact topEigenvalueSum_eq_trace_of_rank_le hA le_rfl
  rw [hmin, ommObj_def]
  change ((1 - G) ^ (2 * p) * A).trace - A.trace = -A.trace ↔ G * A = A
  have hiff_tr : ((1 - G) ^ (2 * p) * A).trace - A.trace = -A.trace ↔
      ((1 - G) ^ (2 * p) * A).trace = 0 := ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [hiff_tr]
  have h1G_symm : (1 - G).IsSymm :=
    (Matrix.isSymm_one).sub
      (Matrix.isHermitian_iff_isSymm.mp
        (Matrix.posSemidef_self_mul_conjTranspose Vstar).isHermitian)
  have hM_psd : ((1 - G) ^ (2 * p)).PosSemidef := by
    have hMp_symm : ((1 - G) ^ p).IsSymm := isSymm_pow h1G_symm p
    have hfac : (1 - G) ^ (2 * p) = ((1 - G) ^ p)ᴴ * ((1 - G) ^ p) := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, hMp_symm.eq, ← pow_add, two_mul]
    exact hfac ▸ Matrix.posSemidef_conjTranspose_mul_self ((1 - G) ^ p)
  rw [hM_psd.trace_mul_eq_zero_iff hA]
  constructor
  · intro hpow
    have hle : 2 * p ≤ 2 ^ (2 * p) := Nat.lt_two_pow_self.le
    have hpow2 : (1 - G) ^ (2 ^ (2 * p)) * A = 0 := by
      rw [← Nat.sub_add_cancel hle, pow_add, Matrix.mul_assoc, hpow, Matrix.mul_zero]
    have h1G_A : (1 - G) * A = 0 := symm_pow_two_pow_mul_eq_zero_imp h1G_symm A (2 * p) hpow2
    rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at h1G_A
    exact h1G_A.symm
  · intro hGA
    have h1G_A : (1 - G) * A = 0 := by rw [Matrix.sub_mul, Matrix.one_mul, hGA, sub_self]
    have h2p : 2 * p = (2 * p - 1) + 1 := by omega
    rw [h2p, pow_add, pow_one, Matrix.mul_assoc, h1G_A, Matrix.mul_zero]

/-- **Non-vacuous matrix OMM-$p$ witness**: for the non-diagonal rank-`2` PSD matrix
`A = [[34, 12], [12, 41]]` with distinct eigenvalues `50 > 25` and ordered orthonormal eigenbasis
`w 0 = ![3/5, 4/5]`, `w 1 = ![-4/5, 3/5]`, the frame `V^\star = [3/5, 4/5]^T` attains the
top-`1` Rayleigh quotient maximum `50`, minimizes `ommObj p A` with minimum `-50` for every
`1 ≤ p`, and satisfies `V^\star (V^\star)^T = w_0 w_0^T`. -/
theorem exists_matrix_omm_nonvacuous_witness :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (hA : A.PosSemidef)
      (Vstar : Matrix (Fin 2) (Fin 1) ℝ) (w : Fin 2 → (Fin 2 → ℝ)),
      A 0 1 ≠ 0 ∧ A.rank = 2 ∧
      (∀ i j, w i ⬝ᵥ w j = if i = j then 1 else 0) ∧
      (∀ i, A *ᵥ w i = hA.isHermitian.eigenvalues₀ i • w i) ∧
      hA.isHermitian.eigenvalues₀ 1 < hA.isHermitian.eigenvalues₀ 0 ∧
      Vstarᵀ * Vstar = 1 ∧
      rayleighTraceObj A Vstar = topEigenvalueSum hA.isHermitian 1 ∧
      Vstar * Vstarᵀ = Matrix.vecMulVec (w 0) (w 0) ∧
      ∀ p : ℕ, 1 ≤ p →
        ommObj p A Vstar = -topEigenvalueSum hA.isHermitian 1 ∧
        IsLeast (Set.range (ommObj p A : Matrix (Fin 2) (Fin 1) ℝ → ℝ))
          (ommObj p A Vstar) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![34, 12], ![12, 41]]
  let w : Fin 2 → (Fin 2 → ℝ) := ![ ![3 / 5, 4 / 5], ![-4 / 5, 3 / 5] ]
  let Vstar : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![3 / 5], ![4 / 5]]
  have hA_eq :
      A = (50 : ℝ) • Matrix.vecMulVec (w 0) (w 0) +
        (25 : ℝ) • Matrix.vecMulVec (w 1) (w 1) := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [A, w, Matrix.vecMulVec_apply]
  have hA_psd : A.PosSemidef := by
    rw [hA_eq]
    have hw0 : (Matrix.vecMulVec (w 0) (w 0)).PosSemidef := by
      simpa only [star_trivial] using Matrix.posSemidef_vecMulVec_self_star (w 0)
    have hw1 : (Matrix.vecMulVec (w 1) (w 1)).PosSemidef := by
      simpa only [star_trivial] using Matrix.posSemidef_vecMulVec_self_star (w 1)
    exact (hw0.smul (by norm_num)).add (hw1.smul (by norm_num))
  have hA01 : A 0 1 ≠ 0 := by norm_num [A]
  have hA_rank : A.rank = 2 := by
    have hdet : A.det ≠ 0 := by rw [Matrix.det_fin_two]; norm_num [A]
    rw [Matrix.rank_of_det_ne_zero hdet, Fintype.card_fin]
  have hw_orth : ∀ i j : Fin 2, w i ⬝ᵥ w j = if i = j then 1 else 0 := by
    intro i j; fin_cases i <;> fin_cases j <;> norm_num [w, dotProduct, Fin.sum_univ_two]
  have hw0_eig : A *ᵥ w 0 = (50 : ℝ) • w 0 := by
    ext i; fin_cases i <;> norm_num [A, w, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hw1_eig : A *ᵥ w 1 = (25 : ℝ) • w 1 := by
    ext i; fin_cases i <;> norm_num [A, w, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have heig_vals :
      hA_psd.isHermitian.eigenvalues₀ 0 = 50 ∧ hA_psd.isHermitian.eigenvalues₀ 1 = 25 := by
    obtain ⟨u, hu_orth, hu_eig⟩ := exists_ordered_orthonormal_eigenbasis hA_psd.isHermitian
    have hAsym : A.IsSymm := Matrix.isHermitian_iff_isSymm.mp hA_psd.isHermitian
    have heig_mem : ∀ {v : Fin 2 → ℝ} {μ : ℝ}, v ⬝ᵥ v = 1 → A *ᵥ v = μ • v →
        μ = hA_psd.isHermitian.eigenvalues₀ 0 ∨ μ = hA_psd.isHermitian.eigenvalues₀ 1 := by
      intro v μ hv_norm hv_eig
      have horth_cond : ∀ i : Fin 2,
          (μ - hA_psd.isHermitian.eigenvalues₀ i) * (u i ⬝ᵥ v) = 0 := fun i ↦ by
        have h1 : u i ⬝ᵥ (A *ᵥ v) = μ * (u i ⬝ᵥ v) := by
          rw [hv_eig, dotProduct_smul, smul_eq_mul]
        have h2 : u i ⬝ᵥ (A *ᵥ v) = hA_psd.isHermitian.eigenvalues₀ i * (u i ⬝ᵥ v) := by
          rw [dotProduct_symm_mulVec_left hAsym, hu_eig i, smul_dotProduct, smul_eq_mul]
        linarith
      have hsum_sq : (u 0 ⬝ᵥ v) ^ 2 + (u 1 ⬝ᵥ v) ^ 2 = 1 :=
        (Fin.sum_univ_two _).symm.trans ((dotProduct_self_eq_sum_basis u hu_orth v).symm.trans
          hv_norm)
      by_cases h0 : u 0 ⬝ᵥ v = 0
      · have h1 : u 1 ⬝ᵥ v ≠ 0 := fun h1 ↦ by norm_num [h0, h1] at hsum_sq
        exact Or.inr (sub_eq_zero.mp ((mul_eq_zero.mp (horth_cond 1)).resolve_right h1))
      · exact Or.inl (sub_eq_zero.mp ((mul_eq_zero.mp (horth_cond 0)).resolve_right h0))
    have h50 := heig_mem (by simpa using hw_orth 0 0) hw0_eig
    have h25 := heig_mem (by simpa using hw_orth 1 1) hw1_eig
    have hanti : hA_psd.isHermitian.eigenvalues₀ 1 ≤ hA_psd.isHermitian.eigenvalues₀ 0 :=
      hA_psd.isHermitian.eigenvalues₀_antitone (by decide : (0 : Fin 2) ≤ 1)
    rcases h50 with h50 | h50 <;> rcases h25 with h25 | h25
    · linarith
    · exact ⟨h50.symm, h25.symm⟩
    · linarith
    · linarith
  have hw_eig : ∀ i : Fin 2, A *ᵥ w i = hA_psd.isHermitian.eigenvalues₀ i • w i := by
    intro i; fin_cases i
    · exact hw0_eig.trans (congrArg (· • w 0) heig_vals.1.symm)
    · exact hw1_eig.trans (congrArg (· • w 1) heig_vals.2.symm)
  have hgap : hA_psd.isHermitian.eigenvalues₀ 1 < hA_psd.isHermitian.eigenvalues₀ 0 := by
    rw [heig_vals.1, heig_vals.2]
    norm_num
  have hV_orth : Vstarᵀ * Vstar = 1 := by
    ext i j
    fin_cases i; fin_cases j
    norm_num [Vstar, Matrix.mul_apply, Fin.sum_univ_two]
  have hfilt :
      Finset.univ.filter (fun i : Fin (Fintype.card (Fin 2)) ↦ (i : ℕ) < 1) = {0} := by
    ext i
    fin_cases i <;> simp
  have htop1 : topEigenvalueSum hA_psd.isHermitian 1 = 50 := by
    rw [topEigenvalueSum_def, hfilt, Finset.sum_singleton, heig_vals.1]
  have hray : rayleighTraceObj A Vstar = topEigenvalueSum hA_psd.isHermitian 1 := by
    rw [htop1, rayleighTraceObj_def]
    norm_num [A, Vstar, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]
  have hproj : Vstar * Vstarᵀ = Matrix.vecMulVec (w 0) (w 0) := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Vstar, w, Matrix.mul_apply, Matrix.vecMulVec_apply]
  refine ⟨A, hA_psd, Vstar, w, hA01, hA_rank, hw_orth, hw_eig, hgap, hV_orth, hray, hproj, ?_⟩
  intro p hp
  have hk_rank : 1 ≤ A.rank := by rw [hA_rank]; decide
  have hgap' : ∀ hlt : 1 < Fintype.card (Fin 2), ∀ _hk0 : 0 < 1,
      hA_psd.isHermitian.eigenvalues₀ ⟨1, hlt⟩ <
        hA_psd.isHermitian.eigenvalues₀ ⟨1 - 1, lt_of_le_of_lt (Nat.sub_le _ _) hlt⟩ :=
    fun _ _ ↦ hgap
  have hproj_sum :
      Vstar * Vstarᵀ =
        ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card (Fin 2)) ↦ (i : ℕ) < 1),
          Matrix.vecMulVec (w i) (w i) := by
    rw [hfilt, Finset.sum_singleton]
    exact hproj
  have hmin_val : ommObj p A Vstar = -topEigenvalueSum hA_psd.isHermitian 1 :=
    (ommObj_eq_min_iff_eq_topProj_of_gap hA_psd hp hk_rank hgap' w hw_orth hw_eig Vstar).mpr
      hproj_sum
  refine ⟨hmin_val, ?_⟩
  have hleast := isLeast_ommObj hA_psd 1 hp
  rwa [topEigenvalueSum_min_rank hA_psd 1, ← hmin_val] at hleast

end CounterexamplesAndRepairs

end Papers.arxiv_2510_21952
