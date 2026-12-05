module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: N. V. Pletnev, "On the construction of a
   gradient method of quadratic optimization, optimal from the point of view of minimizing the
   distance to the exact solution", arXiv:2506.04866 (v1), https://arxiv.org/abs/2506.04866.
   Original paper copyright (c) 2025 N. V. Pletnev (© 2025 г. Н.В. Плетнев), licensed under CC BY
   4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
   of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Nondegenerate
public import Mathlib.LinearAlgebra.Vandermonde
public import Papers.arxiv_2506_04866.Basic
public import TauCeti.Analysis.InnerProductSpace.Spectrum
public import TauCeti.Analysis.Normed.Operator.Compact.HilbertAdjoint
public import TauCeti.Analysis.Normed.Operator.Compact.Orthonormal

/-!
# Hilbert–Schmidt Spectral Convergence and Arbitrarily Slow Krylov Convergence

This module formalizes Theorem 2 (strong convergence of constant-step gradient descent for compact
affine equations with unique solution) and Theorem 6 (arbitrarily slow convergence across all
Krylov subspace methods in infinite dimensions) of N. V. Pletnev (`arXiv:2506.04866v1`, Section 4,
lines 415–445 and 507–579), under standard Lean axioms.

## Main declarations
* **Compact Gram eigenbasis**: `isCompactOperator_adjoint_contLinear`,
  `isCompactOperator_gramOp_contLinear`, `exists_gramOp_hilbertBasis`,
  `hasSum_gradient_quadMisfit_of_hilbertBasis`, `quadMisfit_eq_half_tsum_of_hilbertBasis`.
* **Theorem 2**: `repr_gradDescentStep_sub`, `repr_gradDescentIter_sub`,
  `hasSum_norm_gradDescentIter_sub_sq`, `norm_gradDescentIter_sub_sq_eq_tsum`,
  `tendsto_norm_gradDescentIter_sub_sq_zero_of_mul_le`, `tendsto_gradDescentIter_of_mul_le`,
  `tendsto_norm_gradDescentIter_sub_sq_zero`, `tendsto_gradDescentIter`.
* **Ill-posedness & decreasing spectrum**:
  `finiteDimensional_iff_exists_antilipschitz_of_isCompactOperator`,
  `not_finiteDimensional_iff_not_antilipschitz_of_isCompactOperator`,
  `exists_strictAnti_pos_eigenvalues_gramOp`.
* **Theorem 6**: `krylovVandermondeVec`, `krylovPsiBase`, `krylovPsi`, `krylovNormalOp`,
  `linearIndependent_krylovVandermondeVec`, `isPositive_krylovNormalOp`,
  `ker_krylovNormalOp_eq_bot`, `exists_mode_forall_lt_krylovPsi`, `slowKrylovInit`,
  `norm_slowKrylovInit_sub_eq_one`, `norm_slowKrylovInit_krylov_sub_sq_eq_krylovPsi`,
  `mem_quadKrylovSubspace_iff_exists_sum`, `exists_sum_pow_gramOp_of_mem_quadKrylovSubspace`,
  `exists_init_norm_sub_eq_one_forall_mem_quadKrylovSubspace_lt_norm_sub_sq`,
  `exists_init_forall_mem_quadKrylovSubspace_lt_norm_sub_sq_of_not_antilipschitz`,
  `exists_init_norm_sub_eq_one_lt_norm_gradDescentIter_sub_sq`,
  `exists_init_lt_norm_gradDescentIter_sub_sq_of_not_antilipschitz`.

## Source correspondence
* Section 4, Theorem 2 (`main.tex` lines 415–445): `exists_gramOp_hilbertBasis`,
  `norm_gradDescentIter_sub_sq_eq_tsum`, `tendsto_norm_gradDescentIter_sub_sq_zero`,
  `tendsto_gradDescentIter`.
* Section 4, Theorem 6 (`main.tex` lines 507–579): `slowKrylovInit`, `krylovPsi`,
  `exists_mode_forall_lt_krylovPsi`,
  `exists_init_norm_sub_eq_one_forall_mem_quadKrylovSubspace_lt_norm_sub_sq`.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2506_04866

open Filter Topology
open scoped InnerProductSpace Matrix NNReal

private lemma tendsto_sum_seq_zero {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 0)) : Tendsto (fun k ↦ ∑ i ∈ s, f i k) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]; simpa using (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_tsum_sq_mul_pow_zero {ι : Type*} {ξ r : ι → ℝ}
    (hξ : Summable fun i ↦ (ξ i) ^ 2) (hr : ∀ i, |r i| < 1) :
    Tendsto (fun k : ℕ ↦ ∑' i, (ξ i) ^ 2 * (r i) ^ (2 * k)) atTop (𝓝 0) := by
  classical
  have hr2 (i : ι) : (r i) ^ 2 < 1 := by have := abs_lt.mp (hr i); nlinarith
  have hg_nn (k : ℕ) (i : ι) : 0 ≤ (ξ i) ^ 2 * (r i) ^ (2 * k) := by rw [pow_mul]; positivity
  have hg_le (k : ℕ) (i : ι) : (ξ i) ^ 2 * (r i) ^ (2 * k) ≤ (ξ i) ^ 2 := by
    rw [pow_mul]; exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (sq_nonneg _) (hr2 i).le)
  have hg_sum (k : ℕ) : Summable fun i ↦ (ξ i) ^ 2 * (r i) ^ (2 * k) :=
    .of_nonneg_of_le (hg_nn k) (hg_le k) hξ
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨S, hS⟩ := Metric.tendsto_atTop.mp hξ.hasSum (ε / 2) (half_pos hε)
  have htail : (∑' i, (ξ i) ^ 2) - ∑ i ∈ S, (ξ i) ^ 2 < ε / 2 := by
    have hd := hS S le_rfl; rwa [Real.dist_eq, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr (hξ.sum_le_tsum S fun _ _ ↦ sq_nonneg _))] at hd
  have hfin_tend : Tendsto (fun k : ℕ ↦ ∑ i ∈ S, (ξ i) ^ 2 * (r i) ^ (2 * k)) atTop (𝓝 0) :=
    tendsto_sum_seq_zero S fun i _ ↦ by simp_rw [pow_mul]; simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg _) (hr2 i)).const_mul ((ξ i) ^ 2)
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hfin_tend (ε / 2) (half_pos hε)
  refine ⟨K, fun k hk ↦ ?_⟩
  have hfin_lt : ∑ i ∈ S, (ξ i) ^ 2 * (r i) ^ (2 * k) < ε / 2 := by
    have hd := hK k hk
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (Finset.sum_nonneg fun i _ ↦ hg_nn k i)] at hd
  have hsplit : ∑' i, (ξ i) ^ 2 * (r i) ^ (2 * k) ≤
      (∑ i ∈ S, (ξ i) ^ 2 * (r i) ^ (2 * k)) + ((∑' i, (ξ i) ^ 2) - ∑ i ∈ S, (ξ i) ^ 2) := by
    refine (hg_sum k).tsum_le_of_sum_le fun T ↦ ?_; let U := S ∪ T
    have hTU := Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right
      fun i (_ : i ∈ U) _ ↦ hg_nn k i
    have hU (g : ι → ℝ) : (∑ i ∈ S, g i) + ∑ i ∈ U \ S, g i = ∑ i ∈ U, g i := by
      rw [← Finset.sum_union Finset.disjoint_sdiff,
        Finset.union_sdiff_of_subset Finset.subset_union_left]
    linarith [hU fun i ↦ (ξ i) ^ 2 * (r i) ^ (2 * k), hU fun i ↦ (ξ i) ^ 2,
      Finset.sum_le_sum fun i (_ : i ∈ U \ S) ↦ hg_le k i, hξ.sum_le_tsum U fun _ _ ↦ sq_nonneg _]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg (hg_nn k))]; linarith

/-! ### 1–3. Compact Gram Eigenbasis, Theorem 2, and Ill-Posedness Spectrum -/

section SpectralTheoryAndTheorem2

variable {H F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

omit [CompleteSpace H] in
private lemma hasSum_repr_sq {ι : Type*} (b : HilbertBasis ι ℝ H) (v : H) :
    HasSum (fun i ↦ (b.repr v i) ^ 2) (‖v‖ ^ 2) := by
  have h := b.hasSum_inner_mul_inner v v; rw [real_inner_self_eq_norm_sq] at h
  exact h.congr_fun fun i ↦ by rw [b.repr_apply_apply, real_inner_comm v (b i), sq]
private lemma inner_gramOp_eigenvector {A : H →ᴬ[ℝ] F} {u : H} {μ : ℝ}
    (hu : A.contLinear.gramOp u = μ • u) (v : H) : ⟪u, A.contLinear.gramOp v⟫_ℝ = μ * ⟪u, v⟫_ℝ := by
  have h := (A.contLinear.isSelfAdjoint_gramOp.isSymmetric u v).symm
  change ⟪u, A.contLinear.gramOp v⟫_ℝ = ⟪A.contLinear.gramOp u, v⟫_ℝ at h
  rw [h, hu, real_inner_smul_left]

/-- Compactness of `A.contLinear.adjoint`. -/
theorem isCompactOperator_adjoint_contLinear {A : H →ᴬ[ℝ] F}
    (hcomp : IsCompactOperator A.contLinear) : IsCompactOperator A.contLinear.adjoint :=
  hcomp.adjoint

/-- Compactness of `A.contLinear.gramOp`. -/
theorem isCompactOperator_gramOp_contLinear {A : H →ᴬ[ℝ] F}
    (hcomp : IsCompactOperator A.contLinear) : IsCompactOperator A.contLinear.gramOp := by
  rw [ContinuousLinearMap.gramOp_def, ContinuousLinearMap.coe_comp]
  exact (isCompactOperator_adjoint_contLinear hcomp).comp_clm A.contLinear

/-- Hilbert–Schmidt eigenbasis of injective compact `A.contLinear.gramOp` with eigenvalues
`0 < lam x ≤ quadLipConst A` tending to `0` along `cofinite`. -/
theorem exists_gramOp_hilbertBasis {A : H →ᴬ[ℝ] F} (hinj : Function.Injective A.contLinear)
    (hcomp : IsCompactOperator A.contLinear) :
    ∃ (s : Set H) (b : HilbertBasis s ℝ H) (lam : s → ℝ),
      (∀ x : s, A.contLinear.gramOp (b x) = lam x • b x) ∧ (∀ x : s, 0 < lam x) ∧
      (∀ x : s, lam x ≤ quadLipConst A) ∧ Tendsto lam cofinite (𝓝 0) := by
  have hB_comp : IsCompactOperator A.contLinear.gramOp := isCompactOperator_gramOp_contLinear hcomp
  obtain ⟨s, b, lam, hb, _, hev⟩ :=
    A.contLinear.gramOp.exists_hilbertBasis_forall_hasEigenvector_ne_zero hB_comp
      A.contLinear.isSelfAdjoint_gramOp.isSymmetric
      (ker_gramOp_contLinear_eq_bot_of_injective hinj)
  have hB_eig (x : s) : A.contLinear.gramOp (b x) = lam x • b x := by
    rw [hb]; exact (hev x).apply_eq_smul
  have hpos (x : s) : 0 < lam x := by
    have hn : ‖b x‖ = 1 := b.orthonormal.1 x
    have hAb : A.contLinear (b x) ≠ 0 := fun h0 ↦ by
      have hb0 : b x = 0 := hinj (h0.trans A.contLinear.map_zero.symm); simp [hb0] at hn
    have h1 : ⟪b x, A.contLinear.gramOp (b x)⟫_ℝ = lam x := by
      rw [hB_eig x, real_inner_smul_right, real_inner_self_eq_norm_sq, hn, one_pow, mul_one]
    have h2 : ⟪b x, A.contLinear.gramOp (b x)⟫_ℝ = ‖A.contLinear (b x)‖ ^ 2 := by
      rw [ContinuousLinearMap.gramOp_apply, ContinuousLinearMap.adjoint_inner_right,
        real_inner_self_eq_norm_sq]
    linarith [sq_pos_of_pos (norm_pos_iff.mpr hAb)]
  have hle (x : s) : lam x ≤ quadLipConst A := by
    have hn : ‖b x‖ = 1 := b.orthonormal.1 x
    have h1 : lam x = ‖A.contLinear.gramOp (b x)‖ := by
      rw [hB_eig x, norm_smul, Real.norm_of_nonneg (hpos x).le, hn, mul_one]
    rw [h1, quadLipConst_eq_opNorm_gramOp]; simpa [hn] using A.contLinear.gramOp.le_opNorm (b x)
  exact ⟨s, b, lam, hB_eig, hpos, hle, (hB_comp : IsCompactOperator
    (A.contLinear.gramOp : H →ₗ[ℝ] H)).tendsto_cofinite_of_orthonormal b.orthonormal hB_eig⟩

/-- Spectral expansion of `gradient (quadMisfit A f) q` with respect to an eigenbasis of
`A.contLinear.gramOp` when `A q_star = f`. -/
theorem hasSum_gradient_quadMisfit_of_hilbertBasis {ι : Type*} {A : H →ᴬ[ℝ] F} {f : F}
    {q_star : H} (hq_star : A q_star = f) (b : HilbertBasis ι ℝ H) (lam : ι → ℝ)
    (hB : ∀ i, A.contLinear.gramOp (b i) = lam i • b i) (q : H) :
    HasSum (fun i ↦ (lam i * b.repr (q - q_star) i) • b i) (gradient (quadMisfit A f) q) := by
  rw [gradient_quadMisfit_eq_gramOp_sub hq_star]
  simpa only [mul_smul] using A.contLinear.gramOp.hasSum_smul_repr_of_apply_eq_smul b lam hB _

/-- Spectral series expansion for `quadMisfit A f q` with respect to an eigenbasis of
`A.contLinear.gramOp` when `A q_star = f`. -/
theorem quadMisfit_eq_half_tsum_of_hilbertBasis {ι : Type*} {A : H →ᴬ[ℝ] F} {f : F} {q_star : H}
    (hq_star : A q_star = f) (b : HilbertBasis ι ℝ H) (lam : ι → ℝ)
    (hB : ∀ i, A.contLinear.gramOp (b i) = lam i • b i) (q : H) :
    quadMisfit A f q = (1 / 2 : ℝ) * ∑' i, lam i * (b.repr (q - q_star) i) ^ 2 := by
  rw [quadMisfit_eq_half_inner_gramOp_sub hq_star,
    ← b.tsum_inner_mul_inner (q - q_star) (A.contLinear.gramOp (q - q_star))]
  congr 1; refine tsum_congr fun i ↦ ?_
  rw [b.repr_apply_apply, inner_gramOp_eigenvector (hB i), real_inner_comm (q - q_star) (b i)]; ring

/-- One-step Fourier-coefficient evolution under constant-step gradient descent. -/
theorem repr_gradDescentStep_sub {ι : Type*} {A : H →ᴬ[ℝ] F} {f : F} {q_star : H}
    (hq_star : A q_star = f) (b : HilbertBasis ι ℝ H) (lam : ι → ℝ)
    (hB : ∀ i, A.contLinear.gramOp (b i) = lam i • b i) (α : ℝ) (q : H) (i : ι) :
    b.repr (gradDescentStep A f α q - q_star) i = (1 - α * lam i) * b.repr (q - q_star) i := by
  have hsub : gradDescentStep A f α q - q_star =
      (q - q_star) - α • A.contLinear.gramOp (q - q_star) := by
    rw [gradDescentStep_apply, gradient_quadMisfit_eq_gramOp_sub hq_star]; abel
  rw [b.repr_apply_apply, b.repr_apply_apply, hsub, inner_sub_right, real_inner_smul_right,
    inner_gramOp_eigenvector (hB i)]; ring

/-- `k`-step Fourier-coefficient evolution under constant-step gradient descent. -/
theorem repr_gradDescentIter_sub {ι : Type*} {A : H →ᴬ[ℝ] F} {f : F} {q_star : H}
    (hq_star : A q_star = f) (b : HilbertBasis ι ℝ H) (lam : ι → ℝ)
    (hB : ∀ i, A.contLinear.gramOp (b i) = lam i • b i) (α : ℝ) (q₀ : H) (k : ℕ) (i : ι) :
    b.repr (gradDescentIter A f α q₀ k - q_star) i =
      (1 - α * lam i) ^ k * b.repr (q₀ - q_star) i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [gradDescentIter_succ, repr_gradDescentStep_sub hq_star b lam hB, ih, pow_succ']; ring

/-- Parseval `HasSum` identity for `‖gradDescentIter A f α q₀ k - q_star‖ ^ 2`. -/
theorem hasSum_norm_gradDescentIter_sub_sq {ι : Type*} {A : H →ᴬ[ℝ] F} {f : F} {q_star : H}
    (hq_star : A q_star = f) (b : HilbertBasis ι ℝ H) (lam : ι → ℝ)
    (hB : ∀ i, A.contLinear.gramOp (b i) = lam i • b i) (α : ℝ) (q₀ : H) (k : ℕ) :
    HasSum (fun i ↦ (b.repr (q₀ - q_star) i) ^ 2 * (1 - α * lam i) ^ (2 * k))
      (‖gradDescentIter A f α q₀ k - q_star‖ ^ 2) :=
  (hasSum_repr_sq b (gradDescentIter A f α q₀ k - q_star)).congr_fun fun i ↦ by
    rw [repr_gradDescentIter_sub hq_star b lam hB α q₀ k i, mul_pow, ← pow_mul, mul_comm k 2,
      mul_comm]

/-- Parseval series identity for `‖gradDescentIter A f α q₀ k - q_star‖ ^ 2`. -/
theorem norm_gradDescentIter_sub_sq_eq_tsum {ι : Type*} {A : H →ᴬ[ℝ] F} {f : F} {q_star : H}
    (hq_star : A q_star = f) (b : HilbertBasis ι ℝ H) (lam : ι → ℝ)
    (hB : ∀ i, A.contLinear.gramOp (b i) = lam i • b i) (α : ℝ) (q₀ : H) (k : ℕ) :
    ‖gradDescentIter A f α q₀ k - q_star‖ ^ 2 =
      ∑' i, (b.repr (q₀ - q_star) i) ^ 2 * (1 - α * lam i) ^ (2 * k) :=
  (hasSum_norm_gradDescentIter_sub_sq hq_star b lam hB α q₀ k).tsum_eq.symm

/-- Squared-norm convergence `‖gradDescentIter A f α q₀ k - q_star‖ ^ 2 → 0` for injective
compact `A.contLinear` with `0 < α` and `α * quadLipConst A ≤ 1`. -/
theorem tendsto_norm_gradDescentIter_sub_sq_zero_of_mul_le {A : H →ᴬ[ℝ] F} {f : F} {q_star : H}
    (hq_star : A q_star = f) (hinj : Function.Injective A.contLinear)
    (hcomp : IsCompactOperator A.contLinear) {α : ℝ} (hα_pos : 0 < α)
    (hα_le : α * quadLipConst A ≤ 1) (q₀ : H) :
    Tendsto (fun k ↦ ‖gradDescentIter A f α q₀ k - q_star‖ ^ 2) atTop (𝓝 0) := by
  obtain ⟨s, b, lam, hB, hlam_pos, hlam_le, _⟩ := exists_gramOp_hilbertBasis hinj hcomp
  have hr (x : s) : |1 - α * lam x| < 1 :=
    abs_lt.mpr ⟨by linarith [(mul_le_mul_of_nonneg_left (hlam_le x) hα_pos.le).trans hα_le],
      by linarith [mul_pos hα_pos (hlam_pos x)]⟩
  simp_rw [norm_gradDescentIter_sub_sq_eq_tsum hq_star b lam hB α q₀]
  exact tendsto_tsum_sq_mul_pow_zero (hasSum_repr_sq b (q₀ - q_star)).summable hr

/-- Strong convergence `gradDescentIter A f α q₀ k → q_star` for injective compact `A.contLinear`
with `0 < α` and `α * quadLipConst A ≤ 1`. -/
theorem tendsto_gradDescentIter_of_mul_le {A : H →ᴬ[ℝ] F} {f : F} {q_star : H}
    (hq_star : A q_star = f) (hinj : Function.Injective A.contLinear)
    (hcomp : IsCompactOperator A.contLinear) {α : ℝ} (hα_pos : 0 < α)
    (hα_le : α * quadLipConst A ≤ 1) (q₀ : H) :
    Tendsto (gradDescentIter A f α q₀) atTop (𝓝 q_star) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp
    (tendsto_norm_gradDescentIter_sub_sq_zero_of_mul_le hq_star hinj hcomp hα_pos hα_le q₀)
  rw [Real.sqrt_zero] at hsqrt; exact hsqrt.congr fun _ ↦ Real.sqrt_sq (norm_nonneg _)

/-- Squared-norm convergence `‖gradDescentIter A f α q₀ k - q_star‖ ^ 2 → 0` for injective
compact `A.contLinear` on nontrivial `H` with `0 < α ≤ 1 / quadLipConst A`. -/
theorem tendsto_norm_gradDescentIter_sub_sq_zero [Nontrivial H] {A : H →ᴬ[ℝ] F} {f : F}
    {q_star : H} (hq_star : A q_star = f) (hinj : Function.Injective A.contLinear)
    (hcomp : IsCompactOperator A.contLinear) {α : ℝ} (hα_pos : 0 < α)
    (hα_le : α ≤ 1 / quadLipConst A) (q₀ : H) :
    Tendsto (fun k ↦ ‖gradDescentIter A f α q₀ k - q_star‖ ^ 2) atTop (𝓝 0) :=
  tendsto_norm_gradDescentIter_sub_sq_zero_of_mul_le hq_star hinj hcomp hα_pos
    ((le_div_iff₀ (quadLipConst_pos_of_injective hinj)).mp hα_le) q₀

/-- Strong convergence `gradDescentIter A f α q₀ k → q_star` for injective compact `A.contLinear`
on nontrivial `H` with `0 < α ≤ 1 / quadLipConst A`. -/
theorem tendsto_gradDescentIter [Nontrivial H] {A : H →ᴬ[ℝ] F} {f : F} {q_star : H}
    (hq_star : A q_star = f) (hinj : Function.Injective A.contLinear)
    (hcomp : IsCompactOperator A.contLinear) {α : ℝ} (hα_pos : 0 < α)
    (hα_le : α ≤ 1 / quadLipConst A) (q₀ : H) :
    Tendsto (gradDescentIter A f α q₀) atTop (𝓝 q_star) :=
  tendsto_gradDescentIter_of_mul_le hq_star hinj hcomp hα_pos
    ((le_div_iff₀ (quadLipConst_pos_of_injective hinj)).mp hα_le) q₀

omit [CompleteSpace F] in
/-- For injective compact `A.contLinear`, `H` is finite-dimensional iff `A.contLinear` is
anti-Lipschitz. -/
theorem finiteDimensional_iff_exists_antilipschitz_of_isCompactOperator {A : H →ᴬ[ℝ] F}
    (hinj : Function.Injective A.contLinear) (hcomp : IsCompactOperator A.contLinear) :
    FiniteDimensional ℝ H ↔ ∃ K : ℝ≥0, AntilipschitzWith K A.contLinear := by
  refine ⟨fun _ ↦ ?_, fun ⟨K, hK⟩ ↦ ?_⟩
  · obtain ⟨K, _, hK⟩ := (A.contLinear : H →ₗ[ℝ] F).injective_iff_antilipschitz.mp hinj
    exact ⟨K, hK⟩
  · obtain ⟨C, hC_comp, hC_nhds⟩ := hcomp; exact .of_totallyBounded_nhds_zero ℝ hC_nhds
      ((hK.isClosedEmbedding A.contLinear.uniformContinuous).isCompact_preimage
        hC_comp).totallyBounded

omit [CompleteSpace F] in
/-- Hadamard ill-posedness equivalence for injective compact operators. -/
theorem not_finiteDimensional_iff_not_antilipschitz_of_isCompactOperator {A : H →ᴬ[ℝ] F}
    (hinj : Function.Injective A.contLinear) (hcomp : IsCompactOperator A.contLinear) :
    ¬ FiniteDimensional ℝ H ↔ ¬ ∃ K : ℝ≥0, AntilipschitzWith K A.contLinear :=
  not_congr (finiteDimensional_iff_exists_antilipschitz_of_isCompactOperator hinj hcomp)

/-- On infinite-dimensional `H`, injective compact `A.contLinear` admits an orthonormal sequence
`w : ℕ → H` of eigenvectors of `A.contLinear.gramOp` with strictly positive, strictly decreasing
eigenvalues `lam → 0`. -/
theorem exists_strictAnti_pos_eigenvalues_gramOp {A : H →ᴬ[ℝ] F}
    (hinj : Function.Injective A.contLinear) (hcomp : IsCompactOperator A.contLinear)
    (hinf : ¬ FiniteDimensional ℝ H) :
    ∃ (lam : ℕ → ℝ) (w : ℕ → H), StrictAnti lam ∧ (∀ n, 0 < lam n) ∧
      Tendsto lam atTop (𝓝 0) ∧ Orthonormal ℝ w ∧ ∀ n, A.contLinear.gramOp (w n) = lam n • w n := by
  obtain ⟨s, b, lam_s, hB, hpos, _, htend⟩ := exists_gramOp_hilbertBasis hinj hcomp
  have hs_inf : Infinite s := by
    by_contra hfin; have _ : Finite s := not_infinite_iff_finite.mp hfin
    let _ : Fintype s := Fintype.ofFinite s
    exact hinf (Module.Finite.of_basis b.toOrthonormalBasis.toBasis)
  let _ : Infinite s := hs_inf
  have haux (x : s) (n : ℕ) : ∃ y : s, lam_s y < min (lam_s x) (1 / ((n + 1 : ℕ) : ℝ)) :=
    (htend.eventually (Iio_mem_nhds (lt_min (hpos x) (by positivity)))).exists
  let idx (n : ℕ) : s := Nat.rec (Classical.arbitrary s) (fun k p ↦ (haux p k).choose) n
  have hstep (n : ℕ) : lam_s (idx (n + 1)) < min (lam_s (idx n)) (1 / ((n + 1 : ℕ) : ℝ)) :=
    (haux (idx n) n).choose_spec
  let lam (n : ℕ) : ℝ := lam_s (idx n)
  have hanti : StrictAnti lam :=
    strictAnti_nat_of_succ_lt fun n ↦ (hstep n).trans_le (min_le_left _ _)
  have htend_lam : Tendsto lam atTop (𝓝 0) := by
    rw [← tendsto_add_atTop_iff_nat 1]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun n ↦ (hpos (idx (n + 1))).le) fun n ↦ ?_
    simpa only [Nat.cast_add, Nat.cast_one] using (hstep n).le.trans (min_le_right _ _)
  exact ⟨lam, fun n ↦ b (idx n), hanti, fun n ↦ hpos (idx n), htend_lam,
    b.orthonormal.comp idx (Function.Injective.of_comp hanti.injective), fun n ↦ hB (idx n)⟩

end SpectralTheoryAndTheorem2

/-! ### 4. Arbitrarily Slow Convergence Across All Krylov Subspace Methods -/

/-- Vandermonde vector `(1, lam k, ..., lam k ^ (N - 1))ᵀ` in `EuclideanSpace ℝ (Fin N)`. -/
noncomputable def krylovVandermondeVec (lam : ℕ → ℝ) (N k : ℕ) : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 fun j : Fin N ↦ lam k ^ j.1
/-- Definition of `krylovVandermondeVec`. -/
theorem krylovVandermondeVec_def (lam : ℕ → ℝ) (N k : ℕ) :
    krylovVandermondeVec lam N k = WithLp.toLp 2 (fun j : Fin N ↦ lam k ^ j.1) := by rfl
@[simp, grind =] theorem ofLp_krylovVandermondeVec (lam : ℕ → ℝ) (N k : ℕ) (j : Fin N) :
    (krylovVandermondeVec lam N k).ofLp j = lam k ^ j.1 := by rfl

/-- Unperturbed `N`-mode Krylov quadratic error `Ψ(η; ∑_{n < N} ξ w_n)`. -/
noncomputable def krylovPsiBase (lam : ℕ → ℝ) (ε : ℝ) (N : ℕ) (η : EuclideanSpace ℝ (Fin N)) : ℝ :=
  ((1 - ε) / (2 * (N : ℝ))) * ∑ n : Fin N, (1 + ∑ i : Fin N, η.ofLp i * lam n.1 ^ (i.1 + 1)) ^ 2
/-- Definition of `krylovPsiBase`. -/
theorem krylovPsiBase_def (lam : ℕ → ℝ) (ε : ℝ) (N : ℕ) (η : EuclideanSpace ℝ (Fin N)) :
    krylovPsiBase lam ε N η = ((1 - ε) / (2 * (N : ℝ))) *
      ∑ n : Fin N, (1 + ∑ i : Fin N, η.ofLp i * lam n.1 ^ (i.1 + 1)) ^ 2 := by rfl

/-- Perturbed `(N + 1)`-mode Krylov quadratic error `Ψ` incorporating mode `M`. -/
noncomputable def krylovPsi (lam : ℕ → ℝ) (ε : ℝ) (N M : ℕ) (η : EuclideanSpace ℝ (Fin N)) : ℝ :=
  krylovPsiBase lam ε N η + ((1 + ε) / 2) * (1 + ∑ i : Fin N, η.ofLp i * lam M ^ (i.1 + 1)) ^ 2
/-- Definition of `krylovPsi`. -/
theorem krylovPsi_def (lam : ℕ → ℝ) (ε : ℝ) (N M : ℕ) (η : EuclideanSpace ℝ (Fin N)) :
    krylovPsi lam ε N M η = krylovPsiBase lam ε N η +
      ((1 + ε) / 2) * (1 + ∑ i : Fin N, η.ofLp i * lam M ^ (i.1 + 1)) ^ 2 := by rfl

/-- Unperturbed symmetric normal operator `∑ n, λ_n^2 x_n x_n^T` on `EuclideanSpace ℝ (Fin N)`. -/
noncomputable def krylovNormalOp (lam : ℕ → ℝ) (N : ℕ) :
    EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin N) where
  toFun y := ∑ n : Fin N, (lam n.1 ^ 2 * ⟪krylovVandermondeVec lam N n.1, y⟫_ℝ) •
    krylovVandermondeVec lam N n.1
  map_add' _ _ := by simp only [inner_add_right, mul_add, add_smul, Finset.sum_add_distrib]
  map_smul' _ _ := by
    simp only [real_inner_smul_right, RingHom.id_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [← mul_smul]; congr 1; ring
@[simp, grind =] theorem krylovNormalOp_apply (lam : ℕ → ℝ) (N : ℕ)
    (y : EuclideanSpace ℝ (Fin N)) : krylovNormalOp lam N y =
    ∑ n : Fin N, (lam n.1 ^ 2 * ⟪krylovVandermondeVec lam N n.1, y⟫_ℝ) •
      krylovVandermondeVec lam N n.1 := by rfl

private lemma inner_krylovNormalOp_left (lam : ℕ → ℝ) (N : ℕ) (y z : EuclideanSpace ℝ (Fin N)) :
    ⟪krylovNormalOp lam N y, z⟫_ℝ = ∑ n : Fin N, lam n.1 ^ 2 *
      ⟪krylovVandermondeVec lam N n.1, y⟫_ℝ * ⟪krylovVandermondeVec lam N n.1, z⟫_ℝ := by
  rw [krylovNormalOp_apply, sum_inner]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [real_inner_smul_left, mul_assoc]
private lemma sum_ofLp_mul_pow_succ (lam : ℕ → ℝ) (N k : ℕ) (η : EuclideanSpace ℝ (Fin N)) :
    ∑ i : Fin N, η.ofLp i * lam k ^ (i.1 + 1) = lam k * ⟪krylovVandermondeVec lam N k, η⟫_ℝ := by
  rw [PiLp.inner_apply, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by
    simp only [ofLp_krylovVandermondeVec, RCLike.inner_apply, conj_trivial, pow_succ]; ring
private lemma vandermonde_mulVec_ofLp (lam : ℕ → ℝ) (N : ℕ) (y : EuclideanSpace ℝ (Fin N)) :
    Matrix.vandermonde (fun n : Fin N ↦ lam n.1) *ᵥ y.ofLp =
      fun n : Fin N ↦ ⟪krylovVandermondeVec lam N n.1, y⟫_ℝ := by
  ext n; rw [Matrix.mulVec, dotProduct, PiLp.inner_apply]; exact Finset.sum_congr rfl fun _ _ ↦ by
    simp only [Matrix.vandermonde_apply, ofLp_krylovVandermondeVec, RCLike.inner_apply,
      conj_trivial]; ring
private lemma det_vandermonde_ne_zero {lam : ℕ → ℝ} (hanti : StrictAnti lam) (N : ℕ) :
    (Matrix.vandermonde fun n : Fin N ↦ lam n.1).det ≠ 0 :=
  Matrix.det_vandermonde_ne_zero_iff.mpr fun _ _ hij ↦ Fin.ext (hanti.injective hij)

/-- Linear independence of `n ↦ krylovVandermondeVec lam N n.1` for strictly decreasing `lam`. -/
theorem linearIndependent_krylovVandermondeVec {lam : ℕ → ℝ} (hanti : StrictAnti lam) (N : ℕ) :
    LinearIndependent ℝ (fun n : Fin N ↦ krylovVandermondeVec lam N n.1) := by
  rw [Fintype.linearIndependent_iff]; intro g hg
  have hdet : (Matrix.vandermonde (fun n : Fin N ↦ lam n.1))ᵀ.det ≠ 0 := by
    rw [Matrix.det_transpose]; exact det_vandermonde_ne_zero hanti N
  have hmul : (Matrix.vandermonde (fun n : Fin N ↦ lam n.1))ᵀ *ᵥ g = 0 := by
    ext j; have hj := congrArg (fun v : EuclideanSpace ℝ (Fin N) ↦ v.ofLp j) hg
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      ofLp_krylovVandermondeVec, WithLp.ofLp_zero, Pi.zero_apply] at hj
    simpa only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.vandermonde_apply,
      mul_comm (lam _ ^ _), Pi.zero_apply] using hj
  exact congrFun (Matrix.eq_zero_of_mulVec_eq_zero hdet hmul)

/-- Symmetry and positive semidefiniteness of `krylovNormalOp lam N`. -/
theorem isPositive_krylovNormalOp (lam : ℕ → ℝ) (N : ℕ) : (krylovNormalOp lam N).IsPositive := by
  rw [LinearMap.isPositive_iff]; refine ⟨fun y z ↦ ?_, fun y ↦ ?_⟩
  · rw [inner_krylovNormalOp_left, real_inner_comm (krylovNormalOp lam N z) y,
      inner_krylovNormalOp_left]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  · rw [inner_krylovNormalOp_left]; exact Finset.sum_nonneg fun n _ ↦ by
      nlinarith [sq_nonneg (lam n.1), mul_self_nonneg ⟪krylovVandermondeVec lam N n.1, y⟫_ℝ]

/-- Trivial kernel of `krylovNormalOp lam N` for strictly decreasing positive `lam`. -/
theorem ker_krylovNormalOp_eq_bot {lam : ℕ → ℝ} (hanti : StrictAnti lam)
    (hpos : ∀ k, 0 < lam k) (N : ℕ) : LinearMap.ker (krylovNormalOp lam N) = ⊥ := by
  rw [LinearMap.ker_eq_bot']; intro y hy
  have h0 : ⟪krylovNormalOp lam N y, y⟫_ℝ = 0 := by rw [hy, inner_zero_left]
  rw [inner_krylovNormalOp_left] at h0
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun n _ ↦ by
    nlinarith [sq_nonneg (lam n.1), mul_self_nonneg ⟪krylovVandermondeVec lam N n.1, y⟫_ℝ]).mp h0
  have hmul : Matrix.vandermonde (fun n : Fin N ↦ lam n.1) *ᵥ y.ofLp = 0 := by
    rw [vandermonde_mulVec_ofLp]; ext n; have hn := hterm n (Finset.mem_univ n)
    rw [mul_assoc, ← sq] at hn
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hn).resolve_left (sq_pos_of_pos (hpos n.1)).ne')
  exact PiLp.ext (congrFun
    (Matrix.eq_zero_of_mulVec_eq_zero (det_vandermonde_ne_zero hanti N) hmul))

private noncomputable def krylovPerturbOp (lam : ℕ → ℝ) (wM : ℝ) (N M : ℕ) :
    EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin N) where
  toFun y := (wM * lam M ^ 2 * ⟪krylovVandermondeVec lam N M, y⟫_ℝ) • krylovVandermondeVec lam N M
  map_add' _ _ := by simp only [inner_add_right, mul_add, add_smul]
  map_smul' _ _ := by simp only [real_inner_smul_right, RingHom.id_apply, ← mul_smul]; congr 1; ring

/-- Perturbation bound for `krylovPsi`: for `StrictAnti lam`, `0 < lam k`, `lam → 0`, `1 ≤ N`,
and `0 < ε < 1`, there exists `M ≥ N` such that `ε < krylovPsi lam ε N M η` for all `η`. -/
theorem exists_mode_forall_lt_krylovPsi {lam : ℕ → ℝ} (hanti : StrictAnti lam)
    (hpos : ∀ k, 0 < lam k) (htend : Tendsto lam atTop (𝓝 0)) {N : ℕ} (hN : 1 ≤ N) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ M : ℕ, N ≤ M ∧ ∀ η : EuclideanSpace ℝ (Fin N), ε < krylovPsi lam ε N M η := by
  obtain ⟨c, hc_pos, hc_le⟩ := (isPositive_krylovNormalOp lam N).exists_pos_mul_norm_sq_le_re_inner
    (ker_krylovNormalOp_eq_bot hanti hpos N)
  let V : Matrix (Fin N) (Fin N) ℝ := Matrix.vandermonde fun n : Fin N ↦ lam n.1
  obtain ⟨u_tilde, hu_tilde⟩ := (LinearMap.injective_iff_surjective.mp fun u v huv ↦ sub_eq_zero.mp
    (Matrix.eq_zero_of_mulVec_eq_zero (det_vandermonde_ne_zero hanti N)
      (by rw [← Matrix.mulVecLin_apply, map_sub, huv, sub_self]))) (fun n : Fin N ↦ -(1 / lam n.1))
  let η_tilde : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 u_tilde
  have hη_tilde_orth (n : Fin N) : lam n.1 * ⟪krylovVandermondeVec lam N n.1, η_tilde⟫_ℝ = -1 := by
    have hn : (V *ᵥ η_tilde.ofLp) n = -(1 / lam n.1) := congrFun hu_tilde n
    rw [vandermonde_mulVec_ofLp] at hn; dsimp only at hn; rw [hn]; field_simp [(hpos n.1).ne']
  have hPsiBase_tilde : krylovPsiBase lam ε N η_tilde = 0 := by
    rw [krylovPsiBase_def, Finset.sum_eq_zero fun n _ ↦ by
      rw [sum_ofLp_mul_pow_succ, hη_tilde_orth n]; ring, mul_zero]
  let b_vec : EuclideanSpace ℝ (Fin N) := -∑ n : Fin N, lam n.1 • krylovVandermondeVec lam N n.1
  have hL_tilde : krylovNormalOp lam N η_tilde = b_vec := by
    rw [krylovNormalOp_apply]; have hrew (n : Fin N) :
        (lam n.1 ^ 2 * ⟪krylovVandermondeVec lam N n.1, η_tilde⟫_ℝ) • krylovVandermondeVec lam N n.1
          = -(lam n.1 • krylovVandermondeVec lam N n.1) := by
      rw [show lam n.1 ^ 2 * ⟪krylovVandermondeVec lam N n.1, η_tilde⟫_ℝ = -lam n.1 by
        linear_combination lam n.1 * hη_tilde_orth n, neg_smul]
    simp_rw [hrew, Finset.sum_neg_distrib]; rfl
  let wM : ℝ := (N : ℝ) * ((1 + ε) / (1 - ε))
  have hwM_nn : 0 ≤ wM := by have := sub_pos.mpr hε1; positivity
  let L_pert (M : ℕ) := krylovNormalOp lam N + krylovPerturbOp lam wM N M
  have hL_pert_coercive (M : ℕ) (v : EuclideanSpace ℝ (Fin N)) :
      c * ‖v‖ ^ 2 ≤ ⟪L_pert M v, v⟫_ℝ := by
    rw [LinearMap.add_apply, inner_add_left]
    have hp : 0 ≤ ⟪krylovPerturbOp lam wM N M v, v⟫_ℝ := by
      change 0 ≤ ⟪(wM * lam M ^ 2 * _) • _, v⟫_ℝ; rw [real_inner_smul_left]
      nlinarith [mul_nonneg hwM_nn (sq_nonneg (lam M)),
        mul_self_nonneg ⟪krylovVandermondeVec lam N M, v⟫_ℝ]
    have hc_v : c * ‖v‖ ^ 2 ≤ ⟪krylovNormalOp lam N v, v⟫_ℝ := hc_le v; linarith
  have hL_pert_inj (M : ℕ) : Function.Injective (L_pert M) := fun u v huv ↦ by
    have hle := hL_pert_coercive M (u - v); rw [map_sub, huv, sub_self, inner_zero_left] at hle
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (sq_eq_zero_iff.mp
      (le_antisymm (nonpos_of_mul_nonpos_right hle hc_pos) (sq_nonneg _))).le (norm_nonneg _)))
  let δb (M : ℕ) : EuclideanSpace ℝ (Fin N) := -((wM * lam M) • krylovVandermondeVec lam N M)
  let η_hat (M : ℕ) : EuclideanSpace ℝ (Fin N) :=
    (LinearEquiv.ofInjectiveEndo (L_pert M) (hL_pert_inj M)).symm (b_vec + δb M)
  have hη_hat_eq (M : ℕ) : L_pert M (η_hat M) = b_vec + δb M :=
    LinearEquiv.apply_symm_apply (LinearEquiv.ofInjectiveEndo (L_pert M) (hL_pert_inj M)) _
  have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hη_hat_min (M : ℕ) (η : EuclideanSpace ℝ (Fin N)) :
      krylovPsi lam ε N M (η_hat M) ≤ krylovPsi lam ε N M η := by
    let d := η - η_hat M; let a (k : ℕ) : ℝ := lam k * ⟪krylovVandermondeVec lam N k, η_hat M⟫_ℝ
    let e (k : ℕ) : ℝ := lam k * ⟪krylovVandermondeVec lam N k, d⟫_ℝ
    have hinner_eq := congrArg (fun u ↦ ⟪u, d⟫_ℝ) (hη_hat_eq M)
    change ⟪krylovNormalOp lam N (η_hat M) + (wM * lam M ^ 2 * _) • _, d⟫_ℝ =
      ⟪b_vec + δb M, d⟫_ℝ at hinner_eq
    dsimp only [b_vec, δb] at hinner_eq; rw [inner_add_left, inner_add_left,
      inner_krylovNormalOp_left, real_inner_smul_left, inner_neg_left, inner_neg_left, sum_inner,
      real_inner_smul_left] at hinner_eq; simp_rw [real_inner_smul_left] at hinner_eq
    have h0' : (∑ n : Fin N, (1 + a n.1) * e n.1) + wM * (1 + a M) * e M = 0 := by
      have hsp : (∑ n : Fin N, (1 + a n.1) * e n.1) =
          (∑ n : Fin N, e n.1) + ∑ n : Fin N, a n.1 * e n.1 := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      have hae : (∑ n : Fin N, a n.1 * e n.1) = ∑ n : Fin N, lam n.1 ^ 2 *
          ⟪krylovVandermondeVec lam N n.1, η_hat M⟫_ℝ * ⟪krylovVandermondeVec lam N n.1, d⟫_ℝ :=
        Finset.sum_congr rfl fun _ _ ↦ by dsimp only [a, e]; ring
      have haM : wM * (1 + a M) * e M = wM * (lam M * ⟪krylovVandermondeVec lam N M, d⟫_ℝ) +
          wM * lam M ^ 2 * ⟪krylovVandermondeVec lam N M, η_hat M⟫_ℝ *
            ⟪krylovVandermondeVec lam N M, d⟫_ℝ := by dsimp only [a, e]; ring
      rw [hsp, hae, haM]; dsimp only [e]; linarith
    have hwM_mul : ((1 - ε) / (2 * (N : ℝ))) * wM = (1 + ε) / 2 := by
      dsimp only [wM]; field_simp [(sub_pos.mpr hε1).ne', hN_pos.ne']
    have hη_add (k : ℕ) : lam k * ⟪krylovVandermondeVec lam N k, η⟫_ℝ = a k + e k := by
      dsimp only [a, e]; rw [show η = η_hat M + d by simp [d], inner_add_right, mul_add]
    have ha_eq (k : ℕ) : lam k * ⟪krylovVandermondeVec lam N k, η_hat M⟫_ℝ = a k := rfl
    have hdiff : krylovPsi lam ε N M η - krylovPsi lam ε N M (η_hat M) =
        ((1 - ε) / (2 * (N : ℝ))) * (∑ n : Fin N, (e n.1) ^ 2) + ((1 + ε) / 2) * (e M) ^ 2 := by
      simp only [krylovPsi_def, krylovPsiBase_def, sum_ofLp_mul_pow_succ, hη_add, ha_eq]
      have hexp : (∑ n : Fin N, (1 + (a n.1 + e n.1)) ^ 2) = (∑ n : Fin N, (1 + a n.1) ^ 2) +
          2 * (∑ n : Fin N, (1 + a n.1) * e n.1) + ∑ n : Fin N, (e n.1) ^ 2 := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hexp, ← hwM_mul]; linear_combination 2 * ((1 - ε) / (2 * (N : ℝ))) * h0'
    have h1e : 0 ≤ 1 - ε := sub_nonneg.mpr hε1.le
    have hnn : 0 ≤ ((1 - ε) / (2 * (N : ℝ))) * (∑ n : Fin N, (e n.1) ^ 2) +
      ((1 + ε) / 2) * (e M) ^ 2 := by positivity
    linarith
  let x₀_vec : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 fun j : Fin N ↦ (0 : ℝ) ^ j.1
  have hx_tend : Tendsto (fun M ↦ krylovVandermondeVec lam N M) atTop (𝓝 x₀_vec) :=
    (((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin N ↦ ℝ)).symm.continuous.comp
      (continuous_pi fun j ↦ continuous_pow j.1)).tendsto 0).comp htend
  have hδb_tend : Tendsto δb atTop (𝓝 0) := by
    have hsc : Tendsto (fun M ↦ wM * lam M) atTop (𝓝 0) := by simpa using htend.const_mul wM
    simpa [δb] using (hsc.smul hx_tend).neg
  have hδL_tilde_tend : Tendsto (fun M ↦ krylovPerturbOp lam wM N M η_tilde) atTop (𝓝 0) := by
    have h1 : Tendsto (fun M ↦ wM * lam M ^ 2) atTop (𝓝 0) := by
      simpa using (htend.pow 2).const_mul wM
    have hsc : Tendsto (fun M ↦ wM * lam M ^ 2 * ⟪krylovVandermondeVec lam N M, η_tilde⟫_ℝ)
        atTop (𝓝 0) := by simpa using h1.mul (hx_tend.inner tendsto_const_nhds)
    simpa [krylovPerturbOp] using hsc.smul hx_tend
  have hη_hat_tend : Tendsto η_hat atTop (𝓝 η_tilde) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hrhs : Tendsto (fun M ↦ (1 / c) * ‖δb M - krylovPerturbOp lam wM N M η_tilde‖)
        atTop (𝓝 0) := by simpa using ((hδb_tend.sub hδL_tilde_tend).norm).const_mul (1 / c)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs
      (fun _ ↦ norm_nonneg _) fun M ↦ ?_
    have hres : L_pert M (η_hat M - η_tilde) = δb M - krylovPerturbOp lam wM N M η_tilde := by
      rw [map_sub, hη_hat_eq M, LinearMap.add_apply, hL_tilde]; abel
    rcases eq_or_ne (‖η_hat M - η_tilde‖) 0 with h0 | hne
    · rw [h0]; positivity
    · have hpos_d : 0 < ‖η_hat M - η_tilde‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
      have h1 := hL_pert_coercive M (η_hat M - η_tilde); rw [hres] at h1
      have h2 := h1.trans (real_inner_le_norm _ _)
      exact ((le_div_iff₀' hc_pos).mpr (by nlinarith)).trans_eq (one_div_mul_eq_div _ _).symm
  have htail_tend {u : ℕ → EuclideanSpace ℝ (Fin N)} (hu : Tendsto u atTop (𝓝 η_tilde)) :
      Tendsto (fun M ↦ ((1 + ε) / 2) * (1 + ∑ i : Fin N, (u M).ofLp i * lam M ^ (i.1 + 1)) ^ 2)
        atTop (𝓝 ((1 + ε) / 2)) := by
    simp_rw [sum_ofLp_mul_pow_succ]
    have h_in : Tendsto (fun M ↦ 1 + lam M * ⟪krylovVandermondeVec lam N M, u M⟫_ℝ) atTop (𝓝 1) :=
      by simpa using tendsto_const_nhds.add (htend.mul (hx_tend.inner hu))
    simpa using (h_in.pow 2).const_mul ((1 + ε) / 2)
  have hPsi_tilde_tend :
      Tendsto (fun M ↦ krylovPsi lam ε N M η_tilde) atTop (𝓝 ((1 + ε) / 2)) := by
    simp_rw [krylovPsi_def, hPsiBase_tilde, zero_add]; exact htail_tend tendsto_const_nhds
  have hΔ1 : Tendsto (fun M ↦ krylovPsiBase lam ε N (η_hat M)) atTop (𝓝 0) := by
    simp_rw [krylovPsiBase_def, sum_ofLp_mul_pow_succ]
    simpa only [mul_zero] using (tendsto_sum_seq_zero _ fun n _ ↦ by
      have ht : Tendsto (fun M ↦ 1 + lam n.1 * ⟪krylovVandermondeVec lam N n.1, η_hat M⟫_ℝ)
          atTop (𝓝 0) := by
        rw [show (0 : ℝ) = 1 + lam n.1 * ⟪krylovVandermondeVec lam N n.1, η_tilde⟫_ℝ by
          rw [hη_tilde_orth n]; ring]
        exact tendsto_const_nhds.add (((tendsto_const_nhds
          (x := krylovVandermondeVec lam N n.1)).inner hη_hat_tend).const_mul (lam n.1))
      simpa using ht.pow 2).const_mul ((1 - ε) / (2 * (N : ℝ)))
  have hdiff_tend : Tendsto
      (fun M ↦ krylovPsi lam ε N M (η_hat M) - krylovPsi lam ε N M η_tilde) atTop (𝓝 0) := by
    have hrew : (fun M ↦ krylovPsi lam ε N M (η_hat M) - krylovPsi lam ε N M η_tilde) =
        fun M ↦ krylovPsiBase lam ε N (η_hat M) +
          ((1 + ε) / 2) * (1 + ∑ i : Fin N, (η_hat M).ofLp i * lam M ^ (i.1 + 1)) ^ 2 -
          krylovPsi lam ε N M η_tilde := funext fun M ↦ by rw [krylovPsi_def]
    rw [hrew]; simpa using (hΔ1.add (htail_tend hη_hat_tend)).sub hPsi_tilde_tend
  have hPsi1_ev : ∀ᶠ M in atTop, (1 + 3 * ε) / 4 < krylovPsi lam ε N M η_tilde :=
    hPsi_tilde_tend.eventually (Ioi_mem_nhds (by linarith))
  have hPsi2_ev : ∀ᶠ M in atTop,
      |krylovPsi lam ε N M (η_hat M) - krylovPsi lam ε N M η_tilde| < (1 - ε) / 4 := by
    simpa [Real.dist_eq] using Metric.tendsto_nhds.mp hdiff_tend ((1 - ε) / 4) (by linarith)
  obtain ⟨M, hMN, hPsi1, hPsi2⟩ := ((eventually_ge_atTop N).and (hPsi1_ev.and hPsi2_ev)).exists
  refine ⟨M, hMN, fun η ↦ ?_⟩; have habs := (abs_lt.mp hPsi2).1
  exact (show ε < krylovPsi lam ε N M (η_hat M) by linarith).trans_le (hη_hat_min M η)

section SlowKrylovInitDefs

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma end_pow_eigenvector {B : H →L[ℝ] H} {u : H} {μ : ℝ} (hu : B u = μ • u) (k : ℕ) :
    (((B : Module.End ℝ H) ^ k) u) = (μ ^ k) • u := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hmul : (((B : Module.End ℝ H) ^ (k + 1)) u) = ((B : Module.End ℝ H) ^ k) (B u) :=
      by rw [pow_succ]; rfl
    rw [hmul, hu, map_smul, ih, smul_smul, pow_succ']
private lemma norm_sum_smul_sq_of_orthonormal {ι : Type*} [Fintype ι] {v : ι → H}
    (hv : Orthonormal ℝ v) (c : ι → ℝ) : ‖∑ i : ι, c i • v i‖ ^ 2 = ∑ i : ι, (c i) ^ 2 := by
  classical
  rw [← real_inner_self_eq_norm_sq, sum_inner]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hterm (j : ι) : ⟪c i • v i, c j • v j⟫_ℝ = if i = j then (c i) ^ 2 else 0 := by
    rw [real_inner_smul_left, real_inner_smul_right, orthonormal_iff_ite.mp hv i j]
    split_ifs with hij <;> [subst hij; skip] <;> ring
  rw [inner_sum]; simp [hterm]
private lemma orthonormal_option_fin {w : ℕ → H} (hw : Orthonormal ℝ w) {N M : ℕ} (hMN : N ≤ M) :
    Orthonormal ℝ (w ∘ fun o : Option (Fin N) ↦ Option.casesOn o M fun n ↦ n.1) := by
  refine hw.comp _ fun a b hab ↦ ?_; cases a <;> cases b
  · rfl
  · rename_i nb; exact absurd hab.symm (lt_of_lt_of_le nb.2 hMN).ne
  · rename_i na; exact absurd hab (lt_of_lt_of_le na.2 hMN).ne
  · exact congrArg some (Fin.ext hab)

/-- Candidate unit-distance initial iterate `q_star + ∑ ξ • w n + ξ_M • w M` placing fraction
`(1 + ε) / 2` of unit squared error on eigenvector mode `M`. -/
noncomputable def slowKrylovInit (q_star : H) (w : ℕ → H) (ε : ℝ) (N M : ℕ) : H :=
  q_star + (∑ n : Fin N, Real.sqrt ((1 - ε) / (2 * (N : ℝ))) • w n.1) +
    Real.sqrt ((1 + ε) / 2) • w M
/-- Definition of `slowKrylovInit`. -/
theorem slowKrylovInit_def (q_star : H) (w : ℕ → H) (ε : ℝ) (N M : ℕ) :
    slowKrylovInit q_star w ε N M = q_star +
      (∑ n : Fin N, Real.sqrt ((1 - ε) / (2 * (N : ℝ))) • w n.1) +
        Real.sqrt ((1 + ε) / 2) • w M := by rfl

/-- Normalization `‖slowKrylovInit q_star w ε N M - q_star‖ = 1` for orthonormal `w`, `0 < ε < 1`,
and `1 ≤ N ≤ M`. -/
theorem norm_slowKrylovInit_sub_eq_one {w : ℕ → H} (hw : Orthonormal ℝ w) (q_star : H)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {N M : ℕ} (hN : 1 ≤ N) (hMN : N ≤ M) :
    ‖slowKrylovInit q_star w ε N M - q_star‖ = 1 := by
  let coeff (o : Option (Fin N)) : ℝ :=
    Option.casesOn o (Real.sqrt ((1 + ε) / 2)) fun _ ↦ Real.sqrt ((1 - ε) / (2 * (N : ℝ)))
  have hsub : slowKrylovInit q_star w ε N M - q_star = ∑ o : Option (Fin N),
      coeff o • (w ∘ fun o : Option (Fin N) ↦ Option.casesOn o M fun n ↦ n.1) o := by
    rw [slowKrylovInit_def, Fintype.sum_option]; dsimp only [coeff, Function.comp_apply]; abel
  have hsq : ‖slowKrylovInit q_star w ε N M - q_star‖ ^ 2 = 1 := by
    rw [hsub, norm_sum_smul_sq_of_orthonormal (orthonormal_option_fin hw hMN) coeff,
      Fintype.sum_option]; dsimp only [coeff]
    rw [Real.sq_sqrt (by linarith), Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Real.sq_sqrt (div_nonneg (sub_nonneg.mpr hε1.le) (by positivity))]
    field_simp [(Nat.cast_pos.mpr hN).ne']; ring
  have hnn := norm_nonneg (slowKrylovInit q_star w ε N M - q_star)
  exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith)

/-- Squared-error identity for Krylov combinations starting from `slowKrylovInit`. -/
theorem norm_slowKrylovInit_krylov_sub_sq_eq_krylovPsi {B : H →L[ℝ] H} {lam : ℕ → ℝ} {w : ℕ → H}
    (hw : Orthonormal ℝ w) (hBw : ∀ k, B (w k) = lam k • w k) (q_star : H)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {N M : ℕ} (hMN : N ≤ M) (η : Fin N → ℝ) :
    ‖(slowKrylovInit q_star w ε N M - q_star) + ∑ i : Fin N, η i •
        (((B : Module.End ℝ H) ^ (i.1 + 1)) (slowKrylovInit q_star w ε N M - q_star))‖ ^ 2 =
      krylovPsi lam ε N M (WithLp.toLp 2 η) := by
  let ξ : ℝ := Real.sqrt ((1 - ε) / (2 * (N : ℝ))); let ξM : ℝ := Real.sqrt ((1 + ε) / 2)
  let coeff (o : Option (Fin N)) : ℝ := Option.casesOn o
    (ξM * (1 + ∑ i : Fin N, η i * lam M ^ (i.1 + 1)))
    fun n ↦ ξ * (1 + ∑ i : Fin N, η i * lam n.1 ^ (i.1 + 1))
  have hinit : slowKrylovInit q_star w ε N M - q_star =
      (∑ n : Fin N, ξ • w n.1) + ξM • w M := by rw [slowKrylovInit_def]; abel
  have hvec : (slowKrylovInit q_star w ε N M - q_star) + ∑ i : Fin N, η i •
      (((B : Module.End ℝ H) ^ (i.1 + 1)) (slowKrylovInit q_star w ε N M - q_star)) =
      ∑ o : Option (Fin N),
        coeff o • (w ∘ fun o : Option (Fin N) ↦ Option.casesOn o M fun n ↦ n.1) o := by
    rw [hinit]; have hp (i : Fin N) :
        η i • (((B : Module.End ℝ H) ^ (i.1 + 1)) ((∑ n : Fin N, ξ • w n.1) + ξM • w M)) =
          (∑ n : Fin N, (ξ * (η i * lam n.1 ^ (i.1 + 1))) • w n.1) +
            (ξM * (η i * lam M ^ (i.1 + 1))) • w M := by
      rw [map_add, map_sum, smul_add, Finset.smul_sum]; congr 1
      · exact Finset.sum_congr rfl fun n _ ↦ by
          rw [map_smul, end_pow_eigenvector (hBw n.1), smul_smul, smul_smul]; congr 1; ring
      · rw [map_smul, end_pow_eigenvector (hBw M), smul_smul, smul_smul]; congr 1; ring
    simp_rw [hp, Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun i n : Fin N ↦ (ξ * (η i * lam n.1 ^ (i.1 + 1))) • w n.1),
      Fintype.sum_option]; dsimp only [coeff, Function.comp_apply]
    have h1 : (∑ n : Fin N, ξ • w n.1) +
        (∑ x : Fin N, ∑ y : Fin N, (ξ * (η y * lam x.1 ^ (y.1 + 1))) • w x.1) =
        ∑ n : Fin N, (ξ * (1 + ∑ i : Fin N, η i * lam n.1 ^ (i.1 + 1))) • w n.1 := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by
        rw [← Finset.sum_smul, ← add_smul, mul_add, mul_one, Finset.mul_sum]
    have h2 : ξM • w M + (∑ x : Fin N, (ξM * (η x * lam M ^ (x.1 + 1))) • w M) =
        (ξM * (1 + ∑ i : Fin N, η i * lam M ^ (i.1 + 1))) • w M := by
      rw [← Finset.sum_smul, ← add_smul, mul_add, mul_one, Finset.mul_sum]
    rw [← h1, ← h2]; abel
  rw [hvec, norm_sum_smul_sq_of_orthonormal (orthonormal_option_fin hw hMN) coeff,
    Fintype.sum_option, krylovPsi_def, krylovPsiBase_def]; dsimp only [coeff, ξ, ξM]
  rw [mul_pow, Real.sq_sqrt (by linarith), add_comm]; congr 1; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [mul_pow, Real.sq_sqrt (div_nonneg (sub_nonneg.mpr hε1.le) (by positivity))]

end SlowKrylovInitDefs

section Theorem6SlowKrylov

variable {H F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- Coordinate characterization of `quadKrylovSubspace A f q₀ N` in terms of powers of
`A.contLinear.gramOp` applied to `q₀ - q_star`. -/
theorem mem_quadKrylovSubspace_iff_exists_sum {A : H →ᴬ[ℝ] F} {f : F} {q_star : H}
    (hq_star : A q_star = f) (q₀ : H) (N : ℕ) (v : H) :
    v ∈ quadKrylovSubspace A f q₀ N ↔ ∃ η : Fin N → ℝ, v = ∑ i : Fin N,
      η i • (((A.contLinear.gramOp : Module.End ℝ H) ^ (i.1 + 1)) (q₀ - q_star)) := by
  have hpow_g (j : ℕ) : (((A.contLinear.gramOp : Module.End ℝ H) ^ j)
      (gradient (quadMisfit A f) q₀)) =
      (((A.contLinear.gramOp : Module.End ℝ H) ^ (j + 1)) (q₀ - q_star)) := by
    rw [gradient_quadMisfit_eq_gramOp_sub hq_star, pow_succ]; rfl
  refine ⟨fun hv ↦ ?_, fun ⟨η, hη⟩ ↦ ?_⟩
  · rw [quadKrylovSubspace_def, Module.End.mem_krylovSubspace_iff_exists_degreeLT] at hv
    obtain ⟨p, hp_deg, rfl⟩ := hv; rcases eq_or_ne p 0 with rfl | hp0
    · exact ⟨0, by simp⟩
    · refine ⟨fun i ↦ p.coeff i.1, ?_⟩
      have hp_sum : p = ∑ i ∈ Finset.range N, Polynomial.monomial i (p.coeff i) :=
        Polynomial.as_sum_range' p N
          ((Polynomial.natDegree_lt_iff_degree_lt hp0).mpr (Polynomial.mem_degreeLT.mp hp_deg))
      conv_lhs => rw [hp_sum]
      rw [map_sum, LinearMap.sum_apply, ← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun i _ ↦ by
        simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
          one_mul, LinearMap.smul_apply, hpow_g]
  · rw [hη]; refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ (η i) ?_
    rw [← hpow_g i.1]; exact pow_gramOp_gradient_mem_quadKrylovSubspace A f q₀ i.2

/-- Polynomial error representation for `q - q₀ ∈ quadKrylovSubspace A f q₀ N`. -/
theorem exists_sum_pow_gramOp_of_mem_quadKrylovSubspace {A : H →ᴬ[ℝ] F} {f : F} {q_star q₀ q : H}
    {N : ℕ} (hq_star : A q_star = f) (hq : q - q₀ ∈ quadKrylovSubspace A f q₀ N) :
    ∃ η : Fin N → ℝ, q - q_star = (q₀ - q_star) +
      ∑ i : Fin N, η i • (((A.contLinear.gramOp : Module.End ℝ H) ^ (i.1 + 1)) (q₀ - q_star)) := by
  obtain ⟨η, hη⟩ := (mem_quadKrylovSubspace_iff_exists_sum hq_star q₀ N (q - q₀)).mp hq
  exact ⟨η, by rw [← hη]; abel⟩

/-- Non-uniformity of Krylov convergence in infinite dimensions: for injective compact
`A.contLinear` on infinite-dimensional `H`, every `ε ∈ (0, 1)`, and every `N : ℕ`, there exists
`q₀ : H` with `‖q₀ - q_star‖ = 1` such that every `N`-step Krylov iterate `q` satisfies
`ε < ‖q - q_star‖ ^ 2`. -/
theorem exists_init_norm_sub_eq_one_forall_mem_quadKrylovSubspace_lt_norm_sub_sq {A : H →ᴬ[ℝ] F}
    {f : F} {q_star : H} (hq_star : A q_star = f) (hinj : Function.Injective A.contLinear)
    (hcomp : IsCompactOperator A.contLinear) (hinf : ¬ FiniteDimensional ℝ H)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (N : ℕ) : ∃ q₀ : H, ‖q₀ - q_star‖ = 1 ∧
      ∀ q : H, q - q₀ ∈ quadKrylovSubspace A f q₀ N → ε < ‖q - q_star‖ ^ 2 := by
  obtain ⟨lam, w, hanti, hpos, htend, hw, hBw⟩ :=
    exists_strictAnti_pos_eigenvalues_gramOp hinj hcomp hinf
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · refine ⟨q_star + w 0, by rw [add_sub_cancel_left]; exact hw.1 0, fun q hq ↦ ?_⟩
    rw [quadKrylovSubspace_zero, Submodule.mem_bot, sub_eq_zero] at hq
    rw [hq, add_sub_cancel_left, hw.1 0, one_pow]; exact hε1
  · obtain ⟨M, hMN, hPsi⟩ := exists_mode_forall_lt_krylovPsi hanti hpos htend hN hε0 hε1
    refine ⟨slowKrylovInit q_star w ε N M,
      norm_slowKrylovInit_sub_eq_one hw q_star hε0 hε1 hN hMN, fun q hq ↦ ?_⟩
    obtain ⟨η, hη⟩ := exists_sum_pow_gramOp_of_mem_quadKrylovSubspace hq_star hq
    rw [hη, norm_slowKrylovInit_krylov_sub_sq_eq_krylovPsi hw hBw q_star hε0 hε1 hMN η]
    exact hPsi (WithLp.toLp 2 η)

/-- Hadamard ill-posedness form of Krylov non-uniform convergence: for injective compact
`A.contLinear` that is not anti-Lipschitz, `0 < ε < 1`, and `N : ℕ`, there exists `q₀` at unit
distance from `q_star` with `ε < ‖q - q_star‖ ^ 2` for every `N`-step Krylov iterate `q`. -/
theorem exists_init_forall_mem_quadKrylovSubspace_lt_norm_sub_sq_of_not_antilipschitz
    {A : H →ᴬ[ℝ] F} {f : F} {q_star : H} (hq_star : A q_star = f)
    (hinj : Function.Injective A.contLinear) (hcomp : IsCompactOperator A.contLinear)
    (hill : ¬ ∃ K : ℝ≥0, AntilipschitzWith K A.contLinear) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (N : ℕ) : ∃ q₀ : H, ‖q₀ - q_star‖ = 1 ∧
      ∀ q : H, q - q₀ ∈ quadKrylovSubspace A f q₀ N → ε < ‖q - q_star‖ ^ 2 :=
  exists_init_norm_sub_eq_one_forall_mem_quadKrylovSubspace_lt_norm_sub_sq hq_star hinj hcomp
    ((not_finiteDimensional_iff_not_antilipschitz_of_isCompactOperator hinj hcomp).mpr hill) hε0
    hε1 N

/-- Corollary for constant-step gradient descent on infinite-dimensional `H`. -/
theorem exists_init_norm_sub_eq_one_lt_norm_gradDescentIter_sub_sq {A : H →ᴬ[ℝ] F} {f : F}
    {q_star : H} (hq_star : A q_star = f) (hinj : Function.Injective A.contLinear)
    (hcomp : IsCompactOperator A.contLinear) (hinf : ¬ FiniteDimensional ℝ H)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (N : ℕ) :
    ∃ q₀ : H, ‖q₀ - q_star‖ = 1 ∧ ∀ α : ℝ, ε < ‖gradDescentIter A f α q₀ N - q_star‖ ^ 2 := by
  obtain ⟨q₀, hnorm, hkrylov⟩ :=
    exists_init_norm_sub_eq_one_forall_mem_quadKrylovSubspace_lt_norm_sub_sq hq_star hinj hcomp
      hinf hε0 hε1 N
  exact ⟨q₀, hnorm, fun α ↦ hkrylov _ (gradDescentIter_sub_mem_quadKrylovSubspace A f α q₀ N)⟩

/-- Hadamard ill-posedness form of `exists_init_norm_sub_eq_one_lt_norm_gradDescentIter_sub_sq`. -/
theorem exists_init_lt_norm_gradDescentIter_sub_sq_of_not_antilipschitz
    {A : H →ᴬ[ℝ] F} {f : F} {q_star : H} (hq_star : A q_star = f)
    (hinj : Function.Injective A.contLinear) (hcomp : IsCompactOperator A.contLinear)
    (hill : ¬ ∃ K : ℝ≥0, AntilipschitzWith K A.contLinear) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (N : ℕ) : ∃ q₀ : H, ‖q₀ - q_star‖ = 1 ∧
      ∀ α : ℝ, ε < ‖gradDescentIter A f α q₀ N - q_star‖ ^ 2 :=
  exists_init_norm_sub_eq_one_lt_norm_gradDescentIter_sub_sq hq_star hinj hcomp
    ((not_finiteDimensional_iff_not_antilipschitz_of_isCompactOperator hinj hcomp).mpr hill) hε0
    hε1 N

end Theorem6SlowKrylov

end Papers.arxiv_2506_04866
