/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fei Xu, "Effective approximations for
   Hartree-Fock exchange potential", arXiv:2509.00733 (v1), https://arxiv.org/abs/2509.00733v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SpectralPseudoinverse
public import Mathlib.Analysis.Matrix.Spectrum
public import Papers.arxiv_2509_00733.Defs

import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.LinearAlgebra.LinearIndependent.Defs

/-!
# Generalized Approximate Fock Exchange Operators and Specializations

Main theorems of Section 2.1–2.2 of Xu (`arXiv:2509.00733v1`), proving Hermitian symmetry,
occupied-orbital exactness, necessity under linear independence, the PBE0 hybrid-functional
scaling remark, and the four special parameter choices (`A₁₁ = 0`, `A₁₁ = I`, `A₁₁ = M⁻¹`, and
spectral pseudoinverse `A₁₁ = Uᴴ Λ⁺ U`).

## Main declarations

* `Papers.arxiv_2509_00733.isSelfAdjoint_approxExchangeOp_of_isHermitian`,
  `Papers.arxiv_2509_00733.approxExchangeKernel_conj_swap`: Hermiticity of the operator and
  kernel for any Hermitian `2N_e × 2N_e` coefficient matrix `A`.
* `Papers.arxiv_2509_00733.approxExchangeOp_apply_orbital`,
  `Papers.arxiv_2509_00733.approxExchangeOp_apply_orbital_iff_block_eq`: reduction of occupied
  orbital consistency to `A₁₁ * M + A₁₂ = 1` and `A₂₁ * M + A₂₂ = 0`.
* `Papers.arxiv_2509_00733.isHermitian_canonicalBlockMatrix`,
  `Papers.arxiv_2509_00733.generalized_approxExchange_hermitian_and_consistent`: main theorem
  establishing Hermiticity, exactness on all occupied orbitals and their span, and the
  four-term expansion for any Hermitian `A₁₁`.
* `Papers.arxiv_2509_00733.pbe0_hybrid_approxExchange`: PBE0 hybrid functional `1/4` exchange
  scaling and energy preservation.
* `Papers.arxiv_2509_00733.approxExchangeOp_case1_zero`,
  `Papers.arxiv_2509_00733.approxExchangeOp_case2_one`,
  `Papers.arxiv_2509_00733.approxExchangeOp_case3_inv`,
  `Papers.arxiv_2509_00733.approxExchangeOp_case4_spectral`: the four explicit operator
  specializations.

## Source correspondence

* `Hartree-Fock-Projecct-arxiv2.tex` (`arXiv:2509.00733v1`),
  Remark 2.1, Section 2.2, and Remark 2.2.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2509_00733

section HermiticityAndConsistency

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- If the `2N_e × 2N_e` coefficient matrix `A` is Hermitian, then the approximate exchange
operator `approxExchangeOp W φ A` is self-adjoint. -/
theorem isSelfAdjoint_approxExchangeOp_of_isHermitian [CompleteSpace H] [Fintype ι]
    (W φ : ι → H) {A : Matrix (ι ⊕ ι) (ι ⊕ ι) 𝕜} (hA : A.IsHermitian) :
    IsSelfAdjoint (approxExchangeOp (𝕜 := 𝕜) W φ A) := by
  rw [isSelfAdjoint_iff, approxExchangeOp_def, ContinuousLinearMap.star_eq_adjoint, map_sum]
  simp only [map_sum, map_smulₛₗ, InnerProductSpace.adjoint_rankOne]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
  congr 1
  exact hA.apply α β

/-- If the `2N_e × 2N_e` coefficient matrix `A` is Hermitian, then the spatial integral kernel
`approxExchangeKernel W φ A` satisfies `Ṽ_x(r, r') = conj (Ṽ_x(r', r))`. -/
theorem approxExchangeKernel_conj_swap {ι : Type*} [Fintype ι]
    (W φ : ι → SpatialPoint → ℂ) {A : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ} (hA : A.IsHermitian)
    (r r' : SpatialPoint) :
    approxExchangeKernel W φ A r r' = starRingEnd ℂ (approxExchangeKernel W φ A r' r) := by
  rw [approxExchangeKernel_def, approxExchangeKernel_def, map_sum]
  simp only [map_sum, map_mul, starRingEnd_self_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
  have hAB : starRingEnd ℂ (A β α) = A α β := hA.apply α β
  rw [← hAB]
  simp only [starRingEnd_self_apply]
  ring

/-- Action of `approxExchangeOp` with block matrix `fromBlocks B₁₁ B₁₂ B₂₁ B₂₂` on an
orthonormal occupied orbital `φ l`. -/
theorem approxExchangeOp_apply_orbital [Fintype ι] {V_x : H →L[𝕜] H} {φ : ι → H}
    (hφ : Orthonormal 𝕜 φ) (B₁₁ B₁₂ B₂₁ B₂₂ : Matrix ι ι 𝕜) (l : ι) :
    approxExchangeOp (𝕜 := 𝕜) (orbitAction V_x φ) φ (Matrix.fromBlocks B₁₁ B₁₂ B₂₁ B₂₂) (φ l) =
      (∑ i : ι, (B₁₁ * exchangeGramMatrix V_x φ + B₁₂) i l • orbitAction V_x φ i) +
      (∑ i : ι, (B₂₁ * exchangeGramMatrix V_x φ + B₂₂) i l • φ i) := by
  classical
  rw [approxExchangeOp_fromBlocks]
  simp only [add_apply, sum_apply, smul_apply, InnerProductSpace.rankOne_apply]
  have horth : ∀ j : ι, ⟪φ j, φ l⟫_𝕜 = if j = l then 1 else 0 := by
    rw [orthonormal_iff_ite] at hφ
    exact fun j ↦ hφ j l
  have h11 : (∑ i : ι, ∑ j : ι,
      B₁₁ i j • (⟪orbitAction V_x φ j, φ l⟫_𝕜 • orbitAction V_x φ i)) =
      ∑ i : ι, (B₁₁ * exchangeGramMatrix V_x φ) i l • orbitAction V_x φ i := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Matrix.mul_apply, exchangeGramMatrix_apply, orbitAction_apply, Finset.sum_smul,
      smul_smul]
  have h12 : (∑ i : ι, ∑ j : ι, B₁₂ i j • (⟪φ j, φ l⟫_𝕜 • orbitAction V_x φ i)) =
      ∑ i : ι, B₁₂ i l • orbitAction V_x φ i := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [horth]
  have h21 : (∑ i : ι, ∑ j : ι, B₂₁ i j • (⟪orbitAction V_x φ j, φ l⟫_𝕜 • φ i)) =
      ∑ i : ι, (B₂₁ * exchangeGramMatrix V_x φ) i l • φ i := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Matrix.mul_apply, exchangeGramMatrix_apply, orbitAction_apply, Finset.sum_smul,
      smul_smul]
  have h22 : (∑ i : ι, ∑ j : ι, B₂₂ i j • (⟪φ j, φ l⟫_𝕜 • φ i)) =
      ∑ i : ι, B₂₂ i l • φ i := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [horth]
  rw [h11, h12, h21, h22]
  simp only [Matrix.add_apply, add_smul, Finset.sum_add_distrib]
  abel

/-- When the combined family `Sum.elim (V_x ∘ φ) φ` is linearly independent and `φ` is
orthonormal, occupied orbital consistency holds if and only if the block equations
`B₁₁ * M + B₁₂ = 1` and `B₂₁ * M + B₂₂ = 0` hold. -/
theorem approxExchangeOp_apply_orbital_iff_block_eq [Fintype ι] [DecidableEq ι]
    {V_x : H →L[𝕜] H} {φ : ι → H} (hφ : Orthonormal 𝕜 φ)
    (hli : LinearIndependent 𝕜 (Sum.elim (orbitAction V_x φ) φ))
    (B₁₁ B₁₂ B₂₁ B₂₂ : Matrix ι ι 𝕜) :
    (∀ l : ι, approxExchangeOp (𝕜 := 𝕜) (orbitAction V_x φ) φ
      (Matrix.fromBlocks B₁₁ B₁₂ B₂₁ B₂₂) (φ l) = orbitAction V_x φ l) ↔
      B₁₁ * exchangeGramMatrix V_x φ + B₁₂ = 1 ∧
      B₂₁ * exchangeGramMatrix V_x φ + B₂₂ = 0 := by
  let M := exchangeGramMatrix V_x φ
  constructor
  · intro hcons
    have hcoeff : ∀ l : ι,
        (∀ i : ι, (B₁₁ * M + B₁₂) i l - (if i = l then 1 else 0) = 0) ∧
        (∀ i : ι, (B₂₁ * M + B₂₂) i l = 0) := by
      intro l
      have hl := hcons l
      rw [approxExchangeOp_apply_orbital hφ] at hl
      have hsum : ∑ α : ι ⊕ ι,
          Sum.elim (fun i ↦ (B₁₁ * M + B₁₂) i l - (if i = l then 1 else 0))
            (fun i ↦ (B₂₁ * M + B₂₂) i l) α •
            Sum.elim (orbitAction V_x φ) φ α = 0 := by
        rw [Fintype.sum_sum_type]
        simp only [Sum.elim_inl, Sum.elim_inr, sub_smul, Finset.sum_sub_distrib, ite_smul,
          one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        rw [add_comm (∑ x : ι, (B₁₁ * M + B₁₂) x l • orbitAction V_x φ x -
          orbitAction V_x φ l), ← add_sub_assoc, add_comm (∑ x : ι, (B₂₁ * M + B₂₂) x l • φ x),
          hl, sub_self]
      have hzero := Fintype.linearIndependent_iff.mp hli _ hsum
      exact ⟨fun i ↦ by simpa using hzero (Sum.inl i), fun i ↦ by simpa using hzero (Sum.inr i)⟩
    refine ⟨Matrix.ext fun i l ↦ sub_eq_zero.mp ((hcoeff l).1 i),
      Matrix.ext fun i l ↦ (hcoeff l).2 i⟩
  · rintro ⟨h1, h2⟩ l
    rw [approxExchangeOp_apply_orbital hφ, h1, h2]
    simp [Matrix.one_apply]

private lemma conjTranspose_one_sub_mul_of_isHermitian [Fintype ι] [DecidableEq ι]
    {M A₁₁ : Matrix ι ι 𝕜} (hM : M.IsHermitian) (hA : A₁₁.IsHermitian) :
    (1 - A₁₁ * M)ᴴ = 1 - M * A₁₁ := by
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_mul, hM.eq, hA.eq]

private lemma isHermitian_quad_sub_of_isHermitian [Fintype ι]
    {M A₁₁ : Matrix ι ι 𝕜} (hM : M.IsHermitian) (hA : A₁₁.IsHermitian) :
    (M * A₁₁ * M - M).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_mul, hM.eq, hA.eq, Matrix.mul_assoc]

/-- For any Hermitian `M` and Hermitian `A₁₁`, the `2N_e × 2N_e` matrix `canonicalBlockMatrix M A₁₁`
is Hermitian. -/
theorem isHermitian_canonicalBlockMatrix [Fintype ι] [DecidableEq ι]
    {M A₁₁ : Matrix ι ι 𝕜} (hM : M.IsHermitian) (hA : A₁₁.IsHermitian) :
    (canonicalBlockMatrix M A₁₁).IsHermitian := by
  rw [canonicalBlockMatrix_def, ansatzBlockMatrix_def]
  exact Matrix.IsHermitian.fromBlocks hA rfl (isHermitian_quad_sub_of_isHermitian hM hA)

/-- **Generalized Approximate Fock Exchange Theorem**: for any self-adjoint exchange operator
`V_x`, orthonormal occupied orbitals `φ : ι → H`, and arbitrary Hermitian matrix `A₁₁`, the
operator `Ṽ_x = approxExchangeOp (orbitAction V_x φ) φ (canonicalBlockMatrix M A₁₁)` is:
1. Self-adjoint;
2. Exact on every occupied orbital `φ l` (`Ṽ_x φ l = V_x φ l`);
3. Exact on the entire occupied subspace `Submodule.span 𝕜 (Set.range φ)`;
4. Equal to the explicit four-term decomposition in terms of `A₁₁`, `1 - A₁₁ * M`,
   `1 - M * A₁₁`, and `M * A₁₁ * M - M`. -/
theorem generalized_approxExchange_hermitian_and_consistent [CompleteSpace H] [Fintype ι]
    [DecidableEq ι] {V_x : H →L[𝕜] H} (hV : IsSelfAdjoint V_x) {φ : ι → H}
    (hφ : Orthonormal 𝕜 φ) {A₁₁ : Matrix ι ι 𝕜} (hA : A₁₁.IsHermitian) :
    let W := orbitAction V_x φ
    let M := exchangeGramMatrix V_x φ
    let Vtilde := approxExchangeOp (𝕜 := 𝕜) W φ (canonicalBlockMatrix M A₁₁)
    IsSelfAdjoint Vtilde ∧
    (∀ l : ι, Vtilde (φ l) = V_x (φ l)) ∧
    (∀ ψ ∈ Submodule.span 𝕜 (Set.range φ), Vtilde ψ = V_x ψ) ∧
    Vtilde =
      (∑ i : ι, ∑ j : ι, A₁₁ i j • InnerProductSpace.rankOne 𝕜 (W i) (W j)) +
      (∑ i : ι, ∑ j : ι, (1 - A₁₁ * M) i j • InnerProductSpace.rankOne 𝕜 (W i) (φ j)) +
      (∑ i : ι, ∑ j : ι, (1 - M * A₁₁) i j • InnerProductSpace.rankOne 𝕜 (φ i) (W j)) +
      (∑ i : ι, ∑ j : ι, (M * A₁₁ * M - M) i j • InnerProductSpace.rankOne 𝕜 (φ i) (φ j)) := by
  intro W M Vtilde
  have hM : M.IsHermitian := isHermitian_exchangeGramMatrix hV φ
  have hcanon : (canonicalBlockMatrix M A₁₁).IsHermitian :=
    isHermitian_canonicalBlockMatrix hM hA
  have hsa : IsSelfAdjoint Vtilde :=
    isSelfAdjoint_approxExchangeOp_of_isHermitian W φ hcanon
  have horb : ∀ l : ι, Vtilde (φ l) = V_x (φ l) := by
    intro l
    have hblk : canonicalBlockMatrix M A₁₁ =
        Matrix.fromBlocks A₁₁ (1 - A₁₁ * M) (1 - A₁₁ * M)ᴴ (M * A₁₁ * M - M) := by
      rw [canonicalBlockMatrix_def, ansatzBlockMatrix_def]
    change approxExchangeOp (𝕜 := 𝕜) W φ (canonicalBlockMatrix M A₁₁) (φ l) = V_x (φ l)
    rw [hblk, approxExchangeOp_apply_orbital hφ]
    have h1 : A₁₁ * M + (1 - A₁₁ * M) = 1 := add_sub_cancel _ _
    have h2 : (1 - A₁₁ * M)ᴴ * M + (M * A₁₁ * M - M) = 0 := by
      rw [conjTranspose_one_sub_mul_of_isHermitian hM hA, sub_mul, one_mul, Matrix.mul_assoc]
      abel
    rw [h1, h2]
    simp [Matrix.one_apply]
  have hspan : ∀ ψ ∈ Submodule.span 𝕜 (Set.range φ), Vtilde ψ = V_x ψ := by
    intro ψ hψ
    induction hψ using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨l, rfl⟩
      exact horb l
    | zero => simp
    | add x y _ _ hx hy => simp [hx, hy]
    | smul c x _ hx => simp [hx]
  have hexp : Vtilde =
      (∑ i : ι, ∑ j : ι, A₁₁ i j • InnerProductSpace.rankOne 𝕜 (W i) (W j)) +
      (∑ i : ι, ∑ j : ι, (1 - A₁₁ * M) i j • InnerProductSpace.rankOne 𝕜 (W i) (φ j)) +
      (∑ i : ι, ∑ j : ι, (1 - M * A₁₁) i j • InnerProductSpace.rankOne 𝕜 (φ i) (W j)) +
      (∑ i : ι, ∑ j : ι, (M * A₁₁ * M - M) i j • InnerProductSpace.rankOne 𝕜 (φ i) (φ j)) := by
    change approxExchangeOp (𝕜 := 𝕜) W φ (canonicalBlockMatrix M A₁₁) = _
    rw [canonicalBlockMatrix_def, ansatzBlockMatrix_def, approxExchangeOp_fromBlocks,
      conjTranspose_one_sub_mul_of_isHermitian hM hA]
  exact ⟨hsa, horb, hspan, hexp⟩

/-- **PBE0 Hybrid Functional Compatibility (Remark 2.1)**: scaling `Vtilde` by `1/4` preserves
self-adjointness, reproduces `(1/4) • V_x` on all occupied orbitals and their span, and preserves
the `(1/4) E_x^{HF}` exchange energy contribution in PBE0 hybrid DFT calculations. -/
theorem pbe0_hybrid_approxExchange [CompleteSpace H] [Fintype ι] [DecidableEq ι]
    {V_x : H →L[𝕜] H} (hV : IsSelfAdjoint V_x) {φ : ι → H} (hφ : Orthonormal 𝕜 φ)
    {A₁₁ : Matrix ι ι 𝕜} (hA : A₁₁.IsHermitian) :
    let Vtilde := approxExchangeOp (𝕜 := 𝕜) (orbitAction V_x φ) φ
      (canonicalBlockMatrix (exchangeGramMatrix V_x φ) A₁₁)
    let w : 𝕜 := ((4 : ℝ)⁻¹ : 𝕜)
    IsSelfAdjoint (w • Vtilde) ∧
    (∀ l : ι, (w • Vtilde) (φ l) = (w • V_x) (φ l)) ∧
    (∀ ψ ∈ Submodule.span 𝕜 (Set.range φ), (w • Vtilde) ψ = (w • V_x) ψ) ∧
    (w * (((2 : ℝ)⁻¹ : 𝕜) * ∑ l : ι, ⟪φ l, Vtilde (φ l)⟫_𝕜) =
      w * (((2 : ℝ)⁻¹ : 𝕜) * ∑ l : ι, ⟪φ l, V_x (φ l)⟫_𝕜)) := by
  intro Vtilde w
  obtain ⟨hsa, horb, hspan, _⟩ := generalized_approxExchange_hermitian_and_consistent hV hφ hA
  refine ⟨?_, fun l ↦ by dsimp only [Vtilde]; simp only [smul_apply, horb l],
    fun ψ hψ ↦ by dsimp only [Vtilde]; simp only [smul_apply, hspan ψ hψ], ?_⟩
  · rw [isSelfAdjoint_iff, star_smul, isSelfAdjoint_iff.mp hsa]
    congr 1
    simp [w, RCLike.star_def]
  · congr 2
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [horb l]

end HermiticityAndConsistency

section SpecialCases

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- **Case 1 (`A₁₁ = 0`)**: setting `A₁₁ = 0` yields the rank-`≤ 2N_e` Hermitian operator
`∑ i, rankOne 𝕜 w_i φ_i + ∑ i, rankOne 𝕜 φ_i w_i - ∑ i j, M_{ij} rankOne 𝕜 φ_i φ_j`. -/
theorem approxExchangeOp_case1_zero [CompleteSpace H] [Fintype ι] [DecidableEq ι]
    {V_x : H →L[𝕜] H} (hV : IsSelfAdjoint V_x) {φ : ι → H} (hφ : Orthonormal 𝕜 φ) :
    let W := orbitAction V_x φ
    let M := exchangeGramMatrix V_x φ
    let Vtilde := approxExchangeOp (𝕜 := 𝕜) W φ (canonicalBlockMatrix M 0)
    IsSelfAdjoint Vtilde ∧
    (∀ l : ι, Vtilde (φ l) = V_x (φ l)) ∧
    Vtilde =
      (∑ i : ι, InnerProductSpace.rankOne 𝕜 (W i) (φ i)) +
      (∑ i : ι, InnerProductSpace.rankOne 𝕜 (φ i) (W i)) -
      (∑ i : ι, ∑ j : ι, M i j • InnerProductSpace.rankOne 𝕜 (φ i) (φ j)) := by
  intro W M Vtilde
  obtain ⟨hsa, horb, _, hexp⟩ :=
    generalized_approxExchange_hermitian_and_consistent hV hφ Matrix.isHermitian_zero
  refine ⟨hsa, horb, ?_⟩
  dsimp only [W, M, Vtilde]
  rw [hexp]
  simp only [Matrix.zero_apply, zero_smul, Finset.sum_const_zero, zero_add, Matrix.zero_mul,
    Matrix.mul_zero, sub_zero, zero_sub, Matrix.neg_apply, neg_smul, Finset.sum_neg_distrib,
    Matrix.one_apply, ite_smul, one_smul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  abel

/-- **Case 2 (`A₁₁ = I`)**: setting `A₁₁ = 1` yields the Hermitian operator with blocks
`(1, 1 - M, 1 - M, M^2 - M)`. -/
theorem approxExchangeOp_case2_one [CompleteSpace H] [Fintype ι] [DecidableEq ι]
    {V_x : H →L[𝕜] H} (hV : IsSelfAdjoint V_x) {φ : ι → H} (hφ : Orthonormal 𝕜 φ) :
    let W := orbitAction V_x φ
    let M := exchangeGramMatrix V_x φ
    let Vtilde := approxExchangeOp (𝕜 := 𝕜) W φ (canonicalBlockMatrix M 1)
    IsSelfAdjoint Vtilde ∧
    (∀ l : ι, Vtilde (φ l) = V_x (φ l)) ∧
    Vtilde =
      (∑ i : ι, InnerProductSpace.rankOne 𝕜 (W i) (W i)) +
      (∑ i : ι, ∑ j : ι, (1 - M) i j • InnerProductSpace.rankOne 𝕜 (W i) (φ j)) +
      (∑ i : ι, ∑ j : ι, (1 - M) i j • InnerProductSpace.rankOne 𝕜 (φ i) (W j)) +
      (∑ i : ι, ∑ j : ι, (M ^ 2 - M) i j • InnerProductSpace.rankOne 𝕜 (φ i) (φ j)) := by
  intro W M Vtilde
  obtain ⟨hsa, horb, _, hexp⟩ :=
    generalized_approxExchange_hermitian_and_consistent hV hφ Matrix.isHermitian_one
  refine ⟨hsa, horb, ?_⟩
  dsimp only [W, M, Vtilde]
  rw [hexp]
  simp only [Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte, Matrix.one_mul, Matrix.mul_one, sq]

/-- **Case 3 (`M` invertible, `A₁₁ = M⁻¹`)**: when `IsUnit M`, setting `A₁₁ = M⁻¹` collapses
all cross and occupied-occupied blocks to zero and recovers the Adaptively Compressed Exchange
operator `∑ i j, (M⁻¹)_{ij} rankOne 𝕜 w_i w_j`. -/
theorem approxExchangeOp_case3_inv [CompleteSpace H] [Fintype ι] [DecidableEq ι]
    {V_x : H →L[𝕜] H} (hV : IsSelfAdjoint V_x) {φ : ι → H} (hφ : Orthonormal 𝕜 φ)
    (hunit : IsUnit (exchangeGramMatrix V_x φ)) :
    let W := orbitAction V_x φ
    let M := exchangeGramMatrix V_x φ
    let Vtilde := approxExchangeOp (𝕜 := 𝕜) W φ (canonicalBlockMatrix M M⁻¹)
    IsSelfAdjoint Vtilde ∧
    (∀ l : ι, Vtilde (φ l) = V_x (φ l)) ∧
    Vtilde = ∑ i : ι, ∑ j : ι, M⁻¹ i j • InnerProductSpace.rankOne 𝕜 (W i) (W j) := by
  intro W M Vtilde
  have hM : M.IsHermitian := isHermitian_exchangeGramMatrix hV φ
  have hMinv : M⁻¹.IsHermitian := hM.inv
  obtain ⟨hsa, horb, _, hexp⟩ :=
    generalized_approxExchange_hermitian_and_consistent hV hφ hMinv
  refine ⟨hsa, horb, ?_⟩
  dsimp only [W, M, Vtilde]
  have hdet : IsUnit (exchangeGramMatrix V_x φ).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hunit
  have h1 : (exchangeGramMatrix V_x φ)⁻¹ * exchangeGramMatrix V_x φ = 1 :=
    Matrix.nonsing_inv_mul _ hdet
  have h2 : exchangeGramMatrix V_x φ * (exchangeGramMatrix V_x φ)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ hdet
  rw [hexp, h1, h2]
  simp
  rfl

/-- **Case 4 (`M` general/singular Hermitian, `A₁₁ = Uᴴ Λ⁺ U`)**: using the unitary spectral
diagonalization `M = Uᴴ * Λ * U` with diagonal eigenvalue matrix `Λ` and pseudoinverse diagonal
`Λ⁺`, setting `A₁₁ = Uᴴ * Λ⁺ * U` (which coincides with `M.hermitianPseudoInverse`) and
`Ũ = (1 - Λ * Λ⁺) * U` gives `1 - A₁₁ * M = 1 - M * A₁₁ = Ũᴴ * Ũ`, `M * A₁₁ * M - M = 0`, and the
three-term Hermitian approximate exchange operator. -/
theorem approxExchangeOp_case4_spectral [CompleteSpace H] [Fintype ι] [DecidableEq ι]
    {V_x : H →L[𝕜] H} (hV : IsSelfAdjoint V_x) {φ : ι → H} (hφ : Orthonormal 𝕜 φ) :
    let W := orbitAction V_x φ
    let M := exchangeGramMatrix V_x φ
    let hM : M.IsHermitian := isHermitian_exchangeGramMatrix hV φ
    let U : Matrix ι ι 𝕜 := (star hM.eigenvectorUnitary : Matrix ι ι 𝕜)
    let Λ : Matrix ι ι 𝕜 := Matrix.diagonal (RCLike.ofReal ∘ hM.eigenvalues)
    let Λplus : Matrix ι ι 𝕜 := Matrix.diagonal fun i ↦
      if hM.eigenvalues i ≠ 0 then (RCLike.ofReal (hM.eigenvalues i))⁻¹ else 0
    let A₁₁ : Matrix ι ι 𝕜 := Uᴴ * Λplus * U
    let Utilde : Matrix ι ι 𝕜 := (1 - Λ * Λplus) * U
    let Vtilde := approxExchangeOp (𝕜 := 𝕜) W φ (canonicalBlockMatrix M A₁₁)
    M = Uᴴ * Λ * U ∧
    A₁₁ = M.hermitianPseudoInverse ∧
    1 - A₁₁ * M = Utildeᴴ * Utilde ∧
    1 - M * A₁₁ = Utildeᴴ * Utilde ∧
    M * A₁₁ * M - M = 0 ∧
    IsSelfAdjoint Vtilde ∧
    (∀ l : ι, Vtilde (φ l) = V_x (φ l)) ∧
    Vtilde =
      (∑ i : ι, ∑ j : ι, A₁₁ i j • InnerProductSpace.rankOne 𝕜 (W i) (W j)) +
      (∑ i : ι, ∑ j : ι, (Utildeᴴ * Utilde) i j • InnerProductSpace.rankOne 𝕜 (W i) (φ j)) +
      (∑ i : ι, ∑ j : ι, (Utildeᴴ * Utilde) i j • InnerProductSpace.rankOne 𝕜 (φ i) (W j)) := by
  intro W M hM U Λ Λplus A₁₁ Utilde Vtilde
  have hU_coe : Uᴴ = (hM.eigenvectorUnitary : Matrix ι ι 𝕜) := by
    simp [U, Matrix.star_eq_conjTranspose]
  have hspec : M = Uᴴ * Λ * U := by
    have hst := hM.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply, ← hU_coe, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_conjTranspose] at hst
    exact hst
  have hU_left : Uᴴ * U = 1 := by
    rw [hU_coe]
    exact Unitary.coe_mul_star_self hM.eigenvectorUnitary
  have hU_right : U * Uᴴ = 1 := by
    rw [hU_coe]
    exact Unitary.coe_star_mul_self hM.eigenvectorUnitary
  have hΛ_comm : Λ * Λplus = Λplus * Λ := by
    simp only [Λ, Λplus, Matrix.diagonal_mul_diagonal]
    congr 1
    ext i
    simp [mul_comm]
  have hproj_diag :
      1 - Λ * Λplus = Matrix.diagonal fun i ↦ if hM.eigenvalues i = 0 then 1 else 0 := by
    ext i j
    simp only [Λ, Λplus, Matrix.diagonal_mul_diagonal, Matrix.sub_apply, Matrix.one_apply,
      Matrix.diagonal_apply, Function.comp_apply]
    by_cases hij : i = j
    · subst hij
      by_cases h0 : hM.eigenvalues i = 0
      · simp [h0]
      · simp [h0]
    · simp [hij]
  have hproj_idem : (1 - Λ * Λplus) * (1 - Λ * Λplus) = 1 - Λ * Λplus := by
    rw [hproj_diag, Matrix.diagonal_mul_diagonal]
    congr 1
    ext i
    by_cases h0 : hM.eigenvalues i = 0 <;> simp [h0]
  have hproj_herm : (1 - Λ * Λplus)ᴴ = 1 - Λ * Λplus := by
    rw [hproj_diag]
    refine Matrix.isHermitian_diagonal_of_self_adjoint _ (funext fun i ↦ ?_)
    by_cases h0 : hM.eigenvalues i = 0 <;> simp [h0]
  have hΛ_penrose1 : Λ * Λplus * Λ = Λ := by
    simp only [Λ, Λplus, Matrix.diagonal_mul_diagonal]
    congr 1
    ext i
    by_cases h0 : hM.eigenvalues i = 0
    · simp [h0]
    · simp [h0]
  have hΛ_penrose2 : Λplus * Λ * Λplus = Λplus := by
    simp only [Λ, Λplus, Matrix.diagonal_mul_diagonal]
    congr 1
    ext i
    by_cases h0 : hM.eigenvalues i = 0
    · simp [h0]
    · simp [h0]
  have hΛΛp_herm : (Λ * Λplus).IsHermitian := by
    have h1 : Λ * Λplus = 1 - (1 - Λ * Λplus) := (sub_sub_cancel 1 (Λ * Λplus)).symm
    rw [h1]
    exact Matrix.isHermitian_one.sub hproj_herm
  have hΛplus_herm : Λplus.IsHermitian := by
    dsimp only [Λplus]
    rw [Matrix.IsHermitian, Matrix.diagonal_conjTranspose]
    congr 1
    ext i
    by_cases h0 : hM.eigenvalues i = 0
    · simp [h0]
    · simp [h0, RCLike.star_def, RCLike.conj_ofReal]
  have hA_herm : A₁₁.IsHermitian := by
    simpa [A₁₁] using Matrix.isHermitian_conjTranspose_mul_mul U hΛplus_herm
  have hA_mul_M : A₁₁ * M = Uᴴ * (Λplus * Λ) * U := by
    calc
      A₁₁ * M = (Uᴴ * Λplus * U) * (Uᴴ * Λ * U) := by rw [hspec]
      _ = Uᴴ * Λplus * (U * Uᴴ) * Λ * U := by simp only [Matrix.mul_assoc]
      _ = Uᴴ * (Λplus * Λ) * U := by rw [hU_right, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have hM_mul_A : M * A₁₁ = Uᴴ * (Λ * Λplus) * U := by
    calc
      M * A₁₁ = (Uᴴ * Λ * U) * (Uᴴ * Λplus * U) := by rw [hspec]
      _ = Uᴴ * Λ * (U * Uᴴ) * Λplus * U := by simp only [Matrix.mul_assoc]
      _ = Uᴴ * (Λ * Λplus) * U := by rw [hU_right, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have hUtilde_sq : Utildeᴴ * Utilde = Uᴴ * (1 - Λ * Λplus) * U := by
    calc
      Utildeᴴ * Utilde = Uᴴ * (1 - Λ * Λplus)ᴴ * ((1 - Λ * Λplus) * U) := by
        simp [Utilde, Matrix.conjTranspose_mul]
      _ = Uᴴ * ((1 - Λ * Λplus) * (1 - Λ * Λplus)) * U := by
        rw [hproj_herm]; simp only [Matrix.mul_assoc]
      _ = Uᴴ * (1 - Λ * Λplus) * U := by rw [hproj_idem]
  have h1_sub_AM : 1 - A₁₁ * M = Utildeᴴ * Utilde := by
    calc
      1 - A₁₁ * M = Uᴴ * 1 * U - Uᴴ * (Λ * Λplus) * U := by
        rw [hA_mul_M, ← hΛ_comm, Matrix.mul_one, hU_left]
      _ = Uᴴ * (1 - Λ * Λplus) * U := by
        simp only [Matrix.mul_sub, Matrix.sub_mul]
      _ = Utildeᴴ * Utilde := hUtilde_sq.symm
  have h1_sub_MA : 1 - M * A₁₁ = Utildeᴴ * Utilde := by
    calc
      1 - M * A₁₁ = Uᴴ * 1 * U - Uᴴ * (Λ * Λplus) * U := by
        rw [hM_mul_A, Matrix.mul_one, hU_left]
      _ = Uᴴ * (1 - Λ * Λplus) * U := by
        simp only [Matrix.mul_sub, Matrix.sub_mul]
      _ = Utildeᴴ * Utilde := hUtilde_sq.symm
  have hMAM : M * A₁₁ * M - M = 0 := by
    have h1 : M * A₁₁ * M = M := by
      calc
        M * A₁₁ * M = (Uᴴ * (Λ * Λplus) * U) * (Uᴴ * Λ * U) := by rw [hM_mul_A, hspec]
        _ = Uᴴ * (Λ * Λplus) * (U * Uᴴ) * Λ * U := by simp only [Matrix.mul_assoc]
        _ = Uᴴ * (Λ * Λplus * Λ) * U := by
          rw [hU_right, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
        _ = M := by rw [hΛ_penrose1, ← hspec]
    rw [h1, sub_self]
  have hAMA : A₁₁ * M * A₁₁ = A₁₁ := by
    calc
      A₁₁ * M * A₁₁ = (Uᴴ * (Λplus * Λ) * U) * (Uᴴ * Λplus * U) := by rw [hA_mul_M]
      _ = Uᴴ * (Λplus * Λ) * (U * Uᴴ) * Λplus * U := by simp only [Matrix.mul_assoc]
      _ = Uᴴ * (Λplus * Λ * Λplus) * U := by
        rw [hU_right, Matrix.mul_one]
        simp only [Matrix.mul_assoc]
      _ = A₁₁ := by rw [hΛ_penrose2]
  have hpinv : A₁₁ = M.hermitianPseudoInverse := by
    refine Matrix.eq_hermitianPseudoInverse_of_penrose hM ?_ hAMA ?_ ?_
    · rw [sub_eq_zero] at hMAM
      exact hMAM
    · rw [hM_mul_A]
      simpa using Matrix.isHermitian_conjTranspose_mul_mul U hΛΛp_herm
    · rw [hA_mul_M, ← hΛ_comm]
      simpa using Matrix.isHermitian_conjTranspose_mul_mul U hΛΛp_herm
  obtain ⟨hsa, horb, _, hexp⟩ :=
    generalized_approxExchange_hermitian_and_consistent hV hφ hA_herm
  refine ⟨hspec, hpinv, h1_sub_AM, h1_sub_MA, hMAM, hsa, horb, ?_⟩
  dsimp only [W, M, Vtilde]
  rw [hexp, h1_sub_AM, h1_sub_MA, hMAM]
  simp

end SpecialCases

end Papers.arxiv_2509_00733
