module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daoji Huang, June Huh, Daniel Soskin,
   Botong Wang, "Bounded ratios for Lorentzian matrices", arXiv:2510.25030,
   https://arxiv.org/abs/2510.25030. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_25030.HyperbolicCutCone
import Mathlib.Algebra.MvPolynomial.Eval
import TauCeti.LinearAlgebra.Matrix.Rank

/-! # Rank-2 Lorentzian Matrices, Cut-Matrix Witnesses, and Subtraction-Freeness

This module formalizes the characterization and bounded-ratio properties of rank-at-most-`2`
Lorentzian matrices, together with coordinate-sum negativity and unique normalization of nonzero
reduced bounded ratios on `𝕃_n^+`, from Sections 1 and 5 of *Bounded ratios for Lorentzian
matrices* (`arXiv:2510.25030v3`, `BoundedRatios_revision.tex`):

- **Factorization of quadratic forms and rank-`2` principal-minor criterion**: for a real
  symmetric `n × n` matrix `M`, `xᵀ M x` factors as a product of two linear forms if and only if
  `M = (1 / 2) • (B + Bᵀ)` for some matrix `B` of rank at most `1`, which in turn holds if and
  only if `M.rank ≤ 2` and all `2 × 2` principal minors of `M` are nonpositive.
- **Parametrization of rank-`2` Lorentzian matrices**: for any nonnegative vectors `a, b`, the
  Hessian of `(∑_i a_i x_i)(∑_i b_i x_i)` is Lorentzian of rank at most `2`, and conversely every
  Lorentzian matrix of rank at most `2` arises in this way.
- **Cut-exponential witnesses in `\underline{𝕃}_n^+(2)` and Proposition 5.4**: the matrices
  `coshCutMatrix S t` with entries `1` within `S` and `Sᶜ` and `Real.cosh t` across the cut
  `(S, Sᶜ)` lie in `\underline{𝕃}_n^+(2)`, yielding
  `\underline{\mathrm{BR}}(𝕃_n^+) = \underline{\mathrm{BR}}(𝕃_n^+(2)) = \mathrm{Cut}_n^\vee` and
  `\mathrm{BR}(𝕃_n^+) = \mathrm{BR}(𝕃_n^+(2))`.
- **Coordinate-sum negativity and unique normalization**: every `α ∈ \mathrm{BR}(𝕃_n^+)` has
  nonnegative diagonal entries, every nonzero `β ∈ \underline{\mathrm{BR}}(𝕃_n^+)` has strictly
  negative coordinate sum `∑_{i < j} β_{ij} < 0`, and hence is uniquely a positive scalar
  multiple of a normalized reduced bounded ratio.
- **Subtraction-freeness on rank-`2` Lorentzian matrices**: explicit subtraction-free polynomial
  identity `2 p_{12} p_{13} - p_{11} p_{23} = 2 a_1^2 b_2 b_3 + 2 a_2 a_3 b_1^2` for `n = 3`, and
  the deduction of `f_{𝕃_n^+(2)}(α) ≤ 2^{∑_i α_{ii}}` for integral bounded ratios from
  `RankTwoSubtractionFreeConjecture`.

## Main declarations

- `quadForm_factors_iff_exists_rank_le_one`,
  `exists_rank_le_one_symmPart_iff_rank_le_two_and_minors_nonpos`
- `isLorentzian_scalarHessian_linearProdPoly`,
  `exists_nonneg_linearProdPoly_of_isLorentzian_rank_le_two`,
  `isLorentzian_and_rank_le_two_iff_exists_nonneg_linearProdPoly`
- `coshCutMatrix`, `coshCutMatrix_mem_normRankTwoPosLorentzianSet`,
  `reducedBoundedRatios_posLorentzian_subset_rankTwo`,
  `reducedBoundedRatios_rankTwo_subset_dualCutCone`,
  `reducedBoundedRatios_posLorentzian_eq_rankTwo`,
  `boundedRatios_posLorentzian_eq_rankTwo`
- `diag_nonneg_of_mem_boundedRatios_posLorentzian`,
  `sum_lt_zero_of_mem_reducedBoundedRatios_ne_zero`,
  `isNormalizedReducedRatio_inv_neg_sum_smul`,
  `existsUnique_pos_smul_isNormalizedReducedRatio`
- `rankTwo_three_subtractionFree_identity`, `rankTwo_three_subtractionFree_coeff_nonneg`,
  `optimalConst_rankTwo_le_two_zpow_of_subtractionFree`

## Source correspondence

- Section 1 (`arXiv:2510.25030v3`, `BoundedRatios_revision.tex`, lines 524–531):
  `diag_nonneg_of_mem_boundedRatios_posLorentzian`,
  `sum_lt_zero_of_mem_reducedBoundedRatios_ne_zero`,
  `isNormalizedReducedRatio_inv_neg_sum_smul`,
  `existsUnique_pos_smul_isNormalizedReducedRatio`.
- Section 5, Lemma 5.1 (`arXiv:2510.25030v3`, lines 1220–1233):
  `quadForm_factors_iff_exists_rank_le_one`.
- Section 5, Lemma 5.2 (`arXiv:2510.25030v3`, lines 1235–1251):
  `exists_rank_le_one_symmPart_iff_rank_le_two_and_minors_nonpos`.
- Section 5, Proposition 5.3 (`arXiv:2510.25030v3`, lines 1254–1269):
  `isLorentzian_scalarHessian_linearProdPoly`,
  `exists_nonneg_linearProdPoly_of_isLorentzian_rank_le_two`,
  `isLorentzian_and_rank_le_two_iff_exists_nonneg_linearProdPoly`.
- Section 5, Proposition 5.4 (`arXiv:2510.25030v3`, lines 1271–1295):
  `coshCutMatrix_mem_normRankTwoPosLorentzianSet`,
  `reducedBoundedRatios_posLorentzian_subset_rankTwo`,
  `reducedBoundedRatios_rankTwo_subset_dualCutCone`,
  `reducedBoundedRatios_posLorentzian_eq_rankTwo`,
  `boundedRatios_posLorentzian_eq_rankTwo`.
- Section 5, Conjecture 5.5 example and upper-bound implication (`arXiv:2510.25030v3`, lines
  1299–1315): `rankTwo_three_subtractionFree_identity`,
  `rankTwo_three_subtractionFree_coeff_nonneg`,
  `optimalConst_rankTwo_le_two_zpow_of_subtractionFree`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_25030

open Matrix Finset

/-! ### Factorization of Quadratic Forms and Rank-1 Symmetric Parts -/

private lemma eq_of_isSymm_of_forall_dotProduct_mulVec_eq {n : ℕ}
    {M₁ M₂ : Matrix (Fin n) (Fin n) ℝ} (h₁ : M₁.IsSymm) (h₂ : M₂.IsSymm)
    (heq : ∀ x : Fin n → ℝ, dotProduct x (M₁ *ᵥ x) = dotProduct x (M₂ *ᵥ x)) :
    M₁ = M₂ := by
  classical
  let D : Matrix (Fin n) (Fin n) ℝ := M₁ - M₂
  have hD_symm : D.IsSymm := h₁.sub h₂
  have hD_quad : ∀ x : Fin n → ℝ, dotProduct x (D *ᵥ x) = 0 := fun x ↦ by
    simp only [D, sub_mulVec, dotProduct_sub, heq x, sub_self]
  have hD_bilin : ∀ x y : Fin n → ℝ, dotProduct x (D *ᵥ y) = 0 := fun x y ↦ by
    have hxy := hD_quad (x + y)
    rw [mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct, hD_quad x, hD_quad y] at hxy
    have hsym : dotProduct y (D *ᵥ x) = dotProduct x (D *ᵥ y) := by
      rw [dotProduct_mulVec, ← mulVec_transpose, hD_symm.eq, dotProduct_comm]
    linarith
  refine Matrix.ext fun i j ↦ ?_
  have hij := hD_bilin (Pi.single i 1) (Pi.single j 1)
  simp only [D, dotProduct, mulVec, Pi.single_apply, boole_mul, mul_boole, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, Matrix.sub_apply] at hij
  linarith

private lemma dotProduct_transpose_mulVec {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → ℝ) :
    dotProduct x (Bᵀ *ᵥ x) = dotProduct x (B *ᵥ x) := by
  rw [dotProduct_mulVec, vecMul_transpose, dotProduct_comm]

private lemma dotProduct_vecMulVec_mulVec {n : ℕ} (a b x : Fin n → ℝ) :
    dotProduct x (vecMulVec a b *ᵥ x) = dotProduct a x * dotProduct b x := by
  simp only [dotProduct, mulVec, vecMulVec_apply]
  have h : ∀ i : Fin n,
      x i * (∑ j : Fin n, a i * b j * x j) =
        (a i * x i) * (∑ j : Fin n, b j * x j) := fun i ↦ by
    simp_rw [mul_assoc, ← Finset.mul_sum]
    ring
  simp_rw [h, ← Finset.sum_mul]

private lemma exists_vecMulVec_of_rank_le_one {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : B.rank ≤ 1) :
    ∃ a b : Fin n → ℝ, B = vecMulVec a b := by
  classical
  by_cases hzero : B = 0
  · refine ⟨0, 0, ?_⟩
    ext i j
    simp [hzero, vecMulVec_apply]
  · have hex : ∃ i₀ j₀ : Fin n, B i₀ j₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hzero (Matrix.ext hall)
    obtain ⟨i₀, j₀, hij₀⟩ := hex
    let a : Fin n → ℝ := B *ᵥ Pi.single j₀ 1
    have hsingle : ∀ (k i : Fin n), (B *ᵥ Pi.single k 1) i = B i k := fun k i ↦ by simp
    have ha_apply : ∀ i : Fin n, a i = B i j₀ := fun i ↦ hsingle j₀ i
    have ha_ne : a ≠ 0 := fun h0 ↦ hij₀ (by rw [← ha_apply i₀, h0]; rfl)
    have ha_mem : a ∈ LinearMap.range B.mulVecLin := ⟨Pi.single j₀ 1, rfl⟩
    have hspan_le : Submodule.span ℝ {a} ≤ LinearMap.range B.mulVecLin :=
      Submodule.span_le.mpr (fun _ hx ↦ (Set.mem_singleton_iff.mp hx) ▸ ha_mem)
    have hspan_eq : Submodule.span ℝ {a} = LinearMap.range B.mulVecLin :=
      Submodule.eq_of_le_of_finrank_le hspan_le (by rw [finrank_span_singleton ha_ne]; exact hB)
    have hcol : ∀ j : Fin n, ∃ c : ℝ, c • a = B *ᵥ Pi.single j 1 := fun j ↦ by
      have hmem : B *ᵥ Pi.single j 1 ∈ Submodule.span ℝ {a} :=
        hspan_eq.symm ▸ ⟨Pi.single j 1, rfl⟩
      exact Submodule.mem_span_singleton.mp hmem
    choose b hb using hcol
    refine ⟨a, b, ?_⟩
    ext i j
    have hij := congrFun (hb j) i
    rw [Pi.smul_apply, smul_eq_mul, hsingle j i] at hij
    rw [vecMulVec_apply, ← hij, mul_comm]

/-- For a real symmetric matrix `M`, the quadratic form `x ↦ xᵀ M x` factors into a product of
two linear forms if and only if `M = (1 / 2) • (B + Bᵀ)` for some matrix `B` of rank at most `1`. -/
theorem quadForm_factors_iff_exists_rank_le_one {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsSymm) :
    (∃ a b : Fin n → ℝ, ∀ x : Fin n → ℝ,
      dotProduct x (M *ᵥ x) = dotProduct a x * dotProduct b x) ↔
    ∃ B : Matrix (Fin n) (Fin n) ℝ, B.rank ≤ 1 ∧ M = (1 / 2 : ℝ) • (B + Bᵀ) := by
  constructor
  · rintro ⟨a, b, hfac⟩
    let B : Matrix (Fin n) (Fin n) ℝ := vecMulVec a b
    have hsym_B : ((1 / 2 : ℝ) • (B + Bᵀ)).IsSymm := by
      rw [Matrix.IsSymm, transpose_smul, transpose_add, transpose_transpose, add_comm]
    refine ⟨B, Matrix.rank_vecMulVec_le a b,
      eq_of_isSymm_of_forall_dotProduct_mulVec_eq hM hsym_B fun x ↦ ?_⟩
    rw [hfac x, smul_mulVec, dotProduct_smul, smul_eq_mul, add_mulVec, dotProduct_add,
      dotProduct_transpose_mulVec, dotProduct_vecMulVec_mulVec]
    ring
  · rintro ⟨B, hBrank, rfl⟩
    obtain ⟨a, b, rfl⟩ := exists_vecMulVec_of_rank_le_one hBrank
    refine ⟨a, b, fun x ↦ ?_⟩
    rw [smul_mulVec, dotProduct_smul, smul_eq_mul, add_mulVec, dotProduct_add,
      dotProduct_transpose_mulVec, dotProduct_vecMulVec_mulVec]
    ring

/-! ### Rank-2 Symmetric Matrices with Nonpositive `2 × 2` Principal Minors -/

private lemma rank_smul_real_ne_zero {n : ℕ} {c : ℝ} (hc : c ≠ 0)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    (c • A).rank = A.rank :=
  Matrix.rank_smul_of_mem_nonZeroDivisors A (mem_nonZeroDivisors_of_ne_zero hc)

private lemma spectral_sum_and_rank {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hH : M.IsHermitian) :
    M = (∑ k : Fin n, hH.eigenvalues k • vecMulVec ⇑(hH.eigenvectorBasis k)
          ⇑(hH.eigenvectorBasis k)) ∧
    M.rank = (Finset.univ.filter fun k : Fin n ↦ hH.eigenvalues k ≠ 0).card := by
  let U : Matrix (Fin n) (Fin n) ℝ := (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  let lam : Fin n → ℝ := hH.eigenvalues
  let u : Fin n → Fin n → ℝ := fun k ↦ ⇑(hH.eigenvectorBasis k)
  have hspec : M = U * diagonal lam * Uᵀ := by
    have hs := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hs
    simp only [Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial,
      RCLike.ofReal_real_eq_id] at hs
    exact hs
  have hU_entry : ∀ i k : Fin n, U i k = u k i := fun i k ↦ by simp [U, u]
  have hUU : U * Uᵀ = 1 := by
    have hu := Unitary.coe_mul_star_self hH.eigenvectorUnitary
    simpa only [U, Unitary.coe_star, Matrix.star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial] using hu
  have hdet : U.det * Uᵀ.det = 1 := by rw [← Matrix.det_mul, hUU, Matrix.det_one]
  have hU_unit : IsUnit U.det := isUnit_iff_exists_inv.mpr ⟨Uᵀ.det, hdet⟩
  have hUT_unit : IsUnit Uᵀ.det := isUnit_iff_exists_inv.mpr ⟨U.det, mul_comm Uᵀ.det U.det ▸ hdet⟩
  refine ⟨?_, ?_⟩
  · refine Matrix.ext fun i j ↦ ?_
    calc M i j = (U * diagonal lam * Uᵀ) i j := congrArg (fun A ↦ A i j) hspec
      _ = (∑ k : Fin n, lam k • vecMulVec (u k) (u k)) i j := by
          rw [Matrix.mul_apply, Matrix.sum_apply]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [mul_diagonal, transpose_apply, hU_entry, hU_entry, Matrix.smul_apply,
            vecMulVec_apply, smul_eq_mul]
          ring
  · calc M.rank = (U * diagonal lam * Uᵀ).rank := congrArg Matrix.rank hspec
      _ = (Finset.univ.filter fun k : Fin n ↦ lam k ≠ 0).card := by
          rw [Matrix.rank_mul_eq_left_of_isUnit_det Uᵀ (U * diagonal lam) hUT_unit,
            Matrix.rank_mul_eq_right_of_isUnit_det U (diagonal lam) hU_unit,
            Matrix.rank_diagonal, Fintype.card_subtype]

private lemma exists_rank_le_one_of_two_opposite_eigenvalues {n : ℕ}
    (u₁ u₂ : Fin n → ℝ) {l₁ l₂ : ℝ} (hl₁ : 0 < l₁) (hl₂ : l₂ < 0) :
    ∃ B : Matrix (Fin n) (Fin n) ℝ, B.rank ≤ 1 ∧
      l₁ • vecMulVec u₁ u₁ + l₂ • vecMulVec u₂ u₂ = (1 / 2 : ℝ) • (B + Bᵀ) := by
  let s₁ : ℝ := Real.sqrt l₁
  let s₂ : ℝ := Real.sqrt (-l₂)
  have hs₁ : s₁ ^ 2 = l₁ := Real.sq_sqrt (le_of_lt hl₁)
  have hs₂ : s₂ ^ 2 = -l₂ := Real.sq_sqrt (by linarith)
  let a : Fin n → ℝ := s₁ • u₁ + s₂ • u₂
  let b : Fin n → ℝ := s₁ • u₁ - s₂ • u₂
  refine ⟨vecMulVec a b, Matrix.rank_vecMulVec_le a b, ?_⟩
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, transpose_apply, vecMulVec_apply,
    a, b, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination (u₁ i * u₁ j) * hs₁.symm - (u₂ i * u₂ j) * hs₂.symm

private lemma sum_sq_two_rank_one_orthog {n : ℕ} {u₁ u₂ : Fin n → ℝ}
    (hu₁ : dotProduct u₁ u₁ = 1) (hu₂ : dotProduct u₂ u₂ = 1) (h12 : dotProduct u₁ u₂ = 0)
    (l₁ l₂ : ℝ) :
    let M : Matrix (Fin n) (Fin n) ℝ := l₁ • vecMulVec u₁ u₁ + l₂ • vecMulVec u₂ u₂
    (∑ i : Fin n, M i i) = l₁ + l₂ ∧
    (∑ i : Fin n, ∑ j : Fin n, (M i j) ^ 2) = l₁ ^ 2 + l₂ ^ 2 := by
  intro M
  have hsum_sq₁ : ∑ i : Fin n, u₁ i ^ 2 = 1 := by
    simpa only [dotProduct, sq] using hu₁
  have hsum_sq₂ : ∑ i : Fin n, u₂ i ^ 2 = 1 := by
    simpa only [dotProduct, sq] using hu₂
  have hsum_prod : ∑ i : Fin n, u₁ i * u₂ i = 0 := by
    simpa only [dotProduct] using h12
  refine ⟨?_, ?_⟩
  · have hdiag : ∀ i : Fin n, M i i = l₁ * u₁ i ^ 2 + l₂ * u₂ i ^ 2 := fun i ↦ by
      simp only [M, Matrix.add_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul]
      ring
    simp_rw [hdiag, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_sq₁, hsum_sq₂]
    ring
  · have hentry : ∀ i j : Fin n,
        (M i j) ^ 2 =
          l₁ ^ 2 * (u₁ i ^ 2 * u₁ j ^ 2) +
            2 * l₁ * l₂ * ((u₁ i * u₂ i) * (u₁ j * u₂ j)) +
            l₂ ^ 2 * (u₂ i ^ 2 * u₂ j ^ 2) := fun i j ↦ by
      simp only [M, Matrix.add_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul]
      ring
    have hfactor : ∀ (c : ℝ) (f : Fin n → ℝ),
        (∑ i : Fin n, ∑ j : Fin n, c * (f i * f j)) =
          c * ((∑ i : Fin n, f i) * (∑ j : Fin n, f j)) := fun c f ↦ by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    simp_rw [hentry, Finset.sum_add_distrib]
    rw [hfactor (l₁ ^ 2) (fun i ↦ u₁ i ^ 2), hfactor (2 * l₁ * l₂) (fun i ↦ u₁ i * u₂ i),
      hfactor (l₂ ^ 2) (fun i ↦ u₂ i ^ 2), hsum_sq₁, hsum_sq₂, hsum_prod]
    ring

/-- For a real symmetric matrix `M`, there exists a matrix `B` of rank at most `1` with
`M = (1 / 2) • (B + Bᵀ)` if and only if `M.rank ≤ 2` and all `2 × 2` principal minors
`M i i * M j j - M i j ^ 2` are nonpositive. -/
theorem exists_rank_le_one_symmPart_iff_rank_le_two_and_minors_nonpos
    {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsSymm) :
    (∃ B : Matrix (Fin n) (Fin n) ℝ, B.rank ≤ 1 ∧ M = (1 / 2 : ℝ) • (B + Bᵀ)) ↔
    M.rank ≤ 2 ∧ ∀ i j : Fin n, M i i * M j j - M i j ^ 2 ≤ 0 := by
  constructor
  · rintro ⟨B, hBrank, rfl⟩
    refine ⟨?_, fun i j ↦ ?_⟩
    · rw [rank_smul_real_ne_zero (by norm_num : (1 / 2 : ℝ) ≠ 0)]
      calc (B + Bᵀ).rank ≤ B.rank + Bᵀ.rank := Matrix.rank_add_le B Bᵀ
        _ = B.rank + B.rank := by rw [Matrix.rank_transpose]
        _ ≤ 2 := by omega
    · obtain ⟨a, b, rfl⟩ := exists_vecMulVec_of_rank_le_one hBrank
      simp only [Matrix.smul_apply, Matrix.add_apply, transpose_apply, vecMulVec_apply,
        smul_eq_mul]
      nlinarith [sq_nonneg (a i * b j - a j * b i)]
  · rintro ⟨hrank, hminors⟩
    have hH : M.IsHermitian := by
      rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]
      exact hM
    obtain ⟨hM_sum, hM_rank⟩ := spectral_sum_and_rank hH
    let S : Finset (Fin n) := Finset.univ.filter fun k : Fin n ↦ hH.eigenvalues k ≠ 0
    have hS_card : S.card ≤ 2 := by dsimp only [S]; omega
    have hM_S : M = ∑ k ∈ S,
        hH.eigenvalues k • vecMulVec ⇑(hH.eigenvectorBasis k) ⇑(hH.eigenvectorBasis k) :=
      hM_sum.trans <| (Finset.sum_subset (Finset.subset_univ S) fun k _ hk ↦ by
        have hk0 : hH.eigenvalues k = 0 := by
          simpa only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] using hk
        rw [hk0, zero_smul]).symm
    have hcases : S.card = 0 ∨ S.card = 1 ∨ S.card = 2 := by omega
    rcases hcases with h0 | h1 | h2
    · rw [Finset.card_eq_zero.mp h0, Finset.sum_empty] at hM_S
      exact ⟨0, by simp, by simp [hM_S]⟩
    · obtain ⟨k₁, hk₁⟩ := Finset.card_eq_one.mp h1
      rw [hk₁, Finset.sum_singleton] at hM_S
      let u₁ : Fin n → ℝ := ⇑(hH.eigenvectorBasis k₁)
      let l₁ : ℝ := hH.eigenvalues k₁
      refine ⟨vecMulVec u₁ (l₁ • u₁), Matrix.rank_vecMulVec_le _ _, ?_⟩
      ext i j
      rw [hM_S]
      simp only [u₁, l₁, Matrix.smul_apply, Matrix.add_apply, transpose_apply, vecMulVec_apply,
        Pi.smul_apply, smul_eq_mul]
      ring
    · obtain ⟨k₁, k₂, hne, hk₁₂⟩ := Finset.card_eq_two.mp h2
      have hk₁_mem : k₁ ∈ S := by rw [hk₁₂]; simp
      have hk₂_mem : k₂ ∈ S := by rw [hk₁₂]; simp
      have hl₁_ne : hH.eigenvalues k₁ ≠ 0 := (Finset.mem_filter.mp hk₁_mem).2
      have hl₂_ne : hH.eigenvalues k₂ ≠ 0 := (Finset.mem_filter.mp hk₂_mem).2
      rw [hk₁₂, Finset.sum_pair hne] at hM_S
      let u₁ : Fin n → ℝ := ⇑(hH.eigenvectorBasis k₁)
      let u₂ : Fin n → ℝ := ⇑(hH.eigenvectorBasis k₂)
      let l₁ : ℝ := hH.eigenvalues k₁
      let l₂ : ℝ := hH.eigenvalues k₂
      obtain ⟨htr, hsq⟩ := sum_sq_two_rank_one_orthog
        (IsHermitian.dotProduct_eigenvectorBasis_self hH k₁)
        (IsHermitian.dotProduct_eigenvectorBasis_self hH k₂)
        (IsHermitian.dotProduct_eigenvectorBasis_of_ne hH hne) l₁ l₂
      have hM_eq : M = l₁ • vecMulVec u₁ u₁ + l₂ • vecMulVec u₂ u₂ := hM_S
      rw [← hM_eq] at htr hsq
      have hsum_nonpos : ∑ i : Fin n, ∑ j : Fin n, (M i i * M j j - M i j ^ 2) ≤ 0 :=
        Finset.sum_nonpos fun i _ ↦ Finset.sum_nonpos fun j _ ↦ hminors i j
      have hsum_id : (∑ i : Fin n, ∑ j : Fin n, (M i i * M j j - M i j ^ 2)) = 2 * l₁ * l₂ := by
        simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
        rw [htr, hsq]
        ring
      have hprod_lt : l₁ * l₂ < 0 := lt_of_le_of_ne (by linarith) (mul_ne_zero hl₁_ne hl₂_ne)
      rcases lt_or_gt_of_ne hl₁_ne with hl₁_neg | hl₁_pos
      · have hl₂_pos : 0 < l₂ := by nlinarith
        obtain ⟨B, hBr, hBeq⟩ :=
          exists_rank_le_one_of_two_opposite_eigenvalues u₂ u₁ hl₂_pos hl₁_neg
        exact ⟨B, hBr, by rw [hM_eq, add_comm, hBeq]⟩
      · have hl₂_neg : l₂ < 0 := by nlinarith
        obtain ⟨B, hBr, hBeq⟩ :=
          exists_rank_le_one_of_two_opposite_eigenvalues u₁ u₂ hl₁_pos hl₂_neg
        exact ⟨B, hBr, by rw [hM_eq, hBeq]⟩

/-! ### Parametrization of Rank-2 Lorentzian Matrices -/

/-- For any nonnegative vectors `a, b : Fin n → ℝ`, the Hessian matrix of
`(∑_i a_i x_i)(∑_i b_i x_i)` is Lorentzian and has rank at most `2`. -/
theorem isLorentzian_scalarHessian_linearProdPoly {n : ℕ} {a b : Fin n → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) :
    MvPolynomial.scalarHessian (linearProdPoly a b) ∈ lorentzianSet n ∧
      (MvPolynomial.scalarHessian (linearProdPoly a b)).rank ≤ 2 := by
  let H : Matrix (Fin n) (Fin n) ℝ := MvPolynomial.scalarHessian (linearProdPoly a b)
  have hH_eq : H = vecMulVec a b + (vecMulVec a b)ᵀ := by
    ext i j
    simp only [H, scalarHessian_linearProdPoly_apply, Matrix.add_apply, transpose_apply,
      vecMulVec_apply]
  have hSymm : H.IsSymm := by
    rw [hH_eq, Matrix.IsSymm, transpose_add, transpose_transpose, add_comm]
  have hNonneg : ∀ i j, 0 ≤ H i j := fun i j ↦ by
    dsimp only [H]
    rw [scalarHessian_linearProdPoly_apply]
    exact add_nonneg (mul_nonneg (ha i) (hb j)) (mul_nonneg (ha j) (hb i))
  refine ⟨?_, ?_⟩
  · rw [mem_lorentzianSet, isLorentzian_iff_exists_linearMap_nonpos hSymm hNonneg]
    refine ⟨{ toFun := fun x ↦ dotProduct a x
              map_add' := dotProduct_add a
              map_smul' := fun c x ↦ by simp [dotProduct_smul] }, fun x hfx ↦ ?_⟩
    have hax : dotProduct a x = 0 := hfx
    rw [hH_eq, add_mulVec, dotProduct_add, dotProduct_transpose_mulVec,
      dotProduct_vecMulVec_mulVec, hax, zero_mul, add_zero]
  · change H.rank ≤ 2
    rw [hH_eq]
    calc (vecMulVec a b + (vecMulVec a b)ᵀ).rank
        ≤ (vecMulVec a b).rank + (vecMulVec a b)ᵀ.rank := Matrix.rank_add_le _ _
      _ = (vecMulVec a b).rank + (vecMulVec a b).rank := by rw [Matrix.rank_transpose]
      _ ≤ 2 := by linarith [Matrix.rank_vecMulVec_le a b]

/-- Every Lorentzian matrix `M ∈ 𝕃_n` of rank at most `2` is the Hessian of
`(∑_i a_i x_i)(∑_i b_i x_i)` for some entrywise-nonnegative vectors `a, b : Fin n → ℝ`. -/
theorem exists_nonneg_linearProdPoly_of_isLorentzian_rank_le_two {n : ℕ}
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M ∈ lorentzianSet n) (hrank : M.rank ≤ 2) :
    ∃ a b : Fin n → ℝ, (∀ i, 0 ≤ a i) ∧ (∀ i, 0 ≤ b i) ∧
      M = MvPolynomial.scalarHessian (linearProdPoly a b) := by
  rw [mem_lorentzianSet] at hM
  by_cases hzero : M = 0
  · refine ⟨0, 0, fun _ ↦ le_rfl, fun _ ↦ le_rfl, ?_⟩
    refine Matrix.ext fun i j ↦ ?_
    rw [hzero, Matrix.zero_apply, scalarHessian_linearProdPoly_apply]
    simp
  · let M' : Matrix (Fin n) (Fin n) ℝ := (1 / 2 : ℝ) • M
    have hM'_symm : M'.IsSymm := hM.isSymm.smul (1 / 2)
    have hM'_rank : M'.rank ≤ 2 := by
      rw [rank_smul_real_ne_zero (by norm_num : (1 / 2 : ℝ) ≠ 0)]
      exact hrank
    have hM'_minors : ∀ i j : Fin n, M' i i * M' j j - M' i j ^ 2 ≤ 0 := fun i j ↦ by
      dsimp only [M']
      simp only [Matrix.smul_apply, smul_eq_mul]
      linarith [hM.principal_two_by_two_nonpos i j]
    obtain ⟨B, hBrank, hB_eq⟩ :=
      (exists_rank_le_one_symmPart_iff_rank_le_two_and_minors_nonpos hM'_symm).mpr
        ⟨hM'_rank, hM'_minors⟩
    obtain ⟨a₀, b₀, hfac⟩ :=
      (quadForm_factors_iff_exists_rank_le_one hM'_symm).mpr ⟨B, hBrank, hB_eq⟩
    have hM_entry : ∀ i j : Fin n, M i j = a₀ i * b₀ j + a₀ j * b₀ i := by
      have hH_symm : (MvPolynomial.scalarHessian (linearProdPoly a₀ b₀)).IsSymm := by
        ext i j
        simp only [transpose_apply, scalarHessian_linearProdPoly_apply]
        ring
      have hM_eq_H : M = MvPolynomial.scalarHessian (linearProdPoly a₀ b₀) := by
        refine eq_of_isSymm_of_forall_dotProduct_mulVec_eq hM.isSymm hH_symm fun x ↦ ?_
        have h1 := hfac x
        dsimp only [M'] at h1
        rw [smul_mulVec, dotProduct_smul, smul_eq_mul] at h1
        have h2 : MvPolynomial.scalarHessian (linearProdPoly a₀ b₀) =
            vecMulVec a₀ b₀ + (vecMulVec a₀ b₀)ᵀ := by
          ext i j
          simp only [scalarHessian_linearProdPoly_apply, Matrix.add_apply, transpose_apply,
            vecMulVec_apply]
        rw [h2, add_mulVec, dotProduct_add, dotProduct_transpose_mulVec,
          dotProduct_vecMulVec_mulVec]
        linarith
      intro i j
      rw [hM_eq_H, scalarHessian_linearProdPoly_apply]
    have hdiag_nonneg : ∀ i : Fin n, 0 ≤ a₀ i * b₀ i := fun i ↦ by
      have h := hM.nonneg i i
      rw [hM_entry i i] at h
      linarith
    by_cases hpos_diag : ∃ k : Fin n, 0 < a₀ k * b₀ k
    · obtain ⟨k, hk⟩ := hpos_diag
      let s : ℝ := if 0 < a₀ k then 1 else -1
      have hs_sq : s * s = 1 := by dsimp only [s]; split_ifs <;> norm_num
      let a : Fin n → ℝ := s • a₀
      let b : Fin n → ℝ := s • b₀
      have hab_entry : ∀ i j : Fin n, M i j = a i * b j + a j * b i := fun i j ↦ by
        simp only [a, b, Pi.smul_apply, smul_eq_mul]
        calc M i j = (s * s) * (a₀ i * b₀ j + a₀ j * b₀ i) := by rw [hs_sq, one_mul, hM_entry i j]
          _ = s * a₀ i * (s * b₀ j) + s * a₀ j * (s * b₀ i) := by ring
      have hak_pos : 0 < a k := by
        dsimp only [a, s, Pi.smul_apply, smul_eq_mul]
        split_ifs with hpos
        · linarith
        · have hak_neg : a₀ k < 0 := lt_of_le_of_ne (le_of_not_gt hpos)
            (fun h0 ↦ by rw [h0, zero_mul] at hk; exact lt_irrefl 0 hk)
          linarith
      have hbk_pos : 0 < b k := by
        have habk : 0 < a k * b k := by
          dsimp only [a, b, Pi.smul_apply, smul_eq_mul]
          calc 0 < (s * s) * (a₀ k * b₀ k) := by rw [hs_sq, one_mul]; exact hk
            _ = s * a₀ k * (s * b₀ k) := by ring
        nlinarith
      have ha_nn : ∀ i : Fin n, 0 ≤ a i := fun i ↦ by
        by_contra hlt
        push Not at hlt
        have habi : 0 ≤ a i * b i := by
          dsimp only [a, b, Pi.smul_apply, smul_eq_mul]
          calc 0 ≤ (s * s) * (a₀ i * b₀ i) := by rw [hs_sq, one_mul]; exact hdiag_nonneg i
            _ = s * a₀ i * (s * b₀ i) := by ring
        have hbi_le : b i ≤ 0 := by nlinarith
        have hki := hM.nonneg k i
        rw [hab_entry k i] at hki
        nlinarith
      have hb_nn : ∀ i : Fin n, 0 ≤ b i := fun i ↦ by
        by_contra hlt
        push Not at hlt
        have habi : 0 ≤ a i * b i := by
          dsimp only [a, b, Pi.smul_apply, smul_eq_mul]
          calc 0 ≤ (s * s) * (a₀ i * b₀ i) := by rw [hs_sq, one_mul]; exact hdiag_nonneg i
            _ = s * a₀ i * (s * b₀ i) := by ring
        have hai_le : a i ≤ 0 := by nlinarith
        have hki := hM.nonneg k i
        rw [hab_entry k i] at hki
        nlinarith
      refine ⟨a, b, ha_nn, hb_nn, ?_⟩
      ext i j
      rw [hab_entry i j, scalarHessian_linearProdPoly_apply]
    · push Not at hpos_diag
      have hdiag_zero : ∀ i : Fin n, a₀ i * b₀ i = 0 := fun i ↦
        le_antisymm (hpos_diag i) (hdiag_nonneg i)
      have hex_entry : ∃ i₀ j₀ : Fin n, M i₀ j₀ ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hzero (Matrix.ext hall)
      obtain ⟨i₀, j₀, hij₀⟩ := hex_entry
      have hex_a : ∃ k₁ : Fin n, a₀ k₁ ≠ 0 := by
        by_contra ha_all
        push Not at ha_all
        apply hij₀
        rw [hM_entry i₀ j₀, ha_all i₀, ha_all j₀]
        ring
      obtain ⟨k₁, hk₁⟩ := hex_a
      let s : ℝ := if 0 < a₀ k₁ then 1 else -1
      have hs_sq : s * s = 1 := by dsimp only [s]; split_ifs <;> norm_num
      let a : Fin n → ℝ := s • a₀
      let b : Fin n → ℝ := s • b₀
      have hab_entry : ∀ i j : Fin n, M i j = a i * b j + a j * b i := fun i j ↦ by
        simp only [a, b, Pi.smul_apply, smul_eq_mul]
        calc M i j = (s * s) * (a₀ i * b₀ j + a₀ j * b₀ i) := by rw [hs_sq, one_mul, hM_entry i j]
          _ = s * a₀ i * (s * b₀ j) + s * a₀ j * (s * b₀ i) := by ring
      have hab_diag_zero : ∀ i : Fin n, a i * b i = 0 := fun i ↦ by
        simp only [a, b, Pi.smul_apply, smul_eq_mul]
        calc s * a₀ i * (s * b₀ i) = (s * s) * (a₀ i * b₀ i) := by ring
          _ = 0 := by rw [hdiag_zero i, mul_zero]
      have hak₁_pos : 0 < a k₁ := by
        dsimp only [a, s, Pi.smul_apply, smul_eq_mul]
        split_ifs with hpos
        · linarith
        · have hneg : a₀ k₁ < 0 := lt_of_le_of_ne (le_of_not_gt hpos) hk₁
          linarith
      have hbk₁_zero : b k₁ = 0 := by
        rcases mul_eq_zero.mp (hab_diag_zero k₁) with h1 | h2
        · linarith
        · exact h2
      have hb_nn : ∀ i : Fin n, 0 ≤ b i := fun i ↦ by
        have h := hM.nonneg k₁ i
        rw [hab_entry k₁ i, hbk₁_zero, mul_zero, add_zero] at h
        exact nonneg_of_mul_nonneg_right h hak₁_pos
      have hex_b : ∃ k₂ : Fin n, b k₂ ≠ 0 := by
        by_contra hb_all
        push Not at hb_all
        apply hij₀
        rw [hab_entry i₀ j₀, hb_all i₀, hb_all j₀]
        ring
      obtain ⟨k₂, hk₂⟩ := hex_b
      have hbk₂_pos : 0 < b k₂ := lt_of_le_of_ne (hb_nn k₂) (Ne.symm hk₂)
      have hak₂_zero : a k₂ = 0 := by
        rcases mul_eq_zero.mp (hab_diag_zero k₂) with h1 | h2
        · exact h1
        · linarith
      have ha_nn : ∀ i : Fin n, 0 ≤ a i := fun i ↦ by
        have h := hM.nonneg i k₂
        rw [hab_entry i k₂, hak₂_zero, zero_mul, add_zero] at h
        exact nonneg_of_mul_nonneg_left h hbk₂_pos
      refine ⟨a, b, ha_nn, hb_nn, ?_⟩
      ext i j
      rw [hab_entry i j, scalarHessian_linearProdPoly_apply]

/-- A real `n × n` matrix is Lorentzian of rank at most `2` if and only if it is the Hessian of
`(∑_i a_i x_i)(∑_i b_i x_i)` for some entrywise-nonnegative vectors `a, b : Fin n → ℝ`. -/
theorem isLorentzian_and_rank_le_two_iff_exists_nonneg_linearProdPoly
    {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} :
    (M ∈ lorentzianSet n ∧ M.rank ≤ 2) ↔
      ∃ a b : Fin n → ℝ, (∀ i, 0 ≤ a i) ∧ (∀ i, 0 ≤ b i) ∧
        M = MvPolynomial.scalarHessian (linearProdPoly a b) := by
  constructor
  · rintro ⟨hM, hrank⟩
    exact exists_nonneg_linearProdPoly_of_isLorentzian_rank_le_two hM hrank
  · rintro ⟨a, b, ha, hb, rfl⟩
    exact isLorentzian_scalarHessian_linearProdPoly ha hb

/-! ### Cut-Exponential Witnesses in `\underline{𝕃}_n^+(2)` and Dual Cut Cone Inclusion -/

/-- The normalized rank-at-most-`2` positive Lorentzian matrix associated to a cut `S ⊆ Fin n`
and parameter `t ∈ ℝ`, defined as half the Hessian of `(∑_i a_i x_i)(∑_i b_i x_i)` with
`a_i = e^t` (`i ∈ S`) or `1` (`i ∉ S`) and `b_i = e^{-t}` (`i ∈ S`) or `1` (`i ∉ S`). -/
noncomputable def coshCutMatrix {n : ℕ} (S : Finset (Fin n)) (t : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  (1 / 2 : ℝ) • MvPolynomial.scalarHessian
    (linearProdPoly
      (fun i ↦ if i ∈ S then Real.exp t else 1)
      (fun i ↦ if i ∈ S then Real.exp (-t) else 1))

/-- Definitional unfolding of `coshCutMatrix`. -/
lemma coshCutMatrix_def {n : ℕ} (S : Finset (Fin n)) (t : ℝ) :
    coshCutMatrix S t =
      (1 / 2 : ℝ) • MvPolynomial.scalarHessian
        (linearProdPoly
          (fun i ↦ if i ∈ S then Real.exp t else 1)
          (fun i ↦ if i ∈ S then Real.exp (-t) else 1)) := by
  rfl

/-- Entries of `coshCutMatrix S t`: equal to `Real.cosh t` across `(S, Sᶜ)` and `1` otherwise. -/
@[simp]
lemma coshCutMatrix_apply {n : ℕ} (S : Finset (Fin n)) (t : ℝ) (i j : Fin n) :
    coshCutMatrix S t i j = if (i ∈ S) ≠ (j ∈ S) then Real.cosh t else 1 := by
  rw [coshCutMatrix_def, Matrix.smul_apply, scalarHessian_linearProdPoly_apply, smul_eq_mul]
  split_ifs
  · exfalso; simp_all
  · rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]; ring
  · rw [Real.cosh_eq]; ring
  · exfalso; simp_all
  · rw [Real.cosh_eq]; ring
  · exfalso; simp_all
  · exfalso; simp_all
  · ring

/-- Every cut-exponential matrix `coshCutMatrix S t` lies in `\underline{𝕃}_n^+(2)`. -/
theorem coshCutMatrix_mem_normRankTwoPosLorentzianSet {n : ℕ} (S : Finset (Fin n)) (t : ℝ) :
    coshCutMatrix S t ∈ normRankTwoPosLorentzianSet n := by
  obtain ⟨hLor, hRank⟩ := isLorentzian_scalarHessian_linearProdPoly
    (a := fun i : Fin n ↦ if i ∈ S then Real.exp t else 1)
    (b := fun i : Fin n ↦ if i ∈ S then Real.exp (-t) else 1)
    (fun i ↦ by split_ifs <;> positivity)
    (fun i ↦ by split_ifs <;> positivity)
  rw [mem_lorentzianSet] at hLor
  rw [mem_normRankTwoPosLorentzianSet, isPosLorentzian_iff]
  refine ⟨⟨⟨?_, fun i j ↦ ?_⟩, ?_⟩, fun i ↦ by simp⟩
  · rw [coshCutMatrix_def]
    exact hLor.smul_nonneg (by norm_num)
  · rw [coshCutMatrix_apply]
    split_ifs
    · exact Real.cosh_pos t
    · exact zero_lt_one
  · rw [coshCutMatrix_def, rank_smul_real_ne_zero (by norm_num : (1 / 2 : ℝ) ≠ 0)]
    exact hRank

private lemma reducedMonomial_coshCutMatrix {n : ℕ} (S : Finset (Fin n)) (t : ℝ)
    (α : StrictUpperIndex n → ℝ) :
    reducedMonomial (coshCutMatrix S t) α =
      (Real.cosh t) ^ (∑ e : StrictUpperIndex n, α e * cutVec S e) := by
  have hpow_sum : ∀ (s : Finset (StrictUpperIndex n)) (f : StrictUpperIndex n → ℝ),
      (Real.cosh t) ^ (∑ e ∈ s, f e) = ∏ e ∈ s, (Real.cosh t) ^ (f e) := by
    intro s f
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.prod_insert ha, Real.rpow_add (Real.cosh_pos t), ih]
  rw [reducedMonomial_def, hpow_sum]
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  rw [coshCutMatrix_apply, cutVec_apply]
  split_ifs <;> simp

/-- Inclusion `\underline{\mathrm{BR}}(𝕃_n^+) ⊆ \underline{\mathrm{BR}}(𝕃_n^+(2))` from
`𝕃_n^+(2) ⊆ 𝕃_n^+`. -/
theorem reducedBoundedRatios_posLorentzian_subset_rankTwo (n : ℕ) :
    reducedBoundedRatios (posLorentzianSet n) ⊆
      reducedBoundedRatios (rankTwoPosLorentzianSet n) :=
  reducedBoundedRatios_anti fun _ hM ↦ (mem_rankTwoPosLorentzianSet.mp hM).1

/-- Every reduced bounded ratio on `𝕃_n^+(2)` lies in the dual cone `Cut_n^∨`. -/
theorem reducedBoundedRatios_rankTwo_subset_dualCutCone (n : ℕ) :
    reducedBoundedRatios (rankTwoPosLorentzianSet n) ⊆ dualCutCone n := by
  intro α hα
  rw [mem_dualCutCone_iff]
  intro S
  let C : ℝ := optimalReducedConst (rankTwoPosLorentzianSet n) α
  let s : ℝ := ∑ e : StrictUpperIndex n, α e * cutVec S e
  change s ≤ 0
  by_contra hs_pos
  push Not at hs_pos
  let M : ℝ := (max 1 C + 1) ^ s⁻¹
  have hM_pos : 0 < M := Real.rpow_pos_of_pos (by positivity) _
  let t : ℝ := Real.log (2 * M)
  have hcosh_gt : M < Real.cosh t := by
    rw [Real.cosh_eq, Real.exp_log (by positivity)]
    linarith [Real.exp_pos (-t)]
  have hw := coshCutMatrix_mem_normRankTwoPosLorentzianSet S t
  rw [mem_normRankTwoPosLorentzianSet] at hw
  have hbound : reducedMonomial (coshCutMatrix S t) α ≤ C :=
    reducedMonomial_le_optimalReducedConst hα (mem_rankTwoPosLorentzianSet.mpr hw.1) hw.2
  rw [reducedMonomial_coshCutMatrix] at hbound
  have hMs : max 1 C + 1 = M ^ s := (Real.rpow_inv_rpow (by positivity) (ne_of_gt hs_pos)).symm
  have hle : M ^ s ≤ (Real.cosh t) ^ s :=
    Real.rpow_le_rpow (le_of_lt hM_pos) (le_of_lt hcosh_gt) (le_of_lt hs_pos)
  linarith [le_max_right 1 C]

/-- Proposition 5.4: the cone `\underline{\mathrm{BR}}(𝕃_n^+)` of
reduced bounded ratios on positive Lorentzian matrices coincides with
`\underline{\mathrm{BR}}(𝕃_n^+(2))`, the reduced bounded ratios on rank-at-most-`2` positive
Lorentzian matrices. -/
theorem reducedBoundedRatios_posLorentzian_eq_rankTwo (n : ℕ) :
    reducedBoundedRatios (posLorentzianSet n) =
      reducedBoundedRatios (rankTwoPosLorentzianSet n) := by
  refine Set.Subset.antisymm (reducedBoundedRatios_posLorentzian_subset_rankTwo n) ?_
  rw [reducedBoundedRatios_posLorentzian_eq_dualCutCone n]
  exact reducedBoundedRatios_rankTwo_subset_dualCutCone n

private lemma scaleMatrix_mem_rankTwoPosLorentzian {n : ℕ} {c : Fin n → ℝ} (hc : ∀ i, 0 < c i)
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M ∈ rankTwoPosLorentzianSet n) :
    scaleMatrix c M ∈ rankTwoPosLorentzianSet n := by
  obtain ⟨hM_pos, hM_rank⟩ := mem_rankTwoPosLorentzianSet.mp hM
  have heq : scaleMatrix c M = Matrix.diagonal c * M * Matrix.diagonal c := by
    ext i j
    simp only [scaleMatrix_apply, diagonal_mul, mul_diagonal]
    ring
  have hD_unit : IsUnit (Matrix.diagonal c).det := by
    rw [Matrix.det_diagonal]
    exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ ↦ ne_of_gt (hc i))
  refine mem_rankTwoPosLorentzianSet.mpr ⟨?_, ?_⟩
  · exact ⟨by rw [heq]; exact hM_pos.1.diagScaling fun i ↦ le_of_lt (hc i),
      scaleMatrix_pos hc hM_pos.2⟩
  · rw [heq, Matrix.rank_mul_eq_left_of_isUnit_det _ _ hD_unit,
      Matrix.rank_mul_eq_right_of_isUnit_det _ _ hD_unit]
    exact hM_rank

/-- Full-space consequence of Proposition 5.4: `BR(𝕃_n^+) = BR(𝕃_n^+(2))`. -/
theorem boundedRatios_posLorentzian_eq_rankTwo (n : ℕ) :
    boundedRatios (posLorentzianSet n) = boundedRatios (rankTwoPosLorentzianSet n) := by
  have hpos₁ := posLorentzianSet_pos n
  have hpos₂ : ∀ p ∈ rankTwoPosLorentzianSet n, ∀ i j, 0 < p i j :=
    fun _ hp ↦ (mem_rankTwoPosLorentzianSet.mp hp).1.2
  have hne₁ : (posLorentzianSet n).Nonempty :=
    ⟨coshCutMatrix ∅ 0,
      ((mem_normRankTwoPosLorentzianSet.mp
        (coshCutMatrix_mem_normRankTwoPosLorentzianSet ∅ 0)).1).1⟩
  have hne₂ : (rankTwoPosLorentzianSet n).Nonempty :=
    ⟨coshCutMatrix ∅ 0,
      mem_rankTwoPosLorentzianSet.mpr
        (mem_normRankTwoPosLorentzianSet.mp (coshCutMatrix_mem_normRankTwoPosLorentzianSet ∅ 0)).1⟩
  have hsc₁ : ∀ c : Fin n → ℝ, (∀ i, 0 < c i) →
      ∀ p ∈ posLorentzianSet n, scaleMatrix c p ∈ posLorentzianSet n := fun c hc p hp ↦ by
    have heq : scaleMatrix c p = Matrix.diagonal c * p * Matrix.diagonal c := by
      ext i j; simp only [scaleMatrix_apply, diagonal_mul, mul_diagonal]; ring
    exact ⟨by rw [heq]; exact hp.1.diagScaling fun i ↦ le_of_lt (hc i), scaleMatrix_pos hc hp.2⟩
  refine Set.Subset.antisymm (boundedRatios_anti fun _ hM ↦ (mem_rankTwoPosLorentzianSet.mp hM).1)
    fun α hα ↦ ?_
  have hbal := balancing_of_mem_boundedRatios hne₂ hpos₂
    (fun _ hc _ hM ↦ scaleMatrix_mem_rankTwoPosLorentzian hc hM) hα
  have hred : offDiagProj α ∈ reducedBoundedRatios (rankTwoPosLorentzianSet n) :=
    (liftReducedRatio_mem_boundedRatios_iff hpos₂
      (fun _ hc _ hM ↦ scaleMatrix_mem_rankTwoPosLorentzian hc hM) _).mp
      (by rwa [liftReducedRatio_offDiagProj hbal])
  rw [← reducedBoundedRatios_posLorentzian_eq_rankTwo n] at hred
  have hlift := (liftReducedRatio_mem_boundedRatios_iff hpos₁ hsc₁ _).mpr hred
  rwa [liftReducedRatio_offDiagProj hbal] at hlift

/-! ### Coordinate-Sum Negativity and Unique Normalization on `\underline{\mathrm{BR}}(𝕃_n^+)` -/

private lemma posLorentzianSet_nonempty_all (n : ℕ) : (posLorentzianSet n).Nonempty :=
  ⟨coshCutMatrix ∅ 0,
    ((mem_normRankTwoPosLorentzianSet.mp (coshCutMatrix_mem_normRankTwoPosLorentzianSet ∅ 0)).1).1⟩

private lemma rankTwoPosLorentzianSet_nonempty_all (n : ℕ) :
    (rankTwoPosLorentzianSet n).Nonempty :=
  ⟨coshCutMatrix ∅ 0,
    mem_rankTwoPosLorentzianSet.mpr
      (mem_normRankTwoPosLorentzianSet.mp (coshCutMatrix_mem_normRankTwoPosLorentzianSet ∅ 0)).1⟩

private lemma scaleMatrix_mem_posLorentzian {n : ℕ} {c : Fin n → ℝ} (hc : ∀ i, 0 < c i)
    {p : Matrix (Fin n) (Fin n) ℝ} (hp : p ∈ posLorentzianSet n) :
    scaleMatrix c p ∈ posLorentzianSet n := by
  have heq : scaleMatrix c p = Matrix.diagonal c * p * Matrix.diagonal c := by
    ext i j
    simp only [scaleMatrix_apply, diagonal_mul, mul_diagonal]
    ring
  rw [heq]
  exact hp.diagScaling hc

/-- Every bounded ratio `α ∈ \mathrm{BR}(𝕃_n^+)` has nonnegative diagonal coordinates
`0 ≤ α_{ii}`. -/
theorem diag_nonneg_of_mem_boundedRatios_posLorentzian {n : ℕ}
    {α : UpperIndex n → ℝ} (hα : α ∈ boundedRatios (posLorentzianSet n)) (i : Fin n) :
    0 ≤ α (UpperIndex.ofPair i i) := by
  classical
  let s : ℝ := α (UpperIndex.ofPair i i)
  change 0 ≤ s
  by_contra hs_neg
  push Not at hs_neg
  let C : ℝ := optimalConst (posLorentzianSet n) α
  let K : ℝ := max 1 C + 1
  have hK_gt : 1 < K := lt_of_le_of_lt (le_max_left 1 C) (lt_add_one _)
  let ε : ℝ := K ^ s⁻¹
  have hε_pos : 0 < ε := Real.rpow_pos_of_pos (by linarith) _
  have hε_lt : ε < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg hK_gt (inv_lt_zero.mpr hs_neg)
  let J : Matrix (Fin n) (Fin n) ℝ := coshCutMatrix ∅ 0
  have hJ_lor : IsLorentzian J :=
    (((mem_normRankTwoPosLorentzianSet.mp
      (coshCutMatrix_mem_normRankTwoPosLorentzianSet ∅ 0)).1).1).1
  have hJ_entry : ∀ u v : Fin n, J u v = 1 := fun u v ↦ by simp [J]
  let d : Fin n → ℝ := fun k ↦ if k = i then 1 - ε else 0
  let M : Matrix (Fin n) (Fin n) ℝ := J - Matrix.diagonal d
  have hM_lor : IsLorentzian M := by
    refine hJ_lor.sub_diagonal_nonneg d (fun k ↦ ?_) (fun k ↦ ?_)
    · dsimp only [d]; split_ifs <;> linarith
    · simp only [Matrix.sub_apply, hJ_entry, diagonal_apply_eq, d]
      split_ifs <;> linarith
  have hM_entry : ∀ u v : Fin n, M u v = if u = i ∧ v = i then ε else 1 := fun u v ↦ by
    simp only [M, Matrix.sub_apply, hJ_entry, diagonal_apply, d]
    by_cases huv : u = v
    · subst huv
      by_cases hui : u = i <;> simp [hui]
    · have hnot : ¬ (u = i ∧ v = i) := fun ⟨h1, h2⟩ ↦ huv (h1.trans h2.symm)
      simp [huv, hnot]
  have hM_pos : M ∈ posLorentzianSet n := by
    rw [mem_posLorentzianSet, isPosLorentzian_iff]
    refine ⟨hM_lor, fun u v ↦ ?_⟩
    rw [hM_entry]
    split_ifs
    · exact hε_pos
    · exact zero_lt_one
  have hmon : ratioMonomial M α = ε ^ s := by
    rw [ratioMonomial_def, Finset.prod_eq_single (UpperIndex.ofPair i i)]
    · rw [UpperIndex.ofPair_self, hM_entry i i]
      simp [s]
    · intro e _ hne
      have hnot : ¬ (e.1.1 = i ∧ e.1.2 = i) := fun ⟨h1, h2⟩ ↦ hne <| by
        rw [UpperIndex.ofPair_self]
        exact Subtype.ext (Prod.ext h1 h2)
      rw [hM_entry e.1.1 e.1.2]
      simp only [hnot, ↓reduceIte, Real.one_rpow]
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ _))
  have hbound : ratioMonomial M α ≤ C :=
    ratioMonomial_le_optimalConst hα hM_pos
  have hεs : ε ^ s = K := Real.rpow_inv_rpow (by linarith) (ne_of_lt hs_neg)
  rw [hmon, hεs] at hbound
  linarith [le_max_right 1 C]

private lemma sum_incident_strictUpperIndex {n : ℕ} (β : StrictUpperIndex n → ℝ) (x : Fin n) :
    (∑ e : StrictUpperIndex n, if e.1.1 = x ∨ e.1.2 = x then β e else 0) =
      -2 * liftReducedRatio β (UpperIndex.ofPair x x) := by
  classical
  have hbal := two_mul_liftReducedRatio_self β x
  suffices hsum :
      (∑ j ∈ Finset.univ.erase x, liftReducedRatio β (UpperIndex.ofPair x j)) =
        ∑ e : StrictUpperIndex n, if e.1.1 = x ∨ e.1.2 = x then β e else 0 by
    linarith
  rw [← Finset.sum_filter]
  refine Finset.sum_bij
    (fun j hj ↦ StrictUpperIndex.ofPair (Finset.ne_of_mem_erase hj).symm)
    ?_ ?_ ?_ ?_
  · intro j hj
    have hxj : j ≠ x := Finset.ne_of_mem_erase hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases lt_or_gt_of_ne hxj.symm with hlt | hgt
    · simp [StrictUpperIndex.ofPair_of_lt hlt]
    · simp [StrictUpperIndex.ofPair_of_gt hgt]
  · intro j₁ hj₁ j₂ hj₂ heq
    have h1 : j₁ ≠ x := Finset.ne_of_mem_erase hj₁
    have h2 : j₂ ≠ x := Finset.ne_of_mem_erase hj₂
    rcases lt_or_gt_of_ne h1.symm with hlt₁ | hgt₁ <;>
      rcases lt_or_gt_of_ne h2.symm with hlt₂ | hgt₂
    · rw [StrictUpperIndex.ofPair_of_lt hlt₁, StrictUpperIndex.ofPair_of_lt hlt₂,
        Subtype.ext_iff, Prod.ext_iff] at heq
      exact heq.2
    · rw [StrictUpperIndex.ofPair_of_lt hlt₁, StrictUpperIndex.ofPair_of_gt hgt₂,
        Subtype.ext_iff, Prod.ext_iff] at heq
      exact False.elim (ne_of_gt hgt₂ heq.1)
    · rw [StrictUpperIndex.ofPair_of_gt hgt₁, StrictUpperIndex.ofPair_of_lt hlt₂,
        Subtype.ext_iff, Prod.ext_iff] at heq
      exact False.elim (ne_of_lt hgt₁ heq.1)
    · rw [StrictUpperIndex.ofPair_of_gt hgt₁, StrictUpperIndex.ofPair_of_gt hgt₂,
        Subtype.ext_iff, Prod.ext_iff] at heq
      exact heq.1
  · intro e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
    rcases he with h1 | h2
    · have hjx : e.1.2 ≠ x := by subst h1; exact (ne_of_lt e.2).symm
      refine ⟨e.1.2, Finset.mem_erase.mpr ⟨hjx, Finset.mem_univ _⟩, ?_⟩
      subst h1
      exact StrictUpperIndex.ofPair_of_lt e.2
    · have hjx : e.1.1 ≠ x := by subst h2; exact ne_of_lt e.2
      refine ⟨e.1.1, Finset.mem_erase.mpr ⟨hjx, Finset.mem_univ _⟩, ?_⟩
      subst h2
      exact StrictUpperIndex.ofPair_of_gt e.2
  · intro j hj
    exact liftReducedRatio_ofPair_of_ne β (Finset.ne_of_mem_erase hj).symm

private lemma sum_strictUpperIndex_eq_neg_sum_diag_liftReducedRatio {n : ℕ}
    (β : StrictUpperIndex n → ℝ) :
    ∑ e : StrictUpperIndex n, β e =
      - ∑ i : Fin n, liftReducedRatio β (UpperIndex.ofPair i i) := by
  classical
  have hpoint : ∀ (e : StrictUpperIndex n) (x : Fin n),
      (if e.1.1 = x ∨ e.1.2 = x then β e else 0) =
        (if e.1.1 = x then β e else 0) + (if e.1.2 = x then β e else 0) := fun e x ↦ by
    have hne : e.1.1 ≠ e.1.2 := ne_of_lt e.2
    by_cases h1 : e.1.1 = x <;> by_cases h2 : e.1.2 = x
    · exact False.elim (hne (h1.trans h2.symm))
    · simp [h1, h2]
    · simp [h1, h2]
    · simp [h1, h2]
  have hdouble :
      (∑ x : Fin n, ∑ e : StrictUpperIndex n,
        if e.1.1 = x ∨ e.1.2 = x then β e else 0) =
      2 * ∑ e : StrictUpperIndex n, β e := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    simp_rw [hpoint e]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq]
    simp only [Finset.mem_univ, ↓reduceIte]
    ring
  have hbal :
      (∑ x : Fin n, ∑ e : StrictUpperIndex n,
        if e.1.1 = x ∨ e.1.2 = x then β e else 0) =
      -2 * ∑ i : Fin n, liftReducedRatio β (UpperIndex.ofPair i i) := by
    simp_rw [sum_incident_strictUpperIndex]
    rw [← Finset.mul_sum]
  linarith

/-- Every nonzero reduced bounded ratio `β ∈ \underline{\mathrm{BR}}(𝕃_n^+)` has strictly
negative coordinate sum `∑_{i < j} β_{ij} < 0`. -/
theorem sum_lt_zero_of_mem_reducedBoundedRatios_ne_zero {n : ℕ}
    {β : StrictUpperIndex n → ℝ} (hβ : β ∈ reducedBoundedRatios (posLorentzianSet n))
    (hβ_ne : β ≠ 0) :
    ∑ e : StrictUpperIndex n, β e < 0 := by
  classical
  have hlift_mem : liftReducedRatio β ∈ boundedRatios (posLorentzianSet n) :=
    (liftReducedRatio_mem_boundedRatios_iff (posLorentzianSet_pos n)
      (fun _ hc _ hp ↦ scaleMatrix_mem_posLorentzian hc hp) β).mpr hβ
  have hdiag_nn : ∀ i : Fin n, 0 ≤ liftReducedRatio β (UpperIndex.ofPair i i) :=
    diag_nonneg_of_mem_boundedRatios_posLorentzian hlift_mem
  have hsum_eq := sum_strictUpperIndex_eq_neg_sum_diag_liftReducedRatio β
  have hsum_nonpos : ∑ e : StrictUpperIndex n, β e ≤ 0 := by
    rw [hsum_eq]
    linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ hdiag_nn i]
  refine lt_of_le_of_ne hsum_nonpos fun hsum_zero ↦ ?_
  have hdiag_sum_zero : ∑ i : Fin n, liftReducedRatio β (UpperIndex.ofPair i i) = 0 := by
    linarith
  have hdiag_zero : ∀ i : Fin n, liftReducedRatio β (UpperIndex.ofPair i i) = 0 := fun i ↦
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hdiag_nn j).mp hdiag_sum_zero i (Finset.mem_univ i)
  have hex_neg : ∃ e₁ : StrictUpperIndex n, β e₁ < 0 := by
    by_contra hall_nn
    push Not at hall_nn
    have hall_zero : ∀ e : StrictUpperIndex n, β e = 0 := fun e ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun u _ ↦ hall_nn u).mp hsum_zero e (Finset.mem_univ e)
    exact hβ_ne (funext hall_zero)
  obtain ⟨e₁, he₁_neg⟩ := hex_neg
  let k : Fin n := e₁.1.1
  let l : Fin n := e₁.1.2
  have hkl : k < l := e₁.2
  have hpoint : ∀ e : StrictUpperIndex n,
      (if e.1.1 = k ∨ e.1.2 = k then β e else 0) +
        (if e.1.1 = l ∨ e.1.2 = l then β e else 0) =
      β e * cutVec ({k, l} : Finset (Fin n)) e + (if e = e₁ then 2 * β e else 0) := by
    intro e
    have he_lt : e.1.1 < e.1.2 := e.2
    have he_eq_iff : e = e₁ ↔ e.1.1 = k ∧ e.1.2 = l := by
      constructor
      · rintro rfl; exact ⟨rfl, rfl⟩
      · rintro ⟨h1, h2⟩; exact Subtype.ext (Prod.ext h1 h2)
    rw [cutVec_apply]
    have he_lt' : (e.1.1 : ℕ) < (e.1.2 : ℕ) := he_lt
    have hkl' : (k : ℕ) < (l : ℕ) := hkl
    split_ifs <;>
      first
      | ring1
      | (exfalso
         simp only [he_eq_iff, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff,
           ne_eq, eq_iff_iff] at *
         omega)
  have hrow_sum :
      (∑ e : StrictUpperIndex n, if e.1.1 = k ∨ e.1.2 = k then β e else 0) +
        (∑ e : StrictUpperIndex n, if e.1.1 = l ∨ e.1.2 = l then β e else 0) = 0 := by
    rw [sum_incident_strictUpperIndex β k, sum_incident_strictUpperIndex β l,
      hdiag_zero k, hdiag_zero l]
    ring
  have hcut_eq :
      (∑ e : StrictUpperIndex n, β e * cutVec ({k, l} : Finset (Fin n)) e) + 2 * β e₁ = 0 := by
    have hsum_point := Finset.sum_congr (s₁ := Finset.univ) rfl fun e _ ↦ hpoint e
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_ite_eq' Finset.univ e₁] at hsum_point
    simp only [Finset.mem_univ, ↓reduceIte] at hsum_point
    linarith
  have hdual : β ∈ dualCutCone n :=
    reducedBoundedRatios_rankTwo_subset_dualCutCone n
      (reducedBoundedRatios_posLorentzian_subset_rankTwo n hβ)
  have hcut_le : ∑ e : StrictUpperIndex n, β e * cutVec ({k, l} : Finset (Fin n)) e ≤ 0 :=
    (mem_dualCutCone_iff.mp hdual) {k, l}
  linarith

/-- Rescaling any nonzero `β ∈ \underline{\mathrm{BR}}(𝕃_n^+)` by `(-∑_{i < j} β_{ij})⁻¹ > 0`
produces a normalized reduced bounded ratio. -/
theorem isNormalizedReducedRatio_inv_neg_sum_smul {n : ℕ}
    {β : StrictUpperIndex n → ℝ}
    (hβ : β ∈ reducedBoundedRatios (posLorentzianSet n)) (hβ_ne : β ≠ 0) :
    IsNormalizedReducedRatio ((-∑ e : StrictUpperIndex n, β e)⁻¹ • β) := by
  have hlt := sum_lt_zero_of_mem_reducedBoundedRatios_ne_zero hβ hβ_ne
  have hs_pos : 0 < -∑ e : StrictUpperIndex n, β e := neg_pos.mpr hlt
  rw [isNormalizedReducedRatio_iff]
  refine ⟨(reducedBoundedRatiosCone (posLorentzianSet n) (posLorentzianSet_pos n)).smul_mem
    (le_of_lt (inv_pos.mpr hs_pos)) hβ, ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  have hne : ∑ e : StrictUpperIndex n, β e ≠ 0 := ne_of_lt hlt
  field_simp [hne]

/-- Every nonzero reduced bounded ratio `β ∈ \underline{\mathrm{BR}}(𝕃_n^+)` can be written as
`r • β₀` for a unique positive scalar `r > 0` and normalized reduced bounded ratio `β₀`
(namely `r = -∑_{i < j} β_{ij}` and `β₀ = r⁻¹ • β`). -/
theorem existsUnique_pos_smul_isNormalizedReducedRatio {n : ℕ}
    {β : StrictUpperIndex n → ℝ}
    (hβ : β ∈ reducedBoundedRatios (posLorentzianSet n)) (hβ_ne : β ≠ 0) :
    ∃! r : ℝ, 0 < r ∧ ∃ β₀ : StrictUpperIndex n → ℝ,
      IsNormalizedReducedRatio β₀ ∧ β = r • β₀ := by
  let r₀ : ℝ := -∑ e : StrictUpperIndex n, β e
  have hr₀_pos : 0 < r₀ := neg_pos.mpr (sum_lt_zero_of_mem_reducedBoundedRatios_ne_zero hβ hβ_ne)
  refine ⟨r₀, ⟨hr₀_pos, ⟨r₀⁻¹ • β, isNormalizedReducedRatio_inv_neg_sum_smul hβ hβ_ne, ?_⟩⟩, ?_⟩
  · rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hr₀_pos), one_smul]
  · rintro r ⟨_, ⟨β₀, hβ₀, hβ_eq⟩⟩
    rw [isNormalizedReducedRatio_iff] at hβ₀
    have hsum : ∑ e : StrictUpperIndex n, β e = r * ∑ e : StrictUpperIndex n, β₀ e := by
      rw [hβ_eq]
      simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    rw [hβ₀.2] at hsum
    dsimp only [r₀]
    linarith

/-! ### Subtraction-Free Identity (`n = 3`) and Rank-2 Upper Bounds -/

/-- Explicit subtraction-free polynomial identity for the triangular ratio on `3 × 3` rank-`2`
Lorentzian matrices: `2 p_{12} p_{13} - p_{11} p_{23} = 2 a_1^2 b_2 b_3 + 2 a_2 a_3 b_1^2`. -/
theorem rankTwo_three_subtractionFree_identity :
    let p := genericLinearProdHessian 3
    2 * p 0 1 * p 0 2 - p 0 0 * p 1 2 =
      2 * MvPolynomial.X (Sum.inl 0) ^ 2 * MvPolynomial.X (Sum.inr 1) *
          MvPolynomial.X (Sum.inr 2) +
        2 * MvPolynomial.X (Sum.inl 1) * MvPolynomial.X (Sum.inl 2) *
          MvPolynomial.X (Sum.inr 0) ^ 2 := by
  dsimp only
  simp only [genericLinearProdHessian_apply]
  ring

private def HasNonnegCoeffs {σ : Type*} (P : MvPolynomial σ ℝ) : Prop :=
  ∀ m : σ →₀ ℕ, 0 ≤ P.coeff m

private lemma hasNonnegCoeffs_C {σ : Type*} {c : ℝ} (hc : 0 ≤ c) :
    HasNonnegCoeffs (MvPolynomial.C c : MvPolynomial σ ℝ) := fun m ↦ by
  classical
  rw [MvPolynomial.coeff_C]
  split_ifs <;> linarith

private lemma hasNonnegCoeffs_X {σ : Type*} (s : σ) :
    HasNonnegCoeffs (MvPolynomial.X s : MvPolynomial σ ℝ) := fun m ↦ by
  classical
  rw [MvPolynomial.coeff_X]
  split_ifs <;> norm_num

private lemma hasNonnegCoeffs_add {σ : Type*} {P Q : MvPolynomial σ ℝ}
    (hP : HasNonnegCoeffs P) (hQ : HasNonnegCoeffs Q) :
    HasNonnegCoeffs (P + Q) := fun m ↦ by
  rw [← MvPolynomial.coeffAddMonoidHom_apply, map_add,
    MvPolynomial.coeffAddMonoidHom_apply, MvPolynomial.coeffAddMonoidHom_apply]
  exact add_nonneg (hP m) (hQ m)

private lemma hasNonnegCoeffs_mul {σ : Type*} {P Q : MvPolynomial σ ℝ}
    (hP : HasNonnegCoeffs P) (hQ : HasNonnegCoeffs Q) :
    HasNonnegCoeffs (P * Q) := fun m ↦ by
  classical
  rw [MvPolynomial.coeff_mul]
  exact Finset.sum_nonneg fun uv _ ↦ mul_nonneg (hP uv.1) (hQ uv.2)

private lemma hasNonnegCoeffs_pow {σ : Type*} {P : MvPolynomial σ ℝ}
    (hP : HasNonnegCoeffs P) (k : ℕ) :
    HasNonnegCoeffs (P ^ k) := by
  induction k with
  | zero =>
    rw [pow_zero]
    exact hasNonnegCoeffs_C zero_le_one
  | succ k ih =>
    rw [pow_succ]
    exact hasNonnegCoeffs_mul ih hP

/-- Every monomial coefficient of `2 p_{12} p_{13} - p_{11} p_{23}` in
`MvPolynomial (Fin 3 ⊕ Fin 3) ℝ` is nonnegative. -/
theorem rankTwo_three_subtractionFree_coeff_nonneg (m : Fin 3 ⊕ Fin 3 →₀ ℕ) :
    let p := genericLinearProdHessian 3
    0 ≤ (2 * p 0 1 * p 0 2 - p 0 0 * p 1 2).coeff m := by
  dsimp only
  rw [rankTwo_three_subtractionFree_identity]
  have htwo : HasNonnegCoeffs (2 : MvPolynomial (Fin 3 ⊕ Fin 3) ℝ) := by
    rw [← map_ofNat MvPolynomial.C 2]
    exact hasNonnegCoeffs_C zero_le_two
  exact hasNonnegCoeffs_add
    (hasNonnegCoeffs_mul
      (hasNonnegCoeffs_mul
        (hasNonnegCoeffs_mul htwo (hasNonnegCoeffs_pow (hasNonnegCoeffs_X _) 2))
        (hasNonnegCoeffs_X _))
      (hasNonnegCoeffs_X _))
    (hasNonnegCoeffs_mul
      (hasNonnegCoeffs_mul
        (hasNonnegCoeffs_mul htwo (hasNonnegCoeffs_X _))
        (hasNonnegCoeffs_X _))
      (hasNonnegCoeffs_pow (hasNonnegCoeffs_X _) 2)) m

private lemma eval_nonneg_of_coeff_nonneg {σ : Type*} {P : MvPolynomial σ ℝ}
    (hP : ∀ m : σ →₀ ℕ, 0 ≤ P.coeff m) {v : σ → ℝ} (hv : ∀ s, 0 ≤ v s) :
    0 ≤ MvPolynomial.eval v P := by
  rw [MvPolynomial.eval_eq]
  refine Finset.sum_nonneg fun d _ ↦ ?_
  exact mul_nonneg (hP d) (Finset.prod_nonneg fun s _ ↦ pow_nonneg (hv s) _)

private lemma prod_filter_pos_toNat_eq_univ {n : ℕ} (f : UpperIndex n → ℝ)
    (β : UpperIndex n → ℤ) :
    (∏ e ∈ Finset.univ.filter fun e : UpperIndex n ↦ 0 < β e, (f e) ^ (β e).toNat) =
      ∏ e : UpperIndex n, (f e) ^ (β e).toNat := by
  refine Finset.prod_subset (Finset.subset_univ _) fun e _ hnot ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
  rw [Int.toNat_of_nonpos hnot, pow_zero]

/-- Assuming `RankTwoSubtractionFreeConjecture`, every integral bounded ratio `α` on `𝕃_n^+`
satisfies `f_{𝕃_n^+(2)}(α) ≤ 2^{∑_i α_{ii}}`. -/
theorem optimalConst_rankTwo_le_two_zpow_of_subtractionFree
    (hConj : RankTwoSubtractionFreeConjecture) {n : ℕ} (α : UpperIndex n → ℤ)
    (hα : (fun e ↦ (α e : ℝ)) ∈ boundedRatios (posLorentzianSet n)) :
    optimalConst (rankTwoPosLorentzianSet n) (fun e ↦ (α e : ℝ)) ≤
      (2 : ℝ) ^ (∑ i : Fin n, α (UpperIndex.ofPair i i)) := by
  let αR : UpperIndex n → ℝ := fun e ↦ (α e : ℝ)
  let diagSum : ℤ := ∑ i : Fin n, α (UpperIndex.ofPair i i)
  have hα_rk2 : αR ∈ boundedRatios (rankTwoPosLorentzianSet n) :=
    boundedRatios_anti (fun _ hM ↦ (mem_rankTwoPosLorentzianSet.mp hM).1) hα
  rw [optimalConst_le_iff hα_rk2 (zpow_pos zero_lt_two diagSum)]
  intro M hM
  obtain ⟨hM_pos, hM_rank⟩ := mem_rankTwoPosLorentzianSet.mp hM
  have h2M_lor : (2 : ℝ) • M ∈ lorentzianSet n :=
    mem_lorentzianSet.mpr (hM_pos.1.smul_nonneg zero_le_two)
  have h2M_rank : ((2 : ℝ) • M).rank ≤ 2 := by
    rw [rank_smul_real_ne_zero two_ne_zero]
    exact hM_rank
  obtain ⟨a, b, ha, hb, h2M_eq⟩ :=
    exists_nonneg_linearProdPoly_of_isLorentzian_rank_le_two h2M_lor h2M_rank
  let v : Fin n ⊕ Fin n → ℝ := Sum.elim a b
  have hv_nn : ∀ s : Fin n ⊕ Fin n, 0 ≤ v s := fun s ↦ by
    rcases s with i | i
    · exact ha i
    · exact hb i
  have hcoeff := (rankTwoSubtractionFreeConjecture_iff.mp hConj) n α hα
  have heval_nn := eval_nonneg_of_coeff_nonneg hcoeff hv_nn
  simp only [map_sub, map_mul, map_prod, map_pow, MvPolynomial.eval_C] at heval_nn
  have hp_eval : ∀ e : UpperIndex n,
      (MvPolynomial.eval v) (genericLinearProdHessian n e.1.1 e.1.2) =
        ((2 : ℝ) • M) e.1.1 e.1.2 := fun e ↦ by
    rw [h2M_eq, scalarHessian_linearProdPoly_apply, genericLinearProdHessian_apply]
    simp [v]
  simp_rw [hp_eval] at heval_nn
  have hneg_eq :
      (∏ e ∈ Finset.univ.filter fun e : UpperIndex n ↦ α e < 0,
        (((2 : ℝ) • M) e.1.1 e.1.2) ^ (-α e).toNat) =
      ∏ e : UpperIndex n, (((2 : ℝ) • M) e.1.1 e.1.2) ^ (-α e).toNat := by
    simpa only [neg_pos] using
      prod_filter_pos_toNat_eq_univ (fun e : UpperIndex n ↦ ((2 : ℝ) • M) e.1.1 e.1.2)
        (fun e ↦ -α e)
  have hpos_eq :
      (∏ e ∈ Finset.univ.filter fun e : UpperIndex n ↦ 0 < α e,
        (((2 : ℝ) • M) e.1.1 e.1.2) ^ (α e).toNat) =
      ∏ e : UpperIndex n, (((2 : ℝ) • M) e.1.1 e.1.2) ^ (α e).toNat :=
    prod_filter_pos_toNat_eq_univ (fun e : UpperIndex n ↦ ((2 : ℝ) • M) e.1.1 e.1.2) α
  rw [hneg_eq, hpos_eq] at heval_nn
  have h2M_entry_pos : ∀ i j : Fin n, 0 < ((2 : ℝ) • M) i j := fun i j ↦ by
    rw [Matrix.smul_apply, smul_eq_mul]
    exact mul_pos zero_lt_two (hM_pos.2 i j)
  have hden_pos : 0 < ∏ e : UpperIndex n, (((2 : ℝ) • M) e.1.1 e.1.2) ^ (-α e).toNat :=
    Finset.prod_pos fun e _ ↦ pow_pos (h2M_entry_pos e.1.1 e.1.2) _
  have hmon_div :
      ratioMonomial ((2 : ℝ) • M) αR =
        (∏ e : UpperIndex n, (((2 : ℝ) • M) e.1.1 e.1.2) ^ (α e).toNat) /
          (∏ e : UpperIndex n, (((2 : ℝ) • M) e.1.1 e.1.2) ^ (-α e).toNat) := by
    rw [ratioMonomial_def, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun e _ ↦ ?_
    have hz : (α e : ℝ) = ((α e).toNat : ℝ) - ((-α e).toNat : ℝ) := by
      by_cases h0 : 0 ≤ α e
      · have h1 : ((α e).toNat : ℝ) = (α e : ℝ) := by exact_mod_cast Int.toNat_of_nonneg h0
        simp [h1, Int.toNat_of_nonpos (neg_nonpos.mpr h0)]
      · push Not at h0
        have h2 : ((-α e).toNat : ℝ) = -(α e : ℝ) := by
          exact_mod_cast Int.toNat_of_nonneg (neg_nonneg.mpr (le_of_lt h0))
        simp [Int.toNat_of_nonpos (le_of_lt h0), h2]
    dsimp only [αR]
    rw [hz, Real.rpow_sub (h2M_entry_pos e.1.1 e.1.2), Real.rpow_natCast, Real.rpow_natCast]
  have h2M_scale : (2 : ℝ) • M = scaleMatrix (fun _ ↦ Real.sqrt 2) M := by
    refine Matrix.ext fun i j ↦ ?_
    rw [Matrix.smul_apply, smul_eq_mul, scaleMatrix_apply, Real.mul_self_sqrt zero_le_two]
  have hbal := balancing_of_mem_boundedRatios (posLorentzianSet_nonempty_all n)
    (posLorentzianSet_pos n) (fun _ hc _ hp ↦ scaleMatrix_mem_posLorentzian hc hp) hα
  have hmon_inv : ratioMonomial ((2 : ℝ) • M) αR = ratioMonomial M αR := by
    rw [h2M_scale, ratioMonomial_scaleMatrix (fun _ ↦ Real.sqrt_pos.mpr zero_lt_two) hM_pos.2 αR]
    have hprod_one :
        (∏ i : Fin n,
          (Real.sqrt 2) ^ (2 * αR (UpperIndex.ofPair i i) +
            ∑ j ∈ Finset.univ.erase i, αR (UpperIndex.ofPair i j))) = 1 := by
      refine Finset.prod_eq_one fun i _ ↦ ?_
      have h0 : 2 * αR (UpperIndex.ofPair i i) +
          ∑ j ∈ Finset.univ.erase i, αR (UpperIndex.ofPair i j) = 0 := by linarith [hbal i]
      rw [h0, Real.rpow_zero]
    rw [hprod_one, one_mul]
  rw [← hmon_inv, hmon_div, div_le_iff₀ hden_pos]
  linarith

end Papers.arxiv_2510_25030
