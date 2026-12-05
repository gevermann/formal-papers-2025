module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nian Shao, "A structural bound for cluster
   robustness of randomized small-block Lanczos", arXiv:2507.10144 (v2),
   https://arxiv.org/abs/2507.10144. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_10144.LowRankRitzBasics

import PaperLib.Analysis.Matrix.Interlacing
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Rayleigh-Ritz Spectral Bounds, Subcolumn Embeddings, and Chebyshev Estimates

Intermediate technical bounds for deterministic low-rank Krylov approximation under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`): Ritz eigenvalue interlacing, Ky Fan trace
optimality, linear subspace lifts from tangent bounds, explicit Chebyshev lower bounds,
orthogonal complement constructions, and subcolumn matrix utilities.

## Main declarations

- **Rayleigh-Ritz spectral and Frobenius bounds**:
  `eigenvalues₀_ritzGram_le`, `ritzGram_desc_eigenbasis`,
  `frobenius_norm_sub_topRitzVectors_le_of_range_le`, `frobenius_norm_proj_compl_mul_le`.
- **Polynomial diagonalization, subspace lifts, and Chebyshev estimates**:
  `aeval_eq_mul_diagonal_mul_transpose`, `exists_linear_lift_of_directedProjectionGap_lt_one`,
  `chebReal_ge_of_log_le`, `chebReal_mono_local`,
  `frobenius_norm_mul_of_transpose_mul_self_eq_diagonal`.
- **Orthonormal extensions, subcolumn matrices, and norm/spectral utilities**:
  `exists_orthonormalMatrix_range_eq_of_finrank`, `exists_orth_compl_of_finrank`,
  `castLEEmb`, `castLEEmb_def`, `castLEEmb_apply`, `segEmb`, `segEmb_def`, `segEmb_apply`,
  `subCols`, `subCols_def`, `subCols_apply`, `subCols_col`, `subCols_transpose_mul_self`,
  `subCols_transpose_mul_disjoint`, `subCols_seg_mul_transpose_add`, `subCols_seg_congr_len`,
  `subCols_seg_two_mul_transpose`, `l2OpNorm_diagonal_le`, `antitone_filter_gt_iff_lt_card`,
  `l2OpNorm_mul4_le`.

## Source correspondence

- `arXiv_new.tex`, Section 3.2.3 (`\label{cor:lr}`, lines
  1134–1154, citing `[Meyer2023, Thm. 2]`): Rayleigh-Ritz interlacing/optimality, tangent-based
  linear lifts, Chebyshev bounds, and subcolumn matrix decomposition lemmas supporting
  `meyer_lowRank_and_ritz_of_tan_le`.
-/

public section

namespace Papers.arxiv_2507_10144

open Polynomial
open scoped InnerProductSpace Matrix

/-! ### 1. Rayleigh-Ritz Interlacing and Ky Fan / Frobenius Optimality -/

section RitzBounds

/-- Descending eigenvalues of `ritzGram (A_hatᵀ * A_hat) Z` are bounded above by the squared
singular values of `A_hat` when `Zᵀ * Z = 1`. -/
theorem eigenvalues₀_ritzGram_le {N n p : ℕ} (A_hat : Matrix (Fin N) (Fin n) ℝ)
    {Z : Matrix (Fin n) (Fin p) ℝ} (hZ : Zᵀ * Z = 1)
    (hH : (ritzGram (A_hatᵀ * A_hat) Z).IsHermitian) (i : Fin (Fintype.card (Fin p))) :
    hH.eigenvalues₀ i ≤ (A_hat.toEuclideanLin.singularValues i.1) ^ 2 := by
  have hA : (A_hatᵀ * A_hat).IsHermitian := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.isHermitian_conjTranspose_mul_self A_hat
  have hinter := Matrix.Interlaces.conjTranspose_mul_mul hA
    (by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hZ)
  have hcard := hinter.card_le; have hpn : p ≤ n := by simpa only [Fintype.card_fin] using hcard
  have hip : i.1 < p := by simpa only [Fintype.card_fin] using i.2
  have hup := hinter.eigenvaluesInc_le i.rev
  rw [Matrix.IsHermitian.eigenvaluesInc_congr
      (by rw [ritzGram_def, Matrix.conjTranspose_eq_transpose_of_trivial])
      (Matrix.isHermitian_conjTranspose_mul_mul Z hA) hH,
    Matrix.IsHermitian.eigenvaluesInc_rev_eq_eigenvalues₀,
    show (⟨i.rev.1 + (Fintype.card (Fin n) - Fintype.card (Fin p)),
        by have := i.2; have := hcard; omega⟩ : Fin (Fintype.card (Fin n))) =
        (Fin.castLE hcard i).rev from
      Fin.ext (by simp only [Fin.val_rev, Fin.val_castLE, Fintype.card_fin]; omega),
    Matrix.IsHermitian.eigenvaluesInc_rev_eq_eigenvalues₀] at hup
  have hsq := singularValues_sq_eq_eigenvalues₀ A_hat ⟨i.1, hip.trans_le hpn⟩
  rw [show Fin.cast (Fintype.card_fin n).symm ⟨i.1, hip.trans_le hpn⟩ = Fin.castLE hcard i by
    ext; rfl] at hsq
  exact hup.trans_eq hsq.symm

private lemma kyFan_sum_le {p k r : ℕ} (hrk : r ≤ k) (hkp : k ≤ p) {μ w : Fin p → ℝ}
    (hμ0 : ∀ s, 0 ≤ μ s) (hμ_anti : Antitone μ)
    (hw0 : ∀ s, 0 ≤ w s) (hw1 : ∀ s, w s ≤ 1) (hw_sum : ∑ s : Fin p, w s = r) :
    ∑ s : Fin p, μ s * w s ≤ ∑ s ∈ Finset.univ.filter (fun s : Fin p ↦ s.1 < k), μ s := by
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · obtain rfl := Nat.le_zero.mp hrk
    simp [(Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hw0 j).mp (by simpa using hw_sum)]
  · let k1 : Fin p := ⟨k - 1, by omega⟩
    let S_lt := Finset.univ.filter (fun s : Fin p ↦ s.1 < k)
    let S_ge := Finset.univ.filter (fun s : Fin p ↦ ¬ s.1 < k)
    have hpart (f : Fin p → ℝ) :
        ∑ s : Fin p, f s = (∑ s ∈ S_lt, f s) + ∑ s ∈ S_ge, f s :=
      (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    have h1 := Finset.sum_le_sum fun s (hs : s ∈ S_lt) ↦ mul_le_mul_of_nonpos_right
      (hμ_anti (show s ≤ k1 from Fin.le_def.mpr
        (by have := (Finset.mem_filter.mp hs).2; change s.1 ≤ k - 1; omega)))
      (sub_nonpos.mpr (hw1 s))
    have h2 := Finset.sum_le_sum fun s (hs : s ∈ S_ge) ↦ mul_le_mul_of_nonneg_right
      (hμ_anti (show k1 ≤ s from Fin.le_def.mpr
        (by have := (Finset.mem_filter.mp hs).2; change k - 1 ≤ s.1; omega))) (hw0 s)
    have hdiff : (∑ s : Fin p, μ s * w s) - ∑ s ∈ S_lt, μ s =
        (∑ s ∈ S_lt, μ s * (w s - 1)) + ∑ s ∈ S_ge, μ s * w s := by
      rw [hpart (fun s ↦ μ s * w s)]; simp only [mul_sub, mul_one, Finset.sum_sub_distrib]; ring
    have hrhs : (∑ s ∈ S_lt, μ k1 * (w s - 1)) + ∑ s ∈ S_ge, μ k1 * w s =
        μ k1 * ((r : ℝ) - (k : ℝ)) := by
      rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_add]; congr 1
      have hw_part := hpart w; rw [hw_sum] at hw_part
      simp [Finset.sum_sub_distrib, Fin.card_filter_val_lt, min_eq_right hkp, S_lt] at hw_part ⊢
      linarith only [hw_part]
    linarith only [hdiff.trans_le ((add_le_add h1 h2).trans (hrhs.le.trans
      (mul_nonpos_of_nonneg_of_nonpos (hμ0 k1) (sub_nonpos.mpr (Nat.cast_le.mpr hrk)))))]

/-- Descending orthonormal eigenbasis of `ritzGram (A_hatᵀ * A_hat) Z` extending the columns of
`topRitzVectors`. -/
theorem ritzGram_desc_eigenbasis {N n p : ℕ}
    (A_hat : Matrix (Fin N) (Fin n) ℝ) (hA : (A_hatᵀ * A_hat).IsHermitian)
    (Z : Matrix (Fin n) (Fin p) ℝ) :
    let A := A_hatᵀ * A_hat; let hH := ritzGram_isHermitian hA Z
    let μ : Fin p → ℝ := fun s ↦ hH.eigenvalues₀ (finCongr (Fintype.card_fin p).symm s)
    ∃ U_H : Matrix (Fin p) (Fin p) ℝ,
      U_Hᵀ * U_H = 1 ∧ U_H * U_Hᵀ = 1 ∧ U_Hᵀ * ritzGram A Z * U_H = Matrix.diagonal μ ∧
      (∀ s, 0 ≤ μ s) ∧ Antitone μ ∧ ∀ {k : ℕ} (hkp : k ≤ p) (i : Fin k),
        (topRitzVectors A hA Z hkp).col i = (Z * U_H).col (Fin.castLE hkp i) := by
  intro A hH μ
  let ec := finCongr (Fintype.card_fin p).symm
  let π : Fin p ≃ Fin p :=
    ec.trans (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin p))))
  let U0 : Matrix (Fin p) (Fin p) ℝ := hH.eigenvectorUnitary
  let U_H : Matrix (Fin p) (Fin p) ℝ := Matrix.of fun row s ↦ U0 row (π s)
  obtain ⟨hU0tU0, hU0U0t, hdiag0⟩ := herm_unitary_props hH
  have hUHUHt : U_H * U_Hᵀ = 1 := by
    ext s₁ s₂; change ∑ s : Fin p, U0 s₁ (π s) * U0 s₂ (π s) = _
    rw [π.sum_comp fun x ↦ U0 s₁ x * U0 s₂ x]; exact congrFun (congrFun hU0U0t s₁) s₂
  have hUHtUH : U_Hᵀ * U_H = 1 := by
    ext s₁ s₂; change (U0ᵀ * U0) (π s₁) (π s₂) = _
    rw [hU0tU0, Matrix.one_apply, Matrix.one_apply, if_congr π.injective.eq_iff rfl rfl]
  have hUH_diag : U_Hᵀ * ritzGram A Z * U_H = Matrix.diagonal μ := by
    ext s₁ s₂
    rw [show (U_Hᵀ * ritzGram A Z * U_H) s₁ s₂ = (U0ᵀ * ritzGram A Z * U0) (π s₁) (π s₂) by
        simp only [Matrix.mul_apply, Matrix.transpose_apply, U_H, Matrix.of_apply],
      hdiag0, Matrix.diagonal_apply, Matrix.diagonal_apply, if_congr π.injective.eq_iff rfl rfl]
    split_ifs with hs
    · subst hs; exact hH.eigenvalues_apply_equivOfCardEq (ec s₁)
    · rfl
  have hμ0 (s : Fin p) : 0 ≤ μ s := by
    have hdiag_s := congrArg (fun M : Matrix (Fin p) (Fin p) ℝ ↦ M s s) hUH_diag
    have hprod : U_Hᵀ * ritzGram A Z * U_H = (A_hat * Z * U_H)ᵀ * (A_hat * Z * U_H) := by
      simp only [ritzGram_def, A, Matrix.transpose_mul, Matrix.mul_assoc]
    rw [Matrix.diagonal_apply_eq, hprod, Matrix.mul_apply] at hdiag_s
    rw [← hdiag_s]; exact Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  refine ⟨U_H, hUHtUH, hUHUHt, hUH_diag, hμ0, fun _ _ h ↦ hH.eigenvalues₀_antitone h,
    fun hkp i ↦ ?_⟩
  ext row; simp only [Matrix.col_apply, topRitzVectors_apply, Matrix.mul_apply, U_H,
    Matrix.of_apply, π, Equiv.trans_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ by congr 2

open scoped Matrix.Norms.Frobenius in
/-- Top-`k` Ritz vectors minimize the Frobenius approximation error `‖A_hat - A_hat * B * Bᵀ‖_F`
over all orthonormal `r`-column matrices `B` (`r ≤ k`) whose columns lie in `range Z`. -/
theorem frobenius_norm_sub_topRitzVectors_le_of_range_le {N n p k r : ℕ}
    (A_hat : Matrix (Fin N) (Fin n) ℝ) (hA : (A_hatᵀ * A_hat).IsHermitian)
    {Z : Matrix (Fin n) (Fin p) ℝ} (hZ : Zᵀ * Z = 1) (hkp : k ≤ p) (hrk : r ≤ k)
    {B : Matrix (Fin n) (Fin r) ℝ} (hB : Bᵀ * B = 1)
    (hB_mem : ∀ a : Fin r, WithLp.toLp 2 (B.col a) ∈ LinearMap.range Z.toEuclideanLin) :
    ‖A_hat - A_hat * topRitzVectors (A_hatᵀ * A_hat) hA Z hkp *
        (topRitzVectors (A_hatᵀ * A_hat) hA Z hkp)ᵀ‖ ≤ ‖A_hat - A_hat * B * Bᵀ‖ := by
  let A := A_hatᵀ * A_hat; let V := topRitzVectors A hA Z hkp
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [frobenius_norm_sq_sub_mul_transpose_of_orthonormal A_hat
      (topRitzVectors_transpose_mul_self A hA Z hZ hkp),
    frobenius_norm_sq_sub_mul_transpose_of_orthonormal A_hat hB]
  refine sub_le_sub_left ?_ _; have hH := ritzGram_isHermitian hA Z
  have hV_sum : ∑ i : Fin k, ‖A_hat.toEuclideanLin (WithLp.toLp 2 (V.col i))‖ ^ 2 =
      ∑ i : Fin k, hH.eigenvalues₀ (Fin.castLE (hkp.trans_eq (Fintype.card_fin p).symm) i) :=
    Finset.sum_congr rfl fun i _ ↦ norm_toEuclideanLin_col_topRitzVectors_sq A_hat Z hkp hH i
  let C : Matrix (Fin p) (Fin r) ℝ := Zᵀ * B
  have hZC : Z * C = B := mul_transpose_mul_eq_self_of_range hZ hB_mem
  have hCtC : Cᵀ * C = 1 := by
    rw [show Cᵀ * C = (Z * C)ᵀ * B by
      simp only [C, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc], hZC, hB]
  obtain ⟨U_H, _, hUHUHt, hUH_diag, hμ0, hμ_anti, _⟩ := ritzGram_desc_eigenbasis A_hat hA Z
  let μ : Fin p → ℝ := fun s ↦ hH.eigenvalues₀ (finCongr (Fintype.card_fin p).symm s)
  let D : Matrix (Fin p) (Fin r) ℝ := U_Hᵀ * C
  have hDtD : Dᵀ * D = 1 := by
    calc Dᵀ * D = Cᵀ * (U_H * U_Hᵀ) * C := by simp [D, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hUHUHt, Matrix.mul_one, hCtC]
  have hBAB : Bᵀ * (A_hatᵀ * A_hat) * B = Dᵀ * Matrix.diagonal μ * D := by
    calc Bᵀ * A * B = Cᵀ * ritzGram A Z * C := by
          rw [← hZC, Matrix.transpose_mul, ritzGram_def]; simp only [Matrix.mul_assoc]
      _ = Cᵀ * (U_H * (U_Hᵀ * ritzGram A Z * U_H) * U_Hᵀ) * C := by
          simp only [Matrix.mul_assoc, ← Matrix.mul_assoc U_H U_Hᵀ (ritzGram A Z), hUHUHt,
            Matrix.one_mul, Matrix.mul_one]
      _ = Dᵀ * Matrix.diagonal μ * D := by
          rw [hUH_diag]; simp only [D, μ, Matrix.transpose_mul, Matrix.mul_assoc]; rfl
  let w : Fin p → ℝ := fun s ↦ ∑ a : Fin r, D s a ^ 2
  have hB_sum : ∑ a : Fin r, ‖A_hat.toEuclideanLin (WithLp.toLp 2 (B.col a))‖ ^ 2 =
      ∑ s : Fin p, μ s * w s := by
    simp_rw [norm_sq_toEuclideanLin_col A_hat B, hBAB]
    have hdiag (a : Fin r) :
        (Dᵀ * Matrix.diagonal μ * D) a a = ∑ s : Fin p, μ s * D s a ^ 2 := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply, mul_ite,
        mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    simp_rw [hdiag]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun s _ ↦ by rw [← Finset.mul_sum]
  have hw1 (s : Fin p) : w s ≤ 1 := by
    have hsq := pow_le_pow_left₀ (norm_nonneg _)
      (norm_toEuclideanLin_le_l2OpNorm Dᵀ (EuclideanSpace.single s 1)) 2
    have hsum_w : ‖Dᵀ.toEuclideanLin (EuclideanSpace.single s 1)‖ ^ 2 = w s := by
      rw [EuclideanSpace.norm_sq_eq]; refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [show (Dᵀ.toEuclideanLin (EuclideanSpace.single s 1)) a = D s a by
        simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, EuclideanSpace.single],
        Real.norm_eq_abs, sq_abs]
    simp only [EuclideanSpace.single, PiLp.norm_single, norm_one, mul_one, hsum_w] at hsq
    exact hsq.trans (pow_le_one₀ (Matrix.l2OpNorm_nonneg _) (l2OpNorm_transpose_le_one hDtD))
  have hw_sum : ∑ s : Fin p, w s = (r : ℝ) := by
    dsimp only [w]; rw [Finset.sum_comm]
    have hcol (a : Fin r) : ∑ s : Fin p, D s a ^ 2 = 1 := by
      simpa [Matrix.mul_apply, sq] using congrArg (fun M : Matrix (Fin r) (Fin r) ℝ ↦ M a a) hDtD
    simp [hcol]
  have hsum_V : ∑ i : Fin k, hH.eigenvalues₀
      (Fin.castLE (hkp.trans_eq (Fintype.card_fin p).symm) i) =
      ∑ s ∈ Finset.univ.filter (fun s : Fin p ↦ s.1 < k), μ s :=
    Finset.sum_bij (fun i _ ↦ Fin.castLE hkp i)
      (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩)
      (fun _ _ _ _ h ↦ Fin.castLE_injective hkp h)
      (fun s hs ↦ ⟨⟨s.1, (Finset.mem_filter.mp hs).2⟩, Finset.mem_univ _, by ext; rfl⟩)
      (fun _ _ ↦ by dsimp only [μ]; congr 1)
  rw [hB_sum, hV_sum, hsum_V]
  exact kyFan_sum_le hrk hkp hμ0 hμ_anti (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hw1
    hw_sum

open scoped Matrix.Norms.Frobenius in
/-- Residual Frobenius bound for orthogonal complement projection `1 - U₂ * U₂ᵀ` acting on
`Q₂ᵀ * A_hatᵀ` when `Q₂ᵀ * (A_hatᵀ * A_hat) * Q₂ = diag(μ₂)` with `μ₂ ≤ lamMax`. -/
theorem frobenius_norm_proj_compl_mul_le {N n m₂ s : ℕ}
    (A_hat : Matrix (Fin N) (Fin n) ℝ) {Q₂ : Matrix (Fin n) (Fin m₂) ℝ} {μ₂ : Fin m₂ → ℝ}
    (hQ₂A : Q₂ᵀ * (A_hatᵀ * A_hat) * Q₂ = Matrix.diagonal μ₂)
    {lamMax : ℝ} (hμ₂ : ∀ j : Fin m₂, μ₂ j ≤ lamMax)
    {U₂ : Matrix (Fin m₂) (Fin s) ℝ} (hU₂ : U₂ᵀ * U₂ = 1) (hsm₂ : s ≤ m₂) :
    ‖(1 - U₂ * U₂ᵀ) * (Q₂ᵀ * A_hatᵀ)‖ ^ 2 ≤ lamMax * ((m₂ - s : ℕ) : ℝ) := by
  rw [← frobenius_norm_transpose ((1 - U₂ * U₂ᵀ) * (Q₂ᵀ * A_hatᵀ))]
  have htr : ((1 - U₂ * U₂ᵀ) * (Q₂ᵀ * A_hatᵀ))ᵀ = (A_hat * Q₂) * (1 - U₂ * U₂ᵀ) := by
    simp only [Matrix.transpose_mul, Matrix.transpose_sub, Matrix.transpose_one,
      Matrix.transpose_transpose]
  have hbound (y : EuclideanSpace ℝ (Fin m₂)) :
      ‖(A_hat * Q₂).toEuclideanLin y‖ ^ 2 ≤ lamMax * ‖y‖ ^ 2 := by
    have hprod : (A_hat * Q₂)ᵀ * (A_hat * Q₂) = Matrix.diagonal μ₂ := by
      rw [Matrix.transpose_mul, ← hQ₂A]; simp only [Matrix.mul_assoc]
    rw [← inner_transpose_mul_self (A_hat * Q₂) y, hprod, PiLp.inner_apply,
      EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    change (Matrix.diagonal μ₂ *ᵥ y.ofLp) j * starRingEnd ℝ (y.ofLp j) ≤ lamMax * ‖y.ofLp j‖ ^ 2
    rw [Matrix.mulVec_diagonal, conj_trivial, Real.norm_eq_abs, sq_abs]
    exact (by ring : μ₂ j * y.ofLp j * y.ofLp j = μ₂ j * y.ofLp j ^ 2) ▸
      mul_le_mul_of_nonneg_right (hμ₂ j) (sq_nonneg _)
  have hproj_norm : ‖(1 - U₂ * U₂ᵀ : Matrix (Fin m₂) (Fin m₂) ℝ)‖ ^ 2 = ((m₂ - s : ℕ) : ℝ) := by
    rw [show (1 - U₂ * U₂ᵀ : Matrix (Fin m₂) (Fin m₂) ℝ) =
        1 - (1 : Matrix (Fin m₂) (Fin m₂) ℝ) * U₂ * U₂ᵀ by rw [Matrix.one_mul],
      frobenius_norm_sq_sub_mul_transpose_of_orthonormal _ hU₂]
    have hone : ‖(1 : Matrix (Fin m₂) (Fin m₂) ℝ)‖ ^ 2 = (m₂ : ℝ) := by
      rw [frobenius_norm_sq_eq_sum_col]; simp
    have hcol (a : Fin s) :
        ‖(1 : Matrix (Fin m₂) (Fin m₂) ℝ).toEuclideanLin (WithLp.toLp 2 (U₂.col a))‖ ^ 2 = 1 := by
      rw [toEuclideanLin_one_apply, EuclideanSpace.norm_sq_eq]
      simpa [Matrix.mul_apply, sq] using congrArg (fun M : Matrix (Fin s) (Fin s) ℝ ↦ M a a) hU₂
    simp only [hone, hcol, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one, Nat.cast_sub hsm₂]
  rw [htr, frobenius_norm_sq_eq_sum_col]
  calc ∑ j : Fin m₂, ‖((A_hat * Q₂) * (1 - U₂ * U₂ᵀ)).toEuclideanLin
          (EuclideanSpace.single j 1)‖ ^ 2
      ≤ ∑ j : Fin m₂, lamMax *
          ‖(1 - U₂ * U₂ᵀ).toEuclideanLin (EuclideanSpace.single j 1)‖ ^ 2 :=
          Finset.sum_le_sum fun j _ ↦ by rw [toEuclideanLin_mul_apply]; exact hbound _
    _ = lamMax * ((m₂ - s : ℕ) : ℝ) := by
          rw [← Finset.mul_sum, ← frobenius_norm_sq_eq_sum_col, hproj_norm]

end RitzBounds

/-! ### 2. Polynomial Diagonalization, Linear Lifts, and Chebyshev Lower Bounds -/

section ChebyshevLifts

/-- Spectral diagonalization of `aeval A p` when `E` orthogonally diagonalizes `A`. -/
theorem aeval_eq_mul_diagonal_mul_transpose {n : ℕ}
    {A E : Matrix (Fin n) (Fin n) ℝ} (hEtE : Eᵀ * E = 1) (hEEt : E * Eᵀ = 1)
    {d : Fin n → ℝ} (hEtAE : Eᵀ * A * E = Matrix.diagonal d) (p : ℝ[X]) :
    aeval A p = E * Matrix.diagonal (fun j ↦ p.eval (d j)) * Eᵀ := by
  have hA : A = E * Matrix.diagonal d * Eᵀ := by
    calc A = (E * Eᵀ) * A * (E * Eᵀ) := by rw [hEEt, Matrix.one_mul, Matrix.mul_one]
      _ = E * (Eᵀ * A * E) * Eᵀ := by simp only [Matrix.mul_assoc]
      _ = E * Matrix.diagonal d * Eᵀ := by rw [hEtAE]
  have hpow (m : ℕ) : A ^ m = E * Matrix.diagonal (fun j ↦ d j ^ m) * Eᵀ := by
    induction m with
    | zero => simp only [pow_zero, Matrix.diagonal_one, Matrix.mul_one, hEEt]
    | succ m ih =>
      rw [pow_succ, ih, hA]
      calc (E * Matrix.diagonal (fun j ↦ d j ^ m) * Eᵀ) * (E * Matrix.diagonal d * Eᵀ)
          = E * (Matrix.diagonal (fun j ↦ d j ^ m) * (Eᵀ * E) * Matrix.diagonal d) * Eᵀ := by
              simp only [Matrix.mul_assoc]
        _ = E * Matrix.diagonal (fun j ↦ d j ^ (m + 1)) * Eᵀ := by
              rw [hEtE, Matrix.mul_one, Matrix.diagonal_mul_diagonal]; simp only [pow_succ]
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, hp, hq, ← Matrix.add_mul, ← Matrix.mul_add, Matrix.diagonal_add]; simp [eval_add]
  | monomial m c =>
    rw [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, hpow m]
    ext a b; simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.diagonal_apply, eval_monomial,
      smul_eq_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Existence of a linear lift `L : U →ₗ[ℝ] Wd` inverting `U.starProjection` with orthogonal
remainder bounded by `γ ‖u‖` whenever `U.directedProjectionGap Wd < 1` and
`tan (principalAngles U Wd 0) ≤ γ`. -/
theorem exists_linear_lift_of_directedProjectionGap_lt_one {n : ℕ}
    (U Wd : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (hgap : U.directedProjectionGap Wd < 1) {γ : ℝ}
    (htan : Real.tan (U.principalAngles Wd 0) ≤ γ) :
    ∃ L : U →ₗ[ℝ] EuclideanSpace ℝ (Fin n),
      (∀ u : U, L u ∈ Wd) ∧ (∀ u : U, U.starProjection (L u) = u) ∧
      (∀ u : U, ‖Uᗮ.starProjection (L u)‖ ≤ γ * ‖u‖) := by
  let P : Wd →ₗ[ℝ] U := U.orthogonalProjectionOnto.toLinearMap ∘ₗ Wd.subtype
  let K : Submodule ℝ Wd := LinearMap.ker P; let P_K : Kᗮ →ₗ[ℝ] U := P ∘ₗ K.orthogonal.subtype
  have hPK_inj : Function.Injective P_K := (injective_iff_map_eq_zero _).mpr fun x hx ↦
    Subtype.ext (inner_self_eq_zero.mp (Submodule.inner_left_of_mem_orthogonal hx x.2))
  have hPK_surj : Function.Surjective P_K := fun u ↦ by
    obtain ⟨w₀, hw₀_mem, hw₀_proj, _⟩ :=
      exists_starProjection_eq_and_norm_orthogonal_le_tan U Wd hgap u.2
    let w₀' : Wd := ⟨w₀, hw₀_mem⟩
    refine ⟨⟨Kᗮ.starProjection w₀', Kᗮ.starProjection_apply_mem w₀'⟩, ?_⟩
    have hP_add : P (K.starProjection w₀') + P (Kᗮ.starProjection w₀') = P w₀' := by
      rw [← map_add, K.starProjection_add_starProjection_orthogonal]
    rw [show P (K.starProjection w₀') = 0 from K.starProjection_apply_mem w₀', zero_add] at hP_add
    exact hP_add.trans (Subtype.ext hw₀_proj)
  let e_lift := LinearEquiv.ofBijective P_K ⟨hPK_inj, hPK_surj⟩
  let L : U →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    Wd.subtype ∘ₗ K.orthogonal.subtype ∘ₗ e_lift.symm.toLinearMap
  refine ⟨L, fun u ↦ (e_lift.symm u : Wd).2,
    fun u ↦ congrArg Subtype.val (e_lift.apply_symm_apply u), fun u ↦ ?_⟩
  obtain ⟨w₀, hw₀_mem, hw₀_proj, hw₀_orth⟩ :=
    exists_starProjection_eq_and_norm_orthogonal_le_tan U Wd hgap u.2
  let w₀' : Wd := ⟨w₀, hw₀_mem⟩; let w₂ : Kᗮ := e_lift.symm u
  have hw_diff_K : w₀' - (w₂ : Wd) ∈ K := by
    change P (w₀' - (w₂ : Wd)) = 0
    rw [map_sub, sub_eq_zero, show P w₀' = u from Subtype.ext hw₀_proj,
      show P (w₂ : Wd) = u from e_lift.apply_symm_apply u]
  have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (w₂ : Wd) (w₀' - (w₂ : Wd))
    (Submodule.inner_left_of_mem_orthogonal hw_diff_K w₂.2)
  rw [add_sub_cancel] at hpyth; simp only [← sq] at hpyth
  have hw_le : ‖L u‖ ^ 2 ≤ ‖w₀‖ ^ 2 := by
    change ‖(w₂ : Wd)‖ ^ 2 ≤ ‖w₀'‖ ^ 2; linarith only [hpyth, sq_nonneg ‖w₀' - (w₂ : Wd)‖]
  have hproj_L := Submodule.norm_sq_eq_add_norm_sq_starProjection (L u) U
  have hproj_w0 := Submodule.norm_sq_eq_add_norm_sq_starProjection w₀ U
  rw [show U.starProjection (L u) = u from congrArg Subtype.val (e_lift.apply_symm_apply u)]
    at hproj_L; rw [hw₀_proj] at hproj_w0
  have hsq_orth : ‖Uᗮ.starProjection (L u)‖ ^ 2 ≤ (γ * ‖u‖) ^ 2 :=
    (by linarith only [hw_le, hproj_L, hproj_w0] :
        ‖Uᗮ.starProjection (L u)‖ ^ 2 ≤ ‖Uᗮ.starProjection w₀‖ ^ 2).trans
      (pow_le_pow_left₀ (norm_nonneg _)
        (hw₀_orth.trans (mul_le_mul_of_nonneg_right htan (norm_nonneg _))) 2)
  have htan_nn : 0 ≤ Real.tan (U.principalAngles Wd 0) :=
    Real.tan_nonneg_of_nonneg_of_le_pi_div_two (U.principalAngles_nonneg Wd 0)
      (U.principalAngles_le_pi_div_two Wd 0)
  exact le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (htan_nn.trans htan) (norm_nonneg _))
    hsq_orth

/-- Explicit exponential lower bound on `chebReal m x` when
`m ≥ 10 / √ε₀ * (log(1/ε₀) + log(1+γ) + 1)` and `x ≥ c * (1 + ε₀ / 2)`. -/
theorem chebReal_ge_of_log_le {ε₀ γ c x : ℝ} (hε0 : 0 < ε₀) (hε_le : ε₀ ≤ 1 / 2)
    (hγ : 0 ≤ γ) (hc : 1 ≤ c) (hx : c * (1 + ε₀ / 2) ≤ x) {m : ℕ}
    (hm : 10 / Real.sqrt ε₀ * (Real.log (1 / ε₀) + Real.log (1 + γ) + 1) ≤ m) :
    c * (64 * (1 + γ) / ε₀ ^ 2) ≤ chebReal m x := by
  set x₀ : ℝ := 1 + ε₀ / 2; set s : ℝ := Real.sqrt ε₀
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hε0
  have hx0_ge : 1 ≤ x₀ := by dsimp only [x₀]; linarith only [hε0]
  have hsqrt_ge : s ≤ Real.sqrt (x₀ ^ 2 - 1) := Real.sqrt_le_sqrt
    (by have : x₀ ^ 2 - 1 = ε₀ + ε₀ ^ 2 / 4 := by dsimp only [x₀]; ring
        linarith only [this, sq_nonneg ε₀])
  set r : ℝ := x₀ + Real.sqrt (x₀ ^ 2 - 1); set y : ℝ := s / (1 + s)
  have hr_ge_1s : 1 + s ≤ r := by dsimp only [r, x₀]; linarith only [hε0, hsqrt_ge]
  have hs_lt1 : s < 1 :=
    (show (1 : ℝ) = Real.sqrt 1 by simp) ▸ Real.sqrt_lt_sqrt hε0.le (by linarith only [hε_le])
  have hexp_r : Real.exp (s / 2) ≤ r := by
    have h1y_eq : 1 - y = 1 / (1 + s) := by dsimp only [y]; field_simp; ring
    have h1y_pos : 0 < 1 - y := by rw [h1y_eq]; positivity
    have hexp_y : Real.exp y ≤ (1 - y)⁻¹ := by
      have hneg : 1 - y ≤ (Real.exp y)⁻¹ := by
        rw [← Real.exp_neg]; linarith only [Real.add_one_le_exp (-y)]
      simpa only [inv_inv] using inv_anti₀ h1y_pos hneg
    exact (Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_left hs_pos.le (by positivity) (by linarith only [hs_lt1]))).trans
      (hexp_y.trans ((by rw [h1y_eq, one_div, inv_inv] : (1 - y)⁻¹ = 1 + s) ▸ hr_ge_1s))
  have hlog_ε0 : 0 ≤ Real.log (1 / ε₀) :=
    Real.log_nonneg (by rw [le_div_iff₀ hε0]; linarith only [hε0, hε_le])
  have hlog_γ : 0 ≤ Real.log (1 + γ) := Real.log_nonneg (by linarith only [hγ])
  have hm_pos : 1 ≤ m := by
    have h10 : (1 : ℝ) ≤ 10 / s := by rw [le_div_iff₀ hs_pos]; linarith only [hs_lt1]
    have hm1 : (1 : ℝ) ≤ m := le_trans (by nlinarith only [h10, hlog_ε0, hlog_γ]) hm
    exact_mod_cast hm1
  have hexp_arg : 2 * Real.log (1 / ε₀) + Real.log (1 + γ) + 5 ≤ (m : ℝ) * (s / 2) := by
    have hm' := mul_le_mul_of_nonneg_right hm (div_nonneg hs_pos.le zero_le_two)
    rw [show 10 / s * (Real.log (1 / ε₀) + Real.log (1 + γ) + 1) * (s / 2) =
      5 * (Real.log (1 / ε₀) + Real.log (1 + γ) + 1) by field_simp [hs_pos.ne']; ring] at hm'
    linarith only [hm', hlog_ε0, hlog_γ]
  have hexp5 : (128 : ℝ) ≤ Real.exp 5 := by
    have hpow : (2.7 : ℝ) ^ 5 ≤ Real.exp 1 ^ 5 :=
      pow_le_pow_left₀ (by norm_num) (by linarith only [Real.exp_one_gt_d9]) 5
    rw [← Real.exp_nat_mul, Nat.cast_ofNat, mul_one] at hpow
    linarith only [hpow, show (128 : ℝ) ≤ (2.7 : ℝ) ^ 5 by norm_num]
  have hexp_lb : 128 * (1 + γ) / ε₀ ^ 2 ≤ r ^ m := by
    have h1 : 128 * (1 + γ) / ε₀ ^ 2 ≤
        Real.exp (2 * Real.log (1 / ε₀) + Real.log (1 + γ) + 5) := by
      rw [Real.exp_add, Real.exp_add, Real.exp_log (by positivity),
        show (2 : ℝ) * Real.log (1 / ε₀) = ((2 : ℕ) : ℝ) * Real.log (1 / ε₀) by norm_num,
        Real.exp_nat_mul, Real.exp_log (by positivity), one_div, inv_pow,
        show (ε₀ ^ 2)⁻¹ * (1 + γ) * Real.exp 5 = Real.exp 5 * (1 + γ) / ε₀ ^ 2 by ring]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hexp5 (by linarith only [hγ]))
        (sq_nonneg _)
    exact h1.trans ((Real.exp_le_exp.mpr hexp_arg).trans
      (by rw [Real.exp_nat_mul]; exact pow_le_pow_left₀ (Real.exp_pos _).le hexp_r m))
  set rx : ℝ := x + Real.sqrt (x ^ 2 - 1)
  have hcr : c * r ≤ rx := by
    have hcx : (c * x₀) ^ 2 ≤ x ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg (zero_le_one.trans hc) (zero_le_one.trans hx0_ge)) hx 2
    have hsq_sub : c ^ 2 * (x₀ ^ 2 - 1) ≤ x ^ 2 - 1 := by
      have hc2 : 1 ≤ c ^ 2 := one_le_pow₀ hc
      linarith only [show c ^ 2 * (x₀ ^ 2 - 1) = (c * x₀) ^ 2 - c ^ 2 by ring, hcx, hc2]
    have hsqrt_c : c * Real.sqrt (x₀ ^ 2 - 1) ≤ Real.sqrt (x ^ 2 - 1) := by
      rw [← Real.sqrt_sq (zero_le_one.trans hc), ← Real.sqrt_mul (sq_nonneg c)]
      exact Real.sqrt_le_sqrt hsq_sub
    dsimp only [r, rx]; linarith only [hx, hsqrt_c]
  have hrxm : c * (128 * (1 + γ) / ε₀ ^ 2) ≤ rx ^ m :=
    (mul_le_mul_of_nonneg_left hexp_lb (zero_le_one.trans hc)).trans
      ((mul_le_mul_of_nonneg_right (le_self_pow₀ hc (by omega)) (by positivity)).trans
        ((mul_pow c r m).symm ▸ pow_le_pow_left₀ (by positivity) hcr m))
  have hx1 : 1 ≤ x := by nlinarith only [hx, hx0_ge, hc]
  have hcheb : rx ^ m / 2 ≤ chebReal m x := half_pow_le_chebReal m hx1
  calc c * (64 * (1 + γ) / ε₀ ^ 2) = (c * (128 * (1 + γ) / ε₀ ^ 2)) / 2 := by ring
    _ ≤ rx ^ m / 2 := div_le_div_of_nonneg_right hrxm zero_le_two
    _ ≤ chebReal m x := hcheb

/-- Monotonicity of `chebReal m` on `[1, ∞)`. -/
theorem chebReal_mono_local (m : ℕ) {x₁ x₂ : ℝ} (hx1 : 1 ≤ x₁) (hx12 : x₁ ≤ x₂) :
    chebReal m x₁ ≤ chebReal m x₂ :=
  chebReal_mono m hx1 hx12

open scoped Matrix.Norms.Frobenius in
/-- Frobenius norm identity `‖M * (Qᵀ * A_hatᵀ)‖_F = ‖M * diag(√lam)‖_F` whenever
`Qᵀ * (A_hatᵀ * A_hat) * Q = diag(lam)` with `0 ≤ lam`. -/
theorem frobenius_norm_mul_of_transpose_mul_self_eq_diagonal {N n m r : ℕ}
    (A_hat : Matrix (Fin N) (Fin n) ℝ) {Q : Matrix (Fin n) (Fin r) ℝ} {lam : Fin r → ℝ}
    (hlam : ∀ a, 0 ≤ lam a) (hQA : Qᵀ * (A_hatᵀ * A_hat) * Q = Matrix.diagonal lam)
    (M : Matrix (Fin m) (Fin r) ℝ) :
    ‖M * (Qᵀ * A_hatᵀ)‖ = ‖M * Matrix.diagonal (fun a ↦ Real.sqrt (lam a))‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [← frobenius_norm_transpose (M * (Qᵀ * A_hatᵀ)),
    ← frobenius_norm_transpose (M * Matrix.diagonal fun a ↦ Real.sqrt (lam a)),
    Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.transpose_transpose, Matrix.diagonal_transpose,
    frobenius_norm_sq_eq_sum_col, frobenius_norm_sq_eq_sum_col]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [toEuclideanLin_mul_apply (A_hat * Q) Mᵀ,
    toEuclideanLin_mul_apply (Matrix.diagonal fun a ↦ Real.sqrt (lam a)) Mᵀ]
  set y := Mᵀ.toEuclideanLin (EuclideanSpace.single j 1)
  have hprod : (A_hat * Q)ᵀ * (A_hat * Q) = Matrix.diagonal lam := by
    rw [Matrix.transpose_mul, ← hQA]; simp only [Matrix.mul_assoc]
  rw [← inner_transpose_mul_self (A_hat * Q) y, hprod, PiLp.inner_apply,
    EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  change (Matrix.diagonal lam *ᵥ y.ofLp) a * starRingEnd ℝ (y.ofLp a) =
    ‖(Matrix.diagonal (fun a ↦ Real.sqrt (lam a)) *ᵥ y.ofLp) a‖ ^ 2
  rw [Matrix.mulVec_diagonal, Matrix.mulVec_diagonal, conj_trivial, Real.norm_eq_abs, sq_abs,
    mul_pow, Real.sq_sqrt (hlam a)]; ring

end ChebyshevLifts

/-! ### 3. Orthogonal Complements, Subcolumn Matrices, and Norm Utilities -/

section SubColsAndNorms

/-- Any submodule `W` of known finite rank `m` admits an `n × m` orthonormal matrix spanning `W`.
-/
theorem exists_orthonormalMatrix_range_eq_of_finrank {n m : ℕ}
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (hm : Module.finrank ℝ W = m) :
    ∃ U : Matrix (Fin n) (Fin m) ℝ, Uᵀ * U = 1 ∧ LinearMap.range U.toEuclideanLin = W := by
  obtain ⟨U₀, hU₀, hU₀_rng⟩ := exists_orthonormalMatrix_range_eq W
  let e := finCongr hm; let U : Matrix (Fin n) (Fin m) ℝ := Matrix.of fun r a ↦ U₀ r (e.symm a)
  have hUtU : Uᵀ * U = 1 := by
    ext a b; change (U₀ᵀ * U₀) (e.symm a) (e.symm b) = _
    rw [hU₀, Matrix.one_apply, Matrix.one_apply, if_congr e.symm.injective.eq_iff rfl rfl]
  refine ⟨U, hUtU, le_antisymm ?_ ?_⟩
  · rintro _ ⟨x, rfl⟩
    rw [show U.toEuclideanLin x = ∑ a : Fin m, x.ofLp a • WithLp.toLp 2 (U.col a) by
      ext r
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, mul_comm]]
    refine Submodule.sum_mem W fun a _ ↦ W.smul_mem _ ?_
    rw [← hU₀_rng, show U.col a = U₀.col (e.symm a) by ext r; rfl,
      ← toEuclideanLin_single_eq_toLp_col]
    exact ⟨EuclideanSpace.single (e.symm a) 1, rfl⟩
  · intro w hw; rw [← hU₀_rng] at hw; obtain ⟨x, rfl⟩ := hw
    refine ⟨WithLp.toLp 2 fun a ↦ x.ofLp (e.symm a), ?_⟩
    ext r; exact e.symm.sum_comp fun j ↦ U₀ r j * x.ofLp j

/-- Split `ℝⁿ` into complementary orthonormal bases `U₁` (`range = W`) and `U₂` (`range = Wᗮ`).
-/
theorem exists_orth_compl_of_finrank {n r : ℕ} (hrn : r ≤ n)
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (hr : Module.finrank ℝ W = r) :
    ∃ (U₁ : Matrix (Fin n) (Fin r) ℝ) (U₂ : Matrix (Fin n) (Fin (n - r)) ℝ),
      U₁ᵀ * U₁ = 1 ∧ U₂ᵀ * U₂ = 1 ∧ U₁ᵀ * U₂ = 0 ∧ U₁ * U₁ᵀ + U₂ * U₂ᵀ = 1 ∧
      LinearMap.range U₁.toEuclideanLin = W ∧ LinearMap.range U₂.toEuclideanLin = Wᗮ := by
  have hrp : Module.finrank ℝ Wᗮ = n - r := by
    have h := Submodule.finrank_add_finrank_orthogonal W
    rw [hr, finrank_euclideanSpace_fin] at h; omega
  obtain ⟨U₁, hU₁, hU₁_rng⟩ := exists_orthonormalMatrix_range_eq_of_finrank W hr
  obtain ⟨U₂, hU₂, hU₂_rng⟩ := exists_orthonormalMatrix_range_eq_of_finrank Wᗮ hrp
  have hU₁₂ : U₁ᵀ * U₂ = 0 := by
    ext a b; change ∑ j, U₁ j a * U₂ j b = 0
    refine (inner_toLp_col U₁ a (WithLp.toLp 2 (U₂.col b))).symm.trans
      (Submodule.inner_right_of_mem_orthogonal (K := W) ?_ ?_)
    · rw [← hU₁_rng]; exact ⟨EuclideanSpace.single a 1, toEuclideanLin_single_eq_toLp_col U₁ a⟩
    · rw [← hU₂_rng]; exact ⟨EuclideanSpace.single b 1, toEuclideanLin_single_eq_toLp_col U₂ b⟩
  have hsum : U₁ * U₁ᵀ + U₂ * U₂ᵀ = 1 := by
    have h := fromCols_mul_transpose_eq_one (by omega : r + (n - r) = n) hU₁ hU₂ hU₁₂
    rwa [Matrix.transpose_fromCols, Matrix.fromCols_mul_fromRows] at h
  exact ⟨U₁, U₂, hU₁, hU₂, hU₁₂, hsum, hU₁_rng, hU₂_rng⟩

/-- Canonical prefix embedding `Fin k ↪ Fin n` for `k ≤ n`. -/
def castLEEmb {k n : ℕ} (h : k ≤ n) : Fin k ↪ Fin n :=
  ⟨Fin.castLE h, Fin.castLE_injective h⟩

/-- Definitional expansion of `castLEEmb`. -/
theorem castLEEmb_def {k n : ℕ} (h : k ≤ n) :
    castLEEmb h = ⟨Fin.castLE h, Fin.castLE_injective h⟩ := by rfl

/-- Pointwise evaluation of `castLEEmb`. -/
@[simp, grind =]
theorem castLEEmb_apply {k n : ℕ} (h : k ≤ n) (i : Fin k) :
    castLEEmb h i = Fin.castLE h i := by rfl

/-- Contiguous interval embedding `Fin m ↪ Fin n` starting at `s` (`s + m ≤ n`). -/
def segEmb (s m : ℕ) {n : ℕ} (h : s + m ≤ n) : Fin m ↪ Fin n :=
  ⟨fun i ↦ ⟨s + i.1, by omega⟩, fun _ _ h' ↦ Fin.ext (by simp_all)⟩

/-- Definitional expansion of `segEmb`. -/
theorem segEmb_def (s m : ℕ) {n : ℕ} (h : s + m ≤ n) :
    segEmb s m h = ⟨fun i ↦ ⟨s + i.1, by omega⟩, fun _ _ h' ↦ Fin.ext (by simp_all)⟩ := by rfl

/-- Value of `segEmb s m h i` inside `Fin n`. -/
@[simp, grind =]
theorem segEmb_apply (s m : ℕ) {n : ℕ} (h : s + m ≤ n) (i : Fin m) :
    (segEmb s m h i).1 = s + i.1 := by rfl

/-- Submatrix consisting of columns of `M` indexed by `f : Fin m ↪ Fin q`. -/
def subCols {α : Type*} {n q m : ℕ} (M : Matrix (Fin n) (Fin q) α) (f : Fin m ↪ Fin q) :
    Matrix (Fin n) (Fin m) α :=
  Matrix.of fun r a ↦ M r (f a)

/-- Definitional expansion of `subCols`. -/
theorem subCols_def {α : Type*} {n q m : ℕ} (M : Matrix (Fin n) (Fin q) α) (f : Fin m ↪ Fin q) :
    subCols M f = Matrix.of fun r a ↦ M r (f a) := by rfl

/-- Entrywise evaluation of `subCols`. -/
@[simp, grind =]
theorem subCols_apply {α : Type*} {n q m : ℕ} (M : Matrix (Fin n) (Fin q) α) (f : Fin m ↪ Fin q)
    (r : Fin n) (a : Fin m) : subCols M f r a = M r (f a) := by rfl

/-- Column `a` of `subCols M f` equals column `f a` of `M`. -/
theorem subCols_col {α : Type*} {n q m : ℕ} (M : Matrix (Fin n) (Fin q) α) (f : Fin m ↪ Fin q)
    (a : Fin m) : (subCols M f).col a = M.col (f a) := by ext r; rfl

/-- Subcolumns of an orthonormal-column matrix remain orthonormal. -/
theorem subCols_transpose_mul_self {n q m : ℕ} {E : Matrix (Fin n) (Fin q) ℝ}
    (hE : Eᵀ * E = 1) (f : Fin m ↪ Fin q) : (subCols E f)ᵀ * subCols E f = 1 := by
  ext a b; change (Eᵀ * E) (f a) (f b) = _
  rw [hE, Matrix.one_apply, Matrix.one_apply, if_congr f.injective.eq_iff rfl rfl]

/-- Disjoint subcolumn selections from an orthonormal-column matrix are mutually orthogonal. -/
theorem subCols_transpose_mul_disjoint {n q m₁ m₂ : ℕ} {E : Matrix (Fin n) (Fin q) ℝ}
    (hE : Eᵀ * E = 1) {f : Fin m₁ ↪ Fin q} {g : Fin m₂ ↪ Fin q} (hfg : ∀ a b, f a ≠ g b) :
    (subCols E f)ᵀ * subCols E g = 0 := by
  ext a b; change (Eᵀ * E) (f a) (g b) = 0; rw [hE, Matrix.one_apply_ne (hfg a b)]

/-- Rank-1 projector sum identity for two adjacent contiguous segments of columns. -/
theorem subCols_seg_mul_transpose_add {n q s m₁ m₂ : ℕ} (E : Matrix (Fin n) (Fin q) ℝ)
    (h1 : s + m₁ ≤ q) (h2 : s + (m₁ + m₂) ≤ q) :
    subCols E (segEmb s m₁ h1) * (subCols E (segEmb s m₁ h1))ᵀ +
        subCols E (segEmb (s + m₁) m₂ (by omega)) *
          (subCols E (segEmb (s + m₁) m₂ (by omega)))ᵀ =
      subCols E (segEmb s (m₁ + m₂) h2) * (subCols E (segEmb s (m₁ + m₂) h2))ᵀ := by
  ext i j; simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, subCols_apply,
    Fin.sum_univ_add]
  have hL (a : Fin m₁) : segEmb s m₁ h1 a = segEmb s (m₁ + m₂) h2 (Fin.castAdd m₂ a) := rfl
  have hR (a : Fin m₂) : segEmb (s + m₁) m₂ (by omega) a =
      segEmb s (m₁ + m₂) h2 (Fin.natAdd m₁ a) := Fin.ext (Nat.add_assoc s m₁ a.1)
  simp_rw [hL, hR]

/-- Congruence of `subCols E (segEmb s m _) * (subCols E (segEmb s m _))ᵀ` in segment length. -/
theorem subCols_seg_congr_len {n q s m₁ m₂ : ℕ} (E : Matrix (Fin n) (Fin q) ℝ)
    (hm : m₁ = m₂) (h1 : s + m₁ ≤ q) (h2 : s + m₂ ≤ q) :
    subCols E (segEmb s m₁ h1) * (subCols E (segEmb s m₁ h1))ᵀ =
      subCols E (segEmb s m₂ h2) * (subCols E (segEmb s m₂ h2))ᵀ := by subst hm; rfl

/-- Partition of `E * Eᵀ` into the first `k` columns and remaining `q - k` columns. -/
theorem subCols_seg_two_mul_transpose {n q k : ℕ} (E : Matrix (Fin n) (Fin q) ℝ)
    (hk : k ≤ q) (h1 : 0 + k ≤ q) (h2 : k + (q - k) ≤ q) :
    subCols E (segEmb 0 k h1) * (subCols E (segEmb 0 k h1))ᵀ +
        subCols E (segEmb k (q - k) h2) * (subCols E (segEmb k (q - k) h2))ᵀ = E * Eᵀ := by
  have h := subCols_seg_mul_transpose_add E h1 (by omega : 0 + (k + (q - k)) ≤ q)
  simp only [zero_add] at h
  have hcongr := subCols_seg_congr_len E (Nat.add_sub_of_le hk) (by omega) (by omega : 0 + q ≤ q)
  have hseg (x : Fin q) : segEmb 0 q (by omega) x = x := Fin.ext (by simp)
  refine h.trans (hcongr.trans ?_); ext i j; simp [Matrix.mul_apply, subCols_apply, hseg]

/-- Entrywise bound on a diagonal matrix implies `Matrix.l2OpNorm (Matrix.diagonal d) ≤ c`. -/
theorem l2OpNorm_diagonal_le {m : ℕ} (d : Fin m → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (hd : ∀ i, |d i| ≤ c) : Matrix.l2OpNorm (Matrix.diagonal d) ≤ c := by
  rw [l2OpNorm_diagonal_real]; exact (pi_norm_le_iff_of_nonneg hc).mpr fun i ↦ by simpa using hd i

/-- For a nonincreasing function `f : ℕ → ℝ`, the filtered count `c` of `j : Fin n` with
`τ < f j` characterizes the prefix `τ < f j ↔ j.1 < c`. -/
theorem antitone_filter_gt_iff_lt_card {n : ℕ} {f : ℕ → ℝ}
    (hf : ∀ i j, i ≤ j → f j ≤ f i) (τ : ℝ) :
    let c := (Finset.univ.filter fun j : Fin n ↦ τ < f j.1).card
    c ≤ n ∧ ∀ j : Fin n, τ < f j.1 ↔ j.1 < c := by
  intro c; refine ⟨(Finset.card_filter_le _ _).trans (by simp), fun j ↦ ⟨fun hj ↦ ?_, ?_⟩⟩
  · have hsub : Finset.univ.filter (fun j' : Fin n ↦ j'.1 ≤ j.1) ⊆
        Finset.univ.filter (fun j' : Fin n ↦ τ < f j'.1) := fun j' hj' ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        lt_of_lt_of_le hj (hf _ _ (Finset.mem_filter.mp hj').2)⟩
    have hlt : (Finset.univ.filter fun j' : Fin n ↦ j'.1 ≤ j.1).card = j.1 + 1 := by
      have : (Finset.univ.filter fun j' : Fin n ↦ j'.1 ≤ j.1) =
          Finset.univ.filter (fun j' : Fin n ↦ j'.1 < j.1 + 1) := by ext; simp
      rw [this, Fin.card_filter_val_lt, min_eq_right (by omega)]
    have hcard := Finset.card_le_card hsub; rw [hlt] at hcard; change j.1 + 1 ≤ c at hcard; omega
  · intro hj; by_contra hnot
    have hsub : Finset.univ.filter (fun j' : Fin n ↦ τ < f j'.1) ⊆
        Finset.univ.filter (fun j' : Fin n ↦ j'.1 < j.1) := fun j' hj' ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_not_ge fun hge ↦
        hnot (lt_of_lt_of_le (Finset.mem_filter.mp hj').2 (hf _ _ hge))⟩
    have hcard := (Finset.card_le_card hsub).trans_eq
      (by rw [Fin.card_filter_val_lt, min_eq_right j.2.le])
    change c ≤ j.1 at hcard; omega

/-- Submultiplicative four-factor operator-norm bound when one middle factor is a contraction. -/
theorem l2OpNorm_mul4_le {a b c d e : ℕ}
    {A : Matrix (Fin a) (Fin b) ℝ} {B : Matrix (Fin c) (Fin d) ℝ}
    {C : Matrix (Fin d) (Fin e) ℝ} {D : Matrix (Fin b) (Fin c) ℝ}
    {ca cb cc : ℝ} (hA : Matrix.l2OpNorm A ≤ ca) (hB : Matrix.l2OpNorm B ≤ cb)
    (hC : Matrix.l2OpNorm C ≤ cc) (hD : Matrix.l2OpNorm D ≤ 1)
    (hca : 0 ≤ ca) (hcb : 0 ≤ cb) :
    Matrix.l2OpNorm (A * (D * (B * C))) ≤ ca * cb * cc :=
  (l2OpNorm_mul_le_mul hA (l2OpNorm_mul_le_mul hD (l2OpNorm_mul_le_mul hB hC hcb) zero_le_one)
    hca).trans_eq (by ring)

end SubColsAndNorms

end Papers.arxiv_2507_10144
