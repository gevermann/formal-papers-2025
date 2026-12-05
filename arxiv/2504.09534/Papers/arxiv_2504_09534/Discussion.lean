module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emily J. King, Dustin G. Mixon, "The
   impossibility of extending the Naimark complement", arXiv:2504.09534,
   https://arxiv.org/abs/2504.09534. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Spectrum
public import Papers.arxiv_2504_09534.Background
public import Papers.arxiv_2504_09534.StrataManifold

import PaperLib.Combinatorics.Matroid.FrameRepresentation
import TauCeti.Topology.Grassmannian.FrameQuotient

/-!
# Tight Naimark Complements, Positively Scalable Frames, and `d × 2d` Complementary Strata

This module formalizes the discussion results under standard Lean axioms for Emily J. King and
Dustin G. Mixon, *The impossibility of extending the Naimark complement*, `arXiv:2504.09534`:

1. **Standard Naimark complements of tight frames**:
   for an `a`-tight `d × n` frame matrix `F` over `𝕜` (`[RCLike 𝕜]`), rescaled Gram projection
   membership `(a⁻¹ : 𝕜) • (Fᴴ * F) ∈ orthProjRankSet 𝕜 n d` (and in `orthProjSetK 𝕜 n` for
   `1 ≤ d < n`), existence of an `a`-tight Naimark complement `G : Matrix (Fin (n - d)) (Fin n) 𝕜`
   with `Gᴴ * G = (a : 𝕜) • 1 - Fᴴ * F`, coincidence of `a` with the maximum eigenvalue of
   `Fᴴ * F`, Gale duality `colMatroid G = (colMatroid F)✶`, and unitary/orthogonal orbit
   uniqueness of tight Naimark complements.
2. **Automatic tightness of finite frames in one dimension**:
   every finite frame in `EuclideanSpace 𝕜 (Fin 1)` is tight with frame constant
   `∑ i, ‖Φ i 0‖ ^ 2 > 0`; in particular, every frame of two vectors in `ℝ¹` is tight, explaining
   why `n = 2` is exceptional for Naimark complement extensions.
3. **Positively scalable frames and the scale–complement–unscale Naimark construction**:
   the predicate `IsPositivelyScalable 𝕜 Φ`, equivalence with existence of positive Parseval
   scaling weights, column scaling `scaleCols c F = F * Matrix.diagonal c`, the
   scale–complement–unscale construction producing a complementary `(n - d) × n` frame with Gram
   matrix `Matrix.diagonal (fun j ↦ (c j)⁻¹ ^ 2) - Fᵀ * F` in `psdRankStratum ℝ n (n - d)` and
   Gale-dual column matroid `(colMatroid F)✶`, Parseval and tight specializations, and a concrete
   `2 × 3` positively scalable non-tight benchmark frame `nonTightScalableFrame`.
4. **Complementary strata of `d × 2d` frames**:
   equality `psdRankStratum 𝕜 (2 * d) (2 * d - d) = psdRankStratum 𝕜 (2 * d) d`, canonical
   self-homeomorphism `psdRankStratumTwoMulHomeomorph`, equality of real and complex manifold
   dimensions (`3 * d ^ 2` in the complex case) showing no invariance-of-domain obstruction arises
   for `d × 2d` frames, and the explicit continuous involutive Gale extension `A ↦ A.trace • 1 - A`
   on `psdRankStratum ℝ 2 1` (`d = 1`).

## Main declarations

* `Papers.arxiv_2504_09534.gram_smul_inv_mem_orthProjRankSet_of_isTight`,
  `Papers.arxiv_2504_09534.gram_smul_inv_mem_orthProjSetK_of_isTight`,
  `Papers.arxiv_2504_09534.gram_mem_psdSet_of_isTight`,
  `Papers.arxiv_2504_09534.exists_isTight_and_isNaimarkComplement`,
  `Papers.arxiv_2504_09534.isGreatest_eigenvalues_gram_of_isTight`,
  `Papers.arxiv_2504_09534.colMatroid_eq_dual_of_tight_isNaimarkComplement`,
  `Papers.arxiv_2504_09534.exists_unitaryGroup_mul_eq_of_isNaimarkComplement`: tight-frame
  Naimark complements, spectral coincidence, Gale duality, and unitary orbit uniqueness.
* `Papers.arxiv_2504_09534.isTight_of_isFrame_fin_one`,
  `Papers.arxiv_2504_09534.exists_isTight_two_vectors_real_one`,
  `Papers.arxiv_2504_09534.isTight_frameCol_fin_one_iff_isFrame`: automatic tightness of every
  finite frame in `𝕜¹` and `ℝ¹`.
* `Papers.arxiv_2504_09534.IsPositivelyScalable`,
  `Papers.arxiv_2504_09534.isPositivelyScalable_iff_exists_pos_isParseval`,
  `Papers.arxiv_2504_09534.scaleCols`,
  `Papers.arxiv_2504_09534.exists_isRowNaimarkComplement_scaleCols`,
  `Papers.arxiv_2504_09534.isFrame_unscale_of_isRowNaimarkComplement`,
  `Papers.arxiv_2504_09534.gram_unscale_of_isRowNaimarkComplement`,
  `Papers.arxiv_2504_09534.gram_unscale_mem_psdRankStratum`,
  `Papers.arxiv_2504_09534.colMatroid_unscale_eq_dual`,
  `Papers.arxiv_2504_09534.nonTightScalableFrame`: positively scalable frames, the
  scale–complement–unscale Naimark construction, and a non-tight positively scalable `2 × 3` frame.
* `Papers.arxiv_2504_09534.psdRankStratum_two_mul_compl`,
  `Papers.arxiv_2504_09534.psdRankStratumTwoMulHomeomorph`,
  `Papers.arxiv_2504_09534.dim_psdRankStratum_real_two_mul_compl`,
  `Papers.arxiv_2504_09534.dim_psdRankStratum_complex_two_mul_compl`,
  `Papers.arxiv_2504_09534.naimarkRankOneTwoMap`: coincidence of complementary strata and
  manifold dimensions for `d × 2d` frames, together with the `d = 1` continuous involutive Gale
  extension.

## Source correspondence

From `NaimarkRev1.tex`, Section 4 (Discussion, lines 306–313):
* Lines 306–307: `gram_smul_inv_mem_orthProjRankSet_of_isTight`,
  `gram_smul_inv_mem_orthProjSetK_of_isTight`, `gram_mem_psdSet_of_isTight`,
  `exists_isTight_and_isNaimarkComplement`, `isGreatest_eigenvalues_gram_of_isTight`,
  `colMatroid_smul_one_sub_gram_of_isTight`, `colMatroid_eq_dual_of_tight_isNaimarkComplement`,
  `exists_unitaryGroup_mul_eq_of_isNaimarkComplement`,
  `setOf_isNaimarkComplement_eq_unitary_orbit`,
  `exists_orthogonalGroup_mul_eq_of_isNaimarkComplement`.
* Line 308: `isTight_of_isFrame_fin_one`, `isTight_two_vectors_real_one`,
  `exists_isTight_two_vectors_real_one`, `isTight_frameCol_fin_one_iff_isFrame`,
  `exists_pos_orthProjSetK_of_isFrame_fin_one_two`.
* Lines 309–310: `IsPositivelyScalable`, `isPositivelyScalable_iff_exists_pos_isParseval`,
  `IsParseval.isPositivelyScalable`, `IsTight.isPositivelyScalable`, `scaleCols`,
  `exists_isRowNaimarkComplement_scaleCols`, `isFrame_unscale_of_isRowNaimarkComplement`,
  `gram_unscale_of_isRowNaimarkComplement`, `gram_unscale_mem_psdRankStratum`,
  `gram_unscale_mem_psdRankDeficientSet`, `colMatroid_unscale_eq_dual`, `unscale_const_one`,
  `gram_unscale_const_one`, `gram_unscale_const_inv_sqrt`,
  `exists_unscaled_complement_of_isPositivelyScalable`, `nonTightScalableFrame`,
  `isPositivelyScalable_nonTightScalableFrame`, `not_exists_isTight_nonTightScalableFrame`.
* Lines 311–312: `psdRankStratum_two_mul_compl`, `psdRankStratumTwoMulHomeomorph`,
  `dim_psdRankStratum_real_two_mul_compl`, `dim_psdRankStratum_complex_two_mul_compl`,
  `dim_psdRankStratum_complex_two_mul_eq`, `naimarkRankOneTwoMap`,
  `continuous_naimarkRankOneTwoMap`, `involutive_naimarkRankOneTwoMap`,
  `colMatroid_naimarkRankOneTwoMap`, `naimarkRankOneTwoMap_eq_one_sub_of_mem_orthProjRankSet`.

## Formalization Notes

None.
-/

public section
noncomputable section

open Module Set Submodule Topology
open scoped InnerProductSpace ComplexConjugate ComplexOrder Matrix

namespace Papers.arxiv_2504_09534

/-! ### 1. Standard Naimark Complements of Tight Frames -/

section TightNaimarkComplements

private lemma rank_smul_eq_of_ne_zero {K m n : Type*} [Field K] [Fintype n]
    {c : K} (hc : c ≠ 0) (A : Matrix m n K) : (c • A).rank = A.rank := by
  have hrange : LinearMap.range (c • A).mulVecLin = LinearMap.range A.mulVecLin := by
    ext y; simp only [LinearMap.mem_range, Matrix.mulVecLin_apply]
    refine ⟨fun ⟨x, hx⟩ ↦ ⟨c • x, ?_⟩, fun ⟨x, hx⟩ ↦ ⟨c⁻¹ • x, ?_⟩⟩
    · rw [Matrix.mulVec_smul, ← Matrix.smul_mulVec, hx]
    · rw [Matrix.smul_mulVec, Matrix.mulVec_smul, smul_smul, mul_inv_cancel₀ hc, one_smul, hx]
  rw [Matrix.rank, Matrix.rank, hrange]

/-- If the columns of `F : Matrix (Fin d) (Fin n) 𝕜` form an `a`-tight frame, then the Gram matrix
`Fᴴ * F` belongs to the rank-`d` positive-semidefinite stratum `psdRankStratum 𝕜 n d`. -/
theorem gram_mem_psdRankStratum_of_isTight {𝕜 : Type*} [RCLike 𝕜] {d n : ℕ} {a : ℝ}
    {F : Matrix (Fin d) (Fin n) 𝕜} (hF : FiniteFrame.IsTight 𝕜 a (Matrix.frameCol F)) :
    Fᴴ * F ∈ psdRankStratum 𝕜 n d :=
  mem_psdRankStratum_iff_exists_frame.mpr ⟨F, hF.isFrame, rfl⟩

/-- If `1 ≤ d`, `d < n`, and the columns of `F : Matrix (Fin d) (Fin n) 𝕜` form an `a`-tight frame,
then `Fᴴ * F` belongs to `psdSet 𝕜 n`. -/
theorem gram_mem_psdSet_of_isTight {𝕜 : Type*} [RCLike 𝕜] {d n : ℕ} {a : ℝ}
    {F : Matrix (Fin d) (Fin n) 𝕜} (hd1 : 1 ≤ d) (hdn : d < n)
    (hF : FiniteFrame.IsTight 𝕜 a (Matrix.frameCol F)) :
    Fᴴ * F ∈ psdSet 𝕜 n :=
  psdRankStratum_subset_psdSet hd1 hdn (gram_mem_psdRankStratum_of_isTight hF)

/-- If the columns of `F : Matrix (Fin d) (Fin n) 𝕜` form an `a`-tight frame, then the rescaled
Gram matrix `(a⁻¹ : 𝕜) • (Fᴴ * F)` is a rank-`d` orthogonal projection in `orthProjRankSet 𝕜 n d`.
-/
theorem gram_smul_inv_mem_orthProjRankSet_of_isTight {𝕜 : Type*} [RCLike 𝕜] {d n : ℕ} {a : ℝ}
    {F : Matrix (Fin d) (Fin n) 𝕜} (hF : FiniteFrame.IsTight 𝕜 a (Matrix.frameCol F)) :
    (a⁻¹ : 𝕜) • (Fᴴ * F) ∈ orthProjRankSet 𝕜 n d := by
  obtain ⟨ha, hFF⟩ := isTight_frameCol_iff_mul_conjTranspose_eq_smul_one.mp hF
  have ha_ne : (a : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr ha.ne'
  rw [mem_orthProjRankSet_iff]
  have hH : ((a : 𝕜)⁻¹ • (Fᴴ * F)).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_inv₀, RCLike.star_def,
      RCLike.conj_ofReal, (Matrix.isHermitian_conjTranspose_mul_self F).eq]
  have hI : IsIdempotentElem ((a : 𝕜)⁻¹ • (Fᴴ * F)) := by
    change ((a : 𝕜)⁻¹ • (Fᴴ * F)) * ((a : 𝕜)⁻¹ • (Fᴴ * F)) = (a : 𝕜)⁻¹ • (Fᴴ * F)
    calc ((a : 𝕜)⁻¹ • (Fᴴ * F)) * ((a : 𝕜)⁻¹ • (Fᴴ * F))
        = ((a : 𝕜)⁻¹ * (a : 𝕜)⁻¹) • (Fᴴ * (F * Fᴴ) * F) := by
            rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]; simp only [Matrix.mul_assoc]
      _ = ((a : 𝕜)⁻¹ * ((a : 𝕜)⁻¹ * (a : 𝕜))) • (Fᴴ * F) := by
            rw [hFF, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, smul_smul, mul_assoc]
      _ = (a : 𝕜)⁻¹ • (Fᴴ * F) := by rw [inv_mul_cancel₀ ha_ne, mul_one]
  have hrk : ((a : 𝕜)⁻¹ • (Fᴴ * F)).rank = d := by
    rw [rank_smul_eq_of_ne_zero (inv_ne_zero ha_ne), Matrix.rank_conjTranspose_mul_self,
      isFrame_frameCol_iff_rank_eq_of_rclike.mp hF.isFrame]
  exact ⟨hH, hI, hrk⟩

/-- For `1 ≤ d` and `d < n`, if the columns of `F : Matrix (Fin d) (Fin n) 𝕜` form an `a`-tight
frame, then `(a⁻¹ : 𝕜) • (Fᴴ * F)` belongs to `orthProjSetK 𝕜 n`. -/
theorem gram_smul_inv_mem_orthProjSetK_of_isTight {𝕜 : Type*} [RCLike 𝕜] {d n : ℕ} {a : ℝ}
    {F : Matrix (Fin d) (Fin n) 𝕜} (hd1 : 1 ≤ d) (hdn : d < n)
    (hF : FiniteFrame.IsTight 𝕜 a (Matrix.frameCol F)) :
    (a⁻¹ : 𝕜) • (Fᴴ * F) ∈ orthProjSetK 𝕜 n := by
  rw [orthProjSetK_eq_biUnion]
  exact Set.mem_biUnion (Finset.mem_Ico.mpr ⟨hd1, hdn⟩)
    (gram_smul_inv_mem_orthProjRankSet_of_isTight hF)

/-- Every `d × n` `a`-tight frame matrix `F` over `𝕜` (`[RCLike 𝕜]`) admits an `(n - d) × n`
`a`-tight Naimark complement `G : Matrix (Fin (n - d)) (Fin n) 𝕜` satisfying
`FiniteFrame.IsTight 𝕜 a (Matrix.frameCol G)` and `Matrix.IsNaimarkComplement F G a`. -/
theorem exists_isTight_and_isNaimarkComplement {𝕜 : Type*} [RCLike 𝕜] {d n : ℕ} {a : ℝ}
    {F : Matrix (Fin d) (Fin n) 𝕜} (hF : FiniteFrame.IsTight 𝕜 a (Matrix.frameCol F)) :
    ∃ G : Matrix (Fin (n - d)) (Fin n) 𝕜,
      FiniteFrame.IsTight 𝕜 a (Matrix.frameCol G) ∧ Matrix.IsNaimarkComplement F G a := by
  have hd : d ≤ n := le_of_isFrame_frameCol hF.isFrame
  obtain ⟨ha, hFF⟩ := isTight_frameCol_iff_mul_conjTranspose_eq_smul_one.mp hF
  have ha_ne : (a : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr ha.ne'
  let s : 𝕜 := (Real.sqrt a : 𝕜)
  have hs_ne : s ≠ 0 := RCLike.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr ha).ne'
  have hs_star : star s = s := by simp [s, RCLike.star_def]
  have hsinv_star : star s⁻¹ = s⁻¹ := by rw [star_inv₀, hs_star]
  have hs_sq : s * s = (a : 𝕜) := by simp only [s, ← RCLike.ofReal_mul, Real.mul_self_sqrt ha.le]
  have hsinv_sq : s⁻¹ * s⁻¹ = (a : 𝕜)⁻¹ := by rw [← mul_inv_rev, hs_sq]
  let F₀ : Matrix (Fin d) (Fin n) 𝕜 := s⁻¹ • F
  have hF₀ : F₀ * F₀ᴴ = 1 := by
    calc F₀ * F₀ᴴ = (s⁻¹ * star s⁻¹) • (F * Fᴴ) := by
          rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      _ = ((a : 𝕜)⁻¹ * (a : 𝕜)) • 1 := by rw [hsinv_star, hsinv_sq, hFF, smul_smul]
      _ = 1 := by rw [inv_mul_cancel₀ ha_ne, one_smul]
  have horth : Orthonormal 𝕜
      (fun i : Fin d ↦ (WithLp.toLp 2 (fun j ↦ star (F₀ i j)) : EuclideanSpace 𝕜 (Fin n))) := by
    rw [orthonormal_iff_ite]; intro i₁ i₂
    have hin : ⟪(WithLp.toLp 2 (fun j ↦ star (F₀ i₁ j)) : EuclideanSpace 𝕜 (Fin n)),
        WithLp.toLp 2 (fun j ↦ star (F₀ i₂ j))⟫_𝕜 = (F₀ * F₀ᴴ) i₁ i₂ := by
      simp [PiLp.inner_apply, RCLike.inner_apply, Matrix.mul_apply, RCLike.star_def, mul_comm]
    rw [hin, hF₀, Matrix.one_apply]
  obtain ⟨U, hU⟩ := TauCeti.finiteOrthonormalFrame.unitaryMap_standard_surjective hd
    ⟨fun i j ↦ star (F₀ i j), horth⟩
  have htop : ∀ (i : Fin d) (j : Fin n), (U.1ᴴ) (Fin.castLE hd i) j = F₀ i j := fun i j ↦ by
    have hij : U.1 j (Fin.castLE hd i) = star (F₀ i j) := by
      simpa [TauCeti.finiteOrthonormalFrame.coe_unitaryMap,
        TauCeti.finiteOrthonormalFrame.coe_standard, Matrix.mulVec_single_one] using
        congrFun (congrFun (congrArg Subtype.val hU) i) j
    rw [Matrix.conjTranspose_apply, hij, star_star]
  let r : Fin (n - d) → Fin n := fun k ↦ Fin.cast (Nat.add_sub_of_le hd) (Fin.natAdd d k)
  let G₀ : Matrix (Fin (n - d)) (Fin n) 𝕜 := fun k j ↦ (U.1ᴴ) (r k) j
  have hU_mul : U.1 * U.1ᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp U.2
  have hU_conj_mul : U.1ᴴ * U.1 = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp U.2
  have hG₀ : G₀ * G₀ᴴ = 1 := by
    ext k₁ k₂
    have hsum : (G₀ * G₀ᴴ) k₁ k₂ = (U.1ᴴ * U.1) (r k₁) (r k₂) := by
      rw [Matrix.mul_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hj : star ((U.1ᴴ) (r k₂) j) = U.1 j (r k₂) := by
        rw [Matrix.conjTranspose_apply, star_star]
      change (U.1ᴴ) (r k₁) j * star ((U.1ᴴ) (r k₂) j) = (U.1ᴴ) (r k₁) j * U.1 j (r k₂)
      rw [hj]
    have hr_inj : Function.Injective r :=
      (Fin.castOrderIso (Nat.add_sub_of_le hd)).injective.comp (Fin.natAdd_injective (n - d) d)
    rw [hsum, hU_conj_mul, Matrix.one_apply, Matrix.one_apply]
    by_cases hk : k₁ = k₂ <;> simp [hk, hr_inj.eq_iff]
  have hsum_gram : F₀ᴴ * F₀ + G₀ᴴ * G₀ = 1 := by
    let e := finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hd))
    ext j₁ j₂
    have hrhs : (1 : Matrix (Fin n) (Fin n) 𝕜) j₁ j₂ =
        ∑ m : Fin n, star ((U.1ᴴ) m j₁) * (U.1ᴴ) m j₂ := by
      rw [← hU_mul, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hm : star ((U.1ᴴ) m j₁) = U.1 j₁ m := by rw [Matrix.conjTranspose_apply, star_star]
      rw [hm]
    rw [hrhs, ← e.sum_comp, Fintype.sum_sum_type, Matrix.add_apply, Matrix.mul_apply,
      Matrix.mul_apply]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have he : e (Sum.inl i) = Fin.castLE hd i := by ext; simp [e]
    rw [he, htop i j₁, htop i j₂, Matrix.conjTranspose_apply]
  have hF_rec : s • F₀ = F := by
    change s • (s⁻¹ • F) = F; rw [smul_smul, mul_inv_cancel₀ hs_ne, one_smul]
  have hsF : (s • F₀)ᴴ * (s • F₀) = (star s * s) • (F₀ᴴ * F₀) := by
    rw [Matrix.conjTranspose_smul s F₀, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have hsG : (s • G₀)ᴴ * (s • G₀) = (star s * s) • (G₀ᴴ * G₀) := by
    rw [Matrix.conjTranspose_smul s G₀, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  refine ⟨s • G₀, isTight_frameCol_iff_mul_conjTranspose_eq_smul_one.mpr ⟨ha, ?_⟩, ?_⟩
  · rw [Matrix.conjTranspose_smul s G₀, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hs_star, hs_sq,
      hG₀]
  · rw [Matrix.isNaimarkComplement_iff, eq_sub_iff_add_eq', ← hF_rec, hsF, hsG, hs_star, hs_sq,
      ← smul_add, hsum_gram]

/-- For any `a`-tight `d × n` frame matrix `F` over `𝕜`, every eigenvalue of `Fᴴ * F` is either `0`
or `a`. -/
theorem eigenvalues_gram_eq_zero_or_of_isTight {𝕜 : Type*} [RCLike 𝕜] {d n : ℕ} {a : ℝ}
    {F : Matrix (Fin d) (Fin n) 𝕜} (hF : FiniteFrame.IsTight 𝕜 a (Matrix.frameCol F))
    (j : Fin n) :
    (Matrix.isHermitian_conjTranspose_mul_self F).eigenvalues j = 0 ∨
      (Matrix.isHermitian_conjTranspose_mul_self F).eigenvalues j = a := by
  obtain ⟨_, hFF⟩ := isTight_frameCol_iff_mul_conjTranspose_eq_smul_one.mp hF
  set hH := Matrix.isHermitian_conjTranspose_mul_self F
  have hidem : (Fᴴ * F) * (Fᴴ * F) = (a : 𝕜) • (Fᴴ * F) := by
    calc (Fᴴ * F) * (Fᴴ * F) = Fᴴ * (F * Fᴴ) * F := by simp [Matrix.mul_assoc]
      _ = (a : 𝕜) • (Fᴴ * F) := by rw [hFF, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
  let v := hH.eigenvectorBasis j
  have hv1 : (Fᴴ * F) *ᵥ ⇑v = (hH.eigenvalues j) • ⇑v := hH.mulVec_eigenvectorBasis j
  have hdiff : ((hH.eigenvalues j) ^ 2 - a * hH.eigenvalues j) • (⇑v : Fin n → 𝕜) = 0 := by
    rw [sub_smul, show ((hH.eigenvalues j) ^ 2 : ℝ) • (⇑v : Fin n → 𝕜) =
        ((Fᴴ * F) * (Fᴴ * F)) *ᵥ ⇑v by
      rw [← Matrix.mulVec_mulVec, hv1, Matrix.mulVec_smul, hv1, smul_smul, sq],
      hidem, Matrix.smul_mulVec, hv1, ← RCLike.real_smul_eq_coe_smul (K := 𝕜), smul_smul,
      sub_self]
  have hvne : (⇑v : Fin n → 𝕜) ≠ 0 := fun h0 ↦ zero_ne_one <| by
    have h1 : ‖v‖ = 1 := hH.eigenvectorBasis.orthonormal.1 j
    rwa [show v = 0 from PiLp.ext fun k ↦ congrFun h0 k, norm_zero] at h1
  have hscalar := (smul_eq_zero.mp hdiff).resolve_right hvne
  exact (mul_eq_zero.mp (show hH.eigenvalues j * (hH.eigenvalues j - a) = 0 by linarith)).imp
    id sub_eq_zero.mp

/-- For `1 ≤ d`, the tight-frame constant `a` of `F : Matrix (Fin d) (Fin n) 𝕜` is the greatest
eigenvalue of `Fᴴ * F`, showing that the standard tight-frame Naimark complement Gram matrix
`(a : 𝕜) • 1 - Fᴴ * F` coincides with `\lambda_{\max}(Fᴴ * F) • 1 - Fᴴ * F`. -/
theorem isGreatest_eigenvalues_gram_of_isTight {𝕜 : Type*} [RCLike 𝕜] {d n : ℕ} {a : ℝ}
    {F : Matrix (Fin d) (Fin n) 𝕜} (hd1 : 1 ≤ d)
    (hF : FiniteFrame.IsTight 𝕜 a (Matrix.frameCol F)) :
    IsGreatest (Set.range (Matrix.isHermitian_conjTranspose_mul_self F).eigenvalues) a := by
  obtain ⟨ha, hFF⟩ := isTight_frameCol_iff_mul_conjTranspose_eq_smul_one.mp hF
  set hH := Matrix.isHermitian_conjTranspose_mul_self F
  refine ⟨?_, ?_⟩
  · by_contra hnot
    have hall0 : ∀ j : Fin n, hH.eigenvalues j = 0 := fun j ↦
      (eigenvalues_gram_eq_zero_or_of_isTight hF j).resolve_right fun hj ↦ hnot ⟨j, hj⟩
    have htr0 : (Fᴴ * F).trace = 0 := by rw [hH.trace_eq_sum_eigenvalues]; simp [hall0]
    have htr_pos : (Fᴴ * F).trace = (((d : ℝ) * a : ℝ) : 𝕜) := by
      rw [Matrix.trace_mul_comm, hFF, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
        smul_eq_mul, mul_comm, RCLike.ofReal_mul, RCLike.ofReal_natCast]
    rw [htr0, ← RCLike.ofReal_zero] at htr_pos
    have hda : (d : ℝ) * a = 0 := (RCLike.ofReal_inj (K := 𝕜)).mp htr_pos.symm
    have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd1
    nlinarith
  · rintro _ ⟨j, rfl⟩
    rcases eigenvalues_gram_eq_zero_or_of_isTight hF j with h0 | h1
    · linarith
    · exact h1.le

/-- For `1 ≤ d` and `d < n`, if `F` is `a`-tight, then `(a : 𝕜) • 1 - Fᴴ * F` belongs to
`psdSet 𝕜 n` and equals `(a : 𝕜)` times the Naimark complement of `(a⁻¹ : 𝕜) • (Fᴴ * F)` in
`orthProjSetK 𝕜 n`. -/
theorem smul_one_sub_gram_mem_psdSet_of_isTight {𝕜 : Type*} [RCLike 𝕜] {d n : ℕ} {a : ℝ}
    {F : Matrix (Fin d) (Fin n) 𝕜} (hd1 : 1 ≤ d) (hdn : d < n)
    (hF : FiniteFrame.IsTight 𝕜 a (Matrix.frameCol F)) :
    (a : 𝕜) • (1 : Matrix (Fin n) (Fin n) 𝕜) - Fᴴ * F ∈ psdSet 𝕜 n ∧
      (a : 𝕜) • (naimarkMapK 𝕜 n
        ⟨(a⁻¹ : 𝕜) • (Fᴴ * F), gram_smul_inv_mem_orthProjSetK_of_isTight hd1 hdn hF⟩).1 =
        (a : 𝕜) • (1 : Matrix (Fin n) (Fin n) 𝕜) - Fᴴ * F := by
  obtain ⟨G, hG_tight, hFG⟩ := exists_isTight_and_isNaimarkComplement hF
  rw [Matrix.isNaimarkComplement_iff] at hFG
  have ha_ne : (a : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr hF.pos.ne'
  refine ⟨hFG ▸ gram_mem_psdSet_of_isTight (by omega) (by omega) hG_tight, ?_⟩
  rw [coe_naimarkMapK, smul_sub, smul_smul, mul_inv_cancel₀ ha_ne, one_smul]

/-- For any `a`-tight frame matrix `F : Matrix (Fin d) (Fin n) 𝕜`, the complementary Gram matrix
`(a : 𝕜) • 1 - Fᴴ * F` represents the Gale dual `(colMatroid (Fᴴ * F))✶`. -/
theorem colMatroid_smul_one_sub_gram_of_isTight {𝕜 : Type*} [RCLike 𝕜] {d n : ℕ} {a : ℝ}
    {F : Matrix (Fin d) (Fin n) 𝕜} (hF : FiniteFrame.IsTight 𝕜 a (Matrix.frameCol F)) :
    colMatroid ((a : 𝕜) • (1 : Matrix (Fin n) (Fin n) 𝕜) - Fᴴ * F) = (colMatroid (Fᴴ * F))✶ := by
  have ha_ne : (a : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr hF.pos.ne'
  let P := (a : 𝕜)⁻¹ • (Fᴴ * F)
  have hP := mem_orthProjRankSet_iff.mp (gram_smul_inv_mem_orthProjRankSet_of_isTight hF)
  have hsub : (a : 𝕜) • (1 : Matrix (Fin n) (Fin n) 𝕜) - Fᴴ * F = (a : 𝕜) • kerProj P := by
    rw [kerProj_of_isHermitian_isIdempotentElem hP.1 hP.2.1, smul_sub]
    simp only [smul_smul, mul_inv_cancel₀ ha_ne, one_smul]
  rw [hsub, colMatroid_smul_of_ne_zero _ ha_ne, colMatroid_kerProj_eq_dual,
    colMatroid_smul_of_ne_zero _ (inv_ne_zero ha_ne)]

/-- If `F : Matrix (Fin d) (Fin n) 𝕜` has `a`-tight columns and `Matrix.IsNaimarkComplement F G a`,
then `G` represents `(colMatroid F)✶` and `(a : 𝕜) • 1 - Fᴴ * F` represents
`(colMatroid (Fᴴ * F))✶`. -/
theorem colMatroid_eq_dual_of_tight_isNaimarkComplement {𝕜 : Type*} [RCLike 𝕜] {d m n : ℕ} {a : ℝ}
    {F : Matrix (Fin d) (Fin n) 𝕜} {G : Matrix (Fin m) (Fin n) 𝕜}
    (hF : FiniteFrame.IsTight 𝕜 a (Matrix.frameCol F)) (hFG : Matrix.IsNaimarkComplement F G a) :
    colMatroid G = (colMatroid F)✶ ∧
      colMatroid ((a : 𝕜) • (1 : Matrix (Fin n) (Fin n) 𝕜) - Fᴴ * F) = (colMatroid (Fᴴ * F))✶ := by
  have hgram := colMatroid_smul_one_sub_gram_of_isTight hF
  refine ⟨?_, hgram⟩
  rw [← colMatroid_conjTranspose_mul_self G, Matrix.isNaimarkComplement_iff.mp hFG, hgram,
    colMatroid_conjTranspose_mul_self]

/-- Unitary orbit uniqueness of Naimark complements: if `G₁, G₂ : Matrix (Fin m) (Fin n) 𝕜` are
both `a`-Naimark complements of `F`, then `G₂ = U.1 * G₁` for some
`U : Matrix.unitaryGroup (Fin m) 𝕜`. -/
theorem exists_unitaryGroup_mul_eq_of_isNaimarkComplement {𝕜 : Type*} [RCLike 𝕜] {d m n : ℕ}
    {a : ℝ} {F : Matrix (Fin d) (Fin n) 𝕜} {G₁ G₂ : Matrix (Fin m) (Fin n) 𝕜}
    (h₁ : Matrix.IsNaimarkComplement F G₁ a) (h₂ : Matrix.IsNaimarkComplement F G₂ a) :
    ∃ U : Matrix.unitaryGroup (Fin m) 𝕜, G₂ = U.1 * G₁ :=
  Matrix.exists_unitaryGroup_mul_eq_of_gram_eq
    ((Matrix.isNaimarkComplement_iff.mp h₁).trans (Matrix.isNaimarkComplement_iff.mp h₂).symm)

/-- Left multiplication by a unitary matrix `U : Matrix.unitaryGroup (Fin m) 𝕜` preserves
`Matrix.IsNaimarkComplement F · a`. -/
theorem isNaimarkComplement_unitary_mul_iff {𝕜 : Type*} [RCLike 𝕜] {d m n : ℕ} {a : ℝ}
    (U : Matrix.unitaryGroup (Fin m) 𝕜) (F : Matrix (Fin d) (Fin n) 𝕜)
    (G : Matrix (Fin m) (Fin n) 𝕜) :
    Matrix.IsNaimarkComplement F (U.1 * G) a ↔ Matrix.IsNaimarkComplement F G a := by
  have hU : U.1ᴴ * U.1 = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp U.2
  have hUG : (U.1 * G)ᴴ * (U.1 * G) = Gᴴ * G := by
    calc (U.1 * G)ᴴ * (U.1 * G) = Gᴴ * (U.1ᴴ * U.1) * G := by
          simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = Gᴴ * G := by rw [hU, Matrix.mul_one]
  rw [Matrix.isNaimarkComplement_iff, Matrix.isNaimarkComplement_iff, hUG]

/-- Given an `a`-Naimark complement `G` of `F`, the set of all `m × n` `a`-Naimark complements of
`F` equals the left unitary orbit `{U.1 * G | U : Matrix.unitaryGroup (Fin m) 𝕜}`. -/
theorem setOf_isNaimarkComplement_eq_unitary_orbit {𝕜 : Type*} [RCLike 𝕜] {d m n : ℕ} {a : ℝ}
    {F : Matrix (Fin d) (Fin n) 𝕜} {G : Matrix (Fin m) (Fin n) 𝕜}
    (hFG : Matrix.IsNaimarkComplement F G a) :
    {G' : Matrix (Fin m) (Fin n) 𝕜 | Matrix.IsNaimarkComplement F G' a} =
      {U.1 * G | U : Matrix.unitaryGroup (Fin m) 𝕜} := by
  ext G'; simp only [Set.mem_ofPred_eq]
  refine ⟨fun hFG' ↦ ?_, fun ⟨U, hU⟩ ↦ hU ▸ (isNaimarkComplement_unitary_mul_iff U F G).mpr hFG⟩
  obtain ⟨U, rfl⟩ := exists_unitaryGroup_mul_eq_of_isNaimarkComplement hFG hFG'
  exact ⟨U, rfl⟩

/-- Orthogonal orbit uniqueness of real Naimark complements: if `G₁, G₂ : Matrix (Fin m) (Fin n) ℝ`
are both `a`-Naimark complements of `F`, then `G₂ = U.1 * G₁` for some
`U : Matrix.orthogonalGroup (Fin m) ℝ`. -/
theorem exists_orthogonalGroup_mul_eq_of_isNaimarkComplement {d m n : ℕ} {a : ℝ}
    {F : Matrix (Fin d) (Fin n) ℝ} {G₁ G₂ : Matrix (Fin m) (Fin n) ℝ}
    (h₁ : Matrix.IsNaimarkComplement F G₁ a) (h₂ : Matrix.IsNaimarkComplement F G₂ a) :
    ∃ U : Matrix.orthogonalGroup (Fin m) ℝ, G₂ = U.1 * G₁ := by
  obtain ⟨U, hU⟩ := exists_unitaryGroup_mul_eq_of_isNaimarkComplement h₁ h₂
  have hUorth : U.1 ∈ Matrix.orthogonalGroup (Fin m) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff]
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.mem_unitaryGroup_iff.mp U.2
  exact ⟨⟨U.1, hUorth⟩, hU⟩

end TightNaimarkComplements

/-! ### 2. Automatic Tightness of Finite Frames in One Dimension -/

section OneDimensionalFrames

/-- For any finite family `Φ : ι → EuclideanSpace 𝕜 (Fin 1)`, the analysis quadratic form satisfies
`∑ i, ‖⟪Φ i, x⟫_𝕜‖ ^ 2 = (∑ i, ‖Φ i 0‖ ^ 2) * ‖x‖ ^ 2` for every `x`. -/
theorem sum_norm_inner_sq_fin_one {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι]
    (Φ : ι → EuclideanSpace 𝕜 (Fin 1)) (x : EuclideanSpace 𝕜 (Fin 1)) :
    ∑ i : ι, ‖⟪Φ i, x⟫_𝕜‖ ^ 2 = (∑ i : ι, ‖Φ i 0‖ ^ 2) * ‖x‖ ^ 2 := by
  have hx : ‖x‖ ^ 2 = ‖x 0‖ ^ 2 := by simp [EuclideanSpace.norm_sq_eq]
  rw [hx, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hin : ⟪Φ i, x⟫_𝕜 = x 0 * conj (Φ i 0) := by simp [PiLp.inner_apply, RCLike.inner_apply]
  rw [hin, norm_mul, RCLike.norm_conj, mul_pow, mul_comm]

/-- If `Φ : ι → EuclideanSpace 𝕜 (Fin 1)` is a finite frame, then `0 < ∑ i, ‖Φ i 0‖ ^ 2`. -/
theorem sum_norm_sq_pos_of_isFrame_fin_one {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι]
    {Φ : ι → EuclideanSpace 𝕜 (Fin 1)} (hΦ : FiniteFrame.IsFrame 𝕜 Φ) :
    0 < ∑ i : ι, ‖Φ i 0‖ ^ 2 := by
  obtain ⟨A, _, hAB⟩ := hΦ
  let e₀ : EuclideanSpace 𝕜 (Fin 1) := EuclideanSpace.single 0 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have hlow := hAB.lower_bound e₀
  rw [sum_norm_inner_sq_fin_one, he₀, one_pow, mul_one, mul_one] at hlow
  exact hAB.pos_lower.trans_le hlow

/-- Every finite frame `Φ : ι → EuclideanSpace 𝕜 (Fin 1)` in a `1`-dimensional Euclidean space is
automatically tight with frame constant `∑ i, ‖Φ i 0‖ ^ 2`. -/
theorem isTight_of_isFrame_fin_one {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι]
    {Φ : ι → EuclideanSpace 𝕜 (Fin 1)} (hΦ : FiniteFrame.IsFrame 𝕜 Φ) :
    FiniteFrame.IsTight 𝕜 (∑ i : ι, ‖Φ i 0‖ ^ 2) Φ :=
  ⟨sum_norm_sq_pos_of_isFrame_fin_one hΦ, sum_norm_inner_sq_fin_one Φ⟩

/-- Every frame of two vectors `Φ : Fin 2 → EuclideanSpace ℝ (Fin 1)` in `ℝ¹` is tight with frame
constant `(Φ 0 0) ^ 2 + (Φ 1 0) ^ 2`. -/
theorem isTight_two_vectors_real_one {Φ : Fin 2 → EuclideanSpace ℝ (Fin 1)}
    (hΦ : FiniteFrame.IsFrame ℝ Φ) :
    FiniteFrame.IsTight ℝ ((Φ 0 0) ^ 2 + (Φ 1 0) ^ 2) Φ := by
  have hsum : (∑ i : Fin 2, ‖Φ i 0‖ ^ 2) = (Φ 0 0) ^ 2 + (Φ 1 0) ^ 2 := by
    rw [Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  exact hsum ▸ isTight_of_isFrame_fin_one hΦ

/-- Every frame of two vectors `Φ : Fin 2 → EuclideanSpace ℝ (Fin 1)` in `ℝ¹` admits a positive
tight-frame constant `a = (Φ 0 0) ^ 2 + (Φ 1 0) ^ 2 > 0`. -/
theorem exists_isTight_two_vectors_real_one {Φ : Fin 2 → EuclideanSpace ℝ (Fin 1)}
    (hΦ : FiniteFrame.IsFrame ℝ Φ) :
    ∃ a > 0, FiniteFrame.IsTight ℝ a Φ ∧ a = (Φ 0 0) ^ 2 + (Φ 1 0) ^ 2 := by
  have ht := isTight_two_vectors_real_one hΦ
  exact ⟨(Φ 0 0) ^ 2 + (Φ 1 0) ^ 2, ht.pos, ht, rfl⟩

/-- The columns of `F : Matrix (Fin 1) (Fin n) 𝕜` form a tight frame if and only if they form a
frame. -/
theorem isTight_frameCol_fin_one_iff_isFrame {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    {F : Matrix (Fin 1) (Fin n) 𝕜} :
    (∃ a, FiniteFrame.IsTight 𝕜 a (Matrix.frameCol F)) ↔
      FiniteFrame.IsFrame 𝕜 (Matrix.frameCol F) :=
  ⟨fun ⟨_, ha⟩ ↦ ha.isFrame, fun hF ↦ ⟨_, isTight_of_isFrame_fin_one hF⟩⟩

/-- For any `1 × 2` frame matrix `F : Matrix (Fin 1) (Fin 2) 𝕜`, its Gram matrix `Fᴴ * F` is a
positive real multiple `(a : 𝕜) • P` of an orthogonal projection `P ∈ orthProjSetK 𝕜 2`. -/
theorem exists_pos_orthProjSetK_of_isFrame_fin_one_two {𝕜 : Type*} [RCLike 𝕜]
    {F : Matrix (Fin 1) (Fin 2) 𝕜} (hF : FiniteFrame.IsFrame 𝕜 (Matrix.frameCol F)) :
    ∃ a : ℝ, 0 < a ∧ ∃ P ∈ orthProjSetK 𝕜 2, Fᴴ * F = (a : 𝕜) • P := by
  have ht := isTight_of_isFrame_fin_one hF
  let a := ∑ i : Fin 2, ‖Matrix.frameCol F i 0‖ ^ 2
  have ha_ne : (a : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr ht.pos.ne'
  refine ⟨a, ht.pos, (a : 𝕜)⁻¹ • (Fᴴ * F),
    gram_smul_inv_mem_orthProjSetK_of_isTight le_rfl (by omega) ht, ?_⟩
  rw [smul_smul, mul_inv_cancel₀ ha_ne, one_smul]

end OneDimensionalFrames

/-! ### 3. Positively Scalable Frames and Scale–Complement–Unscale Naimark Complements -/

section PositivelyScalableFrames

/-- A finite family `Φ : ι → E` in an inner product space over `𝕜` is positively scalable if `Φ` is
a frame and there exist positive scalars `c : ι → ℝ` (`∀ i, 0 < c i`) such that
`fun i ↦ (c i : 𝕜) • Φ i` is a Parseval frame. -/
def IsPositivelyScalable (𝕜 : Type*) [RCLike 𝕜] {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [Fintype ι] (Φ : ι → E) : Prop :=
  FiniteFrame.IsFrame 𝕜 Φ ∧
    ∃ c : ι → ℝ, (∀ i, 0 < c i) ∧ FiniteFrame.IsParseval 𝕜 (fun i ↦ (c i : 𝕜) • Φ i)
/-- Definitional equation for `IsPositivelyScalable`. -/
theorem isPositivelyScalable_def (𝕜 : Type*) [RCLike 𝕜] {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [Fintype ι] (Φ : ι → E) :
    IsPositivelyScalable 𝕜 Φ = (FiniteFrame.IsFrame 𝕜 Φ ∧
      ∃ c : ι → ℝ, (∀ i, 0 < c i) ∧ FiniteFrame.IsParseval 𝕜 (fun i ↦ (c i : 𝕜) • Φ i)) := by rfl
/-- Unfolding equivalence for `IsPositivelyScalable`. -/
@[simp, grind =] theorem isPositivelyScalable_iff {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [Fintype ι] {Φ : ι → E} :
    IsPositivelyScalable 𝕜 Φ ↔ FiniteFrame.IsFrame 𝕜 Φ ∧
      ∃ c : ι → ℝ, (∀ i, 0 < c i) ∧ FiniteFrame.IsParseval 𝕜 (fun i ↦ (c i : 𝕜) • Φ i) := by rfl
/-- Every positively scalable family is a finite frame. -/
theorem IsPositivelyScalable.isFrame {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [Fintype ι] {Φ : ι → E} (h : IsPositivelyScalable 𝕜 Φ) :
    FiniteFrame.IsFrame 𝕜 Φ := h.1

private lemma norm_inner_smul_ofReal_sq {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] (r : ℝ) (v x : E) :
    ‖⟪(r : 𝕜) • v, x⟫_𝕜‖ ^ 2 = r ^ 2 * ‖⟪v, x⟫_𝕜‖ ^ 2 := by
  rw [inner_smul_left, RCLike.conj_ofReal, norm_mul, RCLike.norm_ofReal, mul_pow, sq_abs]

/-- `IsPositivelyScalable 𝕜 Φ` holds if and only if there exist positive scalars `c : ι → ℝ` such
that `fun i ↦ (c i : 𝕜) • Φ i` is a Parseval frame (`FiniteFrame.IsFrame 𝕜 Φ` follows
automatically). -/
theorem isPositivelyScalable_iff_exists_pos_isParseval {𝕜 E ι : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [Fintype ι] {Φ : ι → E} :
    IsPositivelyScalable 𝕜 Φ ↔
      ∃ c : ι → ℝ, (∀ i, 0 < c i) ∧ FiniteFrame.IsParseval 𝕜 (fun i ↦ (c i : 𝕜) • Φ i) := by
  refine ⟨fun h ↦ h.2, fun ⟨c, hc, hP⟩ ↦ ⟨?_, c, hc, hP⟩⟩
  rcases isEmpty_or_nonempty ι with hEmpty | hne
  · refine ⟨1, 1, zero_lt_one, le_rfl, fun x ↦ ?_⟩
    have hx0 : ‖x‖ ^ 2 = 0 := by simpa using (hP x).symm
    simp [hx0]
  · let w : ι → ℝ := fun i ↦ (c i) ^ 2
    let cmin := Finset.univ.inf' Finset.univ_nonempty w
    let cmax := Finset.univ.sup' Finset.univ_nonempty w
    have hcmin_pos : 0 < cmin :=
      (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ sq_pos_of_pos (hc i)
    have hmin_le_max : cmin ≤ cmax := by
      obtain ⟨i₀⟩ := hne
      exact (Finset.inf'_le w (Finset.mem_univ i₀)).trans (Finset.le_sup' w (Finset.mem_univ i₀))
    have hcmax_pos : 0 < cmax := hcmin_pos.trans_le hmin_le_max
    refine ⟨cmax⁻¹, cmin⁻¹, inv_pos.mpr hcmax_pos, inv_anti₀ hcmin_pos hmin_le_max, fun x ↦ ?_⟩
    have hsum_eq : ∑ i : ι, w i * ‖⟪Φ i, x⟫_𝕜‖ ^ 2 = ‖x‖ ^ 2 := by
      simpa only [w, norm_inner_smul_ofReal_sq] using hP x
    have hle_max : ‖x‖ ^ 2 ≤ cmax * ∑ i : ι, ‖⟪Φ i, x⟫_𝕜‖ ^ 2 := by
      rw [← hsum_eq, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_right (Finset.le_sup' w (Finset.mem_univ i)) (sq_nonneg _)
    have hmin_le : cmin * ∑ i : ι, ‖⟪Φ i, x⟫_𝕜‖ ^ 2 ≤ ‖x‖ ^ 2 := by
      rw [← hsum_eq, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_right (Finset.inf'_le w (Finset.mem_univ i)) (sq_nonneg _)
    refine ⟨?_, ?_⟩
    · calc cmax⁻¹ * ‖x‖ ^ 2 ≤ cmax⁻¹ * (cmax * ∑ i : ι, ‖⟪Φ i, x⟫_𝕜‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hle_max (inv_nonneg.mpr hcmax_pos.le)
        _ = ∑ i : ι, ‖⟪Φ i, x⟫_𝕜‖ ^ 2 := inv_mul_cancel_left₀ hcmax_pos.ne' _
    · calc ∑ i : ι, ‖⟪Φ i, x⟫_𝕜‖ ^ 2 = cmin⁻¹ * (cmin * ∑ i : ι, ‖⟪Φ i, x⟫_𝕜‖ ^ 2) :=
            (inv_mul_cancel_left₀ hcmin_pos.ne' _).symm
        _ ≤ cmin⁻¹ * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_left hmin_le (inv_nonneg.mpr hcmin_pos.le)

/-- Every Parseval frame is positively scalable via constant unit weights `c = fun _ ↦ 1`. -/
theorem IsParseval.isPositivelyScalable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [Fintype ι] {Φ : ι → E} (h : FiniteFrame.IsParseval 𝕜 Φ) :
    IsPositivelyScalable 𝕜 Φ :=
  ⟨h.isFrame, fun _ ↦ 1, fun _ ↦ zero_lt_one, by simpa using h⟩

/-- Every `a`-tight frame is positively scalable via constant weights
`c = fun _ ↦ (Real.sqrt a)⁻¹`. -/
theorem IsTight.isPositivelyScalable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [Fintype ι] {a : ℝ} {Φ : ι → E} (h : FiniteFrame.IsTight 𝕜 a Φ) :
    IsPositivelyScalable 𝕜 Φ := by
  have ha := h.pos
  refine ⟨h.isFrame, fun _ ↦ (Real.sqrt a)⁻¹, fun _ ↦ inv_pos.mpr (Real.sqrt_pos.mpr ha),
    fun x ↦ ?_⟩
  simp only [norm_inner_smul_ofReal_sq, inv_pow, Real.sq_sqrt ha.le, ← Finset.mul_sum,
    h.sum_norm_inner_sq x]
  exact inv_mul_cancel_left₀ ha.ne' _

/-- Right diagonal column scaling `F * Matrix.diagonal c` multiplying column `j` of `F` by `c j`. -/
def scaleCols {R m n : Type*} [Semiring R] [Fintype n] [DecidableEq n] (c : n → R)
    (F : Matrix m n R) : Matrix m n R := F * Matrix.diagonal c
/-- Definitional equation for `scaleCols`. -/
theorem scaleCols_def {R m n : Type*} [Semiring R] [Fintype n] [DecidableEq n] (c : n → R)
    (F : Matrix m n R) : scaleCols c F = F * Matrix.diagonal c := by rfl
/-- Entry formula for `scaleCols c F`. -/
@[simp, grind =] theorem scaleCols_apply {R m n : Type*} [Semiring R] [Fintype n] [DecidableEq n]
    (c : n → R) (F : Matrix m n R) (i : m) (j : n) :
    scaleCols c F i j = F i j * c j := by rw [scaleCols_def, Matrix.mul_diagonal]
/-- The `j`-th Euclidean column vector of `scaleCols c F` equals `c j • Matrix.frameCol F j`. -/
@[simp, grind =] theorem frameCol_scaleCols {R m n : Type*} [CommSemiring R] [Fintype n]
    [DecidableEq n] (c : n → R) (F : Matrix m n R) (j : n) :
    Matrix.frameCol (scaleCols c F) j = c j • Matrix.frameCol F j := by ext i; simp [mul_comm]
/-- Scaling columns by constant `1` leaves `F` unchanged. -/
@[simp] theorem scaleCols_one {R m n : Type*} [Semiring R] [Fintype n] [DecidableEq n]
    (F : Matrix m n R) : scaleCols (fun _ ↦ 1) F = F := by
  rw [scaleCols_def, Matrix.diagonal_one, Matrix.mul_one]
/-- Composition of column scalings multiplies the column weights pointwise. -/
theorem scaleCols_scaleCols {R m n : Type*} [Semiring R] [Fintype n] [DecidableEq n]
    (c d : n → R) (F : Matrix m n R) :
    scaleCols d (scaleCols c F) = scaleCols (fun j ↦ c j * d j) F := by
  rw [scaleCols_def, scaleCols_def, scaleCols_def, Matrix.mul_assoc, Matrix.diagonal_mul_diagonal]
/-- Un-scaling `scaleCols c F` by `fun j ↦ (c j)⁻¹` recovers `F` when all `c j` are nonzero. -/
theorem scaleCols_inv_cancel {K m n : Type*} [DivisionRing K] [Fintype n] [DecidableEq n]
    {c : n → K} (hc : ∀ j, c j ≠ 0) (F : Matrix m n K) :
    scaleCols (fun j ↦ (c j)⁻¹) (scaleCols c F) = F := by
  rw [scaleCols_scaleCols]
  have h1 : (fun j ↦ c j * (c j)⁻¹) = fun _ ↦ (1 : K) := funext fun j ↦ mul_inv_cancel₀ (hc j)
  rw [h1, scaleCols_one]

/-- Scaling columns by nonzero field elements preserves matrix rank. -/
theorem rank_scaleCols {K m n : Type*} [Field K] [Fintype n] [DecidableEq n]
    {c : n → K} (hc : ∀ j, c j ≠ 0) (F : Matrix m n K) :
    (scaleCols c F).rank = F.rank := by
  refine le_antisymm (by rw [scaleCols_def]; exact Matrix.rank_mul_le_left _ _) ?_
  calc F.rank = (scaleCols (fun j ↦ (c j)⁻¹) (scaleCols c F)).rank := by
          rw [scaleCols_inv_cancel hc]
    _ ≤ (scaleCols c F).rank := by rw [scaleCols_def]; exact Matrix.rank_mul_le_left _ _

/-- Scaling columns by nonzero field elements preserves the column matroid `colMatroid F`. -/
theorem colMatroid_scaleCols {K m n : Type*} [Field K] [Fintype n] [DecidableEq n]
    {c : n → K} (hc : ∀ j, c j ≠ 0) (F : Matrix m n K) :
    colMatroid (scaleCols c F) = colMatroid F := by
  rw [colMatroid_def, colMatroid_def]
  exact Matroid.vectorMatroid_eq_of_exists_unit_smul fun j _ ↦
    ⟨Units.mk0 (c j) (hc j), funext fun i ↦ by simp [mul_comm]⟩

/-- If `fun j ↦ c j • Matrix.frameCol F j` is a Parseval frame in `EuclideanSpace ℝ (Fin d)`
(`d ≤ n`), then `scaleCols c F * (scaleCols c F)ᵀ = 1` and `scaleCols c F` admits a row Naimark
complement `G₀ : Matrix (Fin (n - d)) (Fin n) ℝ`. -/
theorem exists_isRowNaimarkComplement_scaleCols {d n : ℕ} (hd : d ≤ n) {c : Fin n → ℝ}
    {F : Matrix (Fin d) (Fin n) ℝ}
    (hP : FiniteFrame.IsParseval ℝ (fun j ↦ c j • Matrix.frameCol F j)) :
    scaleCols c F * (scaleCols c F)ᵀ = 1 ∧
      ∃ G₀ : Matrix (Fin (n - d)) (Fin n) ℝ, IsRowNaimarkComplement hd (scaleCols c F) G₀ := by
  have hcol : Matrix.frameCol (scaleCols c F) = fun j ↦ c j • Matrix.frameCol F j :=
    funext fun j ↦ frameCol_scaleCols c F j
  have hF_orth := isParseval_frameCol_iff_mul_transpose_eq_one.mp (hcol ▸ hP)
  exact ⟨hF_orth, exists_isRowNaimarkComplement hd hF_orth⟩

/-- In the scale–complement–unscale Naimark construction, un-scaling a row Naimark complement `G₀`
of `scaleCols c F` (`∀ j, 0 < c j`) yields a finite frame in `EuclideanSpace ℝ (Fin (n - d))`. -/
theorem isFrame_unscale_of_isRowNaimarkComplement {d n : ℕ} {hd : d ≤ n} {c : Fin n → ℝ}
    {F : Matrix (Fin d) (Fin n) ℝ} {G₀ : Matrix (Fin (n - d)) (Fin n) ℝ}
    (hc : ∀ j, 0 < c j) (hG₀ : IsRowNaimarkComplement hd (scaleCols c F) G₀) :
    FiniteFrame.IsFrame ℝ (Matrix.frameCol (scaleCols (fun j ↦ (c j)⁻¹) G₀)) := by
  rw [isFrame_frameCol_iff_rank_eq, rank_scaleCols (fun j ↦ inv_ne_zero (hc j).ne')]
  exact isFrame_frameCol_iff_rank_eq.mp hG₀.isParseval_frameCol_right.isFrame

/-- Gram matrix of the un-scaled Naimark complement: if `∀ j, 0 < c j` and
`IsRowNaimarkComplement hd (scaleCols c F) G₀`, then
`(scaleCols (fun j ↦ (c j)⁻¹) G₀)ᵀ * scaleCols (fun j ↦ (c j)⁻¹) G₀ =
  Matrix.diagonal (fun j ↦ (c j)⁻¹ ^ 2) - Fᵀ * F`. -/
theorem gram_unscale_of_isRowNaimarkComplement {d n : ℕ} {hd : d ≤ n} {c : Fin n → ℝ}
    {F : Matrix (Fin d) (Fin n) ℝ} {G₀ : Matrix (Fin (n - d)) (Fin n) ℝ}
    (hc : ∀ j, 0 < c j) (hG₀ : IsRowNaimarkComplement hd (scaleCols c F) G₀) :
    (scaleCols (fun j ↦ (c j)⁻¹) G₀)ᵀ * scaleCols (fun j ↦ (c j)⁻¹) G₀ =
      Matrix.diagonal (fun j ↦ (c j)⁻¹ ^ 2) - Fᵀ * F := by
  have hgram₀ : G₀ᵀ * G₀ = 1 - (scaleCols c F)ᵀ * scaleCols c F := by
    have hN := (isRowNaimarkComplement_iff_gram.mp hG₀).2.2
    simpa [Matrix.isNaimarkComplement_iff, Matrix.conjTranspose_eq_transpose_of_trivial] using hN
  let D := Matrix.diagonal c
  let Dinv := Matrix.diagonal (fun j ↦ (c j)⁻¹)
  have hmul_left : Dinv * D = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    have h1 : (fun j ↦ (c j)⁻¹ * c j) = fun _ ↦ (1 : ℝ) :=
      funext fun j ↦ inv_mul_cancel₀ (hc j).ne'
    rw [h1, Matrix.diagonal_one]
  have hmul_right : D * Dinv = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    have h1 : (fun j ↦ c j * (c j)⁻¹) = fun _ ↦ (1 : ℝ) :=
      funext fun j ↦ mul_inv_cancel₀ (hc j).ne'
    rw [h1, Matrix.diagonal_one]
  have hscF : (scaleCols c F)ᵀ * scaleCols c F = D * (Fᵀ * F) * D := by
    rw [scaleCols_def, Matrix.transpose_mul, Matrix.diagonal_transpose]
    simp only [D, Matrix.mul_assoc]
  calc (scaleCols (fun j ↦ (c j)⁻¹) G₀)ᵀ * scaleCols (fun j ↦ (c j)⁻¹) G₀
      = Dinv * (G₀ᵀ * G₀) * Dinv := by
          rw [scaleCols_def, Matrix.transpose_mul, Matrix.diagonal_transpose]
          simp only [Dinv, Matrix.mul_assoc]
    _ = Dinv * (1 - D * (Fᵀ * F) * D) * Dinv := by rw [hgram₀, hscF]
    _ = Dinv * Dinv - (Dinv * D) * (Fᵀ * F) * (D * Dinv) := by
          simp [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    _ = Matrix.diagonal (fun j ↦ (c j)⁻¹ ^ 2) - Fᵀ * F := by
          rw [hmul_left, hmul_right, Matrix.one_mul, Matrix.mul_one]
          simp [Dinv, Matrix.diagonal_mul_diagonal, sq]

/-- The un-scaled Naimark complement Gram matrix lies in `psdRankStratum ℝ n (n - d)`. -/
theorem gram_unscale_mem_psdRankStratum {d n : ℕ} {hd : d ≤ n} {c : Fin n → ℝ}
    {F : Matrix (Fin d) (Fin n) ℝ} {G₀ : Matrix (Fin (n - d)) (Fin n) ℝ}
    (hc : ∀ j, 0 < c j) (hG₀ : IsRowNaimarkComplement hd (scaleCols c F) G₀) :
    (scaleCols (fun j ↦ (c j)⁻¹) G₀)ᵀ * scaleCols (fun j ↦ (c j)⁻¹) G₀ ∈
      psdRankStratum ℝ n (n - d) ∧
    Matrix.diagonal (fun j ↦ (c j)⁻¹ ^ 2) - Fᵀ * F ∈ psdRankStratum ℝ n (n - d) := by
  have hmem : (scaleCols (fun j ↦ (c j)⁻¹) G₀)ᵀ * scaleCols (fun j ↦ (c j)⁻¹) G₀ ∈
      psdRankStratum ℝ n (n - d) :=
    mem_psdRankStratum_iff_exists_frame.mpr ⟨scaleCols (fun j ↦ (c j)⁻¹) G₀,
      isFrame_unscale_of_isRowNaimarkComplement hc hG₀,
      by simp [Matrix.conjTranspose_eq_transpose_of_trivial]⟩
  exact ⟨hmem, gram_unscale_of_isRowNaimarkComplement hc hG₀ ▸ hmem⟩

/-- When `1 ≤ d` and `d < n`, the un-scaled Naimark complement Gram matrix lies in
`psdRankDeficientSet n`. -/
theorem gram_unscale_mem_psdRankDeficientSet {d n : ℕ} {hd : d ≤ n} (hd1 : 1 ≤ d) (hdn : d < n)
    {c : Fin n → ℝ} {F : Matrix (Fin d) (Fin n) ℝ} {G₀ : Matrix (Fin (n - d)) (Fin n) ℝ}
    (hc : ∀ j, 0 < c j) (hG₀ : IsRowNaimarkComplement hd (scaleCols c F) G₀) :
    (scaleCols (fun j ↦ (c j)⁻¹) G₀)ᵀ * scaleCols (fun j ↦ (c j)⁻¹) G₀ ∈
      psdRankDeficientSet n ∧
    Matrix.diagonal (fun j ↦ (c j)⁻¹ ^ 2) - Fᵀ * F ∈ psdRankDeficientSet n := by
  obtain ⟨h₁, h₂⟩ := gram_unscale_mem_psdRankStratum hc hG₀
  exact ⟨psdRankStratum_subset_psdSet (by omega) (by omega) h₁,
    psdRankStratum_subset_psdSet (by omega) (by omega) h₂⟩

/-- Gale duality of the scale–complement–unscale Naimark construction: the un-scaled complement
`scaleCols (fun j ↦ (c j)⁻¹) G₀` represents `(colMatroid F)✶`, and its Gram matrix
`Matrix.diagonal (fun j ↦ (c j)⁻¹ ^ 2) - Fᵀ * F` represents `(colMatroid (Fᵀ * F))✶`. -/
theorem colMatroid_unscale_eq_dual {d n : ℕ} {hd : d ≤ n} {c : Fin n → ℝ}
    {F : Matrix (Fin d) (Fin n) ℝ} {G₀ : Matrix (Fin (n - d)) (Fin n) ℝ}
    (hc : ∀ j, 0 < c j) (hG₀ : IsRowNaimarkComplement hd (scaleCols c F) G₀) :
    colMatroid (scaleCols (fun j ↦ (c j)⁻¹) G₀) = (colMatroid F)✶ ∧
      colMatroid (Matrix.diagonal (fun j ↦ (c j)⁻¹ ^ 2) - Fᵀ * F) = (colMatroid (Fᵀ * F))✶ := by
  have hcol : colMatroid (scaleCols (fun j ↦ (c j)⁻¹) G₀) = (colMatroid F)✶ := by
    rw [colMatroid_scaleCols (fun j ↦ inv_ne_zero (hc j).ne'), hG₀.colMatroid_eq_dual,
      colMatroid_scaleCols (fun j ↦ (hc j).ne')]
  refine ⟨hcol, ?_⟩
  rw [← gram_unscale_of_isRowNaimarkComplement hc hG₀, colMatroid_transpose_mul_self, hcol,
    colMatroid_transpose_mul_self]

/-- Parseval specialization (`c = fun _ ↦ 1`): un-scaling by `(1 : ℝ)⁻¹` leaves `G₀` unchanged. -/
theorem unscale_const_one {m n : ℕ} (G₀ : Matrix (Fin m) (Fin n) ℝ) :
    scaleCols (fun _ : Fin n ↦ (1 : ℝ)⁻¹) G₀ = G₀ := by simp

/-- Parseval specialization (`c = fun _ ↦ 1`): if `IsRowNaimarkComplement hd F G₀`, the
scale–complement–unscale Gram matrix equals `1 - Fᵀ * F`. -/
theorem gram_unscale_const_one {d n : ℕ} {hd : d ≤ n} {F : Matrix (Fin d) (Fin n) ℝ}
    {G₀ : Matrix (Fin (n - d)) (Fin n) ℝ} (hG₀ : IsRowNaimarkComplement hd F G₀) :
    (scaleCols (fun _ : Fin n ↦ (1 : ℝ)⁻¹) G₀)ᵀ * scaleCols (fun _ : Fin n ↦ (1 : ℝ)⁻¹) G₀ =
      1 - Fᵀ * F := by
  have hG₀' : IsRowNaimarkComplement hd (scaleCols (fun _ : Fin n ↦ (1 : ℝ)) F) G₀ := by
    rwa [scaleCols_one]
  simpa using gram_unscale_of_isRowNaimarkComplement (fun _ ↦ zero_lt_one) hG₀'

/-- Tight specialization (`c = fun _ ↦ (Real.sqrt a)⁻¹` for an `a`-tight frame `F`): the un-scaled
complement is `a`-tight and its Gram matrix equals `a • 1 - Fᵀ * F`. -/
theorem gram_unscale_const_inv_sqrt {d n : ℕ} {hd : d ≤ n} {a : ℝ} (ha : 0 < a)
    {F : Matrix (Fin d) (Fin n) ℝ} {G₀ : Matrix (Fin (n - d)) (Fin n) ℝ}
    (hG₀ : IsRowNaimarkComplement hd (scaleCols (fun _ ↦ (Real.sqrt a)⁻¹) F) G₀) :
    (scaleCols (fun _ : Fin n ↦ ((Real.sqrt a)⁻¹)⁻¹) G₀)ᵀ *
        scaleCols (fun _ : Fin n ↦ ((Real.sqrt a)⁻¹)⁻¹) G₀ = a • 1 - Fᵀ * F ∧
      FiniteFrame.IsTight ℝ a
        (Matrix.frameCol (scaleCols (fun _ : Fin n ↦ ((Real.sqrt a)⁻¹)⁻¹) G₀)) := by
  have hc : ∀ _ : Fin n, 0 < (Real.sqrt a)⁻¹ := fun _ ↦ inv_pos.mpr (Real.sqrt_pos.mpr ha)
  have hgram := gram_unscale_of_isRowNaimarkComplement hc hG₀
  have hdiag : Matrix.diagonal (fun _ : Fin n ↦ ((Real.sqrt a)⁻¹)⁻¹ ^ 2) = a • 1 := by
    ext j₁ j₂; by_cases h : j₁ = j₂ <;> simp [h, Real.sq_sqrt ha.le]
  rw [hdiag] at hgram
  refine ⟨hgram, isTight_frameCol_iff_mul_transpose_eq_smul_one.mpr ⟨ha, ?_⟩⟩
  have hsmul : scaleCols (fun _ : Fin n ↦ ((Real.sqrt a)⁻¹)⁻¹) G₀ = Real.sqrt a • G₀ := by
    ext i j; simp [mul_comm]
  rw [hsmul, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    Real.mul_self_sqrt ha.le, (isRowNaimarkComplement_iff_blocks.mp hG₀).2.1]

/-- Every positively scalable real `d × n` frame matrix `F` satisfies `d ≤ n` and admits positive
weights `c` and an un-scaled complementary `(n - d) × n` frame `G` with Gram matrix
`Matrix.diagonal (fun j ↦ (c j)⁻¹ ^ 2) - Fᵀ * F ∈ psdRankStratum ℝ n (n - d)` and Gale-dual column
matroid `colMatroid G = (colMatroid F)✶`. -/
theorem exists_unscaled_complement_of_isPositivelyScalable {d n : ℕ}
    {F : Matrix (Fin d) (Fin n) ℝ} (hF : IsPositivelyScalable ℝ (Matrix.frameCol F)) :
    d ≤ n ∧ ∃ c : Fin n → ℝ, (∀ j, 0 < c j) ∧
      ∃ G : Matrix (Fin (n - d)) (Fin n) ℝ,
        FiniteFrame.IsFrame ℝ (Matrix.frameCol G) ∧
        Gᵀ * G = Matrix.diagonal (fun j ↦ (c j)⁻¹ ^ 2) - Fᵀ * F ∧
        Gᵀ * G ∈ psdRankStratum ℝ n (n - d) ∧
        colMatroid G = (colMatroid F)✶ := by
  have hd : d ≤ n := le_of_isFrame_frameCol hF.isFrame
  obtain ⟨c, hc, hP⟩ := hF.2
  have hP' : FiniteFrame.IsParseval ℝ (fun j ↦ c j • Matrix.frameCol F j) := by simpa using hP
  obtain ⟨_, G₀, hG₀⟩ := exists_isRowNaimarkComplement_scaleCols hd hP'
  exact ⟨hd, c, hc, scaleCols (fun j ↦ (c j)⁻¹) G₀,
    isFrame_unscale_of_isRowNaimarkComplement hc hG₀,
    gram_unscale_of_isRowNaimarkComplement hc hG₀,
    (gram_unscale_mem_psdRankStratum hc hG₀).1,
    (colMatroid_unscale_eq_dual hc hG₀).1⟩

/-- Concrete `2 × 3` real frame matrix with columns `(2, 0)`, `(0, 1)`, `(0, 1)`, which is
positively scalable via `c = (1/2, 1/√2, 1/√2)` (`F * Fᵀ = diag(4, 2)` is non-scalar, so the frame
is not tight). -/
def nonTightScalableFrame : Matrix (Fin 2) (Fin 3) ℝ := !![2, 0, 0; 0, 1, 1]
/-- Definitional equation for `nonTightScalableFrame`. -/
theorem nonTightScalableFrame_def :
    nonTightScalableFrame = !![(2 : ℝ), 0, 0; 0, 1, 1] := by rfl

/-- The `2 × 3` matrix `nonTightScalableFrame` is positively scalable in `EuclideanSpace ℝ (Fin 2)`.
-/
theorem isPositivelyScalable_nonTightScalableFrame :
    IsPositivelyScalable ℝ (Matrix.frameCol nonTightScalableFrame) := by
  rw [isPositivelyScalable_iff_exists_pos_isParseval]
  let c : Fin 3 → ℝ := ![2⁻¹, (Real.sqrt 2)⁻¹, (Real.sqrt 2)⁻¹]
  refine ⟨c, fun j ↦ ?_, ?_⟩
  · fin_cases j
    · norm_num [c]
    · exact inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num))
    · exact inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num))
  · have hcol : (fun j ↦ (c j : ℝ) • Matrix.frameCol nonTightScalableFrame j) =
        Matrix.frameCol (scaleCols c nonTightScalableFrame) :=
      funext fun j ↦ (frameCol_scaleCols c nonTightScalableFrame j).symm
    change FiniteFrame.IsParseval ℝ (fun j ↦ (c j : ℝ) • Matrix.frameCol nonTightScalableFrame j)
    rw [hcol, isParseval_frameCol_iff_mul_transpose_eq_one]
    ext i₁ i₂
    have hsq : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (2 : ℝ)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    fin_cases i₁ <;> fin_cases i₂ <;>
      · rw [Matrix.mul_apply, Fin.sum_univ_three]
        norm_num [nonTightScalableFrame, c, scaleCols_apply, hsq]

/-- The columns of `nonTightScalableFrame` form a frame in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isFrame_nonTightScalableFrame :
    FiniteFrame.IsFrame ℝ (Matrix.frameCol nonTightScalableFrame) :=
  isPositivelyScalable_nonTightScalableFrame.isFrame

/-- The positively scalable `2 × 3` frame `nonTightScalableFrame` is not tight for any constant `a`.
-/
theorem not_exists_isTight_nonTightScalableFrame :
    ¬ ∃ a, FiniteFrame.IsTight ℝ a (Matrix.frameCol nonTightScalableFrame) := by
  rintro ⟨a, hT⟩
  have hFF := (isTight_frameCol_iff_mul_transpose_eq_smul_one.mp hT).2
  have h00 := congrFun (congrFun hFF 0) 0
  have h11 := congrFun (congrFun hFF 1) 1
  have hl00 : (nonTightScalableFrame * nonTightScalableFrameᵀ) 0 0 = 4 := by
    rw [Matrix.mul_apply, Fin.sum_univ_three]; norm_num [nonTightScalableFrame]
  have hl11 : (nonTightScalableFrame * nonTightScalableFrameᵀ) 1 1 = 2 := by
    rw [Matrix.mul_apply, Fin.sum_univ_three]; norm_num [nonTightScalableFrame]
  rw [hl00, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h00
  rw [hl11, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h11
  linarith

end PositivelyScalableFrames

/-! ### 4. Complementary Strata of `d × 2d` Frames -/

section ComplementaryMiddleStrata

/-- For `n = 2 * d`, the complementary rank-`(2 * d - d)` positive-semidefinite stratum equals the
rank-`d` stratum `psdRankStratum 𝕜 (2 * d) d`. -/
theorem psdRankStratum_two_mul_compl (𝕜 : Type*) [RCLike 𝕜] (d : ℕ) :
    psdRankStratum 𝕜 (2 * d) (2 * d - d) = psdRankStratum 𝕜 (2 * d) d := by
  rw [show 2 * d - d = d by omega]

/-- Canonical identity homeomorphism between the rank-`d` and complementary rank-`(2 * d - d)`
positive-semidefinite strata of `(2 * d) × (2 * d)` matrices over `𝕜`. -/
def psdRankStratumTwoMulHomeomorph (𝕜 : Type*) [RCLike 𝕜] (d : ℕ) :
    psdRankStratum 𝕜 (2 * d) d ≃ₜ psdRankStratum 𝕜 (2 * d) (2 * d - d) where
  toFun A := ⟨A.1, (psdRankStratum_two_mul_compl 𝕜 d).symm ▸ A.2⟩
  invFun A := ⟨A.1, (psdRankStratum_two_mul_compl 𝕜 d) ▸ A.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_subtype_val.subtype_mk _
  continuous_invFun := continuous_subtype_val.subtype_mk _
/-- Underlying matrix of `psdRankStratumTwoMulHomeomorph 𝕜 d A` is `A.1`. -/
@[simp, grind =] theorem coe_psdRankStratumTwoMulHomeomorph {𝕜 : Type*} [RCLike 𝕜] {d : ℕ}
    (A : psdRankStratum 𝕜 (2 * d) d) :
    (psdRankStratumTwoMulHomeomorph 𝕜 d A : Matrix (Fin (2 * d)) (Fin (2 * d)) 𝕜) = A.1 := by rfl
/-- Underlying matrix of `(psdRankStratumTwoMulHomeomorph 𝕜 d).symm A` is `A.1`. -/
@[simp, grind =] theorem coe_psdRankStratumTwoMulHomeomorph_symm {𝕜 : Type*} [RCLike 𝕜] {d : ℕ}
    (A : psdRankStratum 𝕜 (2 * d) (2 * d - d)) :
    ((psdRankStratumTwoMulHomeomorph 𝕜 d).symm A :
      Matrix (Fin (2 * d)) (Fin (2 * d)) 𝕜) = A.1 := by rfl

/-- Equality of real manifold dimensions between the complementary rank-`(2 * d - d)` and rank-`d`
strata for `n = 2 * d`. -/
theorem dim_psdRankStratum_real_two_mul_compl (d : ℕ) :
    (2 * d - d) * (2 * d) - (2 * d - d).choose 2 = d * (2 * d) - d.choose 2 := by
  rw [show 2 * d - d = d by omega]

/-- Equality of real manifold dimensions between the complementary complex rank-`(2 * d - d)` and
rank-`d` strata for `n = 2 * d`. -/
theorem dim_psdRankStratum_complex_two_mul_compl (d : ℕ) :
    2 * (2 * d - d) * (2 * d) - (2 * d - d) ^ 2 = 2 * d * (2 * d) - d ^ 2 := by
  rw [show 2 * d - d = d by omega]

/-- Closed-form real dimension `3 * d ^ 2` of the complex rank-`d` stratum in ambient size `2 * d`.
-/
theorem dim_psdRankStratum_complex_two_mul_eq (d : ℕ) :
    2 * d * (2 * d) - d ^ 2 = 3 * d ^ 2 := by
  rw [show 2 * d * (2 * d) = 3 * d ^ 2 + d ^ 2 by ring, Nat.add_sub_cancel]

/-- Every rank-`d` orthogonal projection lies in `psdRankStratum 𝕜 n d`, and for `n = 2 * d` the
Naimark complement `1 - P` preserves `orthProjRankSet 𝕜 (2 * d) d`. -/
theorem one_sub_mem_orthProjRankSet_two_mul {𝕜 : Type*} [RCLike 𝕜] {d : ℕ}
    {P : Matrix (Fin (2 * d)) (Fin (2 * d)) 𝕜} (hP : P ∈ orthProjRankSet 𝕜 (2 * d) d) :
    P ∈ psdRankStratum 𝕜 (2 * d) d ∧ 1 - P ∈ orthProjRankSet 𝕜 (2 * d) d := by
  have hsub := one_sub_mem_orthProjRankSet hP
  rw [show 2 * d - d = d by omega] at hsub
  exact ⟨⟨posSemidef_of_mem_orthProjRankSet hP, (mem_orthProjRankSet_iff.mp hP).2.2⟩, hsub⟩

private lemma trace_smul_one_sub_mem_psdRankStratum_two_one
    {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A ∈ psdRankStratum ℝ 2 1) :
    A.trace • (1 : Matrix (Fin 2) (Fin 2) ℝ) - A ∈ psdRankStratum ℝ 2 1 ∧
      ∃ F : Matrix (Fin 1) (Fin 2) ℝ,
        FiniteFrame.IsTight ℝ A.trace (Matrix.frameCol F) ∧ A = Fᵀ * F := by
  obtain ⟨F, hF_frame, hAF⟩ := mem_psdRankStratum_iff_exists_frame.mp hA
  rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hAF
  have ht := isTight_of_isFrame_fin_one hF_frame
  have htr : A.trace = ∑ j : Fin 2, ‖Matrix.frameCol F j 0‖ ^ 2 := by
    rw [hAF, Matrix.trace_fin_two, Fin.sum_univ_two]; simp [Matrix.mul_apply, Real.norm_eq_abs, sq]
  have hFt : FiniteFrame.IsTight ℝ A.trace (Matrix.frameCol F) := htr ▸ ht
  obtain ⟨G, hGt, hFG⟩ := exists_isTight_and_isNaimarkComplement hFt
  have hN : Gᵀ * G = A.trace • (1 : Matrix (Fin 2) (Fin 2) ℝ) - A := by
    simpa [Matrix.isNaimarkComplement_iff, Matrix.conjTranspose_eq_transpose_of_trivial, hAF]
      using hFG
  exact ⟨hN ▸ gram_mem_psdRankStratum_of_isTight hGt, F, hFt, hAF⟩

/-- On the `d = 1` middle stratum `psdRankStratum ℝ 2 1` of `1 × 2` real frames, the map
`A ↦ A.trace • 1 - A` sends `psdRankStratum ℝ 2 1` into itself (contrasting with the conjectured
obstruction for `d > 1`). -/
def naimarkRankOneTwoMap (A : psdRankStratum ℝ 2 1) : psdRankStratum ℝ 2 1 :=
  ⟨A.1.trace • 1 - A.1, (trace_smul_one_sub_mem_psdRankStratum_two_one A.2).1⟩
/-- Underlying matrix formula for `naimarkRankOneTwoMap`. -/
@[simp, grind =] theorem coe_naimarkRankOneTwoMap (A : psdRankStratum ℝ 2 1) :
    (naimarkRankOneTwoMap A : Matrix (Fin 2) (Fin 2) ℝ) = A.1.trace • 1 - A.1 := by rfl
/-- `naimarkRankOneTwoMap` is continuous on `psdRankStratum ℝ 2 1`. -/
@[fun_prop] theorem continuous_naimarkRankOneTwoMap : Continuous naimarkRankOneTwoMap :=
  (((continuous_subtype_val.matrix_trace).smul continuous_const).sub
    continuous_subtype_val).subtype_mk _

/-- `naimarkRankOneTwoMap` is an involution on `psdRankStratum ℝ 2 1`. -/
theorem involutive_naimarkRankOneTwoMap : Function.Involutive naimarkRankOneTwoMap := by
  intro A; apply Subtype.ext
  have htr : (A.1.trace • (1 : Matrix (Fin 2) (Fin 2) ℝ) - A.1).trace = A.1.trace := by
    rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin]
    simp [smul_eq_mul]; ring
  simp [coe_naimarkRankOneTwoMap, htr]

/-- `naimarkRankOneTwoMap` is Gale: `colMatroid (naimarkRankOneTwoMap A).1 = (colMatroid A.1)✶`. -/
theorem colMatroid_naimarkRankOneTwoMap (A : psdRankStratum ℝ 2 1) :
    colMatroid (naimarkRankOneTwoMap A).1 = (colMatroid A.1)✶ := by
  obtain ⟨_, F, hFt, hAF⟩ := trace_smul_one_sub_mem_psdRankStratum_two_one A.2
  simpa [coe_naimarkRankOneTwoMap, Matrix.conjTranspose_eq_transpose_of_trivial, ← hAF] using
    colMatroid_smul_one_sub_gram_of_isTight hFt

/-- On `orthProjRankSet ℝ 2 1`, `naimarkRankOneTwoMap` agrees with the Naimark complement `1 - P`.
-/
theorem naimarkRankOneTwoMap_eq_one_sub_of_mem_orthProjRankSet
    {P : Matrix (Fin 2) (Fin 2) ℝ} (hP : P ∈ orthProjRankSet ℝ 2 1) :
    (naimarkRankOneTwoMap
      ⟨P, posSemidef_of_mem_orthProjRankSet hP, (mem_orthProjRankSet_iff.mp hP).2.2⟩).1 =
      1 - P := by
  obtain ⟨F, hF, rfl⟩ := (orthProjRankSet_eq_gram_stiefelMatrix 1 2 ▸ hP :
    P ∈ {Fᵀ * F | F ∈ stiefelMatrix 1 2})
  have htr : (Fᵀ * F).trace = 1 := by
    rw [Matrix.trace_mul_comm, mem_stiefelMatrix_iff.mp hF, Matrix.trace_one, Fintype.card_fin,
      Nat.cast_one]
  rw [coe_naimarkRankOneTwoMap, htr, one_smul]

end ComplementaryMiddleStrata

end Papers.arxiv_2504_09534
