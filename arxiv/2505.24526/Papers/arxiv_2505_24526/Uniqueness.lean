module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomasz Kobos, "Spaces with the maximal
   projection constant revisited", arXiv:2505.24526 (v2), https://arxiv.org/abs/2505.24526v2.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_24526.ContinuumNonUniqueness
public import Papers.arxiv_2505_24526.HexagonGeometry
public import Papers.arxiv_2505_24526.MaximalSpaces

/-!
# Uniqueness of Maximal Projection Constant Spaces (Corollary 5.2)

This module assembles the complete uniqueness characterizations of Corollary 5.2
from Tomasz Kobos, *Spaces with the maximal projection constant revisited* (`arXiv:2505.24526v2`),
proved under standard Lean axioms:

Assuming `2 ≤ n` and `ExistsMaximalETF 𝕜 n`:
1. There exists a unique `n`-dimensional normed space `X` over `𝕜` (up to `𝕜`-linear isometry)
   satisfying `(NormedSpace.projectionConstant 𝕜 X).toReal = maxProjectionConstant 𝕜 n` if and
   only if `n = 2` and `(RCLike.I : 𝕜) = 0`.
2. In the real planar case (`𝕜 = ℝ`, `n = 2`), a `2`-dimensional real normed space `X` (identified
   linearly with `EuclideanSpace ℝ (Fin 2)` via `e`) attains `maxProjectionConstant ℝ 2` if and
   only if its closed unit ball `e '' Metric.closedBall 0 1` is a `0`-symmetric linear image of the
   regular hexagon `convexHull ℝ (Set.range regularHexagonVertices)`.
3. Whenever `¬ (n = 2 ∧ (RCLike.I : 𝕜) = 0)`, `ContinuumNonUniqueness.lean` yields a
   continuum-sized family (`Cardinal.mk S = Cardinal.continuum`) of pairwise non-isometric
   `n`-dimensional subspaces of `lp (fun _ : ℕ ↦ 𝕜) ∞` attaining `maxProjectionConstant 𝕜 n`.

## Main declarations

- `Papers.arxiv_2505_24526.nonempty_linearIsometryEquiv_of_two_of_I_eq_zero`: planar uniqueness
  up to `𝕜`-linear isometry over real `RCLike` scalar fields.
- `Papers.arxiv_2505_24526.projectionConstant_real_two_eq_max_iff_unitBall_linear_regularHexagon`:
  characterization of `2`-dimensional real maximal projection constant spaces by `0`-centered
  linear regular-hexagon unit balls.
- `Papers.arxiv_2505_24526.exists_maxProjectionConstant_subspace`: existence of a maximal
  projection constant subspace of `lp (fun _ : ℕ ↦ 𝕜) ∞`.
- `Papers.arxiv_2505_24526.all_isometric_maxProjectionConstant_iff`,
  `Papers.arxiv_2505_24526.exists_unique_isometry_maxProjectionConstant_iff`: complete uniqueness
  characterizations (Corollary 5.2).

## Source correspondence

Corresponds to Corollary 5.2 (`\label{coruniq}`, lines 1181–1198) of
`MaxProjConstRevised.tex` (`arXiv:2505.24526v2`).

## Formalization notes

None in this module (see `Papers/arxiv_2505_24526/README.md`, `## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2505_24526

open scoped InnerProductSpace ComplexConjugate ENNReal NNReal Pointwise

universe u

section PlanarHexagonUniqueness

/-- Any two `2`-dimensional `𝕜`-normed spaces attaining `maxProjectionConstant 𝕜 2` over a real
`RCLike` scalar field (`(RCLike.I : 𝕜) = 0`) are `𝕜`-linearly isometric. -/
theorem nonempty_linearIsometryEquiv_of_two_of_I_eq_zero {𝕜 : Type u} [RCLike 𝕜]
    (hI : (RCLike.I : 𝕜) = 0) (hex : ExistsMaximalETF 𝕜 2)
    (X Y : Type u) [NormedAddCommGroup X] [NormedSpace 𝕜 X] [FiniteDimensional 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [FiniteDimensional 𝕜 Y]
    (hdimX : Module.finrank 𝕜 X = 2) (hdimY : Module.finrank 𝕜 Y = 2)
    (hlamX : (NormedSpace.projectionConstant 𝕜 X).toReal = maxProjectionConstant 𝕜 2)
    (hlamY : (NormedSpace.projectionConstant 𝕜 Y).toReal = maxProjectionConstant 𝕜 2) :
    Nonempty (X ≃ₗᵢ[𝕜] Y) := by
  have hn2 : (2 : ℕ) ≤ 2 := le_rfl
  have hn1 : (1 : ℕ) ≤ 2 := by omega
  have hmax_eq : maxProjectionConstant 𝕜 2 = konigTomczakBound 𝕜 2 :=
    (maxProjectionConstant_eq_konigTomczakBound_iff 𝕜 hn2).mpr hex
  obtain ⟨eX⟩ : Nonempty (X ≃ₗ[𝕜] EuclideanSpace 𝕜 (Fin 2)) :=
    ⟨(Module.finBasisOfFinrankEq 𝕜 X hdimX).equivFun.trans
      (WithLp.linearEquiv 2 𝕜 (Fin 2 → 𝕜)).symm⟩
  obtain ⟨eY⟩ : Nonempty (Y ≃ₗ[𝕜] EuclideanSpace 𝕜 (Fin 2)) :=
    ⟨(Module.finBasisOfFinrankEq 𝕜 Y hdimY).equivFun.trans
      (WithLp.linearEquiv 2 𝕜 (Fin 2 → 𝕜)).symm⟩
  obtain ⟨wX, TX, hwX, hlowX, hhighX⟩ :=
    (projectionConstant_eq_konigTomczakBound_iff_euclideanDualBall hn2 eX).mp
      (hlamX.trans hmax_eq)
  obtain ⟨wY, TY, hwY, hlowY, hhighY⟩ :=
    (projectionConstant_eq_konigTomczakBound_iff_euclideanDualBall hn2 eY).mp
      (hlamY.trans hmax_eq)
  have heqX_zon := (hwX.convexHull_balancedHull_eq_scaled_balancedZonotope_iff hn2).mpr ⟨rfl, hI⟩
  have heqY_zon := (hwY.convexHull_balancedHull_eq_scaled_balancedZonotope_iff hn2).mpr ⟨rfl, hI⟩
  have hTX_eq : TX '' euclideanDualBall 𝕜 eX = convexHull ℝ (balancedHull 𝕜 (Set.range wX)) :=
    Set.Subset.antisymm (hhighX.trans_eq heqX_zon.symm) hlowX
  have hTY_eq : TY '' euclideanDualBall 𝕜 eY = convexHull ℝ (balancedHull 𝕜 (Set.range wY)) :=
    Set.Subset.antisymm (hhighY.trans_eq heqY_zon.symm) hlowY
  have hTX_bij : Function.Bijective TX := by
    refine bijective_of_range_maximalETF_subset hn1 finrank_euclideanSpace_fin hwX ?_
    rintro _ ⟨j, rfl⟩
    rcases hlowX (subset_convexHull ℝ _ (subset_balancedHull 𝕜 ⟨j, rfl⟩)) with ⟨v, _, hv⟩
    exact LinearMap.mem_range.mpr ⟨v, hv⟩
  have hTY_bij : Function.Bijective TY := by
    refine bijective_of_range_maximalETF_subset hn1 finrank_euclideanSpace_fin hwY ?_
    rintro _ ⟨j, rfl⟩
    rcases hlowY (subset_convexHull ℝ _ (subset_balancedHull 𝕜 ⟨j, rfl⟩)) with ⟨v, _, hv⟩
    exact LinearMap.mem_range.mpr ⟨v, hv⟩
  obtain ⟨LX, hLX_img⟩ : ∃ LX : EuclideanSpace 𝕜 (Fin 2) ≃ₗ[𝕜] EuclideanSpace 𝕜 (Fin 2),
      LX '' euclideanDualBall 𝕜 eX = convexHull ℝ (balancedHull 𝕜 (Set.range wX)) :=
    ⟨LinearEquiv.ofBijective TX hTX_bij, by
      have hcoe : ⇑(LinearEquiv.ofBijective TX hTX_bij) = ⇑TX :=
        funext fun x ↦ LinearEquiv.ofBijective_apply TX x
      rwa [hcoe]⟩
  obtain ⟨LY, hLY_img⟩ : ∃ LY : EuclideanSpace 𝕜 (Fin 2) ≃ₗ[𝕜] EuclideanSpace 𝕜 (Fin 2),
      LY '' euclideanDualBall 𝕜 eY = convexHull ℝ (balancedHull 𝕜 (Set.range wY)) :=
    ⟨LinearEquiv.ofBijective TY hTY_bij, by
      have hcoe : ⇑(LinearEquiv.ofBijective TY hTY_bij) = ⇑TY :=
        funext fun x ↦ LinearEquiv.ofBijective_apply TY x
      rwa [hcoe]⟩
  obtain ⟨M, hM⟩ := exists_linearEquiv_absconv_maximalETF_two_of_I_eq_zero hI hwY hwX
  rw [nonempty_linearIsometryEquiv_iff_exists_linearEquiv_euclideanDualBall eX eY]
  refine ⟨LY.trans (M.trans LX.symm), ?_⟩
  have hcomp_img : ⇑(LY.trans (M.trans LX.symm)) '' euclideanDualBall 𝕜 eY =
      LX.symm '' (M '' (LY '' euclideanDualBall 𝕜 eY)) := by
    rw [← Set.image_comp, ← Set.image_comp]; rfl
  rw [hcomp_img, hLY_img, hM, ← hLX_img, ← Set.image_comp]
  ext z; simp

/-- **Corollary 5.2 (regular-hexagon unit-ball characterization in `ℝ²`)**:
for any `2`-dimensional real normed space `X` identified linearly with
`EuclideanSpace ℝ (Fin 2)` via `e : X ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2)`,
`(NormedSpace.projectionConstant ℝ X).toReal = maxProjectionConstant ℝ 2` if and only if the closed
unit ball `e '' Metric.closedBall (0 : X) 1` is the image of the regular hexagon
`convexHull ℝ (Set.range regularHexagonVertices)` under a linear equivalence
`A : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2)`. -/
theorem projectionConstant_real_two_eq_max_iff_unitBall_linear_regularHexagon
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (e : X ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) :
    (NormedSpace.projectionConstant ℝ X).toReal = maxProjectionConstant ℝ 2 ↔
      ∃ A : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2),
        e '' Metric.closedBall (0 : X) 1 =
          A '' convexHull ℝ (Set.range regularHexagonVertices) := by
  have _ : FiniteDimensional ℝ X := Module.Finite.equiv e.symm
  have hdimX : Module.finrank ℝ X = 2 := e.finrank_eq.trans finrank_euclideanSpace_fin
  have h3 : Matrix.gerzonBound ℝ 2 = 3 := by simp
  let e_fin : Fin (Matrix.gerzonBound ℝ 2) ≃ Fin 3 := finCongr h3
  have _ : Nonempty (Fin (Matrix.gerzonBound ℝ 2)) := ⟨e_fin.symm 0⟩
  let w_hex : Fin (Matrix.gerzonBound ℝ 2) → EuclideanSpace ℝ (Fin 2) :=
    fun j ↦ Matrix.frameCol Matrix.planarEquilateralETF (e_fin j)
  have hw_hex : IsMaximalETF ℝ w_hex := by
    rw [isMaximalETF_iff]
    have hetf := Matrix.isETF_planarEquilateralETF
    have hbound : (Matrix.gerzonBound ℝ 2 : ℝ) / (2 : ℕ) = 3 / 2 := by rw [h3]; norm_num
    have hcoh : Matrix.welchMaxCoherence ℝ 2 = 1 / 2 := by
      rw [Matrix.welchMaxCoherence_real]
      have h4 : √((2 : ℕ) + (2 : ℝ)) = 2 := by
        norm_num; rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by positivity)]
      rw [h4]
    rw [hbound, hcoh]
    refine ⟨⟨by norm_num, ?_⟩, ⟨zero_lt_one, by positivity, fun j ↦ ?_, fun j k hjk ↦ ?_⟩⟩
    · rw [← hetf.1.2]; ext r s
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, vectorMatrix_apply]
      exact e_fin.sum_comp fun m ↦
        Matrix.planarEquilateralETF r m * star (Matrix.planarEquilateralETF s m)
    · simpa using hetf.2.norm_frameCol_sq (e_fin j)
    · simpa using hetf.2.norm_inner_frameCol_of_ne (e_fin.injective.ne hjk)
  obtain ⟨Y_hex, e_hex, hfd_hex, hdim_hex, hy_hex_norm, _, hlam_hex⟩ :=
    exists_subspace_lp_top_of_sandwich_gen (by decide) hw_hex w_hex Set.Subset.rfl
      (hw_hex.convexHull_balancedHull_subset_scaled_balancedZonotope (by decide))
  have _ : FiniteDimensional ℝ Y_hex := hfd_hex
  have hball_hex : e_hex '' Metric.closedBall (0 : Y_hex) 1 =
      convexHull ℝ (Set.range regularHexagonVertices) := by
    rw [convexHull_regularHexagonVertices_eq]
    ext z
    simp only [Set.mem_image, Metric.mem_closedBall, dist_zero_right, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨y, hy, rfl⟩ k
      rw [hy_hex_norm y] at hy
      simp_rw [Real.norm_eq_abs] at hy
      have hi : |⟪w_hex (e_fin.symm k), e_hex y⟫_ℝ| ≤ ⨆ i, |⟪w_hex i, e_hex y⟫_ℝ| :=
        le_ciSup (f := fun i ↦ |⟪w_hex i, e_hex y⟫_ℝ|) (Finite.bddAbove_range _) (e_fin.symm k)
      simpa [w_hex] using hi.trans hy
    · intro hz
      refine ⟨e_hex.symm z, ?_, e_hex.apply_symm_apply z⟩
      rw [hy_hex_norm, e_hex.apply_symm_apply]
      exact ciSup_le fun i ↦ by simpa [w_hex, Real.norm_eq_abs] using hz (e_fin i)
  constructor
  · intro hlamX
    let X' := LinearMap.range (NormedSpace.toLpNatTopLinearIsometry ℝ X).toLinearMap
    let V : X ≃ₗᵢ[ℝ] X' := (NormedSpace.toLpNatTopLinearIsometry ℝ X).equivRange
    have _ : FiniteDimensional ℝ X' := Module.Finite.equiv V.toLinearEquiv
    have hdimV : Module.finrank ℝ X' = 2 := V.toLinearEquiv.finrank_eq.symm.trans hdimX
    have hlamV : (NormedSpace.projectionConstant ℝ X').toReal = maxProjectionConstant ℝ 2 := by
      rw [← V.projectionConstant_eq_of_finiteDimensional, hlamX]
    obtain ⟨U'⟩ := nonempty_linearIsometryEquiv_of_two_of_I_eq_zero (by simp : (RCLike.I : ℝ) = 0)
      existsMaximalETF_real_two Y_hex X' hdim_hex hdimV hlam_hex hlamV
    let U : Y_hex ≃ₗᵢ[ℝ] X := U'.trans V.symm
    refine ⟨e_hex.symm.trans (U.toLinearEquiv.trans e), ?_⟩
    rw [← hball_hex]
    ext z
    simp only [Set.mem_image, Metric.mem_closedBall, dist_zero_right, LinearEquiv.trans_apply]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨e_hex (U.symm x), ⟨U.symm x, by simpa using hx, rfl⟩, by simp⟩
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨U y, by simpa using hy, by simp⟩
  · rintro ⟨A, hA_eq⟩
    rw [← hball_hex] at hA_eq
    let L : X ≃ₗ[ℝ] Y_hex := e.trans (A.symm.trans e_hex.symm)
    have hL_ball : ∀ x : X, ‖x‖ ≤ 1 ↔ ‖L x‖ ≤ 1 := fun x ↦ by
      constructor
      · intro hx
        have hmem : e x ∈ A '' (e_hex '' Metric.closedBall (0 : Y_hex) 1) := by
          rw [← hA_eq]; exact ⟨x, by simpa using hx, rfl⟩
        rcases hmem with ⟨_, ⟨y, hy, rfl⟩, heq⟩
        have hy_eq : L x = y := by
          dsimp [L]; rw [← heq, A.symm_apply_apply, e_hex.symm_apply_apply]
        rw [hy_eq]; simpa using hy
      · intro hLx
        have hmem : e (L.symm (L x)) ∈ e '' Metric.closedBall (0 : X) 1 := by
          rw [hA_eq]
          exact ⟨e_hex (L x), ⟨L x, by simpa using hLx, rfl⟩, by simp [L]⟩
        rcases hmem with ⟨x', hx', hex'⟩
        rw [L.symm_apply_apply] at hex'
        rw [← e.injective hex']; simpa using hx'
    have hL_norm : ∀ x : X, ‖L x‖ = ‖x‖ := fun x ↦ by
      by_cases hx0 : x = 0
      · simp [hx0]
      · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
        have hLx_ne : L x ≠ 0 := fun h0 ↦ hx0 (L.injective (by simpa using h0))
        have hLx_pos : 0 < ‖L x‖ := norm_pos_iff.mpr hLx_ne
        refine le_antisymm ?_ ?_
        · have h1 : ‖‖x‖⁻¹ • x‖ ≤ 1 := by
            rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le),
              inv_mul_cancel₀ hx_pos.ne']
          have h2 := (hL_ball _).mp h1
          rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le),
            inv_mul_le_iff₀ hx_pos, mul_one] at h2
          exact h2
        · have h1 : ‖‖L x‖⁻¹ • x‖ ≤ 1 := by
            refine (hL_ball _).mpr ?_
            rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hLx_pos.le),
              inv_mul_cancel₀ hLx_pos.ne']
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hLx_pos.le),
            inv_mul_le_iff₀ hLx_pos, mul_one] at h1
          exact h1
    let U : X ≃ₗᵢ[ℝ] Y_hex := { L with norm_map' := hL_norm }
    rw [U.projectionConstant_eq_of_finiteDimensional, hlam_hex]

/-- Existence of an `n`-dimensional subspace of `lp (fun _ : ℕ ↦ 𝕜) ∞` attaining
`maxProjectionConstant 𝕜 n` whenever `2 ≤ n` and `ExistsMaximalETF 𝕜 n`. -/
theorem exists_maxProjectionConstant_subspace {𝕜 : Type u} [RCLike 𝕜] {n : ℕ} (hn : 2 ≤ n)
    (hex : ExistsMaximalETF 𝕜 n) :
    ∃ Y : Submodule 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞),
      FiniteDimensional 𝕜 Y ∧ Module.finrank 𝕜 Y = n ∧
      (NormedSpace.projectionConstant 𝕜 Y).toReal = maxProjectionConstant 𝕜 n := by
  obtain ⟨w, hw⟩ := existsMaximalETF_iff.mp hex
  obtain ⟨Y, _, hfd, hdim, _, _, hlam⟩ :=
    exists_subspace_lp_top_of_sandwich_gen hn hw w Set.Subset.rfl
      (hw.convexHull_balancedHull_subset_scaled_balancedZonotope hn)
  exact ⟨Y, hfd, hdim, hlam⟩

/-- **Corollary 5.2 (`\label{coruniq}`, pairwise isometry formulation)**: assuming `2 ≤ n` and
`ExistsMaximalETF 𝕜 n`, any two `n`-dimensional `𝕜`-normed spaces attaining
`maxProjectionConstant 𝕜 n` are `𝕜`-linearly isometric if and only if `n = 2` and
`(RCLike.I : 𝕜) = 0`. -/
theorem all_isometric_maxProjectionConstant_iff {𝕜 : Type u} [RCLike 𝕜] {n : ℕ} (hn : 2 ≤ n)
    (hex : ExistsMaximalETF 𝕜 n) :
    (∀ (X Y : Type u) [NormedAddCommGroup X] [NormedSpace 𝕜 X] [FiniteDimensional 𝕜 X]
        [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [FiniteDimensional 𝕜 Y],
      Module.finrank 𝕜 X = n → Module.finrank 𝕜 Y = n →
      (NormedSpace.projectionConstant 𝕜 X).toReal = maxProjectionConstant 𝕜 n →
      (NormedSpace.projectionConstant 𝕜 Y).toReal = maxProjectionConstant 𝕜 n →
      Nonempty (X ≃ₗᵢ[𝕜] Y)) ↔
      n = 2 ∧ (RCLike.I : 𝕜) = 0 := by
  constructor
  · intro hall
    by_contra hnot
    obtain ⟨X_seq, hspec, hnoniso⟩ :=
      exists_seq_pairwise_nonisometric_maxProjectionConstant hn hex hnot
    have _ : FiniteDimensional 𝕜 (X_seq 0) := (hspec 0).1
    have _ : FiniteDimensional 𝕜 (X_seq 1) := (hspec 1).1
    obtain ⟨U⟩ := hall (X_seq 0) (X_seq 1) (hspec 0).2.1 (hspec 1).2.1
      (hspec 0).2.2 (hspec 1).2.2
    exact (hnoniso (by decide : (0 : ℕ) ≠ 1)).false U
  · rintro ⟨rfl, hI⟩ X Y _ _ _ _ _ _ hdimX hdimY hlamX hlamY
    exact nonempty_linearIsometryEquiv_of_two_of_I_eq_zero hI hex X Y hdimX hdimY hlamX hlamY

/-- **Corollary 5.2 (`\label{coruniq}`, existence-and-uniqueness up to isometry formulation)**:
assuming `2 ≤ n` and `ExistsMaximalETF 𝕜 n`, there exists an `n`-dimensional `𝕜`-normed space `X₀`
attaining `maxProjectionConstant 𝕜 n` to which every `n`-dimensional `𝕜`-normed space attaining
`maxProjectionConstant 𝕜 n` is `𝕜`-linearly isometric if and only if `n = 2` and
`(RCLike.I : 𝕜) = 0`. -/
theorem exists_unique_isometry_maxProjectionConstant_iff {𝕜 : Type u} [RCLike 𝕜] {n : ℕ}
    (hn : 2 ≤ n) (hex : ExistsMaximalETF 𝕜 n) :
    (∃ (X₀ : Type u) (_ : NormedAddCommGroup X₀) (_ : NormedSpace 𝕜 X₀)
        (_ : FiniteDimensional 𝕜 X₀),
      Module.finrank 𝕜 X₀ = n ∧
      (NormedSpace.projectionConstant 𝕜 X₀).toReal = maxProjectionConstant 𝕜 n ∧
      ∀ (Y : Type u) [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [FiniteDimensional 𝕜 Y],
        Module.finrank 𝕜 Y = n →
        (NormedSpace.projectionConstant 𝕜 Y).toReal = maxProjectionConstant 𝕜 n →
        Nonempty (Y ≃ₗᵢ[𝕜] X₀)) ↔
      n = 2 ∧ (RCLike.I : 𝕜) = 0 := by
  rw [← all_isometric_maxProjectionConstant_iff hn hex]
  constructor
  · rintro ⟨X₀, _, _, _, _, _, huniq⟩ X Y _ _ _ _ _ _ hdimX hdimY hlamX hlamY
    obtain ⟨UX⟩ := huniq X hdimX hlamX
    obtain ⟨UY⟩ := huniq Y hdimY hlamY
    exact ⟨UX.trans UY.symm⟩
  · intro hall
    obtain ⟨Y₀, hfd₀, hdim₀, hlam₀⟩ := exists_maxProjectionConstant_subspace hn hex
    refine ⟨Y₀, inferInstance, inferInstance, hfd₀, hdim₀, hlam₀,
      fun Y _ _ _ hdimY hlamY ↦ ?_⟩
    let _ : FiniteDimensional 𝕜 Y₀ := hfd₀
    exact hall Y Y₀ hdimY hdim₀ hlamY hlam₀

end PlanarHexagonUniqueness

end Papers.arxiv_2505_24526
