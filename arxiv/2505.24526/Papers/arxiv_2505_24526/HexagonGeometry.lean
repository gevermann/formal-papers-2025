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

public import Papers.arxiv_2505_24526.DualBallSandwich

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Regular Hexagon Geometry and Dual-Ball Isometry Helpers (Corollary 5.2)

This module collects the geometric helpers used in the planar uniqueness half of Corollary 5.2
from Tomasz Kobos, *Spaces with the maximal projection constant revisited*
(`arXiv:2505.24526v2`), under standard Lean axioms:

1. Characterization of linear isometries between finite-dimensional `𝕜`-normed spaces via linear
   equivalences mapping their Euclidean dual unit balls onto each other
   (`nonempty_linearIsometryEquiv_iff_exists_linearEquiv_euclideanDualBall`).
2. Realization of finitely generated dual-ball sandwich norms inside `lp (fun _ : ℕ ↦ 𝕜) ∞`
   (`exists_subspace_lp_top_of_sandwich_gen`).
3. Canonical regular hexagon vertices (`regularHexagonVertices`), exact duality with the planar
   equilateral ETF (`convexHull_regularHexagonVertices_eq`), and linear equivalence of all planar
   real maximal ETF absolutely convex hulls
   (`exists_linearEquiv_absconv_maximalETF_two_of_I_eq_zero`).

## Main declarations

- `Papers.arxiv_2505_24526.nonempty_linearIsometryEquiv_iff_exists_linearEquiv_euclideanDualBall`
- `Papers.arxiv_2505_24526.regularHexagonVertices`
- `Papers.arxiv_2505_24526.regularHexagonVertices_norm_eq`
- `Papers.arxiv_2505_24526.convexHull_regularHexagonVertices_eq`

## Source correspondence

Supporting geometry for Corollary 5.2 (`\label{coruniq}`, lines 1181–1188) of
`MaxProjConstRevised.tex` (`arXiv:2505.24526v2`).

## Formalization notes

None in this module (see `Papers/arxiv_2505_24526/README.md`, `## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2505_24526

open scoped InnerProductSpace ComplexConjugate ENNReal NNReal Pointwise

universe u

/-! ### 1. Duality of Linear Isometries and Subspace Realization in `lp ∞` -/

section DualityAndRealization

private noncomputable def adjointLinearEquiv {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (A : EuclideanSpace 𝕜 (Fin n) ≃ₗ[𝕜] EuclideanSpace 𝕜 (Fin n)) :
    EuclideanSpace 𝕜 (Fin n) ≃ₗ[𝕜] EuclideanSpace 𝕜 (Fin n) where
  toFun := A.toLinearMap.adjoint
  map_add' := map_add _
  map_smul' := map_smul _
  invFun := A.symm.toLinearMap.adjoint
  left_inv u := ext_inner_right 𝕜 fun z ↦ by simp [LinearMap.adjoint_inner_left]
  right_inv u := ext_inner_right 𝕜 fun z ↦ by simp [LinearMap.adjoint_inner_left]

private lemma norm_eq_sSup_euclideanDualBall {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} {X : Type*}
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (e : X ≃ₗ[𝕜] EuclideanSpace 𝕜 (Fin n)) (x : X) :
    ‖x‖ = sSup ((fun v ↦ ‖⟪v, e x⟫_𝕜‖) '' euclideanDualBall 𝕜 e) := by
  have hbdd : BddAbove ((fun v ↦ ‖⟪v, e x⟫_𝕜‖) '' euclideanDualBall 𝕜 e) := by
    refine ⟨‖x‖, ?_⟩
    rintro _ ⟨v, hv, rfl⟩
    exact mem_euclideanDualBall_iff.mp hv x
  have hne : ((fun v ↦ ‖⟪v, e x⟫_𝕜‖) '' euclideanDualBall 𝕜 e).Nonempty :=
    ⟨‖⟪(0 : EuclideanSpace 𝕜 (Fin n)), e x⟫_𝕜‖, 0, by simp [mem_euclideanDualBall_iff], rfl⟩
  refine le_antisymm ?_
    (csSup_le hne fun _ ⟨v, hv, hveq⟩ ↦ hveq ▸ mem_euclideanDualBall_iff.mp hv x)
  by_cases hx : x = 0
  · subst hx
    exact (norm_zero.trans_le (norm_nonneg _)).trans
      (le_csSup hbdd ⟨0, by simp [mem_euclideanDualBall_iff], rfl⟩)
  · obtain ⟨φ, hφ_norm, hφ_val⟩ := exists_dual_vector 𝕜 x (norm_ne_zero_iff.mpr hx)
    let u₀ : EuclideanSpace 𝕜 (Fin n) :=
      WithLp.toLp 2 fun r : Fin n ↦ conj (φ (e.symm (PiLp.single 2 r 1)))
    have hu₀_inner (y : X) : ⟪u₀, e y⟫_𝕜 = φ y := by
      have hy : y = ∑ r : Fin n, (e y) r • e.symm (PiLp.single 2 r 1) := by
        apply e.injective; rw [map_sum]; ext s
        simp [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, Pi.single_apply]
      conv_rhs => rw [hy, map_sum]
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp [u₀, RCLike.inner_apply]
    have hu₀_mem : u₀ ∈ euclideanDualBall 𝕜 e := mem_euclideanDualBall_iff.mpr fun y ↦ by
      rw [hu₀_inner y]; exact (φ.le_opNorm y).trans (by rw [hφ_norm, one_mul])
    have hu₀_val : ‖⟪u₀, e x⟫_𝕜‖ = ‖x‖ := by
      rw [hu₀_inner x, hφ_val, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg x)]
    exact hu₀_val ▸ le_csSup hbdd ⟨u₀, hu₀_mem, rfl⟩

/-- Two finite-dimensional `𝕜`-normed spaces `X₁` (`e₁ : X₁ ≃ₗ[𝕜] EuclideanSpace 𝕜 (Fin n)`) and
`X₂` (`e₂ : X₂ ≃ₗ[𝕜] EuclideanSpace 𝕜 (Fin n)`) are `𝕜`-linearly isometric if and only if there
exists a `𝕜`-linear bijection `B` mapping `euclideanDualBall 𝕜 e₂` onto `euclideanDualBall 𝕜 e₁`. -/
theorem nonempty_linearIsometryEquiv_iff_exists_linearEquiv_euclideanDualBall
    {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} {X₁ X₂ : Type*}
    [NormedAddCommGroup X₁] [NormedSpace 𝕜 X₁]
    [NormedAddCommGroup X₂] [NormedSpace 𝕜 X₂]
    (e₁ : X₁ ≃ₗ[𝕜] EuclideanSpace 𝕜 (Fin n)) (e₂ : X₂ ≃ₗ[𝕜] EuclideanSpace 𝕜 (Fin n)) :
    Nonempty (X₁ ≃ₗᵢ[𝕜] X₂) ↔
      ∃ B : EuclideanSpace 𝕜 (Fin n) ≃ₗ[𝕜] EuclideanSpace 𝕜 (Fin n),
        B '' euclideanDualBall 𝕜 e₂ = euclideanDualBall 𝕜 e₁ := by
  constructor
  · rintro ⟨U⟩
    let A : EuclideanSpace 𝕜 (Fin n) ≃ₗ[𝕜] EuclideanSpace 𝕜 (Fin n) :=
      e₁.symm.trans (U.toLinearEquiv.trans e₂)
    refine ⟨adjointLinearEquiv A, ?_⟩
    ext v
    simp only [Set.mem_image, mem_euclideanDualBall_iff]
    constructor
    · rintro ⟨u, hu, rfl⟩ x
      have hinner : ⟪adjointLinearEquiv A u, e₁ x⟫_𝕜 = ⟪u, e₂ (U x)⟫_𝕜 := by
        change ⟪A.toLinearMap.adjoint u, e₁ x⟫_𝕜 = _
        rw [LinearMap.adjoint_inner_left]
        simp [A]
      rw [hinner, ← U.norm_map x]
      exact hu (U x)
    · intro hv
      refine ⟨(adjointLinearEquiv A).symm v, fun y ↦ ?_, (adjointLinearEquiv A).apply_symm_apply v⟩
      have hinner : ⟪(adjointLinearEquiv A).symm v, e₂ y⟫_𝕜 = ⟪v, e₁ (U.symm y)⟫_𝕜 := by
        change ⟪A.symm.toLinearMap.adjoint v, e₂ y⟫_𝕜 = _
        rw [LinearMap.adjoint_inner_left]
        simp [A]
      rw [hinner, ← U.symm.norm_map y]
      exact hv (U.symm y)
  · rintro ⟨B, hB⟩
    let A : EuclideanSpace 𝕜 (Fin n) ≃ₗ[𝕜] EuclideanSpace 𝕜 (Fin n) := adjointLinearEquiv B
    let L : X₁ ≃ₗ[𝕜] X₂ := e₁.trans (A.trans e₂.symm)
    refine ⟨{ L with norm_map' := fun x ↦ ?_ }⟩
    change ‖L x‖ = ‖x‖
    rw [norm_eq_sSup_euclideanDualBall e₂ (L x), norm_eq_sSup_euclideanDualBall e₁ x]
    congr 1
    have he₂ : e₂ (L x) = A (e₁ x) := by simp [L]
    rw [he₂, ← hB, Set.image_image]
    ext r
    simp only [Set.mem_image]
    refine exists_congr fun u ↦ and_congr_right fun _ ↦ ?_
    have hinner : ⟪u, A (e₁ x)⟫_𝕜 = ⟪B u, e₁ x⟫_𝕜 := by
      change ⟪u, B.toLinearMap.adjoint (e₁ x)⟫_𝕜 = _
      rw [LinearMap.adjoint_inner_right]; rfl
    rw [hinner]

/-- Canonical realization inside `lp (fun _ : ℕ ↦ 𝕜) ∞` of the norm induced by a finite generator
family `v : Fin M → EuclideanSpace 𝕜 (Fin n)` sandwiched between `absconv(w)` and the rescaled
balanced zonotope of a maximal ETF `w`. -/
lemma exists_subspace_lp_top_of_sandwich_gen {𝕜 : Type u} [RCLike 𝕜] {n M : ℕ}
    (hn : 2 ≤ n) {w : Fin (Matrix.gerzonBound 𝕜 n) → EuclideanSpace 𝕜 (Fin n)}
    (hw : IsMaximalETF 𝕜 w) (v : Fin M → EuclideanSpace 𝕜 (Fin n))
    (hlow : convexHull ℝ (balancedHull 𝕜 (Set.range w)) ⊆
      convexHull ℝ (balancedHull 𝕜 (Set.range v)))
    (hhigh : convexHull ℝ (balancedHull 𝕜 (Set.range v)) ⊆
      ((n : ℝ) / ((Matrix.gerzonBound 𝕜 n : ℝ) * konigTomczakBound 𝕜 n)) •
        balancedZonotope 𝕜 w) :
    ∃ (Y : Submodule 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞)) (e : Y ≃ₗ[𝕜] EuclideanSpace 𝕜 (Fin n)),
      FiniteDimensional 𝕜 Y ∧
      Module.finrank 𝕜 Y = n ∧
      (∀ y : Y, ‖y‖ = ⨆ i : Fin M, ‖⟪v i, e y⟫_𝕜‖) ∧
      euclideanDualBall 𝕜 e = convexHull ℝ (balancedHull 𝕜 (Set.range v)) ∧
      (NormedSpace.projectionConstant 𝕜 Y).toReal = maxProjectionConstant 𝕜 n := by
  have hd_gt : 1 < Matrix.gerzonBound 𝕜 n := Matrix.one_lt_gerzonBound 𝕜 (by omega)
  have hM_pos : 0 < M := by
    by_contra hM0
    have hM_eq : M = 0 := by omega
    subst hM_eq
    have hemp : Set.range v = ∅ := Set.range_eq_empty v
    have hbal : balancedHull 𝕜 (∅ : Set (EuclideanSpace 𝕜 (Fin n))) = ∅ := by
      rw [balancedHull_eq_iUnion]; simp
    have hw0_mem : w ⟨0, by omega⟩ ∈ convexHull ℝ (balancedHull 𝕜 (Set.range v)) :=
      hlow (subset_convexHull ℝ _ (subset_balancedHull 𝕜 ⟨⟨0, by omega⟩, rfl⟩))
    simp [hemp, hbal] at hw0_mem
  have _ : Nonempty (Fin M) := ⟨⟨0, hM_pos⟩⟩
  have hmem_lp (z : EuclideanSpace 𝕜 (Fin n)) :
      Memℓp (fun k : ℕ ↦ if hk : k < M then ⟪v ⟨k, hk⟩, z⟫_𝕜 else 0) ∞ := by
    rw [memℓp_infty_iff]
    let B : ℝ := Finset.univ.sup' Finset.univ_nonempty fun i : Fin M ↦ ‖⟪v i, z⟫_𝕜‖
    have hB0 : 0 ≤ B := (norm_nonneg ⟪v ⟨0, hM_pos⟩, z⟫_𝕜).trans
      (Finset.le_sup' (f := fun i : Fin M ↦ ‖⟪v i, z⟫_𝕜‖) (Finset.mem_univ _))
    refine ⟨B, ?_⟩
    rintro _ ⟨k, rfl⟩
    dsimp only
    split_ifs with hk
    · exact Finset.le_sup' (f := fun i : Fin M ↦ ‖⟪v i, z⟫_𝕜‖) (Finset.mem_univ ⟨k, hk⟩)
    · simpa using hB0
  let J : EuclideanSpace 𝕜 (Fin n) →ₗ[𝕜] lp (fun _ : ℕ ↦ 𝕜) ∞ :=
    { toFun := fun z ↦ ⟨fun k ↦ if hk : k < M then ⟪v ⟨k, hk⟩, z⟫_𝕜 else 0, hmem_lp z⟩
      map_add' := fun z₁ z₂ ↦ by
        ext k; simp only [lp.coeFn_add, Pi.add_apply]
        split_ifs with hk <;> simp [inner_add_right]
      map_smul' := fun c z ↦ by
        ext k; simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs with hk <;> simp [inner_smul_right] }
  have hJ_norm (z : EuclideanSpace 𝕜 (Fin n)) :
      ‖J z‖ = ⨆ i : Fin M, ‖⟪v i, z⟫_𝕜‖ := by
    rw [lp.norm_eq_ciSup]
    refine le_antisymm (ciSup_le fun k ↦ ?_) (ciSup_le fun i ↦ ?_)
    · change ‖(if hk : k < M then ⟪v ⟨k, hk⟩, z⟫_𝕜 else 0)‖ ≤ _
      split_ifs with hk
      · exact le_ciSup (Finite.bddAbove_range fun j : Fin M ↦ ‖⟪v j, z⟫_𝕜‖) ⟨k, hk⟩
      · rw [norm_zero]; exact Real.iSup_nonneg fun _ ↦ norm_nonneg _
    · have hik : ‖(J z : ℕ → 𝕜) i.1‖ = ‖⟪v i, z⟫_𝕜‖ := by
        change ‖(if hk : i.1 < M then ⟪v ⟨i.1, hk⟩, z⟫_𝕜 else 0)‖ = _
        simp [i.2]
      rw [← hik]
      refine le_ciSup (f := fun k : ℕ ↦ ‖(J z : ℕ → 𝕜) k‖) ?_ i.1
      obtain ⟨C, hC⟩ := memℓp_infty_iff.mp (J z).2
      exact ⟨C, by rintro _ ⟨m, rfl⟩; exact hC ⟨m, rfl⟩⟩
  have hJ_inj : Function.Injective J := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro z hz
    have hv0 : ∀ i : Fin M, ⟪v i, z⟫_𝕜 = 0 := fun i ↦ by
      have hk := congrArg (fun u : lp (fun _ : ℕ ↦ 𝕜) ∞ ↦ (u : ℕ → 𝕜) i.1)
        (LinearMap.mem_ker.mp hz)
      simpa [J, i.2] using hk
    have hw0 : ∀ j : Fin (Matrix.gerzonBound 𝕜 n), ⟪w j, z⟫_𝕜 = 0 := fun j ↦ by
      have hwj_mem : w j ∈ convexHull ℝ (balancedHull 𝕜 (Set.range v)) :=
        hlow (subset_convexHull ℝ _ (subset_balancedHull 𝕜 ⟨j, rfl⟩))
      obtain ⟨α, _, hα_eq⟩ := mem_convexHull_balancedHull_fintype_iff.mp hwj_mem
      rw [← hα_eq, sum_inner]
      exact Finset.sum_eq_zero fun i _ ↦ by rw [inner_smul_left, hv0 i, mul_zero]
    have htf := (hasTightFrameConstant_fintype_iff.mp (hw.hasTightFrameConstant (by omega))) z
    rw [← htf]
    exact Finset.sum_eq_zero fun j _ ↦ by rw [hw0 j, zero_smul, smul_zero]
  let Y : Submodule 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞) := LinearMap.range J
  let e : Y ≃ₗ[𝕜] EuclideanSpace 𝕜 (Fin n) := (LinearEquiv.ofInjective J hJ_inj).symm
  have hfd : FiniteDimensional 𝕜 Y := Module.Finite.equiv e.symm
  have hdim : Module.finrank 𝕜 Y = n := e.finrank_eq.trans finrank_euclideanSpace_fin
  have hy_norm : ∀ y : Y, ‖y‖ = ⨆ i : Fin M, ‖⟪v i, e y⟫_𝕜‖ := fun y ↦ by
    have hJe : J (e y) = (y : lp (fun _ : ℕ ↦ 𝕜) ∞) :=
      congrArg Subtype.val ((LinearEquiv.ofInjective J hJ_inj).apply_symm_apply y)
    change ‖(y : lp (fun _ : ℕ ↦ 𝕜) ∞)‖ = _
    rw [← hJe, hJ_norm]
  have hdual_ball : euclideanDualBall 𝕜 e = convexHull ℝ (balancedHull 𝕜 (Set.range v)) :=
    euclideanDualBall_eq_convexHull_balancedHull_of_norm_eq e v hy_norm
  have hlam : (NormedSpace.projectionConstant 𝕜 Y).toReal = maxProjectionConstant 𝕜 n := by
    obtain ⟨w', T, hw', hT_low, hT_high⟩ :=
      (strongDual_sandwich_iff_euclideanDualBall_sandwich (by omega) e).mpr
        ⟨w, LinearMap.id, hw, by simpa [hdual_ball] using hlow, by simpa [hdual_ball] using hhigh⟩
    exact projectionConstant_eq_maxProjectionConstant_of_strongDual_sandwich hn Y hdim hw'
      hT_low hT_high
  exact ⟨Y, e, hfd, hdim, hy_norm, hdual_ball, hlam⟩

end DualityAndRealization

/-! ### 2. Regular Hexagon Geometry and Planar ETF Equivalence -/

section HexagonGeometry

/-- The six vertices of the canonical regular hexagon circumscribed about the unit circle in
`EuclideanSpace ℝ (Fin 2)` (dual to `Matrix.planarEquilateralETF`). -/
noncomputable def regularHexagonVertices : Fin 6 → EuclideanSpace ℝ (Fin 2)
  | ⟨0, _⟩ => WithLp.toLp 2 ![1, 1 / √3]
  | ⟨1, _⟩ => WithLp.toLp 2 ![0, 2 / √3]
  | ⟨2, _⟩ => WithLp.toLp 2 ![-1, 1 / √3]
  | ⟨3, _⟩ => WithLp.toLp 2 ![-1, -1 / √3]
  | ⟨4, _⟩ => WithLp.toLp 2 ![0, -2 / √3]
  | ⟨5, _⟩ => WithLp.toLp 2 ![1, -1 / √3]

theorem regularHexagonVertices_norm_eq (k : Fin 6) :
    ‖regularHexagonVertices k‖ = 2 / √3 := by
  have hs3_pos : (0 : ℝ) < √3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_sq : √3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  have hsq : ‖regularHexagonVertices k‖ ^ 2 = (2 / √3) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
    fin_cases k <;>
      simp only [Fin.isValue, regularHexagonVertices, WithLp.ofLp_toLp, Matrix.cons_val_zero,
        Matrix.cons_val_one, RCLike.inner_apply, conj_trivial] <;>
      field_simp [hs3_pos.ne'] <;>
      nlinarith [hs3_sq]
  exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq

/-- Exact equality between the convex hull of `regularHexagonVertices` and the closed unit ball of
the norm `x ↦ sup_j |⟪Matrix.frameCol Matrix.planarEquilateralETF j, x⟫_ℝ|` in `ℝ²`. -/
theorem convexHull_regularHexagonVertices_eq :
    convexHull ℝ (Set.range regularHexagonVertices) =
      {x : EuclideanSpace ℝ (Fin 2) |
        ∀ j : Fin 3, |⟪Matrix.frameCol Matrix.planarEquilateralETF j, x⟫_ℝ| ≤ 1} := by
  have hs3_pos : (0 : ℝ) < √3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_sq : √3 * √3 = (3 : ℝ) := Real.mul_self_sqrt (by norm_num)
  let H_set : Set (EuclideanSpace ℝ (Fin 2)) :=
    {x : EuclideanSpace ℝ (Fin 2) |
      ∀ j : Fin 3, |⟪Matrix.frameCol Matrix.planarEquilateralETF j, x⟫_ℝ| ≤ 1}
  have hH_conv : Convex ℝ H_set := fun x hx y hy a b ha hb hab j ↦ by
    rw [inner_add_right, inner_smul_right, inner_smul_right]
    calc |a * ⟪Matrix.frameCol Matrix.planarEquilateralETF j, x⟫_ℝ +
          b * ⟪Matrix.frameCol Matrix.planarEquilateralETF j, y⟫_ℝ|
        ≤ |a * ⟪Matrix.frameCol Matrix.planarEquilateralETF j, x⟫_ℝ| +
          |b * ⟪Matrix.frameCol Matrix.planarEquilateralETF j, y⟫_ℝ| := abs_add_le _ _
      _ = a * |⟪Matrix.frameCol Matrix.planarEquilateralETF j, x⟫_ℝ| +
          b * |⟪Matrix.frameCol Matrix.planarEquilateralETF j, y⟫_ℝ| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * 1 + b * 1 := by gcongr <;> [exact hx j; exact hy j]
      _ = 1 := by linarith
  refine Set.Subset.antisymm (convexHull_min ?_ hH_conv) fun x hx ↦ ?_
  · have hinv3 : (√3 : ℝ)⁻¹ = √3 / 3 := by
      rw [inv_eq_one_div, div_eq_iff hs3_pos.ne']; nlinarith [hs3_sq]
    rintro _ ⟨k, rfl⟩ j
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    fin_cases k <;> fin_cases j <;>
      simp only [Fin.isValue, regularHexagonVertices, WithLp.ofLp_toLp, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.frameCol_apply, Matrix.planarEquilateralETF_def,
        Matrix.of_apply, RCLike.inner_apply, conj_trivial, div_eq_mul_inv, hinv3] <;>
      rw [abs_le] <;>
      constructor <;>
      nlinarith [hs3_sq]
  · let C_hex := convexHull ℝ (Set.range regularHexagonVertices)
    have hC_conv : Convex ℝ C_hex := convex_convexHull ℝ _
    have hv_mem : ∀ k : Fin 6, regularHexagonVertices k ∈ C_hex :=
      fun k ↦ subset_convexHull ℝ _ ⟨k, rfl⟩
    have h0_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ C_hex := by
      have hmid := hC_conv (hv_mem 0) (hv_mem 3) (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      have heq0 : (1 / 2 : ℝ) • regularHexagonVertices 0 +
          (1 / 2 : ℝ) • regularHexagonVertices 3 = 0 := by
        ext r; fin_cases r <;> simp [regularHexagonVertices]; ring
      rwa [heq0] at hmid
    have htri_mem : ∀ (k₁ k₂ : Fin 6) (c₁ c₂ : ℝ), 0 ≤ c₁ → 0 ≤ c₂ → c₁ + c₂ ≤ 1 →
        c₁ • regularHexagonVertices k₁ + c₂ • regularHexagonVertices k₂ ∈ C_hex :=
      fun k₁ k₂ c₁ c₂ hc₁ hc₂ hsum ↦ by
        let w_t : Fin 3 → ℝ := ![c₁, c₂, 1 - (c₁ + c₂)]
        let p_t : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
          ![regularHexagonVertices k₁, regularHexagonVertices k₂, 0]
        have hw0 : ∀ i ∈ (Finset.univ : Finset (Fin 3)), 0 ≤ w_t i := fun i _ ↦ by
          fin_cases i <;> dsimp [w_t] <;> linarith
        have hw1 : ∑ i : Fin 3, w_t i = 1 := by rw [Fin.sum_univ_three]; dsimp [w_t]; ring
        have hp_m : ∀ i ∈ (Finset.univ : Finset (Fin 3)), p_t i ∈ C_hex := fun i _ ↦ by
          fin_cases i <;> dsimp [p_t]
          · exact hv_mem k₁
          · exact hv_mem k₂
          · exact h0_mem
        simpa [Fin.sum_univ_three, w_t, p_t] using hC_conv.sum_mem hw0 hw1 hp_m
    have hneg_mem : ∀ z ∈ C_hex, -z ∈ C_hex := by
      have hsub : Set.range regularHexagonVertices ⊆ -C_hex := by
        rintro _ ⟨k, rfl⟩
        rw [Set.mem_neg]
        let opp : Fin 6 → Fin 6 := ![3, 4, 5, 0, 1, 2]
        have hopp : -regularHexagonVertices k = regularHexagonVertices (opp k) := by
          ext r; fin_cases k <;> fin_cases r <;>
            simp [opp, regularHexagonVertices, div_eq_mul_inv]
        rw [hopp]; exact hv_mem (opp k)
      intro z hz
      exact Set.mem_neg.mp (convexHull_min hsub hC_conv.neg hz)
    have hupper : ∀ y : EuclideanSpace ℝ (Fin 2), y ∈ H_set → 0 ≤ y 1 → y ∈ C_hex :=
      fun y hy hy1 ↦ by
        let a : ℝ := y 0; let b : ℝ := y 1
        have hj0 : |a| ≤ 1 := by
          have h0 := hy 0; rw [PiLp.inner_apply, Fin.sum_univ_two] at h0
          simpa [a, Matrix.frameCol_apply, Matrix.planarEquilateralETF_def, Matrix.of_apply]
            using h0
        have hj1 : |-a / 2 + √3 / 2 * b| ≤ 1 := by
          have h1 := hy 1; rw [PiLp.inner_apply, Fin.sum_univ_two] at h1
          have heq : y 0 * (-1 / 2) + y 1 * (√3 / 2) = -a / 2 + √3 / 2 * b := by dsimp [a, b]; ring
          simpa [Matrix.frameCol_apply, Matrix.planarEquilateralETF_def, Matrix.of_apply,
            RCLike.inner_apply, heq] using h1
        have hj2 : |-a / 2 - √3 / 2 * b| ≤ 1 := by
          have h2 := hy 2; rw [PiLp.inner_apply, Fin.sum_univ_two] at h2
          have heq : y 0 * (-1 / 2) + y 1 * (-√3 / 2) = -a / 2 - √3 / 2 * b := by dsimp [a, b]; ring
          simpa [Matrix.frameCol_apply, Matrix.planarEquilateralETF_def, Matrix.of_apply,
            RCLike.inner_apply, heq] using h2
        have ha_bounds := abs_le.mp hj0
        have hj1_bounds := abs_le.mp hj1
        have hj2_bounds := abs_le.mp hj2
        rcases le_total (√3 * b) a with hsec0 | hsec_mid
        · convert htri_mem 0 5 ((a + √3 * b) / 2) ((a - √3 * b) / 2)
            (by nlinarith) (by linarith) (by linarith) using 1
          ext r; fin_cases r
          · change a = _; simp [regularHexagonVertices]; ring
          · change b = _; simp [regularHexagonVertices]
            field_simp [hs3_pos.ne']; nlinarith [hs3_sq]
        · rcases le_total 0 a with ha_pos | ha_neg
          · convert htri_mem 0 1 a ((√3 * b - a) / 2) ha_pos (by linarith) (by linarith) using 1
            ext r; fin_cases r
            · change a = _; simp [regularHexagonVertices]
            · change b = _; simp [regularHexagonVertices]
              field_simp [hs3_pos.ne']; nlinarith [hs3_sq]
          · rcases le_total (-a) (√3 * b) with hsec2 | hsec3
            · convert htri_mem 2 1 (-a) ((√3 * b + a) / 2) (by linarith) (by linarith)
                (by linarith) using 1
              ext r; fin_cases r
              · change a = _; simp [regularHexagonVertices]
              · change b = _; simp [regularHexagonVertices]
                field_simp [hs3_pos.ne']; nlinarith [hs3_sq]
            · convert htri_mem 2 3 ((-a + √3 * b) / 2) ((-a - √3 * b) / 2)
                (by nlinarith) (by linarith) (by linarith) using 1
              ext r; fin_cases r
              · change a = _; simp [regularHexagonVertices]; ring
              · change b = _; simp [regularHexagonVertices]
                field_simp [hs3_pos.ne']; nlinarith [hs3_sq]
    rcases le_total 0 (x 1) with hx1 | hx1
    · exact hupper x hx hx1
    · have hneg_H : -x ∈ H_set := fun j ↦ by rw [inner_neg_right, abs_neg]; exact hx j
      simpa using hneg_mem (-x) (hupper (-x) hneg_H (by simp; linarith))

/-- Any two maximal ETFs in `EuclideanSpace 𝕜 (Fin 2)` over a real `RCLike` scalar field
(`(RCLike.I : 𝕜) = 0`) have linearly equivalent absolutely convex hulls. -/
lemma exists_linearEquiv_absconv_maximalETF_two_of_I_eq_zero {𝕜 : Type*} [RCLike 𝕜]
    (hI : (RCLike.I : 𝕜) = 0)
    {w₁ w₂ : Fin (Matrix.gerzonBound 𝕜 2) → EuclideanSpace 𝕜 (Fin 2)}
    (hw₁ : IsMaximalETF 𝕜 w₁) (hw₂ : IsMaximalETF 𝕜 w₂) :
    ∃ M : EuclideanSpace 𝕜 (Fin 2) ≃ₗ[𝕜] EuclideanSpace 𝕜 (Fin 2),
      M '' convexHull ℝ (balancedHull 𝕜 (Set.range w₁)) =
        convexHull ℝ (balancedHull 𝕜 (Set.range w₂)) := by
  have hd : Matrix.gerzonBound 𝕜 2 = 3 := Matrix.gerzonBound_of_I_eq_zero hI 2
  have hsqrt4 : √(((2 : ℕ) : ℝ) + 2) = 2 := by
    norm_num; rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by positivity)]
  have hC : ((2 : ℕ) : ℝ) / ((Matrix.gerzonBound 𝕜 2 : ℝ) * konigTomczakBound 𝕜 2) = 1 / 2 := by
    rw [hd, konigTomczakBound_of_I_eq_zero hI, hsqrt4]; norm_num
  let e : Fin 3 ≃ Fin (Matrix.gerzonBound 𝕜 2) := (finCongr hd).symm
  have halign : ∀ {w : Fin (Matrix.gerzonBound 𝕜 2) → EuclideanSpace 𝕜 (Fin 2)},
      IsMaximalETF 𝕜 w →
      ∃ (w' : Fin 3 → EuclideanSpace 𝕜 (Fin 2)) (b : Module.Basis (Fin 2) 𝕜
          (EuclideanSpace 𝕜 (Fin 2))),
        b 0 = w' 0 ∧ b 1 = w' 1 ∧ w' 2 = -(w' 0 + w' 1) ∧
        convexHull ℝ (balancedHull 𝕜 (Set.range w)) =
          convexHull ℝ (balancedHull 𝕜 (Set.range w')) := fun {w} hw ↦ by
    let η : Fin 3 → 𝕜 := fun k ↦ if k = 0 then 1 else -scalarSign ⟪w (e 0), w (e k)⟫_𝕜
    have hη_norm : ∀ k : Fin 3, ‖η k‖ = 1 := fun k ↦ by
      by_cases hk : k = 0 <;> simp [η, hk]
    have hη_ne : ∀ k : Fin 3, η k ≠ 0 :=
      fun k ↦ norm_ne_zero_iff.mp (by rw [hη_norm k]; exact one_ne_zero)
    let w' : Fin 3 → EuclideanSpace 𝕜 (Fin 2) := fun k ↦ η k • w (e k)
    have hw'_sum : w' 0 + w' 1 + w' 2 = 0 := by
      have hsign := hw.eq_smul_sum_scalarSign (by decide) (e 0)
      rw [hC, ← e.sum_comp (fun i ↦ scalarSign ⟪w (e 0), w i⟫_𝕜 • w i), Fin.sum_univ_three]
        at hsign
      have h0 : scalarSign ⟪w (e 0), w (e 0)⟫_𝕜 • w (e 0) = w' 0 := by
        have hself : ⟪w (e 0), w (e 0)⟫_𝕜 = 1 := by
          rw [inner_self_eq_norm_sq_to_K, hw.norm_eq_one (e 0), RCLike.ofReal_one, one_pow]
        rw [hself, scalarSign_one, one_smul]; simp [w', η]
      have hk : ∀ k : Fin 3, k ≠ 0 → scalarSign ⟪w (e 0), w (e k)⟫_𝕜 • w (e k) = -w' k :=
        fun k hne ↦ by simp [w', η, hne]
      have hcoe : ((1 / 2 : ℝ) : 𝕜) = (1 / 2 : 𝕜) := by push_cast; rfl
      rw [h0, hk 1 (by decide), hk 2 (by decide), show w (e 0) = w' 0 by simp [w', η], hcoe]
        at hsign
      have h2 := congrArg ((2 : 𝕜) • ·) hsign
      rw [two_smul 𝕜 (w' 0), smul_smul (2 : 𝕜) (1 / 2 : 𝕜),
        show (2 : 𝕜) * (1 / 2 : 𝕜) = 1 by norm_num, one_smul] at h2
      exact (by abel : w' 0 + w' 1 + w' 2 = (w' 0 + w' 0) - (w' 0 + -w' 1 + -w' 2)).trans
        (sub_eq_zero.mpr h2)
    have hw'2 : w' 2 = -(w' 0 + w' 1) := eq_neg_of_add_eq_zero_right hw'_sum
    have hli : LinearIndependent 𝕜 ![w' 0, w' 1] := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      rw [Fin.sum_univ_two] at hc
      dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hc
      have hnorm_eq : ‖c 0‖ = ‖c 1‖ := by
        have h1 : c 0 • w' 0 = -(c 1 • w' 1) := eq_neg_of_add_eq_zero_left hc
        have hn1 := congrArg norm h1
        simpa [w', norm_smul, hη_norm 0, hη_norm 1, hw.norm_eq_one (e 0),
          hw.norm_eq_one (e 1)] using hn1
      by_cases hc0 : c 0 = 0
      · intro i; fin_cases i <;> dsimp
        · exact hc0
        · exact norm_eq_zero.mp (by rw [← hnorm_eq, hc0, norm_zero])
      · exfalso
        have hc1_ne : c 1 ≠ 0 := norm_ne_zero_iff.mp (hnorm_eq ▸ norm_ne_zero_iff.mpr hc0)
        have hw'1_eq : w' 1 = (-(c 1)⁻¹ * c 0) • w' 0 := by
          have h1 : c 1 • w' 1 = -(c 0 • w' 0) := eq_neg_of_add_eq_zero_right hc
          calc w' 1 = (c 1)⁻¹ • (c 1 • w' 1) := (inv_smul_smul₀ hc1_ne _).symm
            _ = (c 1)⁻¹ • (-(c 0 • w' 0)) := by rw [h1]
            _ = (-(c 1)⁻¹ * c 0) • w' 0 := by rw [smul_neg, smul_smul, neg_mul, neg_smul]
        have hip_norm : ‖⟪w' 1, w' 0⟫_𝕜‖ = 1 := by
          rw [hw'1_eq, inner_smul_left, norm_mul, RCLike.norm_conj, norm_mul, norm_neg, norm_inv,
            ← hnorm_eq, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hc0), one_mul,
            inner_self_eq_norm_sq_to_K, norm_smul, hη_norm 0, one_mul, hw.norm_eq_one (e 0),
            RCLike.ofReal_one, one_pow, norm_one]
        have hip_coh : ‖⟪w' 1, w' 0⟫_𝕜‖ = Matrix.welchMaxCoherence 𝕜 2 := by
          dsimp [w']
          rw [inner_smul_left, inner_smul_right, norm_mul, norm_mul, RCLike.norm_conj, hη_norm 1,
            hη_norm 0, one_mul, one_mul]
          exact hw.norm_inner_of_ne (e.injective.ne (by decide))
        linarith [Matrix.welchMaxCoherence_lt_one 𝕜 (d := 2) (by decide)]
    let b : Module.Basis (Fin 2) 𝕜 (EuclideanSpace 𝕜 (Fin 2)) :=
      basisOfLinearIndependentOfCardEqFinrank hli (by simp)
    have hb0 : b 0 = w' 0 := by simp [b]
    have hb1 : b 1 = w' 1 := by simp [b]
    have hbal_eq : balancedHull 𝕜 (Set.range w) = balancedHull 𝕜 (Set.range w') := by
      ext z
      rw [balancedHull_eq_iUnion, balancedHull_eq_iUnion]
      simp only [Set.mem_iUnion, Set.mem_smul_set, Set.mem_range]
      constructor
      · rintro ⟨a, ha, _, ⟨j, rfl⟩, rfl⟩
        refine ⟨a * (η (e.symm j))⁻¹, ?_, w' (e.symm j), ⟨e.symm j, rfl⟩, ?_⟩
        · rw [norm_mul, norm_inv, hη_norm, inv_one, mul_one]; exact ha
        · dsimp [w']
          rw [e.apply_symm_apply, smul_smul, mul_assoc, inv_mul_cancel₀ (hη_ne _), mul_one]
      · rintro ⟨a, ha, _, ⟨k, rfl⟩, rfl⟩
        refine ⟨a * η k, ?_, w (e k), ⟨e k, rfl⟩, ?_⟩
        · rw [norm_mul, hη_norm, mul_one]; exact ha
        · dsimp [w']; rw [smul_smul]
    exact ⟨w', b, hb0, hb1, hw'2, congrArg (convexHull ℝ) hbal_eq⟩
  obtain ⟨w₁', b₁, hb₁0, hb₁1, hw₁'2, hconv₁⟩ := halign hw₁
  obtain ⟨w₂', b₂, hb₂0, hb₂1, hw₂'2, hconv₂⟩ := halign hw₂
  let M : EuclideanSpace 𝕜 (Fin 2) ≃ₗ[𝕜] EuclideanSpace 𝕜 (Fin 2) := b₁.equiv b₂ (Equiv.refl _)
  have hM_comp : M ∘ w₁' = w₂' := by
    ext k r
    fin_cases k
    · change (M (w₁' 0)) r = (w₂' 0) r
      rw [← hb₁0, b₁.equiv_apply, Equiv.refl_apply, hb₂0]
    · change (M (w₁' 1)) r = (w₂' 1) r
      rw [← hb₁1, b₁.equiv_apply, Equiv.refl_apply, hb₂1]
    · change (M (w₁' 2)) r = (w₂' 2) r
      rw [hw₁'2, hw₂'2, map_neg, map_add, ← hb₁0, ← hb₁1, b₁.equiv_apply, b₁.equiv_apply,
        Equiv.refl_apply, Equiv.refl_apply, hb₂0, hb₂1]
  refine ⟨M, ?_⟩
  rw [hconv₁, hconv₂, ← hM_comp]
  ext z
  simp only [Set.mem_image, mem_convexHull_balancedHull_fintype_iff, Function.comp_apply]
  constructor
  · rintro ⟨_, ⟨α, hα, rfl⟩, rfl⟩
    exact ⟨α, hα, by simp [map_sum]⟩
  · rintro ⟨α, hα, rfl⟩
    exact ⟨∑ k : Fin 3, α k • w₁' k, ⟨α, hα, rfl⟩, by simp [map_sum]⟩

end HexagonGeometry

end Papers.arxiv_2505_24526
