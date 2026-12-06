module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bikram Adhikary, Md Abu Talhamainuddin
   Ansary, Savin Treanta, "Global Descent Method for Non-convex Multi-objective Optimization
   Problems", arXiv:2507.22390 (v1), https://arxiv.org/abs/2507.22390v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_22390.Preliminaries
public import Papers.arxiv_2507_22390.ShapingKernel

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith

/-!
# Multi-Objective Global Descent Family and Satisfaction of Conditions `(C1)`–`(C3)`

This module formalizes the two-parameter multi-objective global descent function family and the
main analytical descent, stationarity-elimination, superior-basin escape, and parameter-synthesis
theorems of *Global Descent Method for Non-convex Multi-objective Optimization Problems*
(`arXiv:2507.22390v1`), under standard Lean axioms.

Given a shaping function `V : ℝ → ℝ` with auxiliary product `auxA V y = y * V y`, a penalty
parameter `ϑ : ℝ`, an objective vector `θ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ`, and an anchor
solution `zDag : EuclideanSpace ℝ (Fin n)`, the two-parameter multi-objective global descent
family is defined coordinatewise by
`mogdf V ϑ θ zDag z j = auxA V (θ z j - θ zDag j) - ϑ * ‖z - zDag‖`.

## Main declarations

- Two-parameter MOGDF family, continuity, and exact Euclidean gradient calculus:
  `mogdf`, `mogdf_def`, `mogdf_apply`, `mogdf_self`, `neg_mogdf_self`, `continuousOn_mogdf`,
  `hasGradientAt_mogdf_of_ne`, `gradient_mogdf_of_ne`, `inner_gradient_mogdf_of_ne`.
- Satisfaction of Condition `(C1)`:
  `exists_mogdf_lt_zero_of_exists_le`, `exists_neg_mogdf_gt_of_mem_basinHat`,
  `isStrictLocallyWeaklyEfficient_neg_mogdf`, `isLocallyWeaklyEfficient_neg_mogdf`,
  `exists_mogdf_lt_zero_of_isWeaklyEfficient`, `isStrictWeaklyEfficient_neg_mogdf`.
- Objective comparison and directional gradient partitions:
  `idxEq`, `idxGt`, `idxLt`, `dirZero`, `dirPos`, `dirNeg`, `mem_idxEq_or_idxGt_or_idxLt`,
  `mem_dirZero_or_dirPos_or_dirNeg`, `card_dirNeg_lt_of_isFritzJohnCritical`.
- Satisfaction of Condition `(C2)` and stationarity elimination on `basinHat`:
  `isDescentDirection_mogdf_of_dirPos_bounds`, `isDescentDirection_mogdf_of_bounds`,
  `isDescentDirection_mogdf_on_basinHat`, `isDescentDirection_mogdf_on_basinHat_of_dirPos`,
  `isDescentDirection_mogdf_radial`, `not_isFritzJohnCritical_mogdf_of_forall_eq`,
  `not_isFritzJohnCritical_mogdf_on_basinHat`, `exists_vartheta_no_stationary_on_basinHat`.
- Satisfaction of Condition `(C3)` and joint parameter synthesis:
  `exists_localWeaklyEfficient_mogdf_near_better`,
  `exists_params_isMOGDFStrict_expShaping_of_comonotone`,
  `exists_tau_params_isMOGDFStrict_expShaping_of_comonotone`.

## Source correspondence

Anchored to `MOGDM.tex` (`arXiv:2507.22390v1`):

- Two-parameter global descent family (Eq. (8), line 316): `mogdf`, `mogdf_apply`,
  `mogdf_self`, `neg_mogdf_self`, `continuousOn_mogdf`, `hasGradientAt_mogdf_of_ne`,
  `gradient_mogdf_of_ne`, `inner_gradient_mogdf_of_ne`.
- Satisfaction of Condition `(C1)` (Theorems 3.1–3.2, lines 357–392):
  `exists_mogdf_lt_zero_of_exists_le`, `exists_neg_mogdf_gt_of_mem_basinHat`,
  `isStrictLocallyWeaklyEfficient_neg_mogdf`, `isLocallyWeaklyEfficient_neg_mogdf`,
  `exists_mogdf_lt_zero_of_isWeaklyEfficient`, `isStrictWeaklyEfficient_neg_mogdf`.
- Satisfaction of Condition `(C2)` (Theorems 3.3–3.5,
  lines 396–963): `idxEq`, `idxGt`, `idxLt`, `dirZero`, `dirPos`, `dirNeg`,
  `card_dirNeg_lt_of_isFritzJohnCritical`, `isDescentDirection_mogdf_of_dirPos_bounds`,
  `isDescentDirection_mogdf_of_bounds`, `isDescentDirection_mogdf_on_basinHat`,
  `isDescentDirection_mogdf_on_basinHat_of_dirPos`, `isDescentDirection_mogdf_radial`,
  `not_isFritzJohnCritical_mogdf_of_forall_eq`, `not_isFritzJohnCritical_mogdf_on_basinHat`
  (making explicit the uniform quantification over `z ∈ basinHat Ω θ zDag` and `s = z - zDag`
  supplied in line 962 of the proof of Theorem 3.5), and
  `exists_vartheta_no_stationary_on_basinHat` (existence of a finite uniform threshold `ϑ₀ > 0` on
  compact `Ω`).
- Satisfaction of Condition `(C3)` (Theorem 3.6, lines 967–1050) and joint synthesis:
  `exists_localWeaklyEfficient_mogdf_near_better`,
  `exists_params_isMOGDFStrict_expShaping_of_comonotone`,
  `exists_tau_params_isMOGDFStrict_expShaping_of_comonotone`.

## Formalization Notes

In `arXiv:2507.22390v1`, three statements in Section 3 involve discrepancies documented with
standing-assumption counterexamples in `README.md#formalization-notes`:

1. In the second sentence of Theorem 3.2 (line 382), the printed conclusion writes
   `mogdf ... zDag < 0` at the anchor `zDag`, where `mogdf ... zDag = 0` identically; the proof
   (lines 391–392) establishes `∃ j, mogdf V ϑ θ zDag z j < 0` for every feasible `z ∈ Ω` with
   `z ≠ zDag` (`exists_mogdf_lt_zero_of_isWeaklyEfficient`, `isStrictWeaklyEfficient_neg_mogdf`).
2. In Theorem 3.4 (lines 715–740), when `zBar` is not Fritz John critical for `θ` and a
   general direction `s` with `⟪s, zBar - zDag⟫ > 0` has nonempty `dirPos (idxEq θ zDag zBar)`
   indices, directional descent along `s` requires the same `dirPos (idxEq ...)` bound on `ς` used
   in Theorem 3.3 (`isDescentDirection_mogdf_on_basinHat_of_dirPos`), whereas the radial
   choice `s = zBar - zDag` satisfies this bound automatically under `ς < min 1 (ϑ / M)`
   (`isDescentDirection_mogdf_radial`), and lines 753–787 directly yield non-stationarity of `mogdf`
   when `θ zBar = θ zDag` (`not_isFritzJohnCritical_mogdf_of_forall_eq`).
3. In Theorem 3.6 (lines 968–1050), compactness of the localized sublevel set `L` inside
   the ball around `zDag2` separated from its boundary sphere requires `zDag2` to be a strict
   locally weakly efficient solution (`IsStrictLocallyWeaklyEfficient Ω θ zDag2`) and `τ` to satisfy
   the coordinatewise gap condition `IsCoordGapTau Ω θ τ`, yielding a locally weakly efficient
   solution `z'` of `mogdf` on `Ω` (`exists_localWeaklyEfficient_mogdf_near_better`).
-/

public section

namespace Papers.arxiv_2507_22390

open Filter Topology
open scoped RealInnerProductSpace

/-! ### Two-parameter multi-objective global descent family and Euclidean gradient -/

section MOGDFFamily

/-- The two-parameter multi-objective global descent function family anchored at `zDag`, sending
`z : EuclideanSpace ℝ (Fin n)` and objective index `j : Fin m` to
`auxA V (θ z j - θ zDag j) - ϑ * ‖z - zDag‖`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def mogdf {n m : ℕ} (V : ℝ → ℝ) (ϑ : ℝ)
    (θ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (zDag z : EuclideanSpace ℝ (Fin n)) (j : Fin m) :
    ℝ :=
  auxA V (θ z j - θ zDag j) - ϑ * ‖z - zDag‖

/-- Definitional equality for `mogdf`. -/
theorem mogdf_def {n m : ℕ} (V : ℝ → ℝ) (ϑ : ℝ)
    (θ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (zDag z : EuclideanSpace ℝ (Fin n)) (j : Fin m) :
    mogdf V ϑ θ zDag z j = auxA V (θ z j - θ zDag j) - ϑ * ‖z - zDag‖ := rfl

/-- Pointwise evaluation rule for `mogdf`. -/
@[simp, grind =]
theorem mogdf_apply {n m : ℕ} (V : ℝ → ℝ) (ϑ : ℝ)
    (θ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (zDag z : EuclideanSpace ℝ (Fin n)) (j : Fin m) :
    mogdf V ϑ θ zDag z j = auxA V (θ z j - θ zDag j) - ϑ * ‖z - zDag‖ := rfl

/-- At the anchor point `z = zDag`, every coordinate of `mogdf V ϑ θ zDag` vanishes. -/
theorem mogdf_self {n m : ℕ} (V : ℝ → ℝ) (ϑ : ℝ)
    (θ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (zDag : EuclideanSpace ℝ (Fin n)) (j : Fin m) :
    mogdf V ϑ θ zDag zDag j = 0 := by
  rw [mogdf_def, sub_self, sub_self, auxA_zero, norm_zero, mul_zero, sub_zero]

/-- At the anchor point `z = zDag`, every coordinate of `-mogdf V ϑ θ zDag` vanishes. -/
theorem neg_mogdf_self {n m : ℕ} (V : ℝ → ℝ) (ϑ : ℝ)
    (θ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (zDag : EuclideanSpace ℝ (Fin n)) (j : Fin m) :
    (-mogdf V ϑ θ zDag) zDag j = 0 := by
  change -(mogdf V ϑ θ zDag zDag j) = 0
  rw [mogdf_self, neg_zero]

/-- Continuity of `z ↦ mogdf V ϑ θ zDag z j` on `Ω` whenever `V` is continuous and `z ↦ θ z j` is
continuous on `Ω`. -/
theorem continuousOn_mogdf {n m : ℕ} {V : ℝ → ℝ} {ϑ : ℝ}
    {θ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hV : Continuous V) {j : Fin m} (hθ : ContinuousOn (fun z ↦ θ z j) Ω)
    (zDag : EuclideanSpace ℝ (Fin n)) :
    ContinuousOn (fun z ↦ mogdf V ϑ θ zDag z j) Ω := by
  have hA : Continuous (auxA V) := continuous_id.mul hV
  have hsub : ContinuousOn (fun z ↦ θ z j - θ zDag j) Ω := hθ.sub continuousOn_const
  have hnorm : ContinuousOn (fun z ↦ ϑ * ‖z - zDag‖) Ω :=
    (continuous_const.mul (continuous_id.sub continuous_const).norm).continuousOn
  exact (hA.comp_continuousOn hsub).sub hnorm

/-- Euclidean gradient of the shifted norm `w ↦ ‖w - zDag‖` at any point `z ≠ zDag`. -/
private lemma hasGradientAt_norm_sub_of_ne {n : ℕ} {z zDag : EuclideanSpace ℝ (Fin n)}
    (hz : z ≠ zDag) :
    HasGradientAt (fun w ↦ ‖w - zDag‖) ((‖z - zDag‖)⁻¹ • (z - zDag)) z := by
  have hne_sub : z - zDag ≠ 0 := sub_ne_zero.mpr hz
  have hnorm_pos : 0 < ‖z - zDag‖ := norm_pos_iff.mpr hne_sub
  have hsq_ne : ‖z - zDag‖ ^ 2 ≠ 0 := pow_ne_zero 2 hnorm_pos.ne'
  have hsub : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin n) ↦ w - zDag)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) z :=
    (hasFDerivAt_id z).sub_const zDag
  have hsq : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin n) ↦ ‖w - zDag‖ ^ 2)
      ((2 : ℕ) • (innerSL ℝ (z - zDag)).comp
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)))) z :=
    hsub.norm_sq
  have hsqrt : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin n) ↦ Real.sqrt (‖w - zDag‖ ^ 2))
      ((1 / (2 * Real.sqrt (‖z - zDag‖ ^ 2))) •
        ((2 : ℕ) • (innerSL ℝ (z - zDag)).comp
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))))) z :=
    hsq.sqrt hsq_ne
  have hfun : (fun w : EuclideanSpace ℝ (Fin n) ↦ Real.sqrt (‖w - zDag‖ ^ 2)) =
      fun w ↦ ‖w - zDag‖ := by
    ext w
    exact Real.sqrt_sq (norm_nonneg (w - zDag))
  rw [hfun, Real.sqrt_sq (norm_nonneg (z - zDag))] at hsqrt
  rw [hasGradientAt_iff_hasFDerivAt]
  refine hsqrt.congr_fderiv ?_
  ext v
  simp only [smul_apply, ContinuousLinearMap.comp_id, nsmul_eq_mul, Nat.cast_ofNat,
    innerSL_apply_apply, InnerProductSpace.toDual_apply_apply, inner_smul_left,
    RCLike.conj_to_real, smul_eq_mul]
  have hnorm_ne : ‖z - zDag‖ ≠ 0 := hnorm_pos.ne'
  field_simp [hnorm_ne]

/-- Exact `HasGradientAt` formula for `w ↦ mogdf V ϑ θ zDag w j` at any point `z ≠ zDag`. -/
theorem hasGradientAt_mogdf_of_ne {n m : ℕ} {V : ℝ → ℝ} {ϑ : ℝ}
    {θ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {zDag z : EuclideanSpace ℝ (Fin n)} {j : Fin m}
    (hz : z ≠ zDag) (hV : DifferentiableAt ℝ V (θ z j - θ zDag j))
    (hθ : DifferentiableAt ℝ (fun w ↦ θ w j) z) :
    HasGradientAt (fun w ↦ mogdf V ϑ θ zDag w j)
      (deriv (auxA V) (θ z j - θ zDag j) • gradient (fun w ↦ θ w j) z -
        (ϑ / ‖z - zDag‖) • (z - zDag)) z := by
  have hA : HasDerivAt (auxA V) (deriv (auxA V) (θ z j - θ zDag j)) (θ z j - θ zDag j) := by
    rw [deriv_auxA hV]
    exact hasDerivAt_auxA hV.hasDerivAt
  have hθ_sub : HasFDerivAt (fun w ↦ θ w j - θ zDag j)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (gradient (fun w ↦ θ w j) z)) z :=
    hθ.hasGradientAt.hasFDerivAt.sub_const (θ zDag j)
  have hcomp : HasFDerivAt (fun w ↦ auxA V (θ w j - θ zDag j))
      (deriv (auxA V) (θ z j - θ zDag j) •
        InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (gradient (fun w ↦ θ w j) z)) z := by
    exact hA.comp_hasFDerivAt z hθ_sub
  have hnorm : HasFDerivAt (fun w ↦ ϑ * ‖w - zDag‖)
      (ϑ • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
        ((‖z - zDag‖)⁻¹ • (z - zDag))) z :=
    (hasGradientAt_norm_sub_of_ne hz).hasFDerivAt.const_mul ϑ
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (hcomp.sub hnorm).congr_fderiv ?_
  rw [map_sub, map_smul, map_smul, map_smul, smul_smul, div_eq_mul_inv]

/-- Exact Euclidean gradient formula for `w ↦ mogdf V ϑ θ zDag w j` at any point `z ≠ zDag`. -/
theorem gradient_mogdf_of_ne {n m : ℕ} {V : ℝ → ℝ} {ϑ : ℝ}
    {θ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {zDag z : EuclideanSpace ℝ (Fin n)} {j : Fin m}
    (hz : z ≠ zDag) (hV : DifferentiableAt ℝ V (θ z j - θ zDag j))
    (hθ : DifferentiableAt ℝ (fun w ↦ θ w j) z) :
    gradient (fun w ↦ mogdf V ϑ θ zDag w j) z =
      deriv (auxA V) (θ z j - θ zDag j) • gradient (fun w ↦ θ w j) z -
        (ϑ / ‖z - zDag‖) • (z - zDag) :=
  (hasGradientAt_mogdf_of_ne hz hV hθ).gradient

/-- Directional derivative inner-product formula for `mogdf V ϑ θ zDag` along any vector `s` at
`z ≠ zDag`. -/
theorem inner_gradient_mogdf_of_ne {n m : ℕ} {V : ℝ → ℝ} {ϑ : ℝ}
    {θ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {zDag z : EuclideanSpace ℝ (Fin n)} {j : Fin m}
    (hz : z ≠ zDag) (hV : DifferentiableAt ℝ V (θ z j - θ zDag j))
    (hθ : DifferentiableAt ℝ (fun w ↦ θ w j) z) (s : EuclideanSpace ℝ (Fin n)) :
    ⟪s, gradient (fun w ↦ mogdf V ϑ θ zDag w j) z⟫ =
      deriv (auxA V) (θ z j - θ zDag j) * ⟪s, gradient (fun w ↦ θ w j) z⟫ -
        ϑ * ⟪s, z - zDag⟫ / ‖z - zDag‖ := by
  rw [gradient_mogdf_of_ne hz hV hθ, inner_sub_right, inner_smul_right, inner_smul_right]
  ring

end MOGDFFamily

/-! ### Satisfaction of Condition `(C1)` -/

section ConditionC1

/-- Whenever a feasible point `zBar ≠ zDag` satisfies `θ zDag j ≤ θ zBar j` in at least one
coordinate, Lipschitz continuity of `θ` on `Ω` and `ς < min 1 (ϑ / ℓ)` force
`mogdf V ϑ θ zDag zBar j < 0`. -/
theorem exists_mogdf_lt_zero_of_exists_le {n m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {θ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {V : ℝ → ℝ} {ς τ c c' ℓ ϑ : ℝ}
    {zDag zBar : EuclideanSpace ℝ (Fin n)}
    (hV : IsShapingFunction V ς τ c c') (hzDag : zDag ∈ Ω) (hzBar : zBar ∈ Ω)
    (hne : zBar ≠ zDag) (hge : ∃ j, θ zDag j ≤ θ zBar j) (hℓ_pos : 0 < ℓ)
    (hℓ : ∀ j, ∀ z₁ ∈ Ω, ∀ z₂ ∈ Ω, |θ z₁ j - θ z₂ j| ≤ ℓ * ‖z₁ - z₂‖)
    (hς : ς < min 1 (ϑ / ℓ)) :
    ∃ j, mogdf V ϑ θ zDag zBar j < 0 := by
  obtain ⟨j, hj⟩ := hge
  refine ⟨j, ?_⟩
  have hy_nonneg : 0 ≤ θ zBar j - θ zDag j := sub_nonneg.mpr hj
  have hy_le : θ zBar j - θ zDag j ≤ ℓ * ‖zBar - zDag‖ :=
    (le_abs_self _).trans (hℓ j zBar hzBar zDag hzDag)
  have hA_le : auxA V (θ zBar j - θ zDag j) ≤ ς * (ℓ * ‖zBar - zDag‖) :=
    hV.auxA_le_of_nonneg_of_le hy_nonneg hy_le
  have hς_lt : ς < ϑ / ℓ := lt_of_lt_of_le hς (min_le_right _ _)
  have hςℓ_lt : ς * ℓ < ϑ := (lt_div_iff₀ hℓ_pos).mp hς_lt
  have hnorm_pos : 0 < ‖zBar - zDag‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hstrict : (ς * ℓ) * ‖zBar - zDag‖ < ϑ * ‖zBar - zDag‖ :=
    mul_lt_mul_of_pos_right hςℓ_lt hnorm_pos
  rw [mogdf_def]
  linarith

/-- For every point `zBar ∈ basinHat Ω θ zDag`, `-mogdf V ϑ θ zDag` strictly exceeds its anchor
value `0` in at least one objective coordinate whenever `ς < min 1 (ϑ / ℓ)`. -/
theorem exists_neg_mogdf_gt_of_mem_basinHat {n m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {θ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {V : ℝ → ℝ} {ς τ c c' ℓ ϑ : ℝ}
    {zDag zBar : EuclideanSpace ℝ (Fin n)}
    (hzBar : zBar ∈ basinHat Ω θ zDag) (hzDag : zDag ∈ Ω)
    (hV : IsShapingFunction V ς τ c c') (hℓ_pos : 0 < ℓ)
    (hℓ : ∀ j, ∀ z₁ ∈ Ω, ∀ z₂ ∈ Ω, |θ z₁ j - θ z₂ j| ≤ ℓ * ‖z₁ - z₂‖)
    (hς : ς < min 1 (ϑ / ℓ)) :
    ∃ j, (-mogdf V ϑ θ zDag) zDag j < (-mogdf V ϑ θ zDag) zBar j := by
  have hzBar_Ω : zBar ∈ Ω := basinHat_subset Ω θ zDag hzBar
  obtain ⟨-, hne, hge⟩ := mem_basinHat_iff.mp hzBar
  obtain ⟨j, hj⟩ :=
    exists_mogdf_lt_zero_of_exists_le hV hzDag hzBar_Ω hne hge hℓ_pos hℓ hς
  refine ⟨j, ?_⟩
  rw [neg_mogdf_self]
  change 0 < -(mogdf V ϑ θ zDag zBar j)
  linarith

/-- At an interior locally weakly efficient solution `zDag ∈ interior Ω` of `θ`, the anchor `zDag`
is a strict locally weakly efficient solution of `-mogdf V ϑ θ zDag` whenever
`ς < min 1 (ϑ / ℓ)`. -/
theorem isStrictLocallyWeaklyEfficient_neg_mogdf {n m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {θ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {V : ℝ → ℝ} {ς τ c c' ℓ ϑ : ℝ}
    {zDag : EuclideanSpace ℝ (Fin n)}
    (hzDag_int : zDag ∈ interior Ω) (hloc : Multiobjective.IsLocallyWeaklyEfficient Ω θ zDag)
    (hV : IsShapingFunction V ς τ c c') (hℓ_pos : 0 < ℓ)
    (hℓ : ∀ j, ∀ z₁ ∈ Ω, ∀ z₂ ∈ Ω, |θ z₁ j - θ z₂ j| ≤ ℓ * ‖z₁ - z₂‖)
    (hς : ς < min 1 (ϑ / ℓ)) :
    IsStrictLocallyWeaklyEfficient Ω (-mogdf V ϑ θ zDag) zDag := by
  obtain ⟨r, hr, hball_sub, hW_ball⟩ :=
    (isLocallyWeaklyEfficient_interior_iff hzDag_int).mp hloc
  rw [isStrictLocallyWeaklyEfficient_interior_iff hzDag_int]
  refine ⟨r, hr, hball_sub, isStrictWeaklyEfficient_iff.mpr ⟨Metric.mem_ball_self hr, ?_⟩⟩
  intro z hz_ball hne
  have hz_basin : z ∈ basinHat Ω θ zDag :=
    mem_basinHat_of_mem_ball_of_isWeaklyEfficient hball_sub hW_ball hz_ball hne
  exact exists_neg_mogdf_gt_of_mem_basinHat hz_basin (interior_subset hzDag_int)
    hV hℓ_pos hℓ hς

/-- On `[NeZero m]`, at an interior locally weakly efficient solution `zDag ∈ interior Ω` of `θ`,
`zDag` is locally weakly efficient for `-mogdf V ϑ θ zDag` whenever `ς < min 1 (ϑ / ℓ)`
(Condition `(C1)` of `IsMOGDF`). -/
theorem isLocallyWeaklyEfficient_neg_mogdf {n m : ℕ} [NeZero m]
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {θ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    {V : ℝ → ℝ} {ς τ c c' ℓ ϑ : ℝ} {zDag : EuclideanSpace ℝ (Fin n)}
    (hzDag_int : zDag ∈ interior Ω) (hloc : Multiobjective.IsLocallyWeaklyEfficient Ω θ zDag)
    (hV : IsShapingFunction V ς τ c c') (hℓ_pos : 0 < ℓ)
    (hℓ : ∀ j, ∀ z₁ ∈ Ω, ∀ z₂ ∈ Ω, |θ z₁ j - θ z₂ j| ≤ ℓ * ‖z₁ - z₂‖)
    (hς : ς < min 1 (ϑ / ℓ)) :
    Multiobjective.IsLocallyWeaklyEfficient Ω (-mogdf V ϑ θ zDag) zDag :=
  (isStrictLocallyWeaklyEfficient_neg_mogdf hzDag_int hloc hV hℓ_pos hℓ hς)
    |>.isLocallyWeaklyEfficient

/-- If `zDag` is a global weakly efficient solution of `θ` on `Ω`, then for every feasible point
`z ∈ Ω` with `z ≠ zDag`, at least one coordinate of `mogdf V ϑ θ zDag z` is strictly negative
whenever `ς < min 1 (ϑ / ℓ)`. -/
theorem exists_mogdf_lt_zero_of_isWeaklyEfficient {n m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {θ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {V : ℝ → ℝ} {ς τ c c' ℓ ϑ : ℝ}
    {zDag : EuclideanSpace ℝ (Fin n)}
    (hW : Multiobjective.IsWeaklyEfficient Ω θ zDag) (hV : IsShapingFunction V ς τ c c')
    (hℓ_pos : 0 < ℓ) (hℓ : ∀ j, ∀ z₁ ∈ Ω, ∀ z₂ ∈ Ω, |θ z₁ j - θ z₂ j| ≤ ℓ * ‖z₁ - z₂‖)
    (hς : ς < min 1 (ϑ / ℓ)) :
    ∀ z ∈ Ω, z ≠ zDag → ∃ j, mogdf V ϑ θ zDag z j < 0 := by
  obtain ⟨hzDag, hge_all⟩ := Multiobjective.isWeaklyEfficient_iff_exists_le.mp hW
  intro z hz hne
  exact exists_mogdf_lt_zero_of_exists_le hV hzDag hz hne (hge_all z hz) hℓ_pos hℓ hς

/-- If `zDag` is globally weakly efficient for `θ` on `Ω`, then `zDag` is a global strict weakly
efficient solution of `-mogdf V ϑ θ zDag` on `Ω` whenever `ς < min 1 (ϑ / ℓ)`. -/
theorem isStrictWeaklyEfficient_neg_mogdf {n m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {θ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {V : ℝ → ℝ} {ς τ c c' ℓ ϑ : ℝ}
    {zDag : EuclideanSpace ℝ (Fin n)}
    (hW : Multiobjective.IsWeaklyEfficient Ω θ zDag) (hV : IsShapingFunction V ς τ c c')
    (hℓ_pos : 0 < ℓ) (hℓ : ∀ j, ∀ z₁ ∈ Ω, ∀ z₂ ∈ Ω, |θ z₁ j - θ z₂ j| ≤ ℓ * ‖z₁ - z₂‖)
    (hς : ς < min 1 (ϑ / ℓ)) :
    IsStrictWeaklyEfficient Ω (-mogdf V ϑ θ zDag) zDag := by
  refine isStrictWeaklyEfficient_iff.mpr ⟨hW.mem, fun z hz hne ↦ ?_⟩
  obtain ⟨j, hj⟩ := exists_mogdf_lt_zero_of_isWeaklyEfficient hW hV hℓ_pos hℓ hς z hz hne
  refine ⟨j, ?_⟩
  rw [neg_mogdf_self]
  change 0 < -(mogdf V ϑ θ zDag z j)
  linarith

end ConditionC1

/-! ### Index partitions and directional descent analysis for Condition `(C2)` -/

section ConditionC2

/-- Objective equality index set `{j : Fin m | θ zBar j = θ zDag j}`. -/
@[nolint defsWithUnderscore]
noncomputable def idxEq {n m : ℕ} (θ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ)
    (zDag zBar : EuclideanSpace ℝ (Fin n)) : Finset (Fin m) := by
  classical
  exact Finset.univ.filter fun j ↦ θ zBar j = θ zDag j

/-- Objective strict-excess index set `{j : Fin m | θ zDag j < θ zBar j}`. -/
@[nolint defsWithUnderscore]
noncomputable def idxGt {n m : ℕ} (θ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ)
    (zDag zBar : EuclideanSpace ℝ (Fin n)) : Finset (Fin m) := by
  classical
  exact Finset.univ.filter fun j ↦ θ zDag j < θ zBar j

/-- Objective strict-improvement index set `{j : Fin m | θ zBar j < θ zDag j}`. -/
@[nolint defsWithUnderscore]
noncomputable def idxLt {n m : ℕ} (θ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ)
    (zDag zBar : EuclideanSpace ℝ (Fin n)) : Finset (Fin m) := by
  classical
  exact Finset.univ.filter fun j ↦ θ zBar j < θ zDag j

/-- Sub-partition of `I : Finset (Fin m)` where `⟪s, gradient (θ · i) zBar⟫ = 0`. -/
@[nolint defsWithUnderscore]
noncomputable def dirZero {n m : ℕ} (I : Finset (Fin m))
    (θ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (zBar s : EuclideanSpace ℝ (Fin n)) :
    Finset (Fin m) := by
  classical
  exact I.filter fun i ↦ ⟪s, gradient (fun w ↦ θ w i) zBar⟫ = 0

/-- Sub-partition of `I : Finset (Fin m)` where `0 < ⟪s, gradient (θ · i) zBar⟫`. -/
@[nolint defsWithUnderscore]
noncomputable def dirPos {n m : ℕ} (I : Finset (Fin m))
    (θ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (zBar s : EuclideanSpace ℝ (Fin n)) :
    Finset (Fin m) := by
  classical
  exact I.filter fun i ↦ 0 < ⟪s, gradient (fun w ↦ θ w i) zBar⟫

/-- Sub-partition of `I : Finset (Fin m)` where `⟪s, gradient (θ · i) zBar⟫ < 0`. -/
@[nolint defsWithUnderscore]
noncomputable def dirNeg {n m : ℕ} (I : Finset (Fin m))
    (θ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (zBar s : EuclideanSpace ℝ (Fin n)) :
    Finset (Fin m) := by
  classical
  exact I.filter fun i ↦ ⟪s, gradient (fun w ↦ θ w i) zBar⟫ < 0

/-- Membership characterization for `idxEq`. -/
@[simp, grind =]
theorem mem_idxEq_iff {n m : ℕ} {θ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    {zDag zBar : EuclideanSpace ℝ (Fin n)} {j : Fin m} :
    j ∈ idxEq θ zDag zBar ↔ θ zBar j = θ zDag j := by
  classical
  simp [idxEq]

/-- Membership characterization for `idxGt`. -/
@[simp, grind =]
theorem mem_idxGt_iff {n m : ℕ} {θ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    {zDag zBar : EuclideanSpace ℝ (Fin n)} {j : Fin m} :
    j ∈ idxGt θ zDag zBar ↔ θ zDag j < θ zBar j := by
  classical
  simp [idxGt]

/-- Membership characterization for `idxLt`. -/
@[simp, grind =]
theorem mem_idxLt_iff {n m : ℕ} {θ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    {zDag zBar : EuclideanSpace ℝ (Fin n)} {j : Fin m} :
    j ∈ idxLt θ zDag zBar ↔ θ zBar j < θ zDag j := by
  classical
  simp [idxLt]

/-- Membership characterization for `dirZero`. -/
@[simp, grind =]
theorem mem_dirZero_iff {n m : ℕ} {I : Finset (Fin m)} {θ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    {zBar s : EuclideanSpace ℝ (Fin n)} {i : Fin m} :
    i ∈ dirZero I θ zBar s ↔ i ∈ I ∧ ⟪s, gradient (fun w ↦ θ w i) zBar⟫ = 0 := by
  classical
  simp [dirZero]

/-- Membership characterization for `dirPos`. -/
@[simp, grind =]
theorem mem_dirPos_iff {n m : ℕ} {I : Finset (Fin m)} {θ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    {zBar s : EuclideanSpace ℝ (Fin n)} {i : Fin m} :
    i ∈ dirPos I θ zBar s ↔ i ∈ I ∧ 0 < ⟪s, gradient (fun w ↦ θ w i) zBar⟫ := by
  classical
  simp [dirPos]

/-- Membership characterization for `dirNeg`. -/
@[simp, grind =]
theorem mem_dirNeg_iff {n m : ℕ} {I : Finset (Fin m)} {θ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    {zBar s : EuclideanSpace ℝ (Fin n)} {i : Fin m} :
    i ∈ dirNeg I θ zBar s ↔ i ∈ I ∧ ⟪s, gradient (fun w ↦ θ w i) zBar⟫ < 0 := by
  classical
  simp [dirNeg]

/-- Exhaustive partition of `Fin m` into `idxEq`, `idxGt`, and `idxLt`. -/
theorem mem_idxEq_or_idxGt_or_idxLt {n m : ℕ} (θ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ)
    (zDag zBar : EuclideanSpace ℝ (Fin n)) (j : Fin m) :
    j ∈ idxEq θ zDag zBar ∨ j ∈ idxGt θ zDag zBar ∨ j ∈ idxLt θ zDag zBar := by
  rcases lt_trichotomy (θ zBar j) (θ zDag j) with hlt | heq | hgt
  · exact Or.inr (Or.inr (mem_idxLt_iff.mpr hlt))
  · exact Or.inl (mem_idxEq_iff.mpr heq)
  · exact Or.inr (Or.inl (mem_idxGt_iff.mpr hgt))

/-- Exhaustive directional sub-partition of any `I : Finset (Fin m)` into `dirZero`, `dirPos`, and
`dirNeg`. -/
theorem mem_dirZero_or_dirPos_or_dirNeg {n m : ℕ} {I : Finset (Fin m)}
    (θ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (zBar s : EuclideanSpace ℝ (Fin n))
    {i : Fin m} (hi : i ∈ I) :
    i ∈ dirZero I θ zBar s ∨ i ∈ dirPos I θ zBar s ∨ i ∈ dirNeg I θ zBar s := by
  rcases lt_trichotomy ⟪s, gradient (fun w ↦ θ w i) zBar⟫ 0 with hlt | heq | hgt
  · exact Or.inr (Or.inr (mem_dirNeg_iff.mpr ⟨hi, hlt⟩))
  · exact Or.inl (mem_dirZero_iff.mpr ⟨hi, heq⟩)
  · exact Or.inr (Or.inl (mem_dirPos_iff.mpr ⟨hi, hgt⟩))

/-- At a Fritz John critical point `zBar` of `θ`, no direction `s` can have strictly negative
directional derivatives across all `m` objectives, so `(dirNeg I θ zBar s).card < m`. -/
theorem card_dirNeg_lt_of_isFritzJohnCritical {n m : ℕ} {I : Finset (Fin m)}
    {θ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {zBar s : EuclideanSpace ℝ (Fin n)}
    (hcrit : IsFritzJohnCritical θ zBar) :
    (dirNeg I θ zBar s).card < m := by
  by_contra hge
  have hle : (dirNeg I θ zBar s).card ≤ Fintype.card (Fin m) := Finset.card_le_univ _
  rw [Fintype.card_fin] at hle
  have heq_card : (dirNeg I θ zBar s).card = Fintype.card (Fin m) := by
    rw [Fintype.card_fin]
    omega
  have huniv : dirNeg I θ zBar s = Finset.univ := Finset.eq_univ_of_card _ heq_card
  have hdesc : IsDescentDirection θ zBar s := by
    refine isDescentDirection_iff.mpr fun j ↦ ?_
    have hj : j ∈ dirNeg I θ zBar s := by rw [huniv]; exact Finset.mem_univ j
    exact (mem_dirNeg_iff.mp hj).2
  exact not_isFritzJohnCritical_of_isDescentDirection hdesc hcrit

/-- Sharp directional-descent criterion for `mogdf V ϑ θ zDag` along any vector `s` satisfying
`0 < ⟪s, zBar - zDag⟫` under partition-wise parameter bounds on `ϑ` over
`dirPos (idxLt θ zDag zBar) θ zBar s` and on `ς` over `dirPos (idxEq ...)`, `dirPos (idxGt ...)`,
and `dirNeg (idxGt ...)`. -/
theorem isDescentDirection_mogdf_of_dirPos_bounds {n m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {θ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {V : ℝ → ℝ} {ς τ c c' ℓ ϑ : ℝ}
    {zDag zBar s : EuclideanSpace ℝ (Fin n)}
    (hV : IsShapingFunction V ς τ c c') (hzDag : zDag ∈ Ω) (hzBar : zBar ∈ Ω)
    (hne : zBar ≠ zDag) (hdiff : ∀ i, DifferentiableAt ℝ (fun w ↦ θ w i) zBar)
    (hℓ_pos : 0 < ℓ) (hℓ : ∀ j, ∀ z₁ ∈ Ω, ∀ z₂ ∈ Ω, |θ z₁ j - θ z₂ j| ≤ ℓ * ‖z₁ - z₂‖)
    (hs : 0 < ⟪s, zBar - zDag⟫) (hϑ_pos : 0 < ϑ)
    (hϑ_R2 : ∀ i ∈ dirPos (idxLt θ zDag zBar) θ zBar s,
      deriv (auxA V) (θ zBar i - θ zDag i) * ⟪s, gradient (fun w ↦ θ w i) zBar⟫ *
        ‖zBar - zDag‖ / ⟪s, zBar - zDag⟫ < ϑ)
    (hς_P2 : ∀ i ∈ dirPos (idxEq θ zDag zBar) θ zBar s,
      ς < ϑ / ‖zBar - zDag‖ * (⟪s, zBar - zDag⟫ / ⟪s, gradient (fun w ↦ θ w i) zBar⟫))
    (hς_Q2 : ∀ i ∈ dirPos (idxGt θ zDag zBar) θ zBar s,
      ς < ϑ / ‖zBar - zDag‖ * (⟪s, zBar - zDag⟫ / ⟪s, gradient (fun w ↦ θ w i) zBar⟫))
    (hc' : c' = 0 ∨ (0 < c' ∧ ∀ i ∈ dirNeg (idxGt θ zDag zBar) θ zBar s,
      ς < ϑ / (c' * ℓ * ‖zBar - zDag‖ ^ 2) *
        (⟪s, zBar - zDag⟫ / (-⟪s, gradient (fun w ↦ θ w i) zBar⟫)))) :
    IsDescentDirection (mogdf V ϑ θ zDag) zBar s := by
  have hnorm_pos : 0 < ‖zBar - zDag‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hℓ_norm_pos : 0 < ℓ * ‖zBar - zDag‖ := mul_pos hℓ_pos hnorm_pos
  have hpen_pos : 0 < ϑ * ⟪s, zBar - zDag⟫ / ‖zBar - zDag‖ :=
    div_pos (mul_pos hϑ_pos hs) hnorm_pos
  refine isDescentDirection_iff.mpr fun j ↦ ?_
  rw [inner_gradient_mogdf_of_ne hne (hV.differentiableAt _) (hdiff j) s]
  rcases mem_idxEq_or_idxGt_or_idxLt θ zDag zBar j with hj1 | hj2 | hj3
  · have hy0 : θ zBar j - θ zDag j = 0 := sub_eq_zero.mpr (mem_idxEq_iff.mp hj1)
    rw [hy0, hV.deriv_auxA_zero]
    rcases mem_dirZero_or_dirPos_or_dirNeg θ zBar s hj1 with hd0 | hdp | hdn
    · rw [(mem_dirZero_iff.mp hd0).2, mul_zero]
      linarith
    · have hgj_pos : 0 < ⟪s, gradient (fun w ↦ θ w j) zBar⟫ := (mem_dirPos_iff.mp hdp).2
      have hbound := hς_P2 j hdp
      rw [div_mul_div_comm, lt_div_iff₀ (mul_pos hnorm_pos hgj_pos)] at hbound
      have hdiv :
          ς * ⟪s, gradient (fun w ↦ θ w j) zBar⟫ < ϑ * ⟪s, zBar - zDag⟫ / ‖zBar - zDag‖ := by
        rw [lt_div_iff₀ hnorm_pos]
        linarith
      linarith
    · have hgj_neg : ⟪s, gradient (fun w ↦ θ w j) zBar⟫ < 0 := (mem_dirNeg_iff.mp hdn).2
      have hprod_neg : ς * ⟪s, gradient (fun w ↦ θ w j) zBar⟫ < 0 :=
        mul_neg_of_pos_of_neg hV.varsigma_pos hgj_neg
      linarith
  · have hy_pos : 0 < θ zBar j - θ zDag j := sub_pos.mpr (mem_idxGt_iff.mp hj2)
    have hd_le : deriv (auxA V) (θ zBar j - θ zDag j) ≤ ς := hV.deriv_auxA_le_of_pos hy_pos
    rcases mem_dirZero_or_dirPos_or_dirNeg θ zBar s hj2 with hd0 | hdp | hdn
    · rw [(mem_dirZero_iff.mp hd0).2, mul_zero]
      linarith
    · have hgj_pos : 0 < ⟪s, gradient (fun w ↦ θ w j) zBar⟫ := (mem_dirPos_iff.mp hdp).2
      have hle_mul :
          deriv (auxA V) (θ zBar j - θ zDag j) * ⟪s, gradient (fun w ↦ θ w j) zBar⟫ ≤
            ς * ⟪s, gradient (fun w ↦ θ w j) zBar⟫ :=
        mul_le_mul_of_nonneg_right hd_le hgj_pos.le
      have hbound := hς_Q2 j hdp
      rw [div_mul_div_comm, lt_div_iff₀ (mul_pos hnorm_pos hgj_pos)] at hbound
      have hdiv :
          ς * ⟪s, gradient (fun w ↦ θ w j) zBar⟫ < ϑ * ⟪s, zBar - zDag⟫ / ‖zBar - zDag‖ := by
        rw [lt_div_iff₀ hnorm_pos]
        linarith
      linarith
    · have hgj_neg : ⟪s, gradient (fun w ↦ θ w j) zBar⟫ < 0 := (mem_dirNeg_iff.mp hdn).2
      rcases hc' with hc'0 | ⟨hc'_pos, hς_Q3⟩
      · rw [hV.deriv_auxA_eq_of_pos_of_cPrime_eq_zero hc'0 hy_pos]
        have hprod_neg : ς * ⟪s, gradient (fun w ↦ θ w j) zBar⟫ < 0 :=
          mul_neg_of_pos_of_neg hV.varsigma_pos hgj_neg
        linarith
      · have hy_le : θ zBar j - θ zDag j ≤ ℓ * ‖zBar - zDag‖ :=
          (le_abs_self _).trans (hℓ j zBar hzBar zDag hzDag)
        have hd_gt : -c' * ς * (ℓ * ‖zBar - zDag‖) < deriv (auxA V) (θ zBar j - θ zDag j) :=
          hV.deriv_auxA_gt_neg_mul_of_pos hy_pos hy_le
        have hmul_lt :
            deriv (auxA V) (θ zBar j - θ zDag j) * ⟪s, gradient (fun w ↦ θ w j) zBar⟫ <
              (-c' * ς * (ℓ * ‖zBar - zDag‖)) * ⟪s, gradient (fun w ↦ θ w j) zBar⟫ :=
          mul_lt_mul_of_neg_right hd_gt hgj_neg
        have hneg_pos : 0 < -⟪s, gradient (fun w ↦ θ w j) zBar⟫ := neg_pos.mpr hgj_neg
        have hden_pos : 0 < c' * ℓ * ‖zBar - zDag‖ ^ 2 := by
          have hsq : c' * ℓ * ‖zBar - zDag‖ ^ 2 = c' * (ℓ * ‖zBar - zDag‖) * ‖zBar - zDag‖ := by
            ring
          rw [hsq]
          exact mul_pos (mul_pos hc'_pos hℓ_norm_pos) hnorm_pos
        have hbound := hς_Q3 j hdn
        rw [div_mul_div_comm, lt_div_iff₀ (mul_pos hden_pos hneg_pos)] at hbound
        have hdiv :
            (-c' * ς * (ℓ * ‖zBar - zDag‖)) * ⟪s, gradient (fun w ↦ θ w j) zBar⟫ <
              ϑ * ⟪s, zBar - zDag⟫ / ‖zBar - zDag‖ := by
          rw [lt_div_iff₀ hnorm_pos]
          nlinarith
        linarith
  · rcases mem_dirZero_or_dirPos_or_dirNeg θ zBar s hj3 with hd0 | hdp | hdn
    · rw [(mem_dirZero_iff.mp hd0).2, mul_zero]
      linarith
    · have hbound := hϑ_R2 j hdp
      rw [div_lt_iff₀ hs] at hbound
      have hdiv :
          deriv (auxA V) (θ zBar j - θ zDag j) * ⟪s, gradient (fun w ↦ θ w j) zBar⟫ <
            ϑ * ⟪s, zBar - zDag⟫ / ‖zBar - zDag‖ := by
        rw [lt_div_iff₀ hnorm_pos]
        linarith
      linarith
    · have hy_neg : θ zBar j - θ zDag j < 0 := sub_neg.mpr (mem_idxLt_iff.mp hj3)
      have hd_pos : 0 < deriv (auxA V) (θ zBar j - θ zDag j) := hV.deriv_auxA_pos_of_neg hy_neg
      have hgj_neg : ⟪s, gradient (fun w ↦ θ w j) zBar⟫ < 0 := (mem_dirNeg_iff.mp hdn).2
      have hprod_neg :
          deriv (auxA V) (θ zBar j - θ zDag j) * ⟪s, gradient (fun w ↦ θ w j) zBar⟫ < 0 :=
        mul_neg_of_pos_of_neg hd_pos hgj_neg
      linarith

/-- Unified directional-descent criterion for `mogdf V ϑ θ zDag` along any vector `s` satisfying
`0 < ⟪s, zBar - zDag⟫` under partition-wise parameter bounds on `ϑ` across `idxLt θ zDag zBar` and
on `ς`. -/
theorem isDescentDirection_mogdf_of_bounds {n m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {θ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {V : ℝ → ℝ} {ς τ c c' ℓ ϑ : ℝ}
    {zDag zBar s : EuclideanSpace ℝ (Fin n)}
    (hV : IsShapingFunction V ς τ c c') (hzDag : zDag ∈ Ω) (hzBar : zBar ∈ Ω)
    (hne : zBar ≠ zDag) (hdiff : ∀ i, DifferentiableAt ℝ (fun w ↦ θ w i) zBar)
    (hℓ_pos : 0 < ℓ) (hℓ : ∀ j, ∀ z₁ ∈ Ω, ∀ z₂ ∈ Ω, |θ z₁ j - θ z₂ j| ≤ ℓ * ‖z₁ - z₂‖)
    (hs : 0 < ⟪s, zBar - zDag⟫) (hϑ_pos : 0 < ϑ)
    (hϑ_I3 : ∀ j ∈ idxLt θ zDag zBar,
      deriv (auxA V) (θ zBar j - θ zDag j) * ⟪s, gradient (fun w ↦ θ w j) zBar⟫ *
        ‖zBar - zDag‖ / ⟪s, zBar - zDag⟫ < ϑ)
    (hς_P2 : ∀ i ∈ dirPos (idxEq θ zDag zBar) θ zBar s,
      ς < ϑ / ‖zBar - zDag‖ * (⟪s, zBar - zDag⟫ / ⟪s, gradient (fun w ↦ θ w i) zBar⟫))
    (hς_Q2 : ∀ i ∈ dirPos (idxGt θ zDag zBar) θ zBar s,
      ς < ϑ / ‖zBar - zDag‖ * (⟪s, zBar - zDag⟫ / ⟪s, gradient (fun w ↦ θ w i) zBar⟫))
    (hc' : c' = 0 ∨ (0 < c' ∧ ∀ i ∈ dirNeg (idxGt θ zDag zBar) θ zBar s,
      ς < ϑ / (c' * ℓ * ‖zBar - zDag‖ ^ 2) *
        (⟪s, zBar - zDag⟫ / (-⟪s, gradient (fun w ↦ θ w i) zBar⟫)))) :
    IsDescentDirection (mogdf V ϑ θ zDag) zBar s :=
  isDescentDirection_mogdf_of_dirPos_bounds hV hzDag hzBar hne hdiff hℓ_pos hℓ hs hϑ_pos
    (fun i hi ↦ hϑ_I3 i (mem_dirPos_iff.mp hi).1) hς_P2 hς_Q2 hc'

/-- Directional descent of `mogdf V ϑ θ zDag` at any point `zBar ∈ basinHat Ω θ zDag` along any
direction `s` with `0 < ⟪s, zBar - zDag⟫` under the `idxLt` lower bound on `ϑ`. -/
theorem isDescentDirection_mogdf_on_basinHat {n m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {θ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {V : ℝ → ℝ} {ς τ c c' ℓ ϑ : ℝ}
    {zDag zBar s : EuclideanSpace ℝ (Fin n)}
    (hV : IsShapingFunction V ς τ c c') (hzDag : zDag ∈ Ω) (hzBar : zBar ∈ basinHat Ω θ zDag)
    (hdiff : ∀ i, DifferentiableAt ℝ (fun w ↦ θ w i) zBar)
    (hℓ_pos : 0 < ℓ) (hℓ : ∀ j, ∀ z₁ ∈ Ω, ∀ z₂ ∈ Ω, |θ z₁ j - θ z₂ j| ≤ ℓ * ‖z₁ - z₂‖)
    (hs : 0 < ⟪s, zBar - zDag⟫) (hϑ_pos : 0 < ϑ)
    (hϑ_I3 : ∀ j ∈ idxLt θ zDag zBar,
      deriv (auxA V) (θ zBar j - θ zDag j) * ⟪s, gradient (fun w ↦ θ w j) zBar⟫ *
        ‖zBar - zDag‖ / ⟪s, zBar - zDag⟫ < ϑ)
    (hς_P2 : ∀ i ∈ dirPos (idxEq θ zDag zBar) θ zBar s,
      ς < ϑ / ‖zBar - zDag‖ * (⟪s, zBar - zDag⟫ / ⟪s, gradient (fun w ↦ θ w i) zBar⟫))
    (hς_Q2 : ∀ i ∈ dirPos (idxGt θ zDag zBar) θ zBar s,
      ς < ϑ / ‖zBar - zDag‖ * (⟪s, zBar - zDag⟫ / ⟪s, gradient (fun w ↦ θ w i) zBar⟫))
    (hc' : c' = 0 ∨ (0 < c' ∧ ∀ i ∈ dirNeg (idxGt θ zDag zBar) θ zBar s,
      ς < ϑ / (c' * ℓ * ‖zBar - zDag‖ ^ 2) *
        (⟪s, zBar - zDag⟫ / (-⟪s, gradient (fun w ↦ θ w i) zBar⟫)))) :
    IsDescentDirection (mogdf V ϑ θ zDag) zBar s :=
  isDescentDirection_mogdf_of_bounds hV hzDag (basinHat_subset Ω θ zDag hzBar) hzBar.2.1 hdiff
    hℓ_pos hℓ hs hϑ_pos hϑ_I3 hς_P2 hς_Q2 hc'

/-- Sharp directional descent of `mogdf V ϑ θ zDag` at any point `zBar ∈ basinHat Ω θ zDag` along
any direction `s` with `0 < ⟪s, zBar - zDag⟫`, restricting the `idxLt` lower bound on `ϑ` to
`dirPos (idxLt θ zDag zBar) θ zBar s` while retaining the `dirPos (idxEq ...)` bound on `ς`. -/
theorem isDescentDirection_mogdf_on_basinHat_of_dirPos {n m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {θ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    {V : ℝ → ℝ} {ς τ c c' ℓ ϑ : ℝ} {zDag zBar s : EuclideanSpace ℝ (Fin n)}
    (hV : IsShapingFunction V ς τ c c') (hzDag : zDag ∈ Ω) (hzBar : zBar ∈ basinHat Ω θ zDag)
    (hdiff : ∀ i, DifferentiableAt ℝ (fun w ↦ θ w i) zBar)
    (hℓ_pos : 0 < ℓ) (hℓ : ∀ j, ∀ z₁ ∈ Ω, ∀ z₂ ∈ Ω, |θ z₁ j - θ z₂ j| ≤ ℓ * ‖z₁ - z₂‖)
    (hs : 0 < ⟪s, zBar - zDag⟫) (hϑ_pos : 0 < ϑ)
    (hϑ_R2 : ∀ i ∈ dirPos (idxLt θ zDag zBar) θ zBar s,
      deriv (auxA V) (θ zBar i - θ zDag i) * ⟪s, gradient (fun w ↦ θ w i) zBar⟫ *
        ‖zBar - zDag‖ / ⟪s, zBar - zDag⟫ < ϑ)
    (hς_P2 : ∀ i ∈ dirPos (idxEq θ zDag zBar) θ zBar s,
      ς < ϑ / ‖zBar - zDag‖ * (⟪s, zBar - zDag⟫ / ⟪s, gradient (fun w ↦ θ w i) zBar⟫))
    (hς_Q2 : ∀ i ∈ dirPos (idxGt θ zDag zBar) θ zBar s,
      ς < ϑ / ‖zBar - zDag‖ * (⟪s, zBar - zDag⟫ / ⟪s, gradient (fun w ↦ θ w i) zBar⟫))
    (hc' : c' = 0 ∨ (0 < c' ∧ ∀ i ∈ dirNeg (idxGt θ zDag zBar) θ zBar s,
      ς < ϑ / (c' * ℓ * ‖zBar - zDag‖ ^ 2) *
        (⟪s, zBar - zDag⟫ / (-⟪s, gradient (fun w ↦ θ w i) zBar⟫)))) :
    IsDescentDirection (mogdf V ϑ θ zDag) zBar s :=
  isDescentDirection_mogdf_of_dirPos_bounds hV hzDag (basinHat_subset Ω θ zDag hzBar) hzBar.2.1
    hdiff hℓ_pos hℓ hs hϑ_pos hϑ_R2 hς_P2 hς_Q2 hc'

/-- Radial descent theorem: for any `zBar ∈ basinHat Ω θ zDag` (critical or non-critical), the
radial vector `zBar - zDag` is a simultaneous multi-objective descent direction for
`mogdf V ϑ θ zDag` under uniform gradient/diameter bounds on `ς` and `ϑ`. -/
theorem isDescentDirection_mogdf_radial {n m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {θ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {V : ℝ → ℝ} {ς τ c c' ℓ K M ϑ : ℝ}
    {zDag zBar : EuclideanSpace ℝ (Fin n)}
    (hV : IsShapingFunction V ς τ c c') (hzDag : zDag ∈ Ω) (hzBar : zBar ∈ basinHat Ω θ zDag)
    (hdiff : ∀ i, DifferentiableAt ℝ (fun w ↦ θ w i) zBar)
    (hℓ_pos : 0 < ℓ) (hℓ : ∀ j, ∀ z₁ ∈ Ω, ∀ z₂ ∈ Ω, |θ z₁ j - θ z₂ j| ≤ ℓ * ‖z₁ - z₂‖)
    (hK_pos : 0 < K) (hK : ∀ z₁ ∈ Ω, ∀ z₂ ∈ Ω, ‖z₁ - z₂‖ ≤ K)
    (hM_pos : 0 < M) (hM : ∀ j, ∀ z ∈ Ω, ‖gradient (fun w ↦ θ w j) z‖ ≤ M)
    (hϑ_pos : 0 < ϑ)
    (hϑ_I3 : ∀ j ∈ idxLt θ zDag zBar,
      deriv (auxA V) (θ zBar j - θ zDag j) * ⟪zBar - zDag, gradient (fun w ↦ θ w j) zBar⟫ *
        ‖zBar - zDag‖ / ⟪zBar - zDag, zBar - zDag⟫ < ϑ)
    (hς : (c' = 0 ∧ ς < min 1 (ϑ / M)) ∨
      (0 < c' ∧ ς < min 1 (min (ϑ / M) (ϑ / (c' * ℓ * K * M))))) :
    IsDescentDirection (mogdf V ϑ θ zDag) zBar (zBar - zDag) := by
  have hzBar_Ω : zBar ∈ Ω := basinHat_subset Ω θ zDag hzBar
  have hne : zBar ≠ zDag := hzBar.2.1
  have hnorm_pos : 0 < ‖zBar - zDag‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hs_eq : ⟪zBar - zDag, zBar - zDag⟫ = ‖zBar - zDag‖ ^ 2 :=
    real_inner_self_eq_norm_sq (zBar - zDag)
  have hs_pos : 0 < ⟪zBar - zDag, zBar - zDag⟫ := by
    rw [hs_eq]; exact sq_pos_of_pos hnorm_pos
  have hς_lt_M : ς < ϑ / M := by
    rcases hς with ⟨-, h⟩ | ⟨-, h⟩
    · exact lt_of_lt_of_le h (min_le_right _ _)
    · exact lt_of_lt_of_le h ((min_le_right _ _).trans (min_le_left _ _))
  have hpos_bound : ∀ i : Fin m, 0 < ⟪zBar - zDag, gradient (fun w ↦ θ w i) zBar⟫ →
      ς < ϑ / ‖zBar - zDag‖ *
        (⟪zBar - zDag, zBar - zDag⟫ / ⟪zBar - zDag, gradient (fun w ↦ θ w i) zBar⟫) := by
    intro i hgi_pos
    have hcs : ⟪zBar - zDag, gradient (fun w ↦ θ w i) zBar⟫ ≤
        ‖zBar - zDag‖ * ‖gradient (fun w ↦ θ w i) zBar‖ :=
      real_inner_le_norm _ _
    have hgi_le : ⟪zBar - zDag, gradient (fun w ↦ θ w i) zBar⟫ ≤ ‖zBar - zDag‖ * M :=
      hcs.trans (mul_le_mul_of_nonneg_left (hM i zBar hzBar_Ω) hnorm_pos.le)
    have hquot : ϑ / M ≤ ϑ / ‖zBar - zDag‖ *
        (⟪zBar - zDag, zBar - zDag⟫ / ⟪zBar - zDag, gradient (fun w ↦ θ w i) zBar⟫) := by
      rw [hs_eq, div_mul_div_comm, div_le_div_iff₀ hM_pos (mul_pos hnorm_pos hgi_pos)]
      have hmul := mul_le_mul_of_nonneg_left hgi_le (mul_pos hϑ_pos hnorm_pos).le
      nlinarith
    exact lt_of_lt_of_le hς_lt_M hquot
  refine isDescentDirection_mogdf_of_bounds hV hzDag hzBar_Ω hne hdiff hℓ_pos hℓ hs_pos hϑ_pos
    hϑ_I3 (fun i hi ↦ hpos_bound i (mem_dirPos_iff.mp hi).2)
    (fun i hi ↦ hpos_bound i (mem_dirPos_iff.mp hi).2) ?_
  rcases hς with ⟨hc'0, -⟩ | ⟨hc'_pos, hς_both⟩
  · exact Or.inl hc'0
  · refine Or.inr ⟨hc'_pos, fun i hi ↦ ?_⟩
    have hgi_neg : ⟪zBar - zDag, gradient (fun w ↦ θ w i) zBar⟫ < 0 := (mem_dirNeg_iff.mp hi).2
    have hneg_pos : 0 < -⟪zBar - zDag, gradient (fun w ↦ θ w i) zBar⟫ := neg_pos.mpr hgi_neg
    have hcs : -⟪zBar - zDag, gradient (fun w ↦ θ w i) zBar⟫ ≤
        ‖zBar - zDag‖ * ‖gradient (fun w ↦ θ w i) zBar‖ := by
      rw [← inner_neg_right]
      simpa only [norm_neg] using real_inner_le_norm (zBar - zDag) (-gradient (fun w ↦ θ w i) zBar)
    have hneg_le : -⟪zBar - zDag, gradient (fun w ↦ θ w i) zBar⟫ ≤ K * M := by
      calc -⟪zBar - zDag, gradient (fun w ↦ θ w i) zBar⟫
          ≤ ‖zBar - zDag‖ * ‖gradient (fun w ↦ θ w i) zBar‖ := hcs
        _ ≤ K * M :=
            mul_le_mul (hK zBar hzBar_Ω zDag hzDag) (hM i zBar hzBar_Ω) (norm_nonneg _) hK_pos.le
    have hς_lt_K : ς < ϑ / (c' * ℓ * K * M) :=
      lt_of_lt_of_le hς_both ((min_le_right _ _).trans (min_le_right _ _))
    have hden1_pos : 0 < c' * ℓ * K * M :=
      mul_pos (mul_pos (mul_pos hc'_pos hℓ_pos) hK_pos) hM_pos
    have hden2_pos : 0 < c' * ℓ * ‖zBar - zDag‖ ^ 2 :=
      mul_pos (mul_pos hc'_pos hℓ_pos) (sq_pos_of_pos hnorm_pos)
    have hquot : ϑ / (c' * ℓ * K * M) ≤
        ϑ / (c' * ℓ * ‖zBar - zDag‖ ^ 2) *
          (⟪zBar - zDag, zBar - zDag⟫ / (-⟪zBar - zDag, gradient (fun w ↦ θ w i) zBar⟫)) := by
      rw [hs_eq, div_mul_div_comm, div_le_div_iff₀ hden1_pos (mul_pos hden2_pos hneg_pos)]
      have hmul := mul_le_mul_of_nonneg_left hneg_le (mul_pos hϑ_pos hden2_pos).le
      nlinarith
    exact lt_of_lt_of_le hς_lt_K hquot

/-- Pure-`I₁` non-stationarity theorem: if `zBar ∈ Ω` (`zBar ≠ zDag`) satisfies
`∀ j, θ zBar j = θ zDag j` and is not Fritz John critical for `θ`, then `zBar` is not Fritz John
critical for `mogdf V ϑ θ zDag` whenever `ϑ > 0` and `ς < min 1 (ϑ / M)`. -/
theorem not_isFritzJohnCritical_mogdf_of_forall_eq {n m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {θ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {V : ℝ → ℝ} {ς τ c c' M ϑ : ℝ}
    {zDag zBar : EuclideanSpace ℝ (Fin n)}
    (hzBar : zBar ∈ Ω) (hne : zBar ≠ zDag) (heq : ∀ j, θ zBar j = θ zDag j)
    (hncrit : ¬ IsFritzJohnCritical θ zBar) (hV : IsShapingFunction V ς τ c c')
    (hdiff : ∀ j, DifferentiableAt ℝ (fun w ↦ θ w j) zBar)
    (hM_pos : 0 < M) (hM : ∀ j, ∀ z ∈ Ω, ‖gradient (fun w ↦ θ w j) z‖ ≤ M)
    (hϑ : 0 < ϑ) (hς : ς < min 1 (ϑ / M)) :
    ¬ IsFritzJohnCritical (mogdf V ϑ θ zDag) zBar := by
  intro hcritG
  obtain ⟨η, hη_nn, hη_ne, hsumG⟩ := isFritzJohnCritical_iff.mp hcritG
  have hsum_θ_ne : ∑ j, η j • gradient (fun w ↦ θ w j) zBar ≠ 0 := fun h0 ↦
    hncrit (isFritzJohnCritical_iff.mpr ⟨η, hη_nn, hη_ne, h0⟩)
  have hsum_θ_pos : 0 < ‖∑ j, η j • gradient (fun w ↦ θ w j) zBar‖ :=
    norm_pos_iff.mpr hsum_θ_ne
  obtain ⟨k₀, hk₀⟩ := Function.ne_iff.mp hη_ne
  have hk₀_pos : 0 < η k₀ := lt_of_le_of_ne (hη_nn k₀) (Ne.symm hk₀)
  let q : ℝ := ∑ j, η j
  have hq_pos : 0 < q := Finset.sum_pos' (fun j _ ↦ hη_nn j) ⟨k₀, Finset.mem_univ k₀, hk₀_pos⟩
  have hnorm_pos : 0 < ‖zBar - zDag‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hgrad_eq : ∀ j, gradient (fun w ↦ mogdf V ϑ θ zDag w j) zBar =
      ς • gradient (fun w ↦ θ w j) zBar - (ϑ / ‖zBar - zDag‖) • (zBar - zDag) := by
    intro j
    rw [gradient_mogdf_of_ne hne (hV.differentiableAt _) (hdiff j),
      sub_eq_zero.mpr (heq j), hV.deriv_auxA_zero]
  have hsum_expand :
      (∑ j, η j • gradient (fun w ↦ mogdf V ϑ θ zDag w j) zBar) =
        ς • (∑ j, η j • gradient (fun w ↦ θ w j) zBar) -
          (q * (ϑ / ‖zBar - zDag‖)) • (zBar - zDag) := by
    calc
      (∑ j, η j • gradient (fun w ↦ mogdf V ϑ θ zDag w j) zBar)
          = ∑ j, (η j • (ς • gradient (fun w ↦ θ w j) zBar) -
              η j • ((ϑ / ‖zBar - zDag‖) • (zBar - zDag))) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [hgrad_eq j, smul_sub]
      _ = (∑ j, ς • (η j • gradient (fun w ↦ θ w j) zBar)) -
            ∑ j, (η j * (ϑ / ‖zBar - zDag‖)) • (zBar - zDag) := by
            rw [Finset.sum_sub_distrib]
            congr 1
            · refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [smul_comm]
            · refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [smul_smul]
      _ = ς • (∑ j, η j • gradient (fun w ↦ θ w j) zBar) -
            (q * (ϑ / ‖zBar - zDag‖)) • (zBar - zDag) := by
            rw [← Finset.smul_sum, ← Finset.sum_smul, ← Finset.sum_mul]
  rw [hsum_expand, sub_eq_zero] at hsumG
  have hnorm_eq : ‖ς • (∑ j, η j • gradient (fun w ↦ θ w j) zBar)‖ =
      ‖(q * (ϑ / ‖zBar - zDag‖)) • (zBar - zDag)‖ := congrArg norm hsumG
  rw [norm_smul, Real.norm_of_nonneg hV.varsigma_pos.le,
    norm_smul, Real.norm_of_nonneg (mul_pos hq_pos (div_pos hϑ hnorm_pos)).le,
    mul_assoc, div_mul_cancel₀ _ hnorm_pos.ne'] at hnorm_eq
  have hsum_norm : ‖∑ j, η j • gradient (fun w ↦ θ w j) zBar‖ ≤ q * M := by
    calc ‖∑ j, η j • gradient (fun w ↦ θ w j) zBar‖
        ≤ ∑ j, ‖η j • gradient (fun w ↦ θ w j) zBar‖ := norm_sum_le _ _
      _ = ∑ j, η j * ‖gradient (fun w ↦ θ w j) zBar‖ := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [norm_smul, Real.norm_of_nonneg (hη_nn j)]
      _ ≤ ∑ j, η j * M :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hM j zBar hzBar) (hη_nn j)
      _ = q * M := by rw [← Finset.sum_mul]
  have hς_eq : ς = ϑ * q / ‖∑ j, η j • gradient (fun w ↦ θ w j) zBar‖ := by
    rw [eq_div_iff hsum_θ_pos.ne']
    linarith
  have hς_ge : ϑ / M ≤ ς := by
    rw [hς_eq, div_le_div_iff₀ hM_pos hsum_θ_pos]
    have hmul := mul_le_mul_of_nonneg_left hsum_norm hϑ.le
    linarith
  exact not_lt_of_ge hς_ge (lt_of_lt_of_le hς (min_le_right _ _))

/-- Satisfaction of Condition `(C2)`: under uniform gradient/diameter bounds on `ς` and uniform
`idxLt` radial bounds on `ϑ`, `mogdf V ϑ θ zDag` has no Fritz John critical points in
`basinHat Ω θ zDag`. -/
theorem not_isFritzJohnCritical_mogdf_on_basinHat {n m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {θ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {V : ℝ → ℝ} {ς τ c c' ℓ K M ϑ : ℝ}
    {zDag : EuclideanSpace ℝ (Fin n)}
    (hV : IsShapingFunction V ς τ c c') (hzDag : zDag ∈ Ω)
    (hdiff : ∀ z ∈ basinHat Ω θ zDag, ∀ i, DifferentiableAt ℝ (fun w ↦ θ w i) z)
    (hℓ_pos : 0 < ℓ) (hℓ : ∀ j, ∀ z₁ ∈ Ω, ∀ z₂ ∈ Ω, |θ z₁ j - θ z₂ j| ≤ ℓ * ‖z₁ - z₂‖)
    (hK_pos : 0 < K) (hK : ∀ z₁ ∈ Ω, ∀ z₂ ∈ Ω, ‖z₁ - z₂‖ ≤ K)
    (hM_pos : 0 < M) (hM : ∀ j, ∀ z ∈ Ω, ‖gradient (fun w ↦ θ w j) z‖ ≤ M)
    (hϑ_pos : 0 < ϑ)
    (hϑ_I3 : ∀ z ∈ basinHat Ω θ zDag, ∀ j ∈ idxLt θ zDag z,
      deriv (auxA V) (θ z j - θ zDag j) * ⟪z - zDag, gradient (fun w ↦ θ w j) z⟫ *
        ‖z - zDag‖ / ⟪z - zDag, z - zDag⟫ < ϑ)
    (hς : (c' = 0 ∧ ς < min 1 (ϑ / M)) ∨
      (0 < c' ∧ ς < min 1 (min (ϑ / M) (ϑ / (c' * ℓ * K * M))))) :
    ∀ z ∈ basinHat Ω θ zDag, ¬ IsFritzJohnCritical (mogdf V ϑ θ zDag) z := by
  intro z hz
  exact not_isFritzJohnCritical_of_isDescentDirection
    (isDescentDirection_mogdf_radial hV hzDag hz (hdiff z hz) hℓ_pos hℓ hK_pos hK hM_pos hM
      hϑ_pos (hϑ_I3 z hz) hς)

/-- Uniform high-penalty stationarity elimination: on compact `Ω` (`[NeZero n]`) with nonempty
interior and `C¹` Lipschitz objectives, for any shaping function `V`, there exists a finite
threshold `ϑ₀ > 0` such that `mogdf V ϑ θ zDag` admits no Fritz John critical points in
`basinHat Ω θ zDag` for every `ϑ > ϑ₀`. -/
theorem exists_vartheta_no_stationary_on_basinHat {n m : ℕ} [NeZero n]
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hcomp : IsCompact Ω) (hint : (interior Ω).Nonempty)
    {zDag : EuclideanSpace ℝ (Fin n)} (hzDag : zDag ∈ Ω)
    {θ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} (hC1 : ∀ j, ContDiff ℝ 1 (fun z ↦ θ z j))
    {ℓ : ℝ} (hℓ_pos : 0 < ℓ) (hℓ : ∀ j, ∀ z₁ ∈ Ω, ∀ z₂ ∈ Ω, |θ z₁ j - θ z₂ j| ≤ ℓ * ‖z₁ - z₂‖)
    {V : ℝ → ℝ} {ς τ c c' : ℝ} (hV : IsShapingFunction V ς τ c c') :
    ∃ ϑ₀ > 0, ∀ ϑ > ϑ₀, ∀ z ∈ basinHat Ω θ zDag, ¬ IsFritzJohnCritical (mogdf V ϑ θ zDag) z := by
  obtain ⟨K, hK_pos, -, hK⟩ := exists_diam_bound_of_compact_interior_nonempty hcomp hint
  obtain ⟨M, hM_pos, hM⟩ := exists_grad_bound_of_compact_contDiff hcomp hC1
  have hcont_dA : Continuous (deriv (auxA V)) := by
    have heq : deriv (auxA V) = fun y ↦ V y + y * deriv V y := by
      ext y; exact hV.deriv_auxA y
    rw [heq]
    exact hV.continuous.add (continuous_id.mul hV.continuous_deriv)
  choose B hB using fun j : Fin m ↦
    hcomp.bddAbove_image
      (hcont_dA.comp ((hC1 j).continuous.sub continuous_const)).abs.continuousOn
  let Cbar : ℝ := 1 + ∑ j : Fin m, max (B j) 0
  have hCbar_pos : 0 < Cbar :=
    add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun j _ ↦ le_max_right _ _)
  have hCbar_bound : ∀ j : Fin m, ∀ z ∈ Ω, |deriv (auxA V) (θ z j - θ zDag j)| ≤ Cbar := by
    intro j z hz
    have hzB : |deriv (auxA V) (θ z j - θ zDag j)| ≤ max (B j) 0 :=
      (hB j ⟨z, hz, rfl⟩).trans (le_max_left _ _)
    have hsum : max (B j) 0 ≤ ∑ k : Fin m, max (B k) 0 :=
      Finset.single_le_sum (fun k _ ↦ le_max_right (B k) 0) (Finset.mem_univ j)
    dsimp [Cbar]; linarith
  let ϑ₀ : ℝ := max (Cbar * M) (max (ς * M) (ς * (c' * ℓ * K * M)))
  have hϑ₀_pos : 0 < ϑ₀ := lt_of_lt_of_le (mul_pos hCbar_pos hM_pos) (le_max_left _ _)
  refine ⟨ϑ₀, hϑ₀_pos, fun ϑ hϑ z hz ↦ ?_⟩
  have hϑ_pos : 0 < ϑ := hϑ₀_pos.trans hϑ
  have hϑ_gt_CM : Cbar * M < ϑ := (le_max_left _ _).trans_lt hϑ
  have hϑ_gt_ςM : ς * M < ϑ := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hϑ
  have hϑ_gt_ςc : ς * (c' * ℓ * K * M) < ϑ :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hϑ
  have hς_lt_M : ς < ϑ / M := (lt_div_iff₀ hM_pos).mpr hϑ_gt_ςM
  have hς_cond : (c' = 0 ∧ ς < min 1 (ϑ / M)) ∨
      (0 < c' ∧ ς < min 1 (min (ϑ / M) (ϑ / (c' * ℓ * K * M)))) := by
    rcases hV.cPrime_nonneg.eq_or_lt with hc'0 | hc'_pos
    · exact Or.inl ⟨hc'0.symm, lt_min hV.varsigma_lt_one hς_lt_M⟩
    · have hden_pos : 0 < c' * ℓ * K * M :=
        mul_pos (mul_pos (mul_pos hc'_pos hℓ_pos) hK_pos) hM_pos
      have hς_lt_c : ς < ϑ / (c' * ℓ * K * M) := (lt_div_iff₀ hden_pos).mpr hϑ_gt_ςc
      exact Or.inr ⟨hc'_pos, lt_min hV.varsigma_lt_one (lt_min hς_lt_M hς_lt_c)⟩
  have hdiff_all : ∀ w ∈ basinHat Ω θ zDag, ∀ i, DifferentiableAt ℝ (fun u ↦ θ u i) w :=
    fun w _ i ↦ (hC1 i).differentiable one_ne_zero w
  refine not_isFritzJohnCritical_mogdf_on_basinHat hV hzDag hdiff_all hℓ_pos hℓ hK_pos hK
    hM_pos hM hϑ_pos ?_ hς_cond z hz
  intro w hw j hj3
  have hw_Ω : w ∈ Ω := basinHat_subset Ω θ zDag hw
  have hnorm_pos : 0 < ‖w - zDag‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hw.2.1)
  have hy_neg : θ w j - θ zDag j < 0 := sub_neg.mpr (mem_idxLt_iff.mp hj3)
  have hd_pos : 0 < deriv (auxA V) (θ w j - θ zDag j) := hV.deriv_auxA_pos_of_neg hy_neg
  have hd_le : deriv (auxA V) (θ w j - θ zDag j) ≤ Cbar :=
    (le_abs_self _).trans (hCbar_bound j w hw_Ω)
  have hcs : ⟪w - zDag, gradient (fun u ↦ θ u j) w⟫ ≤ ‖w - zDag‖ * M :=
    (real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (hM j w hw_Ω) hnorm_pos.le)
  have hsq : ⟪w - zDag, w - zDag⟫ = ‖w - zDag‖ ^ 2 := real_inner_self_eq_norm_sq (w - zDag)
  rw [hsq]
  have hquot_le :
      deriv (auxA V) (θ w j - θ zDag j) * ⟪w - zDag, gradient (fun u ↦ θ u j) w⟫ *
        ‖w - zDag‖ / ‖w - zDag‖ ^ 2 ≤ Cbar * M := by
    rw [div_le_iff₀ (sq_pos_of_pos hnorm_pos)]
    have h1 : deriv (auxA V) (θ w j - θ zDag j) * ⟪w - zDag, gradient (fun u ↦ θ u j) w⟫ ≤
        Cbar * (‖w - zDag‖ * M) := by
      rcases le_or_gt ⟪w - zDag, gradient (fun u ↦ θ u j) w⟫ 0 with hle0 | hgt0
      · exact (mul_nonpos_of_nonneg_of_nonpos hd_pos.le hle0).trans
          (mul_nonneg hCbar_pos.le (mul_nonneg hnorm_pos.le hM_pos.le))
      · exact mul_le_mul hd_le hcs hgt0.le hCbar_pos.le
    have h2 := mul_le_mul_of_nonneg_right h1 hnorm_pos.le
    nlinarith
  exact hquot_le.trans_lt hϑ_gt_CM

end ConditionC2

/-! ### Satisfaction of Condition `(C3)` and joint parameter synthesis -/

section ConditionC3AndSynthesis

private lemma continuousOn_finset_sup' {α ι : Type*} [TopologicalSpace α] {Ω : Set α}
    (s : Finset ι) (hs : s.Nonempty) (f : ι → α → ℝ)
    (hf : ∀ j ∈ s, ContinuousOn (f j) Ω) :
    ContinuousOn (fun z ↦ s.sup' hs fun j ↦ f j z) Ω := by
  classical
  induction s using Finset.induction_on with
  | empty => exact False.elim (Finset.not_nonempty_empty hs)
  | insert a s _ ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs_ne
    · simpa using hf a (Finset.mem_singleton_self a)
    · have hmax : (fun z ↦ (insert a s).sup' hs fun j ↦ f j z) =
          fun z ↦ max (f a z) (s.sup' hs_ne fun j ↦ f j z) := by
        ext z
        exact Finset.sup'_insert hs_ne (fun j ↦ f j z)
      rw [hmax]
      exact (hf a (Finset.mem_insert_self a s)).sup
        (ih hs_ne fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma compact_sublevel_closedBall_diff_open {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {zDag2 : EuclideanSpace ℝ (Fin n)}
    {ε δ δ₀ : ℝ} {Φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hε_pos : 0 < ε) (hδ_pos : 0 < δ) (hδ_lt_δ₀ : δ < δ₀)
    (hcball_int : Metric.closedBall zDag2 ε ⊆ interior Ω)
    (hΦ_cont_Ω : ContinuousOn Φ Ω) (hΦ_self : Φ zDag2 = 0)
    (hsph_min : ∀ z ∈ Metric.sphere zDag2 ε, δ₀ ≤ Φ z) :
    let L := {z ∈ Metric.closedBall zDag2 ε | Φ z ≤ δ}
    let B := {z ∈ Metric.closedBall zDag2 ε | Φ z = δ}
    zDag2 ∈ L ∧ L ⊆ Metric.ball zDag2 ε ∧ IsCompact L ∧
      L \ B = {z ∈ Metric.ball zDag2 ε | Φ z < δ} ∧ IsOpen (L \ B) := by
  intro L B
  have hΦ_cont_cball : ContinuousOn Φ (Metric.closedBall zDag2 ε) :=
    hΦ_cont_Ω.mono (hcball_int.trans interior_subset)
  have hzDag2_L : zDag2 ∈ L :=
    ⟨Metric.mem_closedBall_self hε_pos.le, by rw [hΦ_self]; exact hδ_pos.le⟩
  have hL_sub_ball : L ⊆ Metric.ball zDag2 ε := by
    rintro z ⟨hz_cb, hz_le⟩
    rw [Metric.mem_closedBall] at hz_cb
    rcases hz_cb.lt_or_eq with hlt | heq
    · exact Metric.mem_ball.mpr hlt
    · exact False.elim (by linarith [hsph_min z (Metric.mem_sphere.mpr heq)])
  have hL_comp : IsCompact L := by
    obtain ⟨C, hC_closed, hC_eq⟩ :=
      continuousOn_iff_isClosed.mp hΦ_cont_cball (Set.Iic δ) isClosed_Iic
    have hL_eq : L = C ∩ Metric.closedBall zDag2 ε := by
      ext z
      have hmem := Set.ext_iff.mp hC_eq z
      simp only [L, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic] at hmem ⊢
      exact ⟨fun ⟨hz_cb, hz_le⟩ ↦ hmem.mp ⟨hz_le, hz_cb⟩,
        fun hzC ↦ ⟨hzC.2, (hmem.mpr hzC).1⟩⟩
    rw [hL_eq]
    exact (isCompact_closedBall zDag2 ε).of_isClosed_subset
      (hC_closed.inter Metric.isClosed_closedBall) Set.inter_subset_right
  have hLB_eq : L \ B = {z ∈ Metric.ball zDag2 ε | Φ z < δ} := by
    ext z
    exact ⟨fun ⟨hzL, hzB⟩ ↦ ⟨hL_sub_ball hzL, lt_of_le_of_ne hzL.2 fun heq ↦ hzB ⟨hzL.1, heq⟩⟩,
      fun ⟨hz_ball, hlt_δ⟩ ↦
        ⟨⟨Metric.ball_subset_closedBall hz_ball, hlt_δ.le⟩, fun hzB ↦ hlt_δ.ne hzB.2⟩⟩
  have hLB_open : IsOpen (L \ B) := by
    rw [hLB_eq, isOpen_iff_mem_nhds]
    rintro z ⟨hz_ball, hlt_δ⟩
    have hz_int : z ∈ interior Ω := hcball_int (Metric.ball_subset_closedBall hz_ball)
    have hΦ_contAt : ContinuousAt Φ z :=
      hΦ_cont_Ω.continuousAt (mem_interior_iff_mem_nhds.mp hz_int)
    exact Filter.inter_mem (Metric.isOpen_ball.mem_nhds hz_ball)
      (hΦ_contAt.eventually (Iio_mem_nhds hlt_δ))
  exact ⟨hzDag2_L, hL_sub_ball, hL_comp, hLB_eq, hLB_open⟩

/-- Auxiliary `V`-independent superior-basin escape lemma: the radius `ε > 0` and penalty threshold
`ϑ₀ > 0` depend only on `(Ω, θ, τ, zDag, zDag2)`, uniformly across all shaping functions
`IsShapingFunction V ς τ c c'`. -/
private lemma exists_radius_vartheta_c3_uniform {n m : ℕ} [NeZero n] [NeZero m]
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hcomp : IsCompact Ω) (hint : (interior Ω).Nonempty)
    {θ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} (hcont : ∀ j, ContinuousOn (fun z ↦ θ z j) Ω)
    {τ : ℝ} (htau : IsCoordGapTau Ω θ τ)
    {zDag zDag2 : EuclideanSpace ℝ (Fin n)}
    (hzDag : Multiobjective.IsLocallyWeaklyEfficient Ω θ zDag)
    (hzDag2_int : zDag2 ∈ interior Ω)
    (hzDag2 : IsStrictLocallyWeaklyEfficient Ω θ zDag2)
    (hdom : Multiobjective.StronglyDominates (θ zDag2) (θ zDag)) :
    ∃ ε > 0, ∃ ϑ₀ > 0,
      Metric.ball zDag2 ε ⊆ Ω ∧
      (∀ z ∈ Metric.ball zDag2 ε, Multiobjective.StronglyDominates (θ z) (θ zDag)) ∧
      ∀ {V : ℝ → ℝ} {ς c c' : ℝ}, IsShapingFunction V ς τ c c' →
        ∀ ϑ : ℝ, 0 < ϑ → ϑ < ϑ₀ →
          ∃ z' ∈ Metric.ball zDag2 ε,
            Multiobjective.IsLocallyWeaklyEfficient Ω (mogdf V ϑ θ zDag) z' ∧
            ∀ j, θ z' j < θ zDag j - τ := by
  obtain ⟨K, hK_pos, -, hK⟩ := exists_diam_bound_of_compact_interior_nonempty hcomp hint
  have hgap : ∀ j : Fin m, θ zDag2 j < θ zDag j - τ :=
    fun j ↦ htau.lt_sub_of_lt hzDag hzDag2.isLocallyWeaklyEfficient (hdom j)
  obtain ⟨r₁, hr₁, -, hS₁⟩ :=
    (isStrictLocallyWeaklyEfficient_interior_iff hzDag2_int).mp hzDag2
  obtain ⟨r₂, hr₂, hball₂⟩ := Metric.isOpen_iff.mp isOpen_interior zDag2 hzDag2_int
  have hnhds_Ω : Ω ∈ 𝓝 zDag2 := mem_interior_iff_mem_nhds.mp hzDag2_int
  have hev_dom : ∀ᶠ z in 𝓝 zDag2, ∀ j : Fin m, θ z j < θ zDag j :=
    eventually_all.mpr fun j ↦ ((hcont j).continuousAt hnhds_Ω).eventually (Iio_mem_nhds (hdom j))
  obtain ⟨r₃, hr₃, hball₃⟩ := Metric.mem_nhds_iff.mp hev_dom
  let ε : ℝ := min (min r₁ r₂) r₃ / 2
  have hmin_pos : 0 < min (min r₁ r₂) r₃ := lt_min (lt_min hr₁ hr₂) hr₃
  have hε_pos : 0 < ε := half_pos hmin_pos
  have hε_lt_min : ε < min (min r₁ r₂) r₃ := half_lt_self hmin_pos
  have hε_lt_r₁ : ε < r₁ := hε_lt_min.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hε_lt_r₂ : ε < r₂ := hε_lt_min.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hε_lt_r₃ : ε < r₃ := hε_lt_min.trans_le (min_le_right _ _)
  have hcball_int : Metric.closedBall zDag2 ε ⊆ interior Ω :=
    (Metric.closedBall_subset_ball hε_lt_r₂).trans hball₂
  have hcball_Ω : Metric.closedBall zDag2 ε ⊆ Ω := hcball_int.trans interior_subset
  have hball_Ω : Metric.ball zDag2 ε ⊆ Ω := Metric.ball_subset_closedBall.trans hcball_Ω
  have hcball_strict : ∀ z ∈ Metric.closedBall zDag2 ε, z ≠ zDag2 → ∃ j, θ zDag2 j < θ z j :=
    fun z hz hne ↦ hS₁.exists_lt (Metric.closedBall_subset_ball hε_lt_r₁ hz) hne
  have hball_dom : ∀ z ∈ Metric.ball zDag2 ε, Multiobjective.StronglyDominates (θ z) (θ zDag) :=
    fun z hz ↦ Multiobjective.stronglyDominates_iff.mpr
      (hball₃ (Metric.ball_subset_ball hε_lt_r₃.le hz))
  have huniv_ne : (Finset.univ : Finset (Fin m)).Nonempty := Finset.univ_nonempty
  let Φ : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun z ↦ Finset.univ.sup' huniv_ne fun j ↦ θ z j - θ zDag2 j
  have hΦ_cont_Ω : ContinuousOn Φ Ω :=
    continuousOn_finset_sup' Finset.univ huniv_ne (fun j z ↦ θ z j - θ zDag2 j)
      fun j _ ↦ (hcont j).sub continuousOn_const
  have hΦ_self : Φ zDag2 = 0 := by simp [Φ]
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, NeZero.pos n⟩ 1
  let zSph : EuclideanSpace ℝ (Fin n) := zDag2 + ε • e₀
  have hzSph_mem : zSph ∈ Metric.sphere zDag2 ε := by
    rw [Metric.mem_sphere, dist_eq_norm, show zSph - zDag2 = ε • e₀ by dsimp [zSph]; abel,
      norm_smul, Real.norm_of_nonneg hε_pos.le, show ‖e₀‖ = 1 by simp [e₀], mul_one]
  obtain ⟨zMinSph, hzMinSph_mem, hzMinSph_min⟩ :=
    (isCompact_sphere zDag2 ε).exists_isMinOn ⟨zSph, hzSph_mem⟩
      ((hΦ_cont_Ω.mono hcball_Ω).mono Metric.sphere_subset_closedBall)
  have hzMinSph_ne : zMinSph ≠ zDag2 := fun heq ↦ by
    have hd : dist zMinSph zDag2 = ε := Metric.mem_sphere.mp hzMinSph_mem
    rw [heq, dist_self] at hd; linarith
  obtain ⟨j₀, hj₀⟩ := hcball_strict zMinSph (Metric.sphere_subset_closedBall hzMinSph_mem)
    hzMinSph_ne
  let δ₀ : ℝ := Φ zMinSph
  have hδ₀_pos : 0 < δ₀ :=
    (sub_pos.mpr hj₀).trans_le
      (Finset.le_sup' (fun j ↦ θ zMinSph j - θ zDag2 j) (Finset.mem_univ j₀))
  let gapMin : ℝ := Finset.univ.inf' huniv_ne fun j ↦ θ zDag j - τ - θ zDag2 j
  have hgapMin_pos : 0 < gapMin :=
    (Finset.lt_inf'_iff huniv_ne).mpr fun j _ ↦ sub_pos.mpr (hgap j)
  let δ : ℝ := min (δ₀ / 2) (gapMin / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hδ₀_pos) (half_pos hgapMin_pos)
  have hδ_lt_δ₀ : δ < δ₀ := (min_le_left _ _).trans_lt (half_lt_self hδ₀_pos)
  have hδ_le_gap : ∀ j : Fin m, θ zDag2 j + δ ≤ θ zDag j - τ := fun j ↦ by
    have h1 : δ ≤ gapMin := (min_le_right _ _).trans (half_lt_self hgapMin_pos).le
    have h2 : gapMin ≤ θ zDag j - τ - θ zDag2 j :=
      Finset.inf'_le (fun k ↦ θ zDag k - τ - θ zDag2 k) (Finset.mem_univ j)
    linarith
  obtain ⟨hzDag2_L, hL_sub_ball, hL_comp, hLB_eq, hLB_open⟩ :=
    compact_sublevel_closedBall_diff_open hε_pos hδ_pos hδ_lt_δ₀ hcball_int hΦ_cont_Ω hΦ_self
      hzMinSph_min
  let L : Set (EuclideanSpace ℝ (Fin n)) := {z ∈ Metric.closedBall zDag2 ε | Φ z ≤ δ}
  let B : Set (EuclideanSpace ℝ (Fin n)) := {z ∈ Metric.closedBall zDag2 ε | Φ z = δ}
  let ϑ₀ : ℝ := δ / K
  refine ⟨ε, hε_pos, ϑ₀, div_pos hδ_pos hK_pos, hball_Ω, hball_dom, ?_⟩
  intro V ς c c' hV ϑ hϑ_pos hϑ_lt
  let Ψ : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun z ↦ Finset.univ.sup' huniv_ne fun j ↦
      mogdf V ϑ θ zDag z j - mogdf V ϑ θ zDag zDag2 j
  have hcont_Ψ : ContinuousOn Ψ Ω :=
    continuousOn_finset_sup' Finset.univ huniv_ne
      (fun j z ↦ mogdf V ϑ θ zDag z j - mogdf V ϑ θ zDag zDag2 j)
      fun j _ ↦ (continuousOn_mogdf hV.continuous (hcont j) zDag).sub continuousOn_const
  obtain ⟨z', hz'L, hz'_min⟩ :=
    hL_comp.exists_isMinOn ⟨zDag2, hzDag2_L⟩ (hcont_Ψ.mono (hL_sub_ball.trans hball_Ω))
  have hΨ_z'_le : Ψ z' ≤ 0 := (hz'_min hzDag2_L).trans (by simp [Ψ])
  have hB_pos : ∀ zBar ∈ B, 0 < Ψ zBar := by
    rintro zBar ⟨hzBar_cb, hzBar_Φ⟩
    obtain ⟨j, -, hj_eq⟩ :=
      Finset.exists_mem_eq_sup' huniv_ne (fun k ↦ θ zBar k - θ zDag2 k)
    have hθ_eq : θ zBar j = θ zDag2 j + δ := by linarith
    have hy1_lt_y2 : θ zDag2 j - θ zDag j < θ zBar j - θ zDag j := by linarith
    have hy2_le_tau : θ zBar j - θ zDag j ≤ -τ := by linarith [hδ_le_gap j]
    have hA_diff : δ < auxA V (θ zBar j - θ zDag j) - auxA V (θ zDag2 j - θ zDag j) := by
      have h := (hV.sub_lt_auxA_sub_of_le_neg_tau hy1_lt_y2 hy2_le_tau).2
      have hsub_eq : (θ zBar j - θ zDag j) - (θ zDag2 j - θ zDag j) = δ := by linarith
      rwa [hsub_eq] at h
    have hmog_pos : 0 < mogdf V ϑ θ zDag zBar j - mogdf V ϑ θ zDag zDag2 j := by
      rw [mogdf_def, mogdf_def]
      rcases le_or_gt ‖zBar - zDag‖ ‖zDag2 - zDag‖ with hnorm_le | hnorm_gt
      · linarith [mul_le_mul_of_nonneg_left hnorm_le hϑ_pos.le]
      · have hdiff_le : ‖zBar - zDag‖ - ‖zDag2 - zDag‖ ≤ K := by
          linarith [hK zBar (hcball_Ω hzBar_cb) zDag hzDag.mem, norm_nonneg (zDag2 - zDag)]
        have hpen_lt : ϑ * (‖zBar - zDag‖ - ‖zDag2 - zDag‖) < δ :=
          (mul_le_mul_of_nonneg_left hdiff_le hϑ_pos.le).trans_lt ((lt_div_iff₀ hK_pos).mp hϑ_lt)
        linarith
    exact hmog_pos.trans_le
      (Finset.le_sup' (fun k ↦ mogdf V ϑ θ zDag zBar k - mogdf V ϑ θ zDag zDag2 k)
        (Finset.mem_univ j))
  have hz'_LB : z' ∈ L \ B := ⟨hz'L, fun hz'B ↦ not_lt_of_ge hΨ_z'_le (hB_pos z' hz'B)⟩
  obtain ⟨hz'_ball, hΦ_z'_lt⟩ := Set.ext_iff.mp hLB_eq z' |>.mp hz'_LB
  refine ⟨z', hz'_ball, ?_, fun j ↦ ?_⟩
  · refine ⟨hball_Ω hz'_ball, L \ B, hLB_open.mem_nhds hz'_LB, ?_⟩
    refine Multiobjective.isWeaklyEfficient_iff.mpr
      ⟨⟨hball_Ω hz'_ball, hz'_LB⟩, fun z ⟨_, hzLB⟩ hdom_mog ↦ ?_⟩
    have hΨ_lt : Ψ z < Ψ z' := by
      refine (Finset.sup'_lt_iff huniv_ne).mpr fun j _ ↦ ?_
      have hj_le : mogdf V ϑ θ zDag z' j - mogdf V ϑ θ zDag zDag2 j ≤ Ψ z' :=
        Finset.le_sup' (fun k ↦ mogdf V ϑ θ zDag z' k - mogdf V ϑ θ zDag zDag2 k)
          (Finset.mem_univ j)
      linarith [hdom_mog j]
    exact not_lt_of_ge (hz'_min hzLB.1) hΨ_lt
  · linarith [Finset.le_sup' (fun k ↦ θ z' k - θ zDag2 k) (Finset.mem_univ j), hδ_le_gap j]

/-- Satisfaction of Condition `(C3)`: near any interior strict locally weakly efficient solution
`zDag2 ∈ interior Ω` whose objective vector strongly dominates `θ zDag`, there exist a radius
`ε > 0` and penalty threshold `ϑ₀ > 0` such that `Metric.ball zDag2 ε ⊆ Ω`, every point in the ball
strongly dominates `θ zDag`, and for every `0 < ϑ < ϑ₀`, `mogdf V ϑ θ zDag` admits a locally weakly
efficient solution `z' ∈ Metric.ball zDag2 ε` on `Ω` satisfying `∀ j, θ z' j < θ zDag j - τ`. -/
theorem exists_localWeaklyEfficient_mogdf_near_better {n m : ℕ} [NeZero n] [NeZero m]
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hcomp : IsCompact Ω) (hint : (interior Ω).Nonempty)
    {θ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} (hcont : ∀ j, ContinuousOn (fun z ↦ θ z j) Ω)
    {V : ℝ → ℝ} {ς τ c c' : ℝ} (hV : IsShapingFunction V ς τ c c')
    (htau : IsCoordGapTau Ω θ τ)
    {zDag zDag2 : EuclideanSpace ℝ (Fin n)}
    (hzDag : Multiobjective.IsLocallyWeaklyEfficient Ω θ zDag)
    (hzDag2_int : zDag2 ∈ interior Ω)
    (hzDag2 : IsStrictLocallyWeaklyEfficient Ω θ zDag2)
    (hdom : Multiobjective.StronglyDominates (θ zDag2) (θ zDag)) :
    ∃ ε > 0, ∃ ϑ₀ > 0,
      Metric.ball zDag2 ε ⊆ Ω ∧
      (∀ z ∈ Metric.ball zDag2 ε, Multiobjective.StronglyDominates (θ z) (θ zDag)) ∧
      ∀ ϑ : ℝ, 0 < ϑ → ϑ < ϑ₀ →
        ∃ z' ∈ Metric.ball zDag2 ε,
          Multiobjective.IsLocallyWeaklyEfficient Ω (mogdf V ϑ θ zDag) z' ∧
          ∀ j, θ z' j < θ zDag j - τ := by
  obtain ⟨ε, hε_pos, ϑ₀, hϑ₀_pos, hball_Ω, hball_dom, hC3⟩ :=
    exists_radius_vartheta_c3_uniform hcomp hint hcont htau hzDag hzDag2_int hzDag2 hdom
  exact ⟨ε, hε_pos, ϑ₀, hϑ₀_pos, hball_Ω, hball_dom, fun ϑ hϑ_pos hϑ_lt ↦ hC3 hV ϑ hϑ_pos hϑ_lt⟩

/-- Joint parameter synthesis for `expShaping`: under compactness of `Ω`, nonempty interior, `C¹`
Lipschitz objectives, finiteness of the superior interior strict locally weakly efficient set,
mutual comonotonicity `∀ j₀, Multiobjective.IsComonotoneOn Ω θ j₀` (so `idxLt θ zDag z = ∅` across
`basinHat Ω θ zDag`), and coordinatewise gap parameter `IsCoordGapTau Ω θ τ` (guaranteed by
`exists_isCoordGapTau_of_finite` whenever `(localWeakEffValues Ω θ).Finite`), there exist parameters
`ϑ > 0` and `ς ∈ Set.Ioo 0 1` such that `mogdf (expShaping c τ ς) ϑ θ zDag` satisfies
`IsMOGDFStrict`. -/
theorem exists_params_isMOGDFStrict_expShaping_of_comonotone {n m : ℕ} [NeZero n] [NeZero m]
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hcomp : IsCompact Ω) (hint : (interior Ω).Nonempty)
    {θ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} (hC1 : ∀ j, ContDiff ℝ 1 (fun z ↦ θ z j))
    {ℓ : ℝ} (hℓ_pos : 0 < ℓ) (hℓ : ∀ j, ∀ z₁ ∈ Ω, ∀ z₂ ∈ Ω, |θ z₁ j - θ z₂ j| ≤ ℓ * ‖z₁ - z₂‖)
    {zDag : EuclideanSpace ℝ (Fin n)}
    (hfin_sup : {z ∈ interior Ω |
      IsStrictLocallyWeaklyEfficient Ω θ z ∧
        Multiobjective.StronglyDominates (θ z) (θ zDag)}.Finite)
    (hcomo : ∀ j₀, Multiobjective.IsComonotoneOn Ω θ j₀)
    (hzDag_int : zDag ∈ interior Ω) (hzDag : Multiobjective.IsLocallyWeaklyEfficient Ω θ zDag)
    {c τ : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (htau : IsCoordGapTau Ω θ τ) :
    ∃ ϑ > 0, ∃ ς ∈ Set.Ioo (0 : ℝ) 1,
      IsMOGDFStrict Ω θ zDag (mogdf (expShaping c τ ς) ϑ θ zDag) := by
  classical
  obtain ⟨K, hK_pos, -, hK⟩ := exists_diam_bound_of_compact_interior_nonempty hcomp hint
  obtain ⟨M, hM_pos, hM⟩ := exists_grad_bound_of_compact_contDiff hcomp hC1
  have hcont : ∀ j, ContinuousOn (fun z ↦ θ z j) Ω := fun j ↦ (hC1 j).continuous.continuousOn
  let S : Set (EuclideanSpace ℝ (Fin n)) :=
    {z ∈ interior Ω | IsStrictLocallyWeaklyEfficient Ω θ z ∧
      Multiobjective.StronglyDominates (θ z) (θ zDag)}
  choose εf hεf_pos ϑf hϑf_pos hballf_Ω hballf_dom hC3f using
    fun z : S ↦ exists_radius_vartheta_c3_uniform hcomp hint hcont htau hzDag
      z.2.1 z.2.2.1 z.2.2.2
  let instFintypeS : Fintype S := hfin_sup.fintype
  have hϑ_exists : ∃ ϑ > 0, ∀ z : S, ϑ < ϑf z := by
    by_cases hS : (Finset.univ : Finset S).Nonempty
    · let ϑMin : ℝ := (Finset.univ : Finset S).inf' hS ϑf
      have hϑMin_pos : 0 < ϑMin := (Finset.lt_inf'_iff hS).mpr fun z _ ↦ hϑf_pos z
      exact ⟨ϑMin / 2, half_pos hϑMin_pos, fun z ↦
        (half_lt_self hϑMin_pos).trans_le (Finset.inf'_le ϑf (Finset.mem_univ z))⟩
    · exact ⟨1, one_pos, fun z ↦ False.elim (hS ⟨z, Finset.mem_univ z⟩)⟩
  obtain ⟨ϑ, hϑ_pos, hϑ_lt_all⟩ := hϑ_exists
  have htol_pos : 0 < ϑ / (ℓ * K * M) :=
    div_pos hϑ_pos (mul_pos (mul_pos hℓ_pos hK_pos) hM_pos)
  have hς_cap_pos : 0 < min 1 (min (ϑ / ℓ) (ϑ / M)) :=
    lt_min one_pos (lt_min (div_pos hϑ_pos hℓ_pos) (div_pos hϑ_pos hM_pos))
  have hlim_prod := tendsto_mul_expShapingCPrime_nhdsGT_zero hc0 hc1 htau.pos
  have hev : ∀ᶠ ς in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      0 < ς ∧ ς < min 1 (min (ϑ / ℓ) (ϑ / M)) ∧
        ς * expShapingCPrime c τ ς < ϑ / (ℓ * K * M) := by
    filter_upwards [Ioo_mem_nhdsGT hς_cap_pos,
      hlim_prod.eventually (Iio_mem_nhds htol_pos)] with ς hς hprod
    exact ⟨hς.1, hς.2, hprod⟩
  obtain ⟨ς, hς_pos, hς_lt_cap, hς_prod⟩ := hev.exists
  have hς_lt_one : ς < 1 := hς_lt_cap.trans_le (min_le_left _ _)
  have hς_lt_ℓ : ς < ϑ / ℓ := hς_lt_cap.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hς_lt_M : ς < ϑ / M := hς_lt_cap.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hV : IsShapingFunction (expShaping c τ ς) ς τ c (expShapingCPrime c τ ς) :=
    isShapingFunction_expShaping hc0 hc1 htau.pos hς_pos hς_lt_one
  have hc'_pos : 0 < expShapingCPrime c τ ς :=
    expShapingCPrime_pos hc0 hc1 htau.pos hς_pos hς_lt_one
  have hς_lt_c : ς < ϑ / (expShapingCPrime c τ ς * ℓ * K * M) := by
    have hden_pos : 0 < expShapingCPrime c τ ς * ℓ * K * M :=
      mul_pos (mul_pos (mul_pos hc'_pos hℓ_pos) hK_pos) hM_pos
    rw [lt_div_iff₀ hden_pos]
    have hmul : (ς * expShapingCPrime c τ ς) * (ℓ * K * M) < ϑ :=
      (lt_div_iff₀ (mul_pos (mul_pos hℓ_pos hK_pos) hM_pos)).mp hς_prod
    linarith
  refine ⟨ϑ, hϑ_pos, ς, ⟨hς_pos, hς_lt_one⟩, isMOGDFStrict_iff.mpr ⟨?_, ?_, ?_⟩⟩
  · exact isLocallyWeaklyEfficient_neg_mogdf hzDag_int hzDag hV hℓ_pos hℓ
      (lt_min hς_lt_one hς_lt_ℓ)
  · have hdiff_all : ∀ z ∈ basinHat Ω θ zDag, ∀ i, DifferentiableAt ℝ (fun w ↦ θ w i) z :=
      fun z _ i ↦ (hC1 i).differentiable one_ne_zero z
    refine not_isFritzJohnCritical_mogdf_on_basinHat hV (interior_subset hzDag_int) hdiff_all
      hℓ_pos hℓ hK_pos hK hM_pos hM hϑ_pos ?_
      (Or.inr ⟨hc'_pos, lt_min hς_lt_one (lt_min hς_lt_M hς_lt_c)⟩)
    intro z hz j hj3
    exfalso
    have hz_Ω : z ∈ Ω := basinHat_subset Ω θ zDag hz
    have hzDag_Ω : zDag ∈ Ω := interior_subset hzDag_int
    obtain ⟨j₁, hj₁⟩ := (mem_basinHat_iff.mp hz).2.2
    exact not_lt_of_ge
      ((Multiobjective.isComonotoneOn_iff.mp (hcomo j₁)) zDag hzDag_Ω z hz_Ω hj₁ j)
      (mem_idxLt_iff.mp hj3)
  · intro zDag2 hz2_int hz2_strict hz2_dom
    let zS : S := ⟨zDag2, hz2_int, hz2_strict, hz2_dom⟩
    obtain ⟨z', hz'_ball, hz'_eff, -⟩ := hC3f zS hV ϑ hϑ_pos (hϑ_lt_all zS)
    exact ⟨εf zS, hεf_pos zS, hballf_Ω zS, hballf_dom zS, z', hz'_ball, hz'_eff⟩

/-- Joint `(τ, ϑ, ς)` synthesis for `expShaping` from finiteness of `localWeakEffValues Ω θ`
without pre-selecting `τ`. -/
theorem exists_tau_params_isMOGDFStrict_expShaping_of_comonotone {n m : ℕ} [NeZero n] [NeZero m]
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hcomp : IsCompact Ω) (hint : (interior Ω).Nonempty)
    {θ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} (hC1 : ∀ j, ContDiff ℝ 1 (fun z ↦ θ z j))
    {ℓ : ℝ} (hℓ_pos : 0 < ℓ) (hℓ : ∀ j, ∀ z₁ ∈ Ω, ∀ z₂ ∈ Ω, |θ z₁ j - θ z₂ j| ≤ ℓ * ‖z₁ - z₂‖)
    (hfin_val : (localWeakEffValues Ω θ).Finite)
    {zDag : EuclideanSpace ℝ (Fin n)}
    (hfin_sup : {z ∈ interior Ω |
      IsStrictLocallyWeaklyEfficient Ω θ z ∧
        Multiobjective.StronglyDominates (θ z) (θ zDag)}.Finite)
    (hcomo : ∀ j₀, Multiobjective.IsComonotoneOn Ω θ j₀)
    (hzDag_int : zDag ∈ interior Ω) (hzDag : Multiobjective.IsLocallyWeaklyEfficient Ω θ zDag)
    {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    ∃ τ > 0, IsCoordGapTau Ω θ τ ∧
      ∃ ϑ > 0, ∃ ς ∈ Set.Ioo (0 : ℝ) 1,
        IsMOGDFStrict Ω θ zDag (mogdf (expShaping c τ ς) ϑ θ zDag) := by
  obtain ⟨τ, htau⟩ := exists_isCoordGapTau_of_finite hfin_val
  exact ⟨τ, htau.pos, htau,
    exists_params_isMOGDFStrict_expShaping_of_comonotone hcomp hint hC1 hℓ_pos hℓ hfin_sup hcomo
      hzDag_int hzDag hc0 hc1 htau⟩

end ConditionC3AndSynthesis

end Papers.arxiv_2507_22390
