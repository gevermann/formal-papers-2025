module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard Huber, Rolf Clackdoyle, Laurent
   Desbat, "Determination of Range Conditions for General Projection Pair Operators",
   arXiv:2510.07480 (v1), https://arxiv.org/abs/2510.07480, DOI:
   https://doi.org/10.1088/1361-6420/ae4c03. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_07480.FanbeamGeometry

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Two-Source Fanbeam Half-Plane Geometry (`arxiv-2510.07480`)

Two-source fanbeam half-plane geometry, admissible domain predicate, canonical branch angle,
uniform angular bounds on compact closures, ray-distance formulas, and ray-intersection chart on
$\mathbb{R}^2$ (`EuclideanSpace ℝ (Fin 2)`), formalized under standard Lean axioms inside
`namespace Papers.arxiv_2510_07480`:
1. **Open right half-plane and admissible geometry**: `fanbeamHalfPlane`,
   `isOpen_fanbeamHalfPlane`, `convex_fanbeamHalfPlane`, `IsFanbeamGeometry`, and projections.
2. **Base branch angle and ray-angle ordering**: `fanbeamBaseAngle`,
   `sub_eq_neg_norm_smul_perpUnit2_fanbeamBaseAngle`, interval bounds on $\rho_1(x), \rho_2(x)$,
   and uniform compactness margin `exists_pos_fanbeam_angle_bounds`.
3. **Ray distances and ray-intersection map**: `norm_sub_left_eq_of_mem_fanbeamHalfPlane`,
   `norm_sub_right_eq_of_mem_fanbeamHalfPlane`, `fanbeamIntersectionMap`,
   `contDiffOn_fanbeamIntersectionMap`, and `fanbeamIntersectionMap_shiftedArg_eq_self`.

## Main declarations
- `Papers.arxiv_2510_07480.fanbeamHalfPlane`, `Papers.arxiv_2510_07480.IsFanbeamGeometry`,
  `Papers.arxiv_2510_07480.fanbeamBaseAngle`,
  `Papers.arxiv_2510_07480.exists_pos_fanbeam_angle_bounds`,
  `Papers.arxiv_2510_07480.fanbeamIntersectionMap`.

## Source correspondence
From `Determination_Range_conditions.tex`:
- `\label{Assumption_Fanbeam_geometry}`, `\label{equ_fanbeam_angle_product_negative}`,
  `\label{equ_fanbeam_angle_product_negative_2}`: `fanbeamHalfPlane`, `IsFanbeamGeometry`,
  `fanbeamBaseAngle`, `shiftedArg_sub_left_mem_Ioo_of_mem_fanbeamHalfPlane`,
  `shiftedArg_sub_right_mem_Ioo_of_mem_fanbeamHalfPlane`,
  `inner_perpUnit2_shiftedArg_neg_of_mem_fanbeamHalfPlane`, `exists_pos_fanbeam_angle_bounds`.
- `\label{equ_Fanbeam_determining_t}`, `\label{equ_fanbeam_X}`:
  `norm_sub_left_eq_of_mem_fanbeamHalfPlane`, `norm_sub_right_eq_of_mem_fanbeamHalfPlane`,
  `fanbeamIntersectionMap`, `contDiffOn_fanbeamIntersectionMap`,
  `fanbeamIntersectionMap_shiftedArg_eq_self`.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2510_07480

open MeasureTheory InnerProductSpace TopologicalSpace Set
open scoped Topology ContDiff

/-- Open right half-plane $H(\lambda_1, \lambda_2) = \{x \in \mathbb{R}^2 \mid
\langle (x - \lambda_1)^\perp, \lambda_2 - \lambda_1 \rangle > 0\}$. -/
def fanbeamHalfPlane (lam₁ lam₂ : EuclideanSpace ℝ (Fin 2)) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | 0 < ⟪perpUnit2 (x - lam₁), lam₂ - lam₁⟫_ℝ}

lemma fanbeamHalfPlane_def (lam₁ lam₂ : EuclideanSpace ℝ (Fin 2)) :
    fanbeamHalfPlane lam₁ lam₂ = {x | 0 < ⟪perpUnit2 (x - lam₁), lam₂ - lam₁⟫_ℝ} := by
  unfold fanbeamHalfPlane; rfl

@[simp, grind =] theorem mem_fanbeamHalfPlane_iff {lam₁ lam₂ x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ fanbeamHalfPlane lam₁ lam₂ ↔ 0 < ⟪perpUnit2 (x - lam₁), lam₂ - lam₁⟫_ℝ := by
  rw [fanbeamHalfPlane_def]; rfl

private lemma inner_perpUnit2_sub_right_eq (lam₁ lam₂ x : EuclideanSpace ℝ (Fin 2)) :
    ⟪perpUnit2 (x - lam₂), lam₂ - lam₁⟫_ℝ = ⟪perpUnit2 (x - lam₁), lam₂ - lam₁⟫_ℝ := by
  rw [show x - lam₂ = (x - lam₁) - (lam₂ - lam₁) by abel, ← perpUnit2CLM_apply, map_sub,
    inner_sub_left, perpUnit2CLM_apply, perpUnit2CLM_apply, inner_perpUnit2_left, sub_zero]

/-- `fanbeamHalfPlane lam₁ lam₂` is open in $\mathbb{R}^2$. -/
theorem isOpen_fanbeamHalfPlane (lam₁ lam₂ : EuclideanSpace ℝ (Fin 2)) :
    IsOpen (fanbeamHalfPlane lam₁ lam₂) :=
  isOpen_lt continuous_const
    ((continuous_perpUnit2.comp (continuous_id.sub continuous_const)).inner continuous_const)

/-- `fanbeamHalfPlane lam₁ lam₂` is convex. -/
theorem convex_fanbeamHalfPlane (lam₁ lam₂ : EuclideanSpace ℝ (Fin 2)) :
    Convex ℝ (fanbeamHalfPlane lam₁ lam₂) := by
  intro x hx y hy a b ha hb hab
  rw [mem_fanbeamHalfPlane_iff] at hx hy ⊢
  have hlin : (a • x + b • y) - lam₁ = a • (x - lam₁) + b • (y - lam₁) := by
    calc (a • x + b • y) - lam₁ = a • x + b • y - (a + b) • lam₁ := by rw [hab, one_smul]
      _ = a • (x - lam₁) + b • (y - lam₁) := by rw [add_smul, smul_sub, smul_sub]; abel
  rw [hlin, ← perpUnit2CLM_apply, map_add, map_smul, map_smul, inner_add_left, inner_smul_left,
    inner_smul_left, RCLike.conj_to_real, RCLike.conj_to_real, perpUnit2CLM_apply,
    perpUnit2CLM_apply]
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simpa [show b = 1 by linarith] using hy
  · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos hx) (mul_nonneg hb hy.le)

/-- Admissible two-source fanbeam domain configuration: $\lambda_1 \ne \lambda_2$ and open, bounded,
connected $\Omega \subset \mathbb{R}^2$ with $\overline{\Omega} \subseteq H(\lambda_1,
\lambda_2)$. -/
def IsFanbeamGeometry (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (lam₁ lam₂ : EuclideanSpace ℝ (Fin 2)) : Prop :=
  lam₁ ≠ lam₂ ∧ Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))) ∧
    IsConnected (Ω : Set (EuclideanSpace ℝ (Fin 2))) ∧
    closure (Ω : Set (EuclideanSpace ℝ (Fin 2))) ⊆ fanbeamHalfPlane lam₁ lam₂

lemma isFanbeamGeometry_def (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (lam₁ lam₂ : EuclideanSpace ℝ (Fin 2)) : IsFanbeamGeometry Ω lam₁ lam₂ ↔
      lam₁ ≠ lam₂ ∧ Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))) ∧
        IsConnected (Ω : Set (EuclideanSpace ℝ (Fin 2))) ∧
        closure (Ω : Set (EuclideanSpace ℝ (Fin 2))) ⊆ fanbeamHalfPlane lam₁ lam₂ := by
  unfold IsFanbeamGeometry; rfl

@[simp, grind =] theorem isFanbeamGeometry_iff (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (lam₁ lam₂ : EuclideanSpace ℝ (Fin 2)) : IsFanbeamGeometry Ω lam₁ lam₂ ↔
      lam₁ ≠ lam₂ ∧ Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))) ∧
        IsConnected (Ω : Set (EuclideanSpace ℝ (Fin 2))) ∧
        closure (Ω : Set (EuclideanSpace ℝ (Fin 2))) ⊆ fanbeamHalfPlane lam₁ lam₂ := by
  rw [isFanbeamGeometry_def]

/-- Distinctness of the two sources $\lambda_1 \ne \lambda_2$ under `IsFanbeamGeometry`. -/
theorem IsFanbeamGeometry.ne {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    {lam₁ lam₂ : EuclideanSpace ℝ (Fin 2)} (hΩ : IsFanbeamGeometry Ω lam₁ lam₂) :
    lam₁ ≠ lam₂ := ((isFanbeamGeometry_def Ω lam₁ lam₂).mp hΩ).1

/-- Boundedness of $\Omega$ under `IsFanbeamGeometry`. -/
theorem IsFanbeamGeometry.isBounded {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    {lam₁ lam₂ : EuclideanSpace ℝ (Fin 2)} (hΩ : IsFanbeamGeometry Ω lam₁ lam₂) :
    Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))) :=
  ((isFanbeamGeometry_def Ω lam₁ lam₂).mp hΩ).2.1

/-- Connectedness of $\Omega$ under `IsFanbeamGeometry`. -/
theorem IsFanbeamGeometry.isConnected {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    {lam₁ lam₂ : EuclideanSpace ℝ (Fin 2)} (hΩ : IsFanbeamGeometry Ω lam₁ lam₂) :
    IsConnected (Ω : Set (EuclideanSpace ℝ (Fin 2))) :=
  ((isFanbeamGeometry_def Ω lam₁ lam₂).mp hΩ).2.2.1

/-- Closure containment $\overline{\Omega} \subseteq H(\lambda_1, \lambda_2)$ under
`IsFanbeamGeometry`. -/
theorem IsFanbeamGeometry.closure_subset {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    {lam₁ lam₂ : EuclideanSpace ℝ (Fin 2)} (hΩ : IsFanbeamGeometry Ω lam₁ lam₂) :
    closure (Ω : Set (EuclideanSpace ℝ (Fin 2))) ⊆ fanbeamHalfPlane lam₁ lam₂ :=
  ((isFanbeamGeometry_def Ω lam₁ lam₂).mp hΩ).2.2.2

/-- Domain containment $\Omega \subseteq H(\lambda_1, \lambda_2)$ under `IsFanbeamGeometry`. -/
theorem IsFanbeamGeometry.subset_fanbeamHalfPlane {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    {lam₁ lam₂ : EuclideanSpace ℝ (Fin 2)} (hΩ : IsFanbeamGeometry Ω lam₁ lam₂) :
    (Ω : Set (EuclideanSpace ℝ (Fin 2))) ⊆ fanbeamHalfPlane lam₁ lam₂ :=
  subset_closure.trans hΩ.closure_subset

/-- Canonical base branch angle $\theta_0 = \mathrm{arg}_0((\lambda_2 - \lambda_1)^\perp)$. -/
noncomputable def fanbeamBaseAngle (lam₁ lam₂ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  shiftedArg 0 (perpUnit2 (lam₂ - lam₁))

lemma fanbeamBaseAngle_def (lam₁ lam₂ : EuclideanSpace ℝ (Fin 2)) :
    fanbeamBaseAngle lam₁ lam₂ = shiftedArg 0 (perpUnit2 (lam₂ - lam₁)) := by
  unfold fanbeamBaseAngle; rfl

@[simp, grind =] theorem fanbeamBaseAngle_apply (lam₁ lam₂ : EuclideanSpace ℝ (Fin 2)) :
    fanbeamBaseAngle lam₁ lam₂ = shiftedArg 0 (perpUnit2 (lam₂ - lam₁)) := by
  rw [fanbeamBaseAngle_def]

/-- For $\lambda_1 \ne \lambda_2$, $\lambda_2 - \lambda_1 = -\|\lambda_2 - \lambda_1\|\,
\vartheta_{\theta_0}^\perp$ where $\theta_0 = \mathrm{fanbeamBaseAngle}(\lambda_1, \lambda_2)$. -/
theorem sub_eq_neg_norm_smul_perpUnit2_fanbeamBaseAngle
    {lam₁ lam₂ : EuclideanSpace ℝ (Fin 2)} (hne : lam₁ ≠ lam₂) :
    lam₂ - lam₁ = -‖lam₂ - lam₁‖ • perpUnit2 (unitCircleMap (fanbeamBaseAngle lam₁ lam₂)).1 := by
  have hsub_ne : lam₂ - lam₁ ≠ 0 := sub_ne_zero.mpr hne.symm
  have hperp_ne : perpUnit2 (lam₂ - lam₁) ≠ 0 := by
    rwa [← norm_ne_zero_iff, norm_perpUnit2, norm_ne_zero_iff]
  rw [fanbeamBaseAngle_def, unitCircleMap_shiftedArg_eq_inv_norm_smul 0 hperp_ne, norm_perpUnit2,
    ← perpUnit2CLM_apply, map_smul, perpUnit2CLM_apply, perpUnit2_perpUnit2, smul_neg, neg_smul,
    smul_neg, neg_neg, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hsub_ne), one_smul]

/-- Any point in `fanbeamHalfPlane lam₁ lam₂` witnesses $\lambda_1 \ne \lambda_2$. -/
theorem ne_of_mem_fanbeamHalfPlane {lam₁ lam₂ x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ fanbeamHalfPlane lam₁ lam₂) : lam₁ ≠ lam₂ := by intro h; subst h; simp at hx

/-- Points in `fanbeamHalfPlane lam₁ lam₂` are distinct from $\lambda_1$. -/
theorem ne_left_of_mem_fanbeamHalfPlane {lam₁ lam₂ x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ fanbeamHalfPlane lam₁ lam₂) : x ≠ lam₁ := by
  intro h; subst h
  rw [mem_fanbeamHalfPlane_iff, sub_self, ← perpUnit2CLM_apply, map_zero, inner_zero_left] at hx
  exact lt_irrefl 0 hx

/-- Points in `fanbeamHalfPlane lam₁ lam₂` are distinct from $\lambda_2$. -/
theorem ne_right_of_mem_fanbeamHalfPlane {lam₁ lam₂ x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ fanbeamHalfPlane lam₁ lam₂) : x ≠ lam₂ := by
  intro h; subst h
  rw [mem_fanbeamHalfPlane_iff, ← inner_perpUnit2_sub_right_eq, sub_self, ← perpUnit2CLM_apply,
    map_zero, inner_zero_left] at hx
  exact lt_irrefl 0 hx

/-- Positive inner product $\langle \vartheta_{\rho_1(x)}^\perp, \lambda_2 - \lambda_1 \rangle > 0$
on $H(\lambda_1, \lambda_2)$. -/
theorem inner_perpUnit2_shiftedArg_left_pos_of_mem_fanbeamHalfPlane
    {lam₁ lam₂ x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ fanbeamHalfPlane lam₁ lam₂) :
    0 < ⟪perpUnit2 (unitCircleMap
      (shiftedArg (fanbeamBaseAngle lam₁ lam₂) (x - lam₁))).1, lam₂ - lam₁⟫_ℝ := by
  have hx1 : x - lam₁ ≠ 0 := sub_ne_zero.mpr (ne_left_of_mem_fanbeamHalfPlane hx)
  rw [unitCircleMap_shiftedArg_eq_inv_norm_smul _ hx1, ← perpUnit2CLM_apply, map_smul,
    perpUnit2CLM_apply, inner_smul_left, RCLike.conj_to_real]
  exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr hx1)) hx

/-- Positive inner product $\langle \vartheta_{\rho_2(x)}^\perp, \lambda_2 - \lambda_1 \rangle > 0$
on $H(\lambda_1, \lambda_2)$. -/
theorem inner_perpUnit2_shiftedArg_right_pos_of_mem_fanbeamHalfPlane
    {lam₁ lam₂ x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ fanbeamHalfPlane lam₁ lam₂) :
    0 < ⟪perpUnit2 (unitCircleMap
      (shiftedArg (fanbeamBaseAngle lam₁ lam₂) (x - lam₂))).1, lam₂ - lam₁⟫_ℝ := by
  have hx2 : x - lam₂ ≠ 0 := sub_ne_zero.mpr (ne_right_of_mem_fanbeamHalfPlane hx)
  have hx' : 0 < ⟪perpUnit2 (x - lam₂), lam₂ - lam₁⟫_ℝ := by rwa [inner_perpUnit2_sub_right_eq]
  rw [unitCircleMap_shiftedArg_eq_inv_norm_smul _ hx2, ← perpUnit2CLM_apply, map_smul,
    perpUnit2CLM_apply, inner_smul_left, RCLike.conj_to_real]
  exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr hx2)) hx'

private lemma mem_Ioo_of_inner_pos {lam₁ lam₂ z : EuclideanSpace ℝ (Fin 2)}
    (hne : lam₁ ≠ lam₂) (hz : z ≠ 0)
    (hpos : 0 < ⟪perpUnit2 (unitCircleMap (shiftedArg (fanbeamBaseAngle lam₁ lam₂) z)).1,
      lam₂ - lam₁⟫_ℝ) :
    shiftedArg (fanbeamBaseAngle lam₁ lam₂) z ∈
      Set.Ioo (fanbeamBaseAngle lam₁ lam₂ + Real.pi / 2)
        (fanbeamBaseAngle lam₁ lam₂ + 3 * Real.pi / 2) := by
  let θ₀ := fanbeamBaseAngle lam₁ lam₂
  have hIco := shiftedArg_mem_Ico θ₀ hz
  rw [sub_eq_neg_norm_smul_perpUnit2_fanbeamBaseAngle hne, inner_smul_right,
    inner_perpUnit2_perpUnit2, inner_unitCircleMap_eq_cos] at hpos
  have hcos : Real.cos (shiftedArg θ₀ z - θ₀) < 0 := by
    nlinarith [norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)]
  refine ⟨by_contra fun hle ↦ ?_, by_contra fun hge ↦ ?_⟩
  · linarith [Real.cos_nonneg_of_mem_Icc (x := shiftedArg θ₀ z - θ₀)
      ⟨by linarith [hIco.1, Real.pi_pos], by linarith⟩]
  · have h0 : 0 ≤ Real.cos (shiftedArg θ₀ z - θ₀ - 2 * Real.pi) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith [hIco.2, Real.pi_pos]⟩
    rw [Real.cos_sub_two_pi] at h0; linarith

/-- First-source ray angle $\rho_1(x) \in (\theta_0 + \pi/2, \theta_0 + 3\pi/2)$ on $H$. -/
theorem shiftedArg_sub_left_mem_Ioo_of_mem_fanbeamHalfPlane
    {lam₁ lam₂ x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ fanbeamHalfPlane lam₁ lam₂) :
    shiftedArg (fanbeamBaseAngle lam₁ lam₂) (x - lam₁) ∈
      Set.Ioo (fanbeamBaseAngle lam₁ lam₂ + Real.pi / 2)
        (fanbeamBaseAngle lam₁ lam₂ + 3 * Real.pi / 2) :=
  mem_Ioo_of_inner_pos (ne_of_mem_fanbeamHalfPlane hx)
    (sub_ne_zero.mpr (ne_left_of_mem_fanbeamHalfPlane hx))
    (inner_perpUnit2_shiftedArg_left_pos_of_mem_fanbeamHalfPlane hx)

/-- Second-source ray angle $\rho_2(x) \in (\theta_0 + \pi/2, \theta_0 + 3\pi/2)$ on $H$. -/
theorem shiftedArg_sub_right_mem_Ioo_of_mem_fanbeamHalfPlane
    {lam₁ lam₂ x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ fanbeamHalfPlane lam₁ lam₂) :
    shiftedArg (fanbeamBaseAngle lam₁ lam₂) (x - lam₂) ∈
      Set.Ioo (fanbeamBaseAngle lam₁ lam₂ + Real.pi / 2)
        (fanbeamBaseAngle lam₁ lam₂ + 3 * Real.pi / 2) :=
  mem_Ioo_of_inner_pos (ne_of_mem_fanbeamHalfPlane hx)
    (sub_ne_zero.mpr (ne_right_of_mem_fanbeamHalfPlane hx))
    (inner_perpUnit2_shiftedArg_right_pos_of_mem_fanbeamHalfPlane hx)

/-- Every $x \in H(\lambda_1, \lambda_2)$ belongs to $M_{\theta_0}(\lambda_1)$. -/
theorem mem_fanbeamSlitPlane_left_of_mem_fanbeamHalfPlane
    {lam₁ lam₂ x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ fanbeamHalfPlane lam₁ lam₂) :
    x ∈ fanbeamSlitPlane (fanbeamBaseAngle lam₁ lam₂) lam₁ :=
  mem_fanbeamSlitPlane_iff.mpr ⟨ne_left_of_mem_fanbeamHalfPlane hx,
    by linarith [(shiftedArg_sub_left_mem_Ioo_of_mem_fanbeamHalfPlane hx).1, Real.pi_pos]⟩

/-- Every $x \in H(\lambda_1, \lambda_2)$ belongs to $M_{\theta_0}(\lambda_2)$. -/
theorem mem_fanbeamSlitPlane_right_of_mem_fanbeamHalfPlane
    {lam₁ lam₂ x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ fanbeamHalfPlane lam₁ lam₂) :
    x ∈ fanbeamSlitPlane (fanbeamBaseAngle lam₁ lam₂) lam₂ :=
  mem_fanbeamSlitPlane_iff.mpr ⟨ne_right_of_mem_fanbeamHalfPlane hx,
    by linarith [(shiftedArg_sub_right_mem_Ioo_of_mem_fanbeamHalfPlane hx).1, Real.pi_pos]⟩

/-- Closure containment $\overline{\Omega} \subseteq M_{\theta_0}(\lambda_1)$ under
`IsFanbeamGeometry`. -/
theorem IsFanbeamGeometry.closure_subset_fanbeamSlitPlane_left
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))} {lam₁ lam₂ : EuclideanSpace ℝ (Fin 2)}
    (hΩ : IsFanbeamGeometry Ω lam₁ lam₂) :
    closure (Ω : Set (EuclideanSpace ℝ (Fin 2))) ⊆
      fanbeamSlitPlane (fanbeamBaseAngle lam₁ lam₂) lam₁ :=
  fun _ hx ↦ mem_fanbeamSlitPlane_left_of_mem_fanbeamHalfPlane (hΩ.closure_subset hx)

/-- Closure containment $\overline{\Omega} \subseteq M_{\theta_0}(\lambda_2)$ under
`IsFanbeamGeometry`. -/
theorem IsFanbeamGeometry.closure_subset_fanbeamSlitPlane_right
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))} {lam₁ lam₂ : EuclideanSpace ℝ (Fin 2)}
    (hΩ : IsFanbeamGeometry Ω lam₁ lam₂) :
    closure (Ω : Set (EuclideanSpace ℝ (Fin 2))) ⊆
      fanbeamSlitPlane (fanbeamBaseAngle lam₁ lam₂) lam₂ :=
  fun _ hx ↦ mem_fanbeamSlitPlane_right_of_mem_fanbeamHalfPlane (hΩ.closure_subset hx)

private lemma ray_diff_eq_sub (lam₁ lam₂ x : EuclideanSpace ℝ (Fin 2)) :
    ‖x - lam₁‖ • (unitCircleMap (shiftedArg (fanbeamBaseAngle lam₁ lam₂) (x - lam₁))).1 -
      ‖x - lam₂‖ • (unitCircleMap (shiftedArg (fanbeamBaseAngle lam₁ lam₂) (x - lam₂))).1 =
      lam₂ - lam₁ := by
  rw [norm_smul_unitCircleMap_shiftedArg, norm_smul_unitCircleMap_shiftedArg]; abel

private lemma neg_norm_sub_right_mul_inner_eq (lam₁ lam₂ x : EuclideanSpace ℝ (Fin 2)) :
    -‖x - lam₂‖ *
      ⟪perpUnit2 (unitCircleMap (shiftedArg (fanbeamBaseAngle lam₁ lam₂) (x - lam₁))).1,
        (unitCircleMap (shiftedArg (fanbeamBaseAngle lam₁ lam₂) (x - lam₂))).1⟫_ℝ =
      ⟪perpUnit2 (unitCircleMap (shiftedArg (fanbeamBaseAngle lam₁ lam₂) (x - lam₁))).1,
        lam₂ - lam₁⟫_ℝ := by
  rw [← ray_diff_eq_sub lam₁ lam₂ x, inner_sub_right, inner_smul_right, inner_smul_right,
    inner_perpUnit2_left, mul_zero, zero_sub, neg_mul]

private lemma neg_norm_sub_left_mul_inner_eq (lam₁ lam₂ x : EuclideanSpace ℝ (Fin 2)) :
    -‖x - lam₁‖ *
      ⟪perpUnit2 (unitCircleMap (shiftedArg (fanbeamBaseAngle lam₁ lam₂) (x - lam₁))).1,
        (unitCircleMap (shiftedArg (fanbeamBaseAngle lam₁ lam₂) (x - lam₂))).1⟫_ℝ =
      ⟪perpUnit2 (unitCircleMap (shiftedArg (fanbeamBaseAngle lam₁ lam₂) (x - lam₂))).1,
        lam₂ - lam₁⟫_ℝ := by
  rw [← ray_diff_eq_sub lam₁ lam₂ x, inner_sub_right, inner_smul_right, inner_smul_right,
    inner_perpUnit2_left, mul_zero, sub_zero, inner_perpUnit2_swap, real_inner_comm]; ring

/-- Mixed ray inner product $\langle \vartheta_{\rho_1(x)}^\perp, \vartheta_{\rho_2(x)} \rangle < 0$
on $H(\lambda_1, \lambda_2)$. -/
theorem inner_perpUnit2_shiftedArg_neg_of_mem_fanbeamHalfPlane
    {lam₁ lam₂ x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ fanbeamHalfPlane lam₁ lam₂) :
    ⟪perpUnit2 (unitCircleMap (shiftedArg (fanbeamBaseAngle lam₁ lam₂) (x - lam₁))).1,
      (unitCircleMap (shiftedArg (fanbeamBaseAngle lam₁ lam₂) (x - lam₂))).1⟫_ℝ < 0 := by
  have ht2 : 0 < ‖x - lam₂‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr (ne_right_of_mem_fanbeamHalfPlane hx))
  have hpos := inner_perpUnit2_shiftedArg_left_pos_of_mem_fanbeamHalfPlane hx
  rw [← neg_norm_sub_right_mul_inner_eq] at hpos; nlinarith

/-- For $x \in H(\lambda_1, \lambda_2)$, the ray angles satisfy $\rho_2(x) < \rho_1(x)$. -/
theorem shiftedArg_sub_right_lt_left_of_mem_fanbeamHalfPlane
    {lam₁ lam₂ x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ fanbeamHalfPlane lam₁ lam₂) :
    shiftedArg (fanbeamBaseAngle lam₁ lam₂) (x - lam₂) <
      shiftedArg (fanbeamBaseAngle lam₁ lam₂) (x - lam₁) := by
  have h1 := shiftedArg_sub_left_mem_Ioo_of_mem_fanbeamHalfPlane hx
  have h2 := shiftedArg_sub_right_mem_Ioo_of_mem_fanbeamHalfPlane hx
  have hsin := inner_perpUnit2_shiftedArg_neg_of_mem_fanbeamHalfPlane hx
  rw [inner_perpUnit2_unitCircleMap_eq_sin] at hsin
  by_contra hle
  linarith [Real.sin_nonneg_of_mem_Icc
    (x := shiftedArg (fanbeamBaseAngle lam₁ lam₂) (x - lam₂) -
      shiftedArg (fanbeamBaseAngle lam₁ lam₂) (x - lam₁))
    ⟨by linarith, by linarith [h1.1, h2.2]⟩]

/-- Under `IsFanbeamGeometry Ω lam₁ lam₂`, there exists $\varepsilon > 0$ uniformly bounding
$\langle \vartheta_{\rho_1(x)}^\perp, \vartheta_{\rho_2(x)} \rangle < -\varepsilon$ and
$\langle \vartheta_{\rho_i(x)}^\perp, \lambda_2 - \lambda_1 \rangle > \varepsilon$ on
`closure (Ω : Set _)`. -/
theorem exists_pos_fanbeam_angle_bounds {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    {lam₁ lam₂ : EuclideanSpace ℝ (Fin 2)} (hΩ : IsFanbeamGeometry Ω lam₁ lam₂) :
    ∃ ε > 0, ∀ x ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin 2))),
      ⟪perpUnit2 (unitCircleMap (shiftedArg (fanbeamBaseAngle lam₁ lam₂) (x - lam₁))).1,
        (unitCircleMap (shiftedArg (fanbeamBaseAngle lam₁ lam₂) (x - lam₂))).1⟫_ℝ < -ε ∧
      ε < ⟪perpUnit2 (unitCircleMap (shiftedArg (fanbeamBaseAngle lam₁ lam₂) (x - lam₁))).1,
        lam₂ - lam₁⟫_ℝ ∧
      ε < ⟪perpUnit2 (unitCircleMap (shiftedArg (fanbeamBaseAngle lam₁ lam₂) (x - lam₂))).1,
        lam₂ - lam₁⟫_ℝ := by
  let θ₀ := fanbeamBaseAngle lam₁ lam₂
  let K : Set (EuclideanSpace ℝ (Fin 2)) := closure (Ω : Set (EuclideanSpace ℝ (Fin 2)))
  have hcont₁ : ContinuousOn (fun x ↦ (unitCircleMap (shiftedArg θ₀ (x - lam₁))).1) K :=
    contDiff_unitCircleMap_val.continuous.comp_continuousOn
      ((contDiffOn_shiftedArg_sub θ₀ lam₁).continuousOn.mono
        hΩ.closure_subset_fanbeamSlitPlane_left)
  have hcont₂ : ContinuousOn (fun x ↦ (unitCircleMap (shiftedArg θ₀ (x - lam₂))).1) K :=
    contDiff_unitCircleMap_val.continuous.comp_continuousOn
      ((contDiffOn_shiftedArg_sub θ₀ lam₂).continuousOn.mono
        hΩ.closure_subset_fanbeamSlitPlane_right)
  let φ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦
    min (-⟪perpUnit2 (unitCircleMap (shiftedArg θ₀ (x - lam₁))).1,
          (unitCircleMap (shiftedArg θ₀ (x - lam₂))).1⟫_ℝ)
      (min ⟪perpUnit2 (unitCircleMap (shiftedArg θ₀ (x - lam₁))).1, lam₂ - lam₁⟫_ℝ
           ⟪perpUnit2 (unitCircleMap (shiftedArg θ₀ (x - lam₂))).1, lam₂ - lam₁⟫_ℝ)
  have hφ_cont : ContinuousOn φ K :=
    (((continuous_perpUnit2.comp_continuousOn hcont₁).inner hcont₂).neg).inf
      (((continuous_perpUnit2.comp_continuousOn hcont₁).inner continuousOn_const).inf
        ((continuous_perpUnit2.comp_continuousOn hcont₂).inner continuousOn_const))
  obtain ⟨x₀, hx₀K, hx₀_min⟩ := hΩ.isBounded.isCompact_closure.exists_isMinOn
    (hΩ.isConnected.nonempty.mono subset_closure) hφ_cont
  have hφ_pos : ∀ x ∈ K, 0 < φ x := fun x hxK ↦
    lt_min (neg_pos.mpr
      (inner_perpUnit2_shiftedArg_neg_of_mem_fanbeamHalfPlane (hΩ.closure_subset hxK)))
      (lt_min (inner_perpUnit2_shiftedArg_left_pos_of_mem_fanbeamHalfPlane (hΩ.closure_subset hxK))
        (inner_perpUnit2_shiftedArg_right_pos_of_mem_fanbeamHalfPlane (hΩ.closure_subset hxK)))
  refine ⟨φ x₀ / 2, half_pos (hφ_pos x₀ hx₀K), fun x hxK ↦ ?_⟩
  have hlt : φ x₀ / 2 < φ x := lt_of_lt_of_le (half_lt_self (hφ_pos x₀ hx₀K)) (hx₀_min hxK)
  have h1 := lt_of_lt_of_le hlt (min_le_left _ _)
  have h23 := lt_of_lt_of_le hlt (min_le_right _ _)
  exact ⟨by linarith, lt_of_lt_of_le h23 (min_le_left _ _), lt_of_lt_of_le h23 (min_le_right _ _)⟩

/-- First-source distance formula $\tau_1(x) = \|x - \lambda_1\|$ on $H(\lambda_1, \lambda_2)$. -/
theorem norm_sub_left_eq_of_mem_fanbeamHalfPlane {lam₁ lam₂ x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ fanbeamHalfPlane lam₁ lam₂) :
    ‖x - lam₁‖ = -⟪perpUnit2 (unitCircleMap (shiftedArg (fanbeamBaseAngle lam₁ lam₂) (x - lam₂))).1,
        lam₂ - lam₁⟫_ℝ /
      ⟪perpUnit2 (unitCircleMap (shiftedArg (fanbeamBaseAngle lam₁ lam₂) (x - lam₁))).1,
        (unitCircleMap (shiftedArg (fanbeamBaseAngle lam₁ lam₂) (x - lam₂))).1⟫_ℝ := by
  rw [eq_div_iff (inner_perpUnit2_shiftedArg_neg_of_mem_fanbeamHalfPlane hx).ne]
  linarith [neg_norm_sub_left_mul_inner_eq lam₁ lam₂ x]

/-- Second-source distance formula $\tau_2(x) = \|x - \lambda_2\|$ on $H(\lambda_1, \lambda_2)$. -/
theorem norm_sub_right_eq_of_mem_fanbeamHalfPlane {lam₁ lam₂ x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ fanbeamHalfPlane lam₁ lam₂) :
    ‖x - lam₂‖ = -⟪perpUnit2 (unitCircleMap (shiftedArg (fanbeamBaseAngle lam₁ lam₂) (x - lam₁))).1,
        lam₂ - lam₁⟫_ℝ /
      ⟪perpUnit2 (unitCircleMap (shiftedArg (fanbeamBaseAngle lam₁ lam₂) (x - lam₁))).1,
        (unitCircleMap (shiftedArg (fanbeamBaseAngle lam₁ lam₂) (x - lam₂))).1⟫_ℝ := by
  rw [eq_div_iff (inner_perpUnit2_shiftedArg_neg_of_mem_fanbeamHalfPlane hx).ne]
  linarith [neg_norm_sub_right_mul_inner_eq lam₁ lam₂ x]

/-- Ray-intersection map $X(r_1, r_2) = \lambda_1 - \frac{\langle \vartheta_{r_2}^\perp, \lambda_2 -
\lambda_1 \rangle}{\langle \vartheta_{r_1}^\perp, \vartheta_{r_2} \rangle}\,\vartheta_{r_1}$. -/
noncomputable def fanbeamIntersectionMap (lam₁ lam₂ : EuclideanSpace ℝ (Fin 2)) (p : ℝ × ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  lam₁ - (⟪perpUnit2 (unitCircleMap p.2).1, lam₂ - lam₁⟫_ℝ /
    ⟪perpUnit2 (unitCircleMap p.1).1, (unitCircleMap p.2).1⟫_ℝ) • (unitCircleMap p.1).1

lemma fanbeamIntersectionMap_def (lam₁ lam₂ : EuclideanSpace ℝ (Fin 2)) :
    fanbeamIntersectionMap lam₁ lam₂ = fun p : ℝ × ℝ ↦
      lam₁ - (⟪perpUnit2 (unitCircleMap p.2).1, lam₂ - lam₁⟫_ℝ /
        ⟪perpUnit2 (unitCircleMap p.1).1, (unitCircleMap p.2).1⟫_ℝ) • (unitCircleMap p.1).1 := by
  unfold fanbeamIntersectionMap; rfl

@[simp, grind =] theorem fanbeamIntersectionMap_apply (lam₁ lam₂ : EuclideanSpace ℝ (Fin 2))
    (p : ℝ × ℝ) : fanbeamIntersectionMap lam₁ lam₂ p =
      lam₁ - (⟪perpUnit2 (unitCircleMap p.2).1, lam₂ - lam₁⟫_ℝ /
        ⟪perpUnit2 (unitCircleMap p.1).1, (unitCircleMap p.2).1⟫_ℝ) • (unitCircleMap p.1).1 := by
  rw [fanbeamIntersectionMap_def]

/-- `fanbeamIntersectionMap lam₁ lam₂` is real-analytic on the non-parallel ray locus. -/
theorem contDiffOn_fanbeamIntersectionMap (lam₁ lam₂ : EuclideanSpace ℝ (Fin 2)) :
    ContDiffOn ℝ ⊤ (fanbeamIntersectionMap lam₁ lam₂)
      {p : ℝ × ℝ | ⟪perpUnit2 (unitCircleMap p.1).1, (unitCircleMap p.2).1⟫_ℝ ≠ 0} := by
  rw [fanbeamIntersectionMap_def]
  have h1 : ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ (unitCircleMap p.1).1) :=
    contDiff_unitCircleMap_val.comp contDiff_fst
  have h2 : ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ (unitCircleMap p.2).1) :=
    contDiff_unitCircleMap_val.comp contDiff_snd
  have hnum := (contDiff_perpUnit2.comp h2).inner ℝ (contDiff_const (c := lam₂ - lam₁))
  have hden := (contDiff_perpUnit2.comp h1).inner ℝ h2
  exact contDiffOn_const.sub
    ((hnum.contDiffOn.div hden.contDiffOn fun _ hp ↦ hp).smul h1.contDiffOn)

/-- Evaluating `fanbeamIntersectionMap lam₁ lam₂` on $(\rho_1(x), \rho_2(x))$ recovers $x \in H$. -/
theorem fanbeamIntersectionMap_shiftedArg_eq_self {lam₁ lam₂ x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ fanbeamHalfPlane lam₁ lam₂) :
    fanbeamIntersectionMap lam₁ lam₂
      (shiftedArg (fanbeamBaseAngle lam₁ lam₂) (x - lam₁),
        shiftedArg (fanbeamBaseAngle lam₁ lam₂) (x - lam₂)) = x := by
  rw [fanbeamIntersectionMap_apply, sub_eq_add_neg, ← neg_smul, ← neg_div,
    ← norm_sub_left_eq_of_mem_fanbeamHalfPlane hx, norm_smul_unitCircleMap_shiftedArg,
    add_sub_cancel]

end Papers.arxiv_2510_07480
