module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Michael Dymond and Vojtěch Kaluža, "Extending Bilipschitz Mappings between Separated Nets",
arXiv:2507.22007 (Annales Fennici Mathematici 51(1), 2026, 237-260,
DOI: 10.54330/afm.181562), https://arxiv.org/abs/2507.22007. Original paper copyright (c) 2026
the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Topology.MetricSpace.BiLipschitz
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.Thickening

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Plane Rotations, Radial Spin Maps, and Local Tube-Swap Diffeomorphisms

This module constructs compactly supported bi-Lipschitz self-homeomorphisms of `ℝ^d` (`d ≥ 2`)
that swap two given points `x` and `y` while fixing the complement of the open `r`-thickening of
the closed line segment `[x, y]`, with explicit quadratic bi-Lipschitz constant `4 ‖y - x‖² / r²`.

The construction proceeds in two stages:

1. **Radial spin maps**: Given a planar rotation `planeRotation hd θ` acting on the first two
   coordinates of `EuclideanSpace ℝ (Fin d)` and a Lipschitz radial angle profile `ψ : ℝ → ℝ`
   vanishing on `[t₀, ∞)`, the radial spin map `spinMap hd ψ x = planeRotation hd (ψ ‖x‖) x` is
   globally `(L * t₀ + 1, L * t₀ + 1)`-bi-Lipschitz and fixes the complement of `Metric.ball 0 t₀`.
2. **Tube swaps**: Conjugating a radial spin map by a diagonal scaling yields a model swap of
   `(1/2) • e₀` and `-(1/2) • e₀` supported inside the `η`-thickening of their joining segment.
   Conjugating further by an affine similarity built from a Householder reflection gives the
   general tube-swap mapping for arbitrary `x, y ∈ EuclideanSpace ℝ (Fin d)` and
   `0 < r ≤ dist y x / 2`.

## Main declarations

- `Papers.arxiv_2507_22007.planeRotation`: orthogonal rotation in the `(0, 1)`-coordinate
  plane of `EuclideanSpace ℝ (Fin d)` for `2 ≤ d`.
- `Papers.arxiv_2507_22007.norm_planeRotation_sub_le`: angle-Lipschitz bound
  `‖planeRotation hd θ₂ y - planeRotation hd θ₁ y‖ ≤ |θ₂ - θ₁| * ‖y‖`.
- `Papers.arxiv_2507_22007.spinMap`: radial spin map `x ↦ planeRotation hd (ψ ‖x‖) x`.
- `Papers.arxiv_2507_22007.biLipschitzWith_spinMap`: quantitative global bi-Lipschitz
  estimate for radial spin maps supported inside `Metric.ball 0 t₀`.
- `Papers.arxiv_2507_22007.exists_tube_spin_model`: normalized model tube-swap mapping
  exchanging `(1/2) • e₀` and `-(1/2) • e₀` inside `Metric.thickening η (segment ℝ x₀ y₀)`.
- `Papers.arxiv_2507_22007.exists_tube_spin`: general tube-swap mapping exchanging `x`
  and `y` inside `Metric.thickening r (segment ℝ x y)` with bi-Lipschitz constant
  `4 * dist y x ^ 2 / r ^ 2`.

## Source correspondence

- `ddim_p.tex` (`arXiv:2507.22007`):
  - `\label{lemma:spin}`:
    `planeRotation`, `norm_planeRotation_sub_le`, `spinMap`, `spinMap_eq_self_of_notMem_ball`,
    `biLipschitzWith_spinMap`.
  - `\label{lemma:tube_spin}`:
    `exists_tube_spin_model`, `exists_tube_spin`.

## Formalization Notes

None.
-/

public section

open scoped NNReal RealInnerProductSpace

namespace Papers.arxiv_2507_22007

/-! ### Planar Rotations in `ℝ^d` -/

section PlaneRotation

variable {d : ℕ}

/-- Linear rotation of `EuclideanSpace ℝ (Fin d)` (`2 ≤ d`) by angle `θ` in the `(0, 1)`-plane,
leaving all coordinates `i` with `2 ≤ i.1` unchanged. -/
noncomputable def planeRotation (hd : 2 ≤ d) (θ : ℝ) :
    EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) where
  toFun x := WithLp.toLp 2 fun i ↦
    if i.1 = 0 then
      Real.cos θ * x ⟨0, by omega⟩ - Real.sin θ * x ⟨1, by omega⟩
    else if i.1 = 1 then
      Real.sin θ * x ⟨0, by omega⟩ + Real.cos θ * x ⟨1, by omega⟩
    else
      x i
  map_add' x y := by
    ext i
    simp only [PiLp.add_apply]
    split_ifs <;> ring
  map_smul' c x := by
    ext i
    simp only [PiLp.smul_apply, RingHom.id_apply, smul_eq_mul]
    split_ifs <;> ring

/-- Coordinate `0` of `planeRotation hd θ x`. -/
@[simp]
theorem planeRotation_apply_zero (hd : 2 ≤ d) (θ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    planeRotation hd θ x ⟨0, by omega⟩ =
      Real.cos θ * x ⟨0, by omega⟩ - Real.sin θ * x ⟨1, by omega⟩ := by
  simp [planeRotation]

/-- Coordinate `1` of `planeRotation hd θ x`. -/
@[simp]
theorem planeRotation_apply_one (hd : 2 ≤ d) (θ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    planeRotation hd θ x ⟨1, by omega⟩ =
      Real.sin θ * x ⟨0, by omega⟩ + Real.cos θ * x ⟨1, by omega⟩ := by
  simp [planeRotation]

/-- Coordinates with index at least `2` are fixed by `planeRotation`. -/
theorem planeRotation_apply_of_two_le (hd : 2 ≤ d) (θ : ℝ) (x : EuclideanSpace ℝ (Fin d))
    {i : Fin d} (hi : 2 ≤ i.1) : planeRotation hd θ x i = x i := by
  have h0 : i.1 ≠ 0 := by omega
  have h1 : i.1 ≠ 1 := by omega
  simp [planeRotation, h0, h1]

/-- Rotating by angle `0` is the identity. -/
@[simp]
theorem planeRotation_zero (hd : 2 ≤ d) (x : EuclideanSpace ℝ (Fin d)) :
    planeRotation hd 0 x = x := by
  ext i
  by_cases h0 : i.1 = 0
  · have hi : i = ⟨0, by omega⟩ := Fin.ext h0
    rw [hi]
    simp
  · by_cases h1 : i.1 = 1
    · have hi : i = ⟨1, by omega⟩ := Fin.ext h1
      rw [hi]
      simp
    · rw [planeRotation_apply_of_two_le hd 0 x (by omega)]

/-- Composition law `planeRotation hd (θ₁ + θ₂) x = planeRotation hd θ₁ (planeRotation hd θ₂ x)`. -/
theorem planeRotation_add (hd : 2 ≤ d) (θ₁ θ₂ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    planeRotation hd (θ₁ + θ₂) x = planeRotation hd θ₁ (planeRotation hd θ₂ x) := by
  ext i
  by_cases h0 : i.1 = 0
  · have hi : i = ⟨0, by omega⟩ := Fin.ext h0
    rw [hi]
    simp only [planeRotation_apply_zero, planeRotation_apply_one, Real.cos_add, Real.sin_add]
    ring
  · by_cases h1 : i.1 = 1
    · have hi : i = ⟨1, by omega⟩ := Fin.ext h1
      rw [hi]
      simp only [planeRotation_apply_zero, planeRotation_apply_one, Real.cos_add, Real.sin_add]
      ring
    · have hi2 : 2 ≤ i.1 := by omega
      rw [planeRotation_apply_of_two_le hd (θ₁ + θ₂) x hi2,
        planeRotation_apply_of_two_le hd θ₁ _ hi2,
        planeRotation_apply_of_two_le hd θ₂ x hi2]

/-- Rotating by `-θ` undoes rotation by `θ`. -/
@[simp]
theorem planeRotation_neg_comp (hd : 2 ≤ d) (θ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    planeRotation hd (-θ) (planeRotation hd θ x) = x := by
  rw [← planeRotation_add, neg_add_cancel, planeRotation_zero]

/-- Planar rotations preserve the Euclidean norm. -/
@[simp]
theorem norm_planeRotation (hd : 2 ≤ d) (θ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ‖planeRotation hd θ x‖ = ‖x‖ := by
  have hsq : ‖planeRotation hd θ x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    have hdiff :
        ∑ i : Fin d, (‖planeRotation hd θ x i‖ ^ 2 - ‖x i‖ ^ 2) = 0 := by
      let s : Finset (Fin d) := {⟨0, by omega⟩, ⟨1, by omega⟩}
      have hsub :
          ∑ i : Fin d, (‖planeRotation hd θ x i‖ ^ 2 - ‖x i‖ ^ 2) =
            ∑ i ∈ s, (‖planeRotation hd θ x i‖ ^ 2 - ‖x i‖ ^ 2) := by
        symm
        refine Finset.sum_subset (Finset.subset_univ s) fun i _ hi ↦ ?_
        have h0 : i.1 ≠ 0 := fun h ↦ hi (Finset.mem_insert.mpr (Or.inl (Fin.ext h)))
        have h1 : i.1 ≠ 1 := fun h ↦
          hi (Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (Fin.ext h)))
        rw [planeRotation_apply_of_two_le hd θ x (by omega), sub_self]
      rw [hsub]
      have hne : (⟨0, by omega⟩ : Fin d) ≠ ⟨1, by omega⟩ := by simp
      rw [Finset.sum_pair hne]
      simp only [Real.norm_eq_abs, sq_abs, planeRotation_apply_zero, planeRotation_apply_one]
      linear_combination
        ((x ⟨0, by omega⟩) ^ 2 + (x ⟨1, by omega⟩) ^ 2) * Real.sin_sq_add_cos_sq θ
    rw [Finset.sum_sub_distrib] at hdiff
    linarith
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Planar rotations are global isometries of `EuclideanSpace ℝ (Fin d)`. -/
theorem isometry_planeRotation (hd : 2 ≤ d) (θ : ℝ) : Isometry (planeRotation hd θ) := by
  refine Isometry.of_dist_eq fun x y ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, ← map_sub, norm_planeRotation]

/-- Rotation by `π` negates the first standard basis vector. -/
theorem planeRotation_pi_single_zero (hd : 2 ≤ d) :
    planeRotation hd Real.pi (EuclideanSpace.single ⟨0, by omega⟩ 1) =
      -EuclideanSpace.single ⟨0, by omega⟩ 1 := by
  ext i
  by_cases h0 : i.1 = 0
  · have hi : i = ⟨0, by omega⟩ := Fin.ext h0
    rw [hi]
    have hne : (⟨1, by omega⟩ : Fin d) ≠ ⟨0, by omega⟩ := by simp
    simp [planeRotation_apply_zero, EuclideanSpace.single, hne]
  · by_cases h1 : i.1 = 1
    · have hi : i = ⟨1, by omega⟩ := Fin.ext h1
      rw [hi]
      have hne : (⟨1, by omega⟩ : Fin d) ≠ ⟨0, by omega⟩ := by simp
      simp [planeRotation_apply_one, EuclideanSpace.single, hne]
    · have hi2 : 2 ≤ i.1 := by omega
      have hne : i ≠ ⟨0, by omega⟩ := fun h ↦ h0 (congrArg Fin.val h)
      simp [planeRotation_apply_of_two_le hd Real.pi _ hi2, EuclideanSpace.single, hne]

/-- Angle-Lipschitz estimate for planar rotations:
`‖planeRotation hd θ₂ y - planeRotation hd θ₁ y‖ ≤ |θ₂ - θ₁| * ‖y‖`. -/
theorem norm_planeRotation_sub_le (hd : 2 ≤ d) (θ₁ θ₂ : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    ‖planeRotation hd θ₂ y - planeRotation hd θ₁ y‖ ≤ |θ₂ - θ₁| * ‖y‖ := by
  let i0 : Fin d := ⟨0, by omega⟩
  let i1 : Fin d := ⟨1, by omega⟩
  have hne : i0 ≠ i1 := by simp [i0, i1]
  have hsq_lhs :
      ‖planeRotation hd θ₂ y - planeRotation hd θ₁ y‖ ^ 2 =
        ((Real.cos θ₂ - Real.cos θ₁) ^ 2 + (Real.sin θ₂ - Real.sin θ₁) ^ 2) *
          ((y i0) ^ 2 + (y i1) ^ 2) := by
    rw [EuclideanSpace.norm_sq_eq]
    let s : Finset (Fin d) := {i0, i1}
    have hsub :
        ∑ i : Fin d, ‖(planeRotation hd θ₂ y - planeRotation hd θ₁ y) i‖ ^ 2 =
          ∑ i ∈ s, ‖(planeRotation hd θ₂ y - planeRotation hd θ₁ y) i‖ ^ 2 := by
      symm
      refine Finset.sum_subset (Finset.subset_univ s) fun i _ hi ↦ ?_
      have h0 : i.1 ≠ 0 := fun h ↦ hi (Finset.mem_insert.mpr (Or.inl (Fin.ext h)))
      have h1 : i.1 ≠ 1 := fun h ↦
        hi (Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (Fin.ext h)))
      have hi2 : 2 ≤ i.1 := by omega
      simp [planeRotation_apply_of_two_le hd _ y hi2]
    rw [hsub, Finset.sum_pair hne]
    simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, i0, i1,
      planeRotation_apply_zero, planeRotation_apply_one]
    ring
  have htrig :
      (Real.cos θ₂ - Real.cos θ₁) ^ 2 + (Real.sin θ₂ - Real.sin θ₁) ^ 2 ≤ (θ₂ - θ₁) ^ 2 := by
    have hident :
        (Real.cos θ₂ - Real.cos θ₁) ^ 2 + (Real.sin θ₂ - Real.sin θ₁) ^ 2 =
          (2 * Real.sin ((θ₂ - θ₁) / 2)) ^ 2 := by
      have hcos_sub :
          Real.cos (θ₂ - θ₁) = Real.cos θ₂ * Real.cos θ₁ + Real.sin θ₂ * Real.sin θ₁ :=
        Real.cos_sub θ₂ θ₁
      have hcos_dbl : Real.cos (θ₂ - θ₁) = 1 - 2 * Real.sin ((θ₂ - θ₁) / 2) ^ 2 := by
        have h2 : θ₂ - θ₁ = 2 * ((θ₂ - θ₁) / 2) := by ring
        rw [h2, Real.cos_two_mul', show 2 * ((θ₂ - θ₁) / 2) / 2 = (θ₂ - θ₁) / 2 by ring]
        linear_combination Real.sin_sq_add_cos_sq ((θ₂ - θ₁) / 2)
      linear_combination
        Real.sin_sq_add_cos_sq θ₂ + Real.sin_sq_add_cos_sq θ₁ + 2 * hcos_sub - 2 * hcos_dbl
    rw [hident]
    have hsin : |Real.sin ((θ₂ - θ₁) / 2)| ≤ |(θ₂ - θ₁) / 2| := Real.abs_sin_le_abs
    have hmul : |2 * Real.sin ((θ₂ - θ₁) / 2)| ≤ |θ₂ - θ₁| := by
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2)]
      calc
        2 * |Real.sin ((θ₂ - θ₁) / 2)| ≤ 2 * |(θ₂ - θ₁) / 2| := by linarith
        _ = |θ₂ - θ₁| := by
          rw [abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2)]
          ring
    have hsq : |2 * Real.sin ((θ₂ - θ₁) / 2)| ^ 2 ≤ |θ₂ - θ₁| ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) hmul 2
    simpa only [sq_abs] using hsq
  have hcoord_le : (y i0) ^ 2 + (y i1) ^ 2 ≤ ‖y‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    let s : Finset (Fin d) := {i0, i1}
    have hsum_s : (y i0) ^ 2 + (y i1) ^ 2 = ∑ i ∈ s, ‖y i‖ ^ 2 := by
      rw [Finset.sum_pair hne]
      simp only [Real.norm_eq_abs, sq_abs]
    rw [hsum_s]
    exact Finset.sum_le_univ_sum_of_nonneg fun i ↦ sq_nonneg _
  have hsq_le :
      ‖planeRotation hd θ₂ y - planeRotation hd θ₁ y‖ ^ 2 ≤ (|θ₂ - θ₁| * ‖y‖) ^ 2 := by
    rw [hsq_lhs, mul_pow, sq_abs]
    exact mul_le_mul htrig hcoord_le (by positivity) (sq_nonneg _)
  exact le_of_sq_le_sq hsq_le (mul_nonneg (abs_nonneg _) (norm_nonneg _))

end PlaneRotation

/-! ### Radial Spin Maps -/

section SpinMap

variable {d : ℕ}

/-- Radial spin map `x ↦ planeRotation hd (ψ ‖x‖) x` rotating each Euclidean sphere centered at
`0` by the angle `ψ ‖x‖` in the `(0, 1)`-plane. -/
noncomputable def spinMap (hd : 2 ≤ d) (ψ : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  planeRotation hd (ψ ‖x‖) x

/-- Definitional unfolding of `spinMap`. -/
theorem spinMap_def (hd : 2 ≤ d) (ψ : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    spinMap hd ψ x = planeRotation hd (ψ ‖x‖) x := by
  rfl

/-- Radial spin maps preserve the Euclidean norm. -/
@[simp]
theorem norm_spinMap (hd : 2 ≤ d) (ψ : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ‖spinMap hd ψ x‖ = ‖x‖ :=
  norm_planeRotation hd (ψ ‖x‖) x

/-- Composing `spinMap hd ψ` with `spinMap hd (-ψ)` yields the identity. -/
@[simp]
theorem spinMap_neg_comp (hd : 2 ≤ d) (ψ : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    spinMap hd (-ψ) (spinMap hd ψ x) = x := by
  simp [spinMap, norm_planeRotation]

/-- If `ψ` vanishes on `[t₀, ∞)`, then `spinMap hd ψ` fixes every point outside `Metric.ball 0 t₀`.
-/
theorem spinMap_eq_self_of_notMem_ball (hd : 2 ≤ d) {t₀ : ℝ} {ψ : ℝ → ℝ}
    (hψ : ∀ t, t₀ ≤ t → ψ t = 0) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∉ Metric.ball 0 t₀) :
    spinMap hd ψ x = x := by
  rw [Metric.mem_ball, dist_zero_right, not_lt] at hx
  rw [spinMap, hψ ‖x‖ hx, planeRotation_zero]

private theorem lipschitzWith_spinMap (hd : 2 ≤ d) {t₀ : ℝ} (ht₀ : 0 < t₀) {L : ℝ≥0} {ψ : ℝ → ℝ}
    (hLip : LipschitzOnWith L ψ (Set.Ici 0)) (hsupp : ∀ t, t₀ ≤ t → ψ t = 0) :
    LipschitzWith (L * ⟨t₀, ht₀.le⟩ + 1) (spinMap hd ψ) := by
  have hstep : ∀ x y : EuclideanSpace ℝ (Fin d), y ∈ Metric.ball 0 t₀ →
      dist (spinMap hd ψ y) (spinMap hd ψ x) ≤ ((L * ⟨t₀, ht₀.le⟩ + 1 : ℝ≥0) : ℝ) * dist y x := by
    intro x y hy
    rw [Metric.mem_ball, dist_zero_right] at hy
    have htri :
        dist (spinMap hd ψ y) (spinMap hd ψ x) ≤
          ‖planeRotation hd (ψ ‖y‖) y - planeRotation hd (ψ ‖x‖) y‖ +
            ‖planeRotation hd (ψ ‖x‖) (y - x)‖ := by
      rw [dist_eq_norm, spinMap, spinMap, map_sub]
      have hsplit :
          planeRotation hd (ψ ‖y‖) y - planeRotation hd (ψ ‖x‖) x =
            (planeRotation hd (ψ ‖y‖) y - planeRotation hd (ψ ‖x‖) y) +
              (planeRotation hd (ψ ‖x‖) y - planeRotation hd (ψ ‖x‖) x) := by
        abel
      rw [hsplit]
      exact norm_add_le _ _
    have hrot :
        ‖planeRotation hd (ψ ‖y‖) y - planeRotation hd (ψ ‖x‖) y‖ ≤ |ψ ‖y‖ - ψ ‖x‖| * t₀ := by
      calc
        ‖planeRotation hd (ψ ‖y‖) y - planeRotation hd (ψ ‖x‖) y‖
            ≤ |ψ ‖y‖ - ψ ‖x‖| * ‖y‖ := norm_planeRotation_sub_le hd (ψ ‖x‖) (ψ ‖y‖) y
        _ ≤ |ψ ‖y‖ - ψ ‖x‖| * t₀ :=
          mul_le_mul_of_nonneg_left hy.le (abs_nonneg _)
    have hpsi : |ψ ‖y‖ - ψ ‖x‖| ≤ (L : ℝ) * ‖y - x‖ := by
      have h1 : dist (ψ ‖y‖) (ψ ‖x‖) ≤ (L : ℝ) * dist ‖y‖ ‖x‖ :=
        lipschitzOnWith_iff_dist_le_mul.mp hLip ‖y‖ (Set.mem_Ici.mpr (norm_nonneg y))
          ‖x‖ (Set.mem_Ici.mpr (norm_nonneg x))
      rw [Real.dist_eq, Real.dist_eq] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le y x) L.coe_nonneg)
    have hterm1 : |ψ ‖y‖ - ψ ‖x‖| * t₀ ≤ (L : ℝ) * t₀ * ‖y - x‖ := by
      calc
        |ψ ‖y‖ - ψ ‖x‖| * t₀ ≤ ((L : ℝ) * ‖y - x‖) * t₀ :=
          mul_le_mul_of_nonneg_right hpsi ht₀.le
        _ = (L : ℝ) * t₀ * ‖y - x‖ := by ring
    have hterm2 : ‖planeRotation hd (ψ ‖x‖) (y - x)‖ = ‖y - x‖ :=
      norm_planeRotation hd (ψ ‖x‖) (y - x)
    calc
      dist (spinMap hd ψ y) (spinMap hd ψ x)
          ≤ |ψ ‖y‖ - ψ ‖x‖| * t₀ + ‖y - x‖ := by linarith
      _ ≤ (L : ℝ) * t₀ * ‖y - x‖ + ‖y - x‖ := by linarith
      _ = ((L * ⟨t₀, ht₀.le⟩ + 1 : ℝ≥0) : ℝ) * dist y x := by
        rw [dist_eq_norm]
        have hcoe : ((L * ⟨t₀, ht₀.le⟩ + 1 : ℝ≥0) : ℝ) = (L : ℝ) * t₀ + 1 := rfl
        rw [hcoe]
        ring
  refine lipschitzWith_iff_dist_le_mul.mpr fun x y ↦ ?_
  by_cases hy : y ∈ Metric.ball 0 t₀
  · rw [dist_comm (spinMap hd ψ x), dist_comm x y]
    exact hstep x y hy
  · by_cases hx : x ∈ Metric.ball 0 t₀
    · exact hstep y x hx
    · rw [spinMap_eq_self_of_notMem_ball hd hsupp hx, spinMap_eq_self_of_notMem_ball hd hsupp hy]
      have h1le : (1 : ℝ) ≤ ((L * ⟨t₀, ht₀.le⟩ + 1 : ℝ≥0) : ℝ) := by
        rw [NNReal.coe_add, NNReal.coe_one]
        exact le_add_of_nonneg_left (NNReal.coe_nonneg _)
      calc
        dist x y = 1 * dist x y := (one_mul _).symm
        _ ≤ ((L * ⟨t₀, ht₀.le⟩ + 1 : ℝ≥0) : ℝ) * dist x y :=
          mul_le_mul_of_nonneg_right h1le dist_nonneg

/-- If `ψ : ℝ → ℝ` is `L`-Lipschitz on `[0, ∞)` and vanishes on `[t₀, ∞)` (`0 < t₀`), then
`spinMap hd ψ` is globally `(L * t₀ + 1, L * t₀ + 1)`-bi-Lipschitz. -/
theorem biLipschitzWith_spinMap (hd : 2 ≤ d) {t₀ : ℝ} (ht₀ : 0 < t₀) {L : ℝ≥0} {ψ : ℝ → ℝ}
    (hLip : LipschitzOnWith L ψ (Set.Ici 0)) (hsupp : ∀ t, t₀ ≤ t → ψ t = 0) :
    BiLipschitzWith (L * ⟨t₀, ht₀.le⟩ + 1) (L * ⟨t₀, ht₀.le⟩ + 1) (spinMap hd ψ) := by
  have hLipNeg : LipschitzOnWith L (-ψ) (Set.Ici 0) := by
    refine lipschitzOnWith_iff_dist_le_mul.mpr fun s hs t ht ↦ ?_
    simpa only [Pi.neg_apply, dist_neg_neg] using
      lipschitzOnWith_iff_dist_le_mul.mp hLip s hs t ht
  have hsuppNeg : ∀ t, t₀ ≤ t → (-ψ) t = 0 := fun t ht ↦ by
    simp [hsupp t ht]
  have hLpos : LipschitzWith (L * ⟨t₀, ht₀.le⟩ + 1) (spinMap hd ψ) :=
    lipschitzWith_spinMap hd ht₀ hLip hsupp
  have hLneg : LipschitzWith (L * ⟨t₀, ht₀.le⟩ + 1) (spinMap hd (-ψ)) :=
    lipschitzWith_spinMap hd ht₀ hLipNeg hsuppNeg
  refine ⟨?_, hLpos⟩
  exact hLneg.to_rightInverse (fun x ↦ spinMap_neg_comp hd ψ x)

end SpinMap

/-! ### Tube-Swap Bi-Lipschitz Mappings -/

section TubeSpin

variable {d : ℕ}

private theorem tube_scale_mem_thickening (hd : 2 ≤ d) {η : ℝ} (hη0 : 0 < η)
    {z : EuclideanSpace ℝ (Fin d)}
    (hz : (2 * z ⟨0, by omega⟩) ^ 2 +
      ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ i.1 ≠ 0), ((2 + 1 / η) * z i) ^ 2 <
        (1 + 2 * η) ^ 2) :
    z ∈ Metric.thickening η
      (segment ℝ ((1 / 2 : ℝ) • EuclideanSpace.single (⟨0, by omega⟩ : Fin d) 1)
        (-(1 / 2 : ℝ) • EuclideanSpace.single (⟨0, by omega⟩ : Fin d) 1)) := by
  let i0 : Fin d := ⟨0, by omega⟩
  let e0 : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i0 1
  let x0 : EuclideanSpace ℝ (Fin d) := (1 / 2 : ℝ) • e0
  let y0 : EuclideanSpace ℝ (Fin d) := -(1 / 2 : ℝ) • e0
  let a : ℝ := z i0
  let c : ℝ := max (-1 / 2 : ℝ) (min (1 / 2 : ℝ) a)
  let q : EuclideanSpace ℝ (Fin d) := c • e0
  have hc_lo : (-1 / 2 : ℝ) ≤ c := le_max_left _ _
  have hc_hi : c ≤ 1 / 2 := max_le (by norm_num) (min_le_left _ _)
  have hq_mem : q ∈ segment ℝ x0 y0 := by
    refine ⟨1 / 2 + c, 1 / 2 - c, by linarith, by linarith, by ring, ?_⟩
    simp only [x0, y0, q, neg_smul, smul_neg, smul_smul]
    rw [← sub_eq_add_neg, ← sub_smul]
    congr 1
    ring
  let rest : Finset (Fin d) := Finset.univ.filter (fun i : Fin d ↦ i.1 ≠ 0)
  let S : ℝ := ∑ i ∈ rest, (z i) ^ 2
  have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hrest_sum :
      ∑ i ∈ rest, ((2 + 1 / η) * z i) ^ 2 = ((1 + 2 * η) / η) ^ 2 * S := by
    have hcoeff : 2 + 1 / η = (1 + 2 * η) / η := by field_simp; ring
    simp_rw [hcoeff, mul_pow, ← Finset.mul_sum, S]
  have hmain : 4 * a ^ 2 + ((1 + 2 * η) / η) ^ 2 * S < (1 + 2 * η) ^ 2 := by
    have h1 : (2 * a) ^ 2 = 4 * a ^ 2 := by ring
    change (2 * a) ^ 2 + ∑ i ∈ rest, ((2 + 1 / η) * z i) ^ 2 < (1 + 2 * η) ^ 2 at hz
    linarith [hrest_sum, h1]
  have hdist_sq : dist z q ^ 2 = (a - c) ^ 2 + S := by
    rw [dist_eq_norm, EuclideanSpace.norm_sq_eq]
    have hpart :
        ∑ i : Fin d, ‖(z - q) i‖ ^ 2 =
          ‖(z - q) i0‖ ^ 2 + ∑ i ∈ rest, ‖(z - q) i‖ ^ 2 := by
      have hcompl : Finset.univ = insert i0 rest := by
        ext i
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff,
          rest, i0]
        by_cases h : i.1 = 0
        · exact Or.inl (Fin.ext h)
        · exact Or.inr h
      have hnotmem : i0 ∉ rest := by simp [rest, i0]
      rw [hcompl, Finset.sum_insert hnotmem]
    rw [hpart]
    have h0 : ‖(z - q) i0‖ ^ 2 = (a - c) ^ 2 := by
      simp [q, e0, a, EuclideanSpace.single, Real.norm_eq_abs, sq_abs]
    have hrest : ∑ i ∈ rest, ‖(z - q) i‖ ^ 2 = S := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hne : i ≠ i0 := fun h ↦ (Finset.mem_filter.mp hi).2 (congrArg Fin.val h)
      simp [q, e0, EuclideanSpace.single, hne, Real.norm_eq_abs, sq_abs]
    rw [h0, hrest]
  have hlt_sq : (a - c) ^ 2 + S < η ^ 2 := by
    have hη_ne : η ≠ 0 := hη0.ne'
    have hmul : η ^ 2 * (4 * a ^ 2) + (1 + 2 * η) ^ 2 * S < η ^ 2 * (1 + 2 * η) ^ 2 := by
      have h := mul_lt_mul_of_pos_left hmain (sq_pos_of_pos hη0)
      have hsimp : η ^ 2 * (((1 + 2 * η) / η) ^ 2 * S) = (1 + 2 * η) ^ 2 * S := by
        field_simp
      linarith
    have hpos : 0 < (1 + 2 * η) ^ 2 := by positivity
    have hquad : ∀ u : ℝ, 0 < u →
        η ^ 2 * (1 + 2 * u) ^ 2 + (1 + 2 * η) ^ 2 * S < η ^ 2 * (1 + 2 * η) ^ 2 →
        u ^ 2 + S < η ^ 2 := by
      intro u hu0 hmul_u
      have hS0 : 0 ≤ (1 + 2 * η) ^ 2 * S := mul_nonneg (sq_nonneg _) hS_nonneg
      have hsq_u : (1 + 2 * u) ^ 2 < (1 + 2 * η) ^ 2 := by nlinarith [sq_pos_of_pos hη0]
      have hu_lt : u < η := by nlinarith
      have hdiff_id :
          η ^ 2 * (1 + 2 * u) ^ 2 - (1 + 2 * η) ^ 2 * u ^ 2 =
            (η - u) * (η + u + 4 * η * u) := by ring
      have hdiff_nonneg : 0 ≤ (η - u) * (η + u + 4 * η * u) :=
        mul_nonneg (by linarith) (by positivity)
      have hstep : (1 + 2 * η) ^ 2 * u ^ 2 ≤ η ^ 2 * (1 + 2 * u) ^ 2 := by linarith
      nlinarith
    by_cases hhi : 1 / 2 < a
    · have hc_eq : c = 1 / 2 := by
        dsimp [c]
        rw [min_eq_left hhi.le, max_eq_right (by norm_num)]
      rw [hc_eq]
      let u : ℝ := a - 1 / 2
      have hu0 : 0 < u := by dsimp [u]; linarith
      have h4a : 4 * a ^ 2 = (1 + 2 * u) ^ 2 := by dsimp [u]; ring
      rw [h4a] at hmul
      exact hquad u hu0 hmul
    · by_cases hlo : a < -1 / 2
      · have hc_eq : c = -1 / 2 := by
          dsimp [c]
          rw [min_eq_right (by linarith), max_eq_left hlo.le]
        rw [hc_eq]
        let u : ℝ := -1 / 2 - a
        have hu0 : 0 < u := by dsimp [u]; linarith
        have h4a : 4 * a ^ 2 = (1 + 2 * u) ^ 2 := by dsimp [u]; ring
        have hac : (a - -1 / 2) ^ 2 = u ^ 2 := by dsimp [u]; ring
        rw [hac]
        rw [h4a] at hmul
        exact hquad u hu0 hmul
      · have hc_eq : c = a := by
          dsimp [c]
          rw [min_eq_right (not_lt.mp hhi), max_eq_right (not_lt.mp hlo)]
        rw [hc_eq, sub_self, zero_pow two_ne_zero, zero_add]
        have hS0 : 0 ≤ η ^ 2 * (4 * a ^ 2) := by positivity
        nlinarith [sq_pos_of_pos hη0]
  have hdist_lt : dist z q < η := by
    have hsq' : dist z q ^ 2 < η ^ 2 := by linarith
    nlinarith [dist_nonneg (x := z) (y := q), hη0]
  rw [Metric.mem_thickening_iff]
  exact ⟨q, hq_mem, hdist_lt⟩

private theorem tube_spin_const_le {η : ℝ} (hη0 : 0 < η) (hη : η ≤ 1 / 2) :
    (1 / 2 : ℝ) * ((Real.pi / (2 * η)) * (1 + 2 * η) + 1) * (2 + 1 / η) ≤ 4 / η ^ 2 := by
  have hpi : Real.pi < 3.15 := Real.pi_lt_d2
  have h12 : 1 + 2 * η ≤ 2 := by linarith
  have hscale : (1 / 2 : ℝ) * (2 + 1 / η) ≤ 1 / η := by
    have h1 : (1 / 2 : ℝ) * (2 + 1 / η) = (1 + 2 * η) / (2 * η) := by field_simp; ring
    have h2 : (1 : ℝ) / η = 2 / (2 * η) := by field_simp
    rw [h1, h2]
    exact div_le_div_of_nonneg_right h12 (by positivity)
  have hspin : (Real.pi / (2 * η)) * (1 + 2 * η) + 1 ≤ Real.pi / η + 1 := by
    have hmul : (Real.pi / (2 * η)) * (1 + 2 * η) ≤ (Real.pi / (2 * η)) * 2 :=
      mul_le_mul_of_nonneg_left h12 (by positivity)
    have hsimp : (Real.pi / (2 * η)) * 2 = Real.pi / η := by field_simp
    linarith
  have hprod :
      (1 / 2 : ℝ) * ((Real.pi / (2 * η)) * (1 + 2 * η) + 1) * (2 + 1 / η) ≤
        (1 / η) * (Real.pi / η + 1) := by
    have hre :
        (1 / 2 : ℝ) * ((Real.pi / (2 * η)) * (1 + 2 * η) + 1) * (2 + 1 / η) =
          ((1 / 2 : ℝ) * (2 + 1 / η)) * ((Real.pi / (2 * η)) * (1 + 2 * η) + 1) := by ring
    rw [hre]
    exact mul_le_mul hscale hspin (by positivity) (by positivity)
  have hfinal : (1 / η) * (Real.pi / η + 1) ≤ 4 / η ^ 2 := by
    have hrew : (1 / η) * (Real.pi / η + 1) = (Real.pi + η) / η ^ 2 := by field_simp
    rw [hrew]
    exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg η)
  exact hprod.trans hfinal

/-- Normalized model tube-swap mapping: for `2 ≤ d` and `0 < η ≤ 1/2`, there exists a bijective
`(4 / η²)`-bi-Lipschitz self-map of `EuclideanSpace ℝ (Fin d)` that swaps `(1/2) • e₀` and
`-(1/2) • e₀` and equals the identity outside `Metric.thickening η (segment ℝ x₀ y₀)`. -/
theorem exists_tube_spin_model (hd : 2 ≤ d) {η : ℝ} (hη0 : 0 < η) (hη : η ≤ 1 / 2) :
    ∃ τ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
      BiLipschitzWith (Real.toNNReal (4 / η ^ 2)) (Real.toNNReal (4 / η ^ 2)) τ ∧
      Function.Bijective τ ∧
      (∀ z, z ∉ Metric.thickening η
        (segment ℝ ((1 / 2 : ℝ) • EuclideanSpace.single (⟨0, by omega⟩ : Fin d) 1)
          (-(1 / 2 : ℝ) • EuclideanSpace.single (⟨0, by omega⟩ : Fin d) 1)) → τ z = z) ∧
      τ (-(1 / 2 : ℝ) • EuclideanSpace.single (⟨0, by omega⟩ : Fin d) 1) =
        (1 / 2 : ℝ) • EuclideanSpace.single (⟨0, by omega⟩ : Fin d) 1 ∧
      τ ((1 / 2 : ℝ) • EuclideanSpace.single (⟨0, by omega⟩ : Fin d) 1) =
        -(1 / 2 : ℝ) • EuclideanSpace.single (⟨0, by omega⟩ : Fin d) 1 := by
  let i0 : Fin d := ⟨0, by omega⟩
  let e0 : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i0 1
  let x0 : EuclideanSpace ℝ (Fin d) := (1 / 2 : ℝ) • e0
  let y0 : EuclideanSpace ℝ (Fin d) := -(1 / 2 : ℝ) • e0
  let α : ℝ := 2 + 1 / η
  have hα_ge : 2 ≤ α := by
    dsimp [α]
    have : 0 < 1 / η := one_div_pos.mpr hη0
    linarith
  have hα_pos : 0 < α := by linarith
  let T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun z ↦
    WithLp.toLp 2 fun i ↦ if i.1 = 0 then 2 * z i else α * z i
  let Tinv : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun z ↦
    WithLp.toLp 2 fun i ↦ if i.1 = 0 then (1 / 2 : ℝ) * z i else α⁻¹ * z i
  have hT_left : ∀ z, Tinv (T z) = z := by
    intro z
    ext i
    dsimp [T, Tinv]
    split_ifs <;> field_simp
  have hT_right : ∀ z, T (Tinv z) = z := by
    intro z
    ext i
    dsimp [T, Tinv]
    split_ifs <;> field_simp
  have hT_lip : LipschitzWith (Real.toNNReal α) T := by
    refine lipschitzWith_iff_dist_le_mul.mpr fun z₁ z₂ ↦ ?_
    rw [Real.coe_toNNReal α hα_pos.le, dist_eq_norm, dist_eq_norm]
    have hsq : ‖T z₁ - T z₂‖ ^ 2 ≤ (α * ‖z₁ - z₂‖) ^ 2 := by
      rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, T]
      split_ifs
      · have hmul : (2 * z₁ i - 2 * z₂ i) ^ 2 = 2 ^ 2 * (z₁ i - z₂ i) ^ 2 := by ring
        rw [hmul]
        exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
      · have hmul : (α * z₁ i - α * z₂ i) ^ 2 = α ^ 2 * (z₁ i - z₂ i) ^ 2 := by ring
        rw [hmul]
    exact le_of_sq_le_sq hsq (mul_nonneg hα_pos.le (norm_nonneg _))
  have hTinv_lip : LipschitzWith (Real.toNNReal (1 / 2 : ℝ)) Tinv := by
    refine lipschitzWith_iff_dist_le_mul.mpr fun z₁ z₂ ↦ ?_
    rw [Real.coe_toNNReal (1 / 2 : ℝ) (by norm_num), dist_eq_norm, dist_eq_norm]
    have hinv_le : α⁻¹ ≤ 1 / 2 := by
      rw [one_div]
      exact inv_anti₀ (by norm_num) hα_ge
    have hsq : ‖Tinv z₁ - Tinv z₂‖ ^ 2 ≤ ((1 / 2 : ℝ) * ‖z₁ - z₂‖) ^ 2 := by
      rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, Tinv]
      split_ifs
      · have hmul : ((1 / 2 : ℝ) * z₁ i - (1 / 2 : ℝ) * z₂ i) ^ 2 =
            (1 / 2 : ℝ) ^ 2 * (z₁ i - z₂ i) ^ 2 := by ring
        rw [hmul]
      · have hmul : (α⁻¹ * z₁ i - α⁻¹ * z₂ i) ^ 2 = (α⁻¹) ^ 2 * (z₁ i - z₂ i) ^ 2 := by ring
        rw [hmul]
        have hsq' : (α⁻¹) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 :=
          pow_le_pow_left₀ (inv_nonneg.mpr hα_pos.le) hinv_le 2
        exact mul_le_mul_of_nonneg_right hsq' (sq_nonneg _)
    exact le_of_sq_le_sq hsq (mul_nonneg (by norm_num) (norm_nonneg _))
  have hT_bi : BiLipschitzWith (Real.toNNReal (1 / 2 : ℝ)) (Real.toNNReal α) T :=
    ⟨hTinv_lip.to_rightInverse hT_left, hT_lip⟩
  have hTinv_bi : BiLipschitzWith (Real.toNNReal α) (Real.toNNReal (1 / 2 : ℝ)) Tinv :=
    ⟨hT_lip.to_rightInverse hT_right, hTinv_lip⟩
  let ψ : ℝ → ℝ := fun t ↦ (Real.pi / (2 * η)) * max 0 (min (2 * η) (1 + 2 * η - t))
  have hψ_lip : LipschitzOnWith (Real.toNNReal (Real.pi / (2 * η))) ψ (Set.Ici 0) := by
    refine lipschitzOnWith_iff_dist_le_mul.mpr fun s _ t _ ↦ ?_
    rw [Real.coe_toNNReal _ (by positivity), Real.dist_eq, Real.dist_eq]
    dsimp [ψ]
    rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ Real.pi / (2 * η))]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hclamp :
        |max 0 (min (2 * η) (1 + 2 * η - s)) - max 0 (min (2 * η) (1 + 2 * η - t))| ≤
          |(1 + 2 * η - s) - (1 + 2 * η - t)| := by
      have h1 :
          |max (0 : ℝ) (min (2 * η) (1 + 2 * η - s)) -
            max (0 : ℝ) (min (2 * η) (1 + 2 * η - t))| ≤
            |min (2 * η) (1 + 2 * η - s) - min (2 * η) (1 + 2 * η - t)| := by
        rw [max_comm (0 : ℝ), max_comm (0 : ℝ)]
        exact abs_max_sub_max_le_abs _ _ (0 : ℝ)
      have h2 :
          |min (2 * η) (1 + 2 * η - s) - min (2 * η) (1 + 2 * η - t)| ≤
            |(1 + 2 * η - s) - (1 + 2 * η - t)| := by
        have hle := abs_min_sub_min_le_max (2 * η) (1 + 2 * η - s) (2 * η) (1 + 2 * η - t)
        rw [sub_self, abs_zero] at hle
        exact hle.trans (max_le (abs_nonneg _) le_rfl)
      exact h1.trans h2
    have hsub : |(1 + 2 * η - s) - (1 + 2 * η - t)| = |s - t| := by
      rw [show (1 + 2 * η - s) - (1 + 2 * η - t) = -(s - t) by ring, abs_neg]
    exact hsub ▸ hclamp
  have hψ_supp : ∀ t, 1 + 2 * η ≤ t → ψ t = 0 := by
    intro t ht
    dsimp [ψ]
    have hle : min (2 * η) (1 + 2 * η - t) ≤ 0 :=
      (min_le_right _ _).trans (by linarith)
    rw [max_eq_left hle, mul_zero]
  have hψ_one : ψ 1 = Real.pi := by
    dsimp [ψ]
    have h1 : 1 + 2 * η - 1 = 2 * η := by ring
    rw [h1, min_self, max_eq_right (by linarith)]
    field_simp
  have ht0 : 0 < 1 + 2 * η := by positivity
  let Kspin : ℝ≥0 := Real.toNNReal (Real.pi / (2 * η)) * ⟨1 + 2 * η, ht0.le⟩ + 1
  have hspin_bi : BiLipschitzWith Kspin Kspin (spinMap hd ψ) :=
    biLipschitzWith_spinMap hd ht0 hψ_lip hψ_supp
  let τ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := Tinv ∘ spinMap hd ψ ∘ T
  have hτ_bi_raw :
      BiLipschitzWith (Real.toNNReal (1 / 2 : ℝ) * Kspin * Real.toNNReal α)
        (Real.toNNReal (1 / 2 : ℝ) * (Kspin * Real.toNNReal α)) τ :=
    hTinv_bi.comp (hspin_bi.comp hT_bi)
  have hK_le : Real.toNNReal (1 / 2 : ℝ) * Kspin * Real.toNNReal α ≤
      Real.toNNReal (4 / η ^ 2) := by
    rw [← NNReal.coe_le_coe]
    have hKspin_coe : (Kspin : ℝ) = (Real.pi / (2 * η)) * (1 + 2 * η) + 1 := by
      change (Real.toNNReal (Real.pi / (2 * η)) : ℝ) * (1 + 2 * η) + 1 = _
      rw [Real.coe_toNNReal (Real.pi / (2 * η)) (by positivity)]
    rw [NNReal.coe_mul, NNReal.coe_mul, hKspin_coe,
      Real.coe_toNNReal (1 / 2 : ℝ) (by norm_num),
      Real.coe_toNNReal α hα_pos.le,
      Real.coe_toNNReal (4 / η ^ 2) (by positivity)]
    exact tube_spin_const_le hη0 hη
  have hτ_bi :
      BiLipschitzWith (Real.toNNReal (4 / η ^ 2)) (Real.toNNReal (4 / η ^ 2)) τ := by
    refine hτ_bi_raw.mono hK_le ?_
    simpa only [mul_assoc] using hK_le
  have hτ_bij : Function.Bijective τ := by
    let τinv : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := Tinv ∘ spinMap hd (-ψ) ∘ T
    refine Function.bijective_iff_has_inverse.mpr ⟨τinv, ?_, ?_⟩
    · intro z
      dsimp [τ, τinv]
      rw [hT_right, spinMap_neg_comp, hT_left]
    · intro z
      dsimp [τ, τinv]
      have hneg : spinMap hd ψ (spinMap hd (-ψ) (T z)) = T z := by
        simpa only [neg_neg] using spinMap_neg_comp hd (-ψ) (T z)
      rw [hT_right, hneg, hT_left]
  have hT_x0 : T x0 = e0 := by
    ext i
    dsimp [T, x0, e0]
    by_cases h0 : i.1 = 0
    · have hi : i = i0 := Fin.ext h0
      rw [hi]
      simp [i0]
    · have hne : i ≠ i0 := fun h ↦ h0 (congrArg Fin.val h)
      simp [h0, hne]
  have hT_y0 : T y0 = -e0 := by
    ext i
    dsimp [T, y0, e0]
    by_cases h0 : i.1 = 0
    · have hi : i = i0 := Fin.ext h0
      rw [hi]
      simp [i0]
    · have hne : i ≠ i0 := fun h ↦ h0 (congrArg Fin.val h)
      simp [h0, hne]
  have hTinv_e0 : Tinv e0 = x0 := by rw [← hT_x0, hT_left]
  have hTinv_neg_e0 : Tinv (-e0) = y0 := by rw [← hT_y0, hT_left]
  have he0_norm : ‖e0‖ = 1 := by simp [e0]
  have hτ_x0 : τ x0 = y0 := by
    dsimp [τ]
    rw [hT_x0, spinMap, he0_norm, hψ_one, planeRotation_pi_single_zero hd, hTinv_neg_e0]
  have hτ_y0 : τ y0 = x0 := by
    dsimp [τ]
    rw [hT_y0, spinMap, norm_neg, he0_norm, hψ_one, map_neg, planeRotation_pi_single_zero hd,
      neg_neg, hTinv_e0]
  have hτ_out : ∀ z, z ∉ Metric.thickening η (segment ℝ x0 y0) → τ z = z := by
    intro z hz
    have hnotball : T z ∉ Metric.ball 0 (1 + 2 * η) := by
      intro hball
      apply hz
      rw [Metric.mem_ball, dist_zero_right] at hball
      have hsq : ‖T z‖ ^ 2 < (1 + 2 * η) ^ 2 :=
        pow_lt_pow_left₀ hball (norm_nonneg _) two_ne_zero
      rw [EuclideanSpace.norm_sq_eq] at hsq
      let rest : Finset (Fin d) := Finset.univ.filter (fun i : Fin d ↦ i.1 ≠ 0)
      have hcompl : Finset.univ = insert i0 rest := by
        ext i
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff,
          rest, i0]
        by_cases h : i.1 = 0
        · exact Or.inl (Fin.ext h)
        · exact Or.inr h
      have hnotmem : i0 ∉ rest := by simp [rest, i0]
      rw [hcompl, Finset.sum_insert hnotmem] at hsq
      have hterm0 : ‖T z i0‖ ^ 2 = (2 * z i0) ^ 2 := by
        rw [Real.norm_eq_abs, sq_abs]
        simp [T, i0]
      have hrest :
          ∑ i ∈ rest, ‖T z i‖ ^ 2 = ∑ i ∈ rest, ((2 + 1 / η) * z i) ^ 2 := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hne : i.1 ≠ 0 := (Finset.mem_filter.mp hi).2
        rw [Real.norm_eq_abs, sq_abs]
        simp [T, α, hne]
      rw [hterm0, hrest] at hsq
      exact tube_scale_mem_thickening hd hη0 hsq
    dsimp [τ]
    rw [spinMap_eq_self_of_notMem_ball hd hψ_supp hnotball, hT_left]
  exact ⟨τ, hτ_bi, hτ_bij, hτ_out, hτ_y0, hτ_x0⟩

/-- For any `d ≥ 2`, points `x, y ∈ EuclideanSpace ℝ (Fin d)`, and radius `0 < r ≤ dist y x / 2`,
there exists a bijective `(4 * dist y x ^ 2 / r ^ 2)`-bi-Lipschitz self-map `τ` of
`EuclideanSpace ℝ (Fin d)` that swaps `x` and `y` and equals the identity outside
`Metric.thickening r (segment ℝ x y)`. -/
theorem exists_tube_spin (hd : 2 ≤ d) (x y : EuclideanSpace ℝ (Fin d))
    {r : ℝ} (hr0 : 0 < r) (hr : r ≤ dist y x / 2) :
    ∃ τ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
      BiLipschitzWith (Real.toNNReal (4 * dist y x ^ 2 / r ^ 2))
        (Real.toNNReal (4 * dist y x ^ 2 / r ^ 2)) τ ∧
      Function.Bijective τ ∧
      (∀ z, z ∉ Metric.thickening r (segment ℝ x y) → τ z = z) ∧
      τ y = x ∧ τ x = y := by
  let s : ℝ := dist y x
  have hs0 : 0 < s := by linarith
  let η : ℝ := r / s
  have hη0 : 0 < η := div_pos hr0 hs0
  have hη : η ≤ 1 / 2 := by
    rw [div_le_iff₀ hs0]
    linarith
  obtain ⟨τ0, hτ0_bi, hτ0_bij, hτ0_out, hτ0_y0, hτ0_x0⟩ := exists_tube_spin_model hd hη0 hη
  let i0 : Fin d := ⟨0, by omega⟩
  let e0 : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i0 1
  let x0 : EuclideanSpace ℝ (Fin d) := (1 / 2 : ℝ) • e0
  let y0 : EuclideanSpace ℝ (Fin d) := -(1 / 2 : ℝ) • e0
  let u : EuclideanSpace ℝ (Fin d) := s⁻¹ • (x - y)
  let m : EuclideanSpace ℝ (Fin d) := (1 / 2 : ℝ) • (x + y)
  have he0_norm : ‖e0‖ = 1 := by simp [e0]
  have hu_norm : ‖u‖ = 1 := by
    dsimp [u]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs0)]
    have hxy : ‖x - y‖ = s := by rw [← dist_eq_norm, dist_comm]
    rw [hxy, inv_mul_cancel₀ hs0.ne']
  let v : EuclideanSpace ℝ (Fin d) := u - e0
  let U : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
    if u = e0 then LinearMap.id
    else
      { toFun := fun z ↦ z - (2 * ⟪z, v⟫ / ‖v‖ ^ 2) • v
        map_add' := fun z₁ z₂ ↦ by
          rw [inner_add_left, mul_add, add_div, add_smul]
          abel
        map_smul' := fun c z ↦ by
          simp only [RingHom.id_apply, real_inner_smul_left,
            show 2 * (c * ⟪z, v⟫) / ‖v‖ ^ 2 = c * (2 * ⟪z, v⟫ / ‖v‖ ^ 2) by ring]
          rw [← smul_smul, ← smul_sub] }
  have hU_norm : ∀ z, ‖U z‖ = ‖z‖ := by
    intro z
    by_cases hue : u = e0
    · simp [U, hue]
    · have hv0 : v ≠ 0 := sub_ne_zero.mpr hue
      have hv_sq : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hv0)
      have hsq : ‖U z‖ ^ 2 = ‖z‖ ^ 2 := by
        simp only [U, hue, ↓reduceIte, LinearMap.coe_mk, AddHom.coe_mk]
        set c : ℝ := 2 * ⟪z, v⟫ / ‖v‖ ^ 2
        rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
          real_inner_smul_right]
        have hc : c * ‖v‖ ^ 2 = 2 * ⟪z, v⟫ := div_mul_cancel₀ _ hv_sq
        linear_combination c * hc
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have hU_invol : ∀ z, U (U z) = z := by
    intro z
    by_cases hue : u = e0
    · simp [U, hue]
    · have hv0 : v ≠ 0 := sub_ne_zero.mpr hue
      have hv_sq : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hv0)
      simp only [U, hue, ↓reduceIte, LinearMap.coe_mk, AddHom.coe_mk]
      set c : ℝ := 2 * ⟪z, v⟫ / ‖v‖ ^ 2
      have hinner : ⟪z - c • v, v⟫ = -⟪z, v⟫ := by
        rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
        have hc : c * ‖v‖ ^ 2 = 2 * ⟪z, v⟫ := div_mul_cancel₀ _ hv_sq
        linarith
      rw [hinner]
      have hneg : 2 * -⟪z, v⟫ / ‖v‖ ^ 2 = -c := by
        dsimp [c]
        ring
      rw [hneg, neg_smul, sub_neg_eq_add, sub_add_cancel]
  have hU_e0 : U e0 = u := by
    by_cases hue : u = e0
    · simp [U, hue]
    · have hv0 : v ≠ 0 := sub_ne_zero.mpr hue
      have hv_sq : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hv0)
      simp only [U, hue, ↓reduceIte, LinearMap.coe_mk, AddHom.coe_mk]
      have hv_norm : ‖v‖ ^ 2 = 2 - 2 * ⟪e0, u⟫ := by
        dsimp [v]
        rw [norm_sub_sq_real, hu_norm, he0_norm, real_inner_comm]
        ring
      have hinner : 2 * ⟪e0, v⟫ = -‖v‖ ^ 2 := by
        dsimp [v]
        rw [inner_sub_right, real_inner_self_eq_norm_sq, he0_norm]
        linarith
      rw [hinner, neg_div, div_self hv_sq, neg_one_smul, sub_neg_eq_add]
      dsimp [v]
      abel
  let A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun z ↦ m + s • U z
  let Ainv : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun w ↦ s⁻¹ • U (w - m)
  have hA_left : ∀ z, Ainv (A z) = z := by
    intro z
    dsimp [A, Ainv]
    rw [add_sub_cancel_left, map_smul, hU_invol, smul_smul, inv_mul_cancel₀ hs0.ne', one_smul]
  have hA_right : ∀ w, A (Ainv w) = w := by
    intro w
    dsimp [A, Ainv]
    rw [map_smul, hU_invol, smul_smul, mul_inv_cancel₀ hs0.ne', one_smul, add_sub_cancel]
  have hA_dist : ∀ z₁ z₂, dist (A z₁) (A z₂) = s * dist z₁ z₂ := by
    intro z₁ z₂
    dsimp [A]
    rw [dist_eq_norm, dist_eq_norm, add_sub_add_left_eq_sub, ← smul_sub, ← map_sub,
      norm_smul, Real.norm_eq_abs, abs_of_pos hs0, hU_norm]
  have hAinv_dist : ∀ w₁ w₂, dist (Ainv w₁) (Ainv w₂) = s⁻¹ * dist w₁ w₂ := by
    intro w₁ w₂
    have h := hA_dist (Ainv w₁) (Ainv w₂)
    rw [hA_right, hA_right] at h
    rw [h, ← mul_assoc, inv_mul_cancel₀ hs0.ne', one_mul]
  have hA_x0 : A x0 = x := by
    dsimp [A, x0, m]
    rw [map_smul, hU_e0]
    dsimp [u]
    rw [smul_smul, smul_smul, show s * (1 / 2 : ℝ) * s⁻¹ = (1 / 2 : ℝ) by field_simp]
    rw [smul_add, smul_sub]
    module
  have hA_y0 : A y0 = y := by
    dsimp [A, y0, m]
    rw [neg_smul, map_neg, map_smul, hU_e0]
    dsimp [u]
    rw [smul_neg, smul_smul, smul_smul,
      show s * (1 / 2 : ℝ) * s⁻¹ = (1 / 2 : ℝ) by field_simp]
    rw [smul_add, smul_sub]
    module
  have hA_comb : ∀ a b : ℝ, a + b = 1 → A (a • x0 + b • y0) = a • x + b • y := by
    intro a b hab
    rw [← hA_x0, ← hA_y0]
    dsimp only [A]
    rw [U.map_add, U.map_smul a x0, U.map_smul b y0, smul_add, smul_add, smul_add,
      smul_smul s a (U x0), smul_smul s b (U y0), smul_smul a s (U x0), smul_smul b s (U y0),
      mul_comm s a, mul_comm s b]
    calc
      m + ((a * s) • U x0 + (b * s) • U y0)
          = (a + b) • m + ((a * s) • U x0 + (b * s) • U y0) := by rw [hab, one_smul]
      _ = (a • m + (a * s) • U x0) + (b • m + (b * s) • U y0) := by
          rw [add_smul]
          abel
  have hA_seg : A '' segment ℝ x0 y0 = segment ℝ x y := by
    ext w
    constructor
    · rintro ⟨q, ⟨a, b, ha, hb, hab, rfl⟩, rfl⟩
      exact ⟨a, b, ha, hb, hab, (hA_comb a b hab).symm⟩
    · rintro ⟨a, b, ha, hb, hab, rfl⟩
      exact ⟨a • x0 + b • y0, ⟨a, b, ha, hb, hab, rfl⟩, hA_comb a b hab⟩
  have hthick : ∀ w, w ∈ Metric.thickening r (segment ℝ x y) ↔
      Ainv w ∈ Metric.thickening η (segment ℝ x0 y0) := by
    intro w
    rw [Metric.mem_thickening_iff, Metric.mem_thickening_iff]
    constructor
    · rintro ⟨q, hq, hdist⟩
      rw [← hA_seg] at hq
      obtain ⟨q0, hq0, rfl⟩ := hq
      refine ⟨q0, hq0, ?_⟩
      have h1 : dist (Ainv w) q0 = s⁻¹ * dist w (A q0) := by
        simpa only [hA_left] using hAinv_dist w (A q0)
      rw [h1]
      dsimp [η]
      rw [div_eq_inv_mul]
      exact mul_lt_mul_of_pos_left hdist (inv_pos.mpr hs0)
    · rintro ⟨q0, hq0, hdist⟩
      refine ⟨A q0, hA_seg ▸ Set.mem_image_of_mem A hq0, ?_⟩
      have h1 : dist w (A q0) = s * dist (Ainv w) q0 := by
        simpa only [hA_right] using hA_dist (Ainv w) q0
      rw [h1]
      have hr_eq : r = s * η := by
        dsimp [η]
        field_simp
      rw [hr_eq]
      exact mul_lt_mul_of_pos_left hdist hs0
  let τ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := A ∘ τ0 ∘ Ainv
  have hK_eq : Real.toNNReal (4 / η ^ 2) = Real.toNNReal (4 * dist y x ^ 2 / r ^ 2) := by
    congr 1
    dsimp [η, s]
    field_simp
  have hτ_bi :
      BiLipschitzWith (Real.toNNReal (4 * dist y x ^ 2 / r ^ 2))
        (Real.toNNReal (4 * dist y x ^ 2 / r ^ 2)) τ := by
    rw [← hK_eq, biLipschitzWith_iff_dist]
    intro w₁ w₂
    obtain ⟨hlo, hhi⟩ := biLipschitzWith_iff_dist.mp hτ0_bi (Ainv w₁) (Ainv w₂)
    constructor
    · calc
        dist w₁ w₂ = s * dist (Ainv w₁) (Ainv w₂) := by
          rw [hAinv_dist, ← mul_assoc, mul_inv_cancel₀ hs0.ne', one_mul]
        _ ≤ s * (↑(Real.toNNReal (4 / η ^ 2)) * dist (τ0 (Ainv w₁)) (τ0 (Ainv w₂))) :=
          mul_le_mul_of_nonneg_left hlo hs0.le
        _ = ↑(Real.toNNReal (4 / η ^ 2)) * dist (τ w₁) (τ w₂) := by
          dsimp [τ]
          rw [hA_dist]
          ring
    · calc
        dist (τ w₁) (τ w₂) = s * dist (τ0 (Ainv w₁)) (τ0 (Ainv w₂)) := hA_dist _ _
        _ ≤ s * (↑(Real.toNNReal (4 / η ^ 2)) * dist (Ainv w₁) (Ainv w₂)) :=
          mul_le_mul_of_nonneg_left hhi hs0.le
        _ = ↑(Real.toNNReal (4 / η ^ 2)) * dist w₁ w₂ := by
          rw [hAinv_dist]
          have : s * s⁻¹ = 1 := mul_inv_cancel₀ hs0.ne'
          linear_combination ↑(Real.toNNReal (4 / η ^ 2)) * dist w₁ w₂ * this
  have hA_bij : Function.Bijective A :=
    Function.bijective_iff_has_inverse.mpr ⟨Ainv, hA_left, hA_right⟩
  have hAinv_bij : Function.Bijective Ainv :=
    Function.bijective_iff_has_inverse.mpr ⟨A, hA_right, hA_left⟩
  have hτ_bij : Function.Bijective τ := hA_bij.comp (hτ0_bij.comp hAinv_bij)
  have hτ_out : ∀ z, z ∉ Metric.thickening r (segment ℝ x y) → τ z = z := by
    intro z hz
    dsimp [τ]
    rw [hτ0_out (Ainv z) (fun h ↦ hz ((hthick z).mpr h)), hA_right]
  have hτ_y : τ y = x := by
    dsimp [τ]
    rw [← hA_y0, hA_left, hτ0_y0, hA_x0]
  have hτ_x : τ x = y := by
    dsimp [τ]
    rw [← hA_x0, hA_left, hτ0_x0, hA_y0]
  exact ⟨τ, hτ_bi, hτ_bij, hτ_out, hτ_y, hτ_x⟩

end TubeSpin

end Papers.arxiv_2507_22007

end
