module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicholas J. Daras, "Conformal
   dimensionality reduction / increase", arXiv:2512.11916 (v1),
   https://arxiv.org/abs/2512.11916. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_11916.DimensionalityIncrease

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Increase Obstructions, Refutations of Theorem 5, and Sharp Repaired Theorems

Formalization of the finite-dataset Euclidean angle-preservation counterexamples, Case-2
refutations of Theorem 5 across all $D < D'$, and sharp repaired dimensionality increase theorems
(both via globally conformal spherical lifting into $\mathcal{S}^{D'} \setminus \{\mathsf{N}\}$
and via isometric zero-padding) from Section 3 of Nicholas J. Daras,
*Conformal dimensionality reduction / increase* (`arXiv:2512.11916v1`).

## Main declarations

* `Papers.arxiv_2512_11916.not_pointAnglePreserving_stereoIncrease`,
  `Papers.arxiv_2512_11916.not_isPointAnglePreserving_stereoIncrease`,
  `Papers.arxiv_2512_11916.not_centralAnglePreserving_stereoIncrease`,
  `Papers.arxiv_2512_11916.not_isCentralAnglePreserving_stereoIncrease`,
  `Papers.arxiv_2512_11916.not_pointAnglePreserving_stereoIncrease_forall`,
  `Papers.arxiv_2512_11916.not_isPointAnglePreserving_stereoIncrease_forall`,
  `Papers.arxiv_2512_11916.not_centralAnglePreserving_stereoIncrease_forall`,
  `Papers.arxiv_2512_11916.not_isCentralAnglePreserving_stereoIncrease_forall`,
  `Papers.arxiv_2512_11916.theorem5_algorithm_refutation`,
  `Papers.arxiv_2512_11916.theorem5_hypotheses_nonvacuous`: explicit counterexamples and
  Case-2 refutations across all $D < D'$.
* `Papers.arxiv_2512_11916.repaired_dimensionality_increase_conformal`,
  `Papers.arxiv_2512_11916.padZeroEmbed`,
  `Papers.arxiv_2512_11916.padZeroEmbedOpsCount`,
  `Papers.arxiv_2512_11916.repaired_dimensionality_increase_isometric`,
  `Papers.arxiv_2512_11916.exists_polynomialTime_anglePreserving_increase`: sharp repaired
  dimensionality increase theorems via conformal spherical lifting and isometric zero-padding.

## Source correspondence

* Section 3 (Theorem 5) of Nicholas J. Daras, *Conformal dimensionality reduction / increase*
  (`arXiv:2512.11916v1`): counterexamples to discrete Euclidean angle preservation under
  `stereoIncrease` and sharp conformal and isometric repairs.
-/

public section

noncomputable section

open Metric Set
open scoped ContDiff RealInnerProductSpace

namespace Papers.arxiv_2512_11916

/-! ### Counterexamples Refuting Finite Euclidean Angle Preservation -/

private theorem norm_sq_fin2 (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

private theorem stereoIncrease_one_two_coords (x : EuclideanSpace ℝ (Fin 2)) :
    stereoIncrease 1 2 x 0 = 2 * x 0 / ((x 0) ^ 2 + (x 1) ^ 2 + 1) ∧
    stereoIncrease 1 2 x 1 = 2 * x 1 / ((x 0) ^ 2 + (x 1) ^ 2 + 1) ∧
    stereoIncrease 1 2 x 2 = ((x 0) ^ 2 + (x 1) ^ 2 - 1) / ((x 0) ^ 2 + (x 1) ^ 2 + 1) := by
  rw [stereoIncrease_succ_self, stereoIncreaseStep_apply]
  have h0 : stereoInvAmbient 2 x 0 = stereoInvAmbient 2 x (Fin.castSucc 0) := rfl
  have h1 : stereoInvAmbient 2 x 1 = stereoInvAmbient 2 x (Fin.castSucc 1) := rfl
  have h2 : stereoInvAmbient 2 x 2 = stereoInvAmbient 2 x (Fin.last 2) := rfl
  rw [h0, h1, h2, stereoInvAmbient_apply_castSucc, stereoInvAmbient_apply_castSucc,
    stereoInvAmbient_apply_last, norm_sq_fin2]
  exact ⟨rfl, rfl, rfl⟩

private theorem stereoIncrease_one_two_eval (a b : ℝ) :
    stereoIncrease 1 2 (WithLp.toLp 2 ![a, b]) =
      WithLp.toLp 2
        ![2 * a / (a ^ 2 + b ^ 2 + 1),
          2 * b / (a ^ 2 + b ^ 2 + 1),
          (a ^ 2 + b ^ 2 - 1) / (a ^ 2 + b ^ 2 + 1)] := by
  obtain ⟨h0, h1, h2⟩ := stereoIncrease_one_two_coords (WithLp.toLp 2 ![a, b])
  have hx0 : (WithLp.toLp 2 ![a, b] : EuclideanSpace ℝ (Fin 2)) 0 = a := rfl
  have hx1 : (WithLp.toLp 2 ![a, b] : EuclideanSpace ℝ (Fin 2)) 1 = b := rfl
  rw [hx0, hx1] at h0 h1 h2
  ext i
  fin_cases i
  · change stereoIncrease 1 2 (WithLp.toLp 2 ![a, b]) 0 = 2 * a / (a ^ 2 + b ^ 2 + 1)
    exact h0
  · change stereoIncrease 1 2 (WithLp.toLp 2 ![a, b]) 1 = 2 * b / (a ^ 2 + b ^ 2 + 1)
    exact h1
  · change stereoIncrease 1 2 (WithLp.toLp 2 ![a, b]) 2 =
      (a ^ 2 + b ^ 2 - 1) / (a ^ 2 + b ^ 2 + 1)
    exact h2

/-- Explicit 3-point dataset in $\mathbb{R}^2$ (`(1, 0)`, `(0, 0)`, `(0, 1)`) forming a right angle
$\pi / 2$ whose image under `stereoIncrease 1 2` in $\mathbb{R}^3$ (`(1, 0, 0)`, `(0, 0, -1)`,
`(0, 1, 0)`) forms an angle of $\pi / 3 \ne \pi / 2$. -/
theorem not_pointAnglePreserving_stereoIncrease :
    ∃ x₀ x₁ x₂ : EuclideanSpace ℝ (Fin 2),
      InnerProductGeometry.angle (x₀ - x₁) (x₂ - x₁) = Real.pi / 2 ∧
      stereoIncrease 1 2 x₀ = WithLp.toLp 2 ![1, 0, 0] ∧
      stereoIncrease 1 2 x₁ = WithLp.toLp 2 ![0, 0, -1] ∧
      stereoIncrease 1 2 x₂ = WithLp.toLp 2 ![0, 1, 0] ∧
      InnerProductGeometry.angle
        (stereoIncrease 1 2 x₀ - stereoIncrease 1 2 x₁)
        (stereoIncrease 1 2 x₂ - stereoIncrease 1 2 x₁) = Real.pi / 3 ∧
      InnerProductGeometry.angle
        (stereoIncrease 1 2 x₀ - stereoIncrease 1 2 x₁)
        (stereoIncrease 1 2 x₂ - stereoIncrease 1 2 x₁) ≠
      InnerProductGeometry.angle (x₀ - x₁) (x₂ - x₁) := by
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let x₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 0]
  let x₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  have hy₀ : stereoIncrease 1 2 x₀ = WithLp.toLp 2 ![1, 0, 0] := by
    rw [stereoIncrease_one_two_eval]
    ext i; fin_cases i <;> norm_num
  have hy₁ : stereoIncrease 1 2 x₁ = WithLp.toLp 2 ![0, 0, -1] := by
    rw [stereoIncrease_one_two_eval]
    ext i; fin_cases i <;> norm_num
  have hy₂ : stereoIncrease 1 2 x₂ = WithLp.toLp 2 ![0, 1, 0] := by
    rw [stereoIncrease_one_two_eval]
    ext i; fin_cases i <;> norm_num
  have hright : InnerProductGeometry.angle (x₀ - x₁) (x₂ - x₁) = Real.pi / 2 := by
    rw [← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two]
    simp [x₀, x₁, x₂, PiLp.inner_apply, Fin.sum_univ_two]
  have hleft :
      InnerProductGeometry.angle
        (stereoIncrease 1 2 x₀ - stereoIncrease 1 2 x₁)
        (stereoIncrease 1 2 x₂ - stereoIncrease 1 2 x₁) = Real.pi / 3 := by
    rw [hy₀, hy₁, hy₂]
    set u : EuclideanSpace ℝ (Fin 3) :=
      WithLp.toLp 2 ![1, 0, 0] - WithLp.toLp 2 ![0, 0, -1]
    set v : EuclideanSpace ℝ (Fin 3) :=
      WithLp.toLp 2 ![0, 1, 0] - WithLp.toLp 2 ![0, 0, -1]
    have hinner : ⟪u, v⟫ = 1 := by
      simp [u, v, PiLp.inner_apply, Fin.sum_univ_three]
    have hnu_sq : ‖u‖ ^ 2 = 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
      simp [u]
      norm_num
    have hnv_sq : ‖v‖ ^ 2 = 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
      simp [v]
      norm_num
    rw [InnerProductGeometry.angle, hinner, ← Real.sqrt_sq (norm_nonneg u), hnu_sq,
      ← Real.sqrt_sq (norm_nonneg v), hnv_sq, Real.mul_self_sqrt zero_le_two,
      ← Real.cos_pi_div_three, Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]
  refine ⟨x₀, x₁, x₂, hright, hy₀, hy₁, hy₂, hleft, ?_⟩
  rw [hleft, hright]
  linarith [Real.pi_pos]

/-- `stereoIncrease 1 2` is not point-angle preserving. -/
theorem not_isPointAnglePreserving_stereoIncrease :
    ¬ IsPointAnglePreserving (stereoIncrease 1 2) := by
  intro h
  obtain ⟨x₀, x₁, x₂, _, _, _, _, _, hne⟩ := not_pointAnglePreserving_stereoIncrease
  exact hne (h x₀ x₁ x₂)

/-- Explicit 2-point dataset in $\mathbb{R}^2$ (`(1, 0)` and `(2, 0)`) with central angle `0` whose
images under `stereoIncrease 1 2` are `(1, 0, 0)` and `(4/5, 0, 3/5)` with nonzero central
angle. -/
theorem not_centralAnglePreserving_stereoIncrease :
    ∃ u₀ u₁ : EuclideanSpace ℝ (Fin 2),
      u₀ ≠ 0 ∧ u₁ ≠ 0 ∧
      InnerProductGeometry.angle u₀ u₁ = 0 ∧
      stereoIncrease 1 2 u₀ = WithLp.toLp 2 ![1, 0, 0] ∧
      stereoIncrease 1 2 u₁ = WithLp.toLp 2 ![4 / 5, 0, 3 / 5] ∧
      InnerProductGeometry.angle (stereoIncrease 1 2 u₀) (stereoIncrease 1 2 u₁) ≠ 0 := by
  let u₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let u₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]
  have hu₀_ne : u₀ ≠ 0 := by
    intro h
    have h0 := congrArg (fun v ↦ v 0) h
    simp [u₀] at h0
  have hu₁_ne : u₁ ≠ 0 := by
    intro h
    have h0 := congrArg (fun v ↦ v 0) h
    simp [u₁] at h0
  have hy₀ : stereoIncrease 1 2 u₀ = WithLp.toLp 2 ![1, 0, 0] := by
    rw [stereoIncrease_one_two_eval]
    ext i; fin_cases i <;> norm_num
  have hy₁ : stereoIncrease 1 2 u₁ = WithLp.toLp 2 ![4 / 5, 0, 3 / 5] := by
    rw [stereoIncrease_one_two_eval]
    ext i; fin_cases i <;> norm_num
  have hu₁_eq : u₁ = (2 : ℝ) • u₀ := by
    ext i
    fin_cases i <;> simp [u₀, u₁]
  refine ⟨u₀, u₁, hu₀_ne, hu₁_ne, ?_, hy₀, hy₁, ?_⟩
  · rw [hu₁_eq, InnerProductGeometry.angle_smul_right_of_pos u₀ u₀ zero_lt_two,
      InnerProductGeometry.angle_self hu₀_ne]
  · intro hang
    obtain ⟨_, r, _, hr⟩ := InnerProductGeometry.angle_eq_zero_iff.mp hang
    rw [hy₀, hy₁] at hr
    have h2 := congrArg (fun v ↦ v 2) hr
    simp at h2

/-- `stereoIncrease 1 2` is not central-angle preserving. -/
theorem not_isCentralAnglePreserving_stereoIncrease :
    ¬ IsCentralAnglePreserving (stereoIncrease 1 2) := by
  intro h
  obtain ⟨u₀, u₁, _, _, hang0, _, _, hne⟩ := not_centralAnglePreserving_stereoIncrease
  exact hne ((h u₀ u₁).trans hang0)

/-- For all `D < D'`, there exists an injective $3$-point dataset in $\mathbb{R}^{D+1}$ with nonzero
mean whose straight vertex angle $\pi$ is distorted to an angle strictly different from $\pi$ under
`stereoIncreaseDataset D D'`. -/
theorem not_pointAnglePreserving_stereoIncrease_forall {D D' : ℕ} (h : D < D') :
    ∃ X : Dataset 3 D,
      Function.Injective X ∧
      datasetMean 3 D X ≠ 0 ∧
      InnerProductGeometry.angle (X 0 - X 1) (X 2 - X 1) = Real.pi ∧
      InnerProductGeometry.angle
        (stereoIncreaseDataset D D' X 0 - stereoIncreaseDataset D D' X 1)
        (stereoIncreaseDataset D D' X 2 - stereoIncreaseDataset D D' X 1) ≠ Real.pi := by
  let e₀ : EuclideanSpace ℝ (Fin (D + 1)) := EuclideanSpace.single (0 : Fin (D + 1)) (1 : ℝ)
  let X : Dataset 3 D := ![0, e₀, (2 : ℝ) • e₀]
  have he₀_ne : e₀ ≠ 0 := by
    intro h0
    have hc := congrArg (fun v : EuclideanSpace ℝ (Fin (D + 1)) ↦ v 0) h0
    simp [e₀] at hc
  have hX_inj : Function.Injective X := by
    intro μ ν hμν
    fin_cases μ <;> fin_cases ν
    · rfl
    · have hc := congrArg (fun v : EuclideanSpace ℝ (Fin (D + 1)) ↦ v 0) hμν
      simp [X, e₀] at hc
    · have hc := congrArg (fun v : EuclideanSpace ℝ (Fin (D + 1)) ↦ v 0) hμν
      simp [X, e₀] at hc
    · have hc := congrArg (fun v : EuclideanSpace ℝ (Fin (D + 1)) ↦ v 0) hμν
      simp [X, e₀] at hc
    · rfl
    · have hc := congrArg (fun v : EuclideanSpace ℝ (Fin (D + 1)) ↦ v 0) hμν
      simp [X, e₀] at hc
    · have hc := congrArg (fun v : EuclideanSpace ℝ (Fin (D + 1)) ↦ v 0) hμν
      simp [X, e₀] at hc
    · have hc := congrArg (fun v : EuclideanSpace ℝ (Fin (D + 1)) ↦ v 0) hμν
      simp [X, e₀] at hc
    · rfl
  have hX_mean : datasetMean 3 D X ≠ 0 := by
    intro hmean
    have hc := congrArg (fun v : EuclideanSpace ℝ (Fin (D + 1)) ↦ v 0) hmean
    rw [datasetMean_apply, Fin.sum_univ_three] at hc
    simp [X, e₀] at hc
    norm_num at hc
  have hX_ang : InnerProductGeometry.angle (X 0 - X 1) (X 2 - X 1) = Real.pi := by
    have h01 : X 0 - X 1 = -e₀ := by simp [X]
    have h21 : X 2 - X 1 = e₀ := by simp [X, two_smul]
    rw [h01, h21, InnerProductGeometry.angle_neg_left,
      InnerProductGeometry.angle_self he₀_ne, sub_zero]
  refine ⟨X, hX_inj, hX_mean, hX_ang, ?_⟩
  intro hang
  set Y : Dataset 3 D' := stereoIncreaseDataset D D' X
  have hY_inj : Function.Injective Y :=
    injective_stereoIncrease_dataset D D' 3 h.le hX_inj
  have hu_ne : Y 0 - Y 1 ≠ 0 := sub_ne_zero.mpr (hY_inj.ne (by decide))
  have hn0 : ‖Y 0‖ = 1 :=
    mem_sphere_zero_iff_norm.mp (stereoIncrease_mem_sphere D D' h (X 0))
  have hn1 : ‖Y 1‖ = 1 :=
    mem_sphere_zero_iff_norm.mp (stereoIncrease_mem_sphere D D' h (X 1))
  have hn2 : ‖Y 2‖ = 1 :=
    mem_sphere_zero_iff_norm.mp (stereoIncrease_mem_sphere D D' h (X 2))
  obtain ⟨_, r, hr_neg, hr_eq⟩ := InnerProductGeometry.angle_eq_pi_iff.mp hang
  set u : EuclideanSpace ℝ (Fin (D' + 1)) := Y 0 - Y 1
  have hY0_eq : Y 0 = Y 1 + u := (add_sub_cancel (Y 1) (Y 0)).symm
  have hY2_eq : Y 2 = Y 1 + r • u := by
    rw [← hr_eq, add_sub_cancel]
  have hsq0 : ‖Y 1 + u‖ ^ 2 = 1 := by
    rw [← hY0_eq, hn0, one_pow]
  have hsq2 : ‖Y 1 + r • u‖ ^ 2 = 1 := by
    rw [← hY2_eq, hn2, one_pow]
  rw [norm_add_sq_real, hn1, one_pow] at hsq0
  rw [norm_add_sq_real, hn1, one_pow, inner_smul_right, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs] at hsq2
  have hinner : 2 * ⟪Y 1, u⟫ = -‖u‖ ^ 2 := by linarith
  have hprod : r * (r - 1) * ‖u‖ ^ 2 = 0 := by
    calc
      r * (r - 1) * ‖u‖ ^ 2
          = (1 + 2 * (r * ⟪Y 1, u⟫) + r ^ 2 * ‖u‖ ^ 2) - 1 - r * (2 * ⟪Y 1, u⟫ + ‖u‖ ^ 2) := by
            ring
      _ = 1 - 1 - r * 0 := by rw [hsq2, hinner]; ring
      _ = 0 := by ring
  have hr_ne : r ≠ 0 := hr_neg.ne
  have hr1_ne : r - 1 ≠ 0 := by linarith
  have hu_sq_ne : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu_ne)
  exact mul_ne_zero (mul_ne_zero hr_ne hr1_ne) hu_sq_ne hprod

/-- For all `D < D'`, `stereoIncrease D D'` is not point-angle preserving. -/
theorem not_isPointAnglePreserving_stereoIncrease_forall {D D' : ℕ} (h : D < D') :
    ¬ IsPointAnglePreserving (stereoIncrease D D') := by
  intro hp
  obtain ⟨X, _, _, hX_ang, hY_ang⟩ := not_pointAnglePreserving_stereoIncrease_forall h
  exact hY_ang ((hp (X 0) (X 1) (X 2)).trans hX_ang)

/-- For all `D < D'`, there exist nonzero collinear vectors `u₀, u₁` in $\mathbb{R}^{D+1}$ with
central angle `0` whose images under `stereoIncrease D D'` have nonzero central angle. -/
theorem not_centralAnglePreserving_stereoIncrease_forall {D D' : ℕ} (h : D < D') :
    ∃ u₀ u₁ : EuclideanSpace ℝ (Fin (D + 1)),
      u₀ ≠ 0 ∧ u₁ ≠ 0 ∧
      InnerProductGeometry.angle u₀ u₁ = 0 ∧
      InnerProductGeometry.angle (stereoIncrease D D' u₀) (stereoIncrease D D' u₁) ≠ 0 := by
  let u₀ : EuclideanSpace ℝ (Fin (D + 1)) := EuclideanSpace.single (0 : Fin (D + 1)) (1 : ℝ)
  let u₁ : EuclideanSpace ℝ (Fin (D + 1)) := (2 : ℝ) • u₀
  have hu₀_ne : u₀ ≠ 0 := by
    intro h0
    have hc := congrArg (fun v : EuclideanSpace ℝ (Fin (D + 1)) ↦ v 0) h0
    simp [u₀] at hc
  have hu₁_ne : u₁ ≠ 0 := smul_ne_zero two_ne_zero hu₀_ne
  refine ⟨u₀, u₁, hu₀_ne, hu₁_ne, ?_, ?_⟩
  · rw [InnerProductGeometry.angle_smul_right_of_pos u₀ u₀ zero_lt_two,
      InnerProductGeometry.angle_self hu₀_ne]
  · intro hang
    obtain ⟨_, r, hr_pos, hr_eq⟩ := InnerProductGeometry.angle_eq_zero_iff.mp hang
    have hn0 : ‖stereoIncrease D D' u₀‖ = 1 :=
      mem_sphere_zero_iff_norm.mp (stereoIncrease_mem_sphere D D' h u₀)
    have hn1 : ‖stereoIncrease D D' u₁‖ = 1 :=
      mem_sphere_zero_iff_norm.mp (stereoIncrease_mem_sphere D D' h u₁)
    have hnorm := congrArg norm hr_eq
    rw [norm_smul, Real.norm_of_nonneg hr_pos.le, hn0, hn1, mul_one] at hnorm
    rw [← hnorm, one_smul] at hr_eq
    have hu_eq : u₁ = u₀ := injective_stereoIncrease D D' h.le hr_eq
    have hc := congrArg (fun v : EuclideanSpace ℝ (Fin (D + 1)) ↦ v 0) hu_eq
    simp [u₁, u₀] at hc

/-- For all `D < D'`, `stereoIncrease D D'` is not central-angle preserving. -/
theorem not_isCentralAnglePreserving_stereoIncrease_forall {D D' : ℕ} (h : D < D') :
    ¬ IsCentralAnglePreserving (stereoIncrease D D') := by
  intro hc
  obtain ⟨u₀, u₁, _, _, hang0, hne⟩ := not_centralAnglePreserving_stereoIncrease_forall h
  exact hne ((hc u₀ u₁).trans hang0)

/-- Counterexample refutation showing that the iterated inverse-stereographic dataset algorithm
`stereoIncreaseDataset D D'` does not preserve Euclidean vertex angles for any `D < D'`, even on
injective datasets with nonzero mean. -/
theorem theorem5_algorithm_refutation {D D' : ℕ} (h : D < D') :
    ∃ X : Dataset 3 D,
      Function.Injective X ∧
      datasetMean 3 D X ≠ 0 ∧
      ¬ (Function.Injective (stereoIncreaseDataset D D' X) ∧
        ∀ ν μ κ : Fin 3,
          InnerProductGeometry.angle
            (stereoIncreaseDataset D D' X ν - stereoIncreaseDataset D D' X μ)
            (stereoIncreaseDataset D D' X κ - stereoIncreaseDataset D D' X μ) =
          InnerProductGeometry.angle (X ν - X μ) (X κ - X μ)) := by
  obtain ⟨X, hX_inj, hX_mean, hX_ang, hY_ang⟩ := not_pointAnglePreserving_stereoIncrease_forall h
  refine ⟨X, hX_inj, hX_mean, ?_⟩
  rintro ⟨_, hang⟩
  exact hY_ang ((hang 0 1 2).trans hX_ang)

/-- Non-vacuity witness showing that the dimension-increase hypotheses (`D < D'`, dataset
injectivity, and nonzero mean) are jointly satisfiable on a non-degenerate dataset. -/
theorem theorem5_hypotheses_nonvacuous :
    ∃ (D D' n : ℕ) (X : Dataset n D),
      D < D' ∧ Function.Injective X ∧ datasetMean n D X ≠ 0 := by
  obtain ⟨X, hX_inj, hX_mean, _, _⟩ :=
    not_pointAnglePreserving_stereoIncrease_forall (D := 0) (D' := 1) Nat.zero_lt_one
  exact ⟨0, 1, 3, X, Nat.zero_lt_one, hX_inj, hX_mean⟩

/-! ### Sharp Repaired Dimensionality Increase Theorems -/

/-- Sharp repaired conformal dimensionality increase theorem: for `D < D'`, `stereoIncrease D D'`
is an injective smooth and real-analytic globally conformal topological embedding mapping
$\mathbb{R}^{D+1}$ into $\mathcal{S}^{D'} \setminus \{\mathsf{N}\} \subset \mathbb{R}^{D'+1}$,
preserving all infinitesimal angles between curves at every point and all Möbius cross-ratios,
in `increaseOpsCount n D D'` arithmetic operations. -/
theorem repaired_dimensionality_increase_conformal (D D' : ℕ) (h : D < D') :
    Function.Injective (stereoIncrease D D') ∧
    ContDiff ℝ (⊤ : ℕ∞) (stereoIncrease D D') ∧
    ContDiff ℝ ω (stereoIncrease D D') ∧
    Conformal (stereoIncrease D D') ∧
    Topology.IsEmbedding (stereoIncrease D D') ∧
    (∀ x, stereoIncrease D D' x ∈
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (D' + 1))) 1 \ {northPole D'}) ∧
    (∀ x u v,
      InnerProductGeometry.angle
        (fderiv ℝ (stereoIncrease D D') x u)
        (fderiv ℝ (stereoIncrease D D') x v) =
      InnerProductGeometry.angle u v) ∧
    (∀ {γ₁ γ₂ : ℝ → EuclideanSpace ℝ (Fin (D + 1))} {t₀ : ℝ},
      γ₁ t₀ = γ₂ t₀ → DifferentiableAt ℝ γ₁ t₀ → DifferentiableAt ℝ γ₂ t₀ →
      InnerProductGeometry.angle
        (deriv (stereoIncrease D D' ∘ γ₁) t₀)
        (deriv (stereoIncrease D D' ∘ γ₂) t₀) =
      InnerProductGeometry.angle (deriv γ₁ t₀) (deriv γ₂ t₀)) ∧
    (∀ a b c d, a ≠ d → b ≠ c →
      dist (stereoIncrease D D' a) (stereoIncrease D D' c) *
          dist (stereoIncrease D D' b) (stereoIncrease D D' d) /
        (dist (stereoIncrease D D' a) (stereoIncrease D D' d) *
          dist (stereoIncrease D D' b) (stereoIncrease D D' c)) =
        dist a c * dist b d / (dist a d * dist b c)) ∧
    (∀ n,
      increaseOpsCount n D D' =
        4 * n * (D' - D) * D + 2 * n * (D' - D) * (D' - D - 1) + 8 * n * (D' - D) ∧
      increaseOpsCount n D D' ≤ 12 * n * (D' - D + 1) * (D' + 1)) := by
  have hle : D ≤ D' := Nat.le_of_lt h
  refine ⟨injective_stereoIncrease D D' hle, (contDiff_stereoIncrease D D').of_le le_top,
    contDiff_stereoIncrease D D', conformal_stereoIncrease D D' hle,
    isEmbedding_stereoIncrease D D' hle, ?_,
    preserves_fderiv_angle_stereoIncrease D D' hle,
    fun hint hγ₁ hγ₂ ↦ angle_deriv_comp_stereoIncrease D D' hle hint hγ₁ hγ₂,
    fun a b c d had hbc ↦ crossRatio_stereoIncrease D D' hle a b c d had hbc,
    fun n ↦ ⟨increaseOpsCount_eq n D D' hle, increaseOpsCount_le n D D'⟩⟩
  intro x
  exact ⟨stereoIncrease_mem_sphere D D' h x, stereoIncrease_ne_northPole D D' h x⟩

/-- Canonical linear isometric embedding of $\mathbb{R}^{D+1}$ into $\mathbb{R}^{D'+1}$ for
`D ≤ D'` obtained by placing the coordinates in the first $D + 1$ entries and padding the
remaining $D' - D$ coordinates with zeros. -/
@[expose] def padZeroEmbed (D D' : ℕ) (h : D ≤ D') :
    EuclideanSpace ℝ (Fin (D + 1)) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (D' + 1)) where
  toFun x := WithLp.toLp 2 (fun i : Fin (D' + 1) ↦
    if hi : (i : ℕ) < D + 1 then x ⟨i, hi⟩ else 0)
  map_add' x y := by
    ext i
    simp only [PiLp.add_apply]
    split_ifs
    · rfl
    · simp
  map_smul' c x := by
    ext i
    simp only [PiLp.smul_apply, smul_eq_mul]
    split_ifs
    · rfl
    · simp
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    simp only [LinearMap.coe_mk, AddHom.coe_mk]
    let e : Fin (D + 1) → Fin (D' + 1) := Fin.castLE (Nat.succ_le_succ h)
    have he_inj : Function.Injective e := Fin.castLE_injective (Nat.succ_le_succ h)
    have hsub :
        ∑ i : Fin (D' + 1), (if hi : (i : ℕ) < D + 1 then x ⟨i, hi⟩ else 0) ^ 2 =
          ∑ i ∈ Finset.univ.image e,
            (if hi : (i : ℕ) < D + 1 then x ⟨i, hi⟩ else 0) ^ 2 := by
      refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hi_not ↦ ?_).symm
      have hnot_lt : ¬ (i : ℕ) < D + 1 := by
        intro hi_lt
        apply hi_not
        rw [Finset.mem_image]
        exact ⟨⟨i, hi_lt⟩, Finset.mem_univ _, Fin.ext rfl⟩
      split_ifs
      simp
    rw [hsub, Finset.sum_image (fun a _ b _ hab ↦ he_inj hab)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj : ((e j : Fin (D' + 1)) : ℕ) < D + 1 := j.isLt
    split_ifs
    rfl

/-- Unfolding lemma for `padZeroEmbed`. -/
theorem padZeroEmbed_def (D D' : ℕ) (h : D ≤ D') (x : EuclideanSpace ℝ (Fin (D + 1))) :
    padZeroEmbed D D' h x =
      WithLp.toLp 2 (fun i : Fin (D' + 1) ↦
        if hi : (i : ℕ) < D + 1 then x ⟨i, hi⟩ else 0) :=
  rfl

/-- Evaluation of `padZeroEmbed D D' h x` on the first `D + 1` coordinates. -/
@[simp]
theorem padZeroEmbed_apply_castLE (D D' : ℕ) (h : D ≤ D')
    (x : EuclideanSpace ℝ (Fin (D + 1))) (i : Fin (D + 1)) :
    padZeroEmbed D D' h x (Fin.castLE (Nat.succ_le_succ h) i) = x i := by
  rw [padZeroEmbed_def]
  dsimp only
  split_ifs with hi
  · rfl
  · exact absurd i.isLt hi

/-- Evaluation of `padZeroEmbed D D' h x` on trailing coordinates `D + 1 ≤ (i : ℕ)`. -/
@[simp]
theorem padZeroEmbed_apply_of_ge (D D' : ℕ) (h : D ≤ D')
    (x : EuclideanSpace ℝ (Fin (D + 1))) {i : Fin (D' + 1)} (hi : D + 1 ≤ (i : ℕ)) :
    padZeroEmbed D D' h x i = 0 := by
  rw [padZeroEmbed_def]
  dsimp only
  split_ifs with hlt
  · omega
  · rfl

/-- When `D' = D`, `padZeroEmbed D D le_rfl` is the identity map. -/
@[simp]
theorem padZeroEmbed_self (D : ℕ) (x : EuclideanSpace ℝ (Fin (D + 1))) :
    padZeroEmbed D D le_rfl x = x := by
  ext i
  rw [padZeroEmbed_def]
  dsimp only
  split_ifs with hlt
  · rfl
  · exact absurd i.isLt hlt

/-- Arithmetic operation count `n * (D' - D)` for isometric zero-padding `padZeroEmbed` on an
$n$-point dataset from $\mathbb{R}^{D+1}$ to $\mathbb{R}^{D'+1}$. -/
@[expose] def padZeroEmbedOpsCount (n D D' : ℕ) : ℕ :=
  n * (D' - D)

/-- Unfolding lemma for `padZeroEmbedOpsCount`. -/
theorem padZeroEmbedOpsCount_def (n D D' : ℕ) :
    padZeroEmbedOpsCount n D D' = n * (D' - D) :=
  rfl

/-- Zero-padding in the same dimension requires zero operations. -/
@[simp]
theorem padZeroEmbedOpsCount_self (n D : ℕ) :
    padZeroEmbedOpsCount n D D = 0 := by
  simp [padZeroEmbedOpsCount]

/-- Sharp repaired isometric dimensionality increase theorem: for any `D ≤ D'` and any
$n$-point dataset `X` in $\mathbb{R}^{D+1}$ (without a zero-mean assumption), `padZeroEmbed D D' h`
maps `X` into $\mathbb{R}^{D'+1}$ while preserving injectivity, all pairwise Euclidean distances,
all vertex Euclidean angles, and all central Euclidean angles. -/
theorem repaired_dimensionality_increase_isometric (D D' n : ℕ) (h : D ≤ D')
    (X : Fin n → EuclideanSpace ℝ (Fin (D + 1))) :
    let Y : Fin n → EuclideanSpace ℝ (Fin (D' + 1)) := fun ν ↦ padZeroEmbed D D' h (X ν)
    (Function.Injective Y ↔ Function.Injective X) ∧
    (∀ ν μ : Fin n, dist (Y ν) (Y μ) = dist (X ν) (X μ)) ∧
    (∀ ν μ κ : Fin n,
      InnerProductGeometry.angle (Y ν - Y μ) (Y κ - Y μ) =
        InnerProductGeometry.angle (X ν - X μ) (X κ - X μ)) ∧
    (∀ ν μ : Fin n,
      InnerProductGeometry.angle (Y ν) (Y μ) =
        InnerProductGeometry.angle (X ν) (X μ)) := by
  intro Y
  refine ⟨?_, ?_, ?_, ?_⟩
  · constructor
    · intro hY ν μ hνμ
      exact hY (congrArg (padZeroEmbed D D' h) hνμ)
    · intro hX ν μ hνμ
      exact hX ((padZeroEmbed D D' h).injective hνμ)
  · intro ν μ
    exact (padZeroEmbed D D' h).dist_map (X ν) (X μ)
  · intro ν μ κ
    simp only [Y, ← map_sub]
    exact (padZeroEmbed D D' h).angle_map (X ν - X μ) (X κ - X μ)
  · intro ν μ
    exact (padZeroEmbed D D' h).angle_map (X ν) (X μ)

/-- Sharp repaired existence of a polynomial-time, globally injective, distance-preserving,
point-angle-preserving, and central-angle-preserving dimensionality increase map from
$\mathbb{R}^{D+1}$ into $\mathbb{R}^{D'+1}$ for all `D < D'` (realized by `padZeroEmbed` in
`padZeroEmbedOpsCount n D D'` operations). -/
theorem exists_polynomialTime_anglePreserving_increase (D D' : ℕ) (h : D < D') :
    ∃ f : EuclideanSpace ℝ (Fin (D + 1)) → EuclideanSpace ℝ (Fin (D' + 1)),
      Function.Injective f ∧
      (∀ x y, dist (f x) (f y) = dist x y) ∧
      IsPointAnglePreserving f ∧
      IsCentralAnglePreserving f := by
  refine ⟨padZeroEmbed D D' h.le, (padZeroEmbed D D' h.le).injective,
    (padZeroEmbed D D' h.le).dist_map, ?_, ?_⟩
  · intro x₀ x₁ x₂
    simp only [← map_sub]
    exact (padZeroEmbed D D' h.le).angle_map (x₀ - x₁) (x₂ - x₁)
  · intro u₀ u₁
    exact (padZeroEmbed D D' h.le).angle_map u₀ u₁

end Papers.arxiv_2512_11916
