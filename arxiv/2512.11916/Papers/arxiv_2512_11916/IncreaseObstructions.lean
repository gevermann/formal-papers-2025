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

public import PaperLib.Computability.Complexity.RealRAM.Defs
public import PaperLib.Computability.Complexity.RealRAM.TimeComplexity
public import Papers.arxiv_2512_11916.DimensionalityIncrease

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Data.Fin.Tuple.Basic
import PaperLib.Computability.Complexity.RealRAM.Basic

/-!
# Increase Obstructions, Refutations of Theorem 5, and Sharp Repaired Theorems

Formalization of the finite-dataset Euclidean angle-preservation counterexamples, refutations of
Theorem 5 across all $D < D'$, and sharp repaired dimensionality increase theorems (both via
globally conformal spherical lifting into $\mathcal{S}^{D'} \setminus \{\mathsf{N}\}$ and via
isometric zero-padding with an explicit Real-RAM polynomial-time witness) from Section 3 of
Nicholas J. Daras, *Conformal dimensionality reduction / increase* (`arXiv:2512.11916v1`).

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
  refutations across all $D < D'$.
* `Papers.arxiv_2512_11916.repaired_dimensionality_increase_conformal`,
  `Papers.arxiv_2512_11916.padZeroEmbed`,
  `Papers.arxiv_2512_11916.padZeroEmbedOpsCount`,
  `Papers.arxiv_2512_11916.padZeroRealRAMProg`,
  `Papers.arxiv_2512_11916.realRAM_computableInPolyTime_padZeroEmbed`,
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

section RealRAMWitness

open PaperLib.Computability RealRAM

private def padZeroInit (D D' : ℕ) : List Instr :=
  [.iConst 3 1,
   .iConst 4 ((D' : ℤ) + 1),
   .iConst 5 ((D : ℤ) + 1),
   .iMul 2 0 5,
   .iAdd 2 2 3,
   .iMov 11 2,
   .rStore 11 0,
   .iMul 6 0 4,
   .iSub 6 6 3]

private def padZeroBranch : List Instr :=
  ifZero 9 [.rConst 0 0] [.iMul 10 7 5, .iAdd 10 10 8, .rLoad 0 10]

private def padZeroBody : List Instr :=
  seq (seq [.iDiv 7 6 4, .iMod 8 6 4, .iLt 9 8 5] padZeroBranch)
    [.iAdd 11 2 6, .rStore 11 0, .iSub 6 6 3]

private def padZeroCore (D D' : ℕ) : List Instr :=
  seq (ifZero 0 [] (seq (padZeroInit D D') (whileNZ 6 padZeroBody)))
    [.iConst 1 ((D' : ℤ) + 1)]

/-- Fixed Real-RAM program computing `padZeroEmbed D D' h` over `encodeEuclideanPoints`. -/
def padZeroRealRAMProg (D D' : ℕ) : List Instr :=
  seq (padZeroCore D D') [.halt]

private lemma padZeroInit_exitsAt (D D' : ℕ) {s : State} (hs : s.pc = 0) (hh : s.halted = false) :
    ExitsAt (padZeroInit D D') s 9 (execList (padZeroInit D D') s) := by
  simpa [padZeroInit] using
    exitsAt_of_isStraightLine (prog := padZeroInit D D') (by simp [padZeroInit, IsStraightLine])
      hs hh

private lemma padZeroBody_exitsAt {s : State} (hs : s.pc = 0) (hh : s.halted = false) :
    ∃ tBody s',
      ExitsAt padZeroBody s tBody s' ∧
      tBody ≤ 11 ∧
      s'.imem 0 = s.imem 0 ∧
      s'.imem 2 = s.imem 2 ∧
      s'.imem 3 = s.imem 3 ∧
      s'.imem 4 = s.imem 4 ∧
      s'.imem 5 = s.imem 5 ∧
      s'.imem 6 = s.imem 6 - s.imem 3 ∧
      (∀ addr, addr ≠ 0 →
        addr ≠ (s.imem 2 + s.imem 6).natAbs → s'.rmem addr = s.rmem addr) ∧
      s'.rmem (s.imem 2 + s.imem 6).natAbs =
        (if s.imem 6 % s.imem 4 < s.imem 5 then
          s.rmem ((s.imem 6 / s.imem 4) * s.imem 5 + s.imem 6 % s.imem 4).natAbs
        else 0) ∧
      s'.writtenR ⊆ s.writtenR ∪ {0, (s.imem 2 + s.imem 6).natAbs} ∧
      s'.writtenI ⊆ s.writtenI ∪ Finset.range 12 := by
  let p1 : List Instr := [.iDiv 7 6 4, .iMod 8 6 4, .iLt 9 8 5]
  let pThen : List Instr := [.rConst 0 0]
  let pElse : List Instr := [.iMul 10 7 5, .iAdd 10 10 8, .rLoad 0 10]
  let p3 : List Instr := [.iAdd 11 2 6, .rStore 11 0, .iSub 6 6 3]
  have hp1 : ExitsAt p1 s 3 (execList p1 s) :=
    exitsAt_of_isStraightLine (by simp [p1, IsStraightLine]) hs hh
  let s1 := execList p1 s
  have hs1_h : s1.halted = false := hp1.2.2.2
  have hs1_i0 : s1.imem 0 = s.imem 0 := by simp [s1, p1]
  have hs1_i2 : s1.imem 2 = s.imem 2 := by simp [s1, p1]
  have hs1_i3 : s1.imem 3 = s.imem 3 := by simp [s1, p1]
  have hs1_i4 : s1.imem 4 = s.imem 4 := by simp [s1, p1]
  have hs1_i5 : s1.imem 5 = s.imem 5 := by simp [s1, p1]
  have hs1_i6 : s1.imem 6 = s.imem 6 := by simp [s1, p1]
  have hs1_i7 : s1.imem 7 = s.imem 6 / s.imem 4 := by simp [s1, p1]
  have hs1_i8 : s1.imem 8 = s.imem 6 % s.imem 4 := by simp [s1, p1]
  have hs1_i9 : s1.imem 9 = if s.imem 6 % s.imem 4 < s.imem 5 then 1 else 0 := by
    simp [s1, p1]
  have hs1_rm : s1.rmem = s.rmem := by simp [s1, p1]
  have hs1_wR : s1.writtenR = s.writtenR := by simp [s1, p1]
  have hs1_wI : s1.writtenI ⊆ s.writtenI ∪ Finset.range 12 := by
    intro x hx
    simp only [s1, p1, execList_cons, execList_nil, execInstr_iDiv, execInstr_iMod, execInstr_iLt,
      State.writeI_writtenI, Finset.mem_insert] at hx
    rcases hx with rfl | rfl | rfl | hx
    · exact Finset.mem_union_right _ (by simp)
    · exact Finset.mem_union_right _ (by simp)
    · exact Finset.mem_union_right _ (by simp)
    · exact Finset.mem_union_left _ hx
  have hbr := ifZero_exitsAt (cond := 9) (pThen := pThen) (pElse := pElse)
    (s := { s1 with pc := 0 }) rfl hs1_h
    (fun _ ↦ exitsAt_of_isStraightLine (by simp [pThen, IsStraightLine]) rfl hs1_h)
    (fun _ ↦ exitsAt_of_isStraightLine (by simp [pElse, IsStraightLine]) rfl hs1_h)
  obtain ⟨t2, s2, hExit2, hThen2, hElse2⟩ := hbr
  have ht2_le : t2 ≤ 5 := by
    by_cases hcond : s1.imem 9 = 0
    · rw [(hThen2 hcond).1]; simp [pThen]
    · rw [(hElse2 hcond).1]; simp [pElse]
  have hs2_props :
      s2.imem 0 = s.imem 0 ∧ s2.imem 2 = s.imem 2 ∧ s2.imem 3 = s.imem 3 ∧
      s2.imem 4 = s.imem 4 ∧ s2.imem 5 = s.imem 5 ∧ s2.imem 6 = s.imem 6 ∧
      (∀ addr, addr ≠ 0 → s2.rmem addr = s.rmem addr) ∧
      (s2.rmem 0 =
        if s.imem 6 % s.imem 4 < s.imem 5 then
          s.rmem ((s.imem 6 / s.imem 4) * s.imem 5 + s.imem 6 % s.imem 4).natAbs
        else 0) ∧
      s2.writtenR ⊆ s.writtenR ∪ {0} ∧
      s2.writtenI ⊆ s.writtenI ∪ Finset.range 12 := by
    by_cases hcond : s1.imem 9 = 0
    · have hs2 := (hThen2 hcond).2
      have hnotlt : ¬ s.imem 6 % s.imem 4 < s.imem 5 := by
        rw [hs1_i9] at hcond; split_ifs at hcond <;> simp_all
      rw [hs2]
      refine ⟨by simpa [pThen] using hs1_i0, by simpa [pThen] using hs1_i2,
        by simpa [pThen] using hs1_i3, by simpa [pThen] using hs1_i4,
        by simpa [pThen] using hs1_i5, by simpa [pThen] using hs1_i6, ?_, ?_, ?_, ?_⟩
      · intro addr haddr
        simp [pThen, haddr, hs1_rm]
      · simp [pThen, hnotlt]
      · intro x hx
        simp only [pThen, execList_cons, execList_nil, execInstr_rConst, State.writeR_writtenR,
          Finset.mem_insert, hs1_wR] at hx
        rcases hx with rfl | hx
        · exact Finset.mem_union_right _ (Finset.mem_singleton_self 0)
        · exact Finset.mem_union_left _ hx
      · simpa [pThen] using hs1_wI
    · have hs2 := (hElse2 hcond).2
      have hlt : s.imem 6 % s.imem 4 < s.imem 5 := by
        rw [hs1_i9] at hcond; split_ifs at hcond <;> simp_all
      rw [hs2]
      refine ⟨by simpa [pElse] using hs1_i0, by simpa [pElse] using hs1_i2,
        by simpa [pElse] using hs1_i3, by simpa [pElse] using hs1_i4,
        by simpa [pElse] using hs1_i5, by simpa [pElse] using hs1_i6, ?_, ?_, ?_, ?_⟩
      · intro addr haddr
        simp [pElse, haddr, hs1_rm]
      · simp [pElse, hlt, hs1_i7, hs1_i5, hs1_i8, hs1_rm]
      · intro x hx
        simp only [pElse, execList_cons, execList_nil, execInstr_iMul, execInstr_iAdd,
          execInstr_rLoad, State.writeI_writtenR, State.writeR_writtenR, Finset.mem_insert,
          hs1_wR] at hx
        rcases hx with rfl | hx
        · exact Finset.mem_union_right _ (Finset.mem_singleton_self 0)
        · exact Finset.mem_union_left _ hx
      · intro x hx
        simp only [pElse, execList_cons, execList_nil, execInstr_iMul, execInstr_iAdd,
          execInstr_rLoad, State.writeR_writtenI, State.writeI_writtenI, Finset.mem_insert] at hx
        rcases hx with rfl | rfl | hx
        · exact Finset.mem_union_right _ (by simp)
        · exact Finset.mem_union_right _ (by simp)
        · exact hs1_wI hx
  rcases hs2_props with
    ⟨hs2_i0, hs2_i2, hs2_i3, hs2_i4, hs2_i5, hs2_i6, hs2_rm_ne, hs2_rm0, hs2_wR, hs2_wI⟩
  have h12 := seq_exitsAt hs hp1 hExit2
  have hp3 : ExitsAt p3 { s2 with pc := 0 } 3 (execList p3 { s2 with pc := 0 }) :=
    exitsAt_of_isStraightLine (by simp [p3, IsStraightLine]) rfl hExit2.2.2.2
  have h123 := seq_exitsAt hs h12 hp3
  let s3 := execList p3 { s2 with pc := 0 }
  have hdst_eq : (s2.imem 2 + s2.imem 6).natAbs = (s.imem 2 + s.imem 6).natAbs := by
    rw [hs2_i2, hs2_i6]
  refine ⟨3 + t2 + 3, { s3 with pc := padZeroBody.length }, h123, by omega, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_⟩
  · simpa [s3, p3] using hs2_i0
  · simpa [s3, p3] using hs2_i2
  · simpa [s3, p3] using hs2_i3
  · simpa [s3, p3] using hs2_i4
  · simpa [s3, p3] using hs2_i5
  · simp [s3, p3, hs2_i6, hs2_i3]
  · intro addr h0 hdst
    have hdst' : addr ≠ (s2.imem 2 + s2.imem 6).natAbs := by rwa [hdst_eq]
    have hrm : s3.rmem addr = s2.rmem addr := by
      simp [s3, p3, hdst']
    exact hrm.trans (hs2_rm_ne addr h0)
  · have h0_val : s3.rmem (s.imem 2 + s.imem 6).natAbs = s2.rmem 0 := by
      simp [s3, p3, hdst_eq]
    exact h0_val.trans hs2_rm0
  · intro x hx
    simp only [s3, p3, execList_cons, execList_nil, execInstr_iAdd, execInstr_rStore,
      execInstr_iSub, State.writeI_writtenR, State.writeR_writtenR, Finset.mem_insert,
      State.writeI_imem_self] at hx
    rcases hx with rfl | hx
    · have hx_eq : (s2.imem 2 + s2.imem 6).natAbs = (s.imem 2 + s.imem 6).natAbs := hdst_eq
      rw [hx_eq]
      exact Finset.mem_union_right _ (by simp)
    · have hx' := hs2_wR hx
      rcases Finset.mem_union.mp hx' with hxs | hx0
      · exact Finset.mem_union_left _ hxs
      · rw [Finset.mem_singleton.mp hx0]
        exact Finset.mem_union_right _ (by simp)
  · intro x hx
    simp only [s3, p3, execList_cons, execList_nil, execInstr_iAdd, execInstr_rStore,
      execInstr_iSub, State.writeI_writtenI, State.writeR_writtenI, Finset.mem_insert] at hx
    rcases hx with rfl | rfl | hx
    · exact Finset.mem_union_right _ (by simp)
    · exact Finset.mem_union_right _ (by simp)
    · exact hs2_wI hx

/-- Correctness and $O(n)$ Real-RAM polynomial-time computability of `padZeroEmbed D D' h` via
`padZeroRealRAMProg D D'`. -/
theorem realRAM_computableInPolyTime_padZeroEmbed (D D' : ℕ) (h : D < D') :
    PaperLib.Computability.RealRAM.ComputableInPolyTime
      (PaperLib.Computability.RealRAM.encodeEuclideanPoints (d := D + 1))
      (fun s (out : List (EuclideanSpace ℝ (Fin (D' + 1)))) ↦
        s.imem 0 = out.length ∧
        s.imem 1 = (D' + 1 : ℤ) ∧
        ∀ k (hk : k < out.length) (i : Fin (D' + 1)),
          s.rmem ((s.imem 2).natAbs + k * (D' + 1) + i.1) = out[k] i)
      List.length
      (fun pts out ↦ out = pts.map (padZeroEmbed D D' h.le)) := by
  rw [computableInPolyTime_iff]
  refine ⟨1, ?_⟩
  rw [computableInTime_iff]
  refine ⟨padZeroRealRAMProg D D', 13 * (D' + 1) + 15, by positivity, fun pts ↦ ?_⟩
  set n := pts.length
  set s0 := State.init (encodeEuclideanPoints (d := D + 1) pts).1
    (encodeEuclideanPoints (d := D + 1) pts).2
  have hs0_i0 : s0.imem 0 = (n : ℤ) := by simp [s0, n]
  have hs0_r : ∀ addr, s0.rmem addr = (encodeEuclideanPoints (d := D + 1) pts).1 addr :=
    fun _ ↦ rfl
  let outBranch := ifZero 0 [] (seq (padZeroInit D D') (whileNZ 6 padZeroBody))
  have hBranch : ∃ tB sB,
      ExitsAt outBranch s0 tB sB ∧
      tB ≤ 13 * n * (D' + 1) + 12 ∧
      sB.imem 0 = (n : ℤ) ∧
      (0 < n → ∀ k (hk : k < n) (i : Fin (D' + 1)),
        sB.rmem ((sB.imem 2).natAbs + k * (D' + 1) + i.1) =
          padZeroEmbed D D' h.le pts[k] i) := by
    by_cases hn0 : n = 0
    · have hi0_zero : s0.imem 0 = 0 := by rw [hs0_i0, hn0]; rfl
      refine ⟨1, { s0 with pc := outBranch.length, steps := s0.steps + 1 }, ?_, ?_, ?_, ?_⟩
      · exact ifZero_exitsAt_then (cond := 0) (pThen := [])
          (pElse := seq (padZeroInit D D') (whileNZ 6 padZeroBody)) rfl rfl hi0_zero
          (exitsAt_of_isStraightLine (by simp [IsStraightLine]) rfl rfl)
      · simp [hn0]
      · simpa using hs0_i0
      · intro hlt; omega
    · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
      have hi0_ne : s0.imem 0 ≠ 0 := by rw [hs0_i0]; exact_mod_cast hn0
      let s0' : State := { s0 with pc := 0, steps := s0.steps + 1 }
      have hInit := padZeroInit_exitsAt D D' (s := s0') rfl rfl
      let s1 := execList (padZeroInit D D') s0'
      have hs1_h : s1.halted = false := hInit.2.2.2
      have hs1_i0 : s1.imem 0 = (n : ℤ) := by simp [s1, s0', padZeroInit, hs0_i0]
      have hs1_i2 : s1.imem 2 = (n * (D + 1) + 1 : ℤ) := by
        simp [s1, s0', padZeroInit, hs0_i0]
      have hs1_i3 : s1.imem 3 = 1 := by simp [s1, s0', padZeroInit]
      have hs1_i4 : s1.imem 4 = (D' + 1 : ℤ) := by simp [s1, s0', padZeroInit]
      have hs1_i5 : s1.imem 5 = (D + 1 : ℤ) := by simp [s1, s0', padZeroInit]
      have hs1_i6 : s1.imem 6 = ((n * (D' + 1) - 1 : ℕ) : ℤ) := by
        have h1le : 1 ≤ n * (D' + 1) := Nat.mul_pos hn_pos (Nat.succ_pos D')
        rw [Int.ofNat_sub h1le, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
        simp [s1, s0', padZeroInit, hs0_i0]
      have hdst1 : ((n : ℤ) * ((D : ℤ) + 1) + 1).natAbs = n * (D + 1) + 1 := by
        have : (n : ℤ) * ((D : ℤ) + 1) + 1 = ((n * (D + 1) + 1 : ℕ) : ℤ) := by push_cast; ring
        rw [this, Int.natAbs_natCast]
      have hs1_out0 : s1.rmem (n * (D + 1) + 1) = s0.rmem 0 := by
        simp [s1, s0', padZeroInit, hs0_i0, hdst1]
      have hs1_in : ∀ addr, 1 ≤ addr → addr < n * (D + 1) → s1.rmem addr = s0.rmem addr := by
        intro addr h1 hlt
        have hne : addr ≠ n * (D + 1) + 1 := by omega
        simp [s1, s0', padZeroInit, hs0_i0, hdst1, hne]
      let Inv : (ℕ → ℝ) → (ℕ → ℤ) → Prop := fun rm im ↦
        im 0 = (n : ℤ) ∧
        im 2 = (n * (D + 1) + 1 : ℤ) ∧
        im 3 = 1 ∧
        im 4 = (D' + 1 : ℤ) ∧
        im 5 = (D + 1 : ℤ) ∧
        (∃ t : ℕ, t < n * (D' + 1) ∧ im 6 = (t : ℤ) ∧
          rm (n * (D + 1) + 1) = s0.rmem 0 ∧
          (∀ m, t < m → m < n * (D' + 1) →
            rm (n * (D + 1) + 1 + m) =
              if m % (D' + 1) < D + 1 then
                s0.rmem ((m / (D' + 1)) * (D + 1) + m % (D' + 1))
              else 0) ∧
          (∀ addr, 1 ≤ addr → addr < n * (D + 1) → rm addr = s0.rmem addr))
      let variant : (ℕ → ℝ) → (ℕ → ℤ) → ℕ := fun _ im ↦ (im 6).natAbs
      let W_R : Finset ℕ :=
        {0} ∪ Finset.Ico (n * (D + 1) + 1) (n * (D + 1) + 1 + n * (D' + 1))
      let W_I : Finset ℕ := Finset.range 12
      have hInv1 : Inv s1.rmem s1.imem := by
        refine ⟨hs1_i0, hs1_i2, hs1_i3, hs1_i4, hs1_i5, n * (D' + 1) - 1, ?_, hs1_i6, hs1_out0,
          ?_, hs1_in⟩
        · exact Nat.sub_lt (Nat.mul_pos hn_pos (Nat.succ_pos D')) zero_lt_one
        · intro m hm hlt; omega
      have hStep : ∀ s : State, s.pc = 0 → s.halted = false → Inv s.rmem s.imem →
          s.imem 6 ≠ 0 →
          ∃ tBody s',
            ExitsAt padZeroBody { s with pc := 0, steps := s.steps + 1 } tBody s' ∧
            tBody ≤ 11 ∧
            Inv s'.rmem s'.imem ∧
            variant s'.rmem s'.imem < variant s.rmem s.imem ∧
            s'.writtenR ⊆ s.writtenR ∪ W_R ∧
            s'.writtenI ⊆ s.writtenI ∪ W_I := by
        intro s _ hsh hInvS hcond
        rcases hInvS with ⟨hi0, hi2, hi3, hi4, hi5, t, ht_lt, hi6, hout0, htail, hin⟩
        have ht_pos : 0 < t := by
          by_contra ht0
          have h0 : t = 0 := by omega
          rw [h0] at hi6
          exact hcond (by simpa using hi6)
        obtain ⟨tBody, s', hBody, htB_le, hs'_i0, hs'_i2, hs'_i3, hs'_i4, hs'_i5, hs'_i6,
          hs'_rm_ne, hs'_rm_dst, hs'_wR, hs'_wI⟩ :=
          padZeroBody_exitsAt (s := { s with pc := 0, steps := s.steps + 1 }) rfl hsh
        dsimp only at hs'_i0 hs'_i2 hs'_i3 hs'_i4 hs'_i5 hs'_i6 hs'_rm_ne hs'_rm_dst hs'_wR hs'_wI
        have hdst_addr : (s.imem 2 + s.imem 6).natAbs = n * (D + 1) + 1 + t := by
          rw [hi2, hi6]
          have : (n : ℤ) * ((D : ℤ) + 1) + 1 + (t : ℤ) =
              ((n * (D + 1) + 1 + t : ℕ) : ℤ) := by push_cast; ring
          rw [this, Int.natAbs_natCast]
        rw [hdst_addr] at hs'_rm_ne hs'_rm_dst hs'_wR
        refine ⟨tBody, s', hBody, htB_le, ⟨?_, ?_, ?_, ?_, ?_, t - 1, by omega, ?_, ?_, ?_, ?_⟩,
          ?_, hs'_wR.trans (Finset.union_subset Finset.subset_union_left
            (fun x hx ↦ Finset.mem_union_right _ ?_)), hs'_wI⟩
        · rw [hs'_i0, hi0]
        · rw [hs'_i2, hi2]
        · rw [hs'_i3, hi3]
        · rw [hs'_i4, hi4]
        · rw [hs'_i5, hi5]
        · rw [hs'_i6, hi6, hi3]; omega
        · have hne0 : n * (D + 1) + 1 ≠ 0 := by omega
          have hne_dst : n * (D + 1) + 1 ≠ n * (D + 1) + 1 + t := by omega
          rw [hs'_rm_ne (n * (D + 1) + 1) hne0 hne_dst, hout0]
        · intro m hm hmlt
          by_cases hmt : m = t
          · subst m
            rw [hs'_rm_dst, hi6, hi4, hi5]
            have hD' : ((D' : ℤ) + 1) = ((D' + 1 : ℕ) : ℤ) := by push_cast; rfl
            have hmod : ((t : ℤ) % ((D' : ℤ) + 1)) = ((t % (D' + 1) : ℕ) : ℤ) := by
              rw [hD']; exact (Int.natCast_emod t (D' + 1)).symm
            have hdiv : ((t : ℤ) / ((D' : ℤ) + 1)) = ((t / (D' + 1) : ℕ) : ℤ) := by
              rw [hD']; exact (Int.natCast_ediv t (D' + 1)).symm
            rw [hmod, hdiv]
            split_ifs with hltZ hltN hltN
            · have hinAddr_ge : 1 ≤ (t / (D' + 1)) * (D + 1) + t % (D' + 1) := by
                by_contra h0
                have hq0 : t / (D' + 1) = 0 := by
                  by_contra hq
                  have : 1 ≤ (t / (D' + 1)) * (D + 1) := Nat.mul_pos (Nat.pos_of_ne_zero hq)
                    (Nat.succ_pos D)
                  omega
                have hr0 : t % (D' + 1) = 0 := by omega
                have hdiv_add := Nat.div_add_mod t (D' + 1)
                rw [hq0, hr0, mul_zero, zero_add] at hdiv_add
                omega
              have hinAddr_lt : (t / (D' + 1)) * (D + 1) + t % (D' + 1) < n * (D + 1) := by
                have hdiv_lt : t / (D' + 1) < n :=
                  (Nat.div_lt_iff_lt_mul (Nat.succ_pos D')).mpr ht_lt
                have hmul_le : (t / (D' + 1) + 1) * (D + 1) ≤ n * (D + 1) :=
                  Nat.mul_le_mul_right (D + 1) hdiv_lt
                have hltN' : t % (D' + 1) < D + 1 := by omega
                linarith
              have hnat :
                  (((t / (D' + 1) : ℕ) : ℤ) * ((D : ℤ) + 1) +
                    ((t % (D' + 1) : ℕ) : ℤ)).natAbs =
                    (t / (D' + 1)) * (D + 1) + t % (D' + 1) := by
                have : ((t / (D' + 1) : ℕ) : ℤ) * ((D : ℤ) + 1) +
                    ((t % (D' + 1) : ℕ) : ℤ) =
                    (((t / (D' + 1)) * (D + 1) + t % (D' + 1) : ℕ) : ℤ) := by
                  push_cast; ring
                rw [this, Int.natAbs_natCast]
              rw [hnat]
              exact hin _ hinAddr_ge hinAddr_lt
            · exfalso; exact hltN (by omega)
            · exfalso; exact hltZ (by omega)
            · rfl
          · have hmt' : t < m := by omega
            have hne0 : n * (D + 1) + 1 + m ≠ 0 := by omega
            have hne_dst : n * (D + 1) + 1 + m ≠ n * (D + 1) + 1 + t := by omega
            rw [hs'_rm_ne _ hne0 hne_dst, htail m hmt' hmlt]
        · intro addr h1 hlt
          have hne0 : addr ≠ 0 := by omega
          have hne_dst : addr ≠ n * (D + 1) + 1 + t := by omega
          rw [hs'_rm_ne addr hne0 hne_dst, hin addr h1 hlt]
        · dsimp [variant]
          rw [hs'_i6, hi6, hi3]
          omega
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact Finset.mem_union_left _ (Finset.mem_singleton_self 0)
          · exact Finset.mem_union_right _ (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
      obtain ⟨t2, s2, hExit2, ht2_le, hInv2, hcond2, _, _⟩ :=
        whileNZ_exitsAt_of_variant 6 padZeroBody Inv variant 11 W_R W_I hStep
          (s := { s1 with pc := 0 }) rfl hs1_h hInv1
      rcases hInv2 with ⟨hi2_0, hi2_2, _, _, _, t2_val, ht2_lt, hi2_6, hout2_0, htail2, _⟩
      have ht2_zero : t2_val = 0 := by
        rw [hi2_6] at hcond2; omega
      have hExitSeq : ExitsAt (seq (padZeroInit D D') (whileNZ 6 padZeroBody))
          { s0 with pc := 0, steps := s0.steps + 1 } (9 + t2)
          { s2 with pc := (seq (padZeroInit D D') (whileNZ 6 padZeroBody)).length } :=
        seq_exitsAt rfl hInit hExit2
      have hExitBranch := ifZero_exitsAt_else (cond := 0) (pThen := [])
        (pElse := seq (padZeroInit D D') (whileNZ 6 padZeroBody)) rfl rfl hi0_ne hExitSeq
      have htB_bound : 1 + (9 + t2) + 1 ≤ 13 * n * (D' + 1) + 12 := by
        have hvar1 : variant ({ s1 with pc := 0 }.rmem) ({ s1 with pc := 0 }.imem) =
            n * (D' + 1) - 1 := by
          dsimp [variant]; rw [hs1_i6, Int.natAbs_natCast]
        rw [hvar1] at ht2_le
        have : (n * (D' + 1) - 1) * (11 + 2) ≤ n * (D' + 1) * 13 :=
          Nat.mul_le_mul_right 13 (Nat.sub_le _ 1)
        linarith
      refine ⟨1 + (9 + t2) + 1, _, hExitBranch, htB_bound, ?_, ?_⟩
      · simpa using hi2_0
      · intro _ k hk i
        simp only [hi2_2]
        have hnat2 : ((n : ℤ) * ((D : ℤ) + 1) + 1).natAbs = n * (D + 1) + 1 := by
          have : (n : ℤ) * ((D : ℤ) + 1) + 1 = ((n * (D + 1) + 1 : ℕ) : ℤ) := by
            push_cast; ring
          rw [this, Int.natAbs_natCast]
        rw [hnat2]
        let m := k * (D' + 1) + i.1
        have hm_lt : m < n * (D' + 1) := by
          have h2 : (k + 1) * (D' + 1) ≤ n * (D' + 1) := Nat.mul_le_mul_right (D' + 1) hk
          calc m = k * (D' + 1) + i.1 := rfl
            _ < k * (D' + 1) + (D' + 1) := by omega
            _ = (k + 1) * (D' + 1) := by ring
            _ ≤ n * (D' + 1) := h2
        have hq : m / (D' + 1) = k := by
          dsimp only [m]
          rw [mul_comm k (D' + 1), Nat.mul_add_div (Nat.succ_pos D'), Nat.div_eq_of_lt i.2,
            add_zero]
        have hr : m % (D' + 1) = i.1 := by
          dsimp only [m]
          rw [mul_comm k (D' + 1), Nat.mul_add_mod, Nat.mod_eq_of_lt i.2]
        by_cases hm0 : m = 0
        · have hk0 : k = 0 := by
            have := congrArg (· / (D' + 1)) hm0
            simpa [hq] using this
          have hi0' : i.1 = 0 := by
            have := congrArg (· % (D' + 1)) hm0
            simpa [hr] using this
          have hm_add : n * (D + 1) + 1 + k * (D' + 1) + i.1 = n * (D + 1) + 1 := by omega
          rw [hm_add, hout2_0, hs0_r]
          have h0_coord := encodeEuclideanPoints_rmem_coord pts hk ⟨0, Nat.succ_pos D⟩
          simp only [hk0, zero_mul, add_zero] at h0_coord
          rw [h0_coord]
          have hi_lt : (i : ℕ) < D + 1 := by omega
          simp only [hk0]
          change (pts[0] ⟨0, Nat.succ_pos D⟩) =
            (if hi : (i : ℕ) < D + 1 then pts[0] ⟨i.1, hi⟩ else 0)
          split_ifs
          exact congrArg (pts[0] ·) (Fin.ext hi0'.symm)
        · have hm_pos : t2_val < m := by omega
          have hm_add : n * (D + 1) + 1 + k * (D' + 1) + i.1 = n * (D + 1) + 1 + m := by omega
          rw [hm_add, htail2 m hm_pos hm_lt, hq, hr]
          change (if i.1 < D + 1 then s0.rmem (k * (D + 1) + i.1) else 0) =
            (if hi : (i : ℕ) < D + 1 then pts[k] ⟨i.1, hi⟩ else 0)
          split_ifs with hi_lt
          · rw [hs0_r]
            exact encodeEuclideanPoints_rmem_coord pts hk ⟨i.1, hi_lt⟩
          · rfl
  obtain ⟨tB, sB, hExitB, htB_le, hsB_i0, hsB_rm⟩ := hBranch
  let pSet1 : List Instr := [.iConst 1 ((D' : ℤ) + 1)]
  have hSet1 : ExitsAt pSet1 { sB with pc := 0 } 1 (execList pSet1 { sB with pc := 0 }) :=
    exitsAt_of_isStraightLine (by simp [pSet1, IsStraightLine]) rfl hExitB.2.2.2
  have hCore : ExitsAt (padZeroCore D D') s0 (tB + 1)
      { execList pSet1 { sB with pc := 0 } with pc := (padZeroCore D D').length } :=
    seq_exitsAt rfl hExitB hSet1
  let sc : State := { execList pSet1 { sB with pc := 0 } with pc := (padZeroCore D D').length }
  have hEmbCore : EmbedsAt (padZeroRealRAMProg D D') 0 (padZeroCore D D') := by
    rw [padZeroRealRAMProg, RealRAM.seq_def]; exact embedsAt_progConcat_left _ [.halt]
  have hEmbHalt : EmbedsAt (padZeroRealRAMProg D D') (padZeroCore D D').length [.halt] := by
    rw [padZeroRealRAMProg, RealRAM.seq_def]; exact embedsAt_progConcat_right _ [.halt]
  have hrun_core : run (padZeroRealRAMProg D D') (tB + 1) s0 = sc := by
    have hs0_pc : ({ s0 with pc := 0 + s0.pc } : State) = s0 := by ext <;> simp [s0]
    have hr := run_embedsAt_of_exitsAt hEmbCore hCore
    rw [hs0_pc] at hr
    exact hr
  have hget_halt : (padZeroRealRAMProg D D')[(padZeroCore D D').length]? = some .halt := by
    have hg := hEmbHalt 0 (by simp); simpa [Instr.shiftTarget] using hg
  let tExact := (tB + 1) + 1
  have hrun_halt : run (padZeroRealRAMProg D D') tExact s0 =
      { sc with steps := sc.steps + 1, halted := true } := by
    rw [run_add, hrun_core, run_succ, run_zero]
    rw [step_of_getElem?_some (by simp [sc, hSet1.2.2.2]) (by simpa [sc] using hget_halt)]
    simp [sc]
  have ht_le : tExact ≤ (13 * (D' + 1) + 15) * n ^ 1 + (13 * (D' + 1) + 15) := by
    have hmul : 13 * n * (D' + 1) ≤ (13 * (D' + 1) + 15) * n := by nlinarith
    simp only [pow_one]
    omega
  refine ⟨tExact, ht_le, by rw [haltsIn_def, hrun_halt], pts.map (padZeroEmbed D D' h.le), rfl,
    ?_, ?_, ?_⟩
  · rw [hrun_halt]
    simpa [sc, pSet1] using hsB_i0
  · rw [hrun_halt]
    simp [sc, pSet1]
  · intro k hk i
    rw [hrun_halt]
    have hkn : k < n := by simpa [n] using hk
    have hn_pos : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le k) hkn
    have hrm_eq :
        ({ sc with steps := sc.steps + 1, halted := true } : State).rmem
          ((({ sc with steps := sc.steps + 1, halted := true } : State).imem 2).natAbs +
            k * (D' + 1) + i.1) =
          sB.rmem ((sB.imem 2).natAbs + k * (D' + 1) + i.1) := by
      simp [sc, pSet1]
    rw [hrm_eq, hsB_rm hn_pos k hkn i]
    simp

end RealRAMWitness

/-- Sharp repaired existence of a polynomial-time, globally injective, distance-preserving,
point-angle-preserving, and central-angle-preserving dimensionality increase map from
$\mathbb{R}^{D+1}$ into $\mathbb{R}^{D'+1}$ for all `D < D'` (realized by `padZeroEmbed` in
`padZeroEmbedOpsCount n D D'` coordinate operations and by `padZeroRealRAMProg D D'` in
Real-RAM polynomial time). -/
theorem exists_polynomialTime_anglePreserving_increase (D D' : ℕ) (h : D < D') :
    ∃ f : EuclideanSpace ℝ (Fin (D + 1)) → EuclideanSpace ℝ (Fin (D' + 1)),
      Function.Injective f ∧
      (∀ x y, dist (f x) (f y) = dist x y) ∧
      IsPointAnglePreserving f ∧
      IsCentralAnglePreserving f ∧
      (∀ x i, f x i = if hi : (i : ℕ) < D + 1 then x ⟨i, hi⟩ else 0) ∧
      (∀ n, padZeroEmbedOpsCount n D D' = n * (D' - D) ∧
        padZeroEmbedOpsCount n D D' ≤ n * D') ∧
      PaperLib.Computability.RealRAM.ComputableInPolyTime
        (PaperLib.Computability.RealRAM.encodeEuclideanPoints (d := D + 1))
        (fun s (out : List (EuclideanSpace ℝ (Fin (D' + 1)))) ↦
          s.imem 0 = out.length ∧
          s.imem 1 = (D' + 1 : ℤ) ∧
          ∀ k (hk : k < out.length) (i : Fin (D' + 1)),
            s.rmem ((s.imem 2).natAbs + k * (D' + 1) + i.1) = out[k] i)
        List.length
        (fun pts out ↦ out = pts.map f) := by
  refine ⟨padZeroEmbed D D' h.le, (padZeroEmbed D D' h.le).injective,
    (padZeroEmbed D D' h.le).dist_map, ?_, ?_, fun x i ↦ rfl,
    fun n ↦ ⟨rfl, Nat.mul_le_mul_left n (Nat.sub_le D' D)⟩,
    realRAM_computableInPolyTime_padZeroEmbed D D' h⟩
  · intro x₀ x₁ x₂
    simp only [← map_sub]
    exact (padZeroEmbed D D' h.le).angle_map (x₀ - x₁) (x₂ - x₁)
  · intro u₀ u₁
    exact (padZeroEmbed D D' h.le).angle_map u₀ u₁

end Papers.arxiv_2512_11916
