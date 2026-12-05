module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Josef Simbrunner, Clemens Krenn, Martin Zach,
and Andreas Habring, "Computation of a Consistent System Matrix for Cone-beam Computed Tomography",
arXiv:2511.12235 (v1), https://arxiv.org/abs/2511.12235. Original paper copyright (c) 2025 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See Papers/arxiv_2511_12235/README.md.
-/


public import Papers.arxiv_2511_12235.TopViewTrapezoid3D

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Three-Dimensional Top-View Trapezoid Unified Relative Volume, Fig. 4, and `φ → 0` Limit

Formalizes the unified 16-case relative volume formula `volRelTrapezoid3D`, exact 3D Lebesgue
volume equality, residual slab subtraction
`volResTrapezoid3D`, Figure 4 vertical
decomposition, singularity limit `φ → 0`, and
concrete orthorhombic non-vacuity witness from Section III.C of `arXiv:2511.12235v1` under standard
Lean axioms.
-/

public noncomputable section

namespace Papers.arxiv_2511_12235

open MeasureTheory Set Filter
open scoped ENNReal Real Topology

private lemma continuous_uncurry_const (k : ℝ) :
    Continuous (Function.uncurry fun _ _ : ℝ ↦ k) := continuous_const

/-! ### Unified relative volume `volRelTrapezoid3D` and uniform 3D Lebesgue integral proof -/

section UnifiedRelativeVolume

/-- Coefficient-parameterized 3D top-view trapezoid relative volume formula with explicit binary
switch vector `C = (cg₁, cf₁, cg₂, cf₂)`. -/
def volRelTrapezoid3DCoeff (s d a b c dz φ β₁ β₂ : ℝ) (nx nz mz : ℤ)
    (cg₁ cf₁ cg₂ cf₂ : ℝ) : ℝ :=
  (1 / 6 : ℝ) * (a ^ 2 / (b * c)) * |(tanAlpha s d dz mz / Real.sin φ) *
    ((Real.cos (φ - β₁) / Real.cos β₁) *
        (cg₁ * gFactor s d a c dz φ β₁ nx nz mz ^ 3 - cf₁ * fFactor s d a c dz φ β₁ nx nz mz ^ 3) -
      (Real.cos (φ - β₂) / Real.cos β₂) *
        (cg₂ * gFactor s d a c dz φ β₂ nx nz mz ^ 3 - cf₂ * fFactor s d a c dz φ β₂ nx nz mz ^ 3))|

theorem volRelTrapezoid3DCoeff_def (s d a b c dz φ β₁ β₂ : ℝ) (nx nz mz : ℤ)
    (cg₁ cf₁ cg₂ cf₂ : ℝ) :
    volRelTrapezoid3DCoeff s d a b c dz φ β₁ β₂ nx nz mz cg₁ cf₁ cg₂ cf₂ =
      (1 / 6 : ℝ) * (a ^ 2 / (b * c)) * |(tanAlpha s d dz mz / Real.sin φ) *
        ((Real.cos (φ - β₁) / Real.cos β₁) *
            (cg₁ * gFactor s d a c dz φ β₁ nx nz mz ^ 3 -
              cf₁ * fFactor s d a c dz φ β₁ nx nz mz ^ 3) -
          (Real.cos (φ - β₂) / Real.cos β₂) *
            (cg₂ * gFactor s d a c dz φ β₂ nx nz mz ^ 3 -
              cf₂ * fFactor s d a c dz φ β₂ nx nz mz ^ 3))| := by rfl

/-- Unified 3D top-view trapezoid relative volume `Vol_rel` with sign-determined indicator
coefficients `C_{g, i} = posSwitch g_i` and `C_{f, i} = posSwitch f_i`. -/
def volRelTrapezoid3D (s d a b c dz φ β₁ β₂ : ℝ) (nx nz mz : ℤ) : ℝ :=
  volRelTrapezoid3DCoeff s d a b c dz φ β₁ β₂ nx nz mz
    (posSwitch (gFactor s d a c dz φ β₁ nx nz mz)) (posSwitch (fFactor s d a c dz φ β₁ nx nz mz))
    (posSwitch (gFactor s d a c dz φ β₂ nx nz mz)) (posSwitch (fFactor s d a c dz φ β₂ nx nz mz))

theorem volRelTrapezoid3D_def (s d a b c dz φ β₁ β₂ : ℝ) (nx nz mz : ℤ) :
    volRelTrapezoid3D s d a b c dz φ β₁ β₂ nx nz mz =
      volRelTrapezoid3DCoeff s d a b c dz φ β₁ β₂ nx nz mz
        (posSwitch (gFactor s d a c dz φ β₁ nx nz mz))
        (posSwitch (fFactor s d a c dz φ β₁ nx nz mz))
        (posSwitch (gFactor s d a c dz φ β₂ nx nz mz))
        (posSwitch (fFactor s d a c dz φ β₂ nx nz mz)) := by rfl

/-- Bottom-face relative volume formula for a positive-slope slanted plane `planeZ mz` measured
upward from the voxel bottom face `z = nz * c`. -/
def volRelTrapezoid3DLower (s d a b c dz φ β₁ β₂ : ℝ) (nx nz mz : ℤ) : ℝ :=
  volRelTrapezoid3DCoeff s d a b c dz φ β₁ β₂ nx (nz - 1) mz
    (posSwitch (-gFactor s d a c dz φ β₁ nx (nz - 1) mz))
    (posSwitch (-fFactor s d a c dz φ β₁ nx (nz - 1) mz))
    (posSwitch (-gFactor s d a c dz φ β₂ nx (nz - 1) mz))
    (posSwitch (-fFactor s d a c dz φ β₂ nx (nz - 1) mz))

theorem volRelTrapezoid3DLower_def (s d a b c dz φ β₁ β₂ : ℝ) (nx nz mz : ℤ) :
    volRelTrapezoid3DLower s d a b c dz φ β₁ β₂ nx nz mz =
      volRelTrapezoid3DCoeff s d a b c dz φ β₁ β₂ nx (nz - 1) mz
        (posSwitch (-gFactor s d a c dz φ β₁ nx (nz - 1) mz))
        (posSwitch (-fFactor s d a c dz φ β₁ nx (nz - 1) mz))
        (posSwitch (-gFactor s d a c dz φ β₂ nx (nz - 1) mz))
        (posSwitch (-fFactor s d a c dz φ β₂ nx (nz - 1) mz)) := by rfl

/-- General 3D region over the top-view trapezoid `x ∈ [nx * a, (nx + 1) * a]`,
`y ∈ [rayY β₁ x, rayY β₂ x]`, with vertical fiber `z ∈ [z_lo x y, z_hi x y]`. -/
def trapRegion3D (s a φ β₁ β₂ : ℝ) (nx : ℤ) (z_lo z_hi : ℝ → ℝ → ℝ) :
    Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | p 0 ∈ Icc ((nx : ℝ) * a) (((nx : ℝ) + 1) * a) ∧
    p 1 ∈ Icc (rayY s φ β₁ (p 0)) (rayY s φ β₂ (p 0)) ∧
    p 2 ∈ Icc (z_lo (p 0) (p 1)) (z_hi (p 0) (p 1))}

theorem trapRegion3D_def (s a φ β₁ β₂ : ℝ) (nx : ℤ) (z_lo z_hi : ℝ → ℝ → ℝ) :
    trapRegion3D s a φ β₁ β₂ nx z_lo z_hi = {p | p 0 ∈ Icc ((nx : ℝ) * a) (((nx : ℝ) + 1) * a) ∧
      p 1 ∈ Icc (rayY s φ β₁ (p 0)) (rayY s φ β₂ (p 0)) ∧
      p 2 ∈ Icc (z_lo (p 0) (p 1)) (z_hi (p 0) (p 1))} := by rfl

@[simp, grind =] theorem mem_trapRegion3D_iff {s a φ β₁ β₂ : ℝ} {nx : ℤ} {z_lo z_hi : ℝ → ℝ → ℝ}
    {p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ trapRegion3D s a φ β₁ β₂ nx z_lo z_hi ↔
      p 0 ∈ Icc ((nx : ℝ) * a) (((nx : ℝ) + 1) * a) ∧
      p 1 ∈ Icc (rayY s φ β₁ (p 0)) (rayY s φ β₂ (p 0)) ∧
      p 2 ∈ Icc (z_lo (p 0) (p 1)) (z_hi (p 0) (p 1)) := by rfl

/-- Upper 3D sub-voxel region bounded below by `planeZ mz` and above by `z = (nz + 1) * c`. -/
def trapSubvoxelUpper (s d a c dz φ β₁ β₂ : ℝ) (nx nz mz : ℤ) :
    Set (EuclideanSpace ℝ (Fin 3)) :=
  trapRegion3D s a φ β₁ β₂ nx (planeZ s d dz φ mz) (fun _ _ ↦ ((nz : ℝ) + 1) * c)

theorem trapSubvoxelUpper_def (s d a c dz φ β₁ β₂ : ℝ) (nx nz mz : ℤ) :
    trapSubvoxelUpper s d a c dz φ β₁ β₂ nx nz mz =
      trapRegion3D s a φ β₁ β₂ nx (planeZ s d dz φ mz) (fun _ _ ↦ ((nz : ℝ) + 1) * c) := by rfl

/-- Lower 3D sub-voxel region bounded below by `z = nz * c` and above by `planeZ mz`. -/
def trapSubvoxelLower (s d a c dz φ β₁ β₂ : ℝ) (nx nz mz : ℤ) :
    Set (EuclideanSpace ℝ (Fin 3)) :=
  trapRegion3D s a φ β₁ β₂ nx (fun _ _ ↦ (nz : ℝ) * c) (planeZ s d dz φ mz)

theorem trapSubvoxelLower_def (s d a c dz φ β₁ β₂ : ℝ) (nx nz mz : ℤ) :
    trapSubvoxelLower s d a c dz φ β₁ β₂ nx nz mz =
      trapRegion3D s a φ β₁ β₂ nx (fun _ _ ↦ (nz : ℝ) * c) (planeZ s d dz φ mz) := by rfl

/-- When both rays stay inside `[ny * b, (ny + 1) * b]` and `planeZ ≥ nz * c`,
`trapSubvoxelUpper` is the exact intersection of `voxel3D` with the ray strip and `planeZ ≤ z`. -/
theorem trapSubvoxelUpper_eq_inter_voxel3D {s d a b c dz φ β₁ β₂ : ℝ} {nx ny nz mz : ℤ}
    (hray₁ : ∀ x ∈ Icc ((nx : ℝ) * a) (((nx : ℝ) + 1) * a), (ny : ℝ) * b ≤ rayY s φ β₁ x)
    (hray₂ : ∀ x ∈ Icc ((nx : ℝ) * a) (((nx : ℝ) + 1) * a), rayY s φ β₂ x ≤ ((ny : ℝ) + 1) * b)
    (hzbot : ∀ x ∈ Icc ((nx : ℝ) * a) (((nx : ℝ) + 1) * a),
      ∀ y ∈ Icc (rayY s φ β₁ x) (rayY s φ β₂ x), (nz : ℝ) * c ≤ planeZ s d dz φ mz x y) :
    trapSubvoxelUpper s d a c dz φ β₁ β₂ nx nz mz =
      voxel3D a b c nx ny nz ∩ {p | p 1 ∈ Icc (rayY s φ β₁ (p 0)) (rayY s φ β₂ (p 0)) ∧
        planeZ s d dz φ mz (p 0) (p 1) ≤ p 2} := by
  ext p; simp only [trapSubvoxelUpper_def, mem_trapRegion3D_iff, mem_inter_iff, mem_voxel3D_iff,
    mem_ofPred_eq, mem_Icc]
  exact ⟨fun ⟨hx, hy, hz⟩ ↦ ⟨⟨hx, ⟨le_trans (hray₁ (p 0) hx) hy.1, le_trans hy.2 (hray₂ (p 0) hx)⟩,
    ⟨le_trans (hzbot (p 0) hx (p 1) hy) hz.1, hz.2⟩⟩, ⟨hy, hz.1⟩⟩,
    fun ⟨⟨hx, _, _, hz2⟩, hy, hz1⟩ ↦ ⟨hx, hy, hz1, hz2⟩⟩

private lemma double_integral_trap_signed {s d a c dz φ β₁ β₂ σ : ℝ} {nx nz' mz : ℤ}
    (ha : 0 < a) (htan : 0 < tanAlpha s d dz mz) (hσ : σ ≠ 0)
    (hsin : Real.sin φ ≠ 0) (hcos₁ : Real.cos β₁ ≠ 0) (hcos₂ : Real.cos β₂ ≠ 0)
    (hcosφ₁ : Real.cos (φ - β₁) ≠ 0) (hcosφ₂ : Real.cos (φ - β₂) ≠ 0) :
    (∫ x in (nx : ℝ) * a..((nx : ℝ) + 1) * a,
      ∫ y in rayY s φ β₁ x..rayY s φ β₂ x,
        max (σ * (((nz' : ℝ) + 1) * c - planeZ s d dz φ mz x y)) 0) =
      -((1 / 6 : ℝ) * a ^ 3 * (tanAlpha s d dz mz / Real.sin φ) *
        ((Real.cos (φ - β₁) / Real.cos β₁) *
            ((max (σ * gFactor s d a c dz φ β₁ nx nz' mz) 0) ^ 3 -
              (max (σ * fFactor s d a c dz φ β₁ nx nz' mz) 0) ^ 3) -
          (Real.cos (φ - β₂) / Real.cos β₂) *
            ((max (σ * gFactor s d a c dz φ β₂ nx nz' mz) 0) ^ 3 -
              (max (σ * fFactor s d a c dz φ β₂ nx nz' mz) 0) ^ 3))) / σ ^ 2 := by
  set t := tanAlpha s d dz mz
  let m : ℝ → ℝ := fun β ↦ σ * t * (Real.cos β / Real.cos (φ - β))
  let k : ℝ → ℝ := fun β ↦ σ * (((nz' : ℝ) + 1) * c) - m β * (s * Real.cos φ)
  have hm_ne : ∀ β, Real.cos β ≠ 0 → Real.cos (φ - β) ≠ 0 → m β ≠ 0 := fun β hc hcp ↦
    mul_ne_zero (mul_ne_zero hσ htan.ne') (div_ne_zero hc hcp)
  have hinner : ∀ x : ℝ, ∫ y in rayY s φ β₁ x..rayY s φ β₂ x,
        max (σ * (((nz' : ℝ) + 1) * c - planeZ s d dz φ mz x y)) 0 =
      ((max (m β₂ * x + k β₂) 0) ^ 2 - (max (m β₁ * x + k β₁) 0) ^ 2) /
        (2 * (σ * t * Real.sin φ)) := fun x ↦ by
    rw [show (fun y : ℝ ↦ max (σ * (((nz' : ℝ) + 1) * c - planeZ s d dz φ mz x y)) 0) =
        fun y : ℝ ↦ max (σ * t * Real.sin φ * y +
          σ * (((nz' : ℝ) + 1) * c - t * (s - x * Real.cos φ))) 0 by
      ext y; rw [planeZ_def]; congr 1; ring,
      integral_max_affine_zero (mul_ne_zero (mul_ne_zero hσ htan.ne') hsin)]
    have hr : ∀ β, Real.cos (φ - β) ≠ 0 → σ * t * Real.sin φ * rayY s φ β x +
        σ * (((nz' : ℝ) + 1) * c - t * (s - x * Real.cos φ)) = m β * x + k β := fun β hcp ↦ by
      have hp := planeZ_rayY (s := s) (d := d) (dz := dz) (φ := φ) (β := β) (mz := mz) (x := x) hcp
      rw [planeZ_def] at hp; dsimp [m, k]; linear_combination -σ * hp
    rw [hr β₁ hcosφ₁, hr β₂ hcosφ₂]
  have hint : ∀ β, IntervalIntegrable (fun x : ℝ ↦ (max (m β * x + k β) 0) ^ 2) volume
      ((nx : ℝ) * a) (((nx : ℝ) + 1) * a) := fun β ↦
    (show Continuous fun x : ℝ ↦ (max (m β * x + k β) 0) ^ 2 by fun_prop).intervalIntegrable _ _
  have heval : ∀ β x v, Real.cos (φ - β) ≠ 0 →
      ((nz' : ℝ) + 1) * c - planeZ s d dz φ mz x (rayY s φ β x) = a * t * v →
      max (m β * x + k β) 0 = a * t * max (σ * v) 0 := fun β x v hcp h ↦ by
    rw [planeZ_rayY hcp] at h
    rw [show m β * x + k β = a * t * (σ * v) by dsimp [m, k]; linear_combination σ * h,
      ← mul_zero (a * t), ← mul_max_of_nonneg _ _ (mul_pos ha htan).le, mul_zero]
  simp_rw [hinner]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_sub (hint β₂) (hint β₁),
    integral_max_affine_zero_sq (hm_ne β₂ hcos₂ hcosφ₂),
    integral_max_affine_zero_sq (hm_ne β₁ hcos₁ hcosφ₁),
    heval β₁ _ _ hcosφ₁ (top_sub_planeZ_rayY_nx_succ ha.ne' htan.ne' hcosφ₁),
    heval β₁ _ _ hcosφ₁ (top_sub_planeZ_rayY_nx ha.ne' htan.ne' hcosφ₁),
    heval β₂ _ _ hcosφ₂ (top_sub_planeZ_rayY_nx_succ ha.ne' htan.ne' hcosφ₂),
    heval β₂ _ _ hcosφ₂ (top_sub_planeZ_rayY_nx ha.ne' htan.ne' hcosφ₂)]
  dsimp [m]; field_simp [hσ, htan.ne', hsin, hcos₁, hcos₂, hcosφ₁, hcosφ₂]; ring

/-- **Uniform Double-FTC Volume Theorem (all 16 sign patterns)**: for every orthorhombic voxel
(`a, b, c > 0`) and positive-slope slanted plane (`tanAlpha > 0`), the exact 3D Lebesgue volume
of `trapSubvoxelUpper` divided by `a * b * c` equals `volRelTrapezoid3D` across all 16 binary
configurations of `(posSwitch g₁, posSwitch f₁, posSwitch g₂, posSwitch f₂) ∈ {0, 1}⁴`. -/
theorem volume_real_trapSubvoxelUpper_div {s d a b c dz φ β₁ β₂ : ℝ} {nx nz mz : ℤ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (htan : 0 < tanAlpha s d dz mz)
    (hsin : Real.sin φ ≠ 0) (hcos₁ : Real.cos β₁ ≠ 0) (hcos₂ : Real.cos β₂ ≠ 0)
    (hcosφ₁ : Real.cos (φ - β₁) ≠ 0) (hcosφ₂ : Real.cos (φ - β₂) ≠ 0)
    (hray : ∀ x ∈ Icc ((nx : ℝ) * a) (((nx : ℝ) + 1) * a), rayY s φ β₁ x ≤ rayY s φ β₂ x) :
    volume.real (trapSubvoxelUpper s d a c dz φ β₁ β₂ nx nz mz) / (a * b * c) =
      volRelTrapezoid3D s d a b c dz φ β₁ β₂ nx nz mz := by
  have hnn : 0 ≤ volume.real (trapSubvoxelUpper s d a c dz φ β₁ β₂ nx nz mz) :=
    MeasureTheory.measureReal_nonneg
  rw [trapSubvoxelUpper_def, trapRegion3D_def, volume_real_region3D (by linarith)
    (continuous_rayY s φ β₁) (continuous_rayY s φ β₂) (continuous_planeZ s d dz φ mz)
    (continuous_uncurry_const (((nz : ℝ) + 1) * c)) hray] at hnn ⊢
  have hI := double_integral_trap_signed (s := s) (d := d) (a := a) (c := c) (dz := dz)
    (φ := φ) (β₁ := β₁) (β₂ := β₂) (σ := 1) (nx := nx) (nz' := nz) (mz := mz)
    ha htan one_ne_zero hsin hcos₁ hcos₂ hcosφ₁ hcosφ₂
  simp only [one_mul, one_pow, div_one] at hI; rw [hI] at hnn ⊢
  rw [← abs_of_nonneg hnn, abs_neg, mul_assoc ((1 / 6 : ℝ) * a ^ 3), abs_mul,
    abs_of_pos (mul_pos (by norm_num) (pow_pos ha 3)), volRelTrapezoid3D_def,
    volRelTrapezoid3DCoeff_def]
  simp only [posSwitch_mul_cube]; field_simp [ha.ne', hb.ne', hc.ne']

/-- Exact 3D Lebesgue volume of `trapSubvoxelLower` when `tanAlpha s d dz mz < 0`, reduced to
`volRelTrapezoid3D` by `z ↦ -z` reflection (`nz ↦ -nz - 1`, `mz ↦ -mz`). -/
theorem volume_real_trapSubvoxelLower_div_of_neg {s d a b c dz φ β₁ β₂ : ℝ} {nx nz mz : ℤ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (htan : tanAlpha s d dz mz < 0)
    (hsin : Real.sin φ ≠ 0) (hcos₁ : Real.cos β₁ ≠ 0) (hcos₂ : Real.cos β₂ ≠ 0)
    (hcosφ₁ : Real.cos (φ - β₁) ≠ 0) (hcosφ₂ : Real.cos (φ - β₂) ≠ 0)
    (hray : ∀ x ∈ Icc ((nx : ℝ) * a) (((nx : ℝ) + 1) * a), rayY s φ β₁ x ≤ rayY s φ β₂ x) :
    volume.real (trapSubvoxelLower s d a c dz φ β₁ β₂ nx nz mz) / (a * b * c) =
      volRelTrapezoid3D s d a b c dz φ β₁ β₂ nx (-nz - 1) (-mz) := by
  rw [show volume.real (trapSubvoxelLower s d a c dz φ β₁ β₂ nx nz mz) =
      volume.real (trapSubvoxelUpper s d a c dz φ β₁ β₂ nx (-nz - 1) (-mz)) by
    rw [trapSubvoxelLower_def, trapSubvoxelUpper_def, trapRegion3D_def, trapRegion3D_def,
      volume_real_region3D (by linarith) (continuous_rayY s φ β₁) (continuous_rayY s φ β₂)
        (continuous_uncurry_const ((nz : ℝ) * c)) (continuous_planeZ s d dz φ mz) hray,
      volume_real_region3D (by linarith) (continuous_rayY s φ β₁) (continuous_rayY s φ β₂)
        (continuous_planeZ s d dz φ (-mz))
        (continuous_uncurry_const ((((-nz - 1 : ℤ) : ℝ) + 1) * c)) hray]
    congr 1; ext x; congr 1; ext y
    simp only [planeZ_neg_mz, Int.cast_sub, Int.cast_neg, Int.cast_one]; congr 1; ring]
  exact volume_real_trapSubvoxelUpper_div ha hb hc (by rw [tanAlpha_neg]; linarith)
    hsin hcos₁ hcos₂ hcosφ₁ hcosφ₂ hray

/-- Exact 3D Lebesgue volume of `trapSubvoxelLower` when `0 < tanAlpha s d dz mz`, expressed via
`volRelTrapezoid3DLower` (bottom-face signs on `nz - 1`). -/
theorem volume_real_trapSubvoxelLower_div_of_pos {s d a b c dz φ β₁ β₂ : ℝ} {nx nz mz : ℤ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (htan : 0 < tanAlpha s d dz mz)
    (hsin : Real.sin φ ≠ 0) (hcos₁ : Real.cos β₁ ≠ 0) (hcos₂ : Real.cos β₂ ≠ 0)
    (hcosφ₁ : Real.cos (φ - β₁) ≠ 0) (hcosφ₂ : Real.cos (φ - β₂) ≠ 0)
    (hray : ∀ x ∈ Icc ((nx : ℝ) * a) (((nx : ℝ) + 1) * a), rayY s φ β₁ x ≤ rayY s φ β₂ x) :
    volume.real (trapSubvoxelLower s d a c dz φ β₁ β₂ nx nz mz) / (a * b * c) =
      volRelTrapezoid3DLower s d a b c dz φ β₁ β₂ nx nz mz := by
  have hnn : 0 ≤ volume.real (trapSubvoxelLower s d a c dz φ β₁ β₂ nx nz mz) :=
    MeasureTheory.measureReal_nonneg
  rw [trapSubvoxelLower_def, trapRegion3D_def, volume_real_region3D (by linarith)
    (continuous_rayY s φ β₁) (continuous_rayY s φ β₂) (continuous_uncurry_const ((nz : ℝ) * c))
    (continuous_planeZ s d dz φ mz) hray] at hnn ⊢
  have hI := double_integral_trap_signed (s := s) (d := d) (a := a) (c := c) (dz := dz)
    (φ := φ) (β₁ := β₁) (β₂ := β₂) (σ := -1) (nx := nx) (nz' := nz - 1) (mz := mz)
    ha htan (by norm_num) hsin hcos₁ hcos₂ hcosφ₁ hcosφ₂
  rw [show (∫ x in (nx : ℝ) * a..((nx : ℝ) + 1) * a,
        ∫ y in rayY s φ β₁ x..rayY s φ β₂ x, max (planeZ s d dz φ mz x y - (nz : ℝ) * c) 0) =
      ∫ x in (nx : ℝ) * a..((nx : ℝ) + 1) * a, ∫ y in rayY s φ β₁ x..rayY s φ β₂ x,
        max ((-1 : ℝ) * ((((nz - 1 : ℤ) : ℝ) + 1) * c - planeZ s d dz φ mz x y)) 0 by
      congr 1; ext x; congr 1; ext y; simp only [Int.cast_sub, Int.cast_one]; congr 1; ring,
    hI] at hnn ⊢
  have hnc : ∀ u : ℝ, (max (-1 * u) 0) ^ 3 = -(posSwitch (-u) * u ^ 3) := fun u ↦ by
    rw [neg_one_mul, ← posSwitch_mul_cube (-u)]; ring
  simp only [hnc, neg_one_sq, div_one] at hnn ⊢
  set t := tanAlpha s d dz mz / Real.sin φ
  set c₁ := Real.cos (φ - β₁) / Real.cos β₁; set c₂ := Real.cos (φ - β₂) / Real.cos β₂
  set g₁ := gFactor s d a c dz φ β₁ nx (nz - 1) mz; set f₁ := fFactor s d a c dz φ β₁ nx (nz - 1) mz
  set g₂ := gFactor s d a c dz φ β₂ nx (nz - 1) mz; set f₂ := fFactor s d a c dz φ β₂ nx (nz - 1) mz
  have hsimp : -((1 / 6 : ℝ) * a ^ 3 * t *
      (c₁ * (-(posSwitch (-g₁) * g₁ ^ 3) - -(posSwitch (-f₁) * f₁ ^ 3)) -
        c₂ * (-(posSwitch (-g₂) * g₂ ^ 3) - -(posSwitch (-f₂) * f₂ ^ 3)))) =
      ((1 / 6 : ℝ) * a ^ 3) * (t * (c₁ * (posSwitch (-g₁) * g₁ ^ 3 - posSwitch (-f₁) * f₁ ^ 3) -
        c₂ * (posSwitch (-g₂) * g₂ ^ 3 - posSwitch (-f₂) * f₂ ^ 3))) := by ring
  rw [hsimp] at hnn ⊢
  rw [← abs_of_nonneg hnn, abs_mul, abs_of_pos (mul_pos (by norm_num) (pow_pos ha 3)),
    volRelTrapezoid3DLower_def, volRelTrapezoid3DCoeff_def]
  dsimp only [t, c₁, c₂, g₁, f₁, g₂, f₂]; field_simp [ha.ne', hb.ne', hc.ne']

/-- Specialization of `volRelTrapezoid3D` to the single-tetrahedron case `C = (1, 0, 0, 0)`. -/
theorem volRelTrapezoid3D_tetrahedron {s d a b c dz φ β₁ β₂ : ℝ} {nx nz mz : ℤ}
    (hg₁ : 0 < gFactor s d a c dz φ β₁ nx nz mz) (hf₁ : fFactor s d a c dz φ β₁ nx nz mz ≤ 0)
    (hg₂ : gFactor s d a c dz φ β₂ nx nz mz ≤ 0) (hf₂ : fFactor s d a c dz φ β₂ nx nz mz ≤ 0) :
    volRelTrapezoid3D s d a b c dz φ β₁ β₂ nx nz mz = (1 / 6 : ℝ) * (a ^ 2 / (b * c)) *
      |(tanAlpha s d dz mz / Real.sin φ) * (Real.cos (φ - β₁) / Real.cos β₁) *
        gFactor s d a c dz φ β₁ nx nz mz ^ 3| := by
  rw [volRelTrapezoid3D_def, volRelTrapezoid3DCoeff_def, posSwitch_of_pos hg₁,
    posSwitch_of_nonpos hf₁, posSwitch_of_nonpos hg₂, posSwitch_of_nonpos hf₂]; ring_nf

/-- Specialization of `volRelTrapezoid3D` to the difference-of-tetrahedra case `(1, 0, 1, 0)`. -/
theorem volRelTrapezoid3D_diffTetrahedra {s d a b c dz φ β₁ β₂ : ℝ} {nx nz mz : ℤ}
    (hg₁ : 0 < gFactor s d a c dz φ β₁ nx nz mz) (hf₁ : fFactor s d a c dz φ β₁ nx nz mz ≤ 0)
    (hg₂ : 0 < gFactor s d a c dz φ β₂ nx nz mz) (hf₂ : fFactor s d a c dz φ β₂ nx nz mz ≤ 0) :
    volRelTrapezoid3D s d a b c dz φ β₁ β₂ nx nz mz = (1 / 6 : ℝ) * (a ^ 2 / (b * c)) *
      |(tanAlpha s d dz mz / Real.sin φ) *
        ((Real.cos (φ - β₁) / Real.cos β₁) * gFactor s d a c dz φ β₁ nx nz mz ^ 3 -
          (Real.cos (φ - β₂) / Real.cos β₂) * gFactor s d a c dz φ β₂ nx nz mz ^ 3)| := by
  rw [volRelTrapezoid3D_def, volRelTrapezoid3DCoeff_def, posSwitch_of_pos hg₁,
    posSwitch_of_nonpos hf₁, posSwitch_of_pos hg₂, posSwitch_of_nonpos hf₂]; ring_nf

/-- Specialization of `volRelTrapezoid3D` to the full prismatoid case `C = (1, 1, 1, 1)`. -/
theorem volRelTrapezoid3D_prismatoid {s d a b c dz φ β₁ β₂ : ℝ} {nx nz mz : ℤ}
    (hg₁ : 0 < gFactor s d a c dz φ β₁ nx nz mz) (hf₁ : 0 < fFactor s d a c dz φ β₁ nx nz mz)
    (hg₂ : 0 < gFactor s d a c dz φ β₂ nx nz mz) (hf₂ : 0 < fFactor s d a c dz φ β₂ nx nz mz) :
    volRelTrapezoid3D s d a b c dz φ β₁ β₂ nx nz mz = (1 / 6 : ℝ) * (a ^ 2 / (b * c)) *
      |(tanAlpha s d dz mz / Real.sin φ) *
        ((Real.cos (φ - β₁) / Real.cos β₁) *
            (gFactor s d a c dz φ β₁ nx nz mz ^ 3 - fFactor s d a c dz φ β₁ nx nz mz ^ 3) -
          (Real.cos (φ - β₂) / Real.cos β₂) *
            (gFactor s d a c dz φ β₂ nx nz mz ^ 3 - fFactor s d a c dz φ β₂ nx nz mz ^ 3))| := by
  rw [volRelTrapezoid3D_def, volRelTrapezoid3DCoeff_def, posSwitch_of_pos hg₁,
    posSwitch_of_pos hf₁, posSwitch_of_pos hg₂, posSwitch_of_pos hf₂]; ring_nf

end UnifiedRelativeVolume

/-! ### Residual slab `volResTrapezoid3D` and Figure 4 vertical decomposition -/

section ResidualAndComposition

/-- Residual relative volume between consecutive detector rows `mz - 1` and `mz`. -/
def volResTrapezoid3D (s d a b c dz φ β₁ β₂ : ℝ) (nx nz mz : ℤ) : ℝ :=
  volRelTrapezoid3D s d a b c dz φ β₁ β₂ nx nz (mz - 1) -
    volRelTrapezoid3D s d a b c dz φ β₁ β₂ nx nz mz

theorem volResTrapezoid3D_def (s d a b c dz φ β₁ β₂ : ℝ) (nx nz mz : ℤ) :
    volResTrapezoid3D s d a b c dz φ β₁ β₂ nx nz mz =
      volRelTrapezoid3D s d a b c dz φ β₁ β₂ nx nz (mz - 1) -
        volRelTrapezoid3D s d a b c dz φ β₁ β₂ nx nz mz := by rfl

/-- 3D sub-voxel slab between slanted planes `mz - 1` and `mz`, clipped at `(nz + 1) * c`. -/
def trapSubvoxelSlab (s d a c dz φ β₁ β₂ : ℝ) (nx nz mz : ℤ) :
    Set (EuclideanSpace ℝ (Fin 3)) :=
  trapRegion3D s a φ β₁ β₂ nx (planeZ s d dz φ (mz - 1))
    (fun x y ↦ min (planeZ s d dz φ mz x y) (((nz : ℝ) + 1) * c))

theorem trapSubvoxelSlab_def (s d a c dz φ β₁ β₂ : ℝ) (nx nz mz : ℤ) :
    trapSubvoxelSlab s d a c dz φ β₁ β₂ nx nz mz =
      trapRegion3D s a φ β₁ β₂ nx (planeZ s d dz φ (mz - 1))
        (fun x y ↦ min (planeZ s d dz φ mz x y) (((nz : ℝ) + 1) * c)) := by rfl

/-- Full vertical trapezoidal prism spanning `z ∈ [nz * c, (nz + 1) * c]`. -/
def trapPrism3D (s a c φ β₁ β₂ : ℝ) (nx nz : ℤ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  trapRegion3D s a φ β₁ β₂ nx (fun _ _ ↦ (nz : ℝ) * c) (fun _ _ ↦ ((nz : ℝ) + 1) * c)

theorem trapPrism3D_def (s a c φ β₁ β₂ : ℝ) (nx nz : ℤ) :
    trapPrism3D s a c φ β₁ β₂ nx nz =
      trapRegion3D s a φ β₁ β₂ nx (fun _ _ ↦ (nz : ℝ) * c) (fun _ _ ↦ ((nz : ℝ) + 1) * c) := by rfl

private lemma max_sub_eq_add_max_min {z_lo z_hi z_top : ℝ} (hle : z_lo ≤ z_hi) :
    max (z_top - z_lo) 0 = max (min z_hi z_top - z_lo) 0 + max (z_top - z_hi) 0 := by
  rcases le_total z_top z_lo with h1 | h1
  · have h2 := le_trans h1 hle
    rw [min_eq_right h2, max_eq_right (sub_nonpos.mpr h1), max_eq_right (sub_nonpos.mpr h2),
      add_zero]
  · rcases le_total z_top z_hi with h2 | h2
    · rw [min_eq_right h2, max_eq_left (sub_nonneg.mpr h1), max_eq_right (sub_nonpos.mpr h2),
        add_zero]
    · rw [min_eq_left h2, max_eq_left (sub_nonneg.mpr hle), max_eq_left (sub_nonneg.mpr h1),
        max_eq_left (sub_nonneg.mpr h2)]; ring

/-- Exact 3D Lebesgue volume of `trapSubvoxelSlab` divided by `a * b * c` equals
`volResTrapezoid3D` whenever the `mz - 1` plane lies below the `mz` plane on the trapezoid. -/
theorem volume_real_trapSubvoxelSlab_div {s d a b c dz φ β₁ β₂ : ℝ} {nx nz mz : ℤ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (htan_prev : 0 < tanAlpha s d dz (mz - 1)) (htan : 0 < tanAlpha s d dz mz)
    (hsin : Real.sin φ ≠ 0) (hcos₁ : Real.cos β₁ ≠ 0) (hcos₂ : Real.cos β₂ ≠ 0)
    (hcosφ₁ : Real.cos (φ - β₁) ≠ 0) (hcosφ₂ : Real.cos (φ - β₂) ≠ 0)
    (hray : ∀ x ∈ Icc ((nx : ℝ) * a) (((nx : ℝ) + 1) * a), rayY s φ β₁ x ≤ rayY s φ β₂ x)
    (hplane : ∀ x ∈ Icc ((nx : ℝ) * a) (((nx : ℝ) + 1) * a),
      ∀ y ∈ Icc (rayY s φ β₁ x) (rayY s φ β₂ x),
        planeZ s d dz φ (mz - 1) x y ≤ planeZ s d dz φ mz x y) :
    volume.real (trapSubvoxelSlab s d a c dz φ β₁ β₂ nx nz mz) / (a * b * c) =
      volResTrapezoid3D s d a b c dz φ β₁ β₂ nx nz mz := by
  have hc_top := continuous_uncurry_const (((nz : ℝ) + 1) * c)
  have hcz_prev := continuous_planeZ s d dz φ (mz - 1)
  have hcz_cur := continuous_planeZ s d dz φ mz
  have hadd := volume_real_region3D_add (by linarith : (nx : ℝ) * a ≤ ((nx : ℝ) + 1) * a)
    (continuous_rayY s φ β₁) (continuous_rayY s φ β₂) hcz_prev hc_top hcz_prev
    (show Continuous (Function.uncurry fun x y ↦ min (planeZ s d dz φ mz x y) (((nz : ℝ) + 1) * c))
      from hcz_cur.min hc_top) hcz_cur hc_top hray
    (fun x hx y hy ↦ max_sub_eq_add_max_min (hplane x hx y hy))
  have hslab : volume.real (trapSubvoxelSlab s d a c dz φ β₁ β₂ nx nz mz) =
      volume.real (trapSubvoxelUpper s d a c dz φ β₁ β₂ nx nz (mz - 1)) -
        volume.real (trapSubvoxelUpper s d a c dz φ β₁ β₂ nx nz mz) := by
    rw [trapSubvoxelSlab_def, trapSubvoxelUpper_def, trapSubvoxelUpper_def,
      trapRegion3D_def, trapRegion3D_def, trapRegion3D_def]; linarith
  rw [hslab, sub_div,
    volume_real_trapSubvoxelUpper_div ha hb hc htan_prev hsin hcos₁ hcos₂ hcosφ₁ hcosφ₂ hray,
    volume_real_trapSubvoxelUpper_div ha hb hc htan hsin hcos₁ hcos₂ hcosφ₁ hcosφ₂ hray,
    volResTrapezoid3D_def]

/-- **Figure 4 (`fig:3d_composition`) vertical segmentation theorem**: splitting a trapezoidal
prism along `z = z_mid ∈ [nz * c, (nz + 1) * c]` into upper and lower halves, subtracting the
blue sub-voxels to obtain the green cells, and summing them to get the divided middle cell. -/
theorem fig4_vertical_decomposition {s a c φ β₁ β₂ z_mid : ℝ} {nx nz : ℤ}
    {z_lo z_hi : ℝ → ℝ → ℝ} (ha : 0 ≤ a)
    (hz_mid : z_mid ∈ Icc ((nz : ℝ) * c) (((nz : ℝ) + 1) * c))
    (hcz_lo : Continuous (Function.uncurry z_lo)) (hcz_hi : Continuous (Function.uncurry z_hi))
    (hray : ∀ x ∈ Icc ((nx : ℝ) * a) (((nx : ℝ) + 1) * a), rayY s φ β₁ x ≤ rayY s φ β₂ x)
    (hlo_le : ∀ x ∈ Icc ((nx : ℝ) * a) (((nx : ℝ) + 1) * a),
      ∀ y ∈ Icc (rayY s φ β₁ x) (rayY s φ β₂ x), z_lo x y ≤ z_mid)
    (hhi_ge : ∀ x ∈ Icc ((nx : ℝ) * a) (((nx : ℝ) + 1) * a),
      ∀ y ∈ Icc (rayY s φ β₁ x) (rayY s φ β₂ x), z_mid ≤ z_hi x y) :
    let prismUpper := trapRegion3D s a φ β₁ β₂ nx (fun _ _ ↦ z_mid) (fun _ _ ↦ ((nz : ℝ) + 1) * c)
    let prismLower := trapRegion3D s a φ β₁ β₂ nx (fun _ _ ↦ (nz : ℝ) * c) (fun _ _ ↦ z_mid)
    let upperBlue := trapRegion3D s a φ β₁ β₂ nx z_hi (fun _ _ ↦ ((nz : ℝ) + 1) * c)
    let lowerBlue := trapRegion3D s a φ β₁ β₂ nx (fun _ _ ↦ (nz : ℝ) * c) z_lo
    let upperGreen := trapRegion3D s a φ β₁ β₂ nx (fun _ _ ↦ z_mid)
      (fun x y ↦ min (z_hi x y) (((nz : ℝ) + 1) * c))
    let lowerGreen := trapRegion3D s a φ β₁ β₂ nx (fun x y ↦ max (z_lo x y) ((nz : ℝ) * c))
      (fun _ _ ↦ z_mid)
    let middleCell := trapRegion3D s a φ β₁ β₂ nx (fun x y ↦ max (z_lo x y) ((nz : ℝ) * c))
      (fun x y ↦ min (z_hi x y) (((nz : ℝ) + 1) * c))
    volume.real (trapPrism3D s a c φ β₁ β₂ nx nz) =
        volume.real prismUpper + volume.real prismLower ∧
      volume.real upperGreen = volume.real prismUpper - volume.real upperBlue ∧
      volume.real lowerGreen = volume.real prismLower - volume.real lowerBlue ∧
      volume.real middleCell = volume.real upperGreen + volume.real lowerGreen ∧
      volume.real middleCell = volume.real (trapPrism3D s a c φ β₁ β₂ nx nz) -
        volume.real upperBlue - volume.real lowerBlue := by
  intro prismUpper prismLower upperBlue lowerBlue upperGreen lowerGreen middleCell
  have hx : (nx : ℝ) * a ≤ ((nx : ℝ) + 1) * a := by linarith
  have hcy₁ := continuous_rayY s φ β₁; have hcy₂ := continuous_rayY s φ β₂
  have hc_bot := continuous_uncurry_const ((nz : ℝ) * c)
  have hc_top := continuous_uncurry_const (((nz : ℝ) + 1) * c)
  have hc_mid := continuous_uncurry_const z_mid
  have hc_lo_max : Continuous (Function.uncurry fun x y ↦ max (z_lo x y) ((nz : ℝ) * c)) :=
    hcz_lo.max hc_bot
  have hc_hi_min : Continuous (Function.uncurry fun x y ↦ min (z_hi x y) (((nz : ℝ) + 1) * c)) :=
    hcz_hi.min hc_top
  have hprism : volume.real (trapPrism3D s a c φ β₁ β₂ nx nz) =
      volume.real prismUpper + volume.real prismLower := by
    rw [trapPrism3D_def]
    refine volume_real_region3D_add hx hcy₁ hcy₂ hc_bot hc_top hc_mid hc_top hc_bot hc_mid hray
      fun _ _ _ _ ↦ ?_
    rw [max_eq_left (sub_nonneg.mpr (le_trans hz_mid.1 hz_mid.2)),
      max_eq_left (sub_nonneg.mpr hz_mid.2), max_eq_left (sub_nonneg.mpr hz_mid.1)]; ring
  have hup_add := volume_real_region3D_add hx hcy₁ hcy₂ hc_mid hc_top hc_mid hc_hi_min hcz_hi hc_top
    hray fun x hxm y hym ↦ max_sub_eq_add_max_min (hhi_ge x hxm y hym)
  have hup : volume.real upperGreen = volume.real prismUpper - volume.real upperBlue := by
    dsimp [upperGreen, prismUpper, upperBlue]; simp only [trapRegion3D_def]; linarith
  have hlo_add := volume_real_region3D_add hx hcy₁ hcy₂ hc_bot hc_mid hc_lo_max hc_mid hc_bot hcz_lo
    hray fun x hxm y hym ↦ by
      have hle := hlo_le x hxm y hym
      rcases le_total (z_lo x y) ((nz : ℝ) * c) with h1 | h1
      · rw [max_eq_right h1, max_eq_right (sub_nonpos.mpr h1), add_zero]
      · rw [max_eq_left h1, max_eq_left (sub_nonneg.mpr hle),
          max_eq_left (sub_nonneg.mpr hz_mid.1), max_eq_left (sub_nonneg.mpr h1)]; ring
  have hlo : volume.real lowerGreen = volume.real prismLower - volume.real lowerBlue := by
    dsimp [lowerGreen, prismLower, lowerBlue]; simp only [trapRegion3D_def]; linarith
  have hmid : volume.real middleCell = volume.real upperGreen + volume.real lowerGreen := by
    dsimp [middleCell, upperGreen, lowerGreen]; simp only [trapRegion3D_def]
    refine volume_real_region3D_add hx hcy₁ hcy₂ hc_lo_max hc_hi_min hc_mid hc_hi_min hc_lo_max
      hc_mid hray fun x hxm y hym ↦ ?_
    have h1 := le_min (hhi_ge x hxm y hym) hz_mid.2; have h2 := max_le (hlo_le x hxm y hym) hz_mid.1
    rw [max_eq_left (sub_nonneg.mpr (le_trans h2 h1)), max_eq_left (sub_nonneg.mpr h1),
      max_eq_left (sub_nonneg.mpr h2)]; ring
  exact ⟨hprism, hup, hlo, hmid, by linarith⟩

/-- Figure 4 relative-volume decomposition specialized to slanted detector planes `mz_hi > 0`
and `mz_lo > 0`. -/
theorem fig4_vertical_decomposition_rel {s d a b c dz φ β₁ β₂ z_mid : ℝ}
    {nx nz mz_lo mz_hi : ℤ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (htan_lo : 0 < tanAlpha s d dz mz_lo) (htan_hi : 0 < tanAlpha s d dz mz_hi)
    (hsin : Real.sin φ ≠ 0) (hcos₁ : Real.cos β₁ ≠ 0) (hcos₂ : Real.cos β₂ ≠ 0)
    (hcosφ₁ : Real.cos (φ - β₁) ≠ 0) (hcosφ₂ : Real.cos (φ - β₂) ≠ 0)
    (hz_mid : z_mid ∈ Icc ((nz : ℝ) * c) (((nz : ℝ) + 1) * c))
    (hray : ∀ x ∈ Icc ((nx : ℝ) * a) (((nx : ℝ) + 1) * a), rayY s φ β₁ x ≤ rayY s φ β₂ x)
    (hlo_le : ∀ x ∈ Icc ((nx : ℝ) * a) (((nx : ℝ) + 1) * a),
      ∀ y ∈ Icc (rayY s φ β₁ x) (rayY s φ β₂ x), planeZ s d dz φ mz_lo x y ≤ z_mid)
    (hhi_ge : ∀ x ∈ Icc ((nx : ℝ) * a) (((nx : ℝ) + 1) * a),
      ∀ y ∈ Icc (rayY s φ β₁ x) (rayY s φ β₂ x), z_mid ≤ planeZ s d dz φ mz_hi x y) :
    volume.real (trapRegion3D s a φ β₁ β₂ nx
        (fun x y ↦ max (planeZ s d dz φ mz_lo x y) ((nz : ℝ) * c))
        (fun x y ↦ min (planeZ s d dz φ mz_hi x y) (((nz : ℝ) + 1) * c))) / (a * b * c) =
      volume.real (trapPrism3D s a c φ β₁ β₂ nx nz) / (a * b * c) -
        volRelTrapezoid3D s d a b c dz φ β₁ β₂ nx nz mz_hi -
        volRelTrapezoid3DLower s d a b c dz φ β₁ β₂ nx nz mz_lo := by
  have hmid := (fig4_vertical_decomposition ha.le hz_mid (continuous_planeZ s d dz φ mz_lo)
    (continuous_planeZ s d dz φ mz_hi) hray hlo_le hhi_ge).2.2.2.2
  rw [hmid, sub_div, sub_div, ← trapSubvoxelUpper_def, ← trapSubvoxelLower_def,
    volume_real_trapSubvoxelUpper_div ha hb hc htan_hi hsin hcos₁ hcos₂ hcosφ₁ hcosφ₂ hray,
    volume_real_trapSubvoxelLower_div_of_pos ha hb hc htan_lo hsin hcos₁ hcos₂ hcosφ₁ hcosφ₂ hray]

/-- Explicit Figure 4 coefficient specialization for an upper blue cell `C = (1, 1, 0, 1)`. -/
theorem volRelTrapezoid3DCoeff_fig4_upperBlue {s d a b c dz φ β₁ β₂ : ℝ} {nx nz mz : ℤ}
    (hg₁ : 0 < gFactor s d a c dz φ β₁ nx nz mz) (hf₁ : 0 < fFactor s d a c dz φ β₁ nx nz mz)
    (hg₂ : gFactor s d a c dz φ β₂ nx nz mz ≤ 0) (hf₂ : 0 < fFactor s d a c dz φ β₂ nx nz mz) :
    volRelTrapezoid3D s d a b c dz φ β₁ β₂ nx nz mz =
      volRelTrapezoid3DCoeff s d a b c dz φ β₁ β₂ nx nz mz 1 1 0 1 := by
  rw [volRelTrapezoid3D_def, posSwitch_of_pos hg₁, posSwitch_of_pos hf₁,
    posSwitch_of_nonpos hg₂, posSwitch_of_pos hf₂]

/-- Explicit Figure 4 coefficient specialization for a lower blue cell `C = (0, 0, 1, 0)`. -/
theorem volRelTrapezoid3DCoeff_fig4_lowerBlue {s d a b c dz φ β₁ β₂ : ℝ} {nx nz mz : ℤ}
    (hg₁ : 0 ≤ gFactor s d a c dz φ β₁ nx (nz - 1) mz)
    (hf₁ : 0 ≤ fFactor s d a c dz φ β₁ nx (nz - 1) mz)
    (hg₂ : gFactor s d a c dz φ β₂ nx (nz - 1) mz < 0)
    (hf₂ : 0 ≤ fFactor s d a c dz φ β₂ nx (nz - 1) mz) :
    volRelTrapezoid3DLower s d a b c dz φ β₁ β₂ nx nz mz =
      volRelTrapezoid3DCoeff s d a b c dz φ β₁ β₂ nx (nz - 1) mz 0 0 1 0 := by
  rw [volRelTrapezoid3DLower_def, posSwitch_of_nonpos (neg_nonpos.mpr hg₁),
    posSwitch_of_nonpos (neg_nonpos.mpr hf₁), posSwitch_of_pos (neg_pos.mpr hg₂),
    posSwitch_of_nonpos (neg_nonpos.mpr hf₂)]

end ResidualAndComposition

/-! ### Singularity limit `φ → 0` and concrete non-degenerate orthorhombic witness -/

section SingularityLimitAndWitness

/-- At `φ = 0`, `gFactor` is independent of the detector ray angle `β` (whenever `cos β ≠ 0`). -/
theorem gFactor_zero_phi {s d a c dz β : ℝ} {nx nz mz : ℤ} (hcosβ : Real.cos β ≠ 0) :
    gFactor s d a c dz 0 β nx nz mz =
      (c / a) * (((nz : ℝ) + 1) / tanAlpha s d dz mz) - (s - ((nx : ℝ) + 1) * a) / a := by
  rw [gFactor_def, zero_sub, Real.cos_neg, div_self hcosβ, one_mul, Real.cos_zero, mul_one]

/-- At `φ = 0`, `fFactor` is independent of the detector ray angle `β` (whenever `cos β ≠ 0`). -/
theorem fFactor_zero_phi {s d a c dz β : ℝ} {nx nz mz : ℤ} (hcosβ : Real.cos β ≠ 0) :
    fFactor s d a c dz 0 β nx nz mz =
      (c / a) * (((nz : ℝ) + 1) / tanAlpha s d dz mz) - (s - (nx : ℝ) * a) / a := by
  rw [fFactor_def, zero_sub, Real.cos_neg, div_self hcosβ, one_mul, Real.cos_zero, mul_one]

/-- Singularity limit formula for the 3D top-view trapezoid relative volume at `φ = 0`. -/
def volRelTrapezoid3DPhiZero (s d a b c dz β₁ β₂ : ℝ) (nx nz mz : ℤ) : ℝ :=
  let g₀ := gFactor s d a c dz 0 β₁ nx nz mz; let f₀ := fFactor s d a c dz 0 β₁ nx nz mz
  (1 / 6 : ℝ) * (a ^ 2 / (b * c)) * |tanAlpha s d dz mz *
    (posSwitch g₀ * g₀ ^ 2 * (g₀ + 3 * (s / a) - 3 * (nx : ℝ) - 3) -
      posSwitch f₀ * f₀ ^ 2 * (f₀ + 3 * (s / a) - 3 * (nx : ℝ))) *
    (Real.tan β₁ - Real.tan β₂)|

theorem volRelTrapezoid3DPhiZero_def (s d a b c dz β₁ β₂ : ℝ) (nx nz mz : ℤ) :
    volRelTrapezoid3DPhiZero s d a b c dz β₁ β₂ nx nz mz =
      let g₀ := gFactor s d a c dz 0 β₁ nx nz mz; let f₀ := fFactor s d a c dz 0 β₁ nx nz mz
      (1 / 6 : ℝ) * (a ^ 2 / (b * c)) * |tanAlpha s d dz mz *
        (posSwitch g₀ * g₀ ^ 2 * (g₀ + 3 * (s / a) - 3 * (nx : ℝ) - 3) -
          posSwitch f₀ * f₀ ^ 2 * (f₀ + 3 * (s / a) - 3 * (nx : ℝ))) *
        (Real.tan β₁ - Real.tan β₂)| := by rfl

private lemma hasDerivAt_rayTerm_zero {s a c_const β x_edge : ℝ} (hcosβ : Real.cos β ≠ 0) :
    let u : ℝ → ℝ := fun φ ↦
      c_const - (Real.cos β / Real.cos (φ - β)) * ((s * Real.cos φ - x_edge) / a)
    let u₀ := c_const - (s - x_edge) / a
    HasDerivAt (fun φ ↦ (Real.cos (φ - β) / Real.cos β) * (max (u φ) 0) ^ 3)
      (Real.tan β * (posSwitch u₀ * u₀ ^ 2 * (u₀ + 3 * ((s - x_edge) / a)))) 0 := by
  intro u u₀
  have hcos0 : Real.cos (0 - β) ≠ 0 := by simpa [zero_sub, Real.cos_neg] using hcosβ
  have hd_cos : HasDerivAt (fun φ : ℝ ↦ Real.cos (φ - β)) (Real.sin β) 0 := by
    have h := (Real.hasDerivAt_cos (0 - β)).comp 0 ((hasDerivAt_id (0 : ℝ)).sub_const β)
    simpa [Function.comp_def, zero_sub, Real.sin_neg] using h
  have hd_q1 := (hd_cos.div_const (Real.cos β)).congr_deriv (Real.tan_eq_sin_div_cos β).symm
  have hd_q2 : HasDerivAt (fun φ : ℝ ↦ Real.cos β / Real.cos (φ - β)) (-Real.tan β) 0 :=
    ((hasDerivAt_const (0 : ℝ) (Real.cos β)).div hd_cos hcos0).congr_deriv (by
      rw [zero_sub, Real.cos_neg, Real.tan_eq_sin_div_cos]; field_simp [hcosβ]; ring)
  have hu0 : u 0 = u₀ := by
    dsimp [u, u₀]; rw [zero_sub, Real.cos_neg, div_self hcosβ, one_mul, Real.cos_zero, mul_one]
  have hnum : HasDerivAt (fun φ : ℝ ↦ (s * Real.cos φ - x_edge) / a) 0 0 := by
    simpa using (((Real.hasDerivAt_cos 0).const_mul s).sub_const x_edge).div_const a
  have hdu : HasDerivAt u (Real.tan β * ((s - x_edge) / a)) 0 :=
    ((hasDerivAt_const (0 : ℝ) c_const).sub (hd_q2.mul hnum)).congr_deriv (by simp [Real.cos_zero])
  have hcube : HasDerivAt (fun φ ↦ (max (u φ) 0) ^ 3)
      (3 * (max u₀ 0) ^ 2 * (Real.tan β * ((s - x_edge) / a))) 0 := by
    have hc := (hasDerivAt_max_zero_cube (u 0)).comp 0 hdu; rw [hu0] at hc; exact hc
  refine (hd_q1.mul hcube).congr_deriv ?_
  rw [hu0, zero_sub, Real.cos_neg, div_self hcosβ, one_mul,
    ← posSwitch_mul_cube u₀, ← posSwitch_mul_sq u₀]; ring

/-- **Singularity limit theorem (`φ → 0`)**: as `φ → 0` through nonzero gantry angles `φ ≠ 0`,
`volRelTrapezoid3D` converges to `volRelTrapezoid3DPhiZero`, unconditionally across all sign
cases (including boundary zeros `g₀ = 0` or `f₀ = 0`, because `u ↦ (max u 0) ^ 3` is `C²`). -/
theorem tendsto_volRelTrapezoid3D_zero {s d a b c dz β₁ β₂ : ℝ} {nx nz mz : ℤ}
    (ha : a ≠ 0) (hcos₁ : Real.cos β₁ ≠ 0) (hcos₂ : Real.cos β₂ ≠ 0) :
    Tendsto (fun φ ↦ volRelTrapezoid3D s d a b c dz φ β₁ β₂ nx nz mz) (𝓝[≠] (0 : ℝ))
      (𝓝 (volRelTrapezoid3DPhiZero s d a b c dz β₁ β₂ nx nz mz)) := by
  set c_const := (c / a) * (((nz : ℝ) + 1) / tanAlpha s d dz mz)
  set g₀ := gFactor s d a c dz 0 β₁ nx nz mz; set f₀ := fFactor s d a c dz 0 β₁ nx nz mz
  let F : ℝ → ℝ := fun φ ↦
    (Real.cos (φ - β₁) / Real.cos β₁) * ((max (gFactor s d a c dz φ β₁ nx nz mz) 0) ^ 3 -
        (max (fFactor s d a c dz φ β₁ nx nz mz) 0) ^ 3) -
      (Real.cos (φ - β₂) / Real.cos β₂) * ((max (gFactor s d a c dz φ β₂ nx nz mz) 0) ^ 3 -
        (max (fFactor s d a c dz φ β₂ nx nz mz) 0) ^ 3)
  let L : ℝ := (posSwitch g₀ * g₀ ^ 2 * (g₀ + 3 * (s / a) - 3 * (nx : ℝ) - 3) -
      posSwitch f₀ * f₀ ^ 2 * (f₀ + 3 * (s / a) - 3 * (nx : ℝ))) * (Real.tan β₁ - Real.tan β₂)
  have hF0 : F 0 = 0 := by
    simp only [F, zero_sub, Real.cos_neg, div_self hcos₁, div_self hcos₂, one_mul,
      gFactor_zero_phi hcos₁, gFactor_zero_phi hcos₂, fFactor_zero_phi hcos₁,
      fFactor_zero_phi hcos₂, sub_self]
  have hdF : HasDerivAt F L 0 := by
    have h1 := (hasDerivAt_rayTerm_zero (s := s) (a := a) (c_const := c_const)
      (x_edge := ((nx : ℝ) + 1) * a) hcos₁).sub (hasDerivAt_rayTerm_zero (s := s) (a := a)
      (c_const := c_const) (x_edge := (nx : ℝ) * a) hcos₁)
    have h2 := (hasDerivAt_rayTerm_zero (s := s) (a := a) (c_const := c_const)
      (x_edge := ((nx : ℝ) + 1) * a) hcos₂).sub (hasDerivAt_rayTerm_zero (s := s) (a := a)
      (c_const := c_const) (x_edge := (nx : ℝ) * a) hcos₂)
    refine ((h1.sub h2).congr_of_eventuallyEq (Eventually.of_forall fun φ ↦ ?_)).congr_deriv ?_
    · simp only [Pi.sub_apply, F, c_const, gFactor_def, fFactor_def]; ring
    · rw [(gFactor_zero_phi hcos₁).symm, (fFactor_zero_phi hcos₁).symm,
        show (s - ((nx : ℝ) + 1) * a) / a = s / a - (nx : ℝ) - 1 by field_simp [ha]; ring,
        show (s - (nx : ℝ) * a) / a = s / a - (nx : ℝ) by field_simp [ha]]; dsimp [L]; ring
  have hslopeF : Tendsto (fun φ : ℝ ↦ φ⁻¹ * F φ) (𝓝[≠] 0) (𝓝 L) := by
    simpa [smul_eq_mul, zero_add, hF0, sub_zero] using hdF.tendsto_slope_zero
  have hslopeSin : Tendsto (fun φ : ℝ ↦ φ⁻¹ * Real.sin φ) (𝓝[≠] 0) (𝓝 1) := by
    simpa [smul_eq_mul, zero_add, Real.sin_zero, Real.cos_zero, sub_zero] using
      (Real.hasDerivAt_sin 0).tendsto_slope_zero
  have hdiv : Tendsto (fun φ : ℝ ↦ F φ / Real.sin φ) (𝓝[≠] 0) (𝓝 L) := by
    have hq := hslopeF.div hslopeSin one_ne_zero; rw [div_one] at hq
    refine hq.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with φ hφ
    exact mul_div_mul_left (F φ) (Real.sin φ) (inv_ne_zero hφ)
  have hmul :=
    ((hdiv.const_mul (tanAlpha s d dz mz)).abs).const_mul ((1 / 6 : ℝ) * (a ^ 2 / (b * c)))
  rw [show (1 / 6 : ℝ) * (a ^ 2 / (b * c)) * |tanAlpha s d dz mz * L| =
      volRelTrapezoid3DPhiZero s d a b c dz β₁ β₂ nx nz mz by
    rw [volRelTrapezoid3DPhiZero_def]; dsimp [L, g₀, f₀]; ring_nf] at hmul
  refine hmul.congr fun φ ↦ ?_
  rw [volRelTrapezoid3D_def, volRelTrapezoid3DCoeff_def]
  simp only [posSwitch_mul_cube]; dsimp [F]; ring_nf

/-- Concrete non-degenerate orthorhombic (`a = 2, b = 8, c = 5`, pairwise distinct) witness
jointly satisfying `volume_real_trapSubvoxelUpper_div` in a mixed-sign configuration
`(g₁ > 0, f₁ < 0, g₂ > 0, f₂ > 0)`, `voxel3D` containment, and residual slab equality
`volResTrapezoid3D` between rows `mz = 2` and `mz = 3`. -/
theorem orthorhombic_trapezoid3D_witness :
    ∃ (s d a b c dz φ β₁ β₂ : ℝ) (nx ny nz mz : ℤ),
      0 < a ∧ 0 < b ∧ 0 < c ∧ a ≠ b ∧ b ≠ c ∧ a ≠ c ∧
      trapSubvoxelUpper s d a c dz φ β₁ β₂ nx nz mz ⊆ voxel3D a b c nx ny nz ∧
      0 < gFactor s d a c dz φ β₁ nx nz mz ∧ fFactor s d a c dz φ β₁ nx nz mz < 0 ∧
      0 < gFactor s d a c dz φ β₂ nx nz mz ∧ 0 < fFactor s d a c dz φ β₂ nx nz mz ∧
      volume.real (trapSubvoxelUpper s d a c dz φ β₁ β₂ nx nz mz) / (a * b * c) =
        volRelTrapezoid3D s d a b c dz φ β₁ β₂ nx nz mz ∧
      volume.real (trapSubvoxelSlab s d a c dz φ β₁ β₂ nx nz mz) / (a * b * c) =
        volResTrapezoid3D s d a b c dz φ β₁ β₂ nx nz mz := by
  refine ⟨10, 5, 2, 8, 5, 3, Real.pi / 4, 0, Real.pi / 4, 0, 0, 0, 3, ?_⟩
  have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsq2_lt : Real.sqrt 2 < 3 / 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hsq2_gt : (7 / 5 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hray1 : ∀ x : ℝ, rayY 10 (Real.pi / 4) 0 x = x := fun x ↦ by
    rw [rayY_def, sub_zero, Real.sin_pi_div_four, Real.cos_pi_div_four, Real.tan_pi_div_four]; ring
  have hray2 : ∀ x : ℝ, rayY 10 (Real.pi / 4) (Real.pi / 4) x = 5 * Real.sqrt 2 := fun x ↦ by
    rw [rayY_def, sub_self, Real.tan_zero, Real.sin_pi_div_four]; ring
  have hray_le : ∀ x ∈ Icc ((0 : ℤ) * (2 : ℝ)) (((0 : ℤ) + 1) * (2 : ℝ)),
      rayY 10 (Real.pi / 4) 0 x ≤ rayY 10 (Real.pi / 4) (Real.pi / 4) x := fun x hx ↦ by
    simp only [Int.cast_zero, zero_mul, zero_add, one_mul, mem_Icc] at hx
    rw [hray1, hray2]; linarith
  have htan3 : tanAlpha 10 5 3 3 = 3 / 5 := by rw [tanAlpha_def]; norm_num
  have htan2 : tanAlpha 10 5 3 (3 - 1) = 2 / 5 := by rw [tanAlpha_def]; norm_num
  have hproj_pos : ∀ x ∈ Icc ((0 : ℤ) * (2 : ℝ)) (((0 : ℤ) + 1) * (2 : ℝ)),
      ∀ y ∈ Icc (rayY 10 (Real.pi / 4) 0 x) (rayY 10 (Real.pi / 4) (Real.pi / 4) x),
        0 ≤ 10 - x * Real.cos (Real.pi / 4) - y * Real.sin (Real.pi / 4) := fun x hx y hy ↦ by
    simp only [Int.cast_zero, zero_mul, zero_add, one_mul, mem_Icc] at hx
    rw [hray1, hray2, mem_Icc] at hy; rw [Real.cos_pi_div_four, Real.sin_pi_div_four]
    nlinarith [hx.2, hy.2]
  have hsub : trapSubvoxelUpper 10 5 2 5 3 (Real.pi / 4) 0 (Real.pi / 4) 0 0 3 ⊆
      voxel3D 2 8 5 0 0 0 := by
    rw [trapSubvoxelUpper_eq_inter_voxel3D (ny := 0) (b := 8)]
    · exact inter_subset_left
    · intro x hx; simp only [Int.cast_zero, zero_mul, zero_add, one_mul, mem_Icc] at hx ⊢
      rw [hray1]; exact hx.1
    · intro x _; simp only [Int.cast_zero, zero_add, one_mul]; rw [hray2]; linarith
    · intro x hx y hy; simp only [Int.cast_zero, zero_mul]
      rw [planeZ_def, htan3]; exact mul_nonneg (by norm_num) (hproj_pos x hx y hy)
  have hg1 : 0 < gFactor 10 5 2 5 3 (Real.pi / 4) 0 0 0 3 := by
    rw [gFactor_def, htan3, sub_zero, Real.cos_zero, Real.cos_pi_div_four]
    simp only [Int.cast_zero, zero_add, one_mul]
    rw [show (5 / 2 : ℝ) * (1 / (3 / 5)) -
        (1 / (Real.sqrt 2 / 2)) * ((10 * (Real.sqrt 2 / 2) - 2) / 2) = Real.sqrt 2 - 5 / 6 by
      field_simp [hsq2_pos.ne']; nlinarith]; linarith
  have hf1 : fFactor 10 5 2 5 3 (Real.pi / 4) 0 0 0 3 < 0 := by
    rw [fFactor_def, htan3, sub_zero, Real.cos_zero, Real.cos_pi_div_four]
    simp only [Int.cast_zero, zero_add, zero_mul, sub_zero]
    rw [show (5 / 2 : ℝ) * (1 / (3 / 5)) -
        (1 / (Real.sqrt 2 / 2)) * (10 * (Real.sqrt 2 / 2) / 2) = -(5 / 6 : ℝ) by
      field_simp [hsq2_pos.ne']; ring]; norm_num
  have hg2 : 0 < gFactor 10 5 2 5 3 (Real.pi / 4) (Real.pi / 4) 0 0 3 := by
    rw [gFactor_def, htan3, sub_self, Real.cos_zero, Real.cos_pi_div_four]
    simp only [Int.cast_zero, zero_add, one_mul, div_one]; nlinarith
  have hf2 : 0 < fFactor 10 5 2 5 3 (Real.pi / 4) (Real.pi / 4) 0 0 3 := by
    rw [fFactor_def, htan3, sub_self, Real.cos_zero, Real.cos_pi_div_four]
    simp only [Int.cast_zero, zero_add, zero_mul, sub_zero, div_one]; nlinarith
  have hsin_ne : Real.sin (Real.pi / 4) ≠ 0 := by rw [Real.sin_pi_div_four]; positivity
  have hcos1_ne : Real.cos 0 ≠ 0 := by simp
  have hcos2_ne : Real.cos (Real.pi / 4) ≠ 0 := by rw [Real.cos_pi_div_four]; positivity
  have hcosφ1_ne : Real.cos (Real.pi / 4 - 0) ≠ 0 := by
    rw [sub_zero, Real.cos_pi_div_four]; positivity
  have hcosφ2_ne : Real.cos (Real.pi / 4 - Real.pi / 4) ≠ 0 := by
    rw [sub_self, Real.cos_zero]; norm_num
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    hsub, hg1, hf1, hg2, hf2,
    volume_real_trapSubvoxelUpper_div (by norm_num) (by norm_num) (by norm_num)
      (by rw [htan3]; norm_num) hsin_ne hcos1_ne hcos2_ne hcosφ1_ne hcosφ2_ne hray_le,
    volume_real_trapSubvoxelSlab_div (by norm_num) (by norm_num) (by norm_num)
      (by rw [htan2]; norm_num) (by rw [htan3]; norm_num)
      hsin_ne hcos1_ne hcos2_ne hcosφ1_ne hcosφ2_ne hray_le fun x hx y hy ↦ by
        rw [planeZ_def, planeZ_def, htan2, htan3]; nlinarith [hproj_pos x hx y hy]⟩

end SingularityLimitAndWitness

end Papers.arxiv_2511_12235
