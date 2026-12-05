module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yingqi Liu, Tianlu Pan, Jingjun Tan, Renxin
   Zhong, Can Chen, "Integrated Take-off Management and Trajectory Optimization for Merging
   Control in Urban Air Mobility Corridors", arXiv:2508.15395v1, https://arxiv.org/abs/2508.15395v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_15395.AirspaceGeometry

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# 3D Attitude Reduction, Double-Integrator Control, and Trajectory Uplift (`arXiv:2508.15395v1`)

3D-to-2D eVTOL flight-dynamics reduction, double-integrator control transformation, and
inverse 3D Euler-angle and trajectory uplift for `arXiv:2508.15395v1`.
-/

public section

namespace Papers.arxiv_2508_15395

open Matrix
open scoped Matrix

/-! ### 1. Attitude matrix, 3D free-flight dynamics, and planar reduction -/

section AttitudeAndReduction

/-- Body-to-inertial attitude rotation matrix `R_{1,i}(α, β, γ) = R_z(γ) * R_y(β) * R_x(α)`. -/
@[expose] noncomputable def attitudeMatrix (α β γ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Dynamics.rotMatZ γ * Dynamics.rotMatY β * Dynamics.rotMatX α

/-- Definitional equation for `attitudeMatrix`. -/
theorem attitudeMatrix_def (α β γ : ℝ) :
    attitudeMatrix α β γ = Dynamics.rotMatZ γ * Dynamics.rotMatY β * Dynamics.rotMatX α := rfl

/-- Explicit `3 × 3` matrix entry expansion of `attitudeMatrix`. -/
theorem attitudeMatrix_eq_entries (α β γ : ℝ) :
    attitudeMatrix α β γ =
      ![![Real.cos β * Real.cos γ, Real.sin α * Real.sin β * Real.cos γ - Real.cos α * Real.sin γ,
          Real.cos α * Real.sin β * Real.cos γ + Real.sin α * Real.sin γ],
        ![Real.cos β * Real.sin γ, Real.sin α * Real.sin β * Real.sin γ + Real.cos α * Real.cos γ,
          Real.cos α * Real.sin β * Real.sin γ - Real.sin α * Real.cos γ],
        ![-Real.sin β, Real.sin α * Real.cos β, Real.cos β * Real.cos α]] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [attitudeMatrix, Matrix.mul_apply, Fin.sum_univ_three, Dynamics.rotMatZ_apply,
      Dynamics.rotMatY_apply, Dynamics.rotMatX_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons] <;> ring

/-- `attitudeMatrix α β γ` belongs to `SO(3)`. -/
theorem attitudeMatrix_mem_SO3 (α β γ : ℝ) :
    attitudeMatrix α β γ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  Submonoid.mul_mem _ (Submonoid.mul_mem _ (Dynamics.rotMatZ_mem_specialOrthogonalGroup γ)
    (Dynamics.rotMatY_mem_specialOrthogonalGroup β)) (Dynamics.rotMatX_mem_specialOrthogonalGroup α)

/-- Inertial unit thrust direction vector `R_{1,i}(α, β, γ) *ᵥ ![0, 0, 1]`. -/
@[expose] noncomputable def thrustDirection3D (α β γ : ℝ) : Fin 3 → ℝ :=
  attitudeMatrix α β γ *ᵥ ![0, 0, 1]

/-- Definitional equation for `thrustDirection3D`. -/
theorem thrustDirection3D_def (α β γ : ℝ) :
    thrustDirection3D α β γ = attitudeMatrix α β γ *ᵥ ![0, 0, 1] := rfl

/-- Explicit `3D` vector formula for `thrustDirection3D`. -/
theorem thrustDirection3D_eq (α β γ : ℝ) :
    thrustDirection3D α β γ =
      ![Real.cos α * Real.sin β * Real.cos γ + Real.sin α * Real.sin γ,
        Real.cos α * Real.sin β * Real.sin γ - Real.sin α * Real.cos γ,
        Real.cos β * Real.cos α] := by
  rw [thrustDirection3D, attitudeMatrix_eq_entries]
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- Componentwise evaluation of `thrustDirection3D`. -/
@[simp, grind =] theorem thrustDirection3D_apply (α β γ : ℝ) (i : Fin 3) :
    thrustDirection3D α β γ i = match i with
      | 0 => Real.cos α * Real.sin β * Real.cos γ + Real.sin α * Real.sin γ
      | 1 => Real.cos α * Real.sin β * Real.sin γ - Real.sin α * Real.cos γ
      | 2 => Real.cos β * Real.cos α := by rw [thrustDirection3D_eq]; fin_cases i <;> rfl

/-- `thrustDirection3D` has unit Euclidean norm. -/
theorem thrustDirection3D_sq_sum (α β γ : ℝ) :
    ∑ j : Fin 3, (thrustDirection3D α β γ j) ^ 2 = 1 := by
  rw [Fin.sum_univ_three]; simp only [thrustDirection3D_apply]
  linear_combination (Real.cos α ^ 2 * Real.sin β ^ 2 + Real.sin α ^ 2) *
    Real.cos_sq_add_sin_sq γ + Real.cos α ^ 2 * Real.cos_sq_add_sin_sq β + Real.cos_sq_add_sin_sq α

/-- Rotated unit thrust direction `a = R_2(φ) * R_1(α, β, γ) e_3` in the `X' Y' Z'` frame. -/
@[expose] noncomputable def rotatedThrustDir (φ α β γ : ℝ) : Fin 3 → ℝ :=
  planeRotationMatrix φ *ᵥ thrustDirection3D α β γ

/-- Definitional equation for `rotatedThrustDir`. -/
theorem rotatedThrustDir_def (φ α β γ : ℝ) :
    rotatedThrustDir φ α β γ = planeRotationMatrix φ *ᵥ thrustDirection3D α β γ := rfl

/-- Explicit `3D` vector formula for `rotatedThrustDir`. -/
theorem rotatedThrustDir_eq (φ α β γ : ℝ) :
    rotatedThrustDir φ α β γ =
      ![Real.cos α * Real.sin β * Real.cos γ + Real.sin α * Real.sin γ,
        Real.cos φ * (Real.cos α * Real.sin β * Real.sin γ - Real.sin α * Real.cos γ) -
          Real.sin φ * (Real.cos β * Real.cos α),
        Real.sin φ * (Real.cos α * Real.sin β * Real.sin γ - Real.sin α * Real.cos γ) +
          Real.cos φ * (Real.cos β * Real.cos α)] := by
  rw [rotatedThrustDir_def, planeRotationMatrix_def]
  ext i; fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  ring

/-- Componentwise evaluation of `rotatedThrustDir`. -/
@[simp, grind =] theorem rotatedThrustDir_apply (φ α β γ : ℝ) (i : Fin 3) :
    rotatedThrustDir φ α β γ i = match i with
      | 0 => Real.cos α * Real.sin β * Real.cos γ + Real.sin α * Real.sin γ
      | 1 => Real.cos φ * (Real.cos α * Real.sin β * Real.sin γ - Real.sin α * Real.cos γ) -
          Real.sin φ * (Real.cos β * Real.cos α)
      | 2 => Real.sin φ * (Real.cos α * Real.sin β * Real.sin γ - Real.sin α * Real.cos γ) +
          Real.cos φ * (Real.cos β * Real.cos α) := by rw [rotatedThrustDir_eq]; fin_cases i <;> rfl

/-- `rotatedThrustDir` has unit Euclidean norm. -/
theorem rotatedThrustDir_sq_sum (φ α β γ : ℝ) :
    ∑ j : Fin 3, (rotatedThrustDir φ α β γ j) ^ 2 = 1 := by
  rw [Fin.sum_univ_three]; simp only [rotatedThrustDir_apply]
  have hsq : (thrustDirection3D α β γ 0) ^ 2 + (thrustDirection3D α β γ 1) ^ 2 +
      (thrustDirection3D α β γ 2) ^ 2 = 1 := by
    simpa [Fin.sum_univ_three] using thrustDirection3D_sq_sum α β γ
  simp only [thrustDirection3D_apply] at hsq
  linear_combination ((Real.cos α * Real.sin β * Real.sin γ - Real.sin α * Real.cos γ) ^ 2 +
    (Real.cos β * Real.cos α) ^ 2) * Real.cos_sq_add_sin_sq φ + hsq

/-- Full 3D free-flight eVTOL equations of motion on a time set `s`. -/
def IsFreeFlightMotion (s : Set ℝ) (pos vel : ℝ → Fin 3 → ℝ)
    (F α β γ : ℝ → ℝ) (m g : ℝ) : Prop :=
  ∀ t ∈ s, HasDerivAt pos (vel t) t ∧
    HasDerivAt vel ((F t / m) • thrustDirection3D (α t) (β t) (γ t) - g • ![0, 0, 1]) t

/-- Definitional equivalence for `IsFreeFlightMotion`. -/
theorem isFreeFlightMotion_def (s : Set ℝ) (pos vel : ℝ → Fin 3 → ℝ)
    (F α β γ : ℝ → ℝ) (m g : ℝ) : IsFreeFlightMotion s pos vel F α β γ m g ↔
      ∀ t ∈ s, HasDerivAt pos (vel t) t ∧
        HasDerivAt vel ((F t / m) • thrustDirection3D (α t) (β t) (γ t) - g • ![0, 0, 1]) t :=
  Iff.rfl

/-- Characterization of `IsFreeFlightMotion`. -/
theorem isFreeFlightMotion_iff (s : Set ℝ) (pos vel : ℝ → Fin 3 → ℝ)
    (F α β γ : ℝ → ℝ) (m g : ℝ) : IsFreeFlightMotion s pos vel F α β γ m g ↔
      ∀ t ∈ s, HasDerivAt pos (vel t) t ∧
        HasDerivAt vel ((F t / m) • thrustDirection3D (α t) (β t) (γ t) - g • ![0, 0, 1]) t :=
  Iff.rfl

/-- Reduced 2D planar climb-plane equations of motion with thrust `F` and pitch angle `θ`. -/
def IsReducedPlanarMotion (s : Set ℝ) (x z vx vz F θ : ℝ → ℝ) (m g φ : ℝ) : Prop :=
  ∀ t ∈ s, HasDerivAt x (vx t) t ∧ HasDerivAt z (vz t) t ∧
    HasDerivAt vx ((F t / m) * Real.sqrt (1 - (m * g * Real.sin φ / F t) ^ 2) * Real.sin (θ t)) t ∧
    HasDerivAt vz ((F t / m) * Real.sqrt (1 - (m * g * Real.sin φ / F t) ^ 2) * Real.cos (θ t) -
      g * Real.cos φ) t

/-- Definitional equivalence for `IsReducedPlanarMotion`. -/
theorem isReducedPlanarMotion_def (s : Set ℝ) (x z vx vz F θ : ℝ → ℝ) (m g φ : ℝ) :
    IsReducedPlanarMotion s x z vx vz F θ m g φ ↔
      ∀ t ∈ s, HasDerivAt x (vx t) t ∧ HasDerivAt z (vz t) t ∧
        HasDerivAt vx ((F t / m) * Real.sqrt (1 -
          (m * g * Real.sin φ / F t) ^ 2) * Real.sin (θ t)) t ∧
        HasDerivAt vz ((F t / m) * Real.sqrt (1 - (m * g * Real.sin φ / F t) ^ 2) * Real.cos (θ t) -
          g * Real.cos φ) t := Iff.rfl

/-- Characterization of `IsReducedPlanarMotion`. -/
theorem isReducedPlanarMotion_iff (s : Set ℝ) (x z vx vz F θ : ℝ → ℝ) (m g φ : ℝ) :
    IsReducedPlanarMotion s x z vx vz F θ m g φ ↔
      ∀ t ∈ s, HasDerivAt x (vx t) t ∧ HasDerivAt z (vz t) t ∧
        HasDerivAt vx ((F t / m) * Real.sqrt (1 -
          (m * g * Real.sin φ / F t) ^ 2) * Real.sin (θ t)) t ∧
        HasDerivAt vz ((F t / m) * Real.sqrt (1 - (m * g * Real.sin φ / F t) ^ 2) * Real.cos (θ t) -
          g * Real.cos φ) t := Iff.rfl

private lemma hasDerivAt_const_mulVec {M : Matrix (Fin 3) (Fin 3) ℝ} {f : ℝ → Fin 3 → ℝ}
    {f' : Fin 3 → ℝ} {t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s ↦ M *ᵥ f s) (M *ᵥ f') t := by
  rw [hasDerivAt_pi] at hf ⊢; intro i; simp only [Matrix.mulVec, dotProduct]
  exact HasDerivAt.fun_sum fun j _ ↦ (hf j).const_mul (M i j)

private lemma hasDerivAt_toPlanarFrame {pos : ℝ → Fin 3 → ℝ} {vel : Fin 3 → ℝ}
    {L_d φ t : ℝ} (hp : HasDerivAt pos vel t) :
    HasDerivAt (fun u ↦ toPlanarFrame L_d φ (pos u)) (planeRotationMatrix φ *ᵥ vel) t := by
  simpa only [toPlanarFrame_def, translateToTransition_def, sub_zero] using
    hasDerivAt_const_mulVec (M := planeRotationMatrix φ)
      (hp.fun_sub (hasDerivAt_const t (![0, 0, L_d] : Fin 3 → ℝ)))

private lemma exists_angle_unit_circle {a b : ℝ} (hab : a ^ 2 + b ^ 2 = 1) :
    ∃ θ : ℝ, -Real.pi ≤ θ ∧ θ ≤ Real.pi ∧ Real.sin θ = a ∧ Real.cos θ = b := by
  let z : ℂ := ⟨b, a⟩
  have hnorm : ‖z‖ = 1 := by rw [Complex.norm_def, Complex.normSq_mk, Real.sqrt_eq_one]; nlinarith
  have hz0 : z ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hnorm; exact zero_ne_one hnorm
  have hmem := Complex.arg_mem_Ioc z
  exact ⟨z.arg, hmem.1.le, hmem.2, by simpa [z, hnorm] using Complex.sin_arg z,
    by simpa [z, hnorm] using Complex.cos_arg hz0⟩

private lemma thrust_lower_bound_of_lateral {m g φ Ft a1 : ℝ}
    (hm : 0 < m) (hFt : 0 ≤ Ft) (ha1 : a1 ^ 2 ≤ 1)
    (hlat : (Ft / m) * a1 = -g * Real.sin φ) : m * |g * Real.sin φ| ≤ Ft := by
  have hmg : Ft * a1 = -(m * (g * Real.sin φ)) := by field_simp [hm.ne'] at hlat; linarith
  have habs : |m * (g * Real.sin φ)| ≤ |Ft| := sq_le_sq.mp (by
    calc (m * (g * Real.sin φ)) ^ 2 = (-(m * (g * Real.sin φ))) ^ 2 := by ring
      _ = Ft ^ 2 * a1 ^ 2 := by rw [← hmg]; ring
      _ ≤ Ft ^ 2 * 1 := mul_le_mul_of_nonneg_left ha1 (sq_nonneg Ft)
      _ = Ft ^ 2 := mul_one _)
  rwa [abs_mul, abs_of_pos hm, abs_of_nonneg hFt] at habs

private lemma exists_pitch_of_lateral_eq {m g φ Ft a0 a1 a2 : ℝ}
    (hm : 0 < m) (hunit3 : a0 ^ 2 + a1 ^ 2 + a2 ^ 2 = 1)
    (hlat : (Ft / m) * a1 = -g * Real.sin φ) :
    ∃ θt : ℝ, (-Real.pi ≤ θt ∧ θt ≤ Real.pi) ∧
      (Ft ≠ 0 → a0 = Real.sqrt (1 - (m * g * Real.sin φ / Ft) ^ 2) * Real.sin θt ∧
        a2 = Real.sqrt (1 - (m * g * Real.sin φ / Ft) ^ 2) * Real.cos θt) ∧
      ((Ft / m) * a0 = (Ft / m) * Real.sqrt (1 - (m * g * Real.sin φ / Ft) ^ 2) * Real.sin θt ∧
       (Ft / m) * a2 =
         (Ft / m) * Real.sqrt (1 - (m * g * Real.sin φ / Ft) ^ 2) * Real.cos θt) := by
  by_cases hFt0 : Ft = 0
  · exact ⟨0, ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩,
      fun h ↦ absurd hFt0 h, by simp [hFt0]⟩
  · have ha1 : a1 = -(m * g * Real.sin φ / Ft) := by
      field_simp [hm.ne', hFt0] at hlat ⊢; linarith
    have hsum : a0 ^ 2 + a2 ^ 2 = 1 - (m * g * Real.sin φ / Ft) ^ 2 := by
      rw [ha1] at hunit3; linarith
    set r := Real.sqrt (1 - (m * g * Real.sin φ / Ft) ^ 2)
    have hr_sq : r ^ 2 = 1 - (m * g * Real.sin φ / Ft) ^ 2 :=
      Real.sq_sqrt (by nlinarith [sq_nonneg a0, sq_nonneg a2])
    by_cases hr0 : r = 0
    · have ha0 : a0 = 0 :=
        sq_eq_zero_iff.mp (by nlinarith [sq_nonneg a0, sq_nonneg a2, hr_sq, hr0])
      have ha2 : a2 = 0 :=
        sq_eq_zero_iff.mp (by nlinarith [sq_nonneg a0, sq_nonneg a2, hr_sq, hr0])
      exact ⟨0, ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩,
        fun _ ↦ by simp [hr0, ha0, ha2], by simp [hr0, ha0, ha2]⟩
    · have hunit : (a0 / r) ^ 2 + (a2 / r) ^ 2 = 1 := by field_simp [hr0]; linarith
      obtain ⟨θt, hθ_lo, hθ_hi, hsin, hcos⟩ := exists_angle_unit_circle hunit
      have ha0 : a0 = r * Real.sin θt := by rw [hsin, mul_div_cancel₀ _ hr0]
      have ha2 : a2 = r * Real.cos θt := by rw [hcos, mul_div_cancel₀ _ hr0]
      exact ⟨θt, ⟨hθ_lo, hθ_hi⟩, fun _ ↦ ⟨ha0, ha2⟩, by rw [ha0, ha2]; exact ⟨by ring, by ring⟩⟩

/-- **3D-to-2D Flight Dynamics Reduction** along a 3D free-flight trajectory with
`(planeRotationMatrix φ *ᵥ vel t) 1 = 0` on a `UniqueDiffOn ℝ s` domain. -/
theorem isReducedPlanarMotion_of_isFreeFlightMotion
    {s : Set ℝ} (hs : UniqueDiffOn ℝ s)
    {pos vel : ℝ → Fin 3 → ℝ} {F α β γ : ℝ → ℝ} {L_d m g φ : ℝ}
    (hm : 0 < m) (hF : ∀ t ∈ s, 0 ≤ F t)
    (hconf : ∀ t ∈ s, (planeRotationMatrix φ *ᵥ vel t) 1 = 0)
    (hff : IsFreeFlightMotion s pos vel F α β γ m g) :
    (∀ t ∈ s, (F t / m) * rotatedThrustDir φ (α t) (β t) (γ t) 1 = -g * Real.sin φ) ∧
      (∀ t ∈ s, m * |g * Real.sin φ| ≤ F t) ∧
      ∃ θ : ℝ → ℝ, (∀ t ∈ s, -Real.pi ≤ θ t ∧ θ t ≤ Real.pi) ∧
        (∀ t ∈ s, F t ≠ 0 →
          rotatedThrustDir φ (α t) (β t) (γ t) 0 =
            Real.sqrt (1 - (m * g * Real.sin φ / F t) ^ 2) * Real.sin (θ t) ∧
          rotatedThrustDir φ (α t) (β t) (γ t) 2 =
            Real.sqrt (1 - (m * g * Real.sin φ / F t) ^ 2) * Real.cos (θ t)) ∧
        IsReducedPlanarMotion s (fun t ↦ toPlanarFrame L_d φ (pos t) 0)
          (fun t ↦ toPlanarFrame L_d φ (pos t) 2) (fun t ↦ (planeRotationMatrix φ *ᵥ vel t) 0)
          (fun t ↦ (planeRotationMatrix φ *ᵥ vel t) 2) F θ m g φ := by
  classical
  have hderiv_vel : ∀ t ∈ s, HasDerivAt (fun u ↦ planeRotationMatrix φ *ᵥ vel u)
      ((F t / m) • rotatedThrustDir φ (α t) (β t) (γ t) -
        g • (planeRotationMatrix φ *ᵥ ![0, 0, 1])) t := fun t ht ↦ by
    simpa only [Matrix.mulVec_sub, Matrix.mulVec_smul, rotatedThrustDir_def] using
      hasDerivAt_const_mulVec (M := planeRotationMatrix φ) (hff t ht).2
  have hA32 : ∀ t ∈ s, (F t / m) * rotatedThrustDir φ (α t) (β t) (γ t) 1 = -g * Real.sin φ := by
    intro t ht; have hv1 := (hasDerivAt_pi.mp (hderiv_vel t ht)) 1
    have hzero : HasDerivWithinAt (fun u ↦ (planeRotationMatrix φ *ᵥ vel u) 1) 0 s t :=
      (hasDerivWithinAt_const t s (0 : ℝ)).congr (fun u hu ↦ hconf u hu) (hconf t ht)
    have heq := (hs t ht).eq_deriv _ hv1.hasDerivWithinAt hzero
    have he2 : (planeRotationMatrix φ *ᵥ ![0, 0, 1]) 1 = -Real.sin φ := by
      rw [planeRotationMatrix_def]
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, he2] at heq; linarith
  have hF_lb : ∀ t ∈ s, m * |g * Real.sin φ| ≤ F t := fun t ht ↦ by
    have hsq := rotatedThrustDir_sq_sum φ (α t) (β t) (γ t); rw [Fin.sum_univ_three] at hsq
    refine thrust_lower_bound_of_lateral hm (hF t ht) ?_ (hA32 t ht)
    nlinarith [sq_nonneg (rotatedThrustDir φ (α t) (β t) (γ t) 0),
      sq_nonneg (rotatedThrustDir φ (α t) (β t) (γ t) 2)]
  have hpoint : ∀ t : ℝ, ∃ θt : ℝ, (-Real.pi ≤ θt ∧ θt ≤ Real.pi) ∧
      (t ∈ s → F t ≠ 0 →
        rotatedThrustDir φ (α t) (β t) (γ t) 0 =
          Real.sqrt (1 - (m * g * Real.sin φ / F t) ^ 2) * Real.sin θt ∧
        rotatedThrustDir φ (α t) (β t) (γ t) 2 =
          Real.sqrt (1 - (m * g * Real.sin φ / F t) ^ 2) * Real.cos θt) ∧
      (t ∈ s →
        (F t / m) * rotatedThrustDir φ (α t) (β t) (γ t) 0 =
          (F t / m) * Real.sqrt (1 - (m * g * Real.sin φ / F t) ^ 2) * Real.sin θt ∧
        (F t / m) * rotatedThrustDir φ (α t) (β t) (γ t) 2 =
          (F t / m) * Real.sqrt (1 - (m * g * Real.sin φ / F t) ^ 2) * Real.cos θt) := fun t ↦ by
    by_cases hts : t ∈ s
    · have hsq := rotatedThrustDir_sq_sum φ (α t) (β t) (γ t); rw [Fin.sum_univ_three] at hsq
      obtain ⟨θt, hb, hd, ha⟩ := exists_pitch_of_lateral_eq hm hsq (hA32 t hts)
      exact ⟨θt, hb, fun _ ↦ hd, fun _ ↦ ha⟩
    · exact ⟨0, ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩,
        fun h ↦ absurd h hts, fun h ↦ absurd h hts⟩
  choose θ hθ_mem hθ_dir hθ_acc using hpoint
  refine ⟨hA32, hF_lb, θ, fun t _ ↦ hθ_mem t, fun t ht hne ↦ hθ_dir t ht hne, fun t ht ↦ ?_⟩
  have hp := hasDerivAt_pi.mp (hasDerivAt_toPlanarFrame (L_d := L_d) (φ := φ) (hff t ht).1)
  have hv := hasDerivAt_pi.mp (hderiv_vel t ht)
  have he2_0 : (planeRotationMatrix φ *ᵥ ![0, 0, 1]) 0 = 0 := by
    rw [planeRotationMatrix_def]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have he2_2 : (planeRotationMatrix φ *ᵥ ![0, 0, 1]) 2 = Real.cos φ := by
    rw [planeRotationMatrix_def]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hv0 := hv 0; have hv2 := hv 2
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, he2_0, he2_2, mul_zero, sub_zero] at hv0 hv2
  rw [(hθ_acc t ht).1] at hv0; rw [(hθ_acc t ht).2] at hv2
  exact ⟨hp 0, hp 2, hv0, hv2⟩

/-- **Planar Confinement Implies Velocity Confinement and Reduction** on `UniqueDiffOn ℝ s`. -/
theorem isReducedPlanarMotion_of_isFreeFlightMotion_planar
    {s : Set ℝ} (hs : UniqueDiffOn ℝ s)
    {pos vel : ℝ → Fin 3 → ℝ} {F α β γ : ℝ → ℝ} {L_d m g φ : ℝ}
    (hm : 0 < m) (hF : ∀ t ∈ s, 0 ≤ F t)
    (hplane : ∀ t ∈ s, toPlanarFrame L_d φ (pos t) 1 = 0)
    (hff : IsFreeFlightMotion s pos vel F α β γ m g) :
    (∀ t ∈ s, (planeRotationMatrix φ *ᵥ vel t) 1 = 0) ∧
      (∀ t ∈ s, (F t / m) * rotatedThrustDir φ (α t) (β t) (γ t) 1 = -g * Real.sin φ) ∧
      (∀ t ∈ s, m * |g * Real.sin φ| ≤ F t) ∧
      ∃ θ : ℝ → ℝ, (∀ t ∈ s, -Real.pi ≤ θ t ∧ θ t ≤ Real.pi) ∧
        (∀ t ∈ s, F t ≠ 0 →
          rotatedThrustDir φ (α t) (β t) (γ t) 0 =
            Real.sqrt (1 - (m * g * Real.sin φ / F t) ^ 2) * Real.sin (θ t) ∧
          rotatedThrustDir φ (α t) (β t) (γ t) 2 =
            Real.sqrt (1 - (m * g * Real.sin φ / F t) ^ 2) * Real.cos (θ t)) ∧
        IsReducedPlanarMotion s (fun t ↦ toPlanarFrame L_d φ (pos t) 0)
          (fun t ↦ toPlanarFrame L_d φ (pos t) 2) (fun t ↦ (planeRotationMatrix φ *ᵥ vel t) 0)
          (fun t ↦ (planeRotationMatrix φ *ᵥ vel t) 2) F θ m g φ := by
  have hconf : ∀ t ∈ s, (planeRotationMatrix φ *ᵥ vel t) 1 = 0 := fun t ht ↦ by
    have hp1 := (hasDerivAt_pi.mp (hasDerivAt_toPlanarFrame (L_d := L_d) (φ := φ) (hff t ht).1)) 1
    have hzero : HasDerivWithinAt (fun u ↦ toPlanarFrame L_d φ (pos u) 1) 0 s t :=
      (hasDerivWithinAt_const t s (0 : ℝ)).congr (fun u hu ↦ hplane u hu) (hplane t ht)
    exact (hs t ht).eq_deriv _ hp1.hasDerivWithinAt hzero
  exact ⟨hconf, isReducedPlanarMotion_of_isFreeFlightMotion hs hm hF hconf hff⟩

/-- **3D-to-2D Flight Dynamics Reduction** specialized to a compact interval `[t₀, t₁]` with
`t₀ < t₁`. -/
theorem isReducedPlanarMotion_of_isFreeFlightMotion_Icc
    {t₀ t₁ : ℝ} (ht : t₀ < t₁)
    {pos vel : ℝ → Fin 3 → ℝ} {F α β γ : ℝ → ℝ} {L_d m g φ : ℝ}
    (hm : 0 < m) (hF : ∀ t ∈ Set.Icc t₀ t₁, 0 ≤ F t)
    (hconf : ∀ t ∈ Set.Icc t₀ t₁, (planeRotationMatrix φ *ᵥ vel t) 1 = 0)
    (hff : IsFreeFlightMotion (Set.Icc t₀ t₁) pos vel F α β γ m g) :
    (∀ t ∈ Set.Icc t₀ t₁,
        (F t / m) * rotatedThrustDir φ (α t) (β t) (γ t) 1 = -g * Real.sin φ) ∧
      (∀ t ∈ Set.Icc t₀ t₁, m * |g * Real.sin φ| ≤ F t) ∧
      ∃ θ : ℝ → ℝ, (∀ t ∈ Set.Icc t₀ t₁, -Real.pi ≤ θ t ∧ θ t ≤ Real.pi) ∧
        IsReducedPlanarMotion (Set.Icc t₀ t₁) (fun t ↦ toPlanarFrame L_d φ (pos t) 0)
          (fun t ↦ toPlanarFrame L_d φ (pos t) 2) (fun t ↦ (planeRotationMatrix φ *ᵥ vel t) 0)
          (fun t ↦ (planeRotationMatrix φ *ᵥ vel t) 2) F θ m g φ := by
  obtain ⟨hA32, hF_lb, θ, hθ_b, _, hred⟩ :=
    isReducedPlanarMotion_of_isFreeFlightMotion (uniqueDiffOn_Icc ht) hm hF hconf hff
  exact ⟨hA32, hF_lb, θ, hθ_b, hred⟩

/-- Pitch tangent identity `tan θ = a'_x / a'_z` when `a'_z ≠ 0`. -/
theorem tan_pitch_eq_rotatedThrustDir_div {φ α β γ r θ : ℝ}
    (ha0 : rotatedThrustDir φ α β γ 0 = r * Real.sin θ)
    (ha2 : rotatedThrustDir φ α β γ 2 = r * Real.cos θ)
    (ha2_ne : rotatedThrustDir φ α β γ 2 ≠ 0) :
    Real.tan θ = rotatedThrustDir φ α β γ 0 / rotatedThrustDir φ α β γ 2 := by
  have hr : r ≠ 0 := fun hr0 ↦ ha2_ne (by rw [ha2, hr0, zero_mul])
  rw [Real.tan_eq_sin_div_cos, ha0, ha2, mul_div_mul_left _ _ hr]

end AttitudeAndReduction

/-! ### 2. Double-integrator control transformation and inverse 3D uplift -/

section ControlUplift

/-- Change of control variables mapping `(F, θ)` to the planar acceleration pair `(u_x', u_z')`. -/
@[expose] noncomputable def toDoubleIntegratorU (m g φ F θ : ℝ) : ℝ × ℝ :=
  let r := (F / m) * Real.sqrt (1 - (m * g * Real.sin φ / F) ^ 2)
  (r * Real.sin θ, r * Real.cos θ)

/-- Definitional equation for `toDoubleIntegratorU`. -/
theorem toDoubleIntegratorU_def (m g φ F θ : ℝ) :
    toDoubleIntegratorU m g φ F θ =
      ((F / m) * Real.sqrt (1 - (m * g * Real.sin φ / F) ^ 2) * Real.sin θ,
       (F / m) * Real.sqrt (1 - (m * g * Real.sin φ / F) ^ 2) * Real.cos θ) := rfl

/-- First coordinate of `toDoubleIntegratorU`. -/
@[simp, grind =] theorem toDoubleIntegratorU_fst (m g φ F θ : ℝ) :
    (toDoubleIntegratorU m g φ F θ).1 =
      (F / m) * Real.sqrt (1 - (m * g * Real.sin φ / F) ^ 2) * Real.sin θ := rfl

/-- Second coordinate of `toDoubleIntegratorU`. -/
@[simp, grind =] theorem toDoubleIntegratorU_snd (m g φ F θ : ℝ) :
    (toDoubleIntegratorU m g φ F θ).2 =
      (F / m) * Real.sqrt (1 - (m * g * Real.sin φ / F) ^ 2) * Real.cos θ := rfl

/-- Planar double-integrator equations of motion on a time set `s`. -/
def IsDoubleIntegratorMotion (s : Set ℝ) (x z vx vz ux uz : ℝ → ℝ) (g φ : ℝ) : Prop :=
  ∀ t ∈ s, HasDerivAt x (vx t) t ∧ HasDerivAt z (vz t) t ∧
    HasDerivAt vx (ux t) t ∧ HasDerivAt vz (uz t - g * Real.cos φ) t

/-- Definitional equivalence for `IsDoubleIntegratorMotion`. -/
theorem isDoubleIntegratorMotion_def (s : Set ℝ) (x z vx vz ux uz : ℝ → ℝ) (g φ : ℝ) :
    IsDoubleIntegratorMotion s x z vx vz ux uz g φ ↔
      ∀ t ∈ s, HasDerivAt x (vx t) t ∧ HasDerivAt z (vz t) t ∧
        HasDerivAt vx (ux t) t ∧ HasDerivAt vz (uz t - g * Real.cos φ) t := Iff.rfl

/-- Characterization of `IsDoubleIntegratorMotion`. -/
theorem isDoubleIntegratorMotion_iff (s : Set ℝ) (x z vx vz ux uz : ℝ → ℝ) (g φ : ℝ) :
    IsDoubleIntegratorMotion s x z vx vz ux uz g φ ↔
      ∀ t ∈ s, HasDerivAt x (vx t) t ∧ HasDerivAt z (vz t) t ∧
        HasDerivAt vx (ux t) t ∧ HasDerivAt vz (uz t - g * Real.cos φ) t := Iff.rfl

/-- A reduced planar trajectory satisfies the planar double-integrator ODE under
`toDoubleIntegratorU`. -/
theorem isDoubleIntegratorMotion_of_isReducedPlanarMotion
    {s : Set ℝ} {x z vx vz F θ : ℝ → ℝ} {m g φ : ℝ}
    (hred : IsReducedPlanarMotion s x z vx vz F θ m g φ) :
    IsDoubleIntegratorMotion s x z vx vz
      (fun t ↦ (toDoubleIntegratorU m g φ (F t) (θ t)).1)
      (fun t ↦ (toDoubleIntegratorU m g φ (F t) (θ t)).2) g φ := fun t ht ↦ hred t ht

/-- Inverse thrust reconstruction formula `F = sqrt((m u_x')^2 + (m u_z')^2 + (m g sin φ)^2)`. -/
@[expose] noncomputable def upliftThrust (m g φ ux uz : ℝ) : ℝ :=
  Real.sqrt ((m * ux) ^ 2 + (m * uz) ^ 2 + (m * g * Real.sin φ) ^ 2)

/-- Definitional equation for `upliftThrust`. -/
theorem upliftThrust_def (m g φ ux uz : ℝ) :
    upliftThrust m g φ ux uz =
      Real.sqrt ((m * ux) ^ 2 + (m * uz) ^ 2 + (m * g * Real.sin φ) ^ 2) := rfl

/-- Nonnegativity of `upliftThrust`. -/
theorem upliftThrust_nonneg (m g φ ux uz : ℝ) : 0 ≤ upliftThrust m g φ ux uz := Real.sqrt_nonneg _

/-- Squared formula for `upliftThrust`. -/
theorem upliftThrust_sq (m g φ ux uz : ℝ) :
    upliftThrust m g φ ux uz ^ 2 = (m * ux) ^ 2 + (m * uz) ^ 2 + (m * g * Real.sin φ) ^ 2 :=
  Real.sq_sqrt (by positivity)

/-- **Forward control disk mapping** under `m * |g * sin φ| ≤ F ≤ F_max`. -/
theorem toDoubleIntegratorU_mem_disk {m g φ F θ F_max : ℝ}
    (hm : 0 < m) (hF_lo : m * |g * Real.sin φ| ≤ F) (hF_hi : F ≤ F_max) :
    let u := toDoubleIntegratorU m g φ F θ
    (m * u.1) ^ 2 + (m * u.2) ^ 2 ≤ F_max ^ 2 - (m * g * Real.sin φ) ^ 2 ∧
      upliftThrust m g φ u.1 u.2 = F := by
  intro u; have hF_nonneg : 0 ≤ F := le_trans (mul_nonneg hm.le (abs_nonneg _)) hF_lo
  have hsum_sq : (m * u.1) ^ 2 + (m * u.2) ^ 2 + (m * g * Real.sin φ) ^ 2 = F ^ 2 := by
    by_cases hF0 : F = 0
    · have habs0 : |g * Real.sin φ| = 0 := by
        rw [hF0] at hF_lo; nlinarith [abs_nonneg (g * Real.sin φ)]
      have hmgs : m * g * Real.sin φ = 0 := by rw [mul_assoc, abs_eq_zero.mp habs0, mul_zero]
      simp [u, toDoubleIntegratorU, hF0, hmgs]
    · have hF_pos : 0 < F := lt_of_le_of_ne hF_nonneg (Ne.symm hF0)
      have hratio : (m * g * Real.sin φ / F) ^ 2 ≤ 1 := by
        rw [div_pow, div_le_one (sq_pos_of_pos hF_pos)]
        have h1 : |m * (g * Real.sin φ)| ≤ F := by rwa [abs_mul, abs_of_pos hm]
        simpa [mul_assoc] using show (m * (g * Real.sin φ)) ^ 2 ≤ F ^ 2 by
          nlinarith [sq_abs (m * (g * Real.sin φ)), abs_nonneg (m * (g * Real.sin φ)), hF_nonneg]
      set s := Real.sqrt (1 - (m * g * Real.sin φ / F) ^ 2)
      have hsq : s ^ 2 = 1 - (m * g * Real.sin φ / F) ^ 2 := Real.sq_sqrt (sub_nonneg.mpr hratio)
      have hu1 : m * u.1 = F * s * Real.sin θ := by
        simp only [u, toDoubleIntegratorU_fst]
        change m * ((F / m) * s * Real.sin θ) = _; field_simp [hm.ne']
      have hu2 : m * u.2 = F * s * Real.cos θ := by
        simp only [u, toDoubleIntegratorU_snd]
        change m * ((F / m) * s * Real.cos θ) = _; field_simp [hm.ne']
      have hsincos : (m * u.1) ^ 2 + (m * u.2) ^ 2 = F ^ 2 * s ^ 2 := by
        rw [hu1, hu2]; linear_combination F ^ 2 * s ^ 2 * Real.sin_sq_add_cos_sq θ
      rw [hsincos, hsq]; field_simp [hF0]; ring
  have hF_sq : F ^ 2 ≤ F_max ^ 2 := by nlinarith [hF_nonneg, hF_hi]
  exact ⟨by linarith, by rw [upliftThrust, hsum_sq, Real.sqrt_sq hF_nonneg]⟩

/-- Forward control disk mapping specialized to a well-formed eVTOL vehicle `E`. -/
theorem IsWellFormedEvtolVehicle.toDoubleIntegratorU_mem_disk {E : EvtolVehicle}
    (hE : IsWellFormedEvtolVehicle E) {φ F θ : ℝ}
    (hF_lo : E.m * |E.g * Real.sin φ| ≤ F) (hF_hi : F ≤ E.F_max) :
    let u := toDoubleIntegratorU E.m E.g φ F θ
    (E.m * u.1) ^ 2 + (E.m * u.2) ^ 2 ≤ E.F_max ^ 2 - (E.m * E.g * Real.sin φ) ^ 2 ∧
      upliftThrust E.m E.g φ u.1 u.2 = F := by
  have hE' := (isWellFormedEvtolVehicle_iff E).mp hE
  exact Papers.arxiv_2508_15395.toDoubleIntegratorU_mem_disk hE'.1.1 hF_lo hF_hi

/-- **Inverse planar control reconstruction** from the disk `(m * ux)^2 + (m * uz)^2 ≤ ...`. -/
theorem exists_thrust_pitch_of_doubleIntegratorU {m g φ F_max ux uz : ℝ}
    (hm : 0 < m) (hFmax : 0 ≤ F_max)
    (hdisk : (m * ux) ^ 2 + (m * uz) ^ 2 ≤ F_max ^ 2 - (m * g * Real.sin φ) ^ 2) :
    let F := upliftThrust m g φ ux uz
    (m * |g * Real.sin φ| ≤ F ∧ F ≤ F_max) ∧
      ∃ θ : ℝ, -Real.pi ≤ θ ∧ θ ≤ Real.pi ∧
        toDoubleIntegratorU m g φ F θ = (ux, uz) ∧ (uz ≠ 0 → Real.tan θ = ux / uz) := by
  intro F; have hF_nonneg : 0 ≤ F := upliftThrust_nonneg m g φ ux uz
  have hF_sq : F ^ 2 = (m * ux) ^ 2 + (m * uz) ^ 2 + (m * g * Real.sin φ) ^ 2 :=
    upliftThrust_sq m g φ ux uz
  have hF_lo : m * |g * Real.sin φ| ≤ F := by
    have habs := sq_le_sq.mp (show (m * (g * Real.sin φ)) ^ 2 ≤ F ^ 2 by
      linarith [sq_nonneg (m * ux), sq_nonneg (m * uz), hF_sq])
    rwa [abs_mul, abs_of_pos hm, abs_of_nonneg hF_nonneg] at habs
  have hF_hi : F ≤ F_max := by
    have habs := sq_le_sq.mp (show F ^ 2 ≤ F_max ^ 2 by linarith)
    rwa [abs_of_nonneg hF_nonneg, abs_of_nonneg hFmax] at habs
  refine ⟨⟨hF_lo, hF_hi⟩, ?_⟩
  by_cases hzero : ux = 0 ∧ uz = 0
  · refine ⟨0, by linarith [Real.pi_pos], Real.pi_pos.le, ?_, fun hz ↦ absurd hzero.2 hz⟩
    rcases hzero with ⟨rfl, rfl⟩; by_cases hF0 : F = 0
    · simp [toDoubleIntegratorU, hF0]
    · have hrad0 : 1 - (m * g * Real.sin φ / F) ^ 2 = 0 := by
        have hF_sq0 : F ^ 2 = (m * g * Real.sin φ) ^ 2 := by simpa using hF_sq
        field_simp [hF0]; linarith
      simp [toDoubleIntegratorU, hrad0]
  · have hu_pos : 0 < ux ^ 2 + uz ^ 2 := by
      rcases not_and_or.mp hzero with hx | hz <;> positivity
    have hF_pos : 0 < F := Real.sqrt_pos.mpr (by
      have : 0 < m ^ 2 * (ux ^ 2 + uz ^ 2) := mul_pos (sq_pos_of_pos hm) hu_pos
      linarith [sq_nonneg (m * g * Real.sin φ)])
    set r0 := Real.sqrt (ux ^ 2 + uz ^ 2); have hr0_pos : 0 < r0 := Real.sqrt_pos.mpr hu_pos
    have hunit : (ux / r0) ^ 2 + (uz / r0) ^ 2 = 1 := by
      field_simp [hr0_pos.ne']; exact (Real.sq_sqrt hu_pos.le).symm
    obtain ⟨θ, hθ_lo, hθ_hi, hsin, hcos⟩ := exists_angle_unit_circle hunit
    have hr_eq : (F / m) * Real.sqrt (1 - (m * g * Real.sin φ / F) ^ 2) = r0 := by
      have h1 : 1 - (m * g * Real.sin φ / F) ^ 2 = (m ^ 2 * (ux ^ 2 + uz ^ 2)) / F ^ 2 := by
        field_simp [hF_pos.ne']; linarith
      rw [h1, Real.sqrt_div (by positivity), Real.sqrt_sq hF_pos.le,
        Real.sqrt_mul (sq_nonneg m), Real.sqrt_sq hm.le]
      change (F / m) * (m * r0 / F) = r0; field_simp [hm.ne', hF_pos.ne']
    refine ⟨θ, hθ_lo, hθ_hi, ?_, fun _ ↦ ?_⟩
    · ext <;> [rw [toDoubleIntegratorU_fst, hr_eq, hsin, mul_div_cancel₀ _ hr0_pos.ne'];
        rw [toDoubleIntegratorU_snd, hr_eq, hcos, mul_div_cancel₀ _ hr0_pos.ne']]
    · rw [Real.tan_eq_sin_div_cos, hsin, hcos, div_div_div_cancel_right₀ hr0_pos.ne']

/-- Inverse planar control reconstruction specialized to a well-formed eVTOL vehicle `E`. -/
theorem IsWellFormedEvtolVehicle.exists_thrust_pitch {E : EvtolVehicle}
    (hE : IsWellFormedEvtolVehicle E) {φ ux uz : ℝ}
    (hdisk : (E.m * ux) ^ 2 + (E.m * uz) ^ 2 ≤ E.F_max ^ 2 - (E.m * E.g * Real.sin φ) ^ 2) :
    let F := upliftThrust E.m E.g φ ux uz
    (E.m * |E.g * Real.sin φ| ≤ F ∧ F ≤ E.F_max) ∧
      ∃ θ : ℝ, -Real.pi ≤ θ ∧ θ ≤ Real.pi ∧
        toDoubleIntegratorU E.m E.g φ F θ = (ux, uz) ∧ (uz ≠ 0 → Real.tan θ = ux / uz) := by
  have hE' := (isWellFormedEvtolVehicle_iff E).mp hE
  exact exists_thrust_pitch_of_doubleIntegratorU hE'.1.1 hE'.1.2.1.le hdisk

private lemma exists_attitudeAngles_mulVec_e2 {w : Fin 3 → ℝ}
    (hw : w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 = 1) : ∃ α β γ : ℝ, thrustDirection3D α β γ = w := by
  have hw1_abs : -1 ≤ -w 1 ∧ -w 1 ≤ 1 := by
    have hsq : w 1 ^ 2 ≤ 1 := by nlinarith [sq_nonneg (w 0), sq_nonneg (w 2)]
    exact ⟨by nlinarith, by nlinarith⟩
  set α := Real.arcsin (-w 1)
  have hsinα : Real.sin α = -w 1 := Real.sin_arcsin hw1_abs.1 hw1_abs.2
  have hcosα_sq : Real.cos α ^ 2 = w 0 ^ 2 + w 2 ^ 2 := by
    have hsc := Real.sin_sq_add_cos_sq α; rw [hsinα] at hsc; linarith
  by_cases hcos0 : Real.cos α = 0
  · have hw0 : w 0 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (w 0), sq_nonneg (w 2)])
    have hw2 : w 2 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (w 0), sq_nonneg (w 2)])
    refine ⟨α, 0, 0, ?_⟩; ext i; fin_cases i <;> simp [hcos0, hsinα, hw0, hw2]
  · have hunit : (w 0 / Real.cos α) ^ 2 + (w 2 / Real.cos α) ^ 2 = 1 := by
      field_simp [hcos0]; linarith
    obtain ⟨β, _, _, hsinβ, hcosβ⟩ := exists_angle_unit_circle hunit
    refine ⟨α, β, 0, ?_⟩
    ext i; fin_cases i <;> simp [mul_comm, mul_div_cancel₀ _ hcos0, hsinβ, hsinα, hcosβ]

/-- **3D Euler-angle uplift**: constructs `(α, β, γ)` realizing `(ux, -g * sin φ, uz)`. -/
theorem exists_eulerAngles_uplift {m g φ ux uz θ : ℝ}
    (hm : 0 < m) (hF_pos : 0 < upliftThrust m g φ ux uz)
    (hθ : toDoubleIntegratorU m g φ (upliftThrust m g φ ux uz) θ = (ux, uz)) :
    let F := upliftThrust m g φ ux uz
    ∃ α β γ : ℝ, (F / m) * rotatedThrustDir φ α β γ 1 = -g * Real.sin φ ∧
      rotatedThrustDir φ α β γ 2 = Real.sqrt (1 - (m * g * Real.sin φ / F) ^ 2) * Real.cos θ ∧
      rotatedThrustDir φ α β γ 0 = Real.sqrt (1 - (m * g * Real.sin φ / F) ^ 2) * Real.sin θ ∧
      (F / m) • rotatedThrustDir φ α β γ = ![ux, -g * Real.sin φ, uz] := by
  intro F; let v : Fin 3 → ℝ := ![m * ux / F, -(m * g * Real.sin φ) / F, m * uz / F]
  have hv_sq : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1 := by
    have hF_sq : F ^ 2 = (m * ux) ^ 2 + (m * uz) ^ 2 + (m * g * Real.sin φ) ^ 2 :=
      upliftThrust_sq m g φ ux uz
    change (m * ux / F) ^ 2 + (-(m * g * Real.sin φ) / F) ^ 2 + (m * uz / F) ^ 2 = 1
    field_simp [hF_pos.ne']; rw [div_eq_one_iff_eq (pow_ne_zero 2 hF_pos.ne')]; linarith
  let R2 := planeRotationMatrix φ; let w : Fin 3 → ℝ := R2ᵀ *ᵥ v
  have hw_sq : w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 = 1 := by
    dsimp only [w, R2]
    rw [planeRotationMatrix_def]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.transpose_apply,
      Dynamics.rotMatX_apply]
    linear_combination (v 1 ^ 2 + v 2 ^ 2) * Real.cos_sq_add_sin_sq φ + hv_sq
  obtain ⟨α, β, γ, hw_eq⟩ := exists_attitudeAngles_mulVec_e2 hw_sq
  have hrot : rotatedThrustDir φ α β γ = v := by
    rw [rotatedThrustDir_def, hw_eq]; have horth : R2 * R2ᵀ = 1 := Dynamics.rotMatX_mul_transpose φ
    change R2 *ᵥ (R2ᵀ *ᵥ v) = v; rw [Matrix.mulVec_mulVec, horth, Matrix.one_mulVec]
  set s := Real.sqrt (1 - (m * g * Real.sin φ / F) ^ 2)
  have hux : s * Real.sin θ = m * ux / F := by
    have h1 : (F / m) * s * Real.sin θ = ux := congrArg Prod.fst hθ
    exact (eq_div_iff hF_pos.ne').mpr (by field_simp [hm.ne'] at h1 ⊢; linarith)
  have huz : s * Real.cos θ = m * uz / F := by
    have h2 : (F / m) * s * Real.cos θ = uz := congrArg Prod.snd hθ
    exact (eq_div_iff hF_pos.ne').mpr (by field_simp [hm.ne'] at h2 ⊢; linarith)
  have hcancel (c : ℝ) : (F / m) * (m * c / F) = c := by
    field_simp [hF_pos.ne', hm.ne']
    exact mul_div_cancel_left₀ c hF_pos.ne'
  have hvec : (F / m) • rotatedThrustDir φ α β γ = ![ux, -g * Real.sin φ, uz] := by
    rw [hrot]; ext i; fin_cases i
    · exact hcancel ux
    · change (F / m) * (-(m * g * Real.sin φ) / F) = -g * Real.sin φ
      rw [neg_div, mul_neg, mul_assoc m, hcancel, neg_mul]
    · exact hcancel uz
  exact ⟨α, β, γ, congrFun hvec 1, by rw [hrot, huz]; rfl, by rw [hrot, hux]; rfl, hvec⟩

/-- Combined pitch and 3D Euler-angle uplift directly from `(ux, uz)`. -/
theorem exists_pitch_eulerAngles_uplift {m g φ ux uz : ℝ}
    (hm : 0 < m) (hF_pos : 0 < upliftThrust m g φ ux uz) :
    let F := upliftThrust m g φ ux uz
    ∃ θ α β γ : ℝ, -Real.pi ≤ θ ∧ θ ≤ Real.pi ∧
      toDoubleIntegratorU m g φ F θ = (ux, uz) ∧ (uz ≠ 0 → Real.tan θ = ux / uz) ∧
      (F / m) * rotatedThrustDir φ α β γ 1 = -g * Real.sin φ ∧
      rotatedThrustDir φ α β γ 2 = Real.sqrt (1 - (m * g * Real.sin φ / F) ^ 2) * Real.cos θ ∧
      rotatedThrustDir φ α β γ 0 = Real.sqrt (1 - (m * g * Real.sin φ / F) ^ 2) * Real.sin θ ∧
      (F / m) • rotatedThrustDir φ α β γ = ![ux, -g * Real.sin φ, uz] := by
  intro F; have hdisk : (m * ux) ^ 2 + (m * uz) ^ 2 ≤ F ^ 2 - (m * g * Real.sin φ) ^ 2 := by
    linarith [upliftThrust_sq m g φ ux uz]
  obtain ⟨_, θ, hθ_lo, hθ_hi, hθ, htan⟩ :=
    exists_thrust_pitch_of_doubleIntegratorU hm hF_pos.le hdisk
  obtain ⟨α, β, γ, h1, h2, h0, hvec⟩ := exists_eulerAngles_uplift hm hF_pos hθ
  exact ⟨θ, α, β, γ, hθ_lo, hθ_hi, hθ, htan, h1, h2, h0, hvec⟩

private lemma hasDerivAt_pi3 {f₀ f₂ : ℝ → ℝ} {v₀ v₂ t : ℝ}
    (h₀ : HasDerivAt f₀ v₀ t) (h₂ : HasDerivAt f₂ v₂ t) :
    HasDerivAt (fun u ↦ (![f₀ u, 0, f₂ u] : Fin 3 → ℝ)) ![v₀, 0, v₂] t := by
  rw [hasDerivAt_pi]; intro i; fin_cases i
  · exact h₀
  · exact hasDerivAt_const t (0 : ℝ)
  · exact h₂

/-- **Full Trajectory Uplift**: lifts a planar double-integrator trajectory `(x', z', vx', vz')`
to a 3D free-flight trajectory `(pos, vel)` confined to the tilted climb plane. -/
theorem exists_freeFlightMotion_of_doubleIntegratorMotion
    {s : Set ℝ} {x' z' vx' vz' ux uz : ℝ → ℝ} {L_d m g φ : ℝ}
    (hm : 0 < m) (hdi : IsDoubleIntegratorMotion s x' z' vx' vz' ux uz g φ) :
    ∃ (pos vel : ℝ → Fin 3 → ℝ) (F θ α β γ : ℝ → ℝ),
      IsFreeFlightMotion s pos vel F α β γ m g ∧
        (∀ t ∈ s, toPlanarFrame L_d φ (pos t) = ![x' t, 0, z' t]) ∧
        (∀ t ∈ s, planeRotationMatrix φ *ᵥ vel t = ![vx' t, 0, vz' t]) ∧
        (∀ t ∈ s, F t = upliftThrust m g φ (ux t) (uz t) ∧
          -Real.pi ≤ θ t ∧ θ t ≤ Real.pi ∧
          toDoubleIntegratorU m g φ (F t) (θ t) = (ux t, uz t)) := by
  classical
  let R2 := planeRotationMatrix φ
  have hR2_mul_T : R2 * R2ᵀ = 1 := Dynamics.rotMatX_mul_transpose φ
  have hR2_T_mul : R2ᵀ * R2 = 1 := (planeRotationMatrix_mem_SO3 φ).1.1
  let pos : ℝ → Fin 3 → ℝ := fun t ↦ R2ᵀ *ᵥ ![x' t, 0, z' t] + ![0, 0, L_d]
  let vel : ℝ → Fin 3 → ℝ := fun t ↦ R2ᵀ *ᵥ ![vx' t, 0, vz' t]
  let F : ℝ → ℝ := fun t ↦ upliftThrust m g φ (ux t) (uz t)
  have hpoint : ∀ t : ℝ, ∃ p : ℝ × ℝ × ℝ × ℝ,
      (-Real.pi ≤ p.1 ∧ p.1 ≤ Real.pi) ∧
        toDoubleIntegratorU m g φ (F t) p.1 = (ux t, uz t) ∧
        (F t / m) • rotatedThrustDir φ p.2.1 p.2.2.1 p.2.2.2 =
          ![ux t, -g * Real.sin φ, uz t] := fun t ↦ by
    by_cases hFt : 0 < F t
    · obtain ⟨θt, αt, βt, γt, hθ_lo, hθ_hi, hθ, _, _, _, _, hvec⟩ :=
        exists_pitch_eulerAngles_uplift hm hFt
      exact ⟨(θt, αt, βt, γt), ⟨hθ_lo, hθ_hi⟩, hθ, hvec⟩
    · have hFt0 : F t = 0 := le_antisymm (not_lt.mp hFt) (upliftThrust_nonneg _ _ _ _ _)
      have hsq : (m * ux t) ^ 2 + (m * uz t) ^ 2 + (m * (g * Real.sin φ)) ^ 2 = 0 := by
        have h0 : F t ^ 2 = 0 := by rw [hFt0, sq, zero_mul]
        rw [upliftThrust_sq] at h0; simpa only [mul_assoc] using h0
      have hz : ∀ x : ℝ, (m * x) ^ 2 ≤ 0 → x = 0 := fun x hx ↦
        (mul_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hx (sq_nonneg _)))).resolve_left hm.ne'
      have hux0 : ux t = 0 :=
        hz _ (by nlinarith [sq_nonneg (m * uz t), sq_nonneg (m * (g * Real.sin φ))])
      have huz0 : uz t = 0 :=
        hz _ (by nlinarith [sq_nonneg (m * ux t), sq_nonneg (m * (g * Real.sin φ))])
      have hgsin0 : g * Real.sin φ = 0 :=
        hz _ (by nlinarith [sq_nonneg (m * ux t), sq_nonneg (m * uz t)])
      refine ⟨(0, 0, 0, 0), ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩,
        by simp [toDoubleIntegratorU, hFt0, hux0, huz0], ?_⟩
      simp only [hFt0, zero_div, zero_smul]
      ext i; fin_cases i <;> simp [hux0, huz0, neg_mul, hgsin0]
  choose ctrl hctrl using hpoint
  refine ⟨pos, vel, F, fun t ↦ (ctrl t).1, fun t ↦ (ctrl t).2.1,
    fun t ↦ (ctrl t).2.2.1, fun t ↦ (ctrl t).2.2.2, ?_, ?_, ?_, ?_⟩
  · intro t ht; obtain ⟨hx', hz', hvx', hvz'⟩ := hdi t ht; obtain ⟨_, _, hvec⟩ := hctrl t
    have hacc_rot : ![ux t, 0, uz t - g * Real.cos φ] =
        R2 *ᵥ ((F t / m) • thrustDirection3D (ctrl t).2.1 (ctrl t).2.2.1 (ctrl t).2.2.2 -
          g • ![0, 0, 1]) := by
      rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul]
      change ![ux t, 0, uz t - g * Real.cos φ] =
        (F t / m) • rotatedThrustDir φ (ctrl t).2.1 (ctrl t).2.2.1 (ctrl t).2.2.2 -
          g • (R2 *ᵥ ![0, 0, 1])
      rw [hvec]; dsimp only [R2]; rw [planeRotationMatrix_def]
      ext i; fin_cases i <;>
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    have hvel : HasDerivAt vel
        ((F t / m) • thrustDirection3D (ctrl t).2.1 (ctrl t).2.2.1 (ctrl t).2.2.2 -
          g • ![0, 0, 1]) t := by
      have h0 := hasDerivAt_const_mulVec (M := R2ᵀ) (hasDerivAt_pi3 hvx' hvz')
      rw [hacc_rot, Matrix.mulVec_mulVec, hR2_T_mul, Matrix.one_mulVec] at h0; exact h0
    have hpos : HasDerivAt pos (vel t) t := by
      simpa only [pos, vel, add_zero] using
        (hasDerivAt_const_mulVec (M := R2ᵀ) (hasDerivAt_pi3 hx' hz')).fun_add
          (hasDerivAt_const t (![0, 0, L_d] : Fin 3 → ℝ))
    exact ⟨hpos, hvel⟩
  · intro t _; rw [toPlanarFrame_def, translateToTransition_def, add_sub_cancel_right]
    change R2 *ᵥ (R2ᵀ *ᵥ ![x' t, 0, z' t]) = ![x' t, 0, z' t]
    rw [Matrix.mulVec_mulVec, hR2_mul_T, Matrix.one_mulVec]
  · intro t _; change R2 *ᵥ (R2ᵀ *ᵥ ![vx' t, 0, vz' t]) = ![vx' t, 0, vz' t]
    rw [Matrix.mulVec_mulVec, hR2_mul_T, Matrix.one_mulVec]
  · intro t _; obtain ⟨hθ_b, hθ, _⟩ := hctrl t; exact ⟨rfl, hθ_b.1, hθ_b.2, hθ⟩

/-- **Full Trajectory Uplift from Reduced Planar Dynamics**: lifts a reduced planar trajectory
`(x', z', vx', vz', F, θ)` satisfying `m * |g * sin φ| ≤ F t` on `s` to a 3D free-flight
trajectory `(pos, vel, α, β, γ)` confined to the tilted climb plane with thrust `F`. -/
theorem exists_freeFlightMotion_of_reducedPlanarMotion
    {s : Set ℝ} {x' z' vx' vz' F θ : ℝ → ℝ} {L_d m g φ : ℝ}
    (hm : 0 < m) (hF_lo : ∀ t ∈ s, m * |g * Real.sin φ| ≤ F t)
    (hred : IsReducedPlanarMotion s x' z' vx' vz' F θ m g φ) :
    ∃ (pos vel : ℝ → Fin 3 → ℝ) (α β γ : ℝ → ℝ),
      IsFreeFlightMotion s pos vel F α β γ m g ∧
        (∀ t ∈ s, toPlanarFrame L_d φ (pos t) = ![x' t, 0, z' t]) ∧
        (∀ t ∈ s, planeRotationMatrix φ *ᵥ vel t = ![vx' t, 0, vz' t]) := by
  obtain ⟨pos, vel, F', _, α, β, γ, hff, hpos, hvel, hF'⟩ :=
    exists_freeFlightMotion_of_doubleIntegratorMotion (L_d := L_d) hm
      (isDoubleIntegratorMotion_of_isReducedPlanarMotion hred)
  refine ⟨pos, vel, α, β, γ, fun t ht ↦ ?_, hpos, hvel⟩
  have hF_eq : F' t = F t :=
    (hF' t ht).1.trans (toDoubleIntegratorU_mem_disk (θ := θ t) hm (hF_lo t ht) le_rfl).2
  simpa only [hF_eq] using hff t ht

/-- Non-degenerate witness for tilted-plane 3D uplift and planar dynamics reduction on
`φ = π / 6`, `L_d = 30.5`, `m = 240`, `g = 9.81` over `[0, 10]`: lifting the constant-velocity
tilted-plane motion `(x'(t), z'(t)) = (10 t, 8 t)` produces a 3D free-flight motion confined to
the tilted plane with nonnegative thrust satisfying the full conclusion of
`isReducedPlanarMotion_of_isFreeFlightMotion_planar`. -/
theorem tiltedPlanarReduction_witness :
    ∃ (pos vel : ℝ → Fin 3 → ℝ) (F α β γ : ℝ → ℝ),
      IsFreeFlightMotion (Set.Icc (0 : ℝ) 10) pos vel F α β γ 240 9.81 ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 10,
        toPlanarFrame 30.5 (Real.pi / 6) (pos t) = ![10 * t, 0, 8 * t]) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 10, toPlanarFrame 30.5 (Real.pi / 6) (pos t) 1 = 0) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 10, 0 ≤ F t) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 10, (planeRotationMatrix (Real.pi / 6) *ᵥ vel t) 1 = 0) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 10,
        (F t / 240) * rotatedThrustDir (Real.pi / 6) (α t) (β t) (γ t) 1 =
          -9.81 * Real.sin (Real.pi / 6)) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 10, 240 * |9.81 * Real.sin (Real.pi / 6)| ≤ F t) ∧
      ∃ θ : ℝ → ℝ, (∀ t ∈ Set.Icc (0 : ℝ) 10, -Real.pi ≤ θ t ∧ θ t ≤ Real.pi) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 10, F t ≠ 0 →
          rotatedThrustDir (Real.pi / 6) (α t) (β t) (γ t) 0 =
            Real.sqrt (1 - (240 * 9.81 * Real.sin (Real.pi / 6) / F t) ^ 2) * Real.sin (θ t) ∧
          rotatedThrustDir (Real.pi / 6) (α t) (β t) (γ t) 2 =
            Real.sqrt (1 - (240 * 9.81 * Real.sin (Real.pi / 6) / F t) ^ 2) * Real.cos (θ t)) ∧
        IsReducedPlanarMotion (Set.Icc (0 : ℝ) 10)
          (fun t ↦ toPlanarFrame 30.5 (Real.pi / 6) (pos t) 0)
          (fun t ↦ toPlanarFrame 30.5 (Real.pi / 6) (pos t) 2)
          (fun t ↦ (planeRotationMatrix (Real.pi / 6) *ᵥ vel t) 0)
          (fun t ↦ (planeRotationMatrix (Real.pi / 6) *ᵥ vel t) 2) F θ 240 9.81 (Real.pi / 6) := by
  have hdi : IsDoubleIntegratorMotion (Set.Icc (0 : ℝ) 10)
      (fun t ↦ 10 * t) (fun t ↦ 8 * t) (fun _ ↦ 10) (fun _ ↦ 8)
      (fun _ ↦ 0) (fun _ ↦ 9.81 * Real.cos (Real.pi / 6)) 9.81 (Real.pi / 6) := by
    intro t _
    refine ⟨?_, ?_, hasDerivAt_const t (10 : ℝ), ?_⟩
    · simpa using (hasDerivAt_id t).const_mul (10 : ℝ)
    · simpa using (hasDerivAt_id t).const_mul (8 : ℝ)
    · rw [sub_self]; exact hasDerivAt_const t (8 : ℝ)
  obtain ⟨pos, vel, F, _, α, β, γ, hff, hpos, _, hF_spec⟩ :=
    exists_freeFlightMotion_of_doubleIntegratorMotion (L_d :=
      30.5) (by norm_num : (0 : ℝ) < 240) hdi
  have hplane : ∀ t ∈ Set.Icc (0 : ℝ) 10, toPlanarFrame 30.5 (Real.pi / 6) (pos t) 1 = 0 :=
    fun t ht ↦ by rw [hpos t ht]; rfl
  have hF_nonneg : ∀ t ∈ Set.Icc (0 : ℝ) 10, 0 ≤ F t := fun t ht ↦ by
    rw [(hF_spec t ht).1]; exact upliftThrust_nonneg _ _ _ _ _
  have hred := isReducedPlanarMotion_of_isFreeFlightMotion_planar
    (uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 10)) (by norm_num : (0 : ℝ) < 240)
    hF_nonneg hplane hff
  exact ⟨pos, vel, F, α, β, γ, hff, hpos, hplane, hF_nonneg, hred⟩

end ControlUplift

end Papers.arxiv_2508_15395
