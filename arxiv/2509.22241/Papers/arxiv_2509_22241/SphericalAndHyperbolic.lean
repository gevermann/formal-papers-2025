module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George Theodorou, Stavros Komineas,
   "Antiferromagnetic domain walls under spin-orbit torque", arXiv:2509.22241 (v2),
   https://arxiv.org/abs/2509.22241. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Gudermannian
public import Papers.arxiv_2509_22241.Defs
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Spherical Parametrization, Domain-Wall Calculus, and Hyperbolic Integrals

Spherical Néel-vector kinematics, exact PDE reductions for the continuum damped spin-orbit-torque
nonlinear `σ`-model, Gudermannian domain-wall calculus, standard hyperbolic integrals, and a
static discrete antiferromagnetic Néel chain witness for `IsDiscreteLLGSOT`.

## Main declarations

- `neelSpherical`, `eTheta`, `ePhi`, `nDotSpherical`, `nDDotSpherical`,
  `hasDerivAt_neelSpherical`, `hasDerivAt_nDotSpherical`: spherical parametrization, moving
  frame, and 1st/2nd `HasDerivAt` chain rules.
- `isContinuumSigmaModelSOT_spherical_iff_of_eq`, `isContinuumSigmaModelSOT_spherical_e3_iff`,
  `isContinuumSigmaModelSOT_spherical_traveling_e2_iff`,
  `isContinuumSigmaModelSOT_spherical_p2_p3_iff`, `cross3_e2_nDotSpherical_phi_zero`,
  `cross3_neelSpherical_cross3_e2_nDotSpherical_of_sin_eq_zero`,
  `isContinuumSigmaModelSOT_dm_e2_phi_zero_iff`: exact spherical PDE equivalences (traveling
  Eqs. `(9a)`–`(9b)` in Section 3, perpendicular Eqs. `(21a)`–`(21b)` in Section 4, coupled
  Eqs. `(28a)`–`(28b)` in Section 5, and planar Néel `Φ = 0` / `sin Φ = 0` DM invariance).
- `dwTheta`, `dwTheta_eq_gudermannian_add_pi_div_two`, `isContinuumSigmaModelSOT_static_dwTheta`,
  `isContinuumSigmaModelSOT_static_dwTheta_deriv`: domain-wall profile, Gudermannian bridge,
  derivatives, and static solution.
- `integral_inv_cosh_div`, `integral_inv_cosh_sq_div`, `integral_tanh_mul_inv_cosh_div`,
  `integral_Ioi_tanh_mul_inv_cosh_div`: hyperbolic integrability and definite integrals.
- `neelChain`, `discreteEffectiveField_neelChain`, `isDiscreteLLGSOT_neelChain`,
  `nonvacuity_isDiscreteLLGSOT`: static Néel chain non-vacuity witness for `IsDiscreteLLGSOT`
  (arbitrary `D : ℝ` with `0 < D` witness, `p̂ = ê₃`).

## Source correspondence

- `DWcurrent.tex` (`arXiv:2509.22241v2`), Sections 2–5,
  Eqs. `(8)`–`(9b)`, Section 2
  lines 162 and 216, and Section 3 lines 236 and 503 (DM invariance for `Φ = 0`).
-/

public section

namespace Papers.arxiv_2509_22241

open MeasureTheory

/-! ### Spherical parametrization and orthonormal moving frame (Eq. (8)) -/

/-- Spherical parametrization `n = (sin Θ cos Φ, sin Θ sin Φ, cos Θ)`. -/
noncomputable def neelSpherical (Θ Φ : ℝ) : Vec3 :=
  ![Real.sin Θ * Real.cos Φ, Real.sin Θ * Real.sin Φ, Real.cos Θ]

/-- Polar tangent unit vector `ê_Θ = ∂n/∂Θ = (cos Θ cos Φ, cos Θ sin Φ, -sin Θ)`. -/
noncomputable def eTheta (Θ Φ : ℝ) : Vec3 :=
  ![Real.cos Θ * Real.cos Φ, Real.cos Θ * Real.sin Φ, -Real.sin Θ]

/-- Azimuthal tangent unit vector `ê_Φ = (-sin Φ, cos Φ, 0)`. -/
noncomputable def ePhi (Φ : ℝ) : Vec3 := ![-Real.sin Φ, Real.cos Φ, 0]

lemma neelSpherical_def (Θ Φ : ℝ) :
    neelSpherical Θ Φ = ![Real.sin Θ * Real.cos Φ, Real.sin Θ * Real.sin Φ, Real.cos Θ] := by
  rw [neelSpherical]

lemma eTheta_def (Θ Φ : ℝ) :
    eTheta Θ Φ = ![Real.cos Θ * Real.cos Φ, Real.cos Θ * Real.sin Φ, -Real.sin Θ] := by
  rw [eTheta]

lemma ePhi_def (Φ : ℝ) : ePhi Φ = ![-Real.sin Φ, Real.cos Φ, 0] := by rw [ePhi]

@[simp] lemma neelSpherical_zero (Θ Φ : ℝ) :
    neelSpherical Θ Φ 0 = Real.sin Θ * Real.cos Φ := by rw [neelSpherical_def]; rfl
@[simp] lemma neelSpherical_one (Θ Φ : ℝ) :
    neelSpherical Θ Φ 1 = Real.sin Θ * Real.sin Φ := by rw [neelSpherical_def]; rfl
@[simp] lemma neelSpherical_two (Θ Φ : ℝ) :
    neelSpherical Θ Φ 2 = Real.cos Θ := by rw [neelSpherical_def]; rfl
@[simp] lemma eTheta_zero (Θ Φ : ℝ) :
    eTheta Θ Φ 0 = Real.cos Θ * Real.cos Φ := by rw [eTheta_def]; rfl
@[simp] lemma eTheta_one (Θ Φ : ℝ) :
    eTheta Θ Φ 1 = Real.cos Θ * Real.sin Φ := by rw [eTheta_def]; rfl
@[simp] lemma eTheta_two (Θ Φ : ℝ) : eTheta Θ Φ 2 = -Real.sin Θ := by rw [eTheta_def]; rfl
@[simp] lemma ePhi_zero (Φ : ℝ) : ePhi Φ 0 = -Real.sin Φ := by rw [ePhi_def]; rfl
@[simp] lemma ePhi_one (Φ : ℝ) : ePhi Φ 1 = Real.cos Φ := by rw [ePhi_def]; rfl
@[simp] lemma ePhi_two (Φ : ℝ) : ePhi Φ 2 = 0 := by rw [ePhi_def]; rfl

@[simp] theorem dot3_neelSpherical_self (Θ Φ : ℝ) :
    dot3 (neelSpherical Θ Φ) (neelSpherical Θ Φ) = 1 := by
  simp only [dot3_def, neelSpherical_zero, neelSpherical_one, neelSpherical_two]
  nlinarith [Real.cos_sq_add_sin_sq Φ, Real.sin_sq_add_cos_sq Θ]

@[simp] theorem dot3_eTheta_self (Θ Φ : ℝ) : dot3 (eTheta Θ Φ) (eTheta Θ Φ) = 1 := by
  simp only [dot3_def, eTheta_zero, eTheta_one, eTheta_two]
  nlinarith [Real.cos_sq_add_sin_sq Φ, Real.sin_sq_add_cos_sq Θ]

@[simp] theorem dot3_ePhi_self (Φ : ℝ) : dot3 (ePhi Φ) (ePhi Φ) = 1 := by
  simp only [dot3_def, ePhi_zero, ePhi_one, ePhi_two]
  nlinarith [Real.sin_sq_add_cos_sq Φ]

@[simp] theorem dot3_neelSpherical_eTheta (Θ Φ : ℝ) :
    dot3 (neelSpherical Θ Φ) (eTheta Θ Φ) = 0 := by
  simp only [dot3_def, neelSpherical_zero, neelSpherical_one, neelSpherical_two,
    eTheta_zero, eTheta_one, eTheta_two]
  have h1 := Real.cos_sq_add_sin_sq Φ
  calc _ = Real.sin Θ * Real.cos Θ * (Real.cos Φ ^ 2 + Real.sin Φ ^ 2 - 1) := by ring
    _ = 0 := by rw [h1]; ring

@[simp] theorem dot3_eTheta_neelSpherical (Θ Φ : ℝ) :
    dot3 (eTheta Θ Φ) (neelSpherical Θ Φ) = 0 := by rw [dot3_comm, dot3_neelSpherical_eTheta]

@[simp] theorem dot3_neelSpherical_ePhi (Θ Φ : ℝ) :
    dot3 (neelSpherical Θ Φ) (ePhi Φ) = 0 := by
  simp only [dot3_def, neelSpherical_zero, neelSpherical_one, neelSpherical_two,
    ePhi_zero, ePhi_one, ePhi_two]; ring

@[simp] theorem dot3_ePhi_neelSpherical (Θ Φ : ℝ) :
    dot3 (ePhi Φ) (neelSpherical Θ Φ) = 0 := by rw [dot3_comm, dot3_neelSpherical_ePhi]

@[simp] theorem dot3_eTheta_ePhi (Θ Φ : ℝ) : dot3 (eTheta Θ Φ) (ePhi Φ) = 0 := by
  simp only [dot3_def, eTheta_zero, eTheta_one, eTheta_two, ePhi_zero, ePhi_one, ePhi_two]; ring

@[simp] theorem dot3_ePhi_eTheta (Θ Φ : ℝ) : dot3 (ePhi Φ) (eTheta Θ Φ) = 0 := by
  rw [dot3_comm, dot3_eTheta_ePhi]

/-- Frame expansion of `n × w` in the tangent basis `{ê_Θ, ê_Φ}` for any `w : Vec3`. -/
theorem cross3_neelSpherical_eq (Θ Φ : ℝ) (w : Vec3) :
    cross3 (neelSpherical Θ Φ) w =
      dot3 (eTheta Θ Φ) w • ePhi Φ - dot3 (ePhi Φ) w • eTheta Θ Φ := by
  have h1 := Real.cos_sq_add_sin_sq Φ
  apply vec3_ext <;> simp only [cross3_zero_apply, cross3_one_apply, cross3_two_apply,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul, dot3_def, neelSpherical_zero, neelSpherical_one,
    neelSpherical_two, ePhi_zero, ePhi_one, ePhi_two, eTheta_zero, eTheta_one, eTheta_two]
  · rw [← sub_eq_zero]
    calc _ = Real.cos Θ * w 1 * ((Real.cos Φ ^ 2 + Real.sin Φ ^ 2) - 1) := by ring
      _ = 0 := by rw [h1]; ring
  · rw [← sub_eq_zero]
    calc _ = Real.cos Θ * w 0 * (1 - (Real.cos Φ ^ 2 + Real.sin Φ ^ 2)) := by ring
      _ = 0 := by rw [h1]; ring
  · ring

theorem cross3_neelSpherical_eTheta (Θ Φ : ℝ) :
    cross3 (neelSpherical Θ Φ) (eTheta Θ Φ) = ePhi Φ := by
  rw [cross3_neelSpherical_eq, dot3_eTheta_self, dot3_ePhi_eTheta, one_smul, zero_smul, sub_zero]

theorem cross3_neelSpherical_ePhi (Θ Φ : ℝ) :
    cross3 (neelSpherical Θ Φ) (ePhi Φ) = -eTheta Θ Φ := by
  rw [cross3_neelSpherical_eq, dot3_eTheta_ePhi, dot3_ePhi_self, zero_smul, one_smul, zero_sub]

theorem cross3_eTheta_ePhi (Θ Φ : ℝ) :
    cross3 (eTheta Θ Φ) (ePhi Φ) = neelSpherical Θ Φ := by
  have h := Real.cos_sq_add_sin_sq Φ
  apply vec3_ext <;> simp only [cross3_zero_apply, cross3_one_apply, cross3_two_apply,
    neelSpherical_zero, neelSpherical_one, neelSpherical_two, eTheta_zero, eTheta_one,
    eTheta_two, ePhi_zero, ePhi_one, ePhi_two]
  · ring
  · ring
  · rw [← sub_eq_zero]
    calc _ = Real.cos Θ * ((Real.cos Φ ^ 2 + Real.sin Φ ^ 2) - 1) := by ring
      _ = 0 := by rw [h]; ring

theorem dot3_eTheta_e3 (Θ Φ : ℝ) : dot3 (eTheta Θ Φ) e3 = -Real.sin Θ := by
  simp only [dot3_def, eTheta_zero, eTheta_one, eTheta_two, e3_zero, e3_one, e3_two]; ring

theorem dot3_ePhi_e3 (Φ : ℝ) : dot3 (ePhi Φ) e3 = 0 := by
  simp only [dot3_def, ePhi_zero, ePhi_one, ePhi_two, e3_zero, e3_one, e3_two]; ring

theorem dot3_eTheta_e2 (Θ Φ : ℝ) : dot3 (eTheta Θ Φ) e2 = Real.cos Θ * Real.sin Φ := by
  simp only [dot3_def, eTheta_zero, eTheta_one, eTheta_two, e2_zero, e2_one, e2_two]; ring

theorem dot3_ePhi_e2 (Φ : ℝ) : dot3 (ePhi Φ) e2 = Real.cos Φ := by
  simp only [dot3_def, ePhi_zero, ePhi_one, ePhi_two, e2_zero, e2_one, e2_two]; ring

theorem cross3_neelSpherical_e3 (Θ Φ : ℝ) :
    cross3 (neelSpherical Θ Φ) e3 = (-Real.sin Θ) • ePhi Φ := by
  rw [cross3_neelSpherical_eq, dot3_eTheta_e3, dot3_ePhi_e3, zero_smul, sub_zero]

theorem cross3_neelSpherical_e2 (Θ Φ : ℝ) :
    cross3 (neelSpherical Θ Φ) e2 =
      (Real.cos Θ * Real.sin Φ) • ePhi Φ - Real.cos Φ • eTheta Θ Φ := by
  rw [cross3_neelSpherical_eq, dot3_eTheta_e2, dot3_ePhi_e2]

/-- Equivalence `n × w = 0 ↔ (ê_Θ · w = 0 ∧ ê_Φ · w = 0)` for `n = neelSpherical Θ Φ`. -/
theorem cross3_neelSpherical_eq_zero_iff (Θ Φ : ℝ) (w : Vec3) :
    cross3 (neelSpherical Θ Φ) w = 0 ↔ dot3 (eTheta Θ Φ) w = 0 ∧ dot3 (ePhi Φ) w = 0 := by
  rw [cross3_neelSpherical_eq]
  constructor
  · intro hw
    have hphi : dot3 (ePhi Φ) (0 : Vec3) = 0 := by simp [dot3_def]
    have htheta : dot3 (eTheta Θ Φ) (0 : Vec3) = 0 := by simp [dot3_def]
    rw [← hw] at hphi htheta
    simp only [dot3_sub_right, dot3_smul_right, dot3_ePhi_self, dot3_ePhi_eTheta,
      dot3_eTheta_ePhi, dot3_eTheta_self, mul_one, mul_zero, sub_zero, zero_sub, neg_eq_zero]
      at hphi htheta
    exact ⟨hphi, htheta⟩
  · rintro ⟨h1, h2⟩; rw [h1, h2, zero_smul, zero_smul, sub_zero]

/-! ### First and second spherical chain-rule derivatives -/

/-- First-order tangent velocity `ṅ = Θ̇ ê_Θ + (sin Θ) Φ̇ ê_Φ` of `neelSpherical`. -/
noncomputable def nDotSpherical (Θ Φ Θ_t Φ_t : ℝ) : Vec3 :=
  Θ_t • eTheta Θ Φ + (Real.sin Θ * Φ_t) • ePhi Φ

/-- Second-order acceleration `n̈` of `neelSpherical` in the `{n, ê_Θ, ê_Φ}` frame. -/
noncomputable def nDDotSpherical (Θ Φ Θ_t Θ_tt Φ_t Φ_tt : ℝ) : Vec3 :=
  (-(Θ_t ^ 2 + (Real.sin Θ * Φ_t) ^ 2)) • neelSpherical Θ Φ +
    (Θ_tt - Real.sin Θ * Real.cos Θ * Φ_t ^ 2) • eTheta Θ Φ +
    (Real.sin Θ * Φ_tt + 2 * Real.cos Θ * Θ_t * Φ_t) • ePhi Φ

lemma nDotSpherical_def (Θ Φ Θ_t Φ_t : ℝ) :
    nDotSpherical Θ Φ Θ_t Φ_t = Θ_t • eTheta Θ Φ + (Real.sin Θ * Φ_t) • ePhi Φ := by
  rw [nDotSpherical]

lemma nDDotSpherical_def (Θ Φ Θ_t Θ_tt Φ_t Φ_tt : ℝ) :
    nDDotSpherical Θ Φ Θ_t Θ_tt Φ_t Φ_tt =
      (-(Θ_t ^ 2 + (Real.sin Θ * Φ_t) ^ 2)) • neelSpherical Θ Φ +
        (Θ_tt - Real.sin Θ * Real.cos Θ * Φ_t ^ 2) • eTheta Θ Φ +
        (Real.sin Θ * Φ_tt + 2 * Real.cos Θ * Θ_t * Φ_t) • ePhi Φ := by
  rw [nDDotSpherical]

@[simp] lemma nDotSpherical_zero (Θ Φ Θ_t Φ_t : ℝ) : nDotSpherical Θ Φ Θ_t Φ_t 0 =
    Θ_t * (Real.cos Θ * Real.cos Φ) + Real.sin Θ * Φ_t * -Real.sin Φ := by
  rw [nDotSpherical_def]; simp

@[simp] lemma nDotSpherical_one (Θ Φ Θ_t Φ_t : ℝ) : nDotSpherical Θ Φ Θ_t Φ_t 1 =
    Θ_t * (Real.cos Θ * Real.sin Φ) + Real.sin Θ * Φ_t * Real.cos Φ := by
  rw [nDotSpherical_def]; simp

@[simp] lemma nDotSpherical_two (Θ Φ Θ_t Φ_t : ℝ) :
    nDotSpherical Θ Φ Θ_t Φ_t 2 = Θ_t * -Real.sin Θ := by rw [nDotSpherical_def]; simp

@[simp] theorem dot3_neelSpherical_nDotSpherical (Θ Φ Θ_t Φ_t : ℝ) :
    dot3 (neelSpherical Θ Φ) (nDotSpherical Θ Φ Θ_t Φ_t) = 0 := by
  rw [nDotSpherical_def]
  simp only [dot3_add_right, dot3_smul_right, dot3_neelSpherical_eTheta, dot3_neelSpherical_ePhi,
    mul_zero, add_zero]

@[simp] theorem dot3_eTheta_nDotSpherical (Θ Φ Θ_t Φ_t : ℝ) :
    dot3 (eTheta Θ Φ) (nDotSpherical Θ Φ Θ_t Φ_t) = Θ_t := by
  rw [nDotSpherical_def]
  simp only [dot3_add_right, dot3_smul_right, dot3_eTheta_self, dot3_eTheta_ePhi,
    mul_one, mul_zero, add_zero]

@[simp] theorem dot3_ePhi_nDotSpherical (Θ Φ Θ_t Φ_t : ℝ) :
    dot3 (ePhi Φ) (nDotSpherical Θ Φ Θ_t Φ_t) = Real.sin Θ * Φ_t := by
  rw [nDotSpherical_def]
  simp only [dot3_add_right, dot3_smul_right, dot3_ePhi_eTheta, dot3_ePhi_self,
    mul_zero, mul_one, zero_add]

@[simp] theorem dot3_eTheta_nDDotSpherical (Θ Φ Θ_t Θ_tt Φ_t Φ_tt : ℝ) :
    dot3 (eTheta Θ Φ) (nDDotSpherical Θ Φ Θ_t Θ_tt Φ_t Φ_tt) =
      Θ_tt - Real.sin Θ * Real.cos Θ * Φ_t ^ 2 := by
  rw [nDDotSpherical_def]
  simp only [dot3_add_right, dot3_smul_right, dot3_eTheta_neelSpherical, dot3_eTheta_self,
    dot3_eTheta_ePhi, mul_zero, mul_one, zero_add, add_zero]

@[simp] theorem dot3_ePhi_nDDotSpherical (Θ Φ Θ_t Θ_tt Φ_t Φ_tt : ℝ) :
    dot3 (ePhi Φ) (nDDotSpherical Θ Φ Θ_t Θ_tt Φ_t Φ_tt) =
      Real.sin Θ * Φ_tt + 2 * Real.cos Θ * Θ_t * Φ_t := by
  rw [nDDotSpherical_def]
  simp only [dot3_add_right, dot3_smul_right, dot3_ePhi_neelSpherical, dot3_ePhi_eTheta,
    dot3_ePhi_self, mul_zero, mul_one, zero_add]

/-- First-order chain rule for `s ↦ neelSpherical (Θ s) (Φ s)`. -/
theorem hasDerivAt_neelSpherical {Θ Φ : ℝ → ℝ} {Θ_t Φ_t t : ℝ}
    (hΘ : HasDerivAt Θ Θ_t t) (hΦ : HasDerivAt Φ Φ_t t) :
    HasDerivAt (fun s ↦ neelSpherical (Θ s) (Φ s))
      (nDotSpherical (Θ t) (Φ t) Θ_t Φ_t) t := by
  have hsΘ := (Real.hasDerivAt_sin (Θ t)).comp t hΘ
  have hcΘ := (Real.hasDerivAt_cos (Θ t)).comp t hΘ
  have hsΦ := (Real.hasDerivAt_sin (Φ t)).comp t hΦ
  have hcΦ := (Real.hasDerivAt_cos (Φ t)).comp t hΦ
  rw [hasDerivAt_pi]; intro i; fin_cases i
  · change HasDerivAt (fun s ↦ neelSpherical (Θ s) (Φ s) 0)
      (nDotSpherical (Θ t) (Φ t) Θ_t Φ_t 0) t
    simp_rw [neelSpherical_zero]
    exact (hsΘ.mul hcΦ).congr_deriv (by rw [nDotSpherical_zero]; simp [Function.comp_apply]; ring)
  · change HasDerivAt (fun s ↦ neelSpherical (Θ s) (Φ s) 1)
      (nDotSpherical (Θ t) (Φ t) Θ_t Φ_t 1) t
    simp_rw [neelSpherical_one]
    exact (hsΘ.mul hsΦ).congr_deriv (by rw [nDotSpherical_one]; simp [Function.comp_apply]; ring)
  · change HasDerivAt (fun s ↦ neelSpherical (Θ s) (Φ s) 2)
      (nDotSpherical (Θ t) (Φ t) Θ_t Φ_t 2) t
    simp_rw [neelSpherical_two]
    exact hcΘ.congr_deriv (by rw [nDotSpherical_two]; ring)

/-- Second-order chain rule for `s ↦ nDotSpherical (Θ s) (Φ s) (Θ' s) (Φ' s)`. -/
theorem hasDerivAt_nDotSpherical {Θ Φ Θ' Φ' : ℝ → ℝ} {Θ_tt Φ_tt t : ℝ}
    (hΘ : HasDerivAt Θ (Θ' t) t) (hΘ' : HasDerivAt Θ' Θ_tt t)
    (hΦ : HasDerivAt Φ (Φ' t) t) (hΦ' : HasDerivAt Φ' Φ_tt t) :
    HasDerivAt (fun s ↦ nDotSpherical (Θ s) (Φ s) (Θ' s) (Φ' s))
      (nDDotSpherical (Θ t) (Φ t) (Θ' t) Θ_tt (Φ' t) Φ_tt) t := by
  have hcΘ := (Real.hasDerivAt_cos (Θ t)).comp t hΘ
  have hsΘ := (Real.hasDerivAt_sin (Θ t)).comp t hΘ
  have hcΦ := (Real.hasDerivAt_cos (Φ t)).comp t hΦ
  have hsΦ := (Real.hasDerivAt_sin (Φ t)).comp t hΦ
  rw [hasDerivAt_pi]; intro i; fin_cases i
  · change HasDerivAt (fun s ↦ nDotSpherical (Θ s) (Φ s) (Θ' s) (Φ' s) 0)
      (nDDotSpherical (Θ t) (Φ t) (Θ' t) Θ_tt (Φ' t) Φ_tt 0) t
    simp_rw [nDotSpherical_zero]
    refine ((hΘ'.mul (hcΘ.mul hcΦ)).add ((hsΘ.mul hΦ').mul hsΦ.neg)).congr_deriv ?_
    rw [nDDotSpherical_def]
    simp only [Function.comp_apply, Pi.mul_apply, Pi.neg_apply, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, neelSpherical_zero, eTheta_zero, ePhi_zero]
    linear_combination (Real.cos (Φ t) * Real.sin (Θ t) * Φ' t ^ 2) * Real.cos_sq_add_sin_sq (Θ t)
  · change HasDerivAt (fun s ↦ nDotSpherical (Θ s) (Φ s) (Θ' s) (Φ' s) 1)
      (nDDotSpherical (Θ t) (Φ t) (Θ' t) Θ_tt (Φ' t) Φ_tt 1) t
    simp_rw [nDotSpherical_one]
    refine ((hΘ'.mul (hcΘ.mul hsΦ)).add ((hsΘ.mul hΦ').mul hcΦ)).congr_deriv ?_
    rw [nDDotSpherical_def]
    simp only [Function.comp_apply, Pi.mul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      neelSpherical_one, eTheta_one, ePhi_one]
    linear_combination (Real.sin (Φ t) * Real.sin (Θ t) * Φ' t ^ 2) * Real.cos_sq_add_sin_sq (Θ t)
  · change HasDerivAt (fun s ↦ nDotSpherical (Θ s) (Φ s) (Θ' s) (Φ' s) 2)
      (nDDotSpherical (Θ t) (Φ t) (Θ' t) Θ_tt (Φ' t) Φ_tt 2) t
    simp_rw [nDotSpherical_two]
    refine (hΘ'.mul hsΘ.neg).congr_deriv ?_
    rw [nDDotSpherical_def]
    simp only [Function.comp_apply, Pi.neg_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      neelSpherical_two, eTheta_two, ePhi_two]
    ring

/-! ### Exact spherical PDE equivalences (Eqs. (9a)-(9b)) -/

theorem neelSpherical_add_pi (Θ Φ : ℝ) :
    neelSpherical (Θ + Real.pi) Φ = -neelSpherical Θ Φ := by
  apply vec3_ext <;> simp [Real.sin_add_pi, Real.cos_add_pi]

theorem neelSpherical_sub_pi (Θ Φ : ℝ) :
    neelSpherical (Θ - Real.pi) Φ = -neelSpherical Θ Φ := by
  apply vec3_ext <;> simp [Real.sin_sub_pi, Real.cos_sub_pi]

theorem neelSpherical_pi_sub_add_pi (Θ Φ : ℝ) :
    neelSpherical (Real.pi - Θ) (Φ + Real.pi) = -neelSpherical Θ Φ := by
  apply vec3_ext <;> simp [Real.sin_pi_sub, Real.cos_pi_sub, Real.sin_add_pi, Real.cos_add_pi]

/-- Exact equivalence between the continuum `σ`-model equation with `λ = 0` and
`β p̂ = β₂ ê₂ + β₃ ê₃` and the spherical angle PDE system. -/
theorem isContinuumSigmaModelSOT_spherical_iff_of_eq
    (α β β₂ β₃ : ℝ) (phat : Vec3) (hphat : β • phat = β₂ • e2 + β₃ • e3)
    (Θ Φ Θ_t Θ_tt Φ_t Φ_tt Θ_x Θ_xx Φ_x Φ_xx : ℝ) :
    IsContinuumSigmaModelSOT 0 α β phat
      (neelSpherical Θ Φ) (nDotSpherical Θ Φ Θ_t Φ_t)
      (nDDotSpherical Θ Φ Θ_t Θ_tt Φ_t Φ_tt)
      (nDotSpherical Θ Φ Θ_x Φ_x) (nDDotSpherical Θ Φ Θ_x Θ_xx Φ_x Φ_xx) ↔
    (Θ_tt - Θ_xx + α * Θ_t + (1 + Φ_x ^ 2 - Φ_t ^ 2) * Real.sin Θ * Real.cos Θ =
      β₂ * Real.cos Φ) ∧
    (Real.sin Θ * (Φ_tt - Φ_xx + α * Φ_t - β₃) +
        2 * Real.cos Θ * (Θ_t * Φ_t - Θ_x * Φ_x) =
      -β₂ * Real.cos Θ * Real.sin Φ) := by
  rw [isContinuumSigmaModelSOT_iff, continuumEffectiveField_def]
  have hβ : β • cross3 (neelSpherical Θ Φ) phat =
      cross3 (neelSpherical Θ Φ) (β₂ • e2 + β₃ • e3) := by
    rw [← hphat]; apply vec3_ext <;> simp <;> ring
  have hcross23 : cross3 (neelSpherical Θ Φ) (β₂ • e2 + β₃ • e3) =
      (-β₂ * Real.cos Φ) • eTheta Θ Φ +
        (β₂ * Real.cos Θ * Real.sin Φ - β₃ * Real.sin Θ) • ePhi Φ := by
    have hsplit : cross3 (neelSpherical Θ Φ) (β₂ • e2 + β₃ • e3) =
        β₂ • cross3 (neelSpherical Θ Φ) e2 + β₃ • cross3 (neelSpherical Θ Φ) e3 := by
      apply vec3_ext <;> simp <;> ring
    rw [hsplit, cross3_neelSpherical_e2, cross3_neelSpherical_e3]
    apply vec3_ext <;> simp <;> ring
  rw [hβ, hcross23]
  simp only [mul_zero, zero_smul, sub_zero, neelSpherical_two]
  rw [cross3_neelSpherical_eq_zero_iff]
  have hd1 : dot3 (eTheta Θ Φ) (nDDotSpherical Θ Φ Θ_t Θ_tt Φ_t Φ_tt -
      (nDDotSpherical Θ Φ Θ_x Θ_xx Φ_x Φ_xx + Real.cos Θ • e3) +
      ((-β₂ * Real.cos Φ) • eTheta Θ Φ +
        (β₂ * Real.cos Θ * Real.sin Φ - β₃ * Real.sin Θ) • ePhi Φ) +
      α • nDotSpherical Θ Φ Θ_t Φ_t) =
      Θ_tt - Θ_xx + α * Θ_t + (1 + Φ_x ^ 2 - Φ_t ^ 2) * Real.sin Θ * Real.cos Θ -
        β₂ * Real.cos Φ := by
    simp only [dot3_add_right, dot3_sub_right, dot3_smul_right, dot3_eTheta_nDDotSpherical,
      dot3_eTheta_nDotSpherical, dot3_eTheta_e3, dot3_eTheta_self, dot3_eTheta_ePhi]; ring
  have hd2 : dot3 (ePhi Φ) (nDDotSpherical Θ Φ Θ_t Θ_tt Φ_t Φ_tt -
      (nDDotSpherical Θ Φ Θ_x Θ_xx Φ_x Φ_xx + Real.cos Θ • e3) +
      ((-β₂ * Real.cos Φ) • eTheta Θ Φ +
        (β₂ * Real.cos Θ * Real.sin Φ - β₃ * Real.sin Θ) • ePhi Φ) +
      α • nDotSpherical Θ Φ Θ_t Φ_t) =
      Real.sin Θ * (Φ_tt - Φ_xx + α * Φ_t - β₃) +
        2 * Real.cos Θ * (Θ_t * Φ_t - Θ_x * Φ_x) + β₂ * Real.cos Θ * Real.sin Φ := by
    simp only [dot3_add_right, dot3_sub_right, dot3_smul_right, dot3_ePhi_nDDotSpherical,
      dot3_ePhi_nDotSpherical, dot3_ePhi_e3, dot3_ePhi_eTheta, dot3_ePhi_self]; ring
  rw [hd1, hd2]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

/-- Specialization of `isContinuumSigmaModelSOT_spherical_iff_of_eq` for `β = 1` and
`phat = β₂ • e2 + β₃ • e3`. -/
theorem isContinuumSigmaModelSOT_spherical_p2_p3_iff
    (α β₂ β₃ Θ Φ Θ_t Θ_tt Φ_t Φ_tt Θ_x Θ_xx Φ_x Φ_xx : ℝ) :
    IsContinuumSigmaModelSOT 0 α 1 (β₂ • e2 + β₃ • e3)
      (neelSpherical Θ Φ) (nDotSpherical Θ Φ Θ_t Φ_t)
      (nDDotSpherical Θ Φ Θ_t Θ_tt Φ_t Φ_tt)
      (nDotSpherical Θ Φ Θ_x Φ_x) (nDDotSpherical Θ Φ Θ_x Θ_xx Φ_x Φ_xx) ↔
    (Θ_tt - Θ_xx + α * Θ_t + (1 + Φ_x ^ 2 - Φ_t ^ 2) * Real.sin Θ * Real.cos Θ =
      β₂ * Real.cos Φ) ∧
    (Real.sin Θ * (Φ_tt - Φ_xx + α * Φ_t - β₃) +
        2 * Real.cos Θ * (Θ_t * Φ_t - Θ_x * Φ_x) =
      -β₂ * Real.cos Θ * Real.sin Φ) :=
  isContinuumSigmaModelSOT_spherical_iff_of_eq α 1 β₂ β₃ (β₂ • e2 + β₃ • e3) (one_smul _ _)
    Θ Φ Θ_t Θ_tt Φ_t Φ_tt Θ_x Θ_xx Φ_x Φ_xx

/-- Spherical PDE equivalence for perpendicular spin polarization `p̂ = ê₃`. -/
theorem isContinuumSigmaModelSOT_spherical_e3_iff
    (α β Θ Φ Θ_t Θ_tt Φ_t Φ_tt Θ_x Θ_xx Φ_x Φ_xx : ℝ) :
    IsContinuumSigmaModelSOT 0 α β e3
      (neelSpherical Θ Φ) (nDotSpherical Θ Φ Θ_t Φ_t)
      (nDDotSpherical Θ Φ Θ_t Θ_tt Φ_t Φ_tt)
      (nDotSpherical Θ Φ Θ_x Φ_x) (nDDotSpherical Θ Φ Θ_x Θ_xx Φ_x Φ_xx) ↔
    (Θ_tt - Θ_xx + α * Θ_t + (1 + Φ_x ^ 2 - Φ_t ^ 2) * Real.sin Θ * Real.cos Θ = 0) ∧
    (Real.sin Θ * (Φ_tt - Φ_xx + α * Φ_t - β) +
      2 * Real.cos Θ * (Θ_t * Φ_t - Θ_x * Φ_x) = 0) := by
  simpa using isContinuumSigmaModelSOT_spherical_iff_of_eq α β 0 β e3 (by simp)
    Θ Φ Θ_t Θ_tt Φ_t Φ_tt Θ_x Θ_xx Φ_x Φ_xx

/-- Spherical PDE equivalence for in-plane spin polarization `p̂ = ê₂` in a traveling-wave frame
`ξ = x - v τ` (`\label{eq:ThetaPhi_traveling_spinTorque}`, Eqs. `(9a)`–`(9b)`). -/
theorem isContinuumSigmaModelSOT_spherical_traveling_e2_iff
    (α β v Θ Φ Θ' Θ'' Φ' Φ'' : ℝ) :
    IsContinuumSigmaModelSOT 0 α β e2
      (neelSpherical Θ Φ) (nDotSpherical Θ Φ (-v * Θ') (-v * Φ'))
      (nDDotSpherical Θ Φ (-v * Θ') (v ^ 2 * Θ'') (-v * Φ') (v ^ 2 * Φ''))
      (nDotSpherical Θ Φ Θ' Φ') (nDDotSpherical Θ Φ Θ' Θ'' Φ' Φ'') ↔
    ((1 - v ^ 2) * Θ'' - (1 + (1 - v ^ 2) * Φ' ^ 2) * Real.sin Θ * Real.cos Θ +
      α * v * Θ' = -β * Real.cos Φ) ∧
    ((1 - v ^ 2) * Φ'' * Real.sin Θ + 2 * (1 - v ^ 2) * Θ' * Φ' * Real.cos Θ +
      α * v * Φ' * Real.sin Θ = β * Real.cos Θ * Real.sin Φ) := by
  rw [isContinuumSigmaModelSOT_spherical_iff_of_eq α β β 0 e2 (by simp)]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

/-- For planar Néel configurations (`Φ = 0`), `ê₂ × n'` is parallel to `n`:
`ê₂ × (Θ' ê_Θ) = -Θ' n` (`DWcurrent.tex:236, 503`). -/
theorem cross3_e2_nDotSpherical_phi_zero (Θ Θ' : ℝ) :
    cross3 e2 (nDotSpherical Θ 0 Θ' 0) = (-Θ') • neelSpherical Θ 0 := by
  apply vec3_ext <;> simp

/-- The interfacial DM torque term `n × (ê₂ × n')` vanishes whenever `sin Φ = 0` (and in
particular for planar Néel configurations `Φ = 0`) (`DWcurrent.tex:236, 503`). -/
theorem cross3_neelSpherical_cross3_e2_nDotSpherical_of_sin_eq_zero {Θ Φ : ℝ}
    (hΦ : Real.sin Φ = 0) (Θ' : ℝ) :
    cross3 (neelSpherical Θ Φ) (cross3 e2 (nDotSpherical Θ Φ Θ' 0)) = 0 := by
  rw [cross3_cross3, dot3_neelSpherical_nDotSpherical, zero_smul, zero_sub]
  have hd : dot3 (neelSpherical Θ Φ) e2 = 0 := by simp [dot3_def, hΦ]
  rw [hd, zero_smul, neg_zero]

/-- Interfacial Dzyaloshinskii-Moriya coupling `λ` vanishes identically in the continuum
`σ`-model PDE for planar Néel (`Φ = 0`) configurations with `p̂ = ê₂`
(`DWcurrent.tex:236, 503`). -/
theorem isContinuumSigmaModelSOT_dm_e2_phi_zero_iff
    (lam α β Θ Θ_t Θ_tt Θ_x Θ_xx : ℝ) :
    IsContinuumSigmaModelSOT lam α β e2
      (neelSpherical Θ 0) (nDotSpherical Θ 0 Θ_t 0)
      (nDDotSpherical Θ 0 Θ_t Θ_tt 0 0)
      (nDotSpherical Θ 0 Θ_x 0) (nDDotSpherical Θ 0 Θ_x Θ_xx 0 0) ↔
    IsContinuumSigmaModelSOT 0 α β e2
      (neelSpherical Θ 0) (nDotSpherical Θ 0 Θ_t 0)
      (nDDotSpherical Θ 0 Θ_t Θ_tt 0 0)
      (nDotSpherical Θ 0 Θ_x 0) (nDDotSpherical Θ 0 Θ_x Θ_xx 0 0) := by
  simp only [isContinuumSigmaModelSOT_iff, continuumEffectiveField_def, mul_zero, zero_smul,
    sub_zero]
  rw [cross3_e2_nDotSpherical_phi_zero]
  have heq :
      cross3 (neelSpherical Θ 0)
        (nDDotSpherical Θ 0 Θ_t Θ_tt 0 0 -
          (nDDotSpherical Θ 0 Θ_x Θ_xx 0 0 -
            (2 * lam) • ((-Θ_x) • neelSpherical Θ 0) +
            neelSpherical Θ 0 2 • e3) +
          β • cross3 (neelSpherical Θ 0) e2 + α • nDotSpherical Θ 0 Θ_t 0) =
      cross3 (neelSpherical Θ 0)
        (nDDotSpherical Θ 0 Θ_t Θ_tt 0 0 -
          (nDDotSpherical Θ 0 Θ_x Θ_xx 0 0 +
            neelSpherical Θ 0 2 • e3) +
          β • cross3 (neelSpherical Θ 0) e2 + α • nDotSpherical Θ 0 Θ_t 0) := by
    apply vec3_ext <;> simp only [cross3_zero_apply, cross3_one_apply, cross3_two_apply,
      Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] <;> ring
  rw [heq]

/-! ### Hyperbolic and Gudermannian domain-wall calculus -/

/-- Standard domain-wall polar angle profile `Θ(x) = 2 arctan (exp (σ (x - x₀) / l))`. -/
noncomputable def dwTheta (σ x0 l x : ℝ) : ℝ :=
  2 * Real.arctan (Real.exp (σ * (x - x0) / l))

lemma dwTheta_def (σ x0 l x : ℝ) :
    dwTheta σ x0 l x = 2 * Real.arctan (Real.exp (σ * (x - x0) / l)) := by rw [dwTheta]

/-- Bridge identity `dwTheta σ x₀ l x = gudermannian (σ * (x - x₀) / l) + π / 2`. -/
theorem dwTheta_eq_gudermannian_add_pi_div_two (σ x0 l x : ℝ) :
    dwTheta σ x0 l x = Real.gudermannian (σ * (x - x0) / l) + Real.pi / 2 := by
  rw [dwTheta_def, Real.gudermannian_eq_two_arctan_exp_sub]; ring

theorem dwTheta_mem_Ioo (σ x0 l x : ℝ) : dwTheta σ x0 l x ∈ Set.Ioo 0 Real.pi := by
  rw [dwTheta_eq_gudermannian_add_pi_div_two]
  have h := Real.gudermannian_mem_Ioo (σ * (x - x0) / l)
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

theorem dwTheta_pos (σ x0 l x : ℝ) : 0 < dwTheta σ x0 l x := (dwTheta_mem_Ioo σ x0 l x).1
theorem dwTheta_lt_pi (σ x0 l x : ℝ) : dwTheta σ x0 l x < Real.pi := (dwTheta_mem_Ioo σ x0 l x).2

/-- Domain-wall half-angle tangent formula `\tan(\Theta / 2) = e^{σ(x - x₀)/l}`. -/
theorem tan_dwTheta_div_two {l : ℝ} (_hl : l ≠ 0) (σ x0 x : ℝ) :
    Real.tan (dwTheta σ x0 l x / 2) = Real.exp (σ * (x - x0) / l) := by
  rw [dwTheta_def, show 2 * Real.arctan (Real.exp (σ * (x - x0) / l)) / 2 =
    Real.arctan (Real.exp (σ * (x - x0) / l)) by ring, Real.tan_arctan]

theorem sin_dwTheta (σ x0 l x : ℝ) :
    Real.sin (dwTheta σ x0 l x) = (Real.cosh (σ * (x - x0) / l))⁻¹ := by
  rw [dwTheta_eq_gudermannian_add_pi_div_two, Real.sin_add_pi_div_two, Real.cos_gudermannian]

theorem sin_dwTheta_of_sq_eq_one {σ : ℝ} (hσ : σ ^ 2 = 1) (x0 l x : ℝ) :
    Real.sin (dwTheta σ x0 l x) = (Real.cosh ((x - x0) / l))⁻¹ := by
  rw [sin_dwTheta]
  rcases sq_eq_one_iff.mp hσ with rfl | rfl
  · simp
  · rw [show (-1 : ℝ) * (x - x0) / l = -((x - x0) / l) by ring, Real.cosh_neg]

theorem cos_dwTheta (σ x0 l x : ℝ) :
    Real.cos (dwTheta σ x0 l x) = -Real.tanh (σ * (x - x0) / l) := by
  rw [dwTheta_eq_gudermannian_add_pi_div_two, Real.cos_add_pi_div_two, Real.sin_gudermannian]

theorem cos_dwTheta_of_sq_eq_one {σ : ℝ} (hσ : σ ^ 2 = 1) (x0 l x : ℝ) :
    Real.cos (dwTheta σ x0 l x) = -σ * Real.tanh ((x - x0) / l) := by
  rw [cos_dwTheta]
  rcases sq_eq_one_iff.mp hσ with rfl | rfl
  · simp
  · rw [show (-1 : ℝ) * (x - x0) / l = -((x - x0) / l) by ring, Real.tanh_neg]; ring

theorem cos_two_mul_dwTheta (σ x0 l x : ℝ) :
    Real.cos (2 * dwTheta σ x0 l x) = 1 - 2 * (Real.cosh (σ * (x - x0) / l))⁻¹ ^ 2 := by
  have hsq : Real.sin (dwTheta σ x0 l x) ^ 2 = (Real.cosh (σ * (x - x0) / l))⁻¹ ^ 2 := by
    rw [sin_dwTheta]
  rw [Real.cos_two_mul']; linarith [Real.sin_sq_add_cos_sq (dwTheta σ x0 l x), hsq]

theorem cos_two_mul_dwTheta_of_sq_eq_one {σ : ℝ} (hσ : σ ^ 2 = 1) (x0 l x : ℝ) :
    Real.cos (2 * dwTheta σ x0 l x) = 1 - 2 * (Real.cosh ((x - x0) / l))⁻¹ ^ 2 := by
  have hsq : Real.sin (dwTheta σ x0 l x) ^ 2 = (Real.cosh ((x - x0) / l))⁻¹ ^ 2 := by
    rw [sin_dwTheta_of_sq_eq_one hσ]
  rw [Real.cos_two_mul']; linarith [Real.sin_sq_add_cos_sq (dwTheta σ x0 l x), hsq]

theorem dwTheta_neg_sub_pi_div_two (σ l x : ℝ) :
    dwTheta σ 0 l (-x) - Real.pi / 2 = -(dwTheta σ 0 l x - Real.pi / 2) := by
  rw [dwTheta_eq_gudermannian_add_pi_div_two, dwTheta_eq_gudermannian_add_pi_div_two,
    show σ * (-x - 0) / l = -(σ * (x - 0) / l) by ring, Real.gudermannian_neg]; ring

theorem dwTheta_at_center (σ x0 l : ℝ) : dwTheta σ x0 l x0 = Real.pi / 2 := by
  rw [dwTheta_eq_gudermannian_add_pi_div_two]; simp [Real.gudermannian_zero]

theorem tendsto_dwTheta_atTop {σ l : ℝ} (hσl : 0 < σ / l) (x0 : ℝ) :
    Filter.Tendsto (dwTheta σ x0 l) Filter.atTop (nhds Real.pi) := by
  have harg : Filter.Tendsto (fun x : ℝ ↦ σ * (x - x0) / l) Filter.atTop Filter.atTop := by
    rw [show (fun x : ℝ ↦ σ * (x - x0) / l) = fun x ↦ (σ / l) * (x + -x0) from
      funext fun x ↦ by ring]
    exact (Filter.tendsto_atTop_add_const_right Filter.atTop (-x0)
      Filter.tendsto_id).const_mul_atTop hσl
  have hlim := (Real.tendsto_gudermannian_atTop.mono_right nhdsWithin_le_nhds |>.comp
    harg).add_const (Real.pi / 2)
  rw [show Real.pi / 2 + Real.pi / 2 = Real.pi by ring] at hlim
  rwa [show dwTheta σ x0 l = fun x ↦ Real.gudermannian (σ * (x - x0) / l) + Real.pi / 2 from
    funext (dwTheta_eq_gudermannian_add_pi_div_two σ x0 l)]

theorem tendsto_dwTheta_atBot {σ l : ℝ} (hσl : 0 < σ / l) (x0 : ℝ) :
    Filter.Tendsto (dwTheta σ x0 l) Filter.atBot (nhds 0) := by
  have harg : Filter.Tendsto (fun x : ℝ ↦ σ * (x - x0) / l) Filter.atBot Filter.atBot := by
    rw [show (fun x : ℝ ↦ σ * (x - x0) / l) = fun x ↦ (σ / l) * (x + -x0) from
      funext fun x ↦ by ring]
    exact (Filter.tendsto_atBot_add_const_right Filter.atBot (-x0)
      Filter.tendsto_id).const_mul_atBot hσl
  have hlim := (Real.tendsto_gudermannian_atBot.mono_right nhdsWithin_le_nhds |>.comp
    harg).add_const (Real.pi / 2)
  rw [show -(Real.pi / 2) + Real.pi / 2 = (0 : ℝ) by ring] at hlim
  rwa [show dwTheta σ x0 l = fun x ↦ Real.gudermannian (σ * (x - x0) / l) + Real.pi / 2 from
    funext (dwTheta_eq_gudermannian_add_pi_div_two σ x0 l)]

/-- First derivative of `dwTheta` (`l ≠ 0`):
`HasDerivAt (dwTheta σ x₀ l) ((σ / l) * (cosh (σ * (x - x₀) / l))⁻¹) x`. -/
theorem hasDerivAt_dwTheta {l : ℝ} (_hl : l ≠ 0) (σ x0 x : ℝ) :
    HasDerivAt (dwTheta σ x0 l) ((σ / l) * (Real.cosh (σ * (x - x0) / l))⁻¹) x := by
  have harg : HasDerivAt (fun t : ℝ ↦ σ * (t - x0) / l) (σ / l) x := by
    simpa [mul_div_assoc] using (((hasDerivAt_id x).sub_const x0).const_mul σ).div_const l
  have hadd := ((Real.hasDerivAt_gudermannian (σ * (x - x0) / l)).comp x harg).add_const
    (Real.pi / 2)
  rw [show (fun t ↦ (Real.gudermannian ∘ fun s ↦ σ * (s - x0) / l) t + Real.pi / 2) =
    dwTheta σ x0 l from funext fun t ↦ (dwTheta_eq_gudermannian_add_pi_div_two σ x0 l t).symm]
    at hadd
  convert hadd using 1; ring

theorem deriv_dwTheta {l : ℝ} (hl : l ≠ 0) (σ x0 x : ℝ) :
    deriv (dwTheta σ x0 l) x = (σ / l) * (Real.cosh (σ * (x - x0) / l))⁻¹ :=
  (hasDerivAt_dwTheta hl σ x0 x).deriv

/-- Second derivative of `dwTheta` (`l ≠ 0`):
`HasDerivAt (deriv (dwTheta σ x₀ l)) ((σ² / l²) * sin (dwTheta ...) * cos (dwTheta ...)) x`. -/
theorem hasDerivAt_deriv_dwTheta {l : ℝ} (hl : l ≠ 0) (σ x0 x : ℝ) :
    HasDerivAt (deriv (dwTheta σ x0 l))
      ((σ ^ 2 / l ^ 2) * Real.sin (dwTheta σ x0 l x) * Real.cos (dwTheta σ x0 l x)) x := by
  have harg : HasDerivAt (fun t : ℝ ↦ σ * (t - x0) / l) (σ / l) x := by
    simpa [mul_div_assoc] using (((hasDerivAt_id x).sub_const x0).const_mul σ).div_const l
  have hmul := ((Real.hasDerivAt_inv_cosh (σ * (x - x0) / l)).comp x harg).const_mul (σ / l)
  rw [show (fun y ↦ (σ / l) * ((fun t ↦ (Real.cosh t)⁻¹) ∘ fun t ↦ σ * (t - x0) / l) y) =
    deriv (dwTheta σ x0 l) from funext fun t ↦ (deriv_dwTheta hl σ x0 t).symm] at hmul
  convert hmul using 1; rw [sin_dwTheta, cos_dwTheta]; ring

theorem hasDerivAt_deriv_dwTheta_of_sq_eq_one {σ l : ℝ} (hσ : σ ^ 2 = 1) (hl : l ≠ 0)
    (x0 x : ℝ) :
    HasDerivAt (deriv (dwTheta σ x0 l))
      ((1 / l ^ 2) * Real.sin (dwTheta σ x0 l x) * Real.cos (dwTheta σ x0 l x)) x := by
  simpa [hσ] using hasDerivAt_deriv_dwTheta hl σ x0 x

theorem static_dwTheta_ode {σ : ℝ} (hσ : σ ^ 2 = 1) (x0 x : ℝ) :
    deriv (deriv (dwTheta σ x0 1)) x =
      Real.sin (dwTheta σ x0 1 x) * Real.cos (dwTheta σ x0 1 x) := by
  simpa using (hasDerivAt_deriv_dwTheta_of_sq_eq_one hσ one_ne_zero x0 x).deriv

/-- Static `180°` domain-wall solution of `IsContinuumSigmaModelSOT 0 α 0 phat`
(Section 2, `DWcurrent.tex:216`). -/
theorem isContinuumSigmaModelSOT_static_dwTheta {σ : ℝ} (hσ : σ ^ 2 = 1)
    (α x0 Φ0 x : ℝ) (phat : Vec3) :
    IsContinuumSigmaModelSOT 0 α 0 phat (neelSpherical (dwTheta σ x0 1 x) Φ0) 0 0
      (nDotSpherical (dwTheta σ x0 1 x) Φ0 (deriv (dwTheta σ x0 1) x) 0)
      (nDDotSpherical (dwTheta σ x0 1 x) Φ0 (deriv (dwTheta σ x0 1) x)
        (deriv (deriv (dwTheta σ x0 1)) x) 0 0) := by
  have hmain : IsContinuumSigmaModelSOT 0 α 0 phat
      (neelSpherical (dwTheta σ x0 1 x) Φ0)
      (nDotSpherical (dwTheta σ x0 1 x) Φ0 0 0) (nDDotSpherical (dwTheta σ x0 1 x) Φ0 0 0 0 0)
      (nDotSpherical (dwTheta σ x0 1 x) Φ0 (deriv (dwTheta σ x0 1) x) 0)
      (nDDotSpherical (dwTheta σ x0 1 x) Φ0 (deriv (dwTheta σ x0 1) x)
        (deriv (deriv (dwTheta σ x0 1)) x) 0 0) := by
    rw [isContinuumSigmaModelSOT_spherical_iff_of_eq α 0 0 0 phat (by simp)]
    refine ⟨?_, by simp⟩
    have hode := static_dwTheta_ode hσ x0 x; linarith
  simpa only [nDotSpherical_def, nDDotSpherical_def, zero_smul, mul_zero, zero_add,
    add_zero, sub_zero, zero_pow two_ne_zero, neg_zero] using hmain

/-- Partial-derivative form of the static `180°` domain-wall solution
`n(x, t) = neelSpherical (dwTheta σ x0 1 x) Φ0` of `IsContinuumSigmaModelSOT 0 α 0 phat`
(Section 2, `DWcurrent.tex:216`). -/
theorem isContinuumSigmaModelSOT_static_dwTheta_deriv {σ : ℝ} (hσ : σ ^ 2 = 1)
    (α x0 Φ0 x : ℝ) (phat : Vec3) :
    let n : ℝ → ℝ → Vec3 := fun y _ ↦ neelSpherical (dwTheta σ x0 1 y) Φ0
    IsContinuumSigmaModelSOT 0 α 0 phat (n x 0)
      (deriv (fun t ↦ n x t) 0)
      (deriv (fun t ↦ deriv (fun s ↦ n x s) t) 0)
      (deriv (fun y ↦ n y 0) x)
      (deriv (fun y ↦ deriv (fun z ↦ n z 0) y) x) := by
  intro n
  have hnt : deriv (fun t ↦ n x t) = fun _ ↦ (0 : Vec3) := by
    funext t
    exact deriv_const t (neelSpherical (dwTheta σ x0 1 x) Φ0)
  have hntt : deriv (fun t ↦ deriv (fun s ↦ n x s) t) 0 = 0 := by
    rw [hnt]
    exact deriv_const (0 : ℝ) (0 : Vec3)
  have hnx : deriv (fun y ↦ n y 0) =
      fun y ↦ nDotSpherical (dwTheta σ x0 1 y) Φ0 (deriv (dwTheta σ x0 1) y) 0 := by
    funext y
    have hθ : HasDerivAt (dwTheta σ x0 1) (deriv (dwTheta σ x0 1) y) y := by
      rw [deriv_dwTheta one_ne_zero σ x0 y]
      exact hasDerivAt_dwTheta one_ne_zero σ x0 y
    exact (hasDerivAt_neelSpherical hθ (hasDerivAt_const y Φ0)).deriv
  have hnxx : deriv (fun y ↦ deriv (fun z ↦ n z 0) y) x =
      nDDotSpherical (dwTheta σ x0 1 x) Φ0 (deriv (dwTheta σ x0 1) x)
        (deriv (deriv (dwTheta σ x0 1)) x) 0 0 := by
    rw [hnx]
    have hθ : HasDerivAt (dwTheta σ x0 1) (deriv (dwTheta σ x0 1) x) x := by
      rw [deriv_dwTheta one_ne_zero σ x0 x]
      exact hasDerivAt_dwTheta one_ne_zero σ x0 x
    have hθ' : HasDerivAt (deriv (dwTheta σ x0 1)) (deriv (deriv (dwTheta σ x0 1)) x) x := by
      rw [(hasDerivAt_deriv_dwTheta one_ne_zero σ x0 x).deriv]
      exact hasDerivAt_deriv_dwTheta one_ne_zero σ x0 x
    exact (hasDerivAt_nDotSpherical hθ hθ' (hasDerivAt_const x Φ0)
      (hasDerivAt_const x (0 : ℝ))).deriv
  have hnt0 : deriv (fun t ↦ n x t) 0 = 0 := congrFun hnt 0
  have hnx_x : deriv (fun y ↦ n y 0) x =
      nDotSpherical (dwTheta σ x0 1 x) Φ0 (deriv (dwTheta σ x0 1) x) 0 := congrFun hnx x
  rw [hnt0, hntt, hnx_x, hnxx]
  exact isContinuumSigmaModelSOT_static_dwTheta hσ α x0 Φ0 x phat

/-! ### Standard hyperbolic integrals and integrability -/

theorem integrable_inv_cosh : Integrable (fun x : ℝ ↦ (Real.cosh x)⁻¹) := by
  have hIoi : IntegrableOn (fun x : ℝ ↦ (Real.cosh x)⁻¹) (Set.Ioi 0) :=
    MeasureTheory.integrableOn_Ioi_deriv_of_nonneg'
      (fun x _ ↦ Real.hasDerivAt_gudermannian x)
      (fun x _ ↦ (inv_pos.mpr (Real.cosh_pos x)).le)
      (Real.tendsto_gudermannian_atTop.mono_right nhdsWithin_le_nhds)
  have hIio : IntegrableOn (fun x : ℝ ↦ (Real.cosh x)⁻¹) (Set.Iio 0) := by
    have hp := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (f := fun x : ℝ ↦ (Real.cosh x)⁻¹) (s := Set.Ioi (0 : ℝ))
      (MeasurableEquiv.neg ℝ).measurableEmbedding
    have hpre : ((fun x : ℝ ↦ -x) ⁻¹' Set.Ioi (0 : ℝ)) = Set.Iio 0 := by
      ext x; simp
    have hcomp : IntegrableOn (fun x : ℝ ↦ (Real.cosh (-x))⁻¹) (Set.Iio 0) := by
      rw [← hpre]; exact hp.mpr hIoi
    simpa [Real.cosh_neg] using hcomp
  have hIic : IntegrableOn (fun x : ℝ ↦ (Real.cosh x)⁻¹) (Set.Iic 0) := by
    rw [show Set.Iic (0 : ℝ) = Set.Iio 0 ∪ {0} from Set.Iio_union_right.symm]
    exact hIio.union (MeasureTheory.integrableOn_singleton (hx := by simp))
  rw [← MeasureTheory.integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
  exact hIic.union hIoi

theorem integral_inv_cosh : ∫ x : ℝ, (Real.cosh x)⁻¹ = Real.pi := by
  have h := MeasureTheory.integral_of_hasDerivAt_of_tendsto
    (fun x ↦ Real.hasDerivAt_gudermannian x) integrable_inv_cosh
    (Real.tendsto_gudermannian_atBot.mono_right nhdsWithin_le_nhds)
    (Real.tendsto_gudermannian_atTop.mono_right nhdsWithin_le_nhds)
  linarith

theorem integrable_inv_cosh_div {l : ℝ} (hl : l ≠ 0) :
    Integrable (fun x : ℝ ↦ (Real.cosh (x / l))⁻¹) :=
  integrable_inv_cosh.comp_div hl

theorem integral_inv_cosh_div {l : ℝ} (_hl : l ≠ 0) :
    ∫ x : ℝ, (Real.cosh (x / l))⁻¹ = |l| * Real.pi := by
  rw [MeasureTheory.Measure.integral_comp_div (fun y ↦ (Real.cosh y)⁻¹) l,
    smul_eq_mul, integral_inv_cosh]

theorem integrable_inv_cosh_sq : Integrable (fun x : ℝ ↦ (Real.cosh x)⁻¹ ^ 2) := by
  have hcont : Continuous (fun x : ℝ ↦ (Real.cosh x)⁻¹ ^ 2) :=
    (Real.continuous_cosh.inv₀ fun x ↦ (Real.cosh_pos x).ne').pow 2
  refine integrable_inv_cosh.mono' hcont.aestronglyMeasurable ?_
  filter_upwards with x
  have hle1 : (Real.cosh x)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_cosh x)
  have hnn : 0 ≤ (Real.cosh x)⁻¹ := (inv_pos.mpr (Real.cosh_pos x)).le
  rw [Real.norm_of_nonneg (sq_nonneg _), sq]; exact mul_le_of_le_one_left hnn hle1

theorem integral_inv_cosh_sq : ∫ x : ℝ, (Real.cosh x)⁻¹ ^ 2 = 2 := by
  have hderiv : ∀ x : ℝ, HasDerivAt Real.tanh ((Real.cosh x)⁻¹ ^ 2) x := fun x ↦ by
    simpa [one_div, inv_pow] using Real.hasDerivAt_tanh x
  have h := MeasureTheory.integral_of_hasDerivAt_of_tendsto hderiv integrable_inv_cosh_sq
    Real.tendsto_tanh_atBot Real.tendsto_tanh_atTop
  linarith

theorem integrable_inv_cosh_sq_div {l : ℝ} (hl : l ≠ 0) :
    Integrable (fun x : ℝ ↦ (Real.cosh (x / l))⁻¹ ^ 2) :=
  integrable_inv_cosh_sq.comp_div hl

theorem integral_inv_cosh_sq_div {l : ℝ} (_hl : l ≠ 0) :
    ∫ x : ℝ, (Real.cosh (x / l))⁻¹ ^ 2 = 2 * |l| := by
  rw [MeasureTheory.Measure.integral_comp_div (fun y ↦ (Real.cosh y)⁻¹ ^ 2) l,
    smul_eq_mul, integral_inv_cosh_sq]; ring

theorem integrable_tanh_mul_inv_cosh :
    Integrable (fun x : ℝ ↦ Real.tanh x * (Real.cosh x)⁻¹) := by
  have hcont : Continuous (fun x : ℝ ↦ Real.tanh x * (Real.cosh x)⁻¹) :=
    Real.continuous_tanh.mul (Real.continuous_cosh.inv₀ fun x ↦ (Real.cosh_pos x).ne')
  refine integrable_inv_cosh.mono' hcont.aestronglyMeasurable ?_
  filter_upwards with x
  have hpos : 0 < (Real.cosh x)⁻¹ := inv_pos.mpr (Real.cosh_pos x)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos hpos]
  exact mul_le_of_le_one_left hpos.le (Real.abs_tanh_lt_one x).le

theorem integral_tanh_mul_inv_cosh : ∫ x : ℝ, Real.tanh x * (Real.cosh x)⁻¹ = 0 := by
  have hderiv : ∀ x : ℝ, HasDerivAt (fun y ↦ -(Real.cosh y)⁻¹)
      (Real.tanh x * (Real.cosh x)⁻¹) x := fun x ↦ by
    convert (Real.hasDerivAt_inv_cosh x).neg using 1; ring
  have htop : Filter.Tendsto (fun y : ℝ ↦ -(Real.cosh y)⁻¹) Filter.atTop (nhds 0) := by
    simpa using (tendsto_inv_atTop_zero.comp Real.tendsto_cosh_atTop).neg
  have hbot : Filter.Tendsto (fun y : ℝ ↦ -(Real.cosh y)⁻¹) Filter.atBot (nhds 0) := by
    simpa using (tendsto_inv_atTop_zero.comp Real.tendsto_cosh_atBot).neg
  simpa using MeasureTheory.integral_of_hasDerivAt_of_tendsto hderiv
    integrable_tanh_mul_inv_cosh hbot htop

theorem integrable_tanh_mul_inv_cosh_div {l : ℝ} (hl : l ≠ 0) :
    Integrable (fun x : ℝ ↦ Real.tanh (x / l) * (Real.cosh (x / l))⁻¹) :=
  integrable_tanh_mul_inv_cosh.comp_div hl

theorem integral_tanh_mul_inv_cosh_div {l : ℝ} (_hl : l ≠ 0) :
    ∫ x : ℝ, Real.tanh (x / l) * (Real.cosh (x / l))⁻¹ = 0 := by
  rw [MeasureTheory.Measure.integral_comp_div (fun y ↦ Real.tanh y * (Real.cosh y)⁻¹) l,
    integral_tanh_mul_inv_cosh, smul_zero]

theorem integrableOn_tanh_mul_inv_cosh_div_Ioi {l : ℝ} (hl : l ≠ 0) :
    IntegrableOn (fun x : ℝ ↦ Real.tanh (x / l) * (Real.cosh (x / l))⁻¹) (Set.Ioi 0) :=
  (integrable_tanh_mul_inv_cosh_div hl).integrableOn

theorem integral_Ioi_tanh_mul_inv_cosh_div {l : ℝ} (hl : 0 < l) :
    ∫ x in Set.Ioi (0 : ℝ), Real.tanh (x / l) * (Real.cosh (x / l))⁻¹ = l := by
  have hderiv : ∀ x ∈ Set.Ici (0 : ℝ),
      HasDerivAt (fun y : ℝ ↦ -l * (Real.cosh (y / l))⁻¹)
        (Real.tanh (x / l) * (Real.cosh (x / l))⁻¹) x := by
    intro x _
    have hdiv : HasDerivAt (fun y : ℝ ↦ y / l) (1 / l) x := (hasDerivAt_id x).div_const l
    have hmul := ((Real.hasDerivAt_inv_cosh (x / l)).comp x hdiv).const_mul (-l)
    rw [show (fun y ↦ -l * ((fun t ↦ (Real.cosh t)⁻¹) ∘ fun y ↦ y / l) y) =
      fun y ↦ -l * (Real.cosh (y / l))⁻¹ from rfl] at hmul
    convert hmul using 1; field_simp [hl.ne']
  have hnn : ∀ x ∈ Set.Ioi (0 : ℝ), 0 ≤ Real.tanh (x / l) * (Real.cosh (x / l))⁻¹ :=
    fun x hx ↦ mul_nonneg (Real.tanh_nonneg (div_pos hx hl).le)
      (inv_pos.mpr (Real.cosh_pos _)).le
  have htop : Filter.Tendsto (fun y : ℝ ↦ -l * (Real.cosh (y / l))⁻¹)
      Filter.atTop (nhds 0) := by
    have hinv : Filter.Tendsto (fun y : ℝ ↦ (Real.cosh (y / l))⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp
        (Real.tendsto_cosh_atTop.comp (Filter.tendsto_id.atTop_div_const hl))
    simpa using hinv.const_mul (-l)
  simpa using MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnn htop

/-! ### Static discrete antiferromagnetic Néel chain non-vacuity witness -/

/-- Alternating static antiferromagnetic Néel spin chain `S_i = ((-1)^i s) ê₃` of length `s`. -/
def neelChain (s : ℝ) (N : ℕ) (i : Fin (N + 1)) : Vec3 :=
  (((-1 : ℝ) ^ i.1) * s) • e3

lemma neelChain_def (s : ℝ) (N : ℕ) (i : Fin (N + 1)) :
    neelChain s N i = (((-1 : ℝ) ^ i.1) * s) • e3 := by rw [neelChain]

theorem dot3_neelChain_self (s : ℝ) (N : ℕ) (i : Fin (N + 1)) :
    dot3 (neelChain s N i) (neelChain s N i) = s ^ 2 := by
  rw [neelChain_def]
  simp only [dot3_def, Pi.smul_apply, smul_eq_mul, e3_zero, e3_one, e3_two, mul_zero,
    add_zero, zero_add, mul_one]
  have hsq : ((-1 : ℝ) ^ i.1) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  nlinarith

theorem discreteEffectiveField_neelChain (J D K s : ℝ) {N : ℕ} (i : Fin (N + 1))
    (h0 : 0 < i.1) (hN : i.1 < N) :
    discreteEffectiveField J D K (neelChain s N) i h0 hN =
      ((2 * J + K) * ((-1 : ℝ) ^ i.1 * s)) • e3 := by
  rw [discreteEffectiveField_def]
  have hm : (-1 : ℝ) ^ (i.1 - 1) = -((-1 : ℝ) ^ i.1) := by
    have hi : i.1 = (i.1 - 1) + 1 := by omega
    conv_rhs => rw [hi, pow_succ]
    ring
  have hp : (-1 : ℝ) ^ (i.1 + 1) = -((-1 : ℝ) ^ i.1) := by rw [pow_succ]; ring
  have hdiff : neelChain s N ⟨i.1 + 1, by omega⟩ - neelChain s N ⟨i.1 - 1, by omega⟩ = 0 := by
    apply vec3_ext <;> simp [neelChain_def, hm, hp]
  rw [hdiff]
  simp only [neelChain_def, Pi.smul_apply, smul_eq_mul, e3_two, mul_one]
  apply vec3_ext <;> simp [hm, hp]; ring

/-- Every interior site of the static Néel chain satisfies `IsDiscreteLLGSOT` for arbitrary `D` and
`p̂ = ê₃`. -/
theorem isDiscreteLLGSOT_neelChain (J D K s αt βt : ℝ) {N : ℕ} (i : Fin (N + 1))
    (h0 : 0 < i.1) (hN : i.1 < N) (t : ℝ) :
    IsDiscreteLLGSOT αt βt e3 (fun _ ↦ neelChain s N i)
      (fun _ ↦ discreteEffectiveField J D K (neelChain s N) i h0 hN) t := by
  rw [isDiscreteLLGSOT_iff]
  refine ⟨0, hasDerivAt_const t (neelChain s N i), ?_⟩
  rw [discreteEffectiveField_neelChain, neelChain_def]
  apply vec3_ext <;> simp

/-- Non-vacuity witness for `IsDiscreteLLGSOT` with strictly positive exchange `J > 0`,
Dzyaloshinskii-Moriya coupling `D > 0`, anisotropy `K > 0`, spin length `s > 0`, nonzero
damping/torque `αt, βt ≠ 0`, and `p̂ = ê₃` (Section 2, line 160). -/
theorem nonvacuity_isDiscreteLLGSOT :
    ∃ (J D K s αt βt : ℝ) (N : ℕ) (S : Fin (N + 1) → Vec3),
      0 < J ∧ 0 < D ∧ 0 < K ∧ 0 < s ∧ αt ≠ 0 ∧ βt ≠ 0 ∧
      (∀ i, dot3 (S i) (S i) = s ^ 2) ∧
      (∃ i : Fin (N + 1), 0 < i.1 ∧ i.1 < N) ∧
      ∀ (i : Fin (N + 1)) (h0 : 0 < i.1) (hN : i.1 < N) (t : ℝ),
        IsDiscreteLLGSOT αt βt e3 (fun _ ↦ S i)
          (fun _ ↦ discreteEffectiveField J D K S i h0 hN) t := by
  refine ⟨1, 1, 1, 1, 1, 1, 2, neelChain 1 2, one_pos, one_pos, one_pos, one_pos,
    one_ne_zero, one_ne_zero, fun i ↦ dot3_neelChain_self 1 2 i,
    ⟨⟨1, by omega⟩, by decide, by decide⟩,
    fun i h0 hN t ↦ isDiscreteLLGSOT_neelChain 1 1 1 1 1 1 i h0 hN t⟩

end Papers.arxiv_2509_22241
