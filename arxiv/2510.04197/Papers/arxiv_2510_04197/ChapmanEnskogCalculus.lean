module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. M. Strässle, S. A. Hosseini, I. V.
   Karlin, "Consistent kinetic modeling of compressible flows with variable Prandtl numbers:
   Double-distribution quasi-equilibrium approach", arXiv:2510.04197 (v2),
   https://arxiv.org/abs/2510.04197v2, DOI: https://doi.org/10.1103/jgwb-6493. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Papers.arxiv_2510_04197.Model

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Chapman--Enskog Nondimensionalization and Two-Time Spacetime Calculus

Formalization of the Chapman--Enskog nondimensionalization (`ceKnudsen`, `ceMach`, `ceCharTime`,
`ceScaling`, `ceSoundSpeed`), two-scale time and spatial differential operators (`dt1`, `dt2`,
`dxCoord`, `gradScalar`, `divVec`, `divTensor`, `dirDeriv`, `advectVec`), calculus product/sum
laws, and the two-scale time-derivative chain rule from Appendix B of
Strässle, Hosseini, and Karlin (`_main.tex`, `arXiv:2510.04197v2`,
lines 1680--1745; nondimensionalization/rescaling lines 1692--1731; `\label{eq:expansion_time}`
lines 1742--1745).
-/

public section
noncomputable section

open Filter
open scoped InnerProductSpace RealInnerProductSpace Topology

namespace Papers.arxiv_2510_04197

/-! ### 1. Nondimensionalization and two-time spacetime calculus -/

/-- Knudsen number `Kn = τ * c_s / L` (`_main.tex:1711`). -/
def ceKnudsen (τ cs L : ℝ) : ℝ := τ * cs / L
theorem ceKnudsen_def : ceKnudsen = fun τ cs L ↦ τ * cs / L := by
  ext τ cs L; exact ceKnudsen.eq_1 τ cs L
@[simp, grind =] theorem ceKnudsen_apply (τ cs L : ℝ) : ceKnudsen τ cs L = τ * cs / L :=
  ceKnudsen.eq_1 τ cs L

/-- Mach number `Ma = U / c_s` (`_main.tex:1712`). -/
def ceMach (U cs : ℝ) : ℝ := U / cs
theorem ceMach_def : ceMach = fun U cs ↦ U / cs := by ext U cs; exact ceMach.eq_1 U cs
@[simp, grind =] theorem ceMach_apply (U cs : ℝ) : ceMach U cs = U / cs := ceMach.eq_1 U cs

/-- Characteristic flow time `T = L / U` (`_main.tex:1696`). -/
def ceCharTime (L U : ℝ) : ℝ := L / U
theorem ceCharTime_def : ceCharTime = fun L U ↦ L / U := by ext L U; exact ceCharTime.eq_1 L U
@[simp, grind =] theorem ceCharTime_apply (L U : ℝ) : ceCharTime L U = L / U :=
  ceCharTime.eq_1 L U

/-- Hydrodynamic time-scale ratio `τ * U / L = τ / T` (`_main.tex:1711-1716`). -/
def ceScaling (U τ L : ℝ) : ℝ := τ * U / L
theorem ceScaling_def : ceScaling = fun U τ L ↦ τ * U / L := by
  ext U τ L; exact ceScaling.eq_1 U τ L
@[simp, grind =] theorem ceScaling_apply (U τ L : ℝ) : ceScaling U τ L = τ * U / L :=
  ceScaling.eq_1 U τ L

/-- Ideal-gas speed of sound `c_s = √(γ * R * T)` (`_main.tex:1698`). -/
def ceSoundSpeed (R Cᵥ T : ℝ) : ℝ := Real.sqrt (adiabaticExp R Cᵥ * R * T)
theorem ceSoundSpeed_def :
    ceSoundSpeed = fun R Cᵥ T ↦ Real.sqrt (adiabaticExp R Cᵥ * R * T) := by
  ext R Cᵥ T; exact ceSoundSpeed.eq_1 R Cᵥ T
@[simp, grind =] theorem ceSoundSpeed_apply (R Cᵥ T : ℝ) :
    ceSoundSpeed R Cᵥ T = Real.sqrt (adiabaticExp R Cᵥ * R * T) := ceSoundSpeed.eq_1 R Cᵥ T

/-- Product identity `Ma * Kn = τ * U / L` for `c_s ≠ 0` (`_main.tex:1711-1716`). -/
theorem ceMach_mul_ceKnudsen {U τ cs L : ℝ} (hcs : cs ≠ 0) :
    ceMach U cs * ceKnudsen τ cs L = ceScaling U τ L := by
  rw [ceMach_apply, ceKnudsen_apply, ceScaling_apply]; field_simp [hcs]

/-- Characteristic-time form `Ma * Kn = τ / T` for `c_s ≠ 0`, `U ≠ 0`, `L ≠ 0`
(`_main.tex:1696, 1711-1716`). -/
theorem ceMach_mul_ceKnudsen_eq_div_charTime {U τ cs L : ℝ} (hcs : cs ≠ 0) (hU : U ≠ 0)
    (hL : L ≠ 0) : ceMach U cs * ceKnudsen τ cs L = τ / ceCharTime L U := by
  rw [ceMach_mul_ceKnudsen hcs, ceScaling_apply, ceCharTime_apply]; field_simp [hU, hL]

section Operators
variable {d : ℕ}
section VectorValued
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Fast time derivative `∂_{t₁} F(t₁, t₂, x)`. -/
def dt1 (F : ℝ × ℝ × EuclideanSpace ℝ (Fin d) → E) (t₁ t₂ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : E := deriv (fun s ↦ F (s, t₂, x)) t₁
theorem dt1_def (F : ℝ × ℝ × EuclideanSpace ℝ (Fin d) → E) :
    dt1 F = fun t₁ t₂ x ↦ deriv (fun s ↦ F (s, t₂, x)) t₁ := by
  ext t₁ t₂ x; exact dt1.eq_1 F t₁ t₂ x
@[simp, grind =] theorem dt1_apply (F : ℝ × ℝ × EuclideanSpace ℝ (Fin d) → E) (t₁ t₂ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : dt1 F t₁ t₂ x = deriv (fun s ↦ F (s, t₂, x)) t₁ :=
  dt1.eq_1 F t₁ t₂ x

/-- Slow time derivative `∂_{t₂} F(t₁, t₂, x)`. -/
def dt2 (F : ℝ × ℝ × EuclideanSpace ℝ (Fin d) → E) (t₁ t₂ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : E := deriv (fun s ↦ F (t₁, s, x)) t₂
theorem dt2_def (F : ℝ × ℝ × EuclideanSpace ℝ (Fin d) → E) :
    dt2 F = fun t₁ t₂ x ↦ deriv (fun s ↦ F (t₁, s, x)) t₂ := by
  ext t₁ t₂ x; exact dt2.eq_1 F t₁ t₂ x
@[simp, grind =] theorem dt2_apply (F : ℝ × ℝ × EuclideanSpace ℝ (Fin d) → E) (t₁ t₂ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : dt2 F t₁ t₂ x = deriv (fun s ↦ F (t₁, s, x)) t₂ :=
  dt2.eq_1 F t₁ t₂ x

/-- Spatial coordinate derivative `∂_{x_α} F(t₁, t₂, x)`. -/
def dxCoord (α : Fin d) (F : ℝ × ℝ × EuclideanSpace ℝ (Fin d) → E) (t₁ t₂ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : E :=
  fderiv ℝ (fun y ↦ F (t₁, t₂, y)) x (EuclideanSpace.single α (1 : ℝ))
theorem dxCoord_def (α : Fin d) (F : ℝ × ℝ × EuclideanSpace ℝ (Fin d) → E) :
    dxCoord α F = fun t₁ t₂ x ↦
      fderiv ℝ (fun y ↦ F (t₁, t₂, y)) x (EuclideanSpace.single α (1 : ℝ)) := by
  ext t₁ t₂ x; exact dxCoord.eq_1 α F t₁ t₂ x
@[simp, grind =] theorem dxCoord_apply (α : Fin d)
    (F : ℝ × ℝ × EuclideanSpace ℝ (Fin d) → E) (t₁ t₂ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    dxCoord α F t₁ t₂ x =
      fderiv ℝ (fun y ↦ F (t₁, t₂, y)) x (EuclideanSpace.single α (1 : ℝ)) :=
  dxCoord.eq_1 α F t₁ t₂ x
end VectorValued

/-- Spatial gradient `∇ F(t₁, t₂, x)` of a scalar field `F`. -/
def gradScalar (F : ℝ × ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (t₁ t₂ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun α ↦ dxCoord α F t₁ t₂ x
theorem gradScalar_def (F : ℝ × ℝ × EuclideanSpace ℝ (Fin d) → ℝ) :
    gradScalar F = fun t₁ t₂ x ↦ WithLp.toLp 2 fun α ↦ dxCoord α F t₁ t₂ x :=
  funext fun t₁ ↦ funext fun t₂ ↦ funext fun x ↦ gradScalar.eq_1 F t₁ t₂ x
@[simp, grind =] theorem gradScalar_apply (F : ℝ × ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (t₁ t₂ : ℝ) (x : EuclideanSpace ℝ (Fin d)) (α : Fin d) :
    gradScalar F t₁ t₂ x α = dxCoord α F t₁ t₂ x := by rw [gradScalar.eq_1]

/-- Spatial divergence `∇ · V = ∑ α, ∂_α V_α` of a vector field `V`. -/
def divVec (V : ℝ × ℝ × EuclideanSpace ℝ (Fin d) → Fin d → ℝ) (t₁ t₂ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ := ∑ α : Fin d, dxCoord α (fun z ↦ V z α) t₁ t₂ x
theorem divVec_def (V : ℝ × ℝ × EuclideanSpace ℝ (Fin d) → Fin d → ℝ) :
    divVec V = fun t₁ t₂ x ↦ ∑ α : Fin d, dxCoord α (fun z ↦ V z α) t₁ t₂ x := by
  ext t₁ t₂ x; exact divVec.eq_1 V t₁ t₂ x
@[simp, grind =] theorem divVec_apply (V : ℝ × ℝ × EuclideanSpace ℝ (Fin d) → Fin d → ℝ)
    (t₁ t₂ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    divVec V t₁ t₂ x = ∑ α : Fin d, dxCoord α (fun z ↦ V z α) t₁ t₂ x := divVec.eq_1 V t₁ t₂ x

/-- Row-wise divergence `(∇ · A)_β = ∑ α, ∂_α A_{αβ}` of a rank-2 tensor field `A`. -/
def divTensor (A : ℝ × ℝ × EuclideanSpace ℝ (Fin d) → Fin d → Fin d → ℝ) (t₁ t₂ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun β ↦ ∑ α : Fin d, dxCoord α (fun z ↦ A z α β) t₁ t₂ x
theorem divTensor_def (A : ℝ × ℝ × EuclideanSpace ℝ (Fin d) → Fin d → Fin d → ℝ) :
    divTensor A = fun t₁ t₂ x ↦
      WithLp.toLp 2 fun β ↦ ∑ α : Fin d, dxCoord α (fun z ↦ A z α β) t₁ t₂ x :=
  funext fun t₁ ↦ funext fun t₂ ↦ funext fun x ↦ divTensor.eq_1 A t₁ t₂ x
@[simp, grind =] theorem divTensor_apply
    (A : ℝ × ℝ × EuclideanSpace ℝ (Fin d) → Fin d → Fin d → ℝ) (t₁ t₂ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (β : Fin d) :
    divTensor A t₁ t₂ x β = ∑ α : Fin d, dxCoord α (fun z ↦ A z α β) t₁ t₂ x := by
  rw [divTensor.eq_1]

/-- Directional derivative `u · ∇ F = ∑ α, u_α ∂_α F` of a scalar field `F`. -/
def dirDeriv (u : EuclideanSpace ℝ (Fin d)) (F : ℝ × ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (t₁ t₂ : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ := ∑ α : Fin d, u α * dxCoord α F t₁ t₂ x
theorem dirDeriv_def (u : EuclideanSpace ℝ (Fin d))
    (F : ℝ × ℝ × EuclideanSpace ℝ (Fin d) → ℝ) :
    dirDeriv u F = fun t₁ t₂ x ↦ ∑ α : Fin d, u α * dxCoord α F t₁ t₂ x := by
  ext t₁ t₂ x; exact dirDeriv.eq_1 u F t₁ t₂ x
@[simp, grind =] theorem dirDeriv_apply (u : EuclideanSpace ℝ (Fin d))
    (F : ℝ × ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (t₁ t₂ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    dirDeriv u F t₁ t₂ x = ∑ α : Fin d, u α * dxCoord α F t₁ t₂ x := dirDeriv.eq_1 u F t₁ t₂ x
theorem dirDeriv_eq_inner (u : EuclideanSpace ℝ (Fin d))
    (F : ℝ × ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (t₁ t₂ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    dirDeriv u F t₁ t₂ x = ⟪u, gradScalar F t₁ t₂ x⟫_ℝ := by
  rw [dirDeriv_apply, PiLp.inner_apply]; refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [gradScalar_apply, RCLike.inner_apply, conj_trivial, mul_comm]

/-- Advective vector derivative `(u · ∇ w)_β = ∑ α, u_α ∂_α w_β`. -/
def advectVec (u : EuclideanSpace ℝ (Fin d))
    (w : ℝ × ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (t₁ t₂ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun β ↦ ∑ α : Fin d, u α * dxCoord α (fun z ↦ w z β) t₁ t₂ x
theorem advectVec_def (u : EuclideanSpace ℝ (Fin d))
    (w : ℝ × ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    advectVec u w = fun t₁ t₂ x ↦
      WithLp.toLp 2 fun β ↦ ∑ α : Fin d, u α * dxCoord α (fun z ↦ w z β) t₁ t₂ x :=
  funext fun t₁ ↦ funext fun t₂ ↦ funext fun x ↦ advectVec.eq_1 u w t₁ t₂ x
@[simp, grind =] theorem advectVec_apply (u : EuclideanSpace ℝ (Fin d))
    (w : ℝ × ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (t₁ t₂ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (β : Fin d) :
    advectVec u w t₁ t₂ x β = ∑ α : Fin d, u α * dxCoord α (fun z ↦ w z β) t₁ t₂ x := by
  rw [advectVec.eq_1]
end Operators

section CalculusRules
variable {d : ℕ} {t₁ t₂ : ℝ} {x : EuclideanSpace ℝ (Fin d)}
section GeneralCodomain
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F G : ℝ × ℝ × EuclideanSpace ℝ (Fin d) → E}
theorem dt1_congr_nhds (h : (fun s ↦ F (s, t₂, x)) =ᶠ[𝓝 t₁] fun s ↦ G (s, t₂, x)) :
    dt1 F t₁ t₂ x = dt1 G t₁ t₂ x := by rw [dt1_apply, dt1_apply]; exact h.deriv_eq
theorem dt1_congr (h : ∀ s, F (s, t₂, x) = G (s, t₂, x)) :
    dt1 F t₁ t₂ x = dt1 G t₁ t₂ x := dt1_congr_nhds (Eventually.of_forall h)
theorem dt2_congr_nhds (h : (fun s ↦ F (t₁, s, x)) =ᶠ[𝓝 t₂] fun s ↦ G (t₁, s, x)) :
    dt2 F t₁ t₂ x = dt2 G t₁ t₂ x := by rw [dt2_apply, dt2_apply]; exact h.deriv_eq
theorem dt2_congr (h : ∀ s, F (t₁, s, x) = G (t₁, s, x)) :
    dt2 F t₁ t₂ x = dt2 G t₁ t₂ x := dt2_congr_nhds (Eventually.of_forall h)
theorem dxCoord_congr_nhds (α : Fin d)
    (h : (fun y ↦ F (t₁, t₂, y)) =ᶠ[𝓝 x] fun y ↦ G (t₁, t₂, y)) :
    dxCoord α F t₁ t₂ x = dxCoord α G t₁ t₂ x := by rw [dxCoord_apply, dxCoord_apply, h.fderiv_eq]
theorem dxCoord_congr (α : Fin d) (h : ∀ y, F (t₁, t₂, y) = G (t₁, t₂, y)) :
    dxCoord α F t₁ t₂ x = dxCoord α G t₁ t₂ x := dxCoord_congr_nhds α (Eventually.of_forall h)
end GeneralCodomain

theorem dt1_const (c : ℝ) (t₁ t₂ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    dt1 (fun _ ↦ c) t₁ t₂ x = 0 := by rw [dt1_apply]; exact deriv_const t₁ c
theorem dt2_const (c : ℝ) (t₁ t₂ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    dt2 (fun _ ↦ c) t₁ t₂ x = 0 := by rw [dt2_apply]; exact deriv_const t₂ c
theorem dxCoord_const (α : Fin d) (c : ℝ) (t₁ t₂ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    dxCoord α (fun _ ↦ c) t₁ t₂ x = 0 := by rw [dxCoord_apply, fderiv_const_apply, zero_apply]

section ScalarRules
variable {F G : ℝ × ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
theorem dt1_add (hF : DifferentiableAt ℝ (fun s ↦ F (s, t₂, x)) t₁)
    (hG : DifferentiableAt ℝ (fun s ↦ G (s, t₂, x)) t₁) :
    dt1 (fun z ↦ F z + G z) t₁ t₂ x = dt1 F t₁ t₂ x + dt1 G t₁ t₂ x := by
  simpa only [dt1_apply] using deriv_fun_add hF hG
theorem dt1_sub (hF : DifferentiableAt ℝ (fun s ↦ F (s, t₂, x)) t₁)
    (hG : DifferentiableAt ℝ (fun s ↦ G (s, t₂, x)) t₁) :
    dt1 (fun z ↦ F z - G z) t₁ t₂ x = dt1 F t₁ t₂ x - dt1 G t₁ t₂ x := by
  simpa only [dt1_apply] using deriv_fun_sub hF hG
theorem dt1_const_mul (c : ℝ) (hF : DifferentiableAt ℝ (fun s ↦ F (s, t₂, x)) t₁) :
    dt1 (fun z ↦ c * F z) t₁ t₂ x = c * dt1 F t₁ t₂ x := by
  simpa only [dt1_apply] using deriv_const_mul c hF
theorem dt1_mul (hF : DifferentiableAt ℝ (fun s ↦ F (s, t₂, x)) t₁)
    (hG : DifferentiableAt ℝ (fun s ↦ G (s, t₂, x)) t₁) : dt1 (fun z ↦ F z * G z) t₁ t₂ x =
      dt1 F t₁ t₂ x * G (t₁, t₂, x) + F (t₁, t₂, x) * dt1 G t₁ t₂ x := by
  simpa only [dt1_apply] using deriv_fun_mul hF hG
theorem dt1_sum {ι : Type*} (s : Finset ι) {H : ι → ℝ × ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hH : ∀ i ∈ s, DifferentiableAt ℝ (fun r ↦ H i (r, t₂, x)) t₁) :
    dt1 (fun z ↦ ∑ i ∈ s, H i z) t₁ t₂ x = ∑ i ∈ s, dt1 (H i) t₁ t₂ x := by
  rw [dt1_apply, show (fun r ↦ ∑ i ∈ s, H i (r, t₂, x)) = ∑ i ∈ s, fun r ↦ H i (r, t₂, x)
      from funext fun r ↦ by simp, deriv_sum hH]
  simp only [dt1_apply]
theorem dt2_add (hF : DifferentiableAt ℝ (fun s ↦ F (t₁, s, x)) t₂)
    (hG : DifferentiableAt ℝ (fun s ↦ G (t₁, s, x)) t₂) :
    dt2 (fun z ↦ F z + G z) t₁ t₂ x = dt2 F t₁ t₂ x + dt2 G t₁ t₂ x := by
  simpa only [dt2_apply] using deriv_fun_add hF hG
theorem dt2_sub (hF : DifferentiableAt ℝ (fun s ↦ F (t₁, s, x)) t₂)
    (hG : DifferentiableAt ℝ (fun s ↦ G (t₁, s, x)) t₂) :
    dt2 (fun z ↦ F z - G z) t₁ t₂ x = dt2 F t₁ t₂ x - dt2 G t₁ t₂ x := by
  simpa only [dt2_apply] using deriv_fun_sub hF hG
theorem dt2_const_mul (c : ℝ) (hF : DifferentiableAt ℝ (fun s ↦ F (t₁, s, x)) t₂) :
    dt2 (fun z ↦ c * F z) t₁ t₂ x = c * dt2 F t₁ t₂ x := by
  simpa only [dt2_apply] using deriv_const_mul c hF
theorem dt2_mul (hF : DifferentiableAt ℝ (fun s ↦ F (t₁, s, x)) t₂)
    (hG : DifferentiableAt ℝ (fun s ↦ G (t₁, s, x)) t₂) : dt2 (fun z ↦ F z * G z) t₁ t₂ x =
      dt2 F t₁ t₂ x * G (t₁, t₂, x) + F (t₁, t₂, x) * dt2 G t₁ t₂ x := by
  simpa only [dt2_apply] using deriv_fun_mul hF hG
theorem dt2_sum {ι : Type*} (s : Finset ι) {H : ι → ℝ × ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hH : ∀ i ∈ s, DifferentiableAt ℝ (fun r ↦ H i (t₁, r, x)) t₂) :
    dt2 (fun z ↦ ∑ i ∈ s, H i z) t₁ t₂ x = ∑ i ∈ s, dt2 (H i) t₁ t₂ x := by
  rw [dt2_apply, show (fun r ↦ ∑ i ∈ s, H i (t₁, r, x)) = ∑ i ∈ s, fun r ↦ H i (t₁, r, x)
      from funext fun r ↦ by simp, deriv_sum hH]
  simp only [dt2_apply]
theorem dxCoord_add (α : Fin d) (hF : DifferentiableAt ℝ (fun y ↦ F (t₁, t₂, y)) x)
    (hG : DifferentiableAt ℝ (fun y ↦ G (t₁, t₂, y)) x) :
    dxCoord α (fun z ↦ F z + G z) t₁ t₂ x = dxCoord α F t₁ t₂ x + dxCoord α G t₁ t₂ x := by
  rw [dxCoord_apply, dxCoord_apply, dxCoord_apply, fderiv_fun_add hF hG, add_apply]
theorem dxCoord_sub (α : Fin d) (hF : DifferentiableAt ℝ (fun y ↦ F (t₁, t₂, y)) x)
    (hG : DifferentiableAt ℝ (fun y ↦ G (t₁, t₂, y)) x) :
    dxCoord α (fun z ↦ F z - G z) t₁ t₂ x = dxCoord α F t₁ t₂ x - dxCoord α G t₁ t₂ x := by
  rw [dxCoord_apply, dxCoord_apply, dxCoord_apply, fderiv_fun_sub hF hG, sub_apply]
theorem dxCoord_const_mul (α : Fin d) (c : ℝ)
    (hF : DifferentiableAt ℝ (fun y ↦ F (t₁, t₂, y)) x) :
    dxCoord α (fun z ↦ c * F z) t₁ t₂ x = c * dxCoord α F t₁ t₂ x := by
  rw [dxCoord_apply, dxCoord_apply, fderiv_const_mul hF, smul_apply, smul_eq_mul]
theorem dxCoord_mul (α : Fin d) (hF : DifferentiableAt ℝ (fun y ↦ F (t₁, t₂, y)) x)
    (hG : DifferentiableAt ℝ (fun y ↦ G (t₁, t₂, y)) x) :
    dxCoord α (fun z ↦ F z * G z) t₁ t₂ x =
      G (t₁, t₂, x) * dxCoord α F t₁ t₂ x + F (t₁, t₂, x) * dxCoord α G t₁ t₂ x := by
  rw [dxCoord_apply, dxCoord_apply, dxCoord_apply, fderiv_fun_mul hF hG,
    add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, add_comm]
theorem dxCoord_sum (α : Fin d) {ι : Type*} (s : Finset ι)
    {H : ι → ℝ × ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hH : ∀ i ∈ s, DifferentiableAt ℝ (fun y ↦ H i (t₁, t₂, y)) x) :
    dxCoord α (fun z ↦ ∑ i ∈ s, H i z) t₁ t₂ x = ∑ i ∈ s, dxCoord α (H i) t₁ t₂ x := by
  rw [dxCoord_apply, show (fun y ↦ ∑ i ∈ s, H i (t₁, t₂, y)) = ∑ i ∈ s, fun y ↦ H i (t₁, t₂, y)
      from funext fun y ↦ by simp, fderiv_sum hH, sum_apply]; simp only [dxCoord_apply]
end ScalarRules

section DivRules
variable {V W : ℝ × ℝ × EuclideanSpace ℝ (Fin d) → Fin d → ℝ}
  {A B : ℝ × ℝ × EuclideanSpace ℝ (Fin d) → Fin d → Fin d → ℝ}
theorem divVec_add (hV : ∀ α, DifferentiableAt ℝ (fun y ↦ V (t₁, t₂, y) α) x)
    (hW : ∀ α, DifferentiableAt ℝ (fun y ↦ W (t₁, t₂, y) α) x) :
    divVec (fun z α ↦ V z α + W z α) t₁ t₂ x = divVec V t₁ t₂ x + divVec W t₁ t₂ x := by
  simp only [divVec_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun α _ ↦ dxCoord_add α (hV α) (hW α)
theorem divVec_sub (hV : ∀ α, DifferentiableAt ℝ (fun y ↦ V (t₁, t₂, y) α) x)
    (hW : ∀ α, DifferentiableAt ℝ (fun y ↦ W (t₁, t₂, y) α) x) :
    divVec (fun z α ↦ V z α - W z α) t₁ t₂ x = divVec V t₁ t₂ x - divVec W t₁ t₂ x := by
  simp only [divVec_apply, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun α _ ↦ dxCoord_sub α (hV α) (hW α)
theorem divVec_const_mul (c : ℝ) (hV : ∀ α, DifferentiableAt ℝ (fun y ↦ V (t₁, t₂, y) α) x) :
    divVec (fun z α ↦ c * V z α) t₁ t₂ x = c * divVec V t₁ t₂ x := by
  simp only [divVec_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun α _ ↦ dxCoord_const_mul α c (hV α)
theorem divVec_mul_vec {φ : ℝ × ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : DifferentiableAt ℝ (fun y ↦ φ (t₁, t₂, y)) x)
    (hV : ∀ α, DifferentiableAt ℝ (fun y ↦ V (t₁, t₂, y) α) x) :
    divVec (fun z α ↦ φ z * V z α) t₁ t₂ x =
      (∑ α : Fin d, V (t₁, t₂, x) α * dxCoord α φ t₁ t₂ x) +
        φ (t₁, t₂, x) * divVec V t₁ t₂ x := by
  simp only [divVec_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun α _ ↦ dxCoord_mul α hφ (hV α)
theorem divTensor_add (hA : ∀ α β, DifferentiableAt ℝ (fun y ↦ A (t₁, t₂, y) α β) x)
    (hB : ∀ α β, DifferentiableAt ℝ (fun y ↦ B (t₁, t₂, y) α β) x) (β : Fin d) :
    divTensor (fun z α γ ↦ A z α γ + B z α γ) t₁ t₂ x β =
      divTensor A t₁ t₂ x β + divTensor B t₁ t₂ x β := by
  simp only [divTensor_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun α _ ↦ dxCoord_add α (hA α β) (hB α β)
theorem divTensor_sub (hA : ∀ α β, DifferentiableAt ℝ (fun y ↦ A (t₁, t₂, y) α β) x)
    (hB : ∀ α β, DifferentiableAt ℝ (fun y ↦ B (t₁, t₂, y) α β) x) (β : Fin d) :
    divTensor (fun z α γ ↦ A z α γ - B z α γ) t₁ t₂ x β =
      divTensor A t₁ t₂ x β - divTensor B t₁ t₂ x β := by
  simp only [divTensor_apply, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun α _ ↦ dxCoord_sub α (hA α β) (hB α β)
theorem divTensor_const_mul (c : ℝ)
    (hA : ∀ α β, DifferentiableAt ℝ (fun y ↦ A (t₁, t₂, y) α β) x) (β : Fin d) :
    divTensor (fun z α γ ↦ c * A z α γ) t₁ t₂ x β = c * divTensor A t₁ t₂ x β := by
  simp only [divTensor_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun α _ ↦ dxCoord_const_mul α c (hA α β)
theorem divTensor_pressure_diag (p : ℝ × ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (t₁ t₂ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (β : Fin d) :
    divTensor (fun z α γ ↦ p z * (if α = γ then 1 else 0)) t₁ t₂ x β = dxCoord β p t₁ t₂ x := by
  rw [divTensor_apply, Finset.sum_eq_single β (fun α _ hne ↦ by
      rw [dxCoord_congr α (G := fun _ ↦ (0 : ℝ)) fun y ↦ by
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne, mul_zero], dxCoord_const])
    (fun h ↦ (h (Finset.mem_univ β)).elim)]
  exact dxCoord_congr β (G := p) fun y ↦ by
    rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, mul_one]
theorem divTensor_mul_vec_outer {φ : ℝ × ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    {u : ℝ × ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hφ : DifferentiableAt ℝ (fun y ↦ φ (t₁, t₂, y)) x)
    (hu : ∀ α, DifferentiableAt ℝ (fun y ↦ u (t₁, t₂, y) α) x) (β : Fin d) :
    divTensor (fun z α γ ↦ φ z * u z α * u z γ) t₁ t₂ x β =
      divVec (fun z α ↦ φ z * u z α) t₁ t₂ x * u (t₁, t₂, x) β +
        φ (t₁, t₂, x) * advectVec (u (t₁, t₂, x)) u t₁ t₂ x β := by
  rw [divTensor_apply, divVec_apply, advectVec_apply, Finset.sum_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun α _ ↦ by rw [dxCoord_mul α (hφ.mul (hu α)) (hu β)]; ring
end DivRules
end CalculusRules

section TwoScaleTime
variable {d : ℕ}

/-- Two-scale time-derivative chain rule `∂_t F(t, ε t, x) = ∂_{t₁} F + ε ∂_{t₂} F`
(`_main.tex:1742-1745`). -/
theorem hasDerivAt_twoScale_time {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ × ℝ × EuclideanSpace ℝ (Fin d) → E} {D : ℝ × ℝ →L[ℝ] E}
    {t ε : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hF : HasFDerivAt (fun p : ℝ × ℝ ↦ F (p.1, p.2, x)) D (t, ε * t)) :
    HasDerivAt (fun s ↦ F (s, ε * s, x)) (dt1 F t (ε * t) x + ε • dt2 F t (ε * t) x) t := by
  have ht1 : HasDerivAt (fun s : ℝ ↦ (s, ε * t)) (1, 0) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t (ε * t))
  have ht2 : HasDerivAt (fun s : ℝ ↦ (t, s)) (0, 1) (ε * t) :=
    (hasDerivAt_const (ε * t) t).prodMk (hasDerivAt_id (ε * t))
  have h1 : deriv (fun s ↦ F (s, ε * t, x)) t = D (1, 0) := by
    simpa only [Function.comp_def] using (hF.comp_hasDerivAt t ht1).deriv
  have h2 : deriv (fun s ↦ F (t, s, x)) (ε * t) = D (0, 1) := by
    simpa only [Function.comp_def] using (hF.comp_hasDerivAt (ε * t) ht2).deriv
  have h2' : HasDerivAt (fun s : ℝ ↦ ε * s) ε t :=
    ((hasDerivAt_id t).const_mul ε).congr_deriv (mul_one ε)
  have hpair : HasDerivAt (fun s ↦ (s, ε * s)) (1, ε) t := (hasDerivAt_id t).prodMk h2'
  have hlin : D (1, ε) = dt1 F t (ε * t) x + ε • dt2 F t (ε * t) x := by
    rw [dt1_apply, dt2_apply, h1, h2, ← map_smul, ← map_add]; congr 1; ext <;> simp
  rw [← hlin]; exact hF.comp_hasDerivAt t hpair

/-- Unbundled `deriv` form of `hasDerivAt_twoScale_time`. -/
theorem deriv_twoScale_time {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ × ℝ × EuclideanSpace ℝ (Fin d) → E} {D : ℝ × ℝ →L[ℝ] E}
    {t ε : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hF : HasFDerivAt (fun p : ℝ × ℝ ↦ F (p.1, p.2, x)) D (t, ε * t)) :
    deriv (fun s ↦ F (s, ε * s, x)) t = dt1 F t (ε * t) x + ε • dt2 F t (ε * t) x :=
  (hasDerivAt_twoScale_time hF).deriv
end TwoScaleTime

end Papers.arxiv_2510_04197
