module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giacomo Albi, Elisa Calzola, "A
   second-order numerical scheme for optimal control of non-linear Fokker-Planck equations and
   applications in social dynamics", arXiv:2503.09848, https://arxiv.org/abs/2503.09848.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.Prod

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Continuum Optimal Control of Nonlocal Fokker--Planck Equations

Formalization of the continuous mean-field optimal control problem, nonlocal drift-diffusion
Fokker--Planck dynamics, mass conservation under zero-flux boundary conditions, Fubini duality for
the nonlocal interaction kernel, and the first-order Lagrangian optimality system from Section 2
(`arXiv:2503.09848v2`), proved under standard Lean axioms.

## Main declarations

1. **Nonlocal drift & controlled drift**: `nonlocalDriftComponent`, `nonlocalDrift`,
   `controlledDrift`, linearity of `P_i[f] - h_i` in `f`, and control-perturbation identities.
2. **Admissible control set**: `IsAdmissibleControl`, `zero_mem_isAdmissibleControl`, and
   `convex_isAdmissibleControl`.
3. **Elliptic diagonal diffusion**: `EllipticDiagDiffusion` and uniform ellipticity bounds.
4. **Objective cost functional**: `costIntegrand`, `costFunctional`, and `costFunctional_nonneg`.
5. **Forward Fokker--Planck flux & mass conservation**: `fpFlux1D`, `IsZeroFluxBoundary1D`,
   `fp_mass_derivative_eq_zero`, and `fp_mass_conserved`.
6. **Adjoint nonlocal operator, Fubini duality & optimality system**: `adjointNonlocalOp`,
   `integral_adjointNonlocalOp_mul_eq`, `integral_adjointNonlocalOp_eq_neg`,
   `lagrangianFunctional`, `weakLagrangianFunctional`, directional Gâteaux derivatives with
   respect to `ψ`, `u`, and `f`, `adjointBackwardResidual`, `IsAdjointBackwardSolution`,
   `IsOptimalityCondition`, stationarity consequences, and `terminal_control_eq_zero`.
-/

public section

namespace Papers.arxiv_2503_09848

open MeasureTheory
open scoped ENNReal InnerProductSpace

/-! ### 1. Nonlocal Drift and Controlled Drift -/

section NonlocalDrift

variable {d : ℕ}

/-- The `i`-th component `P_i[f](v, t) = h_i(v) + ∫_{v* ∈ Ω} P_i(v, v*) (v*_i - v_i) f(v*, t) dv*`
of the nonlocal interaction drift operator. -/
@[expose] noncomputable def nonlocalDriftComponent (Ω : Set (Fin d → ℝ))
    (h : Fin d → (Fin d → ℝ) → ℝ) (P : Fin d → (Fin d → ℝ) → (Fin d → ℝ) → ℝ)
    (f : (Fin d → ℝ) → ℝ → ℝ) (i : Fin d) (v : Fin d → ℝ) (t : ℝ) : ℝ :=
  h i v + ∫ vStar in Ω, P i v vStar * (vStar i - v i) * f vStar t

/-- Definitional expansion of `nonlocalDriftComponent`. -/
theorem nonlocalDriftComponent_def (Ω : Set (Fin d → ℝ))
    (h : Fin d → (Fin d → ℝ) → ℝ) (P : Fin d → (Fin d → ℝ) → (Fin d → ℝ) → ℝ)
    (f : (Fin d → ℝ) → ℝ → ℝ) (i : Fin d) (v : Fin d → ℝ) (t : ℝ) :
    nonlocalDriftComponent Ω h P f i v t =
      h i v + ∫ vStar in Ω, P i v vStar * (vStar i - v i) * f vStar t := rfl

@[simp]
theorem nonlocalDriftComponent_zero (Ω : Set (Fin d → ℝ))
    (h : Fin d → (Fin d → ℝ) → ℝ) (P : Fin d → (Fin d → ℝ) → (Fin d → ℝ) → ℝ)
    (i : Fin d) (v : Fin d → ℝ) (t : ℝ) :
    nonlocalDriftComponent Ω h P (fun _ _ ↦ 0) i v t = h i v := by
  simp [nonlocalDriftComponent_def]

/-- Additivity of the nonlocal integral part `P_i[f](v, t) - h_i(v)` with respect to `f`. -/
theorem nonlocalDriftComponent_sub_add {Ω : Set (Fin d → ℝ)}
    {h : Fin d → (Fin d → ℝ) → ℝ} {P : Fin d → (Fin d → ℝ) → (Fin d → ℝ) → ℝ}
    {f₁ f₂ : (Fin d → ℝ) → ℝ → ℝ} {i : Fin d} {v : Fin d → ℝ} {t : ℝ}
    (hf₁ : IntegrableOn (fun vStar ↦ P i v vStar * (vStar i - v i) * f₁ vStar t) Ω)
    (hf₂ : IntegrableOn (fun vStar ↦ P i v vStar * (vStar i - v i) * f₂ vStar t) Ω) :
    nonlocalDriftComponent Ω h P (fun vStar s ↦ f₁ vStar s + f₂ vStar s) i v t - h i v =
      (nonlocalDriftComponent Ω h P f₁ i v t - h i v) +
        (nonlocalDriftComponent Ω h P f₂ i v t - h i v) := by
  simp only [nonlocalDriftComponent_def, add_sub_cancel_left]
  have hmul : (fun vStar ↦ P i v vStar * (vStar i - v i) * (f₁ vStar t + f₂ vStar t)) =
      (fun vStar ↦ P i v vStar * (vStar i - v i) * f₁ vStar t +
        P i v vStar * (vStar i - v i) * f₂ vStar t) := by
    ext vStar; ring
  rw [hmul, integral_add hf₁ hf₂]

/-- Scalar homogeneity of the nonlocal integral part `P_i[f](v, t) - h_i(v)` with respect to `f`. -/
theorem nonlocalDriftComponent_sub_smul (Ω : Set (Fin d → ℝ))
    (h : Fin d → (Fin d → ℝ) → ℝ) (P : Fin d → (Fin d → ℝ) → (Fin d → ℝ) → ℝ)
    (c : ℝ) (f : (Fin d → ℝ) → ℝ → ℝ) (i : Fin d) (v : Fin d → ℝ) (t : ℝ) :
    nonlocalDriftComponent Ω h P (fun vStar s ↦ c * f vStar s) i v t - h i v =
      c * (nonlocalDriftComponent Ω h P f i v t - h i v) := by
  simp only [nonlocalDriftComponent_def, add_sub_cancel_left]
  have hmul : (fun vStar ↦ P i v vStar * (vStar i - v i) * (c * f vStar t)) =
      (fun vStar ↦ c * (P i v vStar * (vStar i - v i) * f vStar t)) := by
    ext vStar; ring
  rw [hmul, integral_const_mul]

/-- The vector-valued nonlocal drift `P[f](v, t) ∈ ℝ^d`. -/
@[expose] noncomputable def nonlocalDrift (Ω : Set (Fin d → ℝ))
    (h : Fin d → (Fin d → ℝ) → ℝ) (P : Fin d → (Fin d → ℝ) → (Fin d → ℝ) → ℝ)
    (f : (Fin d → ℝ) → ℝ → ℝ) (v : Fin d → ℝ) (t : ℝ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i ↦ nonlocalDriftComponent Ω h P f i v t)

/-- Definitional expansion of `nonlocalDrift`. -/
theorem nonlocalDrift_def (Ω : Set (Fin d → ℝ))
    (h : Fin d → (Fin d → ℝ) → ℝ) (P : Fin d → (Fin d → ℝ) → (Fin d → ℝ) → ℝ)
    (f : (Fin d → ℝ) → ℝ → ℝ) (v : Fin d → ℝ) (t : ℝ) :
    nonlocalDrift Ω h P f v t =
      WithLp.toLp 2 (fun i ↦ nonlocalDriftComponent Ω h P f i v t) := rfl

@[simp]
theorem nonlocalDrift_apply (Ω : Set (Fin d → ℝ))
    (h : Fin d → (Fin d → ℝ) → ℝ) (P : Fin d → (Fin d → ℝ) → (Fin d → ℝ) → ℝ)
    (f : (Fin d → ℝ) → ℝ → ℝ) (v : Fin d → ℝ) (t : ℝ) (i : Fin d) :
    nonlocalDrift Ω h P f v t i = nonlocalDriftComponent Ω h P f i v t := rfl

/-- The controlled drift `G[f; u](v, t) = P[f](v, t) + u(v, t)`. -/
@[expose] noncomputable def controlledDrift (Ω : Set (Fin d → ℝ))
    (h : Fin d → (Fin d → ℝ) → ℝ) (P : Fin d → (Fin d → ℝ) → (Fin d → ℝ) → ℝ)
    (f : (Fin d → ℝ) → ℝ → ℝ) (u : (Fin d → ℝ) → ℝ → EuclideanSpace ℝ (Fin d))
    (v : Fin d → ℝ) (t : ℝ) : EuclideanSpace ℝ (Fin d) :=
  nonlocalDrift Ω h P f v t + u v t

/-- Definitional expansion of `controlledDrift`. -/
theorem controlledDrift_def (Ω : Set (Fin d → ℝ))
    (h : Fin d → (Fin d → ℝ) → ℝ) (P : Fin d → (Fin d → ℝ) → (Fin d → ℝ) → ℝ)
    (f : (Fin d → ℝ) → ℝ → ℝ) (u : (Fin d → ℝ) → ℝ → EuclideanSpace ℝ (Fin d))
    (v : Fin d → ℝ) (t : ℝ) :
    controlledDrift Ω h P f u v t = nonlocalDrift Ω h P f v t + u v t := rfl

@[simp]
theorem controlledDrift_apply (Ω : Set (Fin d → ℝ))
    (h : Fin d → (Fin d → ℝ) → ℝ) (P : Fin d → (Fin d → ℝ) → (Fin d → ℝ) → ℝ)
    (f : (Fin d → ℝ) → ℝ → ℝ) (u : (Fin d → ℝ) → ℝ → EuclideanSpace ℝ (Fin d))
    (v : Fin d → ℝ) (t : ℝ) (i : Fin d) :
    controlledDrift Ω h P f u v t i = nonlocalDriftComponent Ω h P f i v t + u v t i := rfl

@[simp]
theorem controlledDrift_zero (Ω : Set (Fin d → ℝ))
    (h : Fin d → (Fin d → ℝ) → ℝ) (P : Fin d → (Fin d → ℝ) → (Fin d → ℝ) → ℝ)
    (f : (Fin d → ℝ) → ℝ → ℝ) (v : Fin d → ℝ) (t : ℝ) :
    controlledDrift Ω h P f (fun _ _ ↦ 0) v t = nonlocalDrift Ω h P f v t := by
  simp [controlledDrift_def]

/-- Perturbing the control `u` by `δu` shifts `G[f; u]` additively by `δu`, leaving `P[f]`
unchanged. -/
theorem controlledDrift_add_control (Ω : Set (Fin d → ℝ))
    (h : Fin d → (Fin d → ℝ) → ℝ) (P : Fin d → (Fin d → ℝ) → (Fin d → ℝ) → ℝ)
    (f : (Fin d → ℝ) → ℝ → ℝ) (u δu : (Fin d → ℝ) → ℝ → EuclideanSpace ℝ (Fin d))
    (v : Fin d → ℝ) (t : ℝ) :
    controlledDrift Ω h P f (fun v' s' ↦ u v' s' + δu v' s') v t =
      controlledDrift Ω h P f u v t + δu v t := by
  simp [controlledDrift_def, add_assoc]

/-- The difference `G[f; u₁] - G[f; u₂]` depends solely on the control difference `u₁ - u₂`. -/
theorem controlledDrift_sub_control (Ω : Set (Fin d → ℝ))
    (h : Fin d → (Fin d → ℝ) → ℝ) (P : Fin d → (Fin d → ℝ) → (Fin d → ℝ) → ℝ)
    (f : (Fin d → ℝ) → ℝ → ℝ) (u₁ u₂ : (Fin d → ℝ) → ℝ → EuclideanSpace ℝ (Fin d))
    (v : Fin d → ℝ) (t : ℝ) :
    controlledDrift Ω h P f u₁ v t - controlledDrift Ω h P f u₂ v t = u₁ v t - u₂ v t := by
  simp [controlledDrift_def]

end NonlocalDrift

/-! ### 2. Admissible Control Set -/

section AdmissibleControl

variable {d : ℕ}

/-- The admissible control set `U = {u ∈ L^2(0, T; L^∞(Ω)) : ‖u‖_{L^2(0, T; L^∞(Ω))} ≤ M}`: there
exists a Bochner strongly measurable curve `U : (0, T] → L^∞(Ω)` representing `u(·, t)` a.e.
with `L^2(0, T; L^∞(Ω))` seminorm bounded by `M`. -/
def IsAdmissibleControl (Ω : Set (Fin d → ℝ)) (T M : ℝ)
    (u : (Fin d → ℝ) → ℝ → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∃ U : ℝ → Lp (EuclideanSpace ℝ (Fin d)) ⊤ (volume.restrict Ω),
    AEStronglyMeasurable U (volume.restrict (Set.Ioc 0 T)) ∧
    (∀ᵐ t ∂volume.restrict (Set.Ioc 0 T),
      (U t : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) =ᵐ[volume.restrict Ω] fun v ↦ u v t) ∧
    eLpNorm U 2 (volume.restrict (Set.Ioc 0 T)) ≤ ENNReal.ofReal M

/-- Definitional expansion of `IsAdmissibleControl`. -/
theorem isAdmissibleControl_iff (Ω : Set (Fin d → ℝ)) (T M : ℝ)
    (u : (Fin d → ℝ) → ℝ → EuclideanSpace ℝ (Fin d)) :
    IsAdmissibleControl Ω T M u ↔
      ∃ U : ℝ → Lp (EuclideanSpace ℝ (Fin d)) ⊤ (volume.restrict Ω),
        AEStronglyMeasurable U (volume.restrict (Set.Ioc 0 T)) ∧
        (∀ᵐ t ∂volume.restrict (Set.Ioc 0 T),
          (U t : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) =ᵐ[volume.restrict Ω] fun v ↦ u v t) ∧
        eLpNorm U 2 (volume.restrict (Set.Ioc 0 T)) ≤ ENNReal.ofReal M := Iff.rfl

/-- The identically zero control belongs to `U` for every `M` (as `0 ≤ ENNReal.ofReal M`). -/
theorem zero_mem_isAdmissibleControl (Ω : Set (Fin d → ℝ)) (T M : ℝ) :
    IsAdmissibleControl Ω T M (fun _ _ ↦ 0) := by
  refine ⟨fun _ ↦ 0, aestronglyMeasurable_const, ?_, by simp⟩
  exact Filter.Eventually.of_forall fun _ ↦
    Lp.coeFn_zero (EuclideanSpace ℝ (Fin d)) ⊤ (volume.restrict Ω)

/-- The admissible control set `U` is convex: any convex combination `a • u₁ + b • u₂`
(`0 ≤ a`, `0 ≤ b`, `a + b = 1`) of admissible controls is admissible. -/
theorem convex_isAdmissibleControl {Ω : Set (Fin d → ℝ)} {T M : ℝ} (hM : 0 ≤ M)
    {u₁ u₂ : (Fin d → ℝ) → ℝ → EuclideanSpace ℝ (Fin d)}
    (hu₁ : IsAdmissibleControl Ω T M u₁) (hu₂ : IsAdmissibleControl Ω T M u₂)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    IsAdmissibleControl Ω T M (fun v t ↦ a • u₁ v t + b • u₂ v t) := by
  rcases hu₁ with ⟨U₁, hU₁_meas, hU₁_ae, hU₁_norm⟩
  rcases hu₂ with ⟨U₂, hU₂_meas, hU₂_ae, hU₂_norm⟩
  let μΩ : Measure (Fin d → ℝ) := volume.restrict Ω
  let μT : Measure ℝ := volume.restrict (Set.Ioc 0 T)
  refine ⟨fun t ↦ a • U₁ t + b • U₂ t,
    (hU₁_meas.const_smul a).add (hU₂_meas.const_smul b), ?_, ?_⟩
  · filter_upwards [hU₁_ae, hU₂_ae] with t ht₁ ht₂
    filter_upwards [Lp.coeFn_add (a • U₁ t) (b • U₂ t),
      Lp.coeFn_smul a (U₁ t), Lp.coeFn_smul b (U₂ t), ht₁, ht₂] with v hv_add hv_s₁ hv_s₂ hv₁ hv₂
    simp only [Pi.add_apply, Pi.smul_apply] at hv_add hv_s₁ hv_s₂
    rw [hv_add, hv_s₁, hv_s₂, hv₁, hv₂]
  · have htri := eLpNorm_add_le (f := fun t ↦ a • U₁ t) (g := fun t ↦ b • U₂ t)
      (p := 2) (μ := μT) (by norm_num)
    have hs₁ : eLpNorm (fun t ↦ a • U₁ t) 2 μT = ENNReal.ofReal a * eLpNorm U₁ 2 μT := by
      refine (eLpNorm_const_smul a U₁ 2 μT).trans ?_
      rw [eNorm_eq_nnNorm, Real.nnNorm_of_nonneg ha, ENNReal.ofReal_eq_coe_nnreal ha]
    have hs₂ : eLpNorm (fun t ↦ b • U₂ t) 2 μT = ENNReal.ofReal b * eLpNorm U₂ 2 μT := by
      refine (eLpNorm_const_smul b U₂ 2 μT).trans ?_
      rw [eNorm_eq_nnNorm, Real.nnNorm_of_nonneg hb, ENNReal.ofReal_eq_coe_nnreal hb]
    calc eLpNorm (fun t ↦ a • U₁ t + b • U₂ t) 2 μT
        ≤ ENNReal.ofReal a * eLpNorm U₁ 2 μT + ENNReal.ofReal b * eLpNorm U₂ 2 μT :=
          htri.trans_eq (by rw [hs₁, hs₂])
      _ ≤ ENNReal.ofReal a * ENNReal.ofReal M + ENNReal.ofReal b * ENNReal.ofReal M :=
          add_le_add
            (mul_le_mul_of_nonneg_left hU₁_norm (zero_le : (0 : ℝ≥0∞) ≤ ENNReal.ofReal a))
            (mul_le_mul_of_nonneg_left hU₂_norm (zero_le : (0 : ℝ≥0∞) ≤ ENNReal.ofReal b))
      _ = ENNReal.ofReal (a * M) + ENNReal.ofReal (b * M) := by
          rw [← ENNReal.ofReal_mul ha, ← ENNReal.ofReal_mul hb]
      _ = ENNReal.ofReal (a * M + b * M) :=
          (ENNReal.ofReal_add (mul_nonneg ha hM) (mul_nonneg hb hM)).symm
      _ = ENNReal.ofReal M := by rw [← add_mul, hab, one_mul]

end AdmissibleControl

/-! ### 3. Elliptic Diagonal Diffusion -/

section EllipticDiffusion

/-- Uniformly elliptic diagonal diffusion matrix `D(v) = diag(D_1(v), ..., D_d(v))` on `Ω`,
satisfying `0 < θ ≤ D_i(v) ≤ Θ` for all `i = 1, ..., d` and `v ∈ Ω`. -/
structure EllipticDiagDiffusion (d : ℕ) (Ω : Set (Fin d → ℝ)) where
  /-- Diagonal diffusion coefficients `D_i(v)` for `i = 1, ..., d`. -/
  diagCoeff : Fin d → (Fin d → ℝ) → ℝ
  /-- Uniform lower ellipticity constant `θ > 0`. -/
  lowerBound : ℝ
  /-- Uniform upper ellipticity constant `Θ ≥ θ`. -/
  upperBound : ℝ
  /-- Strict positivity `0 < θ`. -/
  lowerBound_pos : 0 < lowerBound
  /-- Ordering `θ ≤ Θ`. -/
  lowerBound_le_upperBound : lowerBound ≤ upperBound
  /-- Uniform ellipticity bounds `θ ≤ D_i(v) ≤ Θ` on `Ω`. -/
  coeff_mem_Icc : ∀ (i : Fin d) {v : Fin d → ℝ}, v ∈ Ω →
    diagCoeff i v ∈ Set.Icc lowerBound upperBound

namespace EllipticDiagDiffusion

variable {d : ℕ} {Ω : Set (Fin d → ℝ)}

/-- The diagonal matrix `D(v) = diag(D_1(v), ..., D_d(v))` associated with `D`. -/
def matrix (D : EllipticDiagDiffusion d Ω) (v : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.diagonal (fun i ↦ D.diagCoeff i v)

@[simp]
theorem matrix_apply_same (D : EllipticDiagDiffusion d Ω) (v : Fin d → ℝ) (i : Fin d) :
    D.matrix v i i = D.diagCoeff i v := by
  simp [matrix]

@[simp]
theorem matrix_apply_ne (D : EllipticDiagDiffusion d Ω) (v : Fin d → ℝ)
    {i j : Fin d} (hij : i ≠ j) :
    D.matrix v i j = 0 := by
  simp [matrix, hij]

/-- Strict positivity `0 < D_i(v)` on `Ω`. -/
theorem diagCoeff_pos (D : EllipticDiagDiffusion d Ω) (i : Fin d) {v : Fin d → ℝ} (hv : v ∈ Ω) :
    0 < D.diagCoeff i v :=
  D.lowerBound_pos.trans_le (D.coeff_mem_Icc i hv).1

/-- Nonnegativity `0 ≤ D_i(v)` on `Ω`. -/
theorem diagCoeff_nonneg (D : EllipticDiagDiffusion d Ω) (i : Fin d) {v : Fin d → ℝ} (hv : v ∈ Ω) :
    0 ≤ D.diagCoeff i v :=
  (D.diagCoeff_pos i hv).le

/-- Constant positive isotropic diffusion `D_i(v) = c` (`0 < c`) defines an elliptic diagonal
diffusion structure. -/
def const (d : ℕ) (Ω : Set (Fin d → ℝ)) {c : ℝ} (hc : 0 < c) : EllipticDiagDiffusion d Ω where
  diagCoeff := fun _ _ ↦ c
  lowerBound := c
  upperBound := c
  lowerBound_pos := hc
  lowerBound_le_upperBound := le_rfl
  coeff_mem_Icc := fun _ _ _ ↦ Set.mem_Icc.mpr ⟨le_rfl, le_rfl⟩

end EllipticDiagDiffusion

end EllipticDiffusion

/-! ### 4. Objective Cost Functional -/

section CostFunctional

variable {d : ℕ}

/-- Pointwise running cost integrand
`(∑_{i=1}^d |v_i - v̄_i|^2 s_i(v) + γ ‖u(v, t)‖^2) f(v, t)`. -/
@[expose] noncomputable def costIntegrand (vTarget : Fin d → ℝ)
    (s : Fin d → (Fin d → ℝ) → ℝ) (γ : ℝ)
    (f : (Fin d → ℝ) → ℝ → ℝ) (u : (Fin d → ℝ) → ℝ → EuclideanSpace ℝ (Fin d))
    (v : Fin d → ℝ) (t : ℝ) : ℝ :=
  ((∑ i : Fin d, |v i - vTarget i| ^ 2 * s i v) + γ * ‖u v t‖ ^ 2) * f v t

/-- Definitional expansion of `costIntegrand`. -/
theorem costIntegrand_def (vTarget : Fin d → ℝ)
    (s : Fin d → (Fin d → ℝ) → ℝ) (γ : ℝ)
    (f : (Fin d → ℝ) → ℝ → ℝ) (u : (Fin d → ℝ) → ℝ → EuclideanSpace ℝ (Fin d))
    (v : Fin d → ℝ) (t : ℝ) :
    costIntegrand vTarget s γ f u v t =
      ((∑ i : Fin d, |v i - vTarget i| ^ 2 * s i v) + γ * ‖u v t‖ ^ 2) * f v t := rfl

/-- Pointwise nonnegativity of `costIntegrand` when `s_i ≥ 0`, `γ ≥ 0`, and `f ≥ 0`. -/
theorem costIntegrand_nonneg {Ω : Set (Fin d → ℝ)} {T : ℝ} {vTarget : Fin d → ℝ}
    {s : Fin d → (Fin d → ℝ) → ℝ} {γ : ℝ}
    {f : (Fin d → ℝ) → ℝ → ℝ} {u : (Fin d → ℝ) → ℝ → EuclideanSpace ℝ (Fin d)}
    (hs : ∀ (i : Fin d) {v : Fin d → ℝ}, v ∈ Ω → 0 ≤ s i v)
    (hγ : 0 ≤ γ)
    (hf : ∀ {v : Fin d → ℝ} {t : ℝ}, v ∈ Ω → t ∈ Set.Ioc 0 T → 0 ≤ f v t)
    {v : Fin d → ℝ} {t : ℝ} (hv : v ∈ Ω) (ht : t ∈ Set.Ioc 0 T) :
    0 ≤ costIntegrand vTarget s γ f u v t := by
  rw [costIntegrand_def]
  have hsum : 0 ≤ ∑ i : Fin d, |v i - vTarget i| ^ 2 * s i v :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (sq_nonneg _) (hs i hv)
  have hctrl : 0 ≤ γ * ‖u v t‖ ^ 2 := mul_nonneg hγ (sq_nonneg _)
  exact mul_nonneg (add_nonneg hsum hctrl) (hf hv ht)

/-- The objective functional
`J(u; f_0) = (1 / 2) ∫_{t ∈ (0, T]} ∫_{v ∈ Ω}
(∑_i |v_i - v̄_i|^2 s_i(v) + γ ‖u(v, t)‖^2) f(v, t) dv dt`. -/
@[expose] noncomputable def costFunctional (Ω : Set (Fin d → ℝ)) (T : ℝ)
    (vTarget : Fin d → ℝ) (s : Fin d → (Fin d → ℝ) → ℝ) (γ : ℝ)
    (f : (Fin d → ℝ) → ℝ → ℝ) (u : (Fin d → ℝ) → ℝ → EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / 2 : ℝ) * ∫ t in Set.Ioc 0 T, ∫ v in Ω, costIntegrand vTarget s γ f u v t

/-- Definitional expansion of `costFunctional`. -/
theorem costFunctional_def (Ω : Set (Fin d → ℝ)) (T : ℝ)
    (vTarget : Fin d → ℝ) (s : Fin d → (Fin d → ℝ) → ℝ) (γ : ℝ)
    (f : (Fin d → ℝ) → ℝ → ℝ) (u : (Fin d → ℝ) → ℝ → EuclideanSpace ℝ (Fin d)) :
    costFunctional Ω T vTarget s γ f u =
      (1 / 2 : ℝ) * ∫ t in Set.Ioc 0 T, ∫ v in Ω, costIntegrand vTarget s γ f u v t := rfl

/-- Nonnegativity `0 ≤ J(u; f_0)` of the cost functional whenever `s_i ≥ 0`, `γ ≥ 0`, and `f ≥ 0` on
`Ω × (0, T]`. -/
theorem costFunctional_nonneg {Ω : Set (Fin d → ℝ)} (hΩ : MeasurableSet Ω)
    {T : ℝ} {vTarget : Fin d → ℝ}
    {s : Fin d → (Fin d → ℝ) → ℝ} {γ : ℝ}
    {f : (Fin d → ℝ) → ℝ → ℝ} {u : (Fin d → ℝ) → ℝ → EuclideanSpace ℝ (Fin d)}
    (hs : ∀ (i : Fin d) {v : Fin d → ℝ}, v ∈ Ω → 0 ≤ s i v)
    (hγ : 0 ≤ γ)
    (hf : ∀ {v : Fin d → ℝ} {t : ℝ}, v ∈ Ω → t ∈ Set.Ioc 0 T → 0 ≤ f v t) :
    0 ≤ costFunctional Ω T vTarget s γ f u := by
  rw [costFunctional_def]
  refine mul_nonneg (by norm_num) ?_
  refine setIntegral_nonneg measurableSet_Ioc fun t ht ↦ ?_
  exact setIntegral_nonneg hΩ fun v hv ↦ costIntegrand_nonneg hs hγ hf hv ht

end CostFunctional

/-! ### 5. Forward Fokker--Planck Flux and Mass Conservation -/

section MassConservation

/-- One-dimensional Fokker--Planck conservative flux
`F[f, u](v, t) = (-G[f; u](v, t) + ∂_v D(v)) f(v, t) + D(v) ∂_v f(v, t)`. -/
@[expose] def fpFlux1D (G : ℝ → ℝ → ℝ) (D D' : ℝ → ℝ) (f dvf : ℝ → ℝ → ℝ) (v t : ℝ) : ℝ :=
  (-G v t + D' v) * f v t + D v * dvf v t

/-- Definitional expansion of `fpFlux1D`. -/
theorem fpFlux1D_def (G : ℝ → ℝ → ℝ) (D D' : ℝ → ℝ) (f dvf : ℝ → ℝ → ℝ) (v t : ℝ) :
    fpFlux1D G D D' f dvf v t = (-G v t + D' v) * f v t + D v * dvf v t := rfl

/-- Zero-flux boundary condition `F(a, t) = 0 ∧ F(b, t) = 0` on `[a, b]` at time `t`. -/
def IsZeroFluxBoundary1D (F : ℝ → ℝ → ℝ) (a b t : ℝ) : Prop :=
  F a t = 0 ∧ F b t = 0

/-- Definitional expansion of `IsZeroFluxBoundary1D`. -/
theorem isZeroFluxBoundary1D_iff (F : ℝ → ℝ → ℝ) (a b t : ℝ) :
    IsZeroFluxBoundary1D F a b t ↔ F a t = 0 ∧ F b t = 0 := Iff.rfl

/-- By the Fundamental Theorem of Calculus, the spatial integral of `∂_v F(v, t)` over `[a, b]`
equals the boundary flux difference `F(b, t) - F(a, t)`. -/
theorem intervalIntegral_flux_deriv_eq_sub {F dF : ℝ → ℝ → ℝ} {a b t : ℝ}
    (hderiv : ∀ v ∈ Set.uIcc a b, HasDerivAt (fun x ↦ F x t) (dF v t) v)
    (hint : IntervalIntegrable (fun x ↦ dF x t) volume a b) :
    ∫ v in a..b, dF v t = F b t - F a t :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint

/-- Under zero-flux boundary conditions `F(a, t) = F(b, t) = 0`, the spatial integral of
`∂_v F(v, t)` vanishes. -/
theorem intervalIntegral_flux_deriv_eq_zero {F dF : ℝ → ℝ → ℝ} {a b t : ℝ}
    (hderiv : ∀ v ∈ Set.uIcc a b, HasDerivAt (fun x ↦ F x t) (dF v t) v)
    (hint : IntervalIntegrable (fun x ↦ dF x t) volume a b)
    (hbc : IsZeroFluxBoundary1D F a b t) :
    ∫ v in a..b, dF v t = 0 := by
  rw [intervalIntegral_flux_deriv_eq_sub hderiv hint, hbc.1, hbc.2, sub_self]

/-- Instantaneous mass conservation: if `∂_t f(v, t) = ∂_v F(v, t)` on `[a, b]` and `F` satisfies
zero-flux boundary conditions at `a` and `b`, then `∫_a^b ∂_t f(v, t) dv = 0`. -/
theorem fp_mass_derivative_eq_zero {F dF dtf : ℝ → ℝ → ℝ} {a b t : ℝ}
    (hderiv : ∀ v ∈ Set.uIcc a b, HasDerivAt (fun x ↦ F x t) (dF v t) v)
    (hint : IntervalIntegrable (fun x ↦ dF x t) volume a b)
    (hbc : IsZeroFluxBoundary1D F a b t)
    (hpde : ∀ v ∈ Set.uIcc a b, dtf v t = dF v t) :
    ∫ v in a..b, dtf v t = 0 := by
  rw [intervalIntegral.integral_congr hpde]
  exact intervalIntegral_flux_deriv_eq_zero hderiv hint hbc

/-- Global mass conservation: if `t ↦ ∫_a^b f(v, t) dv` differentiates under the integral sign on
`[0, T]` with derivative `∫_a^b ∂_t f(v, t) dv`, the zero-flux Fokker--Planck PDE holds on
`[0, T]`, and `∫_a^b f(v, 0) dv = 1`, then `∫_a^b f(v, t) dv = 1` for all `t ∈ [0, T]`. -/
theorem fp_mass_conserved {f dtf F dF : ℝ → ℝ → ℝ} {a b T : ℝ} (hT : 0 ≤ T)
    (hmass_deriv : ∀ t ∈ Set.uIcc 0 T,
      HasDerivAt (fun s ↦ ∫ v in a..b, f v s) (∫ v in a..b, dtf v t) t)
    (hF_deriv : ∀ t ∈ Set.uIcc 0 T,
      ∀ v ∈ Set.uIcc a b, HasDerivAt (fun x ↦ F x t) (dF v t) v)
    (hF_int : ∀ t ∈ Set.uIcc 0 T, IntervalIntegrable (fun x ↦ dF x t) volume a b)
    (hbc : ∀ t ∈ Set.uIcc 0 T, IsZeroFluxBoundary1D F a b t)
    (hpde : ∀ t ∈ Set.uIcc 0 T, ∀ v ∈ Set.uIcc a b, dtf v t = dF v t)
    (hinit : ∫ v in a..b, f v 0 = 1) :
    ∀ t ∈ Set.Icc 0 T, ∫ v in a..b, f v t = 1 := by
  intro t ht
  have hsub : Set.uIcc 0 t ⊆ Set.uIcc 0 T := by
    rw [Set.uIcc_of_le ht.1, Set.uIcc_of_le hT]
    exact Set.Icc_subset_Icc_right ht.2
  have hzero : ∀ s ∈ Set.uIcc 0 t, (∫ v in a..b, dtf v s) = 0 := fun s hs ↦
    fp_mass_derivative_eq_zero (hF_deriv s (hsub hs)) (hF_int s (hsub hs))
      (hbc s (hsub hs)) (hpde s (hsub hs))
  have hint_zero : IntervalIntegrable (fun s ↦ ∫ v in a..b, dtf v s) volume 0 t := by
    refine (intervalIntegrable_const (c := (0 : ℝ))).congr fun s hs ↦ ?_
    exact (hzero s (Set.uIoc_subset_uIcc hs)).symm
  have hftc : (∫ s in 0..t, ∫ v in a..b, dtf v s) =
      (∫ v in a..b, f v t) - (∫ v in a..b, f v 0) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs ↦ hmass_deriv s (hsub hs)) hint_zero
  have hzero_int : (∫ s in 0..t, ∫ v in a..b, dtf v s) = 0 := by
    rw [intervalIntegral.integral_congr hzero, intervalIntegral.integral_zero]
  linarith

end MassConservation

/-! ### 6. Adjoint Nonlocal Operator, Fubini Duality, and Optimality System -/

section OptimalitySystem

variable {d : ℕ}

/-- The `i`-th adjoint nonlocal interaction operator
`Q_i[f, ψ](v, t) = ∫_{v* ∈ Ω} P_i(v*, v) (v_i - v*_i) f(v*, t) ∂_{v_i} ψ(v*, t) dv*`. -/
@[expose] noncomputable def adjointNonlocalOp (Ω : Set (Fin d → ℝ))
    (P : Fin d → (Fin d → ℝ) → (Fin d → ℝ) → ℝ)
    (f : (Fin d → ℝ) → ℝ → ℝ) (dpsi : Fin d → (Fin d → ℝ) → ℝ → ℝ)
    (i : Fin d) (v : Fin d → ℝ) (t : ℝ) : ℝ :=
  ∫ vStar in Ω, P i vStar v * (v i - vStar i) * f vStar t * dpsi i vStar t

/-- Definitional expansion of `adjointNonlocalOp`. -/
theorem adjointNonlocalOp_def (Ω : Set (Fin d → ℝ))
    (P : Fin d → (Fin d → ℝ) → (Fin d → ℝ) → ℝ)
    (f : (Fin d → ℝ) → ℝ → ℝ) (dpsi : Fin d → (Fin d → ℝ) → ℝ → ℝ)
    (i : Fin d) (v : Fin d → ℝ) (t : ℝ) :
    adjointNonlocalOp Ω P f dpsi i v t =
      ∫ vStar in Ω, P i vStar v * (v i - vStar i) * f vStar t * dpsi i vStar t := rfl

/-- **Fubini duality for the nonlocal interaction kernel**: swapping `(v, v*)` on `Ω × Ω` identifies
`∫_{v ∈ Ω} Q_i[f, ψ](v, t) δf(v, t) dv` with
`∫_{v ∈ Ω} (P_i[δf](v, t) - h_i(v)) f(v, t) ∂_{v_i} ψ(v, t) dv`. -/
theorem integral_adjointNonlocalOp_mul_eq {Ω : Set (Fin d → ℝ)}
    {h : Fin d → (Fin d → ℝ) → ℝ} {P : Fin d → (Fin d → ℝ) → (Fin d → ℝ) → ℝ}
    {f δf : (Fin d → ℝ) → ℝ → ℝ} {dpsi : Fin d → (Fin d → ℝ) → ℝ → ℝ}
    {i : Fin d} {t : ℝ}
    (hint : Integrable
      (Function.uncurry fun v vStar ↦
        P i vStar v * (v i - vStar i) * f vStar t * dpsi i vStar t * δf v t)
      ((volume.restrict Ω).prod (volume.restrict Ω))) :
    ∫ v in Ω, adjointNonlocalOp Ω P f dpsi i v t * δf v t =
      ∫ v in Ω, (nonlocalDriftComponent Ω h P δf i v t - h i v) * f v t * dpsi i v t := by
  let μ : Measure (Fin d → ℝ) := volume.restrict Ω
  have hlhs : (∫ v, adjointNonlocalOp Ω P f dpsi i v t * δf v t ∂μ) =
      ∫ v, (∫ vStar,
        P i vStar v * (v i - vStar i) * f vStar t * dpsi i vStar t * δf v t ∂μ) ∂μ := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
    dsimp only
    rw [adjointNonlocalOp_def]
    exact (integral_mul_const (δf v t) _).symm
  have hrhs : (∫ vStar, (∫ v,
        P i vStar v * (v i - vStar i) * f vStar t * dpsi i vStar t * δf v t ∂μ) ∂μ) =
      ∫ v, (nonlocalDriftComponent Ω h P δf i v t - h i v) * f v t * dpsi i v t ∂μ := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
    dsimp only
    have hrearr : (fun vStar ↦
          P i v vStar * (vStar i - v i) * f v t * dpsi i v t * δf vStar t) =
        (fun vStar ↦
          (P i v vStar * (vStar i - v i) * δf vStar t) * (f v t * dpsi i v t)) := by
      ext vStar; ring
    rw [hrearr, integral_mul_const, nonlocalDriftComponent_def, add_sub_cancel_left]
    ring
  calc ∫ v in Ω, adjointNonlocalOp Ω P f dpsi i v t * δf v t
      = ∫ v, (∫ vStar,
          P i vStar v * (v i - vStar i) * f vStar t * dpsi i vStar t * δf v t ∂μ) ∂μ := hlhs
    _ = ∫ vStar, (∫ v,
          P i vStar v * (v i - vStar i) * f vStar t * dpsi i vStar t * δf v t ∂μ) ∂μ :=
        integral_integral_swap hint
    _ = ∫ v in Ω, (nonlocalDriftComponent Ω h P δf i v t - h i v) * f v t * dpsi i v t := hrhs

/-- **Skew-symmetric Fubini duality**: swapping `(v, v*)` on `Ω × Ω` negates the pairwise
difference `(v_i - v*_i) = -(v*_i - v_i)`, giving
`∫_{v ∈ Ω} Q_i[f, ψ](v, t) g(v, t) dv`
`= - ∫_{v ∈ Ω} (∫_{v* ∈ Ω} P_i(v, v*) (v_i - v*_i) g(v*, t) dv*) f(v, t) ∂_{v_i} ψ(v, t) dv`. -/
theorem integral_adjointNonlocalOp_eq_neg {Ω : Set (Fin d → ℝ)}
    {P : Fin d → (Fin d → ℝ) → (Fin d → ℝ) → ℝ}
    {f g : (Fin d → ℝ) → ℝ → ℝ} {dpsi : Fin d → (Fin d → ℝ) → ℝ → ℝ}
    {i : Fin d} {t : ℝ}
    (hint : Integrable
      (Function.uncurry fun v vStar ↦
        P i vStar v * (v i - vStar i) * f vStar t * dpsi i vStar t * g v t)
      ((volume.restrict Ω).prod (volume.restrict Ω))) :
    ∫ v in Ω, adjointNonlocalOp Ω P f dpsi i v t * g v t =
      - ∫ v in Ω,
        (∫ vStar in Ω, P i v vStar * (v i - vStar i) * g vStar t) * f v t * dpsi i v t := by
  have hdual := integral_adjointNonlocalOp_mul_eq (h := fun _ _ ↦ 0) (δf := g) hint
  rw [hdual, ← integral_neg]
  refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
  dsimp only
  simp only [nonlocalDriftComponent_def, zero_add, sub_zero]
  have hneg : (∫ vStar in Ω, P i v vStar * (vStar i - v i) * g vStar t) =
      - ∫ vStar in Ω, P i v vStar * (v i - vStar i) * g vStar t := by
    rw [← integral_neg]
    refine integral_congr_ae (Filter.Eventually.of_forall fun vStar ↦ by ring)
  rw [hneg]
  ring

private lemma hasDerivAt_quad_poly (a₀ a₁ a₂ : ℝ) :
    HasDerivAt (fun ε : ℝ ↦ (a₀ + ε * a₁) + ε ^ 2 * a₂) a₁ 0 := by
  have h0 : HasDerivAt (fun _ : ℝ ↦ a₀) 0 0 := hasDerivAt_const 0 a₀
  have h1 : HasDerivAt (fun ε : ℝ ↦ ε * a₁) a₁ 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const a₁
  have h2 : HasDerivAt (fun ε : ℝ ↦ ε ^ 2 * a₂) 0 0 := by
    simpa using ((hasDerivAt_pow 2 (0 : ℝ)).mul_const a₂)
  have h12 : HasDerivAt (fun ε : ℝ ↦ (a₀ + ε * a₁) + ε ^ 2 * a₂) ((0 + a₁) + 0) 0 :=
    (h0.add h1).add h2
  rwa [zero_add, add_zero] at h12

private lemma integrable_uncurry_add {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {g₀ g₁ : α → β → ℝ}
    (h₀ : Integrable (Function.uncurry g₀) (μ.prod ν))
    (h₁ : Integrable (Function.uncurry g₁) (μ.prod ν)) :
    Integrable (Function.uncurry fun a b ↦ g₀ a b + g₁ a b) (μ.prod ν) :=
  h₀.add h₁

private lemma integrable_uncurry_const_mul {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {g : α → β → ℝ} (c : ℝ)
    (h : Integrable (Function.uncurry g) (μ.prod ν)) :
    Integrable (Function.uncurry fun a b ↦ c * g a b) (μ.prod ν) :=
  h.const_mul c

private lemma integrable_finset_sum_fun {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      have ha_int : Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
      have hs_int : Integrable (fun x ↦ ∑ i ∈ s, f i x) μ :=
        ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      have heq : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
        ext x; exact Finset.sum_insert ha
      rw [heq]
      exact ha_int.add hs_int

private lemma integral_finset_sum_fun {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      have ha_int : Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
      have hs_int : Integrable (fun x ↦ ∑ i ∈ s, f i x) μ :=
        integrable_finset_sum_fun s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      have heq : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
        ext x; exact Finset.sum_insert ha
      rw [heq, integral_add ha_int hs_int, Finset.sum_insert ha,
        ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma integral_iterated_add_const_mul {Ω : Set (Fin d → ℝ)} {T : ℝ}
    {g₀ g₁ : ℝ → (Fin d → ℝ) → ℝ} (c : ℝ)
    (hint₀ : Integrable (Function.uncurry g₀)
      ((volume.restrict (Set.Ioc 0 T)).prod (volume.restrict Ω)))
    (hint₁ : Integrable (Function.uncurry g₁)
      ((volume.restrict (Set.Ioc 0 T)).prod (volume.restrict Ω))) :
    (∫ t in Set.Ioc 0 T, ∫ v in Ω, (g₀ t v + c * g₁ t v)) =
      (∫ t in Set.Ioc 0 T, ∫ v in Ω, g₀ t v) +
        c * (∫ t in Set.Ioc 0 T, ∫ v in Ω, g₁ t v) := by
  let μT : Measure ℝ := volume.restrict (Set.Ioc 0 T)
  let μΩ : Measure (Fin d → ℝ) := volume.restrict Ω
  have hae₀ : ∀ᵐ t ∂μT, Integrable (g₀ t) μΩ := hint₀.prod_right_ae
  have hae₁ : ∀ᵐ t ∂μT, Integrable (g₁ t) μΩ := hint₁.prod_right_ae
  have h0 : Integrable (fun t ↦ ∫ v, g₀ t v ∂μΩ) μT := hint₀.integral_prod_left
  have h1 : Integrable (fun t ↦ ∫ v, g₁ t v ∂μΩ) μT := hint₁.integral_prod_left
  have hinner : (∫ t, ∫ v, (g₀ t v + c * g₁ t v) ∂μΩ ∂μT) =
      ∫ t, ((∫ v, g₀ t v ∂μΩ) + c * (∫ v, g₁ t v ∂μΩ)) ∂μT := by
    refine integral_congr_ae ?_
    filter_upwards [hae₀, hae₁] with t ht₀ ht₁
    rw [integral_add ht₀ (ht₁.const_mul c), integral_const_mul]
  change (∫ t, ∫ v, (g₀ t v + c * g₁ t v) ∂μΩ ∂μT) =
    (∫ t, ∫ v, g₀ t v ∂μΩ ∂μT) + c * (∫ t, ∫ v, g₁ t v ∂μΩ ∂μT)
  rw [hinner, integral_add h0 (h1.const_mul c), integral_const_mul]

/-- The Lagrangian functional
`L(f, u, ψ) = J(u; f_0) - ∫_0^T ∫_Ω ψ(v, t) R_FP(v, t) dv dt`
pairing the cost functional with the strong Fokker--Planck PDE residual `R_FP`. -/
@[expose] noncomputable def lagrangianFunctional (Ω : Set (Fin d → ℝ)) (T : ℝ)
    (vTarget : Fin d → ℝ) (s : Fin d → (Fin d → ℝ) → ℝ) (γ : ℝ)
    (f : (Fin d → ℝ) → ℝ → ℝ) (u : (Fin d → ℝ) → ℝ → EuclideanSpace ℝ (Fin d))
    (ψ fpResidual : (Fin d → ℝ) → ℝ → ℝ) : ℝ :=
  costFunctional Ω T vTarget s γ f u -
    ∫ t in Set.Ioc 0 T, ∫ v in Ω, ψ v t * fpResidual v t

/-- Definitional expansion of `lagrangianFunctional`. -/
theorem lagrangianFunctional_def (Ω : Set (Fin d → ℝ)) (T : ℝ)
    (vTarget : Fin d → ℝ) (s : Fin d → (Fin d → ℝ) → ℝ) (γ : ℝ)
    (f : (Fin d → ℝ) → ℝ → ℝ) (u : (Fin d → ℝ) → ℝ → EuclideanSpace ℝ (Fin d))
    (ψ fpResidual : (Fin d → ℝ) → ℝ → ℝ) :
    lagrangianFunctional Ω T vTarget s γ f u ψ fpResidual =
      costFunctional Ω T vTarget s γ f u -
        ∫ t in Set.Ioc 0 T, ∫ v in Ω, ψ v t * fpResidual v t := rfl

/-- Directional Gâteaux derivative of `L(f, u, ψ)` with respect to the adjoint multiplier `ψ`
along `δψ`: `d/dε|_{ε=0} L(f, u, ψ + ε δψ) = - ∫_0^T ∫_Ω δψ(v, t) R_FP(v, t) dv dt`. -/
theorem hasDerivAt_lagrangian_psi {Ω : Set (Fin d → ℝ)} {T : ℝ}
    {vTarget : Fin d → ℝ} {s : Fin d → (Fin d → ℝ) → ℝ} {γ : ℝ}
    {f : (Fin d → ℝ) → ℝ → ℝ} {u : (Fin d → ℝ) → ℝ → EuclideanSpace ℝ (Fin d)}
    {ψ δψ fpResidual : (Fin d → ℝ) → ℝ → ℝ}
    (hint₀ : Integrable (Function.uncurry fun t v ↦ ψ v t * fpResidual v t)
      ((volume.restrict (Set.Ioc 0 T)).prod (volume.restrict Ω)))
    (hint₁ : Integrable (Function.uncurry fun t v ↦ δψ v t * fpResidual v t)
      ((volume.restrict (Set.Ioc 0 T)).prod (volume.restrict Ω))) :
    HasDerivAt
      (fun ε : ℝ ↦ lagrangianFunctional Ω T vTarget s γ f u
        (fun v t ↦ ψ v t + ε * δψ v t) fpResidual)
      (- ∫ t in Set.Ioc 0 T, ∫ v in Ω, δψ v t * fpResidual v t) 0 := by
  have hpoly : (fun ε : ℝ ↦ lagrangianFunctional Ω T vTarget s γ f u
        (fun v t ↦ ψ v t + ε * δψ v t) fpResidual) =
      fun ε : ℝ ↦
        ((costFunctional Ω T vTarget s γ f u -
          ∫ t in Set.Ioc 0 T, ∫ v in Ω, ψ v t * fpResidual v t) +
        ε * (- ∫ t in Set.Ioc 0 T, ∫ v in Ω, δψ v t * fpResidual v t)) +
        ε ^ 2 * 0 := by
    ext ε
    rw [lagrangianFunctional_def]
    have hsplit : (∫ t in Set.Ioc 0 T, ∫ v in Ω, (ψ v t + ε * δψ v t) * fpResidual v t) =
        (∫ t in Set.Ioc 0 T, ∫ v in Ω, ψ v t * fpResidual v t) +
          ε * (∫ t in Set.Ioc 0 T, ∫ v in Ω, δψ v t * fpResidual v t) := by
      have heq : ∀ t v, (ψ v t + ε * δψ v t) * fpResidual v t =
          ψ v t * fpResidual v t + ε * (δψ v t * fpResidual v t) := by
        intro t v; ring
      simp_rw [heq]
      exact integral_iterated_add_const_mul ε hint₀ hint₁
    rw [hsplit]
    ring
  rw [hpoly]
  exact hasDerivAt_quad_poly _ _ 0

/-- Stationarity `D_ψ L(f, u, ψ)[δψ] = 0` holds whenever the forward Fokker--Planck residual
vanishes `R_FP = 0` on `Ω × (0, T]`. -/
theorem lagrangian_psi_variation_eq_zero_of_fp {Ω : Set (Fin d → ℝ)}
    {T : ℝ} {vTarget : Fin d → ℝ} {s : Fin d → (Fin d → ℝ) → ℝ} {γ : ℝ}
    {f : (Fin d → ℝ) → ℝ → ℝ} {u : (Fin d → ℝ) → ℝ → EuclideanSpace ℝ (Fin d)}
    {ψ δψ fpResidual : (Fin d → ℝ) → ℝ → ℝ}
    (hint₀ : Integrable (Function.uncurry fun t v ↦ ψ v t * fpResidual v t)
      ((volume.restrict (Set.Ioc 0 T)).prod (volume.restrict Ω)))
    (hint₁ : Integrable (Function.uncurry fun t v ↦ δψ v t * fpResidual v t)
      ((volume.restrict (Set.Ioc 0 T)).prod (volume.restrict Ω)))
    (hfp : ∀ {v : Fin d → ℝ} {t : ℝ}, v ∈ Ω → t ∈ Set.Ioc 0 T → fpResidual v t = 0) :
    HasDerivAt
      (fun ε : ℝ ↦ lagrangianFunctional Ω T vTarget s γ f u
        (fun v t ↦ ψ v t + ε * δψ v t) fpResidual) 0 0 := by
  have hzero : (- ∫ t in Set.Ioc 0 T, ∫ v in Ω, δψ v t * fpResidual v t) = 0 := by
    have hinner : (∫ t in Set.Ioc 0 T, ∫ v in Ω, δψ v t * fpResidual v t) = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_
      refine setIntegral_eq_zero_of_forall_eq_zero fun v hv ↦ ?_
      rw [hfp hv ht, mul_zero]
    rw [hinner, neg_zero]
  have hd := hasDerivAt_lagrangian_psi (vTarget := vTarget) (s := s) (γ := γ) (f := f) (u := u)
    hint₀ hint₁
  rw [hzero] at hd
  exact hd

/-- Weak-form Lagrangian functional obtained by integrating the Fokker--Planck PDE constraint by
parts under zero-flux spatial boundary conditions and terminal condition `ψ(·, T) = 0`:
`L_weak(f, u, ψ) = J(u; f_0) + ∫_0^T ∫_Ω (∂_t ψ + G[f; u] · ∇ψ + ∑_i D_i ∂_{v_i}^2 ψ) f dv dt`. -/
@[expose] noncomputable def weakLagrangianFunctional (Ω : Set (Fin d → ℝ)) (T : ℝ)
    (vTarget : Fin d → ℝ) (s : Fin d → (Fin d → ℝ) → ℝ) (γ : ℝ)
    (h : Fin d → (Fin d → ℝ) → ℝ) (P : Fin d → (Fin d → ℝ) → (Fin d → ℝ) → ℝ)
    (D : EllipticDiagDiffusion d Ω)
    (f : (Fin d → ℝ) → ℝ → ℝ) (u : (Fin d → ℝ) → ℝ → EuclideanSpace ℝ (Fin d))
    (dtpsi : (Fin d → ℝ) → ℝ → ℝ) (gradPsi : (Fin d → ℝ) → ℝ → EuclideanSpace ℝ (Fin d))
    (d2psi : Fin d → (Fin d → ℝ) → ℝ → ℝ) : ℝ :=
  costFunctional Ω T vTarget s γ f u +
    ∫ t in Set.Ioc 0 T, ∫ v in Ω,
      (dtpsi v t + ⟪controlledDrift Ω h P f u v t, gradPsi v t⟫_ℝ +
        ∑ i : Fin d, D.diagCoeff i v * d2psi i v t) * f v t

/-- Definitional expansion of `weakLagrangianFunctional`. -/
theorem weakLagrangianFunctional_def (Ω : Set (Fin d → ℝ)) (T : ℝ)
    (vTarget : Fin d → ℝ) (s : Fin d → (Fin d → ℝ) → ℝ) (γ : ℝ)
    (h : Fin d → (Fin d → ℝ) → ℝ) (P : Fin d → (Fin d → ℝ) → (Fin d → ℝ) → ℝ)
    (D : EllipticDiagDiffusion d Ω)
    (f : (Fin d → ℝ) → ℝ → ℝ) (u : (Fin d → ℝ) → ℝ → EuclideanSpace ℝ (Fin d))
    (dtpsi : (Fin d → ℝ) → ℝ → ℝ) (gradPsi : (Fin d → ℝ) → ℝ → EuclideanSpace ℝ (Fin d))
    (d2psi : Fin d → (Fin d → ℝ) → ℝ → ℝ) :
    weakLagrangianFunctional Ω T vTarget s γ h P D f u dtpsi gradPsi d2psi =
      costFunctional Ω T vTarget s γ f u +
        ∫ t in Set.Ioc 0 T, ∫ v in Ω,
          (dtpsi v t + ⟪controlledDrift Ω h P f u v t, gradPsi v t⟫_ℝ +
            ∑ i : Fin d, D.diagCoeff i v * d2psi i v t) * f v t := rfl

/-- Directional Gâteaux derivative of `L_weak(f, u, ψ)` with respect to the control `u` along
`δu`:
`d/dε|_{ε=0} L_weak(f, u + ε δu, ψ) = ∫_0^T ∫_Ω ⟪γ u(v, t) + ∇ψ(v, t), δu(v, t)⟫ f(v, t) dv dt`. -/
theorem hasDerivAt_weakLagrangian_u {Ω : Set (Fin d → ℝ)} {T : ℝ}
    {vTarget : Fin d → ℝ} {s : Fin d → (Fin d → ℝ) → ℝ} {γ : ℝ}
    {h : Fin d → (Fin d → ℝ) → ℝ} {P : Fin d → (Fin d → ℝ) → (Fin d → ℝ) → ℝ}
    {D : EllipticDiagDiffusion d Ω}
    {f : (Fin d → ℝ) → ℝ → ℝ} {u δu : (Fin d → ℝ) → ℝ → EuclideanSpace ℝ (Fin d)}
    {dtpsi : (Fin d → ℝ) → ℝ → ℝ} {gradPsi : (Fin d → ℝ) → ℝ → EuclideanSpace ℝ (Fin d)}
    {d2psi : Fin d → (Fin d → ℝ) → ℝ → ℝ}
    (hint_cost₀ : Integrable (Function.uncurry fun t v ↦ costIntegrand vTarget s γ f u v t)
      ((volume.restrict (Set.Ioc 0 T)).prod (volume.restrict Ω)))
    (hint_cost₁ : Integrable (Function.uncurry fun t v ↦ ⟪γ • u v t, δu v t⟫_ℝ * f v t)
      ((volume.restrict (Set.Ioc 0 T)).prod (volume.restrict Ω)))
    (hint_cost₂ : Integrable (Function.uncurry fun t v ↦ ((1 / 2 : ℝ) * γ * ‖δu v t‖ ^ 2) * f v t)
      ((volume.restrict (Set.Ioc 0 T)).prod (volume.restrict Ω)))
    (hint_pde₀ : Integrable (Function.uncurry fun t v ↦
        (dtpsi v t + ⟪controlledDrift Ω h P f u v t, gradPsi v t⟫_ℝ +
          ∑ i : Fin d, D.diagCoeff i v * d2psi i v t) * f v t)
      ((volume.restrict (Set.Ioc 0 T)).prod (volume.restrict Ω)))
    (hint_pde₁ : Integrable (Function.uncurry fun t v ↦ ⟪gradPsi v t, δu v t⟫_ℝ * f v t)
      ((volume.restrict (Set.Ioc 0 T)).prod (volume.restrict Ω))) :
    HasDerivAt
      (fun ε : ℝ ↦ weakLagrangianFunctional Ω T vTarget s γ h P D f
        (fun v t ↦ u v t + ε • δu v t) dtpsi gradPsi d2psi)
      (∫ t in Set.Ioc 0 T, ∫ v in Ω, ⟪γ • u v t + gradPsi v t, δu v t⟫_ℝ * f v t) 0 := by
  have hcost_exp : ∀ ε : ℝ,
      costFunctional Ω T vTarget s γ f (fun v t ↦ u v t + ε • δu v t) =
        costFunctional Ω T vTarget s γ f u +
          ε * (∫ t in Set.Ioc 0 T, ∫ v in Ω, ⟪γ • u v t, δu v t⟫_ℝ * f v t) +
          ε ^ 2 * (∫ t in Set.Ioc 0 T, ∫ v in Ω, ((1 / 2 : ℝ) * γ * ‖δu v t‖ ^ 2) * f v t) := by
    intro ε
    rw [costFunctional_def, costFunctional_def]
    have hpt : ∀ t v,
        (1 / 2 : ℝ) * costIntegrand vTarget s γ f (fun v' t' ↦ u v' t' + ε • δu v' t') v t =
        (1 / 2 : ℝ) * costIntegrand vTarget s γ f u v t +
          (1 : ℝ) * (ε * (⟪γ • u v t, δu v t⟫_ℝ * f v t) +
            ε ^ 2 * (((1 / 2 : ℝ) * γ * ‖δu v t‖ ^ 2) * f v t)) := by
      intro t v
      rw [costIntegrand_def, costIntegrand_def, norm_add_sq_real, norm_smul, Real.norm_eq_abs,
        inner_smul_right, real_inner_smul_left]
      have hsq : (|ε| * ‖δu v t‖) ^ 2 = ε ^ 2 * ‖δu v t‖ ^ 2 := by
        rw [mul_pow, sq_abs]
      rw [hsq]
      ring
    have h12 : Integrable
        (Function.uncurry fun t v ↦
          ε * (⟪γ • u v t, δu v t⟫_ℝ * f v t) +
            ε ^ 2 * (((1 / 2 : ℝ) * γ * ‖δu v t‖ ^ 2) * f v t))
        ((volume.restrict (Set.Ioc 0 T)).prod (volume.restrict Ω)) :=
      integrable_uncurry_add (integrable_uncurry_const_mul ε hint_cost₁)
        (integrable_uncurry_const_mul (ε ^ 2) hint_cost₂)
    have hstep1 := integral_iterated_add_const_mul (1 : ℝ)
      (integrable_uncurry_const_mul (1 / 2 : ℝ) hint_cost₀) h12
    have hstep2 := integral_iterated_add_const_mul (ε ^ 2)
      (integrable_uncurry_const_mul ε hint_cost₁) hint_cost₂
    have hfactor : ∀ (g : ℝ → (Fin d → ℝ) → ℝ),
        (1 / 2 : ℝ) * (∫ t in Set.Ioc 0 T, ∫ v in Ω, g t v) =
          ∫ t in Set.Ioc 0 T, ∫ v in Ω, (1 / 2 : ℝ) * g t v := by
      intro g
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ (integral_const_mul _ _).symm)
    rw [hfactor, hfactor]
    simp_rw [hpt]
    rw [hstep1, one_mul, hstep2]
    have hpull : (∫ t in Set.Ioc 0 T, ∫ v in Ω, ε * (⟪γ • u v t, δu v t⟫_ℝ * f v t)) =
        ε * (∫ t in Set.Ioc 0 T, ∫ v in Ω, ⟪γ • u v t, δu v t⟫_ℝ * f v t) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
      dsimp only
      rw [integral_const_mul]
    rw [hpull]
    ring
  have hpde_exp : ∀ ε : ℝ,
      (∫ t in Set.Ioc 0 T, ∫ v in Ω,
        (dtpsi v t + ⟪controlledDrift Ω h P f (fun v' t' ↦ u v' t' + ε • δu v' t') v t,
          gradPsi v t⟫_ℝ + ∑ i : Fin d, D.diagCoeff i v * d2psi i v t) * f v t) =
      (∫ t in Set.Ioc 0 T, ∫ v in Ω,
        (dtpsi v t + ⟪controlledDrift Ω h P f u v t, gradPsi v t⟫_ℝ +
          ∑ i : Fin d, D.diagCoeff i v * d2psi i v t) * f v t) +
        ε * (∫ t in Set.Ioc 0 T, ∫ v in Ω, ⟪gradPsi v t, δu v t⟫_ℝ * f v t) := by
    intro ε
    have hpt : ∀ t v,
        (dtpsi v t + ⟪controlledDrift Ω h P f (fun v' t' ↦ u v' t' + ε • δu v' t') v t,
          gradPsi v t⟫_ℝ + ∑ i : Fin d, D.diagCoeff i v * d2psi i v t) * f v t =
        (dtpsi v t + ⟪controlledDrift Ω h P f u v t, gradPsi v t⟫_ℝ +
          ∑ i : Fin d, D.diagCoeff i v * d2psi i v t) * f v t +
          ε * (⟪gradPsi v t, δu v t⟫_ℝ * f v t) := by
      intro t v
      rw [controlledDrift_add_control, inner_add_left, inner_smul_left, RCLike.conj_to_real,
        real_inner_comm (δu v t) (gradPsi v t)]
      ring
    simp_rw [hpt]
    exact integral_iterated_add_const_mul ε hint_pde₀ hint_pde₁
  have hcombine : (∫ t in Set.Ioc 0 T, ∫ v in Ω, ⟪γ • u v t, δu v t⟫_ℝ * f v t) +
      (∫ t in Set.Ioc 0 T, ∫ v in Ω, ⟪gradPsi v t, δu v t⟫_ℝ * f v t) =
      ∫ t in Set.Ioc 0 T, ∫ v in Ω, ⟪γ • u v t + gradPsi v t, δu v t⟫_ℝ * f v t := by
    have hsum := integral_iterated_add_const_mul (1 : ℝ) hint_cost₁ hint_pde₁
    rw [one_mul] at hsum
    rw [← hsum]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
    refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
    dsimp only
    rw [inner_add_left]
    ring
  have hpoly : (fun ε : ℝ ↦ weakLagrangianFunctional Ω T vTarget s γ h P D f
        (fun v t ↦ u v t + ε • δu v t) dtpsi gradPsi d2psi) =
      fun ε : ℝ ↦
        (weakLagrangianFunctional Ω T vTarget s γ h P D f u dtpsi gradPsi d2psi +
        ε * (∫ t in Set.Ioc 0 T, ∫ v in Ω, ⟪γ • u v t + gradPsi v t, δu v t⟫_ℝ * f v t)) +
        ε ^ 2 * (∫ t in Set.Ioc 0 T, ∫ v in Ω, ((1 / 2 : ℝ) * γ * ‖δu v t‖ ^ 2) * f v t) := by
    ext ε
    rw [weakLagrangianFunctional_def, weakLagrangianFunctional_def, hcost_exp ε, hpde_exp ε,
      ← hcombine]
    ring
  rw [hpoly]
  exact hasDerivAt_quad_poly _ _ _

/-- The adjoint backward Hamilton--Jacobi PDE residual (`\eqref{eq:hj}`):
`∂_t ψ + G[f; u] · ∇ψ + ∑_i D_i ∂_{v_i}^2 ψ + ∑_i Q_i[f, ψ]`
`+ (1 / 2)(∑_i |v_i - v̄_i|^2 s_i + γ ‖u‖^2)`. -/
@[expose] noncomputable def adjointBackwardResidual (Ω : Set (Fin d → ℝ))
    (vTarget : Fin d → ℝ) (s : Fin d → (Fin d → ℝ) → ℝ) (γ : ℝ)
    (h : Fin d → (Fin d → ℝ) → ℝ) (P : Fin d → (Fin d → ℝ) → (Fin d → ℝ) → ℝ)
    (D : EllipticDiagDiffusion d Ω)
    (f : (Fin d → ℝ) → ℝ → ℝ) (u : (Fin d → ℝ) → ℝ → EuclideanSpace ℝ (Fin d))
    (dtpsi : (Fin d → ℝ) → ℝ → ℝ) (gradPsi : (Fin d → ℝ) → ℝ → EuclideanSpace ℝ (Fin d))
    (d2psi : Fin d → (Fin d → ℝ) → ℝ → ℝ)
    (v : Fin d → ℝ) (t : ℝ) : ℝ :=
  dtpsi v t + ⟪controlledDrift Ω h P f u v t, gradPsi v t⟫_ℝ +
    (∑ i : Fin d, D.diagCoeff i v * d2psi i v t) +
    (∑ i : Fin d, adjointNonlocalOp Ω P f (fun j v' t' ↦ gradPsi v' t' j) i v t) +
    (1 / 2 : ℝ) * ((∑ i : Fin d, |v i - vTarget i| ^ 2 * s i v) + γ * ‖u v t‖ ^ 2)

/-- Predicate stating that `ψ` satisfies the adjoint backward equation (`\eqref{eq:hj}`) at
`(v, t)`: `-∂_t ψ = G[f; u] · ∇ψ + ∑_i D_i ∂_{v_i}^2 ψ + ∑_i Q_i[f, ψ]`
`+ (1 / 2)(∑_i |v_i - v̄_i|^2 s_i + γ ‖u‖^2)`. -/
def IsAdjointBackwardSolution (Ω : Set (Fin d → ℝ))
    (vTarget : Fin d → ℝ) (s : Fin d → (Fin d → ℝ) → ℝ) (γ : ℝ)
    (h : Fin d → (Fin d → ℝ) → ℝ) (P : Fin d → (Fin d → ℝ) → (Fin d → ℝ) → ℝ)
    (D : EllipticDiagDiffusion d Ω)
    (f : (Fin d → ℝ) → ℝ → ℝ) (u : (Fin d → ℝ) → ℝ → EuclideanSpace ℝ (Fin d))
    (dtpsi : (Fin d → ℝ) → ℝ → ℝ) (gradPsi : (Fin d → ℝ) → ℝ → EuclideanSpace ℝ (Fin d))
    (d2psi : Fin d → (Fin d → ℝ) → ℝ → ℝ)
    (v : Fin d → ℝ) (t : ℝ) : Prop :=
  adjointBackwardResidual Ω vTarget s γ h P D f u dtpsi gradPsi d2psi v t = 0

/-- Directional Gâteaux derivative of `L_weak(f, u, ψ)` with respect to the density `f` along
`δf`, applying Fubini duality (`integral_adjointNonlocalOp_mul_eq`) to identify the nonlocal
variation with `∑_{i=1}^d Q_i[f, ψ]`:
`d/dε|_{ε=0} L_weak(f + ε δf, u, ψ) = ∫_0^T ∫_Ω R_adj(f, u, ψ)(v, t) δf(v, t) dv dt`. -/
theorem hasDerivAt_weakLagrangian_f {Ω : Set (Fin d → ℝ)} (hΩ : MeasurableSet Ω)
    {T : ℝ} {vTarget : Fin d → ℝ} {s : Fin d → (Fin d → ℝ) → ℝ} {γ : ℝ}
    {h : Fin d → (Fin d → ℝ) → ℝ} {P : Fin d → (Fin d → ℝ) → (Fin d → ℝ) → ℝ}
    {D : EllipticDiagDiffusion d Ω}
    {f δf : (Fin d → ℝ) → ℝ → ℝ} {u : (Fin d → ℝ) → ℝ → EuclideanSpace ℝ (Fin d)}
    {dtpsi : (Fin d → ℝ) → ℝ → ℝ} {gradPsi : (Fin d → ℝ) → ℝ → EuclideanSpace ℝ (Fin d)}
    {d2psi : Fin d → (Fin d → ℝ) → ℝ → ℝ}
    (hint_nonlocal_pt : ∀ (i : Fin d) {v : Fin d → ℝ} {t : ℝ}, v ∈ Ω → t ∈ Set.Ioc 0 T →
      IntegrableOn (fun vStar ↦ P i v vStar * (vStar i - v i) * f vStar t) Ω ∧
      IntegrableOn (fun vStar ↦ P i v vStar * (vStar i - v i) * δf vStar t) Ω)
    (hint_fubini : ∀ (i : Fin d) {t : ℝ}, t ∈ Set.Ioc 0 T →
      Integrable
        (Function.uncurry fun v vStar ↦
          P i vStar v * (v i - vStar i) * f vStar t * gradPsi vStar t i * δf v t)
        ((volume.restrict Ω).prod (volume.restrict Ω)))
    (hint_cost₀ : Integrable (Function.uncurry fun t v ↦ costIntegrand vTarget s γ f u v t)
      ((volume.restrict (Set.Ioc 0 T)).prod (volume.restrict Ω)))
    (hint_cost₁ : Integrable (Function.uncurry fun t v ↦ costIntegrand vTarget s γ δf u v t)
      ((volume.restrict (Set.Ioc 0 T)).prod (volume.restrict Ω)))
    (hint_pde₀ : Integrable (Function.uncurry fun t v ↦
        (dtpsi v t + ⟪controlledDrift Ω h P f u v t, gradPsi v t⟫_ℝ +
          ∑ i : Fin d, D.diagCoeff i v * d2psi i v t) * f v t)
      ((volume.restrict (Set.Ioc 0 T)).prod (volume.restrict Ω)))
    (hint_pde₁ : Integrable (Function.uncurry fun t v ↦
        (dtpsi v t + ⟪controlledDrift Ω h P f u v t, gradPsi v t⟫_ℝ +
          ∑ i : Fin d, D.diagCoeff i v * d2psi i v t) * δf v t +
        (∑ i : Fin d, (nonlocalDriftComponent Ω h P δf i v t - h i v) * f v t * gradPsi v t i))
      ((volume.restrict (Set.Ioc 0 T)).prod (volume.restrict Ω)))
    (hint_pde₂ : Integrable (Function.uncurry fun t v ↦
        (∑ i : Fin d, (nonlocalDriftComponent Ω h P δf i v t - h i v) * δf v t * gradPsi v t i))
      ((volume.restrict (Set.Ioc 0 T)).prod (volume.restrict Ω))) :
    HasDerivAt
      (fun ε : ℝ ↦ weakLagrangianFunctional Ω T vTarget s γ h P D
        (fun v t ↦ f v t + ε * δf v t) u dtpsi gradPsi d2psi)
      (∫ t in Set.Ioc 0 T, ∫ v in Ω,
        adjointBackwardResidual Ω vTarget s γ h P D f u dtpsi gradPsi d2psi v t * δf v t) 0 := by
  let dPδ : (Fin d → ℝ) → ℝ → EuclideanSpace ℝ (Fin d) :=
    fun v t ↦ WithLp.toLp 2 (fun i ↦ nonlocalDriftComponent Ω h P δf i v t - h i v)
  have hdrift_pert : ∀ (ε : ℝ) {v : Fin d → ℝ} {t : ℝ}, v ∈ Ω → t ∈ Set.Ioc 0 T →
      controlledDrift Ω h P (fun v' t' ↦ f v' t' + ε * δf v' t') u v t =
        controlledDrift Ω h P f u v t + ε • dPδ v t := by
    intro ε v t hv ht
    ext i
    simp only [controlledDrift_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, dPδ]
    have hmul_eq : (fun vStar ↦ P i v vStar * (vStar i - v i) * (ε * δf vStar t)) =
        (fun vStar ↦ ε * (P i v vStar * (vStar i - v i) * δf vStar t)) := by
      ext vStar; ring
    have hint2 : IntegrableOn
        (fun vStar ↦ P i v vStar * (vStar i - v i) * (ε * δf vStar t)) Ω := by
      rw [hmul_eq]
      exact (hint_nonlocal_pt i hv ht).2.const_mul ε
    have hadd := nonlocalDriftComponent_sub_add (h := h)
      (f₂ := fun vStar s ↦ ε * δf vStar s) (hint_nonlocal_pt i hv ht).1 hint2
    have hsmul := nonlocalDriftComponent_sub_smul Ω h P ε δf i v t
    linarith
  have hinner_dPδ : ∀ (g : (Fin d → ℝ) → ℝ → ℝ) (v : Fin d → ℝ) (t : ℝ),
      ⟪dPδ v t, gradPsi v t⟫_ℝ * g v t =
        ∑ i : Fin d, (nonlocalDriftComponent Ω h P δf i v t - h i v) * g v t * gradPsi v t i := by
    intro g v t
    rw [PiLp.inner_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [dPδ, RCLike.inner_apply, conj_trivial]
    ring
  have hcost_exp : ∀ ε : ℝ,
      costFunctional Ω T vTarget s γ (fun v' t' ↦ f v' t' + ε * δf v' t') u =
        costFunctional Ω T vTarget s γ f u + ε * costFunctional Ω T vTarget s γ δf u := by
    intro ε
    rw [costFunctional_def, costFunctional_def, costFunctional_def]
    have hpt : ∀ t v,
        (1 / 2 : ℝ) * costIntegrand vTarget s γ (fun v' t' ↦ f v' t' + ε * δf v' t') u v t =
        (1 / 2 : ℝ) * costIntegrand vTarget s γ f u v t +
          ε * ((1 / 2 : ℝ) * costIntegrand vTarget s γ δf u v t) := by
      intro t v
      simp only [costIntegrand_def]
      ring
    have hfactor : ∀ (g : ℝ → (Fin d → ℝ) → ℝ),
        (1 / 2 : ℝ) * (∫ t in Set.Ioc 0 T, ∫ v in Ω, g t v) =
          ∫ t in Set.Ioc 0 T, ∫ v in Ω, (1 / 2 : ℝ) * g t v := by
      intro g
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ (integral_const_mul _ _).symm)
    rw [hfactor, hfactor, hfactor]
    simp_rw [hpt]
    exact integral_iterated_add_const_mul ε
      (integrable_uncurry_const_mul (1 / 2 : ℝ) hint_cost₀)
      (integrable_uncurry_const_mul (1 / 2 : ℝ) hint_cost₁)
  have hpde_exp : ∀ ε : ℝ,
      (∫ t in Set.Ioc 0 T, ∫ v in Ω,
        (dtpsi v t + ⟪controlledDrift Ω h P (fun v' t' ↦ f v' t' + ε * δf v' t') u v t,
          gradPsi v t⟫_ℝ + ∑ i : Fin d, D.diagCoeff i v * d2psi i v t) *
          (f v t + ε * δf v t)) =
      (∫ t in Set.Ioc 0 T, ∫ v in Ω,
        (dtpsi v t + ⟪controlledDrift Ω h P f u v t, gradPsi v t⟫_ℝ +
          ∑ i : Fin d, D.diagCoeff i v * d2psi i v t) * f v t) +
      ε * (∫ t in Set.Ioc 0 T, ∫ v in Ω,
        ((dtpsi v t + ⟪controlledDrift Ω h P f u v t, gradPsi v t⟫_ℝ +
          ∑ i : Fin d, D.diagCoeff i v * d2psi i v t) * δf v t +
        (∑ i : Fin d, (nonlocalDriftComponent Ω h P δf i v t - h i v) * f v t * gradPsi v t i))) +
      ε ^ 2 * (∫ t in Set.Ioc 0 T, ∫ v in Ω,
        ∑ i : Fin d, (nonlocalDriftComponent Ω h P δf i v t - h i v) * δf v t * gradPsi v t i) := by
    intro ε
    have hcongr : (∫ t in Set.Ioc 0 T, ∫ v in Ω,
          (dtpsi v t + ⟪controlledDrift Ω h P (fun v' t' ↦ f v' t' + ε * δf v' t') u v t,
            gradPsi v t⟫_ℝ + ∑ i : Fin d, D.diagCoeff i v * d2psi i v t) *
            (f v t + ε * δf v t)) =
        ∫ t in Set.Ioc 0 T, ∫ v in Ω,
          ((dtpsi v t + ⟪controlledDrift Ω h P f u v t, gradPsi v t⟫_ℝ +
            ∑ i : Fin d, D.diagCoeff i v * d2psi i v t) * f v t +
          (1 : ℝ) * (ε * ((dtpsi v t + ⟪controlledDrift Ω h P f u v t, gradPsi v t⟫_ℝ +
            ∑ i : Fin d, D.diagCoeff i v * d2psi i v t) * δf v t +
            (∑ i : Fin d,
              (nonlocalDriftComponent Ω h P δf i v t - h i v) * f v t * gradPsi v t i)) +
          ε ^ 2 * (∑ i : Fin d,
            (nonlocalDriftComponent Ω h P δf i v t - h i v) * δf v t * gradPsi v t i))) := by
      refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
      refine setIntegral_congr_fun hΩ fun v hv ↦ ?_
      rw [hdrift_pert ε hv ht, inner_add_left, inner_smul_left, RCLike.conj_to_real]
      have h1 := hinner_dPδ f v t
      have h2 := hinner_dPδ δf v t
      calc (dtpsi v t + (⟪controlledDrift Ω h P f u v t, gradPsi v t⟫_ℝ +
              ε * ⟪dPδ v t, gradPsi v t⟫_ℝ) + ∑ i : Fin d, D.diagCoeff i v * d2psi i v t) *
            (f v t + ε * δf v t)
          = (dtpsi v t + ⟪controlledDrift Ω h P f u v t, gradPsi v t⟫_ℝ +
              ∑ i : Fin d, D.diagCoeff i v * d2psi i v t) * f v t +
            (1 : ℝ) * (ε * ((dtpsi v t + ⟪controlledDrift Ω h P f u v t, gradPsi v t⟫_ℝ +
              ∑ i : Fin d, D.diagCoeff i v * d2psi i v t) * δf v t +
              ⟪dPδ v t, gradPsi v t⟫_ℝ * f v t) +
            ε ^ 2 * (⟪dPδ v t, gradPsi v t⟫_ℝ * δf v t)) := by ring
        _ = _ := by rw [h1, h2]
    have h12 : Integrable
        (Function.uncurry fun t v ↦
          ε * ((dtpsi v t + ⟪controlledDrift Ω h P f u v t, gradPsi v t⟫_ℝ +
            ∑ i : Fin d, D.diagCoeff i v * d2psi i v t) * δf v t +
            (∑ i : Fin d,
              (nonlocalDriftComponent Ω h P δf i v t - h i v) * f v t * gradPsi v t i)) +
          ε ^ 2 * (∑ i : Fin d,
            (nonlocalDriftComponent Ω h P δf i v t - h i v) * δf v t * gradPsi v t i))
        ((volume.restrict (Set.Ioc 0 T)).prod (volume.restrict Ω)) :=
      integrable_uncurry_add (integrable_uncurry_const_mul ε hint_pde₁)
        (integrable_uncurry_const_mul (ε ^ 2) hint_pde₂)
    rw [hcongr]
    have hstep1 := integral_iterated_add_const_mul (1 : ℝ) hint_pde₀ h12
    have hstep2 := integral_iterated_add_const_mul (ε ^ 2)
      (integrable_uncurry_const_mul ε hint_pde₁) hint_pde₂
    rw [hstep1, one_mul, hstep2]
    have hpull : (∫ t in Set.Ioc 0 T, ∫ v in Ω, ε *
          ((dtpsi v t + ⟪controlledDrift Ω h P f u v t, gradPsi v t⟫_ℝ +
            ∑ i : Fin d, D.diagCoeff i v * d2psi i v t) * δf v t +
          (∑ i : Fin d,
            (nonlocalDriftComponent Ω h P δf i v t - h i v) * f v t * gradPsi v t i))) =
        ε * (∫ t in Set.Ioc 0 T, ∫ v in Ω,
          ((dtpsi v t + ⟪controlledDrift Ω h P f u v t, gradPsi v t⟫_ℝ +
            ∑ i : Fin d, D.diagCoeff i v * d2psi i v t) * δf v t +
          (∑ i : Fin d,
            (nonlocalDriftComponent Ω h P δf i v t - h i v) * f v t * gradPsi v t i))) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
      dsimp only
      rw [integral_const_mul]
    rw [hpull]
    ring
  have hfubini_combine :
      costFunctional Ω T vTarget s γ δf u +
        (∫ t in Set.Ioc 0 T, ∫ v in Ω,
          ((dtpsi v t + ⟪controlledDrift Ω h P f u v t, gradPsi v t⟫_ℝ +
            ∑ i : Fin d, D.diagCoeff i v * d2psi i v t) * δf v t +
          (∑ i : Fin d,
            (nonlocalDriftComponent Ω h P δf i v t - h i v) * f v t * gradPsi v t i))) =
      ∫ t in Set.Ioc 0 T, ∫ v in Ω,
        adjointBackwardResidual Ω vTarget s γ h P D f u dtpsi gradPsi d2psi v t * δf v t := by
    let μT : Measure ℝ := volume.restrict (Set.Ioc 0 T)
    let μΩ : Measure (Fin d → ℝ) := volume.restrict Ω
    have hae_cost₁ := (integrable_uncurry_const_mul (1 / 2 : ℝ) hint_cost₁).prod_right_ae
    have hae_pde₁ := hint_pde₁.prod_right_ae
    have hae_mem : ∀ᵐ t ∂μT, t ∈ Set.Ioc 0 T := ae_restrict_mem measurableSet_Ioc
    have hswap_t : ∀ t ∈ Set.Ioc 0 T,
        (∫ v in Ω,
          ∑ i : Fin d, (nonlocalDriftComponent Ω h P δf i v t - h i v) * f v t * gradPsi v t i) =
        ∫ v in Ω,
          (∑ i : Fin d,
            adjointNonlocalOp Ω P f (fun j v' t' ↦ gradPsi v' t' j) i v t) * δf v t := by
      intro t ht
      have hint_term : ∀ i ∈ (Finset.univ : Finset (Fin d)),
          Integrable (fun v ↦
            (nonlocalDriftComponent Ω h P δf i v t - h i v) * f v t * gradPsi v t i) μΩ := by
        intro i _
        refine (hint_fubini i ht).integral_prod_right.congr (Filter.Eventually.of_forall fun v ↦ ?_)
        simp only [Function.uncurry]
        have hrearr : (fun vStar ↦
              P i v vStar * (vStar i - v i) * f v t * gradPsi v t i * δf vStar t) =
            (fun vStar ↦
              (P i v vStar * (vStar i - v i) * δf vStar t) * (f v t * gradPsi v t i)) := by
          ext vStar; ring
        rw [hrearr, integral_mul_const, nonlocalDriftComponent_def, add_sub_cancel_left]
        ring
      have hint_adj : ∀ i ∈ (Finset.univ : Finset (Fin d)),
          Integrable (fun v ↦
            adjointNonlocalOp Ω P f (fun j v' t' ↦ gradPsi v' t' j) i v t * δf v t) μΩ := by
        intro i _
        refine (hint_fubini i ht).integral_prod_left.congr (Filter.Eventually.of_forall fun v ↦ ?_)
        simp only [Function.uncurry]
        rw [adjointNonlocalOp_def, integral_mul_const]
      rw [integral_finset_sum_fun _ hint_term]
      have hterm_eq : (∑ i : Fin d, ∫ v in Ω,
            (nonlocalDriftComponent Ω h P δf i v t - h i v) * f v t * gradPsi v t i) =
          ∑ i : Fin d, ∫ v in Ω,
            adjointNonlocalOp Ω P f (fun j v' t' ↦ gradPsi v' t' j) i v t * δf v t := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        exact (integral_adjointNonlocalOp_mul_eq (h := h) (P := P) (f := f) (δf := δf)
          (dpsi := fun j v' t' ↦ gradPsi v' t' j) (hint_fubini i ht)).symm
      rw [hterm_eq, ← integral_finset_sum_fun _ hint_adj]
      refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
      dsimp only
      rw [Finset.sum_mul]
    rw [costFunctional_def]
    have hcost_pull : (1 / 2 : ℝ) * (∫ t, ∫ v, costIntegrand vTarget s γ δf u v t ∂μΩ ∂μT) =
        ∫ t, ∫ v, (1 / 2 : ℝ) * costIntegrand vTarget s γ δf u v t ∂μΩ ∂μT := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ (integral_const_mul _ _).symm)
    rw [hcost_pull]
    have hsum1 := integral_iterated_add_const_mul (1 : ℝ)
      (integrable_uncurry_const_mul (1 / 2 : ℝ) hint_cost₁) hint_pde₁
    rw [one_mul] at hsum1
    rw [← hsum1]
    simp_rw [one_mul]
    refine integral_congr_ae ?_
    filter_upwards [hae_mem, hae_cost₁, hae_pde₁] with t ht hct hpt
    have hct' : Integrable (fun v ↦ (1 / 2 : ℝ) * costIntegrand vTarget s γ δf u v t) μΩ := hct
    have hpt' : Integrable (fun v ↦
        (dtpsi v t + ⟪controlledDrift Ω h P f u v t, gradPsi v t⟫_ℝ +
          ∑ i : Fin d, D.diagCoeff i v * d2psi i v t) * δf v t +
        (∑ i : Fin d,
          (nonlocalDriftComponent Ω h P δf i v t - h i v) * f v t * gradPsi v t i)) μΩ := hpt
    have hint_nonlocal_sum : Integrable (fun v ↦
        ∑ i : Fin d,
          (nonlocalDriftComponent Ω h P δf i v t - h i v) * f v t * gradPsi v t i) μΩ :=
      integrable_finset_sum_fun _ fun i _ ↦ by
        refine (hint_fubini i ht).integral_prod_right.congr (Filter.Eventually.of_forall fun v ↦ ?_)
        simp only [Function.uncurry]
        have hrearr : (fun vStar ↦
              P i v vStar * (vStar i - v i) * f v t * gradPsi v t i * δf vStar t) =
            (fun vStar ↦
              (P i v vStar * (vStar i - v i) * δf vStar t) * (f v t * gradPsi v t i)) := by
          ext vStar; ring
        rw [hrearr, integral_mul_const, nonlocalDriftComponent_def, add_sub_cancel_left]
        ring
    have hint_lin : Integrable (fun v ↦
        (dtpsi v t + ⟪controlledDrift Ω h P f u v t, gradPsi v t⟫_ℝ +
          ∑ i : Fin d, D.diagCoeff i v * d2psi i v t) * δf v t) μΩ :=
      (hpt'.sub hint_nonlocal_sum).congr
        (Filter.Eventually.of_forall fun v ↦ add_sub_cancel_right _ _)
    have hint_adj_sum : Integrable (fun v ↦
        (∑ i : Fin d,
          adjointNonlocalOp Ω P f (fun j v' t' ↦ gradPsi v' t' j) i v t) * δf v t) μΩ := by
      simp_rw [Finset.sum_mul]
      refine integrable_finset_sum_fun _ fun i _ ↦ ?_
      refine (hint_fubini i ht).integral_prod_left.congr (Filter.Eventually.of_forall fun v ↦ ?_)
      simp only [Function.uncurry]
      rw [adjointNonlocalOp_def, integral_mul_const]
    have hrearr_lhs : (fun v ↦
          (1 / 2 : ℝ) * costIntegrand vTarget s γ δf u v t +
          ((dtpsi v t + ⟪controlledDrift Ω h P f u v t, gradPsi v t⟫_ℝ +
            ∑ i : Fin d, D.diagCoeff i v * d2psi i v t) * δf v t +
          (∑ i : Fin d,
            (nonlocalDriftComponent Ω h P δf i v t - h i v) * f v t * gradPsi v t i))) =
        (fun v ↦
          ((1 / 2 : ℝ) * costIntegrand vTarget s γ δf u v t +
            (dtpsi v t + ⟪controlledDrift Ω h P f u v t, gradPsi v t⟫_ℝ +
              ∑ i : Fin d, D.diagCoeff i v * d2psi i v t) * δf v t) +
          (∑ i : Fin d,
            (nonlocalDriftComponent Ω h P δf i v t - h i v) * f v t * gradPsi v t i)) := by
      ext v; ring
    have hrearr_rhs : (fun v ↦
          adjointBackwardResidual Ω vTarget s γ h P D f u dtpsi gradPsi d2psi v t * δf v t) =
        (fun v ↦
          ((1 / 2 : ℝ) * costIntegrand vTarget s γ δf u v t +
            (dtpsi v t + ⟪controlledDrift Ω h P f u v t, gradPsi v t⟫_ℝ +
              ∑ i : Fin d, D.diagCoeff i v * d2psi i v t) * δf v t) +
          (∑ i : Fin d,
            adjointNonlocalOp Ω P f (fun j v' t' ↦ gradPsi v' t' j) i v t) * δf v t) := by
      ext v
      simp only [adjointBackwardResidual, costIntegrand_def]
      ring
    have hlin_sum : Integrable (fun v ↦
        (1 / 2 : ℝ) * costIntegrand vTarget s γ δf u v t +
          (dtpsi v t + ⟪controlledDrift Ω h P f u v t, gradPsi v t⟫_ℝ +
            ∑ i : Fin d, D.diagCoeff i v * d2psi i v t) * δf v t) μΩ :=
      hct'.add hint_lin
    rw [hrearr_lhs, hrearr_rhs, integral_add hlin_sum hint_nonlocal_sum,
      integral_add hlin_sum hint_adj_sum, hswap_t t ht]
  have hpoly : (fun ε : ℝ ↦ weakLagrangianFunctional Ω T vTarget s γ h P D
        (fun v t ↦ f v t + ε * δf v t) u dtpsi gradPsi d2psi) =
      fun ε : ℝ ↦
        (weakLagrangianFunctional Ω T vTarget s γ h P D f u dtpsi gradPsi d2psi +
        ε * (∫ t in Set.Ioc 0 T, ∫ v in Ω,
          adjointBackwardResidual Ω vTarget s γ h P D f u dtpsi gradPsi d2psi v t * δf v t)) +
        ε ^ 2 * (∫ t in Set.Ioc 0 T, ∫ v in Ω,
          (∑ i : Fin d,
            (nonlocalDriftComponent Ω h P δf i v t - h i v) * δf v t * gradPsi v t i)) := by
    ext ε
    rw [weakLagrangianFunctional_def, weakLagrangianFunctional_def, hcost_exp ε, hpde_exp ε,
      ← hfubini_combine]
    ring
  rw [hpoly]
  exact hasDerivAt_quad_poly _ _ _

/-- First-order optimality condition (`\eqref{eq:optimcond}`):
`γ u(v, t) + ∇ψ(v, t) = 0`. -/
def IsOptimalityCondition (γ : ℝ)
    (u : (Fin d → ℝ) → ℝ → EuclideanSpace ℝ (Fin d))
    (gradPsi : (Fin d → ℝ) → ℝ → EuclideanSpace ℝ (Fin d))
    (v : Fin d → ℝ) (t : ℝ) : Prop :=
  γ • u v t + gradPsi v t = 0

/-- Definitional expansion of `IsOptimalityCondition`. -/
theorem isOptimalityCondition_iff (γ : ℝ)
    (u : (Fin d → ℝ) → ℝ → EuclideanSpace ℝ (Fin d))
    (gradPsi : (Fin d → ℝ) → ℝ → EuclideanSpace ℝ (Fin d))
    (v : Fin d → ℝ) (t : ℝ) :
    IsOptimalityCondition γ u gradPsi v t ↔ γ • u v t + gradPsi v t = 0 := Iff.rfl

/-- If the pointwise directional variation `⟪γ u(v, t) + ∇ψ(v, t), δu⟫` vanishes for all
`δu ∈ ℝ^d`, then the optimality condition `γ u(v, t) + ∇ψ(v, t) = 0` holds. -/
theorem optimality_condition_of_inner_eq_zero {γ : ℝ}
    {u gradPsi : (Fin d → ℝ) → ℝ → EuclideanSpace ℝ (Fin d)} {v : Fin d → ℝ} {t : ℝ}
    (h : ∀ δu : EuclideanSpace ℝ (Fin d), ⟪γ • u v t + gradPsi v t, δu⟫_ℝ = 0) :
    IsOptimalityCondition γ u gradPsi v t :=
  inner_self_eq_zero.mp (h (γ • u v t + gradPsi v t))

/-- Whenever `D_u L_weak(f, u, ψ)[δu] = 0` for the residual direction `δu = γ u + ∇ψ` and
`f(v, t) > 0` a.e. on `Ω × (0, T]`, the optimality condition `γ u(v, t) + ∇ψ(v, t) = 0` holds a.e.
on `(0, T] × Ω`. -/
theorem optimality_condition_ae_of_stationary_u {Ω : Set (Fin d → ℝ)} {T γ : ℝ}
    {f : (Fin d → ℝ) → ℝ → ℝ} {u gradPsi : (Fin d → ℝ) → ℝ → EuclideanSpace ℝ (Fin d)}
    (hint : Integrable
      (Function.uncurry fun t v ↦
        ⟪γ • u v t + gradPsi v t, γ • u v t + gradPsi v t⟫_ℝ * f v t)
      ((volume.restrict (Set.Ioc 0 T)).prod (volume.restrict Ω)))
    (hf_pos : ∀ᵐ p ∂((volume.restrict (Set.Ioc 0 T)).prod (volume.restrict Ω)), 0 < f p.2 p.1)
    (hstat : ∫ t in Set.Ioc 0 T, ∫ v in Ω,
      ⟪γ • u v t + gradPsi v t, γ • u v t + gradPsi v t⟫_ℝ * f v t = 0) :
    ∀ᵐ p ∂((volume.restrict (Set.Ioc 0 T)).prod (volume.restrict Ω)),
      IsOptimalityCondition γ u gradPsi p.2 p.1 := by
  let μprod := (volume.restrict (Set.Ioc 0 T)).prod (volume.restrict Ω)
  have hnonneg : 0 ≤ᵐ[μprod]
      (Function.uncurry fun t v ↦
        ⟪γ • u v t + gradPsi v t, γ • u v t + gradPsi v t⟫_ℝ * f v t) := by
    filter_upwards [hf_pos] with p hp
    exact mul_nonneg (real_inner_self_nonneg) hp.le
  have hint_zero : ∫ p,
      (Function.uncurry fun t v ↦
        ⟪γ • u v t + gradPsi v t, γ • u v t + gradPsi v t⟫_ℝ * f v t) p ∂μprod = 0 := by
    rw [integral_prod _ hint]
    exact hstat
  have hae_zero := (integral_eq_zero_iff_of_nonneg_ae hnonneg hint).mp hint_zero
  filter_upwards [hae_zero, hf_pos] with p hp_eq hp_pos
  have hinner0 : ⟪γ • u p.2 p.1 + gradPsi p.2 p.1, γ • u p.2 p.1 + gradPsi p.2 p.1⟫_ℝ = 0 :=
    (mul_eq_zero.mp hp_eq).resolve_right hp_pos.ne'
  exact inner_self_eq_zero.mp hinner0

/-- Whenever `D_f L_weak(f, u, ψ)[δf] = 0` in the direction `δf = R_adj`, the adjoint backward
equation (`\eqref{eq:hj}`) holds a.e. on `(0, T] × Ω`. -/
theorem adjoint_backward_ae_of_stationary_f {Ω : Set (Fin d → ℝ)} {T : ℝ}
    {vTarget : Fin d → ℝ} {s : Fin d → (Fin d → ℝ) → ℝ} {γ : ℝ}
    {h : Fin d → (Fin d → ℝ) → ℝ} {P : Fin d → (Fin d → ℝ) → (Fin d → ℝ) → ℝ}
    {D : EllipticDiagDiffusion d Ω}
    {f : (Fin d → ℝ) → ℝ → ℝ} {u : (Fin d → ℝ) → ℝ → EuclideanSpace ℝ (Fin d)}
    {dtpsi : (Fin d → ℝ) → ℝ → ℝ} {gradPsi : (Fin d → ℝ) → ℝ → EuclideanSpace ℝ (Fin d)}
    {d2psi : Fin d → (Fin d → ℝ) → ℝ → ℝ}
    (hint : Integrable
      (Function.uncurry fun t v ↦
        adjointBackwardResidual Ω vTarget s γ h P D f u dtpsi gradPsi d2psi v t *
          adjointBackwardResidual Ω vTarget s γ h P D f u dtpsi gradPsi d2psi v t)
      ((volume.restrict (Set.Ioc 0 T)).prod (volume.restrict Ω)))
    (hstat : ∫ t in Set.Ioc 0 T, ∫ v in Ω,
      adjointBackwardResidual Ω vTarget s γ h P D f u dtpsi gradPsi d2psi v t *
        adjointBackwardResidual Ω vTarget s γ h P D f u dtpsi gradPsi d2psi v t = 0) :
    ∀ᵐ p ∂((volume.restrict (Set.Ioc 0 T)).prod (volume.restrict Ω)),
      IsAdjointBackwardSolution Ω vTarget s γ h P D f u dtpsi gradPsi d2psi p.2 p.1 := by
  let μprod := (volume.restrict (Set.Ioc 0 T)).prod (volume.restrict Ω)
  have hnonneg : 0 ≤ᵐ[μprod]
      (Function.uncurry fun t v ↦
        adjointBackwardResidual Ω vTarget s γ h P D f u dtpsi gradPsi d2psi v t *
          adjointBackwardResidual Ω vTarget s γ h P D f u dtpsi gradPsi d2psi v t) :=
    Filter.Eventually.of_forall fun _ ↦ mul_self_nonneg _
  have hint_zero : ∫ p,
      (Function.uncurry fun t v ↦
        adjointBackwardResidual Ω vTarget s γ h P D f u dtpsi gradPsi d2psi v t *
          adjointBackwardResidual Ω vTarget s γ h P D f u dtpsi gradPsi d2psi v t)
        p ∂μprod = 0 := by
    rw [integral_prod _ hint]
    exact hstat
  have hae_zero := (integral_eq_zero_iff_of_nonneg_ae hnonneg hint).mp hint_zero
  filter_upwards [hae_zero] with p hp_eq
  exact mul_self_eq_zero.mp hp_eq

/-- Whenever `D_ψ L(f, u, ψ)[δψ] = 0` in the direction `δψ = R_FP`, the forward Fokker--Planck
residual vanishes a.e. on `(0, T] × Ω`. -/
theorem fp_residual_ae_of_stationary_psi {Ω : Set (Fin d → ℝ)} {T : ℝ}
    {fpResidual : (Fin d → ℝ) → ℝ → ℝ}
    (hint : Integrable
      (Function.uncurry fun t v ↦ fpResidual v t * fpResidual v t)
      ((volume.restrict (Set.Ioc 0 T)).prod (volume.restrict Ω)))
    (hstat : ∫ t in Set.Ioc 0 T, ∫ v in Ω, fpResidual v t * fpResidual v t = 0) :
    ∀ᵐ p ∂((volume.restrict (Set.Ioc 0 T)).prod (volume.restrict Ω)),
      fpResidual p.2 p.1 = 0 := by
  let μprod := (volume.restrict (Set.Ioc 0 T)).prod (volume.restrict Ω)
  have hnonneg : 0 ≤ᵐ[μprod] (Function.uncurry fun t v ↦ fpResidual v t * fpResidual v t) :=
    Filter.Eventually.of_forall fun _ ↦ mul_self_nonneg _
  have hint_zero : ∫ p,
      (Function.uncurry fun t v ↦ fpResidual v t * fpResidual v t) p ∂μprod = 0 := by
    rw [integral_prod _ hint]
    exact hstat
  have hae_zero := (integral_eq_zero_iff_of_nonneg_ae hnonneg hint).mp hint_zero
  filter_upwards [hae_zero] with p hp_eq
  exact mul_self_eq_zero.mp hp_eq

/-- Explicit feedback control formula `u(v, t) = -γ⁻¹ ∇ψ(v, t)` for `γ ≠ 0` under the
optimality condition `γ u(v, t) + ∇ψ(v, t) = 0`. -/
theorem control_eq_neg_inv_smul_grad {γ : ℝ} (hγ : γ ≠ 0)
    {u gradPsi : (Fin d → ℝ) → ℝ → EuclideanSpace ℝ (Fin d)} {v : Fin d → ℝ} {t : ℝ}
    (hopt : IsOptimalityCondition γ u gradPsi v t) :
    u v t = (-γ⁻¹) • gradPsi v t := by
  have h1 : γ • u v t = -gradPsi v t := eq_neg_of_add_eq_zero_left hopt
  calc u v t = (γ⁻¹ * γ) • u v t := by rw [inv_mul_cancel₀ hγ, one_smul]
    _ = γ⁻¹ • (γ • u v t) := mul_smul _ _ _
    _ = γ⁻¹ • (-gradPsi v t) := by rw [h1]
    _ = (-γ⁻¹) • gradPsi v t := by rw [smul_neg, neg_smul]

/-- Terminal control vanishing (gradient form): if `γ u(v, T) + ∇ψ(v, T) = 0`, `∇ψ(v, T) = 0`,
and `γ ≠ 0`, then `u(v, T) = 0`. -/
theorem terminal_control_eq_zero_of_grad_eq_zero {γ : ℝ} (hγ : γ ≠ 0)
    {u gradPsi : (Fin d → ℝ) → ℝ → EuclideanSpace ℝ (Fin d)} {v : Fin d → ℝ} {T : ℝ}
    (hopt : IsOptimalityCondition γ u gradPsi v T) (hgrad : gradPsi v T = 0) :
    u v T = 0 := by
  rw [control_eq_neg_inv_smul_grad hγ hopt, hgrad, smul_zero]

/-- **Terminal control vanishing**: when the terminal condition `ψ(v, T) = 0` holds for all `v`,
`γ ≠ 0`, and the optimality condition `γ u(v, T) + ∇ψ(v, T) = 0` holds at `t = T` (with
`∇ψ` given by the Fréchet derivative `fderiv ℝ (fun x ↦ ψ x T)`), the terminal control vanishes:
`u(v, T) = 0`. -/
theorem terminal_control_eq_zero {γ : ℝ} (hγ : γ ≠ 0)
    {ψ : (Fin d → ℝ) → ℝ → ℝ} {u : (Fin d → ℝ) → ℝ → EuclideanSpace ℝ (Fin d)}
    {v : Fin d → ℝ} {T : ℝ}
    (hterm : ∀ x : Fin d → ℝ, ψ x T = 0)
    (hopt : IsOptimalityCondition γ u
      (fun x t ↦ WithLp.toLp 2 (fun i : Fin d ↦ fderiv ℝ (fun y ↦ ψ y t) x (Pi.single i 1)))
      v T) :
    u v T = 0 := by
  have hfun : (fun y : Fin d → ℝ ↦ ψ y T) = (fun _ ↦ (0 : ℝ)) := funext hterm
  have hgrad :
      WithLp.toLp 2 (fun i : Fin d ↦ fderiv ℝ (fun y ↦ ψ y T) v (Pi.single i 1)) = 0 := by
    rw [hfun]
    ext i
    simp
  exact terminal_control_eq_zero_of_grad_eq_zero hγ hopt hgrad

end OptimalitySystem

end Papers.arxiv_2503_09848

end
