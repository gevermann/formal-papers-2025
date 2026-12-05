module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yue Wan, Robert Rosenbaum,
   "High-dimensional dynamics in low-dimensional networks", arXiv:2504.13727,
   https://arxiv.org/abs/2504.13727. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.HyperbolicLinear
public import PaperLib.Analysis.ODE.LocalStability

import PaperLib.Analysis.ODE.Observability
import Mathlib.Analysis.Calculus.Deriv.Mul
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.ODE.Inhomogeneous

/-!
# Linear Recurrent Network Dynamics, Spectral Stability Margin, and First-Order Linearization

Formalization of Sections 2 and 3.1, Eq. `\label{Edzdt1}`, and Appendix B (`\label{SuppLin}`,
Eq. `\label{Edzdtgen}`) of
Yue Wan and Robert Rosenbaum, *High-dimensional dynamics in low-dimensional networks*
(`arXiv:2504.13727`).

## Main declarations

* **Linear recurrent network ODE and spectral stability margin**:
  `IsRecurrentLinearSol`, `existsUnique_recurrentLinearSol_at`,
  `HasSpectralStabilityMargin`, `HasSpectralStabilityMargin.sub_one_charpoly_re_le`,
  `HasSpectralStabilityMargin.isHurwitzStable_sub_one`,
  `isUnit_one_sub_of_isHurwitzStable`, `HasSpectralStabilityMargin.isUnit_one_sub`,
  `isUnit_complex_sub_of_isHurwitzStable`,
  `HasSpectralStabilityMargin.isUnit_complex_sub`,
  `steadyStateResponse`, `one_sub_toEuclideanLin_steadyStateResponse`,
  `toEuclideanLin_steadyStateResponse_add`,
  `eq_steadyStateResponse_of_toEuclideanLin_add`,
  `isRecurrentLinearSol_const_steadyStateResponse`,
  `exists_exp_decay_steadyState_of_isHurwitzStable`,
  `tendsto_steadyState_of_isHurwitzStable`.
* **Nonlinear equilibrium stability and first-order linearization**:
  `exists_ball_localExpDecay_of_recurrent_equilibrium`,
  `exists_ball_localExpDecay_of_joint_hasFDerivAt`,
  `recurrentVectorField_isLittleO_linearized`,
  `linearized_ode_of_perturbed_isLittleO`,
  `isRecurrentLinearSol_of_perturbed_isLittleO`,
  `perturbed_residual_isLittleO_of_isRecurrentLinearSol`.

## Source correspondence

* Section 2, Eq. `\label{Edzdt1}`, `\label{EzFP}`:
  `IsRecurrentLinearSol`, `existsUnique_recurrentLinearSol_at`,
  `steadyStateResponse`, `toEuclideanLin_steadyStateResponse_add`,
  `tendsto_steadyState_of_isHurwitzStable`.
* Section 3.1, Eq. `\label{EzDS}`, Appendix B,
  Eq. `\label{Edzdtgen}`:
  `HasSpectralStabilityMargin`, `HasSpectralStabilityMargin.isHurwitzStable_sub_one`,
  `isUnit_one_sub_of_isHurwitzStable`, `isUnit_complex_sub_of_isHurwitzStable`,
  `exists_ball_localExpDecay_of_recurrent_equilibrium`,
  `recurrentVectorField_isLittleO_linearized`,
  `linearized_ode_of_perturbed_isLittleO`,
  `isRecurrentLinearSol_of_perturbed_isLittleO`,
  `perturbed_residual_isLittleO_of_isRecurrentLinearSol`.

## Formalization Notes

* **Appendix B (`SuppLin`, line 1024)**: The displayed ODE $\tau d\mathbf{z}/dt =
  \mathbf{F}(\mathbf{z}, \boldsymbol{\eta})$ omits the leak term $-\mathbf{z}$, whereas
  Eq. `\label{EzDS}` (line 343), the fixed-point equation $\mathbf{F}(\mathbf{z}_0,
  \boldsymbol{\eta}_0) = \mathbf{z}_0$ (line 1029), the Jacobian $J = -I + \partial_{\mathbf{z}}
  \mathbf{F}(\mathbf{z}_0, \boldsymbol{\eta}_0)$ (line 1033), and Eq. `\label{Edzdtgen}` (line
  1045) all use $\tau d\mathbf{z}/dt = -\mathbf{z} + \mathbf{F}(\mathbf{z}, \boldsymbol{\eta})$.
-/

@[expose] public section

open Filter Matrix Polynomial Topology
open scoped InnerProductSpace Matrix

/-! ### 1. Linear Recurrent Network ODE, Spectral Stability Margin, and Steady State -/

namespace Papers.arxiv_2504_13727

section LinearRecurrentNetwork

variable {N : ℕ}

/-- A trajectory `z : ℝ → EuclideanSpace ℝ (Fin N)` is a global solution to the linear
recurrent network ODE `τ z'(t) = -z(t) + W z(t) + x(t)` with time constant `τ`, connectivity
matrix `W`, and external input `x`. -/
def IsRecurrentLinearSol (τ : ℝ) (W : Matrix (Fin N) (Fin N) ℝ)
    (x z : ℝ → EuclideanSpace ℝ (Fin N)) : Prop :=
  ∀ t : ℝ, HasDerivAt z (deriv z t) t ∧ τ • deriv z t = -z t + W.toEuclideanLin (z t) + x t

/-- Definitional expansion of `IsRecurrentLinearSol`. -/
theorem isRecurrentLinearSol_def (τ : ℝ) (W : Matrix (Fin N) (Fin N) ℝ)
    (x z : ℝ → EuclideanSpace ℝ (Fin N)) :
    IsRecurrentLinearSol τ W x z =
      (∀ t : ℝ, HasDerivAt z (deriv z t) t ∧
        τ • deriv z t = -z t + W.toEuclideanLin (z t) + x t) := by rfl

/-- Characterization of `IsRecurrentLinearSol`. -/
@[simp, grind =]
theorem isRecurrentLinearSol_iff {τ : ℝ} {W : Matrix (Fin N) (Fin N) ℝ}
    {x z : ℝ → EuclideanSpace ℝ (Fin N)} :
    IsRecurrentLinearSol τ W x z ↔
      ∀ t : ℝ, HasDerivAt z (deriv z t) t ∧
        τ • deriv z t = -z t + W.toEuclideanLin (z t) + x t := by rfl

/-- Existential `HasDerivAt` characterization of `IsRecurrentLinearSol`. -/
theorem isRecurrentLinearSol_iff_exists_hasDerivAt {τ : ℝ} {W : Matrix (Fin N) (Fin N) ℝ}
    {x z : ℝ → EuclideanSpace ℝ (Fin N)} :
    IsRecurrentLinearSol τ W x z ↔
      ∀ t : ℝ, ∃ dz : EuclideanSpace ℝ (Fin N),
        HasDerivAt z dz t ∧ τ • dz = -z t + W.toEuclideanLin (z t) + x t := by
  refine ⟨fun h t ↦ ⟨deriv z t, h t⟩, fun h t ↦ ?_⟩
  obtain ⟨dz, hdz, heq⟩ := h t
  rw [hdz.deriv]
  exact ⟨hdz, heq⟩

/-- Every global solution of the linear recurrent network ODE is continuous. -/
theorem IsRecurrentLinearSol.continuous {τ : ℝ} {W : Matrix (Fin N) (Fin N) ℝ}
    {x z : ℝ → EuclideanSpace ℝ (Fin N)} (hz : IsRecurrentLinearSol τ W x z) : Continuous z :=
  continuous_iff_continuousAt.2 fun t ↦ (hz t).1.continuousAt

private lemma toEuclideanLin_one_apply (v : EuclideanSpace ℝ (Fin N)) :
    (1 : Matrix (Fin N) (Fin N) ℝ).toEuclideanLin v = v := by
  rw [← toEuclideanCLM_apply, map_one, one_apply_eq_self]

private lemma toEuclideanCLM_sub_one_apply (W : Matrix (Fin N) (Fin N) ℝ)
    (v : EuclideanSpace ℝ (Fin N)) :
    toEuclideanCLM (𝕜 := ℝ) (W - 1) v = -v + W.toEuclideanLin v := by
  rw [toEuclideanCLM_apply, map_sub, LinearMap.sub_apply, toEuclideanLin_one_apply]
  abel

private lemma toEuclideanCLM_nonsing_inv_mul_apply {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : IsUnit A) (v : EuclideanSpace ℝ (Fin N)) :
    A⁻¹.toEuclideanLin (A.toEuclideanLin v) = v := by
  rw [← toEuclideanCLM_apply, ← toEuclideanCLM_apply, ← mul_apply_eq_comp, ← map_mul,
    Matrix.nonsing_inv_mul A ((Matrix.isUnit_iff_isUnit_det A).1 hA), map_one, one_apply_eq_self]

private lemma toEuclideanCLM_mul_nonsing_inv_apply {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : IsUnit A) (v : EuclideanSpace ℝ (Fin N)) :
    A.toEuclideanLin (A⁻¹.toEuclideanLin v) = v := by
  rw [← toEuclideanCLM_apply, ← toEuclideanCLM_apply, ← mul_apply_eq_comp, ← map_mul,
    Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).1 hA), map_one, one_apply_eq_self]

/-- For `τ ≠ 0`, `IsRecurrentLinearSol τ W x z` is equivalent to `ODE.IsLinearSol` for
the rescaled operator `τ⁻¹ • toEuclideanCLM (W - 1)` and forcing `t ↦ τ⁻¹ • x t`. -/
theorem isRecurrentLinearSol_iff_isLinearSol {τ : ℝ} (hτ : τ ≠ 0)
    (W : Matrix (Fin N) (Fin N) ℝ) (x z : ℝ → EuclideanSpace ℝ (Fin N)) :
    IsRecurrentLinearSol τ W x z ↔
      ODE.IsLinearSol (τ⁻¹ • toEuclideanCLM (𝕜 := ℝ) (W - 1)) (fun t ↦ τ⁻¹ • x t) z := by
  rw [ODE.isLinearSol_iff, isRecurrentLinearSol_iff_exists_hasDerivAt]
  constructor
  · intro hz t
    obtain ⟨dz, hdz, heq⟩ := hz t
    have hdz_eq : dz = (τ⁻¹ • toEuclideanCLM (𝕜 := ℝ) (W - 1)) (z t) + τ⁻¹ • x t := by
      have hmul := congrArg (fun v : EuclideanSpace ℝ (Fin N) ↦ τ⁻¹ • v) heq
      rw [smul_smul, inv_mul_cancel₀ hτ, one_smul] at hmul
      rw [hmul, smul_apply, toEuclideanCLM_sub_one_apply, ← smul_add]
    exact hdz_eq ▸ hdz
  · intro hz t
    refine ⟨(τ⁻¹ • toEuclideanCLM (𝕜 := ℝ) (W - 1)) (z t) + τ⁻¹ • x t, hz t, ?_⟩
    rw [smul_apply, toEuclideanCLM_sub_one_apply, ← smul_add, smul_smul,
      mul_inv_cancel₀ hτ, one_smul]

/-- **Existence and uniqueness for the linear recurrent network ODE**: for `τ > 0` and continuous
forcing `x`, there is a unique global solution `z` passing through `z₀` at `t₀`. -/
theorem existsUnique_recurrentLinearSol_at {τ : ℝ} (hτ : 0 < τ) (W : Matrix (Fin N) (Fin N) ℝ)
    {x : ℝ → EuclideanSpace ℝ (Fin N)} (hx : Continuous x) (z₀ : EuclideanSpace ℝ (Fin N))
    (t₀ : ℝ) :
    ∃! z : ℝ → EuclideanSpace ℝ (Fin N), z t₀ = z₀ ∧ IsRecurrentLinearSol τ W x z := by
  have hcont : Continuous (fun t ↦ τ⁻¹ • x t) :=
    continuous_const.smul (f := fun _ : ℝ ↦ τ⁻¹) hx
  obtain ⟨z, hz, huniq⟩ :=
    (τ⁻¹ • toEuclideanCLM (𝕜 := ℝ) (W - 1)).existsUnique_hasDerivAt_add hcont z₀ t₀
  refine ⟨z, ⟨hz.1, (isRecurrentLinearSol_iff_isLinearSol hτ.ne' W x z).2
    (ODE.isLinearSol_iff.2 hz.2)⟩, ?_⟩
  intro y hy
  exact huniq y ⟨hy.1, ODE.isLinearSol_iff.1
    ((isRecurrentLinearSol_iff_isLinearSol hτ.ne' W x y).1 hy.2)⟩

/-- A real square matrix `W` has **spectral stability margin `d`** if `0 < d` and every complex
root `μ` of `W.charpoly` satisfies `μ.re ≤ 1 - d`. -/
def HasSpectralStabilityMargin (W : Matrix (Fin N) (Fin N) ℝ) (d : ℝ) : Prop :=
  0 < d ∧ ∀ μ : ℂ, Polynomial.aeval μ W.charpoly = 0 → μ.re ≤ 1 - d

/-- Definitional expansion of `HasSpectralStabilityMargin`. -/
theorem hasSpectralStabilityMargin_def (W : Matrix (Fin N) (Fin N) ℝ) (d : ℝ) :
    HasSpectralStabilityMargin W d =
      (0 < d ∧ ∀ μ : ℂ, Polynomial.aeval μ W.charpoly = 0 → μ.re ≤ 1 - d) := by rfl

/-- Characterization of `HasSpectralStabilityMargin`. -/
@[simp, grind =]
theorem hasSpectralStabilityMargin_iff {W : Matrix (Fin N) (Fin N) ℝ} {d : ℝ} :
    HasSpectralStabilityMargin W d ↔
      0 < d ∧ ∀ μ : ℂ, Polynomial.aeval μ W.charpoly = 0 → μ.re ≤ 1 - d := by rfl

private lemma aeval_charpoly_add_one_of_sub_one {W : Matrix (Fin N) (Fin N) ℝ} {z : ℂ}
    (hz : Polynomial.aeval z (W - 1).charpoly = 0) :
    Polynomial.aeval (z + 1) W.charpoly = 0 := by
  have haeval_sub : (W - 1).map (algebraMap ℝ ℂ) = W.map (algebraMap ℝ ℂ) - 1 := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  have hchar_sub : Polynomial.aeval z (W - 1).charpoly =
      ((W - 1).map (algebraMap ℝ ℂ)).charpoly.eval z := by
    rw [Matrix.charpoly_map, Polynomial.eval_map_algebraMap]
  rw [hchar_sub, Matrix.eval_charpoly, ← Matrix.exists_mulVec_eq_zero_iff] at hz
  obtain ⟨v, hv, hmv⟩ := hz
  have hmv' : W.map (algebraMap ℝ ℂ) *ᵥ v = (z + 1) • v := by
    rw [haeval_sub] at hmv
    ext i
    have hi := congrFun hmv i
    simp only [Matrix.sub_mulVec, Matrix.scalar_apply, Matrix.mulVec_diagonal, Matrix.one_mulVec,
      Pi.sub_apply, Pi.zero_apply] at hi
    simp only [Pi.smul_apply, smul_eq_mul]
    linear_combination -hi
  have hchar_W : Polynomial.aeval (z + 1) W.charpoly =
      (W.map (algebraMap ℝ ℂ)).charpoly.eval (z + 1) := by
    rw [Matrix.charpoly_map, Polynomial.eval_map_algebraMap]
  rw [hchar_W, Matrix.eval_charpoly, ← Matrix.exists_mulVec_eq_zero_iff]
  refine ⟨v, hv, ?_⟩
  ext i
  have hi := congrFun hmv' i
  simp only [Matrix.sub_mulVec, Matrix.scalar_apply, Matrix.mulVec_diagonal, Pi.sub_apply,
    Pi.zero_apply]
  simp only [Pi.smul_apply, smul_eq_mul] at hi
  linear_combination -hi

/-- A spectral stability margin `d` on `W` gives the uniform spectral upper bound `z.re ≤ -d` on
every root `z` of `(W - 1).charpoly`. -/
theorem HasSpectralStabilityMargin.sub_one_charpoly_re_le {W : Matrix (Fin N) (Fin N) ℝ} {d : ℝ}
    (hW : HasSpectralStabilityMargin W d) {z : ℂ}
    (hz : Polynomial.aeval z (W - 1).charpoly = 0) :
    z.re ≤ -d := by
  have hre := hW.2 (z + 1) (aeval_charpoly_add_one_of_sub_one hz)
  simp only [Complex.add_re, Complex.one_re] at hre
  linarith

/-- A matrix `W` with spectral stability margin `d > 0` has Hurwitz-stable Jacobian `W - 1`. -/
theorem HasSpectralStabilityMargin.isHurwitzStable_sub_one {W : Matrix (Fin N) (Fin N) ℝ} {d : ℝ}
    (hW : HasSpectralStabilityMargin W d) : (W - 1).IsHurwitzStable := by
  rw [Matrix.isHurwitzStable_iff]
  intro z hz
  exact (hW.sub_one_charpoly_re_le hz).trans_lt (neg_lt_zero.2 hW.1)

private lemma isUnit_of_sub_one_isHurwitzStable_complex {W : Matrix (Fin N) (Fin N) ℝ}
    (hW : (W - 1).IsHurwitzStable) (ω : ℝ) :
    IsUnit (((1 : ℂ) + (ω : ℂ) * Complex.I) • (1 : Matrix (Fin N) (Fin N) ℂ) -
      W.map Complex.ofReal) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨v, hv, hmv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  have heig : ((W - 1).map (algebraMap ℝ ℂ)) *ᵥ v = ((ω : ℂ) * Complex.I) • v := by
    have hmap : (W - 1).map (algebraMap ℝ ℂ) = W.map Complex.ofReal - 1 := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    rw [hmap, Matrix.sub_mulVec, Matrix.one_mulVec]
    ext i
    have hi := congrFun hmv i
    simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
    linear_combination -hi
  have hlt := (Matrix.isHurwitzStable_iff_forall_eigenvector (W - 1)).1 hW
    ((ω : ℂ) * Complex.I) v hv heig
  simp at hlt

/-- If `W - 1` is Hurwitz stable, then `1 - W` is invertible (`IsUnit (1 - W)`). -/
theorem isUnit_one_sub_of_isHurwitzStable {W : Matrix (Fin N) (Fin N) ℝ}
    (hW : (W - 1).IsHurwitzStable) : IsUnit (1 - W) := by
  have hC := isUnit_of_sub_one_isHurwitzStable_complex hW 0
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero] at hC ⊢
  intro hdet
  apply hC
  have hmat : ((1 : ℂ) + ((0 : ℝ) : ℂ) * Complex.I) • (1 : Matrix (Fin N) (Fin N) ℂ) -
      W.map Complex.ofReal = (1 - W).map Complex.ofReal := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  rw [hmat]
  change (RingHom.mapMatrix Complex.ofRealHom (1 - W)).det = 0
  rw [← RingHom.map_det]
  simp [hdet]

/-- A matrix `W` with spectral stability margin `d > 0` has invertible `1 - W`. -/
theorem HasSpectralStabilityMargin.isUnit_one_sub {W : Matrix (Fin N) (Fin N) ℝ} {d : ℝ}
    (hW : HasSpectralStabilityMargin W d) : IsUnit (1 - W) :=
  isUnit_one_sub_of_isHurwitzStable hW.isHurwitzStable_sub_one

/-- Frequency-domain resolvent invertibility: if `W - 1` is Hurwitz
stable, then `(1 - 2 π τ f i) I - W` is invertible for every `τ, f : ℝ`. -/
theorem isUnit_complex_sub_of_isHurwitzStable {W : Matrix (Fin N) (Fin N) ℝ}
    (hW : (W - 1).IsHurwitzStable) (τ f : ℝ) :
    IsUnit ((1 - 2 * (Real.pi : ℂ) * (τ : ℂ) * (f : ℂ) * Complex.I) •
      (1 : Matrix (Fin N) (Fin N) ℂ) - W.map Complex.ofReal) := by
  have h := isUnit_of_sub_one_isHurwitzStable_complex hW (-(2 * Real.pi * τ * f))
  convert h using 3
  push_cast
  ring

/-- Frequency-domain resolvent invertibility under a spectral stability margin `d > 0`. -/
theorem HasSpectralStabilityMargin.isUnit_complex_sub {W : Matrix (Fin N) (Fin N) ℝ} {d : ℝ}
    (hW : HasSpectralStabilityMargin W d) (τ f : ℝ) :
    IsUnit ((1 - 2 * (Real.pi : ℂ) * (τ : ℂ) * (f : ℂ) * Complex.I) •
      (1 : Matrix (Fin N) (Fin N) ℂ) - W.map Complex.ofReal) :=
  isUnit_complex_sub_of_isHurwitzStable hW.isHurwitzStable_sub_one τ f

/-- Steady-state network response `z_ss = (1 - W)⁻¹ x`. -/
noncomputable def steadyStateResponse (W : Matrix (Fin N) (Fin N) ℝ)
    (x : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  (1 - W)⁻¹.toEuclideanLin x

/-- Definitional expansion of `steadyStateResponse`. -/
theorem steadyStateResponse_def (W : Matrix (Fin N) (Fin N) ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    steadyStateResponse W x = (1 - W)⁻¹.toEuclideanLin x := by rfl

/-- Coordinatewise evaluation of `steadyStateResponse`. -/
@[simp, grind =]
theorem steadyStateResponse_apply (W : Matrix (Fin N) (Fin N) ℝ) (x : EuclideanSpace ℝ (Fin N))
    (i : Fin N) :
    steadyStateResponse W x i = ((1 - W)⁻¹ *ᵥ x.ofLp) i := by rfl

/-- The steady-state response to zero input is zero. -/
@[simp]
theorem steadyStateResponse_zero (W : Matrix (Fin N) (Fin N) ℝ) :
    steadyStateResponse W 0 = 0 := by
  simp [steadyStateResponse_def]

/-- When `1 - W` is invertible, `(1 - W) (steadyStateResponse W x) = x`. -/
theorem one_sub_toEuclideanLin_steadyStateResponse {W : Matrix (Fin N) (Fin N) ℝ}
    (hW : IsUnit (1 - W)) (x : EuclideanSpace ℝ (Fin N)) :
    (1 - W).toEuclideanLin (steadyStateResponse W x) = x :=
  toEuclideanCLM_mul_nonsing_inv_apply hW x

/-- Fixed-point equation `W z_ss + x = z_ss` for `steadyStateResponse W x`. -/
theorem toEuclideanLin_steadyStateResponse_add {W : Matrix (Fin N) (Fin N) ℝ}
    (hW : IsUnit (1 - W)) (x : EuclideanSpace ℝ (Fin N)) :
    W.toEuclideanLin (steadyStateResponse W x) + x = steadyStateResponse W x := by
  have h := one_sub_toEuclideanLin_steadyStateResponse hW x
  rw [map_sub, LinearMap.sub_apply, toEuclideanLin_one_apply] at h
  exact (eq_add_of_sub_eq' h).symm

/-- Uniqueness of the steady-state response solving `W z + x = z` when `1 - W` is invertible. -/
theorem eq_steadyStateResponse_of_toEuclideanLin_add {W : Matrix (Fin N) (Fin N) ℝ}
    (hW : IsUnit (1 - W)) {z x : EuclideanSpace ℝ (Fin N)}
    (hz : W.toEuclideanLin z + x = z) :
    z = steadyStateResponse W x := by
  have h1 : (1 - W).toEuclideanLin z = x := by
    rw [map_sub, LinearMap.sub_apply, toEuclideanLin_one_apply]
    exact sub_eq_of_eq_add' hz.symm
  rw [steadyStateResponse_def, ← h1]
  exact (toEuclideanCLM_nonsing_inv_mul_apply hW z).symm

/-- The constant trajectory `t ↦ steadyStateResponse W x` solves the static-forcing linear
recurrent network ODE whenever `1 - W` is invertible. -/
theorem isRecurrentLinearSol_const_steadyStateResponse {W : Matrix (Fin N) (Fin N) ℝ}
    (hW : IsUnit (1 - W)) (τ : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    IsRecurrentLinearSol τ W (fun _ ↦ x) (fun _ ↦ steadyStateResponse W x) := by
  rw [isRecurrentLinearSol_iff]
  intro t
  have hconst : HasDerivAt (fun _ : ℝ ↦ steadyStateResponse W x) 0 t :=
    hasDerivAt_const t (steadyStateResponse W x)
  refine ⟨by simpa only [hconst.deriv] using hconst, ?_⟩
  rw [hconst.deriv, smul_zero]
  have hfp := toEuclideanLin_steadyStateResponse_add hW x
  calc (0 : EuclideanSpace ℝ (Fin N))
      = -(steadyStateResponse W x) + steadyStateResponse W x := by abel
    _ = -(steadyStateResponse W x) + (W.toEuclideanLin (steadyStateResponse W x) + x) := by
          rw [hfp]
    _ = -steadyStateResponse W x + W.toEuclideanLin (steadyStateResponse W x) + x := by abel

private lemma isHurwitzStable_smul_pos {M : Matrix (Fin N) (Fin N) ℝ} (hM : M.IsHurwitzStable)
    {c : ℝ} (hc : 0 < c) : (c • M).IsHurwitzStable := by
  rw [Matrix.isHurwitzStable_iff_forall_eigenvector] at hM ⊢
  intro z v hv hmv
  have hmv' : M.map (algebraMap ℝ ℂ) *ᵥ v = ((c : ℂ)⁻¹ * z) • v := by
    have hmap : (c • M).map (algebraMap ℝ ℂ) = c • M.map (algebraMap ℝ ℂ) := by
      ext i j; simp [Complex.real_smul]
    rw [hmap, Matrix.smul_mulVec] at hmv
    have hscaled := congrArg (fun w : Fin N → ℂ ↦ c⁻¹ • w) hmv
    rw [smul_smul, inv_mul_cancel₀ hc.ne', one_smul] at hscaled
    rw [hscaled]
    ext i
    simp [Complex.real_smul, mul_assoc]
  have hre := hM ((c : ℂ)⁻¹ * z) v hv hmv'
  have hre_eq : ((c : ℂ)⁻¹ * z).re = c⁻¹ * z.re := by
    rw [← Complex.ofReal_inv, Complex.re_ofReal_mul]
  rw [hre_eq] at hre
  exact (mul_neg_iff.mp hre).elim (fun h ↦ h.2)
    (fun h ↦ False.elim (h.1.not_gt (inv_pos.2 hc)))

/-- **Uniform exponential decay toward steady state**: if `τ > 0` and `W - 1` is Hurwitz stable,
there exist `K > 0` and `α > 0` such that every solution of the static-forcing ODE
`τ z' = -z + W z + x` satisfies
`‖z t - steadyStateResponse W x‖ ≤ K * exp (-α * (t - t₀)) * ‖z t₀ - steadyStateResponse W x‖`
for all `t₀ ≤ t`. -/
theorem exists_exp_decay_steadyState_of_isHurwitzStable {τ : ℝ} (hτ : 0 < τ)
    {W : Matrix (Fin N) (Fin N) ℝ} (hW : (W - 1).IsHurwitzStable) :
    ∃ K α : ℝ, 0 < K ∧ 0 < α ∧
      ∀ (x : EuclideanSpace ℝ (Fin N)) (z : ℝ → EuclideanSpace ℝ (Fin N)),
        IsRecurrentLinearSol τ W (fun _ ↦ x) z →
        ∀ t₀ t : ℝ, t₀ ≤ t →
          ‖z t - steadyStateResponse W x‖ ≤
            K * Real.exp (-α * (t - t₀)) * ‖z t₀ - steadyStateResponse W x‖ := by
  let A : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
    τ⁻¹ • toEuclideanCLM (𝕜 := ℝ) (W - 1)
  have hA_eq : A = toEuclideanCLM (𝕜 := ℝ) (τ⁻¹ • (W - 1)) := by
    simp [A, map_smul]
  have hA : A.IsHurwitzStable := by
    rw [hA_eq, Matrix.isHurwitzStable_toEuclideanCLM_iff]
    exact isHurwitzStable_smul_pos hW (inv_pos.2 hτ)
  obtain ⟨K, α, hK, hα, hdecay⟩ := hA.exists_exp_decay
  have hu : IsUnit (1 - W) := isUnit_one_sub_of_isHurwitzStable hW
  refine ⟨K, α, hK, hα, fun x z hz t₀ t hle ↦ ?_⟩
  let zss : ℝ → EuclideanSpace ℝ (Fin N) := fun _ ↦ steadyStateResponse W x
  have hz_lin : ODE.IsLinearSol A (fun _ ↦ τ⁻¹ • x) z :=
    (isRecurrentLinearSol_iff_isLinearSol hτ.ne' W (fun _ ↦ x) z).1 hz
  have hzss_lin : ODE.IsLinearSol A (fun _ ↦ τ⁻¹ • x) zss :=
    (isRecurrentLinearSol_iff_isLinearSol hτ.ne' W (fun _ ↦ x) zss).1
      (isRecurrentLinearSol_const_steadyStateResponse hu τ x)
  have hsub : ODE.IsLinearSol A 0 (z - zss) := hzss_lin.sub_hom hz_lin
  have hsol : z t - steadyStateResponse W x =
      NormedSpace.exp ((t - t₀) • A) (z t₀ - steadyStateResponse W x) :=
    ODE.eq_exp_smul_of_isLinearSol_zero hsub t t₀
  rw [hsol]
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right (hdecay (t - t₀) (sub_nonneg.2 hle)) (norm_nonneg _))

/-- **Exponential convergence to steady state**: if `τ > 0` and `W - 1` is Hurwitz stable, every
solution of the static-forcing ODE `τ z' = -z + W z + x` converges to
`steadyStateResponse W x` as `t → +∞`. -/
theorem tendsto_steadyState_of_isHurwitzStable {τ : ℝ} (hτ : 0 < τ)
    {W : Matrix (Fin N) (Fin N) ℝ} (hW : (W - 1).IsHurwitzStable)
    (x : EuclideanSpace ℝ (Fin N)) {z : ℝ → EuclideanSpace ℝ (Fin N)}
    (hz : IsRecurrentLinearSol τ W (fun _ ↦ x) z) :
    Tendsto z atTop (𝓝 (steadyStateResponse W x)) := by
  obtain ⟨K, α, _, hα, hdecay⟩ := exists_exp_decay_steadyState_of_isHurwitzStable hτ hW
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero_norm' (a := fun t : ℝ ↦ K * Real.exp (-α * t) *
      ‖z 0 - steadyStateResponse W x‖) ?_ ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    simpa only [Real.norm_eq_abs, abs_norm, sub_zero] using hdecay x z hz 0 t ht
  · have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-α * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 hα))
    simpa only [mul_zero, zero_mul] using
      (hexp.const_mul K).mul_const ‖z 0 - steadyStateResponse W x‖

end LinearRecurrentNetwork

/-! ### 2. Nonlinear Equilibrium Stability and First-Order Linearization (`SuppLin`, `Edzdtgen`) -/

section NonlinearLinearization

variable {N : ℕ}

/-- **Local exponential stability of a nonlinear recurrent equilibrium**:
for `τ > 0`, fixed point `F (z₀, η₀) = z₀`, and partial `z`-Jacobian `W` with `W - 1` Hurwitz
stable, every trajectory on `[0, ∞)` satisfying `τ z' = -z + F (z, η₀)` starting sufficiently
close to `z₀` stays within the `r`-ball and decays exponentially to `z₀`. -/
theorem exists_ball_localExpDecay_of_recurrent_equilibrium {τ r : ℝ} (hτ : 0 < τ) (hr : 0 < r)
    {F : (Fin N → ℝ) × (Fin N → ℝ) → (Fin N → ℝ)} {z₀ η₀ : Fin N → ℝ}
    {W : Matrix (Fin N) (Fin N) ℝ} (hfix : F (z₀, η₀) = z₀)
    (hFz : HasFDerivAt (fun z ↦ F (z, η₀)) (LinearMap.toContinuousLinearMap W.mulVecLin) z₀)
    (hW : (W - 1).IsHurwitzStable) :
    ∃ δ ∈ Set.Ioo (0 : ℝ) r, ∃ K ≥ (1 : ℝ), ∃ α > (0 : ℝ),
      ∀ z : ℝ → Fin N → ℝ, ContinuousOn z (Set.Ici 0) →
        (∀ t ∈ Set.Ici (0 : ℝ), ∃ dz : Fin N → ℝ,
          HasDerivWithinAt z dz (Set.Ici 0) t ∧ τ • dz = -z t + F (z t, η₀)) →
        ‖z 0 - z₀‖ < δ →
        ∀ t ≥ (0 : ℝ), ‖z t - z₀‖ < r ∧
          ‖z t - z₀‖ ≤ K * Real.exp (-α * t) * ‖z 0 - z₀‖ := by
  let f : (Fin N → ℝ) → (Fin N → ℝ) := fun z ↦ τ⁻¹ • (-z + F (z, η₀))
  have hf0 : f z₀ = 0 := by simp [f, hfix]
  have hfderiv : HasFDerivAt f
      (LinearMap.toContinuousLinearMap (τ⁻¹ • (W - 1)).mulVecLin) z₀ := by
    have hneg : HasFDerivAt (fun z : Fin N → ℝ ↦ -z) (-ContinuousLinearMap.id ℝ (Fin N → ℝ)) z₀ :=
      (hasFDerivAt_id z₀).neg
    have hadd := hneg.add hFz
    have hlin : (-ContinuousLinearMap.id ℝ (Fin N → ℝ)) +
        LinearMap.toContinuousLinearMap W.mulVecLin =
        LinearMap.toContinuousLinearMap (W - 1).mulVecLin := by
      ext v i
      simp
      ring
    have hsmul := hadd.const_smul τ⁻¹
    have hlin2 : τ⁻¹ • ((-ContinuousLinearMap.id ℝ (Fin N → ℝ)) +
        LinearMap.toContinuousLinearMap W.mulVecLin) =
        LinearMap.toContinuousLinearMap (τ⁻¹ • (W - 1)).mulVecLin := by
      rw [hlin]
      ext v i
      simp
    rw [hlin2] at hsmul
    exact hsmul
  have hWτ : (τ⁻¹ • (W - 1)).IsHurwitzStable :=
    isHurwitzStable_smul_pos hW (inv_pos.2 hτ)
  obtain ⟨δ, hδ, K, hK, α, hα, hdec⟩ :=
    ODE.exists_ball_localExpDecay_of_hasFDerivAt_matrix_isHurwitzStable hr hf0 hfderiv hWτ
  refine ⟨δ, hδ, K, hK, α, hα, fun z hz_cont hz_deriv hz0 t ht ↦ ?_⟩
  refine hdec z hz_cont (fun s hs ↦ ?_) hz0 t ht
  obtain ⟨dz, hdz, heq⟩ := hz_deriv s hs
  have hdz_eq : dz = f (z s) := by
    have hmul := congrArg (fun w : Fin N → ℝ ↦ τ⁻¹ • w) heq
    simpa only [f, smul_smul, inv_mul_cancel₀ hτ.ne', one_smul] using hmul
  exact hdz_eq ▸ hdz

/-- Specialization of `exists_ball_localExpDecay_of_recurrent_equilibrium` taking the joint
Fréchet derivative of `F` at `(z₀, η₀)` with partial Jacobians `W` and `B`. -/
theorem exists_ball_localExpDecay_of_joint_hasFDerivAt {τ r : ℝ} (hτ : 0 < τ) (hr : 0 < r)
    {F : (Fin N → ℝ) × (Fin N → ℝ) → (Fin N → ℝ)} {z₀ η₀ : Fin N → ℝ}
    {W B : Matrix (Fin N) (Fin N) ℝ} (hfix : F (z₀, η₀) = z₀)
    (hF : HasFDerivAt F
      ((LinearMap.toContinuousLinearMap W.mulVecLin).coprod
        (LinearMap.toContinuousLinearMap B.mulVecLin)) (z₀, η₀))
    (hW : (W - 1).IsHurwitzStable) :
    ∃ δ ∈ Set.Ioo (0 : ℝ) r, ∃ K ≥ (1 : ℝ), ∃ α > (0 : ℝ),
      ∀ z : ℝ → Fin N → ℝ, ContinuousOn z (Set.Ici 0) →
        (∀ t ∈ Set.Ici (0 : ℝ), ∃ dz : Fin N → ℝ,
          HasDerivWithinAt z dz (Set.Ici 0) t ∧ τ • dz = -z t + F (z t, η₀)) →
        ‖z 0 - z₀‖ < δ →
        ∀ t ≥ (0 : ℝ), ‖z t - z₀‖ < r ∧
          ‖z t - z₀‖ ≤ K * Real.exp (-α * t) * ‖z 0 - z₀‖ := by
  have hpair : HasFDerivAt (fun z : Fin N → ℝ ↦ (z, η₀))
      (ContinuousLinearMap.inl ℝ (Fin N → ℝ) (Fin N → ℝ)) z₀ :=
    (hasFDerivAt_id z₀).prodMk (hasFDerivAt_const η₀ z₀)
  have hFz : HasFDerivAt (fun z ↦ F (z, η₀))
      (LinearMap.toContinuousLinearMap W.mulVecLin) z₀ := by
    have hcomp := hF.comp z₀ hpair
    have hlin : ((LinearMap.toContinuousLinearMap W.mulVecLin).coprod
        (LinearMap.toContinuousLinearMap B.mulVecLin)).comp
        (ContinuousLinearMap.inl ℝ (Fin N → ℝ) (Fin N → ℝ)) =
        LinearMap.toContinuousLinearMap W.mulVecLin := by
      ext v i; simp
    simpa only [Function.comp_def, hlin] using hcomp
  exact exists_ball_localExpDecay_of_recurrent_equilibrium hτ hr hfix hFz hW

/-- **First-order `o(ε)` Taylor/Fréchet expansion of the recurrent vector field**:
around a fixed point `F (z₀, η₀) = z₀` with partial Jacobians `W` (w.r.t. `z`) and `B`
(w.r.t. `η`), any `o(ε)` state perturbation `z_p ε = z₀ + ε • z + o(ε)` under forcing
`η₀ + ε • η` satisfies `-z_p ε + F (z_p ε, η₀ + ε • η) = ε • (-z + W *ᵥ z + B *ᵥ η) + o(ε)` as
`ε → 0`. -/
theorem recurrentVectorField_isLittleO_linearized
    {F : (Fin N → ℝ) × (Fin N → ℝ) → (Fin N → ℝ)} {z₀ η₀ : Fin N → ℝ}
    {W B : Matrix (Fin N) (Fin N) ℝ} (hfix : F (z₀, η₀) = z₀)
    (hF : HasFDerivAt F
      ((LinearMap.toContinuousLinearMap W.mulVecLin).coprod
        (LinearMap.toContinuousLinearMap B.mulVecLin)) (z₀, η₀))
    {z_p : ℝ → Fin N → ℝ} {z η : Fin N → ℝ}
    (hz_p : (fun ε : ℝ ↦ z_p ε - (z₀ + ε • z)) =o[𝓝 0] id) :
    (fun ε : ℝ ↦ (-z_p ε + F (z_p ε, η₀ + ε • η)) - ε • (-z + W *ᵥ z + B *ᵥ η)) =o[𝓝 0]
      id := by
  let Φ : (Fin N → ℝ) × (Fin N → ℝ) → (Fin N → ℝ) := fun p ↦ -p.1 + F p
  let L : (Fin N → ℝ) × (Fin N → ℝ) →L[ℝ] (Fin N → ℝ) :=
    (LinearMap.toContinuousLinearMap (W - 1).mulVecLin).coprod
      (LinearMap.toContinuousLinearMap B.mulVecLin)
  have hΦ0 : Φ (z₀, η₀) = 0 := by simp [Φ, hfix]
  have hΦ_deriv : HasFDerivAt Φ L (z₀, η₀) := by
    have h1 : HasFDerivAt (fun p : (Fin N → ℝ) × (Fin N → ℝ) ↦ -p.1)
        (-ContinuousLinearMap.fst ℝ (Fin N → ℝ) (Fin N → ℝ)) (z₀, η₀) :=
      (ContinuousLinearMap.fst ℝ (Fin N → ℝ) (Fin N → ℝ)).hasFDerivAt.neg
    have hL : (-ContinuousLinearMap.fst ℝ (Fin N → ℝ) (Fin N → ℝ)) +
        ((LinearMap.toContinuousLinearMap W.mulVecLin).coprod
          (LinearMap.toContinuousLinearMap B.mulVecLin)) = L := by
      apply ContinuousLinearMap.ext
      rintro ⟨u, v⟩
      ext i
      simp [L]
      ring
    rw [← hL]
    exact h1.add hF
  let p : ℝ → (Fin N → ℝ) × (Fin N → ℝ) := fun ε ↦ (z_p ε, η₀ + ε • η)
  let δ : ℝ → (Fin N → ℝ) × (Fin N → ℝ) := fun ε ↦ p ε - (z₀, η₀)
  have hδ_split : ∀ ε : ℝ, δ ε = ε • (z, η) + (z_p ε - (z₀ + ε • z), 0) := by
    intro ε; ext i
    · simp [δ, p]; abel
    · simp [δ, p]
  have hrem : (fun ε : ℝ ↦ (z_p ε - (z₀ + ε • z), (0 : Fin N → ℝ))) =o[𝓝 0] id := by
    rw [Asymptotics.isLittleO_iff] at hz_p ⊢
    intro c hc
    filter_upwards [hz_p hc] with ε hε
    simpa [Prod.norm_def] using hε
  have hlin : (fun ε : ℝ ↦ ε • (z, η)) =O[𝓝 (0 : ℝ)] id := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨‖(z, η)‖, Eventually.of_forall fun ε ↦ ?_⟩
    rw [norm_smul, id_eq, mul_comm]
  have hδ_bigO : δ =O[𝓝 0] id := by
    have hsum := hlin.add hrem.isBigO
    simpa only [← hδ_split] using hsum
  have hp_tendsto : Tendsto p (𝓝 0) (𝓝 (z₀, η₀)) := by
    have hδ0 : Tendsto δ (𝓝 0) (𝓝 0) := hδ_bigO.trans_tendsto tendsto_id
    have hp_eq : p = fun ε ↦ (z₀, η₀) + δ ε := funext fun ε ↦ by simp [δ]
    rw [hp_eq]
    simpa using tendsto_const_nhds.add hδ0
  have hcomp : (fun ε ↦ Φ (p ε) - L (δ ε)) =o[𝓝 0] δ := by
    have hlo := hΦ_deriv.isLittleO
    have hlo' : (fun x' ↦ Φ x' - L (x' - (z₀, η₀))) =o[𝓝 (z₀, η₀)]
        fun x' ↦ x' - (z₀, η₀) := by
      simpa only [hΦ0, sub_zero] using hlo
    exact hlo'.comp_tendsto hp_tendsto
  have hmain1 : (fun ε ↦ Φ (p ε) - L (δ ε)) =o[𝓝 0] id := hcomp.trans_isBigO hδ_bigO
  have hmain2 : (fun ε ↦ L (δ ε) - ε • L (z, η)) =o[𝓝 0] id := by
    have hL_rem : (fun ε ↦ L (δ ε) - ε • L (z, η)) =
        fun ε ↦ L (z_p ε - (z₀ + ε • z), 0) := funext fun ε ↦ by
      rw [hδ_split ε, map_add, map_smul, add_sub_cancel_left]
    rw [hL_rem]
    exact (L.isBigO_comp _ _).trans_isLittleO hrem
  have hL_eval : L (z, η) = -z + W *ᵥ z + B *ᵥ η := by
    ext i; simp [L]; ring
  simpa only [Φ, p, hL_eval, sub_add_sub_cancel] using hmain1.add hmain2

private lemma eq_zero_of_smul_isLittleO_id {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : E} (hv : (fun ε : ℝ ↦ ε • v) =o[𝓝 0] id) : v = 0 := by
  rw [Asymptotics.isLittleO_iff] at hv
  by_contra hne
  have hpos : 0 < ‖v‖ := norm_pos_iff.2 hne
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (hv (half_pos hpos))
  let ε : ℝ := δ / 2
  have hε_pos : 0 < ε := half_pos hδ
  have hdist : dist ε 0 < δ := by
    change |ε - 0| < δ
    rw [sub_zero, abs_of_pos hε_pos]
    exact half_lt_self hδ
  have hle := hball hdist
  rw [norm_smul, id_eq, Real.norm_eq_abs, abs_of_pos hε_pos, mul_comm (‖v‖ / 2) ε] at hle
  have hmul : ‖v‖ ≤ ‖v‖ / 2 := le_of_mul_le_mul_left hle hε_pos
  linarith

/-- **Linearized recurrent ODE**: if a family of trajectories `z_p ε` solves
`τ z_p' = -z_p + F(z_p, η₀ + ε • η)` at time `t` and expands to first order as
`z_p ε t = z₀ + ε • z t + o(ε)` with time-derivative `dz_p ε = ε • dz + o(ε)` as `ε → 0`,
then the first-order term satisfies `τ • dz = -z t + W *ᵥ z t + B *ᵥ η t`. -/
theorem linearized_ode_of_perturbed_isLittleO {τ : ℝ}
    {F : (Fin N → ℝ) × (Fin N → ℝ) → (Fin N → ℝ)} {z₀ η₀ : Fin N → ℝ}
    {W B : Matrix (Fin N) (Fin N) ℝ} (hfix : F (z₀, η₀) = z₀)
    (hF : HasFDerivAt F
      ((LinearMap.toContinuousLinearMap W.mulVecLin).coprod
        (LinearMap.toContinuousLinearMap B.mulVecLin)) (z₀, η₀))
    {z_p : ℝ → ℝ → Fin N → ℝ} {dz_p : ℝ → Fin N → ℝ} {z η : ℝ → Fin N → ℝ} {dz : Fin N → ℝ}
    {t : ℝ} (hsol : ∀ ε : ℝ, τ • dz_p ε = -(z_p ε t) + F (z_p ε t, η₀ + ε • η t))
    (hz_p : (fun ε : ℝ ↦ z_p ε t - (z₀ + ε • z t)) =o[𝓝 0] id)
    (hdz_p : (fun ε : ℝ ↦ dz_p ε - ε • dz) =o[𝓝 0] id) :
    τ • dz = -z t + W *ᵥ z t + B *ᵥ η t := by
  have hvf := recurrentVectorField_isLittleO_linearized hfix hF (η := η t) hz_p
  have hleft : (fun ε : ℝ ↦ τ • dz_p ε - ε • (τ • dz)) =o[𝓝 0] id := by
    have hsmul := hdz_p.const_smul_left τ
    refine hsmul.congr' (Eventually.of_forall fun ε ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
    dsimp only
    rw [Pi.smul_apply, smul_sub, smul_comm τ ε dz]
  have hdiff := hleft.sub hvf
  have hzero : (fun ε : ℝ ↦ ε • ((-z t + W *ᵥ z t + B *ᵥ η t) - τ • dz)) =o[𝓝 0] id := by
    refine hdiff.congr' (Eventually.of_forall fun ε ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
    dsimp only
    rw [hsol ε, smul_sub]
    abel
  exact (sub_eq_zero.1 (eq_zero_of_smul_isLittleO_id hzero)).symm

/-- Global Euclidean-space form of `linearized_ode_of_perturbed_isLittleO`. -/
theorem isRecurrentLinearSol_of_perturbed_isLittleO {τ : ℝ}
    {F : (Fin N → ℝ) × (Fin N → ℝ) → (Fin N → ℝ)} {z₀ η₀ : Fin N → ℝ}
    {W B : Matrix (Fin N) (Fin N) ℝ} (hfix : F (z₀, η₀) = z₀)
    (hF : HasFDerivAt F
      ((LinearMap.toContinuousLinearMap W.mulVecLin).coprod
        (LinearMap.toContinuousLinearMap B.mulVecLin)) (z₀, η₀))
    {z_p : ℝ → ℝ → Fin N → ℝ} {z η : ℝ → Fin N → ℝ}
    (hsol : ∀ ε t : ℝ, HasDerivAt (z_p ε) (deriv (z_p ε) t) t ∧
      τ • deriv (z_p ε) t = -(z_p ε t) + F (z_p ε t, η₀ + ε • η t))
    (hz_p : ∀ t : ℝ, (fun ε : ℝ ↦ z_p ε t - (z₀ + ε • z t)) =o[𝓝 0] id)
    (hdz_p : ∀ t : ℝ, (fun ε : ℝ ↦ deriv (z_p ε) t - ε • deriv z t) =o[𝓝 0] id)
    (hz_diff : ∀ t : ℝ, HasDerivAt z (deriv z t) t) :
    IsRecurrentLinearSol τ W (fun t ↦ WithLp.toLp 2 (B *ᵥ η t))
      (fun t ↦ WithLp.toLp 2 (z t)) := by
  let e₂ : (Fin N → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
    ((WithLp.linearEquiv 2 ℝ (Fin N → ℝ)).symm.toContinuousLinearEquiv :
      (Fin N → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin N))
  rw [isRecurrentLinearSol_iff]
  intro t
  have hlin : τ • deriv z t = -z t + W *ᵥ z t + B *ᵥ η t :=
    linearized_ode_of_perturbed_isLittleO hfix hF (fun ε ↦ (hsol ε t).2) (hz_p t) (hdz_p t)
  have hderiv₂ : HasDerivAt (fun s ↦ WithLp.toLp 2 (z s)) (WithLp.toLp 2 (deriv z t)) t :=
    e₂.hasFDerivAt.comp_hasDerivAt t (hz_diff t)
  refine ⟨by simpa only [hderiv₂.deriv] using hderiv₂, ?_⟩
  rw [hderiv₂.deriv]
  ext i
  have hi := congrFun hlin i
  simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using hi

/-- Conversely, any solution `z` of the linearized network ODE makes
`z₀ + ε • z t` satisfy `-z + F(z, η) = τ z'` up to an `o(ε)` residual as `ε → 0`. -/
theorem perturbed_residual_isLittleO_of_isRecurrentLinearSol {τ : ℝ}
    {F : (Fin N → ℝ) × (Fin N → ℝ) → (Fin N → ℝ)} {z₀ η₀ : Fin N → ℝ}
    {W B : Matrix (Fin N) (Fin N) ℝ} (hfix : F (z₀, η₀) = z₀)
    (hF : HasFDerivAt F
      ((LinearMap.toContinuousLinearMap W.mulVecLin).coprod
        (LinearMap.toContinuousLinearMap B.mulVecLin)) (z₀, η₀))
    {η : ℝ → Fin N → ℝ} {z : ℝ → EuclideanSpace ℝ (Fin N)}
    (hz : IsRecurrentLinearSol τ W (fun t ↦ WithLp.toLp 2 (B *ᵥ η t)) z) (t : ℝ) :
    (fun ε : ℝ ↦
      τ • deriv (fun s ↦ z₀ + ε • (z s).ofLp) t -
        (-(z₀ + ε • (z t).ofLp) + F (z₀ + ε • (z t).ofLp, η₀ + ε • η t))) =o[𝓝 0] id := by
  let e₂inv : EuclideanSpace ℝ (Fin N) →L[ℝ] (Fin N → ℝ) :=
    ((WithLp.linearEquiv 2 ℝ (Fin N → ℝ)).toContinuousLinearEquiv :
      EuclideanSpace ℝ (Fin N) →L[ℝ] (Fin N → ℝ))
  have hzt_deriv : HasDerivAt (fun s ↦ (z s).ofLp) (deriv z t).ofLp t :=
    e₂inv.hasFDerivAt.comp_hasDerivAt t (hz t).1
  have hz_eq : τ • (deriv z t).ofLp = -(z t).ofLp + W *ᵥ (z t).ofLp + B *ᵥ η t := by
    ext i
    have hi := congrArg (fun v : EuclideanSpace ℝ (Fin N) ↦ v i) (hz t).2
    simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using hi
  have hvf := recurrentVectorField_isLittleO_linearized hfix hF
    (z_p := fun ε ↦ z₀ + ε • (z t).ofLp) (z := (z t).ofLp) (η := η t) (by simp)
  refine hvf.neg_left.congr' (Eventually.of_forall fun ε ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
  dsimp only
  have hder : HasDerivAt (fun s ↦ z₀ + ε • (z s).ofLp) (ε • (deriv z t).ofLp) t :=
    ((hasDerivAt_const t z₀).add (hzt_deriv.const_smul ε)).congr_deriv (by simp)
  rw [hder.deriv, smul_comm τ ε, hz_eq]
  abel

end NonlinearLinearization

end Papers.arxiv_2504_13727
