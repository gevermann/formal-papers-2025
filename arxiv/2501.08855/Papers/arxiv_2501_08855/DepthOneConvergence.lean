module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhammad Mohebujjaman, Mengying Xiao, Cheng
   Zhang, "A simple-to-implement nonlinear preconditioning of Newton's method for solving the
   steady Navier-Stokes equations", arXiv:2501.08855, https://arxiv.org/abs/2501.08855. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_08855.DepthOne

/-!
# Depth-One AAPicard–Newton Quadratic Convergence (`thm:aapn11`)

Under standard Lean axioms, this module completes Section 3.1 of Muhammad Mohebujjaman,
Mengying Xiao, and Cheng Zhang, *"A simple-to-implement nonlinear preconditioning of Newton's
method for solving the steady Navier-Stokes equations"* (`arXiv:2501.08855`):
1. Unrolls Lemma `lemma20` into the recursive step-difference bound `aapn1StepDiffSqBound` and
   higher-order remainder `aapn1HigherOrderRemainder`.
2. Proves the exact residual-combination identity `\eqref{eqn:betak02}`
   (`aapn1ResidualComb_diff_eq`) and the variational equation for $u_k - \hat{u}_k$
   (`aapn1_u_sub_uHat_eq`).
3. Establishes Theorem `thm:aapn11` (`aapn1_quadratic_convergence`, `\eqref{eqn:conv1}`), its
   optimal damping specialization $\beta_k = 1$ (`aapn1_quadratic_convergence_beta_one`,
   `\eqref{eqn:conv1beta}`), Remark 3.10 strict gain improvement
   (`aapn1_strict_gain_of_alpha_ne_zero`), concrete PDE specializations on
   `solenoidalH10Submodule Ω` and Galerkin subspaces `Vh ≤ SobolevH10Vec Ω`, and a joint
   intended-domain non-vacuity witness (`exists_nonvacuous_aapn1_convergence_witness`).

## Main declarations

- `aapn1StepDiffSqBound`, `aapn1HigherOrderRemainder`, `aapn1QuadraticRHS`.
- `aapn1ResidualComb_diff_eq`, `aapn1_u_sub_uHat_eq`,
  `formNorm_u_succ_sub_sq_le_aapn1StepDiffSqBound`, `aapn1_pre_recursion_bound`.
- `aapn1_quadratic_convergence`, `aapn1_quadratic_convergence_beta_one`,
  `aapn1_strict_gain_of_alpha_ne_zero`.
- `solenoidal_aapn1_convergence`, `solenoidal_aapn1_convergence_beta_one`,
  `galerkin_aapn1_convergence`, `galerkin_aapn1_convergence_beta_one`,
  `exists_nonvacuous_aapn1_convergence_witness`.

## Source correspondence

- Source: `AAPicardNewton_7_30_25.tex`, Section 3.1 (lines 669–862).
- Theorem `thm:aapn11` (`\eqref{eqn:conv1}`) & Remark (`\eqref{eqn:conv1beta}`):
  `aapn1_quadratic_convergence`, `aapn1_quadratic_convergence_beta_one`,
  `aapn1_strict_gain_of_alpha_ne_zero`, `solenoidal_aapn1_convergence`,
  `solenoidal_aapn1_convergence_beta_one`, `galerkin_aapn1_convergence`,
  `galerkin_aapn1_convergence_beta_one`. Note: `\eqref{eqn:betak02}` carries an intermediate proof
  typo ($u_k - u_{k-1}$ in place of $u_{k-1} - u_{k-2}$) absorbed into the higher-order
  remainder; `aapn1ResidualComb_diff_eq` proves the exact identity, and
  `aapn1_quadratic_convergence` proves `\eqref{eqn:conv1}` without requiring $\alpha_k \ne 0$
  (used in `aapn1_strict_gain_of_alpha_ne_zero`).
-/

public section

noncomputable section

namespace Papers.arxiv_2501_08855

open Bornology Set TopologicalSpace TauCeti.PDE
open scoped InnerProductSpace

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

/-! ### Section 3.1e: Quadratic Convergence (`thm:aapn11`) and Concrete PDE Specializations -/

section QuadraticConvergence

/-- Recursive upper bound for $\|u_{m+1} - u_m\|_A^2$ obtained by unrolling Lemma `lemma20`
from step $m$ down to `u10 = ‖u_1 - u_0‖_A` and residuals `r j = ‖uTilde (j + 1) - uHat j‖_A`. -/
def aapn1StepDiffSqBound (A₀ B₀ D₀ u10 : ℝ) (r : ℕ → ℝ) : ℕ → ℝ
  | 0 => u10 ^ 2
  | m + 1 => 3 * A₀ ^ 2 * aapn1StepDiffSqBound A₀ B₀ D₀ u10 r m ^ 2 +
      3 * B₀ ^ 2 * r (m + 1) ^ 4 + 3 * D₀ ^ 2 * r (m + 1) ^ 8

@[simp, grind =]
lemma aapn1StepDiffSqBound_zero (A₀ B₀ D₀ u10 : ℝ) (r : ℕ → ℝ) :
    aapn1StepDiffSqBound A₀ B₀ D₀ u10 r 0 = u10 ^ 2 := by rfl

@[simp, grind =]
lemma aapn1StepDiffSqBound_succ (A₀ B₀ D₀ u10 : ℝ) (r : ℕ → ℝ) (m : ℕ) :
    aapn1StepDiffSqBound A₀ B₀ D₀ u10 r (m + 1) =
      3 * A₀ ^ 2 * aapn1StepDiffSqBound A₀ B₀ D₀ u10 r m ^ 2 +
        3 * B₀ ^ 2 * r (m + 1) ^ 4 + 3 * D₀ ^ 2 * r (m + 1) ^ 8 := by rfl

lemma aapn1StepDiffSqBound_nonneg (A₀ B₀ D₀ u10 : ℝ) (r : ℕ → ℝ) (m : ℕ) :
    0 ≤ aapn1StepDiffSqBound A₀ B₀ D₀ u10 r m := by
  induction m with
  | zero => exact sq_nonneg u10
  | succ m ih => simp only [aapn1StepDiffSqBound_succ]; positivity

lemma aapn1StepDiffSqBound_eq_zero {A₀ B₀ D₀ u10 : ℝ} {r : ℕ → ℝ} (hu : u10 = 0)
    {m : ℕ} (hr : ∀ j ∈ Finset.Icc 1 m, r j = 0) :
    aapn1StepDiffSqBound A₀ B₀ D₀ u10 r m = 0 := by
  induction m with
  | zero => simp [hu]
  | succ m ih =>
    have hrm : r (m + 1) = 0 := hr (m + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
    have him := ih fun j hj ↦ hr j (Finset.mem_Icc.mpr
      ⟨(Finset.mem_Icc.mp hj).1, (Finset.mem_Icc.mp hj).2.trans (Nat.le_succ m)⟩)
    simp [him, hrm]

/-- Higher-order remainder term in Theorem `thm:aapn11` (`\eqref{eqn:conv1}`), depending only on
`u10 = ‖u_1 - u_0‖_A` and `r j = ‖uTilde (j + 1) - uHat j‖_A` for `1 ≤ j ≤ k - 1`. -/
def aapn1HigherOrderRemainder (M ν F C_A L β_k θ_k u10 : ℝ) (r : ℕ → ℝ) (k : ℕ) : ℝ :=
  let σ := oseenKappa M ν F; let S := 2 + 4 * σ ^ 2 * L ^ 2; let denom := 1 - σ * C_A * max 1 L
  let A₀ := (6 * ν⁻¹ * M * σ ^ 2 * C_A ^ 2) / denom; let B₀ := ((S + 6) * ν⁻¹ * M) / denom
  let D₀ := (6 * ν⁻¹ ^ 3 * M ^ 3 * S ^ 2) / denom
  let U₁ := aapn1StepDiffSqBound A₀ B₀ D₀ u10 r (k - 1)
  let U₂ := aapn1StepDiffSqBound A₀ B₀ D₀ u10 r (k - 2)
  let q1 := (ν⁻¹ * M * S / (1 - σ)) * (θ_k * β_k * σ + (1 - β_k) * C_A) * r (k - 1) ^ 2
  let q2 := (1 - β_k) * (C_A * ν⁻¹ * M * S / (1 - σ)) * r (k - 2) ^ 2
  let h := ((C_A * σ * ν⁻¹ * M + (1 - β_k) * θ_k * ν⁻¹ ^ 2 * M ^ 2) / (2 * (1 - σ))) * U₁ +
    ((3 * C_A * σ * ν⁻¹ * M + (1 - β_k) * C_A * ν⁻¹ ^ 2 * M ^ 2) / (2 * (1 - σ))) * U₂ +
    ((1 - β_k) * θ_k * ν⁻¹ ^ 2 * M ^ 2 * S ^ 2 / (2 * (1 - σ))) * r (k - 1) ^ 4 +
    ((1 - β_k) * C_A * ν⁻¹ ^ 2 * M ^ 2 * S ^ 2 / (2 * (1 - σ))) * r (k - 2) ^ 4
  (Real.sqrt (1 - max 1 L * C_A * σ))⁻¹ * h + ν⁻¹ * M * (q1 + q2 + h) * q2

/-- Right-hand side of Theorem `thm:aapn11` (`\eqref{eqn:conv1}`). -/
def aapn1QuadraticRHS {Vh : Type*} [AddCommGroup Vh] [Module ℝ Vh]
    (A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ) (M ν F C_A L : ℝ)
    (u uTilde uHat : ℕ → Vh) (α β : ℕ → ℝ) (k : ℕ) : ℝ :=
  let σ := oseenKappa M ν F; let θ := aapn1Gain A u uTilde α k
  let C := aapnEquivRatio A L σ u uHat uTilde k
  let C₁ := aapnEquivRatio A L σ u uHat uTilde (k - 1)
  let C₂ := aapnEquivRatio A L σ u uHat uTilde (k - 2)
  (ν⁻¹ * M * C₁⁻¹ ^ 2 * C / (1 - σ)) * (θ * β k * σ + (1 - β k) * C_A) *
      formNorm A (uTilde k - uHat (k - 1)) ^ 2 +
    (1 - β k) * (C_A * ν⁻¹ * M * C₂⁻¹ ^ 2 / (1 - σ)) *
      formNorm A (uTilde (k - 1) - uHat (k - 2)) ^ 2 +
    aapn1HigherOrderRemainder M ν F C_A L (β k) θ (formNorm A (u 1 - u 0))
      (fun j ↦ formNorm A (uTilde (j + 1) - uHat j)) k

/-- Explicit formula unfolding `aapn1QuadraticRHS`. -/
lemma aapn1QuadraticRHS_def {Vh : Type*} [AddCommGroup Vh] [Module ℝ Vh]
    (A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ) (M ν F C_A L : ℝ)
    (u uTilde uHat : ℕ → Vh) (α β : ℕ → ℝ) (k : ℕ) :
    aapn1QuadraticRHS A M ν F C_A L u uTilde uHat α β k =
      let σ := oseenKappa M ν F; let θ := aapn1Gain A u uTilde α k
      let C := aapnEquivRatio A L σ u uHat uTilde k
      let C₁ := aapnEquivRatio A L σ u uHat uTilde (k - 1)
      let C₂ := aapnEquivRatio A L σ u uHat uTilde (k - 2)
      (ν⁻¹ * M * C₁⁻¹ ^ 2 * C / (1 - σ)) * (θ * β k * σ + (1 - β k) * C_A) *
          formNorm A (uTilde k - uHat (k - 1)) ^ 2 +
        (1 - β k) * (C_A * ν⁻¹ * M * C₂⁻¹ ^ 2 / (1 - σ)) *
          formNorm A (uTilde (k - 1) - uHat (k - 2)) ^ 2 +
        aapn1HigherOrderRemainder M ν F C_A L (β k) θ (formNorm A (u 1 - u 0))
          (fun j ↦ formNorm A (uTilde (j + 1) - uHat j)) k := by rfl

/-- Vanishing of `aapn1HigherOrderRemainder` when `u10 = 0` and intermediate residuals vanish. -/
lemma aapn1HigherOrderRemainder_eq_zero {M ν F C_A L β_k θ_k u10 : ℝ} {r : ℕ → ℝ}
    {k : ℕ} (hk : 3 ≤ k) (hu : u10 = 0) (hr : ∀ j ∈ Finset.Icc 1 (k - 1), r j = 0) :
    aapn1HigherOrderRemainder M ν F C_A L β_k θ_k u10 r k = 0 := by
  have hr1 : r (k - 1) = 0 := hr (k - 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
  have hr2 : r (k - 2) = 0 := hr (k - 2) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  have hr' : ∀ j ∈ Finset.Icc 1 (k - 2), r j = 0 := fun j hj ↦
    hr j (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1, (Finset.mem_Icc.mp hj).2.trans (by omega)⟩)
  dsimp only [aapn1HigherOrderRemainder]
  rw [hr1, hr2, aapn1StepDiffSqBound_eq_zero hu hr, aapn1StepDiffSqBound_eq_zero hu hr']
  simp

lemma aapn1HigherOrderRemainder_nonneg {M ν F C_A L β_k θ_k u10 : ℝ} {r : ℕ → ℝ} {k : ℕ}
    (hν : 0 < ν) (hM : 0 ≤ M) (hF : 0 ≤ F) (hCA : 0 < C_A) (hβ0 : 0 ≤ β_k) (hβ1 : β_k ≤ 1)
    (hθ : 0 ≤ θ_k) (hσ : oseenKappa M ν F < 1) :
    0 ≤ aapn1HigherOrderRemainder M ν F C_A L β_k θ_k u10 r k := by
  dsimp only [aapn1HigherOrderRemainder]
  have hσ_nn : 0 ≤ oseenKappa M ν F := oseenKappa_nonneg hM hF
  have h1mσ : 0 < 1 - oseenKappa M ν F := sub_pos.mpr hσ
  have h1mβ : 0 ≤ 1 - β_k := sub_nonneg.mpr hβ1
  have hU1 := aapn1StepDiffSqBound_nonneg
    ((6 * ν⁻¹ * M * oseenKappa M ν F ^ 2 * C_A ^ 2) / (1 - oseenKappa M ν F * C_A * max 1 L))
    (((2 + 4 * oseenKappa M ν F ^ 2 * L ^ 2 + 6) * ν⁻¹ * M) /
      (1 - oseenKappa M ν F * C_A * max 1 L))
    ((6 * ν⁻¹ ^ 3 * M ^ 3 * (2 + 4 * oseenKappa M ν F ^ 2 * L ^ 2) ^ 2) /
      (1 - oseenKappa M ν F * C_A * max 1 L)) u10 r (k - 1)
  have hU2 := aapn1StepDiffSqBound_nonneg
    ((6 * ν⁻¹ * M * oseenKappa M ν F ^ 2 * C_A ^ 2) / (1 - oseenKappa M ν F * C_A * max 1 L))
    (((2 + 4 * oseenKappa M ν F ^ 2 * L ^ 2 + 6) * ν⁻¹ * M) /
      (1 - oseenKappa M ν F * C_A * max 1 L))
    ((6 * ν⁻¹ ^ 3 * M ^ 3 * (2 + 4 * oseenKappa M ν F ^ 2 * L ^ 2) ^ 2) /
      (1 - oseenKappa M ν F * C_A * max 1 L)) u10 r (k - 2)
  positivity

private lemma mul_bStar_abs_le {E : Type*} [AddCommGroup E] [Module ℝ E]
    {A : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {bStar : E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {M : ℝ}
    (hbBound : ∀ x y z : E, |bStar x y z| ≤ M * formNorm A x * formNorm A y * formNorm A z)
    (x y v : E) {bx by_ : ℝ} (hM : 0 ≤ M) (hx : formNorm A x ≤ bx) (hy : formNorm A y ≤ by_) :
    |bStar x y v| ≤ M * bx * by_ * formNorm A v :=
  (hbBound x y v).trans (mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left hx hM)
    hy (formNorm_nonneg A _) (mul_nonneg hM (le_trans (formNorm_nonneg A _) hx)))
    (formNorm_nonneg A _))

section ProofCore

variable {Vh : Type*} [AddCommGroup Vh] [Module ℝ Vh]
  {A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} {bStar : Vh →ₗ[ℝ] Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} {ν : ℝ}
  {f : Vh →ₗ[ℝ] ℝ} {u uTilde uHat : ℕ → Vh} {α β : ℕ → ℝ}

/-- Difference identity `\eqref{eqn:betak02}` for the depth-$1$ residual combination at
$k \ge 3$. -/
lemma aapn1ResidualComb_diff_eq
    (htraj : IsAAPicardNewtonDepthOneTrajectory A bStar ν f u uTilde uHat α β)
    {k : ℕ} (hk : 3 ≤ k) (v : Vh) :
    ν * A (aapn1ResidualComb u uTilde α k) v +
      bStar (u (k - 1)) (aapn1ResidualComb u uTilde α k) v -
      α k * bStar (u (k - 1) - u (k - 2)) (uTilde (k - 1) - u (k - 2)) v +
      (1 - α k) * bStar (u (k - 1) - uHat (k - 1)) (u (k - 1) - uHat (k - 1)) v +
      α k * bStar (u (k - 2) - uHat (k - 2)) (u (k - 2) - uHat (k - 2)) v = 0 := by
  have hn1 := (isAAPicardNewtonDepthOneTrajectory_step_core htraj (k - 2)).2.2.2
  have hp1 := (isAAPicardNewtonDepthOneTrajectory_step_core htraj (k - 1)).1
  have hn2 := (isAAPicardNewtonDepthOneTrajectory_step_core htraj (k - 3)).2.2.2
  have hp2 := (isAAPicardNewtonDepthOneTrajectory_step_core htraj (k - 2)).1
  rw [show k - 2 + 1 = k - 1 by omega] at hn1 hp2
  rw [show k - 1 + 1 = k by omega] at hp1
  rw [show k - 3 + 1 = k - 2 by omega] at hn2
  have heq1 := oseenPicard_newton_diff_eq hn1 hp1 v
  have heq2 := oseenPicard_newton_diff_eq hn2 hp2 v
  have hsub : bStar (u (k - 2)) (uTilde (k - 1) - u (k - 2)) v =
      bStar (u (k - 1)) (uTilde (k - 1) - u (k - 2)) v -
        bStar (u (k - 1) - u (k - 2)) (uTilde (k - 1) - u (k - 2)) v := by
    simp only [map_sub, LinearMap.sub_apply]; ring
  rw [hsub] at heq2
  have hc : (1 - α k) * (ν * A (uTilde k - u (k - 1)) v +
      bStar (u (k - 1)) (uTilde k - u (k - 1)) v +
      bStar (u (k - 1) - uHat (k - 1)) (u (k - 1) - uHat (k - 1)) v) +
      α k * (ν * A (uTilde (k - 1) - u (k - 2)) v +
        (bStar (u (k - 1)) (uTilde (k - 1) - u (k - 2)) v -
          bStar (u (k - 1) - u (k - 2)) (uTilde (k - 1) - u (k - 2)) v) +
        bStar (u (k - 2) - uHat (k - 2)) (u (k - 2) - uHat (k - 2)) v) = 0 := by
    rw [heq1, heq2]; ring
  simp only [aapn1ResidualComb_def, map_add, map_sub, map_smul, LinearMap.add_apply,
    LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul] at hc ⊢; linarith

/-- Variational identity for $u_k - \hat{u}_k$ ($k \ge 3$) in Theorem `thm:aapn11`. -/
lemma aapn1_u_sub_uHat_eq
    (htraj : IsAAPicardNewtonDepthOneTrajectory A bStar ν f u uTilde uHat α β)
    {k : ℕ} (hk : 3 ≤ k) (v : Vh) :
    ν * A (u k - uHat k) v = -bStar (uHat k) (u k - uHat k) v -
      β k * bStar (aapn1ResidualComb u uTilde α k) (uTilde k) v -
      bStar (u k - uHat k) (uTilde k) v +
      α k * bStar (u k - u (k - 2)) (uTilde k - uTilde (k - 1)) v +
      (1 - β k) * bStar (u k - u (k - 1)) (aapn1ResidualComb u uTilde α k) v +
      (1 - β k) * α k * bStar (u (k - 1) - u (k - 2)) (uTilde (k - 1) - u (k - 2)) v -
      (1 - β k) * (1 - α k) * bStar (u (k - 1) - uHat (k - 1)) (u (k - 1) - uHat (k - 1)) v -
      (1 - β k) * α k * bStar (u (k - 2) - uHat (k - 2)) (u (k - 2) - uHat (k - 2)) v := by
  have huHat : uHat k = (1 - α k) • uTilde k + α k • uTilde (k - 1) -
      (1 - β k) • aapn1ResidualComb u uTilde α k := by
    have h := (isAAPicardNewtonDepthOneStep_iff.mp
      ((isAAPicardNewtonDepthOneTrajectory_iff.mp htraj).2 (k - 1) (by omega))).2.2.2.2.1
    rw [show k - 1 + 1 = k by omega, show k - 1 - 1 = k - 2 by omega,
      aapn1HatUpdate_eq_sub_smul_residual] at h
    rw [aapn1ResidualVec_def] at h
    rw [aapn1ResidualComb_def]; exact h
  have hn := isNewtonNSStep_iff.mp
    (isAAPicardNewtonDepthOneTrajectory_step_core htraj (k - 1)).2.2.2 v
  have hp1 := isOseenPicardStep_iff.mp
    (isAAPicardNewtonDepthOneTrajectory_step_core htraj (k - 1)).1 v
  have hp2 := isOseenPicardStep_iff.mp
    (isAAPicardNewtonDepthOneTrajectory_step_core htraj (k - 2)).1 v
  rw [show k - 1 + 1 = k by omega] at hn hp1; rw [show k - 2 + 1 = k - 1 by omega] at hp2
  have hr := aapn1ResidualComb_diff_eq htraj hk v
  have hb0 : bStar (uHat k) (u k) v - bStar (uHat k) (uHat k) v =
      bStar (uHat k) (u k - uHat k) v := by rw [map_sub, LinearMap.sub_apply]
  have hA_sub : A (u k - uHat k) v = A (u k) v - ((1 - α k) * A (uTilde k) v +
      α k * A (uTilde (k - 1)) v - (1 - β k) * A (aapn1ResidualComb u uTilde α k) v) := by
    conv_lhs => rw [map_sub, huHat]
    simp [map_add, map_sub, map_smul]
  have hb_r : bStar (u k) (uHat k) v = (1 - α k) * bStar (u k) (uTilde k) v +
      α k * bStar (u k) (uTilde (k - 1)) v -
      (1 - β k) * bStar (u k) (aapn1ResidualComb u uTilde α k) v := by
    conv_lhs => rw [huHat]
    simp [map_add, map_sub, map_smul]
  have hb_l : bStar (u k - uHat k) (uTilde k) v = bStar (u k) (uTilde k) v -
      ((1 - α k) * bStar (uTilde k) (uTilde k) v + α k * bStar (uTilde (k - 1)) (uTilde k) v -
        (1 - β k) * bStar (aapn1ResidualComb u uTilde α k) (uTilde k) v) := by
    conv_lhs => rw [map_sub, huHat]
    simp [map_add, map_sub, map_smul]
  have hcomb : (ν * A (u k) v + bStar (uHat k) (u k) v + bStar (u k) (uHat k) v -
      bStar (uHat k) (uHat k) v - f v) -
      (1 - α k) * (ν * A (uTilde k) v + bStar (u (k - 1)) (uTilde k) v - f v) -
      α k * (ν * A (uTilde (k - 1)) v + bStar (u (k - 2)) (uTilde (k - 1)) v - f v) +
      (1 - β k) * (ν * A (aapn1ResidualComb u uTilde α k) v +
        bStar (u (k - 1)) (aapn1ResidualComb u uTilde α k) v -
        α k * bStar (u (k - 1) - u (k - 2)) (uTilde (k - 1) - u (k - 2)) v +
        (1 - α k) * bStar (u (k - 1) - uHat (k - 1)) (u (k - 1) - uHat (k - 1)) v +
        α k * bStar (u (k - 2) - uHat (k - 2)) (u (k - 2) - uHat (k - 2)) v) = 0 := by
    rw [hn, hp1, hp2, hr]; ring
  rw [hA_sub, hb_l]; rw [hb_r] at hcomb
  simp only [aapn1ResidualComb_def, map_add, map_sub, map_smul, LinearMap.add_apply,
    LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul] at hcomb ⊢; linarith

/-- Recursive square bound $\|u_{m+1} - u_m\|_A^2 \le \text{aapn1StepDiffSqBound}$ for every
$m \in \mathbb{N}$ under Lemma `lemma20` hypotheses. -/
lemma formNorm_u_succ_sub_sq_le_aapn1StepDiffSqBound (hA : IsInnerProductForm A)
    {M F C_A L : ℝ} (hν : 0 < ν) (hM : 0 ≤ M) (hF : 0 ≤ F)
    (hf : ∀ v : Vh, |f v| ≤ F * formNorm A v) (hskew : ∀ w v : Vh, bStar w v v = 0)
    (hbBound : ∀ x y z : Vh, |bStar x y z| ≤ M * formNorm A x * formNorm A y * formNorm A z)
    (htraj : IsAAPicardNewtonDepthOneTrajectory A bStar ν f u uTilde uHat α β)
    (hCA : HasBoundedDepthOneWeights α C_A) (hL : HasBoundedIterates A ν F u L)
    (hσCL : oseenKappa M ν F * C_A * max 1 L < 1) (m : ℕ) :
    let σ := oseenKappa M ν F; let S := 2 + 4 * σ ^ 2 * L ^ 2; let denom := 1 - σ * C_A * max 1 L
    formNorm A (u (m + 1) - u m) ^ 2 ≤ aapn1StepDiffSqBound
      ((6 * ν⁻¹ * M * σ ^ 2 * C_A ^ 2) / denom) (((S + 6) * ν⁻¹ * M) / denom)
      ((6 * ν⁻¹ ^ 3 * M ^ 3 * S ^ 2) / denom) (formNorm A (u 1 - u 0))
      (fun j ↦ formNorm A (uTilde (j + 1) - uHat j)) m := by
  dsimp only
  set σ := oseenKappa M ν F; set S := 2 + 4 * σ ^ 2 * L ^ 2; set denom := 1 - σ * C_A * max 1 L
  set A₀ := (6 * ν⁻¹ * M * σ ^ 2 * C_A ^ 2) / denom; set B₀ := ((S + 6) * ν⁻¹ * M) / denom
  set D₀ := (6 * ν⁻¹ ^ 3 * M ^ 3 * S ^ 2) / denom
  set r : ℕ → ℝ := fun j ↦ formNorm A (uTilde (j + 1) - uHat j)
  induction m with
  | zero => simp
  | succ m ih =>
    have hstep := formNorm_u_succ_sub_le_of_aapn1 hA hν hM hF hf hskew hbBound htraj hCA hL hσCL
      (k := m + 1) (by omega)
    dsimp only at hstep
    have hC := aapnEquivRatio_spec_of_aapn1 hA hν hM hF hf hskew hbBound htraj hCA hL hσCL
      (k := m + 1) (by omega)
    set C := aapnEquivRatio A L σ u uHat uTilde (m + 1); set θ := aapn1Gain A u uTilde α (m + 2)
    have hS_nn : 0 ≤ S := by positivity
    have hCinv_sq : C⁻¹ ^ 2 ≤ S := by
      have h1 := pow_le_pow_left₀ (inv_nonneg.mpr hC.1.le) hC.2.2.2.1 2
      rwa [Real.sq_sqrt hS_nn] at h1
    have hCinv_4 : C⁻¹ ^ 4 ≤ S ^ 2 := by
      have h := pow_le_pow_left₀ (sq_nonneg C⁻¹) hCinv_sq 2; nlinarith
    have hθ_sq : θ ^ 2 ≤ 1 := by
      have hθ := aapn1Gain_mem_Icc htraj (k := m + 2) (by omega); nlinarith [hθ.1, hθ.2]
    have hβ_sq : (1 - β (m + 2)) ^ 2 ≤ 1 := by
      have hs := isAAPicardNewtonDepthOneTrajectory_step_core htraj (m + 1)
      nlinarith [hs.2.1, hs.2.2.1]
    have hdenom : 0 < denom := sub_pos.mpr hσCL
    have hc2 : ((C⁻¹ ^ 2 + 6) * ν⁻¹ * M) / denom * r (m + 1) ^ 2 ≤ B₀ * r (m + 1) ^ 2 := by
      dsimp only [B₀]; gcongr
    have hc4 : (6 * ν⁻¹ ^ 3 * M ^ 3 * (1 - β (m + 2)) ^ 2 * θ ^ 2 * C⁻¹ ^ 4) / denom *
        r (m + 1) ^ 4 ≤ D₀ * r (m + 1) ^ 4 := by
      have hmul : (1 - β (m + 2)) ^ 2 * θ ^ 2 * C⁻¹ ^ 4 ≤ S ^ 2 :=
        (mul_le_mul (mul_le_mul hβ_sq hθ_sq (sq_nonneg θ) zero_le_one) hCinv_4
          (by positivity) (by norm_num)).trans_eq (by ring)
      have hnum : 6 * ν⁻¹ ^ 3 * M ^ 3 * (1 - β (m + 2)) ^ 2 * θ ^ 2 * C⁻¹ ^ 4 ≤
          6 * ν⁻¹ ^ 3 * M ^ 3 * S ^ 2 := by
        calc 6 * ν⁻¹ ^ 3 * M ^ 3 * (1 - β (m + 2)) ^ 2 * θ ^ 2 * C⁻¹ ^ 4 =
              (6 * ν⁻¹ ^ 3 * M ^ 3) * ((1 - β (m + 2)) ^ 2 * θ ^ 2 * C⁻¹ ^ 4) := by ring
          _ ≤ (6 * ν⁻¹ ^ 3 * M ^ 3) * S ^ 2 :=
              mul_le_mul_of_nonneg_left hmul (by positivity)
          _ = 6 * ν⁻¹ ^ 3 * M ^ 3 * S ^ 2 := by ring
      dsimp only [D₀]; gcongr
    have hA₀_nn : 0 ≤ A₀ := by positivity
    have hU := mul_le_mul_of_nonneg_left ih hA₀_nn
    rw [show m + 1 - 1 = m by omega, show m + 1 + 1 = m + 2 by omega] at hstep
    rw [show m + 1 + 1 = m + 2 by omega]
    have hlin : formNorm A (u (m + 2) - u (m + 1)) ≤
        A₀ * aapn1StepDiffSqBound A₀ B₀ D₀ (formNorm A (u 1 - u 0)) r m +
          B₀ * r (m + 1) ^ 2 + D₀ * r (m + 1) ^ 4 := by linarith
    have hsq := pow_le_pow_left₀ (formNorm_nonneg A _) hlin 2
    set a := A₀ * aapn1StepDiffSqBound A₀ B₀ D₀ (formNorm A (u 1 - u 0)) r m
    set b := B₀ * r (m + 1) ^ 2; set c := D₀ * r (m + 1) ^ 4
    have h3 : (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
      nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (a - c)]
    refine hsq.trans (h3.trans_eq ?_); simp only [aapn1StepDiffSqBound_succ]; ring

private lemma aapn1_pre_recursion_div_eq {ν σ θ βk C_A M C₁inv C₂inv r₁ r₂ d₁ d₂ : ℝ}
    (hν : ν ≠ 0) (h1mσ : 1 - σ ≠ 0) :
    (θ * βk * σ * M * C₁inv ^ 2 * r₁ ^ 2 +
      (1 - βk) * ((1 / 2 : ℝ) * θ * ν⁻¹ * M ^ 2 * (d₁ ^ 2 + C₁inv ^ 4 * r₁ ^ 4)) +
      ((1 / 2 : ℝ) * C_A * σ * M * (d₁ ^ 2 + 3 * d₂ ^ 2)) +
      (1 - βk) * ((1 / 2 : ℝ) * C_A * ν⁻¹ * M ^ 2 * (d₂ ^ 2 + C₂inv ^ 4 * r₂ ^ 4)) +
      (1 - βk) * C_A * M * (C₁inv ^ 2 * r₁ ^ 2 + C₂inv ^ 2 * r₂ ^ 2)) / (ν * (1 - σ)) =
    (ν⁻¹ * M * C₁inv ^ 2 / (1 - σ)) * (θ * βk * σ + (1 - βk) * C_A) * r₁ ^ 2 +
      (1 - βk) * (C_A * ν⁻¹ * M * C₂inv ^ 2 / (1 - σ)) * r₂ ^ 2 +
      ((C_A * σ * ν⁻¹ * M + (1 - βk) * θ * ν⁻¹ ^ 2 * M ^ 2) / (2 * (1 - σ))) * d₁ ^ 2 +
      ((3 * C_A * σ * ν⁻¹ * M + (1 - βk) * C_A * ν⁻¹ ^ 2 * M ^ 2) / (2 * (1 - σ))) * d₂ ^ 2 +
      ((1 - βk) * θ * ν⁻¹ ^ 2 * M ^ 2 * C₁inv ^ 4 / (2 * (1 - σ))) * r₁ ^ 4 +
      ((1 - βk) * C_A * ν⁻¹ ^ 2 * M ^ 2 * C₂inv ^ 4 / (2 * (1 - σ))) * r₂ ^ 4 := by
  field_simp [hν, h1mσ]; ring

/-- Pre-recursion bound on $\|u_k - \hat{u}_k\|_A$ at $k \ge 3$ in Theorem `thm:aapn11`. -/
theorem aapn1_pre_recursion_bound (hA : IsInnerProductForm A) {M F C_A L : ℝ}
    (hν : 0 < ν) (hM : 0 ≤ M) (hF : 0 ≤ F) (hf : ∀ v : Vh, |f v| ≤ F * formNorm A v)
    (hskew : ∀ w v : Vh, bStar w v v = 0)
    (hbBound : ∀ x y z : Vh, |bStar x y z| ≤ M * formNorm A x * formNorm A y * formNorm A z)
    (htraj : IsAAPicardNewtonDepthOneTrajectory A bStar ν f u uTilde uHat α β)
    (hCA : HasBoundedDepthOneWeights α C_A) (hL : HasBoundedIterates A ν F u L)
    (hσ : oseenKappa M ν F < 1) (hσCL : oseenKappa M ν F * C_A * max 1 L < 1)
    {k : ℕ} (hk : 3 ≤ k) :
    let σ := oseenKappa M ν F; let θ := aapn1Gain A u uTilde α k
    let C₁ := aapnEquivRatio A L σ u uHat uTilde (k - 1)
    let C₂ := aapnEquivRatio A L σ u uHat uTilde (k - 2)
    formNorm A (u k - uHat k) ≤
      (ν⁻¹ * M * C₁⁻¹ ^ 2 / (1 - σ)) * (θ * β k * σ + (1 - β k) * C_A) *
        formNorm A (uTilde k - uHat (k - 1)) ^ 2 +
      (1 - β k) * (C_A * ν⁻¹ * M * C₂⁻¹ ^ 2 / (1 - σ)) *
        formNorm A (uTilde (k - 1) - uHat (k - 2)) ^ 2 +
      ((C_A * σ * ν⁻¹ * M + (1 - β k) * θ * ν⁻¹ ^ 2 * M ^ 2) / (2 * (1 - σ))) *
        formNorm A (u k - u (k - 1)) ^ 2 +
      ((3 * C_A * σ * ν⁻¹ * M + (1 - β k) * C_A * ν⁻¹ ^ 2 * M ^ 2) / (2 * (1 - σ))) *
        formNorm A (u (k - 1) - u (k - 2)) ^ 2 +
      ((1 - β k) * θ * ν⁻¹ ^ 2 * M ^ 2 * C₁⁻¹ ^ 4 / (2 * (1 - σ))) *
        formNorm A (uTilde k - uHat (k - 1)) ^ 4 +
      ((1 - β k) * C_A * ν⁻¹ ^ 2 * M ^ 2 * C₂⁻¹ ^ 4 / (2 * (1 - σ))) *
        formNorm A (uTilde (k - 1) - uHat (k - 2)) ^ 4 := by
  dsimp only; set v := u k - uHat k; set σ := oseenKappa M ν F; set θ := aapn1Gain A u uTilde α k
  set C₁ := aapnEquivRatio A L σ u uHat uTilde (k - 1)
  set C₂ := aapnEquivRatio A L σ u uHat uTilde (k - 2)
  set r₁ := formNorm A (uTilde k - uHat (k - 1))
  set r₂ := formNorm A (uTilde (k - 1) - uHat (k - 2))
  set d₁ := formNorm A (u k - u (k - 1)); set d₂ := formNorm A (u (k - 1) - u (k - 2))
  have hs := isAAPicardNewtonDepthOneTrajectory_step_core htraj (k - 1)
  rw [show k - 1 + 1 = k by omega] at hs
  have hβ0 : 0 ≤ β k := hs.2.1.le; have h1mβ : 0 ≤ 1 - β k := sub_nonneg.mpr hs.2.2.1
  have hθ_nn : 0 ≤ θ := (aapn1Gain_mem_Icc htraj (by omega)).1
  have hCA_nn : 0 ≤ C_A := (hasBoundedDepthOneWeights_iff.mp hCA).1.le
  have h1mσ : 0 < 1 - σ := sub_pos.mpr hσ; have hσ_nn : 0 ≤ σ := oseenKappa_nonneg hM hF
  by_cases hv0 : formNorm A v = 0
  · rw [hv0]; positivity
  · have hv_pos : 0 < formNorm A v := lt_of_le_of_ne (formNorm_nonneg A v) (Ne.symm hv0)
    have heq := aapn1_u_sub_uHat_eq htraj hk v
    rw [← formNorm_sq hA v, hskew (uHat k) v, neg_zero] at heq
    have hC₁ := aapnEquivRatio_spec_of_aapn1 hA hν hM hF hf hskew hbBound htraj hCA hL hσCL
      (k := k - 1) (by omega)
    have hC₂ := aapnEquivRatio_spec_of_aapn1 hA hν hM hF hf hskew hbBound htraj hCA hL hσCL
      (k := k - 2) (by omega)
    rw [show k - 1 + 1 = k by omega] at hC₁; rw [show k - 2 + 1 = k - 1 by omega] at hC₂
    have hu1_sq : formNorm A (u (k - 1) - uHat (k - 1)) ^ 2 = C₁⁻¹ ^ 2 * r₁ ^ 2 := by
      rw [hC₁.2.2.2.2.2, mul_pow]
    have hu2_sq : formNorm A (u (k - 2) - uHat (k - 2)) ^ 2 = C₂⁻¹ ^ 2 * r₂ ^ 2 := by
      rw [hC₂.2.2.2.2.2, mul_pow]
    have hq1 : formNorm A (uTilde k - u (k - 1)) ≤ ν⁻¹ * M * (C₁⁻¹ ^ 2 * r₁ ^ 2) := by
      rw [← hu1_sq]; simpa [show k - 1 + 1 = k by omega] using
        formNorm_uTilde_sub_u_le_sq_of_aapn1 hA hν hM hskew hbBound htraj (k := k - 1) (by omega)
    have hq2 : formNorm A (uTilde (k - 1) - u (k - 2)) ≤ ν⁻¹ * M * (C₂⁻¹ ^ 2 * r₂ ^ 2) := by
      rw [← hu2_sq]; simpa [show k - 2 + 1 = k - 1 by omega] using
        formNorm_uTilde_sub_u_le_sq_of_aapn1 hA hν hM hskew hbBound htraj (k := k - 2) (by omega)
    have hw_bd : formNorm A (aapn1ResidualComb u uTilde α k) ≤
        θ * (ν⁻¹ * M * (C₁⁻¹ ^ 2 * r₁ ^ 2)) := by
      rw [formNorm_aapn1ResidualComb_eq_gain_mul htraj (by omega)]
      exact mul_le_mul_of_nonneg_left hq1 hθ_nn
    have hut_bd : formNorm A (uTilde k) ≤ ν⁻¹ * F := by
      simpa [show k - 1 + 1 = k by omega] using
        formNorm_uTilde_le_of_aapn1 hA hν hF hf hskew htraj (k - 1)
    have hpic_bd : formNorm A (uTilde k - uTilde (k - 1)) ≤ σ * d₂ := by
      simpa [show k - 1 + 1 = k by omega, show k - 1 - 1 = k - 2 by omega] using
        formNorm_uTilde_sub_le_of_aapn1 hA hν hM hF hf hskew hbBound htraj (k := k - 1) (by omega)
    have htri_u : formNorm A (u k - u (k - 2)) ≤ d₁ + d₂ :=
      formNorm_sub_le hA (u k) (u (k - 1)) (u (k - 2))
    have hα_bd := abs_le_of_hasBoundedDepthOneWeights hCA k
    have h1mα_bd := abs_one_sub_le_of_hasBoundedDepthOneWeights hCA k
    have hb_utk : -bStar v (uTilde k) v ≤ ν * σ * formNorm A v ^ 2 := by
      have h1 := (neg_le_abs _).trans (mul_bStar_abs_le hbBound v (uTilde k) v hM le_rfl hut_bd)
      have hM_ut : M * formNorm A v * (ν⁻¹ * F) * formNorm A v = ν * σ * formNorm A v ^ 2 := by
        dsimp only [σ]; rw [oseenKappa_def]; field_simp [hν.ne']
      exact h1.trans_eq hM_ut
    have hb_wut : -(β k * bStar (aapn1ResidualComb u uTilde α k) (uTilde k) v) ≤
        θ * β k * σ * M * C₁⁻¹ ^ 2 * r₁ ^ 2 * formNorm A v := by
      have h1 := mul_le_mul_of_nonneg_left
        ((neg_le_abs _).trans (mul_bStar_abs_le hbBound _ _ v hM hw_bd hut_bd)) hβ0
      refine (show -(β k * bStar _ _ v) = β k * (-bStar _ _ v) by ring).symm ▸ h1.trans_eq ?_
      dsimp only [σ]; rw [oseenKappa_def]; field_simp [hν.ne']
    have hb_dw : (1 - β k) * bStar (u k - u (k - 1)) (aapn1ResidualComb u uTilde α k) v ≤
        (1 - β k) * ((1 / 2 : ℝ) * θ * ν⁻¹ * M ^ 2 * (d₁ ^ 2 + C₁⁻¹ ^ 4 * r₁ ^ 4)) *
          formNorm A v := by
      have h1 : (1 - β k) * bStar (u k - u (k - 1)) (aapn1ResidualComb u uTilde α k) v ≤
          (1 - β k) * (M * d₁ * (θ * (ν⁻¹ * M * (C₁⁻¹ ^ 2 * r₁ ^ 2))) * formNorm A v) :=
        mul_le_mul_of_nonneg_left
          ((le_abs_self _).trans (mul_bStar_abs_le hbBound (u k - u (k - 1))
            (aapn1ResidualComb u uTilde α k) v hM le_rfl hw_bd)) h1mβ
      have h2ab : d₁ * (C₁⁻¹ ^ 2 * r₁ ^ 2) ≤ (1 / 2 : ℝ) * (d₁ ^ 2 + C₁⁻¹ ^ 4 * r₁ ^ 4) := by
        linarith [two_mul_le_add_sq d₁ (C₁⁻¹ ^ 2 * r₁ ^ 2),
          show (C₁⁻¹ ^ 2 * r₁ ^ 2) ^ 2 = C₁⁻¹ ^ 4 * r₁ ^ 4 by ring]
      have h2 := mul_le_mul_of_nonneg_left h2ab (by positivity : 0 ≤ θ * ν⁻¹ * M ^ 2)
      calc (1 - β k) * bStar (u k - u (k - 1)) (aapn1ResidualComb u uTilde α k) v ≤
          (1 - β k) * (θ * ν⁻¹ * M ^ 2 * (d₁ * (C₁⁻¹ ^ 2 * r₁ ^ 2)) * formNorm A v) := by
            linarith [h1]
        _ ≤ (1 - β k) * (θ * ν⁻¹ * M ^ 2 * (1 / 2 * (d₁ ^ 2 + C₁⁻¹ ^ 4 * r₁ ^ 4)) *
            formNorm A v) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 (formNorm_nonneg A v)) h1mβ
        _ = (1 - β k) * ((1 / 2 : ℝ) * θ * ν⁻¹ * M ^ 2 * (d₁ ^ 2 + C₁⁻¹ ^ 4 * r₁ ^ 4)) *
            formNorm A v := by ring
    have hb_alp : α k * bStar (u k - u (k - 2)) (uTilde k - uTilde (k - 1)) v ≤
        ((1 / 2 : ℝ) * C_A * σ * M * (d₁ ^ 2 + 3 * d₂ ^ 2)) * formNorm A v := by
      have h1 : α k * bStar _ _ v ≤ C_A * (M * (d₁ + d₂) * (σ * d₂) * formNorm A v) :=
        (le_abs_self _).trans (by
          rw [abs_mul]; exact mul_le_mul hα_bd (mul_bStar_abs_le hbBound _ _ v hM htri_u hpic_bd)
            (abs_nonneg _) hCA_nn)
      have h2 : (d₁ + d₂) * d₂ ≤ (1 / 2 : ℝ) * (d₁ ^ 2 + 3 * d₂ ^ 2) := by
        linarith [two_mul_le_add_sq d₁ d₂]
      have h3 := mul_le_mul_of_nonneg_left h2 (mul_nonneg (mul_nonneg hCA_nn hM) hσ_nn)
      calc α k * bStar (u k - u (k - 2)) (uTilde k - uTilde (k - 1)) v ≤
          C_A * M * σ * ((d₁ + d₂) * d₂) * formNorm A v := by linarith
        _ ≤ ((1 / 2 : ℝ) * C_A * σ * M * (d₁ ^ 2 + 3 * d₂ ^ 2)) * formNorm A v :=
          (mul_le_mul_of_nonneg_right h3 (formNorm_nonneg A v)).trans_eq (by ring)
    have hb_t6 : (1 - β k) * α k * bStar (u (k - 1) - u (k - 2)) (uTilde (k - 1) - u (k - 2)) v ≤
        (1 - β k) * ((1 / 2 : ℝ) * C_A * ν⁻¹ * M ^ 2 * (d₂ ^ 2 + C₂⁻¹ ^ 4 * r₂ ^ 4)) *
          formNorm A v := by
      have h1 : α k * bStar (u (k - 1) - u (k - 2)) (uTilde (k - 1) - u (k - 2)) v ≤
          C_A * (M * d₂ * (ν⁻¹ * M * (C₂⁻¹ ^ 2 * r₂ ^ 2)) * formNorm A v) := by
        refine (le_abs_self _).trans ?_
        rw [abs_mul]
        exact mul_le_mul hα_bd
          (mul_bStar_abs_le hbBound (u (k - 1) - u (k - 2)) (uTilde (k - 1) - u (k - 2)) v hM
            le_rfl hq2) (abs_nonneg _) hCA_nn
      have h2ab : d₂ * (C₂⁻¹ ^ 2 * r₂ ^ 2) ≤ (1 / 2 : ℝ) * (d₂ ^ 2 + C₂⁻¹ ^ 4 * r₂ ^ 4) := by
        linarith [two_mul_le_add_sq d₂ (C₂⁻¹ ^ 2 * r₂ ^ 2),
          show (C₂⁻¹ ^ 2 * r₂ ^ 2) ^ 2 = C₂⁻¹ ^ 4 * r₂ ^ 4 by ring]
      have h3 := mul_le_mul_of_nonneg_left h2ab
        (mul_nonneg (mul_nonneg hCA_nn (inv_nonneg.mpr hν.le)) (sq_nonneg M))
      have h1_rw : C_A * (M * d₂ * (ν⁻¹ * M * (C₂⁻¹ ^ 2 * r₂ ^ 2)) * formNorm A v) =
          C_A * ν⁻¹ * M ^ 2 * (d₂ * (C₂⁻¹ ^ 2 * r₂ ^ 2)) * formNorm A v := by ring
      have h4 := mul_le_mul_of_nonneg_left
        ((h1.trans_eq h1_rw).trans (mul_le_mul_of_nonneg_right h3 (formNorm_nonneg A v))) h1mβ
      calc (1 - β k) * α k * bStar (u (k - 1) - u (k - 2)) (uTilde (k - 1) - u (k - 2)) v =
            (1 - β k) * (α k * bStar (u (k - 1) - u (k - 2)) (uTilde (k - 1) - u (k - 2)) v) := by
            ring
        _ ≤ (1 - β k) * (C_A * ν⁻¹ * M ^ 2 * (1 / 2 * (d₂ ^ 2 + C₂⁻¹ ^ 4 * r₂ ^ 4)) *
            formNorm A v) := h4
        _ = (1 - β k) * ((1 / 2 : ℝ) * C_A * ν⁻¹ * M ^ 2 * (d₂ ^ 2 + C₂⁻¹ ^ 4 * r₂ ^ 4)) *
            formNorm A v := by ring
    have hb_t78 : -(1 - β k) * (1 - α k) *
          bStar (u (k - 1) - uHat (k - 1)) (u (k - 1) - uHat (k - 1)) v -
        (1 - β k) * α k * bStar (u (k - 2) - uHat (k - 2)) (u (k - 2) - uHat (k - 2)) v ≤
        (1 - β k) * C_A * M * (C₁⁻¹ ^ 2 * r₁ ^ 2 + C₂⁻¹ ^ 2 * r₂ ^ 2) * formNorm A v := by
      have ha7 : -(1 - α k) * bStar (u (k - 1) - uHat (k - 1)) (u (k - 1) - uHat (k - 1)) v ≤
          C_A * (M * formNorm A (u (k - 1) - uHat (k - 1)) *
            formNorm A (u (k - 1) - uHat (k - 1)) * formNorm A v) := by
        refine (le_abs_self _).trans ?_
        rw [abs_mul, abs_neg]
        exact mul_le_mul h1mα_bd
          (mul_bStar_abs_le hbBound (u (k - 1) - uHat (k - 1)) (u (k - 1) - uHat (k - 1)) v
            hM le_rfl le_rfl) (abs_nonneg _) hCA_nn
      have ha8 : -(α k) * bStar (u (k - 2) - uHat (k - 2)) (u (k - 2) - uHat (k - 2)) v ≤
          C_A * (M * formNorm A (u (k - 2) - uHat (k - 2)) *
            formNorm A (u (k - 2) - uHat (k - 2)) * formNorm A v) := by
        refine (le_abs_self _).trans ?_
        rw [abs_mul, abs_neg]
        exact mul_le_mul hα_bd
          (mul_bStar_abs_le hbBound (u (k - 2) - uHat (k - 2)) (u (k - 2) - uHat (k - 2)) v
            hM le_rfl le_rfl) (abs_nonneg _) hCA_nn
      have h7 := mul_le_mul_of_nonneg_left ha7 h1mβ
      have h8 := mul_le_mul_of_nonneg_left ha8 h1mβ
      rw [show C_A * (M * formNorm A (u (k - 1) - uHat (k - 1)) *
          formNorm A (u (k - 1) - uHat (k - 1)) * formNorm A v) =
        C_A * M * (formNorm A (u (k - 1) - uHat (k - 1)) ^ 2) * formNorm A v by ring, hu1_sq] at h7
      rw [show C_A * (M * formNorm A (u (k - 2) - uHat (k - 2)) *
          formNorm A (u (k - 2) - uHat (k - 2)) * formNorm A v) =
        C_A * M * (formNorm A (u (k - 2) - uHat (k - 2)) ^ 2) * formNorm A v by ring, hu2_sq] at h8
      linarith
    have hmul : (ν * (1 - σ) * formNorm A v) * formNorm A v ≤
        (θ * β k * σ * M * C₁⁻¹ ^ 2 * r₁ ^ 2 +
          (1 - β k) * ((1 / 2 : ℝ) * θ * ν⁻¹ * M ^ 2 * (d₁ ^ 2 + C₁⁻¹ ^ 4 * r₁ ^ 4)) +
          ((1 / 2 : ℝ) * C_A * σ * M * (d₁ ^ 2 + 3 * d₂ ^ 2)) +
          (1 - β k) * ((1 / 2 : ℝ) * C_A * ν⁻¹ * M ^ 2 * (d₂ ^ 2 + C₂⁻¹ ^ 4 * r₂ ^ 4)) +
          (1 - β k) * C_A * M * (C₁⁻¹ ^ 2 * r₁ ^ 2 + C₂⁻¹ ^ 2 * r₂ ^ 2)) * formNorm A v := by
      have heq_v : (ν * (1 - σ) * formNorm A v) * formNorm A v =
          ν * formNorm A v ^ 2 - ν * σ * formNorm A v ^ 2 := by ring
      have heq' : ν * formNorm A v ^ 2 =
          -(β k * bStar (aapn1ResidualComb u uTilde α k) (uTilde k) v) +
          (-bStar v (uTilde k) v) +
          (α k * bStar (u k - u (k - 2)) (uTilde k - uTilde (k - 1)) v) +
          ((1 - β k) * bStar (u k - u (k - 1)) (aapn1ResidualComb u uTilde α k) v) +
          ((1 - β k) * α k * bStar (u (k - 1) - u (k - 2)) (uTilde (k - 1) - u (k - 2)) v) +
          (-(1 - β k) * (1 - α k) * bStar (u (k - 1) - uHat (k - 1)) (u (k - 1) - uHat (k - 1)) v -
            (1 - β k) * α k * bStar (u (k - 2) - uHat (k - 2)) (u (k - 2) - uHat (k - 2)) v) := by
        dsimp only [v] at heq ⊢; linarith only [heq]
      linarith only [heq_v, heq', hb_utk, hb_wut, hb_dw, hb_alp, hb_t6, hb_t78]
    exact ((le_div_iff₀' (mul_pos hν h1mσ)).mpr (le_of_mul_le_mul_right hmul hv_pos)).trans_eq
      (@aapn1_pre_recursion_div_eq ν σ θ (β k) C_A M C₁⁻¹ C₂⁻¹ r₁ r₂ d₁ d₂ hν.ne' h1mσ.ne')

/-- Theorem 3.9 (`thm:aapn11`, `\eqref{eqn:conv1}`): quadratic convergence of depth-$1$
AAPicard–Newton for every $k \ge 3$ under Assumptions 3.3, 3.5 and
$\sigma C_A \max\{1, L\}, \sigma < 1$. -/
theorem aapn1_quadratic_convergence (hA : IsInnerProductForm A) {M F C_A L : ℝ}
    (hν : 0 < ν) (hM : 0 ≤ M) (hF : 0 ≤ F) (hf : ∀ v : Vh, |f v| ≤ F * formNorm A v)
    (hskew : ∀ w v : Vh, bStar w v v = 0)
    (hbBound : ∀ x y z : Vh, |bStar x y z| ≤ M * formNorm A x * formNorm A y * formNorm A z)
    (htraj : IsAAPicardNewtonDepthOneTrajectory A bStar ν f u uTilde uHat α β)
    (hCA : HasBoundedDepthOneWeights α C_A) (hL : HasBoundedIterates A ν F u L)
    (hσ : oseenKappa M ν F < 1) (hσCL : oseenKappa M ν F * C_A * max 1 L < 1)
    {k : ℕ} (hk : 3 ≤ k) :
    formNorm A (uTilde (k + 1) - uHat k) ≤
      aapn1QuadraticRHS A M ν F C_A L u uTilde uHat α β k := by
  dsimp only [aapn1QuadraticRHS]; set σ := oseenKappa M ν F; set θ := aapn1Gain A u uTilde α k
  set C := aapnEquivRatio A L σ u uHat uTilde k
  set C₁ := aapnEquivRatio A L σ u uHat uTilde (k - 1)
  set C₂ := aapnEquivRatio A L σ u uHat uTilde (k - 2)
  set S := 2 + 4 * σ ^ 2 * L ^ 2; set denom := 1 - σ * C_A * max 1 L
  set r : ℕ → ℝ := fun j ↦ formNorm A (uTilde (j + 1) - uHat j)
  have hCk := aapnEquivRatio_spec_of_aapn1 hA hν hM hF hf hskew hbBound htraj hCA hL hσCL
    (k := k) (by omega)
  have hC₁ := aapnEquivRatio_spec_of_aapn1 hA hν hM hF hf hskew hbBound htraj hCA hL hσCL
    (k := k - 1) (by omega)
  have hC₂ := aapnEquivRatio_spec_of_aapn1 hA hν hM hF hf hskew hbBound htraj hCA hL hσCL
    (k := k - 2) (by omega)
  have hpre := aapn1_pre_recursion_bound hA hν hM hF hf hskew hbBound htraj hCA hL hσ hσCL hk
  dsimp only at hpre
  have hr1_eq : r (k - 1) = formNorm A (uTilde k - uHat (k - 1)) := by
    simp only [r, show k - 1 + 1 = k by omega]
  have hr2_eq : r (k - 2) = formNorm A (uTilde (k - 1) - uHat (k - 2)) := by
    simp only [r, show k - 2 + 1 = k - 1 by omega]
  have hU₁ := formNorm_u_succ_sub_sq_le_aapn1StepDiffSqBound hA hν hM hF hf hskew hbBound htraj
    hCA hL hσCL (k - 1)
  have hU₂ := formNorm_u_succ_sub_sq_le_aapn1StepDiffSqBound hA hν hM hF hf hskew hbBound htraj
    hCA hL hσCL (k - 2)
  dsimp only at hU₁ hU₂
  rw [show k - 1 + 1 = k by omega] at hU₁; rw [show k - 2 + 1 = k - 1 by omega] at hU₂
  have hS_nn : 0 ≤ S := by positivity
  have hC₁_sq : C₁⁻¹ ^ 2 ≤ S := by
    have h := pow_le_pow_left₀ (inv_nonneg.mpr hC₁.1.le) hC₁.2.2.2.1 2
    rwa [Real.sq_sqrt hS_nn] at h
  have hC₂_sq : C₂⁻¹ ^ 2 ≤ S := by
    have h := pow_le_pow_left₀ (inv_nonneg.mpr hC₂.1.le) hC₂.2.2.2.1 2
    rwa [Real.sq_sqrt hS_nn] at h
  have hC₁_4 : C₁⁻¹ ^ 4 ≤ S ^ 2 := by have h := pow_le_pow_left₀ (sq_nonneg _) hC₁_sq 2; nlinarith
  have hC₂_4 : C₂⁻¹ ^ 4 ≤ S ^ 2 := by have h := pow_le_pow_left₀ (sq_nonneg _) hC₂_sq 2; nlinarith
  have hs := isAAPicardNewtonDepthOneTrajectory_step_core htraj (k - 1)
  rw [show k - 1 + 1 = k by omega] at hs
  have hβ0 : 0 ≤ β k := hs.2.1.le; have h1mβ : 0 ≤ 1 - β k := sub_nonneg.mpr hs.2.2.1
  have hθ_nn : 0 ≤ θ := (aapn1Gain_mem_Icc htraj (by omega)).1
  have hCA_nn : 0 ≤ C_A := (hasBoundedDepthOneWeights_iff.mp hCA).1.le
  have h1mσ : 0 < 1 - σ := sub_pos.mpr hσ; have hσ_nn : 0 ≤ σ := oseenKappa_nonneg hM hF
  have hU₁_nn := aapn1StepDiffSqBound_nonneg ((6 * ν⁻¹ * M * σ ^ 2 * C_A ^ 2) / denom)
    (((S + 6) * ν⁻¹ * M) / denom) ((6 * ν⁻¹ ^ 3 * M ^ 3 * S ^ 2) / denom)
    (formNorm A (u 1 - u 0)) r (k - 1)
  have hU₂_nn := aapn1StepDiffSqBound_nonneg ((6 * ν⁻¹ * M * σ ^ 2 * C_A ^ 2) / denom)
    (((S + 6) * ν⁻¹ * M) / denom) ((6 * ν⁻¹ ^ 3 * M ^ 3 * S ^ 2) / denom)
    (formNorm A (u 1 - u 0)) r (k - 2)
  set q1 := (ν⁻¹ * M * S / (1 - σ)) * (θ * β k * σ + (1 - β k) * C_A) * r (k - 1) ^ 2
  set q2 := (1 - β k) * (C_A * ν⁻¹ * M * S / (1 - σ)) * r (k - 2) ^ 2
  set h_rem := ((C_A * σ * ν⁻¹ * M + (1 - β k) * θ * ν⁻¹ ^ 2 * M ^ 2) / (2 * (1 - σ))) *
        aapn1StepDiffSqBound ((6 * ν⁻¹ * M * σ ^ 2 * C_A ^ 2) / denom) (((S + 6) * ν⁻¹ * M) / denom)
          ((6 * ν⁻¹ ^ 3 * M ^ 3 * S ^ 2) / denom) (formNorm A (u 1 - u 0)) r (k - 1) +
    ((3 * C_A * σ * ν⁻¹ * M + (1 - β k) * C_A * ν⁻¹ ^ 2 * M ^ 2) / (2 * (1 - σ))) *
      aapn1StepDiffSqBound ((6 * ν⁻¹ * M * σ ^ 2 * C_A ^ 2) / denom) (((S + 6) * ν⁻¹ * M) / denom)
        ((6 * ν⁻¹ ^ 3 * M ^ 3 * S ^ 2) / denom) (formNorm A (u 1 - u 0)) r (k - 2) +
    ((1 - β k) * θ * ν⁻¹ ^ 2 * M ^ 2 * S ^ 2 / (2 * (1 - σ))) * r (k - 1) ^ 4 +
    ((1 - β k) * C_A * ν⁻¹ ^ 2 * M ^ 2 * S ^ 2 / (2 * (1 - σ))) * r (k - 2) ^ 4
  set T1 := (ν⁻¹ * M * C₁⁻¹ ^ 2 / (1 - σ)) * (θ * β k * σ + (1 - β k) * C_A) *
    formNorm A (uTilde k - uHat (k - 1)) ^ 2
  set T2 := (1 - β k) * (C_A * ν⁻¹ * M * C₂⁻¹ ^ 2 / (1 - σ)) *
    formNorm A (uTilde (k - 1) - uHat (k - 2)) ^ 2
  have hq1_nn : 0 ≤ q1 := by positivity
  have hq2_nn : 0 ≤ q2 := by positivity
  have hrem_nn : 0 ≤ h_rem := by positivity
  have hT1 : T1 ≤ q1 := by dsimp only [T1, q1]; rw [← hr1_eq]; gcongr
  have hT2 : T2 ≤ q2 := by dsimp only [T2, q2]; rw [← hr2_eq]; gcongr
  have hH : formNorm A (u k - uHat k) - (T1 + T2) ≤ h_rem := by
    have hd_pre : formNorm A (u k - uHat k) - (T1 + T2) ≤
        ((C_A * σ * ν⁻¹ * M + (1 - β k) * θ * ν⁻¹ ^ 2 * M ^ 2) / (2 * (1 - σ))) *
          formNorm A (u k - u (k - 1)) ^ 2 +
        ((3 * C_A * σ * ν⁻¹ * M + (1 - β k) * C_A * ν⁻¹ ^ 2 * M ^ 2) / (2 * (1 - σ))) *
          formNorm A (u (k - 1) - u (k - 2)) ^ 2 +
        ((1 - β k) * θ * ν⁻¹ ^ 2 * M ^ 2 * C₁⁻¹ ^ 4 / (2 * (1 - σ))) * r (k - 1) ^ 4 +
        ((1 - β k) * C_A * ν⁻¹ ^ 2 * M ^ 2 * C₂⁻¹ ^ 4 / (2 * (1 - σ))) * r (k - 2) ^ 4 := by
      rw [hr1_eq, hr2_eq]; linarith
    refine hd_pre.trans ?_; dsimp only [h_rem]; gcongr
  have h_bd : formNorm A (u k - uHat k) ≤ q1 + q2 + h_rem := by linarith
  have hC_1 : C ≤ 1 + ν⁻¹ * M * (q1 + q2 + h_rem) := by
    refine (aapnEquivRatio_le_one_add hA hν hM hskew hbBound htraj (by omega)).trans ?_
    gcongr
  have hC_T2 : C * T2 ≤ T2 + ν⁻¹ * M * (q1 + q2 + h_rem) * q2 := by
    have h1 := mul_le_mul_of_nonneg_right hC_1 (by positivity : 0 ≤ T2)
    have h2 : ν⁻¹ * M * (q1 + q2 + h_rem) * T2 ≤ ν⁻¹ * M * (q1 + q2 + h_rem) * q2 :=
      mul_le_mul_of_nonneg_left hT2 (mul_nonneg (mul_nonneg (inv_nonneg.mpr hν.le) hM)
        (add_nonneg (add_nonneg hq1_nn hq2_nn) hrem_nn))
    linarith
  have hC_high : C * (formNorm A (u k - uHat k) - (T1 + T2)) ≤
      (Real.sqrt (1 - max 1 L * C_A * σ))⁻¹ * h_rem := by
    by_cases hneg : formNorm A (u k - uHat k) - (T1 + T2) ≤ 0
    · exact (mul_nonpos_of_nonneg_of_nonpos hCk.1.le hneg).trans
        (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) hrem_nn)
    · exact mul_le_mul hCk.2.2.1 hH (le_of_not_ge hneg) (inv_nonneg.mpr (Real.sqrt_nonneg _))
  rw [hCk.2.2.2.2.1, show C * formNorm A (u k - uHat k) = C * T1 + C * T2 +
      C * (formNorm A (u k - uHat k) - (T1 + T2)) by ring]
  have hCT1 : C * T1 = (ν⁻¹ * M * C₁⁻¹ ^ 2 * C / (1 - σ)) * (θ * β k * σ + (1 - β k) * C_A) *
      formNorm A (uTilde k - uHat (k - 1)) ^ 2 := by simp only [T1]; ring
  rw [hCT1]
  have hrem_eq : aapn1HigherOrderRemainder M ν F C_A L (β k) θ (formNorm A (u 1 - u 0)) r k =
      (Real.sqrt (1 - max 1 L * C_A * σ))⁻¹ * h_rem + ν⁻¹ * M * (q1 + q2 + h_rem) * q2 := by
    rfl
  rw [hrem_eq]; change _ ≤ _ + T2 + _; linarith

/-- Specialization of Theorem `thm:aapn11` to $\beta_k = 1$ (`\eqref{eqn:conv1beta}`). -/
theorem aapn1_quadratic_convergence_beta_one (hA : IsInnerProductForm A) {M F C_A L : ℝ}
    (hν : 0 < ν) (hM : 0 ≤ M) (hF : 0 ≤ F) (hf : ∀ v : Vh, |f v| ≤ F * formNorm A v)
    (hskew : ∀ w v : Vh, bStar w v v = 0)
    (hbBound : ∀ x y z : Vh, |bStar x y z| ≤ M * formNorm A x * formNorm A y * formNorm A z)
    (htraj : IsAAPicardNewtonDepthOneTrajectory A bStar ν f u uTilde uHat α β)
    (hCA : HasBoundedDepthOneWeights α C_A) (hL : HasBoundedIterates A ν F u L)
    (hσ : oseenKappa M ν F < 1) (hσCL : oseenKappa M ν F * C_A * max 1 L < 1)
    {k : ℕ} (hk : 3 ≤ k) (hβ : β k = 1) :
    let σ := oseenKappa M ν F; let θ := aapn1Gain A u uTilde α k
    let C := aapnEquivRatio A L σ u uHat uTilde k
    let C₁ := aapnEquivRatio A L σ u uHat uTilde (k - 1)
    formNorm A (uTilde (k + 1) - uHat k) ≤
      (ν⁻¹ * M * C₁⁻¹ ^ 2 * C / (1 - σ)) * σ * θ *
        formNorm A (uTilde k - uHat (k - 1)) ^ 2 +
      aapn1HigherOrderRemainder M ν F C_A L 1 θ (formNorm A (u 1 - u 0))
        (fun j ↦ formNorm A (uTilde (j + 1) - uHat j)) k := by
  have h := aapn1_quadratic_convergence hA hν hM hF hf hskew hbBound htraj hCA hL hσ hσCL hk
  rw [aapn1QuadraticRHS_def, hβ] at h
  refine h.trans_eq ?_; ring

/-- Remark 3.10: whenever $\alpha_k \ne 0$, the gain factor $\theta_k$ in `thm:aapn11` is
strictly smaller than $1$ whenever consecutive Picard residuals differ or $\tilde{u}_k = u_{k-1}$.
-/
theorem aapn1_strict_gain_of_alpha_ne_zero (hA : IsInnerProductForm A)
    (htraj : IsAAPicardNewtonDepthOneTrajectory A bStar ν f u uTilde uHat α β)
    {k : ℕ} (hk : 2 ≤ k) (hα : α k ≠ 0)
    (hres : uTilde k = u (k - 1) ∨ uTilde k - u (k - 1) ≠ uTilde (k - 1) - u (k - 2)) :
    aapn1Gain A u uTilde α k < 1 := by
  rcases hres with heq | hdiff
  · exact aapn1Gain_lt_one_of_eq u uTilde α heq
  · exact aapn1Gain_lt_one_of_ne hA htraj hk hα hdiff

end ProofCore

section ConcreteConvergenceAndWitnesses

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

private lemma abs_apply_le_dualFormNorm_solenoidal
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (f : StrongDual ℝ (solenoidalH10Submodule Ω)) (v : solenoidalH10Submodule Ω) :
    |f.toLinearMap v| ≤
      dualFormNorm (galerkinGradForm (solenoidalH10Submodule Ω)) f.toLinearMap *
        formNorm (galerkinGradForm (solenoidalH10Submodule Ω)) v :=
  (exists_mul_norm_le_formNorm_velocityGradForm (Ω := Ω) hb).elim fun c ⟨hc_pos, hc_bd⟩ ↦
    abs_apply_le_dualFormNorm_mul (isInnerProductForm_galerkinGradForm hb _)
      ⟨‖f‖ * c⁻¹, fun w ↦ ((Real.norm_eq_abs _).symm.trans_le (f.le_opNorm w)).trans
        ((mul_le_mul_of_nonneg_left
          (by rw [formNorm_galerkinGradForm_eq, le_inv_mul_iff₀ hc_pos]; exact hc_bd w.1)
          (norm_nonneg f)).trans_eq (mul_assoc _ _ _).symm)⟩ v

/-- Concrete Theorem `thm:aapn11` on `solenoidalH10Submodule Ω`. -/
theorem solenoidal_aapn1_convergence (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hd1 : 1 ≤ d) (hd3 : d ≤ 3) {ν M C_A L : ℝ} (hν : 0 < ν) (hM : 0 ≤ M)
    (hbBound : ∀ x y z : solenoidalH10Submodule Ω,
      |galerkinTemamForm hb hd1 hd3 (solenoidalH10Submodule Ω) x y z| ≤
        M * formNorm (galerkinGradForm (solenoidalH10Submodule Ω)) x *
          formNorm (galerkinGradForm (solenoidalH10Submodule Ω)) y *
          formNorm (galerkinGradForm (solenoidalH10Submodule Ω)) z)
    (f : StrongDual ℝ (solenoidalH10Submodule Ω))
    {u uTilde uHat : ℕ → solenoidalH10Submodule Ω} {α β : ℕ → ℝ}
    (htraj : IsAAPicardNewtonDepthOneTrajectory (galerkinGradForm (solenoidalH10Submodule Ω))
      (galerkinTemamForm hb hd1 hd3 (solenoidalH10Submodule Ω)) ν f.toLinearMap u uTilde uHat α β)
    (hCA : HasBoundedDepthOneWeights α C_A)
    (hL : HasBoundedIterates (galerkinGradForm (solenoidalH10Submodule Ω)) ν
      (dualFormNorm (galerkinGradForm (solenoidalH10Submodule Ω)) f.toLinearMap) u L)
    (hσ : oseenKappa M ν
      (dualFormNorm (galerkinGradForm (solenoidalH10Submodule Ω)) f.toLinearMap) < 1)
    (hσCL : oseenKappa M ν
      (dualFormNorm (galerkinGradForm (solenoidalH10Submodule Ω)) f.toLinearMap) * C_A *
        max 1 L < 1) {k : ℕ} (hk : 3 ≤ k) :
    formNorm (galerkinGradForm (solenoidalH10Submodule Ω)) (uTilde (k + 1) - uHat k) ≤
      aapn1QuadraticRHS (galerkinGradForm (solenoidalH10Submodule Ω)) M ν
        (dualFormNorm (galerkinGradForm (solenoidalH10Submodule Ω)) f.toLinearMap)
        C_A L u uTilde uHat α β k :=
  aapn1_quadratic_convergence (isInnerProductForm_galerkinGradForm hb _) hν hM
    (dualFormNorm_nonneg _ _) (abs_apply_le_dualFormNorm_solenoidal hb f)
    (galerkinTemamForm_self_eq_zero hb hd1 hd3 _) hbBound htraj hCA hL hσ hσCL hk

/-- Concrete $\beta_k = 1$ specialization `\eqref{eqn:conv1beta}` on `solenoidalH10Submodule Ω`.
-/
theorem solenoidal_aapn1_convergence_beta_one
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (hd1 : 1 ≤ d) (hd3 : d ≤ 3)
    {ν M C_A L : ℝ} (hν : 0 < ν) (hM : 0 ≤ M)
    (hbBound : ∀ x y z : solenoidalH10Submodule Ω,
      |galerkinTemamForm hb hd1 hd3 (solenoidalH10Submodule Ω) x y z| ≤
        M * formNorm (galerkinGradForm (solenoidalH10Submodule Ω)) x *
          formNorm (galerkinGradForm (solenoidalH10Submodule Ω)) y *
          formNorm (galerkinGradForm (solenoidalH10Submodule Ω)) z)
    (f : StrongDual ℝ (solenoidalH10Submodule Ω))
    {u uTilde uHat : ℕ → solenoidalH10Submodule Ω} {α β : ℕ → ℝ}
    (htraj : IsAAPicardNewtonDepthOneTrajectory (galerkinGradForm (solenoidalH10Submodule Ω))
      (galerkinTemamForm hb hd1 hd3 (solenoidalH10Submodule Ω)) ν f.toLinearMap u uTilde uHat α β)
    (hCA : HasBoundedDepthOneWeights α C_A)
    (hL : HasBoundedIterates (galerkinGradForm (solenoidalH10Submodule Ω)) ν
      (dualFormNorm (galerkinGradForm (solenoidalH10Submodule Ω)) f.toLinearMap) u L)
    (hσ : oseenKappa M ν
      (dualFormNorm (galerkinGradForm (solenoidalH10Submodule Ω)) f.toLinearMap) < 1)
    (hσCL : oseenKappa M ν
      (dualFormNorm (galerkinGradForm (solenoidalH10Submodule Ω)) f.toLinearMap) * C_A *
        max 1 L < 1) {k : ℕ} (hk : 3 ≤ k) (hβ : β k = 1) :
    let A := galerkinGradForm (solenoidalH10Submodule Ω); let F := dualFormNorm A f.toLinearMap
    let σ := oseenKappa M ν F; let θ := aapn1Gain A u uTilde α k
    let C := aapnEquivRatio A L σ u uHat uTilde k
    let C₁ := aapnEquivRatio A L σ u uHat uTilde (k - 1)
    formNorm A (uTilde (k + 1) - uHat k) ≤
      (ν⁻¹ * M * C₁⁻¹ ^ 2 * C / (1 - σ)) * σ * θ * formNorm A (uTilde k - uHat (k - 1)) ^ 2 +
      aapn1HigherOrderRemainder M ν F C_A L 1 θ (formNorm A (u 1 - u 0))
        (fun j ↦ formNorm A (uTilde (j + 1) - uHat j)) k :=
  aapn1_quadratic_convergence_beta_one (isInnerProductForm_galerkinGradForm hb _) hν hM
    (dualFormNorm_nonneg _ _) (abs_apply_le_dualFormNorm_solenoidal hb f)
    (galerkinTemamForm_self_eq_zero hb hd1 hd3 _) hbBound htraj hCA hL hσ hσCL hk hβ

/-- Concrete Theorem `thm:aapn11` on Galerkin subspaces `Vh ≤ SobolevH10Vec Ω`. -/
theorem galerkin_aapn1_convergence (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hd1 : 1 ≤ d) (hd3 : d ≤ 3) (Vh : Submodule ℝ (SobolevH10Vec Ω)) [FiniteDimensional ℝ Vh]
    {ν M C_A L : ℝ} (hν : 0 < ν) (hM : 0 ≤ M)
    (hbBound : ∀ x y z : Vh, |galerkinTemamForm hb hd1 hd3 Vh x y z| ≤
      M * formNorm (galerkinGradForm Vh) x * formNorm (galerkinGradForm Vh) y *
        formNorm (galerkinGradForm Vh) z)
    (f : Vh →ₗ[ℝ] ℝ) {u uTilde uHat : ℕ → Vh} {α β : ℕ → ℝ}
    (htraj : IsAAPicardNewtonDepthOneTrajectory (galerkinGradForm Vh)
      (galerkinTemamForm hb hd1 hd3 Vh) ν f u uTilde uHat α β)
    (hCA : HasBoundedDepthOneWeights α C_A)
    (hL : HasBoundedIterates (galerkinGradForm Vh) ν (dualFormNorm (galerkinGradForm Vh) f) u L)
    (hσ : oseenKappa M ν (dualFormNorm (galerkinGradForm Vh) f) < 1)
    (hσCL : oseenKappa M ν (dualFormNorm (galerkinGradForm Vh) f) * C_A * max 1 L < 1)
    {k : ℕ} (hk : 3 ≤ k) :
    formNorm (galerkinGradForm Vh) (uTilde (k + 1) - uHat k) ≤
      aapn1QuadraticRHS (galerkinGradForm Vh) M ν (dualFormNorm (galerkinGradForm Vh) f)
        C_A L u uTilde uHat α β k :=
  aapn1_quadratic_convergence (isInnerProductForm_galerkinGradForm hb Vh) hν hM
    (dualFormNorm_nonneg _ _) (abs_apply_le_dualFormNorm_mul_of_finiteDimensional
      (isInnerProductForm_galerkinGradForm hb Vh) f)
    (galerkinTemamForm_self_eq_zero hb hd1 hd3 Vh) hbBound htraj hCA hL hσ hσCL hk

/-- Concrete $\beta_k = 1$ specialization `\eqref{eqn:conv1beta}` on `Vh ≤ SobolevH10Vec Ω`. -/
theorem galerkin_aapn1_convergence_beta_one
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (hd1 : 1 ≤ d) (hd3 : d ≤ 3)
    (Vh : Submodule ℝ (SobolevH10Vec Ω)) [FiniteDimensional ℝ Vh]
    {ν M C_A L : ℝ} (hν : 0 < ν) (hM : 0 ≤ M)
    (hbBound : ∀ x y z : Vh, |galerkinTemamForm hb hd1 hd3 Vh x y z| ≤
      M * formNorm (galerkinGradForm Vh) x * formNorm (galerkinGradForm Vh) y *
        formNorm (galerkinGradForm Vh) z)
    (f : Vh →ₗ[ℝ] ℝ) {u uTilde uHat : ℕ → Vh} {α β : ℕ → ℝ}
    (htraj : IsAAPicardNewtonDepthOneTrajectory (galerkinGradForm Vh)
      (galerkinTemamForm hb hd1 hd3 Vh) ν f u uTilde uHat α β)
    (hCA : HasBoundedDepthOneWeights α C_A)
    (hL : HasBoundedIterates (galerkinGradForm Vh) ν (dualFormNorm (galerkinGradForm Vh) f) u L)
    (hσ : oseenKappa M ν (dualFormNorm (galerkinGradForm Vh) f) < 1)
    (hσCL : oseenKappa M ν (dualFormNorm (galerkinGradForm Vh) f) * C_A * max 1 L < 1)
    {k : ℕ} (hk : 3 ≤ k) (hβ : β k = 1) :
    let A := galerkinGradForm Vh; let F := dualFormNorm A f; let σ := oseenKappa M ν F
    let θ := aapn1Gain A u uTilde α k; let C := aapnEquivRatio A L σ u uHat uTilde k
    let C₁ := aapnEquivRatio A L σ u uHat uTilde (k - 1)
    formNorm A (uTilde (k + 1) - uHat k) ≤
      (ν⁻¹ * M * C₁⁻¹ ^ 2 * C / (1 - σ)) * σ * θ * formNorm A (uTilde k - uHat (k - 1)) ^ 2 +
      aapn1HigherOrderRemainder M ν F C_A L 1 θ (formNorm A (u 1 - u 0))
        (fun j ↦ formNorm A (uTilde (j + 1) - uHat j)) k :=
  aapn1_quadratic_convergence_beta_one (isInnerProductForm_galerkinGradForm hb Vh) hν hM
    (dualFormNorm_nonneg _ _) (abs_apply_le_dualFormNorm_mul_of_finiteDimensional
      (isInnerProductForm_galerkinGradForm hb Vh) f)
    (galerkinTemamForm_self_eq_zero hb hd1 hd3 Vh) hbBound htraj hCA hL hσ hσCL hk hβ

/-- Joint intended-domain non-vacuity witness on $\mathbb{R}^2$ for `aapn1_quadratic_convergence`
with genuinely nonzero $b^*$, nonzero $f$, nonzero trajectory $u_k$, nonzero weights $\alpha_k$,
and $0 < \sigma < 1$. -/
theorem exists_nonvacuous_aapn1_convergence_witness :
    ∃ (A : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) →ₗ[ℝ] ℝ)
      (bStar : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) →ₗ[ℝ] ℝ)
      (ν M F C_A L : ℝ) (f : (Fin 2 → ℝ) →ₗ[ℝ] ℝ)
      (u uTilde uHat : ℕ → (Fin 2 → ℝ)) (α β : ℕ → ℝ),
      IsInnerProductForm A ∧ 0 < ν ∧ 0 ≤ M ∧ 0 ≤ F ∧
      (∀ v, |f v| ≤ F * formNorm A v) ∧ (∀ w v, bStar w v v = 0) ∧
      (∀ x y z, |bStar x y z| ≤ M * formNorm A x * formNorm A y * formNorm A z) ∧
      IsAAPicardNewtonDepthOneTrajectory A bStar ν f u uTilde uHat α β ∧
      HasBoundedDepthOneWeights α C_A ∧ HasBoundedIterates A ν F u L ∧
      0 < oseenKappa M ν F ∧ oseenKappa M ν F < 1 ∧ oseenKappa M ν F * C_A * max 1 L < 1 ∧
      f ≠ 0 ∧ bStar ≠ 0 ∧ (∀ k, u k ≠ 0) ∧ (∀ k, α k ≠ 0) := by
  let A : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ (fun x y ↦ x 0 * y 0 + x 1 * y 1)
      (fun _ _ _ ↦ by simp only [Pi.add_apply]; ring)
      (fun _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)
      (fun _ _ _ ↦ by simp only [Pi.add_apply]; ring)
      (fun _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)
  let bStar : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun x ↦ LinearMap.mk₂ ℝ (fun y z ↦ x 1 * (y 0 * z 1 - y 1 * z 0))
        (fun _ _ _ ↦ by simp only [Pi.add_apply]; ring)
        (fun _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)
        (fun _ _ _ ↦ by simp only [Pi.add_apply]; ring)
        (fun _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)
      map_add' := fun _ _ ↦ LinearMap.ext fun y ↦ LinearMap.ext fun z ↦ by
        simp only [LinearMap.add_apply, LinearMap.mk₂_apply, Pi.add_apply]; ring
      map_smul' := fun _ _ ↦ LinearMap.ext fun y ↦ LinearMap.ext fun z ↦ by
        simp only [LinearMap.smul_apply, LinearMap.mk₂_apply, Pi.smul_apply, smul_eq_mul,
          RingHom.id_apply]; ring }
  let f : (Fin 2 → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun v ↦ (1 / 4 : ℝ) * v 0
      map_add' := fun _ _ ↦ by simp only [Pi.add_apply]; ring
      map_smul' := fun _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  let u₀ : Fin 2 → ℝ := ![1 / 4, 0]
  have hA : IsInnerProductForm A := ⟨fun x y ↦ by simp [A]; ring, fun x hx ↦ by
    by_contra hle; push Not at hle; simp only [A, LinearMap.mk₂_apply] at hle
    have hx0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    have hx1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    exact hx (funext fun i ↦ by fin_cases i <;> [exact hx0; exact hx1])⟩
  have hA_nn : ∀ x : Fin 2 → ℝ, 0 ≤ A x x := fun x ↦ by
    simp [A]; nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  have hf : ∀ v, |f v| ≤ (1 / 4 : ℝ) * formNorm A v := fun v ↦ by
    have hsq : v 0 ^ 2 ≤ A v v := by simp [A]; nlinarith [sq_nonneg (v 1)]
    have hab : |v 0| ≤ formNorm A v := by
      rw [formNorm_def, ← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by simpa [sq] using hsq)
    calc |f v| = (1 / 4 : ℝ) * |v 0| := by simp [f, abs_mul]
      _ ≤ (1 / 4 : ℝ) * formNorm A v := by gcongr
  have hskew : ∀ w v, bStar w v v = 0 := fun w v ↦ by simp [bStar, mul_sub]; ring
  have hbBound : ∀ x y z, |bStar x y z| ≤ 1 * formNorm A x * formNorm A y * formNorm A z := by
    intro x y z
    have hx1 : |x 1| ≤ formNorm A x := by
      rw [formNorm_def, ← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by
        simp [A]; nlinarith [sq_nonneg (x 0)])
    have hyz : (y 0 * z 1 - y 1 * z 0) ^ 2 ≤ A y y * A z z := by
      simp [A]; nlinarith [sq_nonneg (y 0 * z 0 + y 1 * z 1)]
    have hyz_abs : |y 0 * z 1 - y 1 * z 0| ≤ formNorm A y * formNorm A z := by
      rw [formNorm_def, formNorm_def, ← Real.sqrt_mul (hA_nn y), ← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt hyz
    calc |bStar x y z| = |x 1| * |y 0 * z 1 - y 1 * z 0| := by simp [bStar, abs_mul]
      _ ≤ formNorm A x * (formNorm A y * formNorm A z) :=
        mul_le_mul hx1 hyz_abs (abs_nonneg _) (formNorm_nonneg A _)
      _ = 1 * formNorm A x * formNorm A y * formNorm A z := by ring
  have hfn_u0 : formNorm A u₀ = 1 / 4 := by rw [formNorm_def]; simp [A, u₀]
  refine ⟨A, bStar, 1, 1, 1 / 4, 1, 1, f, fun _ ↦ u₀, fun _ ↦ u₀, fun _ ↦ u₀,
    fun _ ↦ 1 / 2, fun _ ↦ 1, hA, zero_lt_one, zero_le_one, by norm_num, hf, hskew, hbBound,
    isAAPicardNewtonDepthOneTrajectory_iff.mpr
      ⟨⟨isOseenPicardStep_iff.mpr fun v ↦ by simp [A, bStar, f, u₀], zero_lt_one, le_rfl,
          by ext i; fin_cases i <;> simp [u₀],
          isNewtonNSStep_iff.mpr fun v ↦ by simp [A, bStar, f, u₀]⟩,
        fun _ _ ↦ isAAPicardNewtonDepthOneStep_iff.mpr
          ⟨isOseenPicardStep_iff.mpr fun v ↦ by simp [A, bStar, f, u₀], zero_lt_one, le_rfl,
            ⟨by simp [isAffineWeight_iff, Fin.sum_univ_two], fun _ _ ↦ by
              simp [affineComb_def, Fin.sum_univ_two]⟩, by
              simp only [aapn1HatUpdate_def]; ext i; fin_cases i <;> simp [u₀]; norm_num,
            isNewtonNSStep_iff.mpr fun v ↦ by simp [A, bStar, f, u₀]⟩⟩,
    hasBoundedDepthOneWeights_iff.mpr ⟨zero_lt_one, fun _ ↦ by norm_num⟩,
    hasBoundedIterates_iff.mpr ⟨zero_lt_one, fun _ ↦ by rw [hfn_u0]; norm_num⟩,
    by rw [oseenKappa_def]; norm_num, by rw [oseenKappa_def]; norm_num,
    by rw [oseenKappa_def]; norm_num, ?_, ?_, ?_, fun _ ↦ by norm_num⟩
  · intro hf0; have h1 : f ![1, 0] = 0 := by rw [hf0]; simp
    simp [f] at h1
  · intro hb0; have h1 : bStar ![0, 1] ![1, 0] ![0, 1] = 0 := by rw [hb0]; simp
    simp [bStar] at h1
  · intro k hk; have h0 := congrArg (fun x : Fin 2 → ℝ ↦ x 0) hk; simp [u₀] at h0

end ConcreteConvergenceAndWitnesses

end QuadraticConvergence

end Papers.arxiv_2501_08855
