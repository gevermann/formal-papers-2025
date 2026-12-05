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

public import Papers.arxiv_2501_08855.DepthOneConvergence
public import Papers.arxiv_2501_08855.GeneralDepth

/-!
# General-Depth (`m ≥ 1`) AAPicard–Newton Quadratic Convergence (`thm:aapnm`)

Under standard Lean axioms, this module completes Section 3.3 of Muhammad Mohebujjaman,
Mengying Xiao, and Cheng Zhang, *"A simple-to-implement nonlinear preconditioning of Newton's
method for solving the steady Navier-Stokes equations"* (`arXiv:2501.08855`):
1. Unrolls Lemma `lemma20m` into the general-depth recursive difference bound
   `aapnmStepDiffSqBound` and higher-order remainder `aapnmHigherOrderRemainder`.
2. Proves the general-depth residual-combination identity `aapnmResidualComb_diff_eq`, the
   variational identity `aapnm_u_sub_uHat_eq`, Theorem `thm:aapnm` (`aapnm_quadratic_convergence`,
   `\eqref{eqn:convm}`), Remark `remark` (`aapnm_quadratic_convergence_beta_one`,
   `\eqref{eqn:convmbeta}`), and concrete PDE specializations on `solenoidalH10Submodule Ω` and
   Galerkin subspaces `Vh ≤ SobolevH10Vec Ω`. Depth-two (`m = 2`) specializations continue in
   `Papers.«arxiv-2501.08855».DepthTwo`.

## Main declarations

- `aapnmStepDiffSqBound`, `aapnmHigherOrderRemainder`, `aapnmQuadraticRHS`,
  `aapnmResidualComb_diff_eq`, `aapnm_u_sub_uHat_eq`, `aapnm_quadratic_convergence`,
  `aapnm_quadratic_convergence_beta_one`, `solenoidal_aapnm_convergence`,
  `galerkin_aapnm_convergence`.

## Source correspondence

- Source: `AAPicardNewton_7_30_25.tex`, Section 3.3
  (lines 1179–1246).
- Theorem `thm:aapnm` (`\eqref{eqn:convm}`) & Remark (`\eqref{eqn:convmbeta}`):
  `aapnm_quadratic_convergence`, `aapnm_quadratic_convergence_beta_one`,
  `solenoidal_aapnm_convergence`, `galerkin_aapnm_convergence`.
-/

public section

noncomputable section

namespace Papers.arxiv_2501_08855

open Bornology Finset Set TopologicalSpace TauCeti.PDE
open scoped BigOperators InnerProductSpace

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

/-! ### Section 3.3c: General-Depth Quadratic Convergence (`thm:aapnm`, `\eqref{eqn:convm}`) -/

section GeneralConvergence

/-- Strong-recursive upper bound for $\|u_{n+1} - u_n\|_A^2$ obtained by unrolling Lemma
`lemma20m` from step $n$ down to initial steps $0 \le j \le m$ and residuals
`r j = ‖uTilde (j + 1) - uHat j‖_A`. -/
def aapnmStepDiffSqBound (m : ℕ) (A₀ B₀ D₀ : ℝ) (d₀ r : ℕ → ℝ) : ℕ → ℝ
  | n =>
    if h : n < m + 1 then d₀ n ^ 2
    else
      3 * (m : ℝ) * A₀ ^ 2 *
        (∑ i ∈ Finset.range m,
          have : n - 1 - i < n := by omega
          aapnmStepDiffSqBound m A₀ B₀ D₀ d₀ r (n - 1 - i) ^ 2) +
        3 * B₀ ^ 2 * r n ^ 4 + 3 * D₀ ^ 2 * r n ^ 8
termination_by n => n

lemma aapnmStepDiffSqBound_of_lt {m : ℕ} (A₀ B₀ D₀ : ℝ) (d₀ r : ℕ → ℝ) {n : ℕ}
    (hn : n < m + 1) :
    aapnmStepDiffSqBound m A₀ B₀ D₀ d₀ r n = d₀ n ^ 2 := by
  rw [aapnmStepDiffSqBound, dite_eq_left hn]

lemma aapnmStepDiffSqBound_of_le {m : ℕ} (A₀ B₀ D₀ : ℝ) (d₀ r : ℕ → ℝ) {n : ℕ}
    (hn : m + 1 ≤ n) :
    aapnmStepDiffSqBound m A₀ B₀ D₀ d₀ r n =
      3 * (m : ℝ) * A₀ ^ 2 *
        (∑ i ∈ Finset.range m, aapnmStepDiffSqBound m A₀ B₀ D₀ d₀ r (n - 1 - i) ^ 2) +
        3 * B₀ ^ 2 * r n ^ 4 + 3 * D₀ ^ 2 * r n ^ 8 := by
  rw [aapnmStepDiffSqBound, dite_eq_right (by omega)]

lemma aapnmStepDiffSqBound_nonneg (m : ℕ) (A₀ B₀ D₀ : ℝ) (d₀ r : ℕ → ℝ) (n : ℕ) :
    0 ≤ aapnmStepDiffSqBound m A₀ B₀ D₀ d₀ r n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n < m + 1
    · rw [aapnmStepDiffSqBound_of_lt _ _ _ _ _ hn]; exact sq_nonneg _
    · rw [aapnmStepDiffSqBound_of_le _ _ _ _ _ (by omega)]
      have hsum : 0 ≤ ∑ i ∈ Finset.range m,
          aapnmStepDiffSqBound m A₀ B₀ D₀ d₀ r (n - 1 - i) ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      positivity

/-- Higher-order remainder term in Theorem `thm:aapnm` (`\eqref{eqn:convm}`), depending only on
initial step differences `d₀ j = ‖u (j + 1) - u j‖_A` ($0 \le j \le m$) and residuals
`r j = ‖uTilde (j + 1) - uHat j‖_A` ($1 \le j \le k - 1$). -/
def aapnmHigherOrderRemainder (m : ℕ) (M ν F C_A L β_k θ_k : ℝ)
    (d₀ r : ℕ → ℝ) (k : ℕ) : ℝ :=
  let σ := oseenKappa M ν F; let S := 2 + 4 * σ ^ 2 * L ^ 2; let denom := 1 - σ * C_A * max 1 L
  let A₀ := (2 * ((m : ℝ) + 2) * ν⁻¹ * M * σ ^ 2 * C_A ^ 2) / denom
  let B₀ := ((S + 2 * ((m : ℝ) + 2)) * ν⁻¹ * M) / denom
  let D₀ := (2 * ((m : ℝ) + 2) * ν⁻¹ ^ 3 * M ^ 3 * S ^ 2) / denom
  let Usum := ∑ i ∈ Finset.range (m + 1), aapnmStepDiffSqBound m A₀ B₀ D₀ d₀ r (k - 1 - i)
  let q1 := (ν⁻¹ * M * S / (1 - σ)) * (β_k * σ * θ_k + (1 - β_k) * C_A) * r (k - 1) ^ 2
  let qsum := (1 - β_k) * (C_A * ν⁻¹ * M * S / (1 - σ)) *
    (∑ j ∈ Finset.Icc (k - m) (k - 1), r (j - 1) ^ 2)
  let h := (((m : ℝ) + 1) * (C_A * σ * ν⁻¹ * M + (1 - β_k) * C_A * ν⁻¹ ^ 2 * M ^ 2) /
      (1 - σ)) * Usum +
    ((1 - β_k) * θ_k * ν⁻¹ ^ 2 * M ^ 2 / (2 * (1 - σ))) *
      aapnmStepDiffSqBound m A₀ B₀ D₀ d₀ r (k - 1) +
    ((1 - β_k) * θ_k * ν⁻¹ ^ 2 * M ^ 2 * S ^ 2 / (2 * (1 - σ))) * r (k - 1) ^ 4 +
    ((1 - β_k) * C_A * ν⁻¹ ^ 2 * M ^ 2 * S ^ 2 / (2 * (1 - σ))) *
      (∑ j ∈ Finset.Icc 1 m, r (k - 1 - j) ^ 4)
  (Real.sqrt (1 - max 1 L * C_A * σ))⁻¹ * h + ν⁻¹ * M * (q1 + qsum + h) * qsum

/-- Right-hand side of Theorem `thm:aapnm` (`\eqref{eqn:convm}`). -/
def aapnmQuadraticRHS {Vh : Type*} [AddCommGroup Vh] [Module ℝ Vh]
    (A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ) (m : ℕ) (M ν F C_A L : ℝ)
    (u uTilde uHat : ℕ → Vh) (α : ℕ → ℕ → ℝ) (β : ℕ → ℝ) (k : ℕ) : ℝ :=
  let σ := oseenKappa M ν F; let θ := aapnmGain A u uTilde α m (k - 1)
  let C := aapnEquivRatio A L σ u uHat uTilde k
  let C₁ := aapnEquivRatio A L σ u uHat uTilde (k - 1)
  (ν⁻¹ * M * C₁⁻¹ ^ 2 * C / (1 - σ)) * (β k * σ * θ + (1 - β k) * C_A) *
      formNorm A (uTilde k - uHat (k - 1)) ^ 2 +
    (1 - β k) * (C_A * ν⁻¹ * M / (1 - σ)) *
      (∑ j ∈ Finset.Icc (k - m) (k - 1),
        (aapnEquivRatio A L σ u uHat uTilde (j - 1))⁻¹ ^ 2 *
          formNorm A (uTilde j - uHat (j - 1)) ^ 2) +
    aapnmHigherOrderRemainder m M ν F C_A L (β k) θ
      (fun j ↦ formNorm A (u (j + 1) - u j)) (fun j ↦ formNorm A (uTilde (j + 1) - uHat j)) k

/-- Explicit formula unfolding `aapnmQuadraticRHS`. -/
lemma aapnmQuadraticRHS_def {Vh : Type*} [AddCommGroup Vh] [Module ℝ Vh]
    (A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ) (m : ℕ) (M ν F C_A L : ℝ)
    (u uTilde uHat : ℕ → Vh) (α : ℕ → ℕ → ℝ) (β : ℕ → ℝ) (k : ℕ) :
    aapnmQuadraticRHS A m M ν F C_A L u uTilde uHat α β k =
      let σ := oseenKappa M ν F; let θ := aapnmGain A u uTilde α m (k - 1)
      let C := aapnEquivRatio A L σ u uHat uTilde k
      let C₁ := aapnEquivRatio A L σ u uHat uTilde (k - 1)
      (ν⁻¹ * M * C₁⁻¹ ^ 2 * C / (1 - σ)) * (β k * σ * θ + (1 - β k) * C_A) *
          formNorm A (uTilde k - uHat (k - 1)) ^ 2 +
        (1 - β k) * (C_A * ν⁻¹ * M / (1 - σ)) *
          (∑ j ∈ Finset.Icc (k - m) (k - 1),
            (aapnEquivRatio A L σ u uHat uTilde (j - 1))⁻¹ ^ 2 *
              formNorm A (uTilde j - uHat (j - 1)) ^ 2) +
        aapnmHigherOrderRemainder m M ν F C_A L (β k) θ
          (fun j ↦ formNorm A (u (j + 1) - u j))
          (fun j ↦ formNorm A (uTilde (j + 1) - uHat j)) k := by rfl

section GeneralProofCore

variable {Vh : Type*} [AddCommGroup Vh] [Module ℝ Vh]
  {A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} {bStar : Vh →ₗ[ℝ] Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} {ν : ℝ}
  {f : Vh →ₗ[ℝ] ℝ} {u uTilde uHat : ℕ → Vh} {α : ℕ → ℕ → ℝ} {β : ℕ → ℝ} {m : ℕ}

private lemma mul_bStar_abs_le_general {E : Type*} [AddCommGroup E] [Module ℝ E]
    {A : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {bStar : E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {M : ℝ}
    (hbBound : ∀ x y z : E, |bStar x y z| ≤ M * formNorm A x * formNorm A y * formNorm A z)
    (x y v : E) {bx by_ : ℝ} (hM : 0 ≤ M) (hx : formNorm A x ≤ bx) (hy : formNorm A y ≤ by_) :
    |bStar x y v| ≤ M * bx * by_ * formNorm A v :=
  (hbBound x y v).trans (mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left hx hM)
    hy (formNorm_nonneg A _) (mul_nonneg hM (le_trans (formNorm_nonneg A _) hx)))
    (formNorm_nonneg A _))

/-- General-depth variational identity for $w_{k,m}^\alpha$ at $k \ge m + 2$
(generalizing `\eqref{eqn:betak02}` and `\eqref{eqn:thm2eq1}`). -/
lemma aapnmResidualComb_diff_eq
    (htraj : IsAAPicardNewtonTrajectory A bStar ν f u uTilde uHat α β m)
    {k : ℕ} (hk : m + 2 ≤ k) (v : Vh) :
    ν * A (aapnmResidualComb u uTilde α m (k - 1)) v +
      bStar (u (k - 1)) (aapnmResidualComb u uTilde α m (k - 1)) v -
      (∑ j ∈ Finset.Icc 1 m,
        α k j * bStar (u (k - 1) - u (k - 1 - j)) (uTilde (k - j) - u (k - 1 - j)) v) +
      aapnmLeadingWeight α m (k - 1) *
        bStar (u (k - 1) - uHat (k - 1)) (u (k - 1) - uHat (k - 1)) v +
      (∑ j ∈ Finset.Icc 1 m,
        α k j * bStar (u (k - 1 - j) - uHat (k - 1 - j)) (u (k - 1 - j) - uHat (k - 1 - j)) v) =
      0 := by
  have htraj_step := (isAAPicardNewtonTrajectory_iff _ _ _ _ _ _ _ _ _ _).mp htraj
  have hmk : aapnWindowDepth m (k - 1) = m := aapnWindowDepth_eq_of_le (by omega)
  have hstep_eq : ∀ j : ℕ, j ≤ m →
      ν * A (uTilde (k - j) - u (k - 1 - j)) v +
        bStar (u (k - 1)) (uTilde (k - j) - u (k - 1 - j)) v -
        bStar (u (k - 1) - u (k - 1 - j)) (uTilde (k - j) - u (k - 1 - j)) v +
        bStar (u (k - 1 - j) - uHat (k - 1 - j)) (u (k - 1 - j) - uHat (k - 1 - j)) v = 0 := by
    intro j hj
    have hn := ((isAAPicardNewtonStep_iff _ _ _ _ _ _ _ _ _ _ _).mp
      (htraj_step (k - 2 - j))).2.2.2.2.2
    have hp := ((isAAPicardNewtonStep_iff _ _ _ _ _ _ _ _ _ _ _).mp
      (htraj_step (k - 1 - j))).1
    rw [show k - 2 - j + 1 = k - 1 - j by omega] at hn
    rw [show k - 1 - j + 1 = k - j by omega] at hp
    have heq := oseenPicard_newton_diff_eq hn hp v
    have hsub : bStar (u (k - 1 - j)) (uTilde (k - j) - u (k - 1 - j)) v =
        bStar (u (k - 1)) (uTilde (k - j) - u (k - 1 - j)) v -
          bStar (u (k - 1) - u (k - 1 - j)) (uTilde (k - j) - u (k - 1 - j)) v := by
      simp only [map_sub, LinearMap.sub_apply]; ring
    linarith
  have h0 := hstep_eq 0 (Nat.zero_le m)
  simp only [Nat.sub_zero, sub_self, map_zero, LinearMap.zero_apply, sub_zero] at h0
  have hsum_zero : ∑ j ∈ Finset.Icc 1 m, α k j *
      (ν * A (uTilde (k - j) - u (k - 1 - j)) v +
        bStar (u (k - 1)) (uTilde (k - j) - u (k - 1 - j)) v -
        bStar (u (k - 1) - u (k - 1 - j)) (uTilde (k - j) - u (k - 1 - j)) v +
        bStar (u (k - 1 - j) - uHat (k - 1 - j)) (u (k - 1 - j) - uHat (k - 1 - j)) v) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by rw [hstep_eq j (Finset.mem_Icc.mp hj).2, mul_zero]
  have hcomb : aapnmLeadingWeight α m (k - 1) *
      (ν * A (uTilde k - u (k - 1)) v + bStar (u (k - 1)) (uTilde k - u (k - 1)) v +
        bStar (u (k - 1) - uHat (k - 1)) (u (k - 1) - uHat (k - 1)) v) +
      ∑ j ∈ Finset.Icc 1 m, α k j *
        (ν * A (uTilde (k - j) - u (k - 1 - j)) v +
          bStar (u (k - 1)) (uTilde (k - j) - u (k - 1 - j)) v -
          bStar (u (k - 1) - u (k - 1 - j)) (uTilde (k - j) - u (k - 1 - j)) v +
          bStar (u (k - 1 - j) - uHat (k - 1 - j)) (u (k - 1 - j) - uHat (k - 1 - j)) v) = 0 := by
    rw [h0, hsum_zero]; ring
  have hw_exp : aapnmResidualComb u uTilde α m (k - 1) =
      aapnmLeadingWeight α m (k - 1) • (uTilde k - u (k - 1)) +
        ∑ j ∈ Finset.Icc 1 m, α k j • (uTilde (k - j) - u (k - 1 - j)) := by
    simp only [aapnmResidualComb_def, hmk, show k - 1 + 1 = k by omega]
  rw [hw_exp]
  simp only [map_add, map_sum, map_smul, LinearMap.add_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, smul_eq_mul]
  have hdist : ∑ j ∈ Finset.Icc 1 m, α k j *
      (ν * A (uTilde (k - j) - u (k - 1 - j)) v +
        bStar (u (k - 1)) (uTilde (k - j) - u (k - 1 - j)) v -
        bStar (u (k - 1) - u (k - 1 - j)) (uTilde (k - j) - u (k - 1 - j)) v +
        bStar (u (k - 1 - j) - uHat (k - 1 - j)) (u (k - 1 - j) - uHat (k - 1 - j)) v) =
      ν * ∑ j ∈ Finset.Icc 1 m, α k j * A (uTilde (k - j) - u (k - 1 - j)) v +
        (∑ j ∈ Finset.Icc 1 m, α k j * bStar (u (k - 1)) (uTilde (k - j) - u (k - 1 - j)) v) -
        (∑ j ∈ Finset.Icc 1 m,
          α k j * bStar (u (k - 1) - u (k - 1 - j)) (uTilde (k - j) - u (k - 1 - j)) v) +
        ∑ j ∈ Finset.Icc 1 m, α k j *
          bStar (u (k - 1 - j) - uHat (k - 1 - j)) (u (k - 1 - j) - uHat (k - 1 - j)) v := by
    simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum,
      mul_left_comm]
  rw [hdist] at hcomb; linarith

/-- General-depth variational identity for $u_k - \hat{u}_k$ at $k \ge m + 2$ in Theorem
`thm:aapnm`. -/
lemma aapnm_u_sub_uHat_eq
    (htraj : IsAAPicardNewtonTrajectory A bStar ν f u uTilde uHat α β m)
    {k : ℕ} (hk : m + 2 ≤ k) (v : Vh) :
    ν * A (u k - uHat k) v = -bStar (uHat k) (u k - uHat k) v -
      β k * bStar (aapnmResidualComb u uTilde α m (k - 1)) (uTilde k) v -
      bStar (u k - uHat k) (uTilde k) v +
      (1 - β k) * bStar (u k - u (k - 1)) (aapnmResidualComb u uTilde α m (k - 1)) v +
      (∑ j ∈ Finset.Icc 1 m, α k j * bStar (u k - u (k - 1 - j)) (uTilde k - uTilde (k - j)) v) +
      (1 - β k) * (∑ j ∈ Finset.Icc 1 m,
        α k j * bStar (u (k - 1) - u (k - 1 - j)) (uTilde (k - j) - u (k - 1 - j)) v) -
      (1 - β k) * aapnmLeadingWeight α m (k - 1) *
        bStar (u (k - 1) - uHat (k - 1)) (u (k - 1) - uHat (k - 1)) v -
      (1 - β k) * (∑ j ∈ Finset.Icc 1 m,
        α k j * bStar (u (k - 1 - j) - uHat (k - 1 - j)) (u (k - 1 - j) - uHat (k - 1 - j)) v) := by
  have htraj_step := (isAAPicardNewtonTrajectory_iff _ _ _ _ _ _ _ _ _ _).mp htraj
  have hmk : aapnWindowDepth m (k - 1) = m := aapnWindowDepth_eq_of_le (by omega)
  set c₀ := aapnmLeadingWeight α m (k - 1)
  set w := aapnmResidualComb u uTilde α m (k - 1)
  have hc_sum : c₀ + ∑ j ∈ Finset.Icc 1 m, α k j = 1 := by
    have h := aapnmLeadingWeight_add_sum α m (k - 1)
    rwa [hmk, show k - 1 + 1 = k by omega] at h
  have huHat : uHat k = c₀ • uTilde k +
      (∑ j ∈ Finset.Icc 1 m, α k j • uTilde (k - j)) - (1 - β k) • w := by
    have h := ((isAAPicardNewtonStep_iff _ _ _ _ _ _ _ _ _ _ _).mp
      (htraj_step (k - 1))).2.2.2.2.1
    rw [show k - 1 + 1 = k by omega, aapnmHatUpdate_eq_sub_smul_residual, hmk,
      show k - 1 + 1 = k by omega] at h
    exact h
  have hn := isNewtonNSStep_iff.mp
    ((isAAPicardNewtonStep_iff _ _ _ _ _ _ _ _ _ _ _).mp (htraj_step (k - 1))).2.2.2.2.2 v
  rw [show k - 1 + 1 = k by omega] at hn
  have hp0 := isOseenPicardStep_iff.mp
    ((isAAPicardNewtonStep_iff _ _ _ _ _ _ _ _ _ _ _).mp (htraj_step (k - 1))).1 v
  rw [show k - 1 + 1 = k by omega] at hp0
  have hp_j : ∀ j ∈ Finset.Icc 1 m,
      ν * A (uTilde (k - j)) v + bStar (u (k - 1 - j)) (uTilde (k - j)) v - f v = 0 := by
    intro j hj
    have hj_le := (Finset.mem_Icc.mp hj).2
    have hp := isOseenPicardStep_iff.mp
      ((isAAPicardNewtonStep_iff _ _ _ _ _ _ _ _ _ _ _).mp (htraj_step (k - 1 - j))).1 v
    rw [show k - 1 - j + 1 = k - j by omega] at hp
    exact sub_eq_zero.mpr hp
  have hr := aapnmResidualComb_diff_eq htraj hk v
  have hA_sub : A (u k - uHat k) v = A (u k) v - (c₀ * A (uTilde k) v +
      (∑ j ∈ Finset.Icc 1 m, α k j * A (uTilde (k - j)) v) - (1 - β k) * A w v) := by
    conv_lhs => rw [map_sub, huHat]
    simp [map_add, map_sub, map_sum, map_smul]
  have hb_r : bStar (u k) (uHat k) v = c₀ * bStar (u k) (uTilde k) v +
      (∑ j ∈ Finset.Icc 1 m, α k j * bStar (u k) (uTilde (k - j)) v) -
      (1 - β k) * bStar (u k) w v := by
    conv_lhs => rw [huHat]
    simp [map_add, map_sub, map_sum, map_smul]
  have hb_l : bStar (u k - uHat k) (uTilde k) v = bStar (u k) (uTilde k) v -
      (c₀ * bStar (uTilde k) (uTilde k) v +
        (∑ j ∈ Finset.Icc 1 m, α k j * bStar (uTilde (k - j)) (uTilde k) v) -
        (1 - β k) * bStar w (uTilde k) v) := by
    conv_lhs => rw [map_sub, huHat]
    simp [map_add, map_sub, map_sum, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  have hf_cancel : (c₀ + ∑ j ∈ Finset.Icc 1 m, α k j) * f v = f v := by rw [hc_sum, one_mul]
  have hsum_p : ∑ j ∈ Finset.Icc 1 m,
      α k j * (ν * A (uTilde (k - j)) v + bStar (u (k - 1 - j)) (uTilde (k - j)) v - f v) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by rw [hp_j j hj, mul_zero]
  have hcomb : (ν * A (u k) v + bStar (uHat k) (u k) v + bStar (u k) (uHat k) v -
      bStar (uHat k) (uHat k) v - f v) -
      c₀ * (ν * A (uTilde k) v + bStar (u (k - 1)) (uTilde k) v - f v) -
      (∑ j ∈ Finset.Icc 1 m,
        α k j * (ν * A (uTilde (k - j)) v + bStar (u (k - 1 - j)) (uTilde (k - j)) v - f v)) +
      (1 - β k) * (ν * A w v + bStar (u (k - 1)) w v -
        (∑ j ∈ Finset.Icc 1 m,
          α k j * bStar (u (k - 1) - u (k - 1 - j)) (uTilde (k - j) - u (k - 1 - j)) v) +
        c₀ * bStar (u (k - 1) - uHat (k - 1)) (u (k - 1) - uHat (k - 1)) v +
        ∑ j ∈ Finset.Icc 1 m,
          α k j * bStar (u (k - 1 - j) - uHat (k - 1 - j)) (u (k - 1 - j) - uHat (k - 1 - j)) v) =
      0 := by
    rw [hn, hp0, hsum_p, hr]; ring
  have hdist_p : ∑ j ∈ Finset.Icc 1 m,
      α k j * (ν * A (uTilde (k - j)) v + bStar (u (k - 1 - j)) (uTilde (k - j)) v - f v) =
      ν * ∑ j ∈ Finset.Icc 1 m, α k j * A (uTilde (k - j)) v +
        (∑ j ∈ Finset.Icc 1 m, α k j * bStar (u (k - 1 - j)) (uTilde (k - j)) v) -
        (∑ j ∈ Finset.Icc 1 m, α k j) * f v := by
    simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.sum_mul, Finset.mul_sum, mul_left_comm]
  have hid1 : bStar (uHat k) (u k) v - bStar (uHat k) (uHat k) v =
      bStar (uHat k) (u k - uHat k) v := by rw [map_sub, LinearMap.sub_apply]
  have hid2 : bStar (u k) w v - bStar (u (k - 1)) w v = bStar (u k - u (k - 1)) w v := by
    rw [map_sub, LinearMap.sub_apply, LinearMap.sub_apply]
  have hid3 : bStar (u k) (uTilde k) v -
      (c₀ * bStar (u k) (uTilde k) v +
        ∑ j ∈ Finset.Icc 1 m, α k j * bStar (u k) (uTilde (k - j)) v) +
      c₀ * bStar (u (k - 1)) (uTilde k) v +
      (∑ j ∈ Finset.Icc 1 m, α k j * bStar (u (k - 1 - j)) (uTilde (k - j)) v) -
      (c₀ * bStar (uTilde k) (uTilde k) v +
        ∑ j ∈ Finset.Icc 1 m, α k j * bStar (uTilde (k - j)) (uTilde k) v) =
      -bStar w (uTilde k) v + ∑ j ∈ Finset.Icc 1 m,
        α k j * bStar (u k - u (k - 1 - j)) (uTilde k - uTilde (k - j)) v := by
    have hw_def : bStar w (uTilde k) v = c₀ * bStar (uTilde k - u (k - 1)) (uTilde k) v +
        ∑ j ∈ Finset.Icc 1 m, α k j * bStar (uTilde (k - j) - u (k - 1 - j)) (uTilde k) v := by
      simp only [w, c₀, aapnmResidualComb_def, hmk, show k - 1 + 1 = k by omega, map_add, map_sum,
        map_smul, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    have hc0_split : (1 - c₀) * bStar (u k) (uTilde k) v =
        ∑ j ∈ Finset.Icc 1 m, α k j * bStar (u k) (uTilde k) v := by
      rw [show 1 - c₀ = ∑ j ∈ Finset.Icc 1 m, α k j by linarith, Finset.sum_mul]
    have hsum_id : ∑ j ∈ Finset.Icc 1 m,
        α k j * (bStar (u k) (uTilde k) v - bStar (u k) (uTilde (k - j)) v +
          bStar (u (k - 1 - j)) (uTilde (k - j)) v - bStar (uTilde (k - j)) (uTilde k) v +
          bStar (uTilde (k - j) - u (k - 1 - j)) (uTilde k) v) =
        ∑ j ∈ Finset.Icc 1 m, α k j *
          bStar (u k - u (k - 1 - j)) (uTilde k - uTilde (k - j)) v := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      congr 1
      have h1 : bStar (uTilde (k - j) - u (k - 1 - j)) (uTilde k) v =
          bStar (uTilde (k - j)) (uTilde k) v - bStar (u (k - 1 - j)) (uTilde k) v := by
        rw [map_sub, LinearMap.sub_apply, LinearMap.sub_apply]
      have h2 : bStar (u k - u (k - 1 - j)) (uTilde k - uTilde (k - j)) v =
          bStar (u k) (uTilde k) v - bStar (u k) (uTilde (k - j)) v -
            bStar (u (k - 1 - j)) (uTilde k) v + bStar (u (k - 1 - j)) (uTilde (k - j)) v := by
        simp only [map_sub, LinearMap.sub_apply]; ring
      linarith
    have h1_c0 : c₀ * bStar (u (k - 1)) (uTilde k) v - c₀ * bStar (uTilde k) (uTilde k) v +
        c₀ * bStar (uTilde k - u (k - 1)) (uTilde k) v = 0 := by
      have hsub : bStar (uTilde k - u (k - 1)) (uTilde k) v =
          bStar (uTilde k) (uTilde k) v - bStar (u (k - 1)) (uTilde k) v := by
        rw [map_sub, LinearMap.sub_apply, LinearMap.sub_apply]
      rw [hsub]; ring
    simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib] at hsum_id
    linarith [hw_def, hc0_split, hsum_id, h1_c0]
  have hA_nu : ν * A (u k - uHat k) v = ν * A (u k) v -
      (c₀ * (ν * A (uTilde k) v) + (ν * ∑ j ∈ Finset.Icc 1 m, α k j * A (uTilde (k - j)) v) -
        (1 - β k) * (ν * A w v)) := by
    rw [hA_sub]; ring
  rw [hA_nu, hb_l]; rw [hb_r, hdist_p] at hcomb
  apply sub_eq_zero.mp
  calc (ν * A (u k) v - (c₀ * (ν * A (uTilde k) v) +
        (ν * ∑ j ∈ Finset.Icc 1 m, α k j * A (uTilde (k - j)) v) - (1 - β k) * (ν * A w v))) -
      (-bStar (uHat k) (u k - uHat k) v - β k * bStar w (uTilde k) v -
        (bStar (u k) (uTilde k) v - (c₀ * bStar (uTilde k) (uTilde k) v +
          (∑ j ∈ Finset.Icc 1 m, α k j * bStar (uTilde (k - j)) (uTilde k) v) -
          (1 - β k) * bStar w (uTilde k) v)) +
        (1 - β k) * bStar (u k - u (k - 1)) w v +
        (∑ j ∈ Finset.Icc 1 m, α k j * bStar (u k - u (k - 1 - j)) (uTilde k - uTilde (k - j)) v) +
        (1 - β k) * (∑ j ∈ Finset.Icc 1 m,
          α k j * bStar (u (k - 1) - u (k - 1 - j)) (uTilde (k - j) - u (k - 1 - j)) v) -
        (1 - β k) * c₀ * bStar (u (k - 1) - uHat (k - 1)) (u (k - 1) - uHat (k - 1)) v -
        (1 - β k) * (∑ j ∈ Finset.Icc 1 m,
          α k j * bStar (u (k - 1 - j) - uHat (k - 1 - j)) (u (k - 1 - j) - uHat (k - 1 - j)) v))
      = ((ν * A (u k) v + bStar (uHat k) (u k) v +
          (c₀ * bStar (u k) (uTilde k) v +
            (∑ j ∈ Finset.Icc 1 m, α k j * bStar (u k) (uTilde (k - j)) v) -
            (1 - β k) * bStar (u k) w v) - bStar (uHat k) (uHat k) v - f v) -
          c₀ * (ν * A (uTilde k) v + bStar (u (k - 1)) (uTilde k) v - f v) -
          (ν * ∑ j ∈ Finset.Icc 1 m, α k j * A (uTilde (k - j)) v +
            (∑ j ∈ Finset.Icc 1 m, α k j * bStar (u (k - 1 - j)) (uTilde (k - j)) v) -
            (∑ j ∈ Finset.Icc 1 m, α k j) * f v) +
          (1 - β k) * (ν * A w v + bStar (u (k - 1)) w v -
            (∑ j ∈ Finset.Icc 1 m,
              α k j * bStar (u (k - 1) - u (k - 1 - j)) (uTilde (k - j) - u (k - 1 - j)) v) +
            c₀ * bStar (u (k - 1) - uHat (k - 1)) (u (k - 1) - uHat (k - 1)) v +
            ∑ j ∈ Finset.Icc 1 m, α k j *
              bStar (u (k - 1 - j) - uHat (k - 1 - j)) (u (k - 1 - j) - uHat (k - 1 - j)) v)) +
        (f v - (c₀ + ∑ j ∈ Finset.Icc 1 m, α k j) * f v) +
        (bStar (uHat k) (u k - uHat k) v -
          (bStar (uHat k) (u k) v - bStar (uHat k) (uHat k) v)) +
        (1 - β k) * ((bStar (u k) w v - bStar (u (k - 1)) w v) - bStar (u k - u (k - 1)) w v) +
        ((bStar (u k) (uTilde k) v -
            (c₀ * bStar (u k) (uTilde k) v +
              ∑ j ∈ Finset.Icc 1 m, α k j * bStar (u k) (uTilde (k - j)) v) +
            c₀ * bStar (u (k - 1)) (uTilde k) v +
            (∑ j ∈ Finset.Icc 1 m, α k j * bStar (u (k - 1 - j)) (uTilde (k - j)) v) -
            (c₀ * bStar (uTilde k) (uTilde k) v +
              ∑ j ∈ Finset.Icc 1 m, α k j * bStar (uTilde (k - j)) (uTilde k) v)) -
          (-bStar w (uTilde k) v +
            ∑ j ∈ Finset.Icc 1 m,
              α k j * bStar (u k - u (k - 1 - j)) (uTilde k - uTilde (k - j)) v)) := by ring
    _ = 0 := by rw [hcomb, hf_cancel, hid1, hid2, hid3]; ring

/-- Recursive square bound $\|u_{n+1} - u_n\|_A^2 \le \text{aapnmStepDiffSqBound}$ for every
$n \in \mathbb{N}$ under Lemma `lemma20m` hypotheses. -/
lemma formNorm_u_succ_sub_sq_le_aapnmStepDiffSqBound (hA : IsInnerProductForm A)
    {M F C_A L : ℝ} (hν : 0 < ν) (hM : 0 ≤ M) (hF : 0 ≤ F)
    (hf : ∀ v : Vh, |f v| ≤ F * formNorm A v) (hskew : ∀ w v : Vh, bStar w v v = 0)
    (hbBound : ∀ x y z : Vh, |bStar x y z| ≤ M * formNorm A x * formNorm A y * formNorm A z)
    (htraj : IsAAPicardNewtonTrajectory A bStar ν f u uTilde uHat α β m)
    (hCA : HasBoundedGeneralWeights α m C_A) (hL : HasBoundedIterates A ν F u L)
    (hσCL : oseenKappa M ν F * C_A * max 1 L < 1) (n : ℕ) :
    let σ := oseenKappa M ν F; let S := 2 + 4 * σ ^ 2 * L ^ 2; let denom := 1 - σ * C_A * max 1 L
    formNorm A (u (n + 1) - u n) ^ 2 ≤ aapnmStepDiffSqBound m
      ((2 * ((m : ℝ) + 2) * ν⁻¹ * M * σ ^ 2 * C_A ^ 2) / denom)
      (((S + 2 * ((m : ℝ) + 2)) * ν⁻¹ * M) / denom)
      ((2 * ((m : ℝ) + 2) * ν⁻¹ ^ 3 * M ^ 3 * S ^ 2) / denom)
      (fun j ↦ formNorm A (u (j + 1) - u j))
      (fun j ↦ formNorm A (uTilde (j + 1) - uHat j)) n := by
  dsimp only
  set σ := oseenKappa M ν F; set S := 2 + 4 * σ ^ 2 * L ^ 2; set denom := 1 - σ * C_A * max 1 L
  set A₀ := (2 * ((m : ℝ) + 2) * ν⁻¹ * M * σ ^ 2 * C_A ^ 2) / denom
  set B₀ := ((S + 2 * ((m : ℝ) + 2)) * ν⁻¹ * M) / denom
  let D₀ := (2 * ((m : ℝ) + 2) * ν⁻¹ ^ 3 * M ^ 3 * S ^ 2) / denom
  let d₀ : ℕ → ℝ := fun j ↦ formNorm A (u (j + 1) - u j)
  let r : ℕ → ℝ := fun j ↦ formNorm A (uTilde (j + 1) - uHat j)
  have htraj_step := (isAAPicardNewtonTrajectory_iff _ _ _ _ _ _ _ _ _ _).mp htraj
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n < m + 1
    · rw [aapnmStepDiffSqBound_of_lt _ _ _ _ _ hn]
    · have hn_ge : m + 1 ≤ n := by omega
      rw [aapnmStepDiffSqBound_of_le _ _ _ _ _ hn_ge]
      have hstep := formNorm_u_succ_sub_le_of_aapnm hA hν hM hF hf hskew hbBound htraj hCA hL hσCL
        hn_ge
      dsimp only at hstep
      have hC := aapnEquivRatio_spec_of_aapnm hA hν hM hF hf hskew hbBound htraj hCA hL hσCL
        (k := n) (by omega)
      set C := aapnEquivRatio A L σ u uHat uTilde n; set θ := aapnmGain A u uTilde α m n
      have hS_nn : 0 ≤ S := by positivity
      have hCinv_sq : C⁻¹ ^ 2 ≤ S := by
        have h1 := pow_le_pow_left₀ (inv_nonneg.mpr hC.1.le) hC.2.2.2.1 2
        rwa [Real.sq_sqrt hS_nn] at h1
      have hCinv_4 : C⁻¹ ^ 4 ≤ S ^ 2 := by
        have h := pow_le_pow_left₀ (sq_nonneg C⁻¹) hCinv_sq 2; nlinarith
      have hθ_sq : θ ^ 2 ≤ 1 := by
        have hθ := aapnmGain_mem_Icc (htraj := htraj) (k := n); nlinarith [hθ.1, hθ.2]
      have hβ_sq : (1 - β (n + 1)) ^ 2 ≤ 1 := by
        have hs := (isAAPicardNewtonStep_iff _ _ _ _ _ _ _ _ _ _ _).mp (htraj_step n)
        nlinarith [hs.2.1, hs.2.2.1]
      have hdenom : 0 < denom := sub_pos.mpr hσCL
      have hc2 : ((C⁻¹ ^ 2 + 2 * ((m : ℝ) + 2)) * ν⁻¹ * M) / denom * r n ^ 2 ≤ B₀ * r n ^ 2 := by
        dsimp only [B₀]; gcongr
      have hc4 : (2 * ((m : ℝ) + 2) * ν⁻¹ ^ 3 * M ^ 3 * (1 - β (n + 1)) ^ 2 * θ ^ 2 *
          C⁻¹ ^ 4) / denom * r n ^ 4 ≤ D₀ * r n ^ 4 := by
        have hmul : (1 - β (n + 1)) ^ 2 * θ ^ 2 * C⁻¹ ^ 4 ≤ S ^ 2 :=
          (mul_le_mul (mul_le_mul hβ_sq hθ_sq (sq_nonneg θ) zero_le_one) hCinv_4
            (by positivity) (by norm_num)).trans_eq (by ring)
        have hnum : 2 * ((m : ℝ) + 2) * ν⁻¹ ^ 3 * M ^ 3 *
            ((1 - β (n + 1)) ^ 2 * θ ^ 2 * C⁻¹ ^ 4) ≤
            2 * ((m : ℝ) + 2) * ν⁻¹ ^ 3 * M ^ 3 * S ^ 2 :=
          mul_le_mul_of_nonneg_left hmul (by positivity)
        have hnum' : 2 * ((m : ℝ) + 2) * ν⁻¹ ^ 3 * M ^ 3 * (1 - β (n + 1)) ^ 2 * θ ^ 2 * C⁻¹ ^ 4 ≤
            2 * ((m : ℝ) + 2) * ν⁻¹ ^ 3 * M ^ 3 * S ^ 2 := by linarith
        dsimp only [D₀]; gcongr
      have hsum_le : ∑ i ∈ Finset.range m, formNorm A (u (n - i) - u (n - 1 - i)) ^ 2 ≤
          ∑ i ∈ Finset.range m, aapnmStepDiffSqBound m A₀ B₀ D₀ d₀ r (n - 1 - i) := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hi_lt : i < m := Finset.mem_range.mp hi
        have hidx : u (n - i) - u (n - 1 - i) = u ((n - 1 - i) + 1) - u (n - 1 - i) := by
          congr 2; omega
        rw [hidx]; exact ih (n - 1 - i) (by omega)
      have hA₀_nn : 0 ≤ A₀ := by positivity
      have hlin : formNorm A (u (n + 1) - u n) ≤
          A₀ * (∑ i ∈ Finset.range m, aapnmStepDiffSqBound m A₀ B₀ D₀ d₀ r (n - 1 - i)) +
            B₀ * r n ^ 2 + D₀ * r n ^ 4 := by
        have hU := mul_le_mul_of_nonneg_left hsum_le hA₀_nn
        linarith
      have hsq := pow_le_pow_left₀ (formNorm_nonneg A _) hlin 2
      set a := A₀ * (∑ i ∈ Finset.range m, aapnmStepDiffSqBound m A₀ B₀ D₀ d₀ r (n - 1 - i))
      set b := B₀ * r n ^ 2; set c := D₀ * r n ^ 4
      have h3 : (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
        nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (a - c)]
      have hsum_sq : (∑ i ∈ Finset.range m, aapnmStepDiffSqBound m A₀ B₀ D₀ d₀ r (n - 1 - i)) ^ 2 ≤
          (m : ℝ) * ∑ i ∈ Finset.range m, aapnmStepDiffSqBound m A₀ B₀ D₀ d₀ r (n - 1 - i) ^ 2 := by
        simpa [Finset.card_range] using
          sq_sum_le_card_mul_sum_sq (s := Finset.range m)
            (f := fun i ↦ aapnmStepDiffSqBound m A₀ B₀ D₀ d₀ r (n - 1 - i))
      have ha_sq : a ^ 2 ≤ (m : ℝ) * A₀ ^ 2 *
          ∑ i ∈ Finset.range m, aapnmStepDiffSqBound m A₀ B₀ D₀ d₀ r (n - 1 - i) ^ 2 := by
        calc a ^ 2
            = A₀ ^ 2 *
                (∑ i ∈ Finset.range m,
                  aapnmStepDiffSqBound m A₀ B₀ D₀ d₀ r (n - 1 - i)) ^ 2 := by
              dsimp only [a]; ring
          _ ≤ A₀ ^ 2 * ((m : ℝ) *
                ∑ i ∈ Finset.range m, aapnmStepDiffSqBound m A₀ B₀ D₀ d₀ r (n - 1 - i) ^ 2) :=
              mul_le_mul_of_nonneg_left hsum_sq (sq_nonneg A₀)
          _ = (m : ℝ) * A₀ ^ 2 *
                ∑ i ∈ Finset.range m,
                  aapnmStepDiffSqBound m A₀ B₀ D₀ d₀ r (n - 1 - i) ^ 2 := by ring
      refine hsq.trans (h3.trans ?_)
      have hb_sq : b ^ 2 = B₀ ^ 2 * r n ^ 4 := by dsimp only [b]; ring
      have hc_sq : c ^ 2 = D₀ ^ 2 * r n ^ 8 := by dsimp only [c]; ring
      linarith

/-- Helper bound isolating $T_1 + T_2$ and the fourth-order remainder $h_{\mathrm{rem}}$ in
Theorem `thm:aapnm` (`\eqref{eqn:convm}`). -/
private lemma aapnm_v_sub_T12_le (hA : IsInnerProductForm A) {M F C_A L : ℝ}
    (hν : 0 < ν) (hM : 0 ≤ M) (hF : 0 ≤ F) (hf : ∀ v : Vh, |f v| ≤ F * formNorm A v)
    (hskew : ∀ w v : Vh, bStar w v v = 0)
    (hbBound : ∀ x y z : Vh, |bStar x y z| ≤ M * formNorm A x * formNorm A y * formNorm A z)
    (htraj : IsAAPicardNewtonTrajectory A bStar ν f u uTilde uHat α β m)
    (hCA : HasBoundedGeneralWeights α m C_A) (hL : HasBoundedIterates A ν F u L)
    (hσ : oseenKappa M ν F < 1) (hσCL : oseenKappa M ν F * C_A * max 1 L < 1)
    {k : ℕ} (hk : m + 2 ≤ k) :
    let σ := oseenKappa M ν F
    let θ := aapnmGain A u uTilde α m (k - 1)
    let C₁ := aapnEquivRatio A L σ u uHat uTilde (k - 1)
    let S := 2 + 4 * σ ^ 2 * L ^ 2
    let denom := 1 - σ * C_A * max 1 L
    let A₀ := (2 * ((m : ℝ) + 2) * ν⁻¹ * M * σ ^ 2 * C_A ^ 2) / denom
    let B₀ := ((S + 2 * ((m : ℝ) + 2)) * ν⁻¹ * M) / denom
    let D₀ := (2 * ((m : ℝ) + 2) * ν⁻¹ ^ 3 * M ^ 3 * S ^ 2) / denom
    let d₀ : ℕ → ℝ := fun j ↦ formNorm A (u (j + 1) - u j)
    let r : ℕ → ℝ := fun j ↦ formNorm A (uTilde (j + 1) - uHat j)
    let Usum := ∑ i ∈ Finset.range (m + 1), aapnmStepDiffSqBound m A₀ B₀ D₀ d₀ r (k - 1 - i)
    let T1 := (ν⁻¹ * M * C₁⁻¹ ^ 2 / (1 - σ)) * (β k * σ * θ + (1 - β k) * C_A) *
      formNorm A (uTilde k - uHat (k - 1)) ^ 2
    let T2 := (1 - β k) * (C_A * ν⁻¹ * M / (1 - σ)) *
      (∑ j ∈ Finset.Icc (k - m) (k - 1),
        (aapnEquivRatio A L σ u uHat uTilde (j - 1))⁻¹ ^ 2 *
          formNorm A (uTilde j - uHat (j - 1)) ^ 2)
    let h_rem := (((m : ℝ) + 1) * (C_A * σ * ν⁻¹ * M + (1 - β k) * C_A * ν⁻¹ ^ 2 * M ^ 2) /
        (1 - σ)) * Usum +
      ((1 - β k) * θ * ν⁻¹ ^ 2 * M ^ 2 / (2 * (1 - σ))) *
        aapnmStepDiffSqBound m A₀ B₀ D₀ d₀ r (k - 1) +
      ((1 - β k) * θ * ν⁻¹ ^ 2 * M ^ 2 * S ^ 2 / (2 * (1 - σ))) * r (k - 1) ^ 4 +
      ((1 - β k) * C_A * ν⁻¹ ^ 2 * M ^ 2 * S ^ 2 / (2 * (1 - σ))) *
        (∑ j ∈ Finset.Icc 1 m, r (k - 1 - j) ^ 4)
    formNorm A (u k - uHat k) - (T1 + T2) ≤ h_rem := by
  dsimp only
  have htraj_step := (isAAPicardNewtonTrajectory_iff _ _ _ _ _ _ _ _ _ _).mp htraj
  set σ := oseenKappa M ν F
  set θ := aapnmGain A u uTilde α m (k - 1)
  set C := aapnEquivRatio A L σ u uHat uTilde k
  set C₁ := aapnEquivRatio A L σ u uHat uTilde (k - 1)
  set S := 2 + 4 * σ ^ 2 * L ^ 2; set denom := 1 - σ * C_A * max 1 L
  set A₀ := (2 * ((m : ℝ) + 2) * ν⁻¹ * M * σ ^ 2 * C_A ^ 2) / denom
  set B₀ := ((S + 2 * ((m : ℝ) + 2)) * ν⁻¹ * M) / denom
  set D₀ := (2 * ((m : ℝ) + 2) * ν⁻¹ ^ 3 * M ^ 3 * S ^ 2) / denom
  set d₀ : ℕ → ℝ := fun j ↦ formNorm A (u (j + 1) - u j)
  set r : ℕ → ℝ := fun j ↦ formNorm A (uTilde (j + 1) - uHat j)
  set v := u k - uHat k
  have hmk : aapnWindowDepth m (k - 1) = m := aapnWindowDepth_eq_of_le (by omega)
  have hCk := aapnEquivRatio_spec_of_aapnm hA hν hM hF hf hskew hbBound htraj hCA hL hσCL
    (k := k) (by omega)
  have hC₁ := aapnEquivRatio_spec_of_aapnm hA hν hM hF hf hskew hbBound htraj hCA hL hσCL
    (k := k - 1) (by omega)
  have hs := (isAAPicardNewtonStep_iff _ _ _ _ _ _ _ _ _ _ _).mp (htraj_step (k - 1))
  rw [show k - 1 + 1 = k by omega] at hs
  have hβ0 : 0 ≤ β k := hs.2.1.le; have h1mβ : 0 ≤ 1 - β k := sub_nonneg.mpr hs.2.2.1
  have hθ_nn : 0 ≤ θ := (aapnmGain_mem_Icc (htraj := htraj) (k := k - 1)).1
  have hCA_nn : 0 ≤ C_A := ((hasBoundedGeneralWeights_iff _ _ _).mp hCA).1.le
  have h1mσ : 0 < 1 - σ := sub_pos.mpr hσ; have hσ_nn : 0 ≤ σ := oseenKappa_nonneg hM hF
  have hS_nn : 0 ≤ S := by positivity
  have hC₁_sq : C₁⁻¹ ^ 2 ≤ S := by
    have h := pow_le_pow_left₀ (inv_nonneg.mpr hC₁.1.le) hC₁.2.2.2.1 2
    rwa [Real.sq_sqrt hS_nn] at h
  have hC₁_4 : C₁⁻¹ ^ 4 ≤ S ^ 2 := by have h := pow_le_pow_left₀ (sq_nonneg _) hC₁_sq 2; nlinarith
  have hCj_spec : ∀ j ∈ Finset.Icc 1 m,
      let Cj := aapnEquivRatio A L σ u uHat uTilde (k - 1 - j)
      Cj⁻¹ ^ 2 ≤ S ∧ Cj⁻¹ ^ 4 ≤ S ^ 2 ∧
        formNorm A (u (k - 1 - j) - uHat (k - 1 - j)) ^ 2 = Cj⁻¹ ^ 2 * r (k - 1 - j) ^ 2 ∧
        formNorm A (uTilde (k - j) - u (k - 1 - j)) ≤ ν⁻¹ * M * (Cj⁻¹ ^ 2 * r (k - 1 - j) ^ 2) := by
    intro j hj
    have hj_le := (Finset.mem_Icc.mp hj).2
    have hspec := aapnEquivRatio_spec_of_aapnm hA hν hM hF hf hskew hbBound htraj hCA hL hσCL
      (k := k - 1 - j) (by omega)
    set Cj := aapnEquivRatio A L σ u uHat uTilde (k - 1 - j)
    have hsq : Cj⁻¹ ^ 2 ≤ S := by
      have h := pow_le_pow_left₀ (inv_nonneg.mpr hspec.1.le) hspec.2.2.2.1 2
      rwa [Real.sq_sqrt hS_nn] at h
    have h4 : Cj⁻¹ ^ 4 ≤ S ^ 2 := by have h := pow_le_pow_left₀ (sq_nonneg _) hsq 2; nlinarith
    have hueq : formNorm A (u (k - 1 - j) - uHat (k - 1 - j)) ^ 2 =
        Cj⁻¹ ^ 2 * r (k - 1 - j) ^ 2 := by
      have h := hspec.2.2.2.2.2; rw [show k - 1 - j + 1 = k - j by omega] at h
      dsimp only [Cj, σ]
      simp only [r, show k - 1 - j + 1 = k - j by omega, h, mul_pow]
    have hq : formNorm A (uTilde (k - j) - u (k - 1 - j)) ≤
        ν⁻¹ * M * (Cj⁻¹ ^ 2 * r (k - 1 - j) ^ 2) := by
      rw [← hueq]; simpa [show k - 1 - j + 1 = k - j by omega] using
        formNorm_uTilde_sub_u_le_sq_of_aapnm hA hν hM hskew hbBound htraj
          (k := k - 1 - j) (by omega)
    exact ⟨hsq, h4, hueq, hq⟩
  set Usum := ∑ i ∈ Finset.range (m + 1), aapnmStepDiffSqBound m A₀ B₀ D₀ d₀ r (k - 1 - i)
  have hUsum_nn : 0 ≤ Usum := Finset.sum_nonneg fun _ _ ↦ aapnmStepDiffSqBound_nonneg _ _ _ _ _ _ _
  have hU0_nn : 0 ≤ aapnmStepDiffSqBound m A₀ B₀ D₀ d₀ r (k - 1) :=
    aapnmStepDiffSqBound_nonneg _ _ _ _ _ _ _
  set Dext := ∑ i ∈ Finset.range (m + 1), formNorm A (u (k - i) - u (k - 1 - i))
  have hDext_sq : Dext ^ 2 ≤ ((m : ℝ) + 1) * Usum := by
    have h1 : Dext ^ 2 ≤ ((m : ℝ) + 1) *
        ∑ i ∈ Finset.range (m + 1), formNorm A (u (k - i) - u (k - 1 - i)) ^ 2 := by
      simpa [Dext, Finset.card_range] using
        sq_sum_le_card_mul_sum_sq (s := Finset.range (m + 1))
          (f := fun i ↦ formNorm A (u (k - i) - u (k - 1 - i)))
    have h2 : ∑ i ∈ Finset.range (m + 1), formNorm A (u (k - i) - u (k - 1 - i)) ^ 2 ≤ Usum := by
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hi_lt := Finset.mem_range.mp hi
      have hidx : u (k - i) - u (k - 1 - i) = u ((k - 1 - i) + 1) - u (k - 1 - i) := by
        congr 2; omega
      rw [hidx]; exact formNorm_u_succ_sub_sq_le_aapnmStepDiffSqBound hA hν hM hF hf hskew hbBound
        htraj hCA hL hσCL (k - 1 - i)
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  have hd0_le : formNorm A (u k - u (k - 1)) ^ 2 ≤
      aapnmStepDiffSqBound m A₀ B₀ D₀ d₀ r (k - 1) := by
    have hidx : u k - u (k - 1) = u ((k - 1) + 1) - u (k - 1) := by congr 2; omega
    rw [hidx]; exact formNorm_u_succ_sub_sq_le_aapnmStepDiffSqBound hA hν hM hF hf hskew hbBound
      htraj hCA hL hσCL (k - 1)
  have hu_diff_le : ∀ j ∈ Finset.Icc 1 m, formNorm A (u k - u (k - 1 - j)) ≤ Dext := by
    intro j hj
    have hj_le := (Finset.mem_Icc.mp hj).2
    have htel : ∀ s : ℕ, s ≤ m + 1 → formNorm A (u k - u (k - s)) ≤
        ∑ i ∈ Finset.range s, formNorm A (u (k - i) - u (k - 1 - i)) := by
      intro s hs_le
      induction s with
      | zero => simp
      | succ s ih =>
        have hsp : u k - u (k - (s + 1)) = (u k - u (k - s)) + (u (k - s) - u (k - 1 - s)) := by
          rw [show k - (s + 1) = k - 1 - s by omega]; abel
        rw [hsp, Finset.sum_range_succ]
        linarith [formNorm_add_le hA (u k - u (k - s)) (u (k - s) - u (k - 1 - s)), ih (by omega)]
    rw [show k - 1 - j = k - (j + 1) by omega]
    refine (htel (j + 1) (by omega)).trans ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
      (fun _ _ _ ↦ formNorm_nonneg A _)
  have hu_prev_diff_le : ∀ j ∈ Finset.Icc 1 m,
      formNorm A (u (k - 1) - u (k - 1 - j)) ≤ Dext := by
    intro j hj
    have hj_le := (Finset.mem_Icc.mp hj).2
    have htel : ∀ s : ℕ, s ≤ m → formNorm A (u (k - 1) - u (k - 1 - s)) ≤
        ∑ i ∈ Finset.Ico 1 (s + 1), formNorm A (u (k - i) - u (k - 1 - i)) := by
      intro s hs_le
      induction s with
      | zero => simp
      | succ s ih =>
        have hsp : u (k - 1) - u (k - 1 - (s + 1)) =
            (u (k - 1) - u (k - 1 - s)) + (u (k - (s + 1)) - u (k - 1 - (s + 1))) := by
          rw [show k - 1 - (s + 1) = k - 1 - s - 1 by omega,
            show k - (s + 1) = k - 1 - s by omega]; abel
        rw [hsp, Finset.sum_Ico_succ_top (Nat.succ_le_succ (Nat.zero_le s))]
        linarith [formNorm_add_le hA (u (k - 1) - u (k - 1 - s))
          (u (k - (s + 1)) - u (k - 1 - (s + 1))), ih (by omega)]
    refine (htel j hj_le).trans ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun x hx ↦ Finset.mem_range.mpr (by have := (Finset.mem_Ico.mp hx).2; omega))
      (fun _ _ _ ↦ formNorm_nonneg A _)
  have hut_diff_le : ∀ j ∈ Finset.Icc 1 m,
      formNorm A (uTilde k - uTilde (k - j)) ≤ σ * Dext := by
    intro j hj
    have hj_le := (Finset.mem_Icc.mp hj).2
    have h1 := formNorm_uTilde_sub_past_le hA hν hM hF hf hskew hbBound htraj
      (k := k - 1) (j := j) (by omega) hj_le
    rw [show k - 1 + 1 = k by omega] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ hσ_nn)
    have hshift : ∑ i ∈ Finset.range m, formNorm A (u (k - 1 - i) - u (k - 1 - 1 - i)) =
        ∑ i ∈ Finset.Icc 1 m, formNorm A (u (k - i) - u (k - 1 - i)) := by
      refine Finset.sum_bij (fun i _ ↦ i + 1) ?_ ?_ ?_ ?_
      · intro i hi; exact Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hi; omega⟩
      · intro a _ b _ hab; omega
      · intro b hb; have := Finset.mem_Icc.mp hb
        exact ⟨b - 1, Finset.mem_range.mpr (by omega), by omega⟩
      · intro i _; congr 2 <;> (congr 1; omega)
    rw [hshift]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun x hx ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hx; omega))
      (fun _ _ _ ↦ formNorm_nonneg A _)
  have hCA_sum : ∑ j ∈ Finset.Icc 1 m, |α k j| ≤ C_A := by
    have h := ((hasBoundedGeneralWeights_iff _ _ _).mp hCA).2 (k - 1)
    rw [hmk, show k - 1 + 1 = k by omega] at h
    linarith [abs_nonneg (aapnmLeadingWeight α m (k - 1))]
  have hc0_le : |aapnmLeadingWeight α m (k - 1)| ≤ C_A := by
    have h := ((hasBoundedGeneralWeights_iff _ _ _).mp hCA).2 (k - 1); rw [hmk] at h
    linarith [Finset.sum_nonneg (s := Finset.Icc 1 m) (fun j _ ↦ abs_nonneg (α (k - 1 + 1) j))]
  have hreindex : ∑ j ∈ Finset.Icc 1 m,
      (aapnEquivRatio A L σ u uHat uTilde (k - 1 - j))⁻¹ ^ 2 * r (k - 1 - j) ^ 2 =
      ∑ j ∈ Finset.Icc (k - m) (k - 1),
        (aapnEquivRatio A L σ u uHat uTilde (j - 1))⁻¹ ^ 2 *
          formNorm A (uTilde j - uHat (j - 1)) ^ 2 := by
    refine Finset.sum_bij (fun j _ ↦ k - j) ?_ ?_ ?_ ?_
    · intro j hj; have := Finset.mem_Icc.mp hj; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro a ha b hb hab; have := Finset.mem_Icc.mp ha; have := Finset.mem_Icc.mp hb; omega
    · intro n hn; have := Finset.mem_Icc.mp hn
      refine ⟨k - n, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro j hj; have := Finset.mem_Icc.mp hj
      simp only [r, show k - j - 1 + 1 = k - j by omega, show k - 1 - j = k - j - 1 by omega]
  set T1 := (ν⁻¹ * M * C₁⁻¹ ^ 2 / (1 - σ)) * (β k * σ * θ + (1 - β k) * C_A) *
    formNorm A (uTilde k - uHat (k - 1)) ^ 2
  set T2 := (1 - β k) * (C_A * ν⁻¹ * M / (1 - σ)) *
    (∑ j ∈ Finset.Icc (k - m) (k - 1),
      (aapnEquivRatio A L σ u uHat uTilde (j - 1))⁻¹ ^ 2 *
        formNorm A (uTilde j - uHat (j - 1)) ^ 2)
  set q1 := (ν⁻¹ * M * S / (1 - σ)) * (β k * σ * θ + (1 - β k) * C_A) * r (k - 1) ^ 2
  set qsum := (1 - β k) * (C_A * ν⁻¹ * M * S / (1 - σ)) *
    (∑ j ∈ Finset.Icc (k - m) (k - 1), r (j - 1) ^ 2)
  set h_rem := (((m : ℝ) + 1) * (C_A * σ * ν⁻¹ * M + (1 - β k) * C_A * ν⁻¹ ^ 2 * M ^ 2) /
      (1 - σ)) * Usum +
    ((1 - β k) * θ * ν⁻¹ ^ 2 * M ^ 2 / (2 * (1 - σ))) *
      aapnmStepDiffSqBound m A₀ B₀ D₀ d₀ r (k - 1) +
    ((1 - β k) * θ * ν⁻¹ ^ 2 * M ^ 2 * S ^ 2 / (2 * (1 - σ))) * r (k - 1) ^ 4 +
    ((1 - β k) * C_A * ν⁻¹ ^ 2 * M ^ 2 * S ^ 2 / (2 * (1 - σ))) *
      (∑ j ∈ Finset.Icc 1 m, r (k - 1 - j) ^ 4)
  have hT1 : T1 ≤ q1 := by
    dsimp only [T1, q1, r]; rw [show k - 1 + 1 = k by omega]; gcongr
  have hT2 : T2 ≤ qsum := by
    dsimp only [T2, qsum]
    have hsum_le : ∑ j ∈ Finset.Icc (k - m) (k - 1),
        (aapnEquivRatio A L σ u uHat uTilde (j - 1))⁻¹ ^ 2 *
          formNorm A (uTilde j - uHat (j - 1)) ^ 2 ≤
        S * ∑ j ∈ Finset.Icc (k - m) (k - 1), r (j - 1) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun n hn ↦ ?_
      have hn_mem := Finset.mem_Icc.mp hn
      have hspec := aapnEquivRatio_spec_of_aapnm hA hν hM hF hf hskew hbBound htraj hCA hL hσCL
        (k := n - 1) (by omega)
      have hsq : (aapnEquivRatio A L σ u uHat uTilde (n - 1))⁻¹ ^ 2 ≤ S := by
        have h := pow_le_pow_left₀ (inv_nonneg.mpr hspec.1.le) hspec.2.2.2.1 2
        rwa [Real.sq_sqrt hS_nn] at h
      simp only [r, show n - 1 + 1 = n by omega]
      exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
    exact (mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans_eq (by ring)
  by_cases hv0 : formNorm A v = 0
  · rw [hv0, zero_sub]
    have hT_nn : 0 ≤ T1 + T2 := by
      have hsum_nn : 0 ≤ ∑ j ∈ Finset.Icc (k - m) (k - 1),
          (aapnEquivRatio A L σ u uHat uTilde (j - 1))⁻¹ ^ 2 *
            formNorm A (uTilde j - uHat (j - 1)) ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ by positivity
      dsimp only [T1, T2]; positivity
    have hh_nn : 0 ≤ h_rem := by
      have hr4_nn : 0 ≤ ∑ j ∈ Finset.Icc 1 m, r (k - 1 - j) ^ 4 :=
        Finset.sum_nonneg fun _ _ ↦ by positivity
      dsimp only [h_rem]; positivity
    exact (neg_nonpos.mpr hT_nn).trans hh_nn
  · exact (by
      have hv_pos : 0 < formNorm A v := lt_of_le_of_ne (formNorm_nonneg A v) (Ne.symm hv0)
      have heq := aapnm_u_sub_uHat_eq htraj hk v
      rw [← formNorm_sq hA v, hskew (uHat k) v, neg_zero] at heq
      have hu1_sq : formNorm A (u (k - 1) - uHat (k - 1)) ^ 2 = C₁⁻¹ ^ 2 * r (k - 1) ^ 2 := by
        have h := hC₁.2.2.2.2.2; rw [show k - 1 + 1 = k by omega] at h
        dsimp only [C₁, σ]
        simp only [r, show k - 1 + 1 = k by omega, h, mul_pow]
      have hq1 : formNorm A (uTilde k - u (k - 1)) ≤ ν⁻¹ * M * (C₁⁻¹ ^ 2 * r (k - 1) ^ 2) := by
        rw [← hu1_sq]; simpa [show k - 1 + 1 = k by omega] using
          formNorm_uTilde_sub_u_le_sq_of_aapnm hA hν hM hskew hbBound htraj (k := k - 1) (by omega)
      have hw_bd : formNorm A (aapnmResidualComb u uTilde α m (k - 1)) ≤
          θ * (ν⁻¹ * M * (C₁⁻¹ ^ 2 * r (k - 1) ^ 2)) := by
        have h := formNorm_aapnmResidualComb_eq_gain_mul (htraj := htraj) (k := k - 1)
        rw [show k - 1 + 1 = k by omega] at h
        rw [h]; exact mul_le_mul_of_nonneg_left hq1 hθ_nn
      have hut_bd : formNorm A (uTilde k) ≤ ν⁻¹ * F := by
        simpa [show k - 1 + 1 = k by omega] using
          formNorm_uTilde_le_of_aapnm hA hν hF hf hskew htraj (k - 1)
      have hb_utk : -bStar v (uTilde k) v ≤ ν * σ * formNorm A v ^ 2 := by
        have h1 := (neg_le_abs _).trans
          (mul_bStar_abs_le_general hbBound v (uTilde k) v hM le_rfl hut_bd)
        have hM_ut : M * formNorm A v * (ν⁻¹ * F) * formNorm A v = ν * σ * formNorm A v ^ 2 := by
          dsimp only [σ]; rw [oseenKappa_def]; field_simp [hν.ne']
        exact h1.trans_eq hM_ut
      have hb_wut : -(β k * bStar (aapnmResidualComb u uTilde α m (k - 1)) (uTilde k) v) ≤
          θ * β k * σ * M * C₁⁻¹ ^ 2 * r (k - 1) ^ 2 * formNorm A v := by
        have h1 := mul_le_mul_of_nonneg_left
          ((neg_le_abs _).trans (mul_bStar_abs_le_general hbBound _ _ v hM hw_bd hut_bd)) hβ0
        refine (show -(β k * bStar _ _ v) = β k * (-bStar _ _ v) by ring).symm ▸ h1.trans_eq ?_
        dsimp only [σ]; rw [oseenKappa_def]; field_simp [hν.ne']
      have hb_dw : (1 - β k) * bStar (u k - u (k - 1))
            (aapnmResidualComb u uTilde α m (k - 1)) v ≤
          (1 - β k) * ((1 / 2 : ℝ) * θ * ν⁻¹ * M ^ 2 *
            (formNorm A (u k - u (k - 1)) ^ 2 + C₁⁻¹ ^ 4 * r (k - 1) ^ 4)) * formNorm A v := by
        have h1 := mul_le_mul_of_nonneg_left
          ((le_abs_self _).trans (mul_bStar_abs_le_general hbBound
            (u k - u (k - 1)) (aapnmResidualComb u uTilde α m (k - 1)) v hM le_rfl hw_bd)) h1mβ
        have h2ab : formNorm A (u k - u (k - 1)) * (C₁⁻¹ ^ 2 * r (k - 1) ^ 2) ≤
            (1 / 2 : ℝ) * (formNorm A (u k - u (k - 1)) ^ 2 + C₁⁻¹ ^ 4 * r (k - 1) ^ 4) := by
          linarith [two_mul_le_add_sq (formNorm A (u k - u (k - 1))) (C₁⁻¹ ^ 2 * r (k - 1) ^ 2),
            show (C₁⁻¹ ^ 2 * r (k - 1) ^ 2) ^ 2 = C₁⁻¹ ^ 4 * r (k - 1) ^ 4 by ring]
        have h2 := mul_le_mul_of_nonneg_left h2ab (by positivity : 0 ≤ θ * ν⁻¹ * M ^ 2)
        have h2_step : (1 - β k) * (θ * ν⁻¹ * M ^ 2 *
              (formNorm A (u k - u (k - 1)) * (C₁⁻¹ ^ 2 * r (k - 1) ^ 2))) * formNorm A v ≤
            (1 - β k) * ((1 / 2 : ℝ) * θ * ν⁻¹ * M ^ 2 *
              (formNorm A (u k - u (k - 1)) ^ 2 + C₁⁻¹ ^ 4 * r (k - 1) ^ 4)) * formNorm A v :=
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left h2 h1mβ) (formNorm_nonneg A v)).trans_eq (by ring)
        exact (h1.trans_eq (by ring)).trans h2_step
      have hb_sum1 : ∑ j ∈ Finset.Icc 1 m,
          α k j * bStar (u k - u (k - 1 - j)) (uTilde k - uTilde (k - j)) v ≤
          (C_A * M * σ * Dext ^ 2) * formNorm A v := by
        have h1 : ∑ j ∈ Finset.Icc 1 m,
            α k j * bStar (u k - u (k - 1 - j)) (uTilde k - uTilde (k - j)) v ≤
            (∑ j ∈ Finset.Icc 1 m, |α k j|) * (M * Dext * (σ * Dext) * formNorm A v) := by
          rw [Finset.sum_mul]
          refine Finset.sum_le_sum fun j hj ↦ ?_
          refine (le_abs_self _).trans ?_
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left
            (mul_bStar_abs_le_general hbBound _ _ v hM (hu_diff_le j hj) (hut_diff_le j hj))
            (abs_nonneg _)
        have hD_nn : 0 ≤ Dext := Finset.sum_nonneg fun _ _ ↦ formNorm_nonneg A _
        exact h1.trans ((mul_le_mul_of_nonneg_right hCA_sum
          (mul_nonneg (mul_nonneg (mul_nonneg hM hD_nn) (mul_nonneg hσ_nn hD_nn))
            (formNorm_nonneg A v))).trans_eq (by ring))
      have hb_sum2 : (1 - β k) * (∑ j ∈ Finset.Icc 1 m,
          α k j * bStar (u (k - 1) - u (k - 1 - j)) (uTilde (k - j) - u (k - 1 - j)) v) ≤
          (1 - β k) * ((1 / 2 : ℝ) * C_A * ν⁻¹ * M ^ 2 * Dext ^ 2 +
            (1 / 2 : ℝ) * ν⁻¹ * M ^ 2 *
              ∑ j ∈ Finset.Icc 1 m, |α k j| *
                ((aapnEquivRatio A L σ u uHat uTilde (k - 1 - j))⁻¹ ^ 4 * r (k - 1 - j) ^ 4)) *
            formNorm A v := by
        have hD_nn : 0 ≤ Dext := Finset.sum_nonneg fun _ _ ↦ formNorm_nonneg A _
        have h1 : ∑ j ∈ Finset.Icc 1 m,
            α k j * bStar (u (k - 1) - u (k - 1 - j)) (uTilde (k - j) - u (k - 1 - j)) v ≤
            ∑ j ∈ Finset.Icc 1 m, |α k j| * (M * Dext * (ν⁻¹ * M *
              ((aapnEquivRatio A L σ u uHat uTilde (k - 1 - j))⁻¹ ^ 2 * r (k - 1 - j) ^ 2)) *
              formNorm A v) := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          refine (le_abs_self _).trans ?_
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left
            (mul_bStar_abs_le_general hbBound _ _ v hM (hu_prev_diff_le j hj) (hCj_spec j hj).2.2.2)
            (abs_nonneg _)
        have h2 : ∑ j ∈ Finset.Icc 1 m, |α k j| * (M * Dext * (ν⁻¹ * M *
              ((aapnEquivRatio A L σ u uHat uTilde (k - 1 - j))⁻¹ ^ 2 * r (k - 1 - j) ^ 2)) *
              formNorm A v) ≤
            ((1 / 2 : ℝ) * C_A * ν⁻¹ * M ^ 2 * Dext ^ 2 +
              (1 / 2 : ℝ) * ν⁻¹ * M ^ 2 *
                ∑ j ∈ Finset.Icc 1 m, |α k j| *
                  ((aapnEquivRatio A L σ u uHat uTilde (k - 1 - j))⁻¹ ^ 4 * r (k - 1 - j) ^ 4)) *
              formNorm A v := by
          have hterm : ∀ j ∈ Finset.Icc 1 m,
              |α k j| * (M * Dext * (ν⁻¹ * M *
                ((aapnEquivRatio A L σ u uHat uTilde (k - 1 - j))⁻¹ ^ 2 * r (k - 1 - j) ^ 2)) *
                formNorm A v) ≤
              (|α k j| * ((1 / 2 : ℝ) * ν⁻¹ * M ^ 2 * Dext ^ 2) +
                (1 / 2 : ℝ) * ν⁻¹ * M ^ 2 * (|α k j| *
                  ((aapnEquivRatio A L σ u uHat uTilde (k - 1 - j))⁻¹ ^ 4 * r (k - 1 - j) ^ 4))) *
                formNorm A v := by
            intro j _
            set Cj := aapnEquivRatio A L σ u uHat uTilde (k - 1 - j)
            have h2ab : Dext * (Cj⁻¹ ^ 2 * r (k - 1 - j) ^ 2) ≤
                (1 / 2 : ℝ) * (Dext ^ 2 + Cj⁻¹ ^ 4 * r (k - 1 - j) ^ 4) := by
              linarith [two_mul_le_add_sq Dext (Cj⁻¹ ^ 2 * r (k - 1 - j) ^ 2),
                show (Cj⁻¹ ^ 2 * r (k - 1 - j) ^ 2) ^ 2 = Cj⁻¹ ^ 4 * r (k - 1 - j) ^ 4 by ring]
            have hmul := mul_le_mul_of_nonneg_left h2ab
              (mul_nonneg (abs_nonneg (α k j)) (mul_nonneg (inv_nonneg.mpr hν.le) (sq_nonneg M)))
            have hmul_v := mul_le_mul_of_nonneg_right hmul (formNorm_nonneg A v)
            refine (le_of_eq ?_).trans (hmul_v.trans_eq ?_) <;> ring
          refine (Finset.sum_le_sum hterm).trans ?_
          rw [← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
          have hca : (∑ j ∈ Finset.Icc 1 m, |α k j|) * ((1 / 2 : ℝ) * ν⁻¹ * M ^ 2 * Dext ^ 2) ≤
              (1 / 2 : ℝ) * C_A * ν⁻¹ * M ^ 2 * Dext ^ 2 :=
            (mul_le_mul_of_nonneg_right hCA_sum (by positivity)).trans_eq (by ring)
          exact mul_le_mul_of_nonneg_right (by linarith) (formNorm_nonneg A v)
        exact (mul_le_mul_of_nonneg_left (h1.trans h2) h1mβ).trans_eq (by ring)
      have hb_sum3 : -(1 - β k) * aapnmLeadingWeight α m (k - 1) *
            bStar (u (k - 1) - uHat (k - 1)) (u (k - 1) - uHat (k - 1)) v -
          (1 - β k) * (∑ j ∈ Finset.Icc 1 m,
            α k j * bStar (u (k - 1 - j) - uHat (k - 1 - j)) (u (k - 1 - j) - uHat (k - 1 - j)) v) ≤
          (1 - β k) * C_A * M * (C₁⁻¹ ^ 2 * r (k - 1) ^ 2 +
            ∑ j ∈ Finset.Icc 1 m,
              (aapnEquivRatio A L σ u uHat uTilde (k - 1 - j))⁻¹ ^ 2 * r (k - 1 - j) ^ 2) *
            formNorm A v := by
        have ha0 : -(aapnmLeadingWeight α m (k - 1) *
            bStar (u (k - 1) - uHat (k - 1)) (u (k - 1) - uHat (k - 1)) v) ≤
            C_A * M * (C₁⁻¹ ^ 2 * r (k - 1) ^ 2) * formNorm A v := by
          refine (le_abs_self _).trans ?_
          rw [abs_neg, abs_mul]
          have h := mul_le_mul hc0_le (mul_bStar_abs_le_general hbBound
            (u (k - 1) - uHat (k - 1)) (u (k - 1) - uHat (k - 1)) v hM le_rfl le_rfl)
            (abs_nonneg _) hCA_nn
          refine h.trans_eq ?_
          have hu1_sq' : formNorm A (u (k - 1) - uHat (k - 1)) *
              formNorm A (u (k - 1) - uHat (k - 1)) = C₁⁻¹ ^ 2 * r (k - 1) ^ 2 := by
            rw [← sq]; exact hu1_sq
          calc C_A * (M * formNorm A (u (k - 1) - uHat (k - 1)) *
                formNorm A (u (k - 1) - uHat (k - 1)) * formNorm A v) =
              C_A * M * (formNorm A (u (k - 1) - uHat (k - 1)) *
                formNorm A (u (k - 1) - uHat (k - 1))) * formNorm A v := by ring
            _ = C_A * M * (C₁⁻¹ ^ 2 * r (k - 1) ^ 2) * formNorm A v := by rw [hu1_sq']
        have haj : -(∑ j ∈ Finset.Icc 1 m,
            α k j * bStar (u (k - 1 - j) - uHat (k - 1 - j)) (u (k - 1 - j) - uHat (k - 1 - j)) v) ≤
            C_A * M * (∑ j ∈ Finset.Icc 1 m,
              (aapnEquivRatio A L σ u uHat uTilde (k - 1 - j))⁻¹ ^ 2 * r (k - 1 - j) ^ 2) *
              formNorm A v := by
          rw [← Finset.sum_neg_distrib]
          have h1 : ∑ j ∈ Finset.Icc 1 m, -(α k j *
              bStar (u (k - 1 - j) - uHat (k - 1 - j)) (u (k - 1 - j) - uHat (k - 1 - j)) v) ≤
              ∑ j ∈ Finset.Icc 1 m, |α k j| * (M *
                ((aapnEquivRatio A L σ u uHat uTilde (k - 1 - j))⁻¹ ^ 2 * r (k - 1 - j) ^ 2) *
                formNorm A v) := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            refine (le_abs_self _).trans ?_
            rw [abs_neg, abs_mul]
            refine mul_le_mul_of_nonneg_left
              ((mul_bStar_abs_le_general hbBound _ _ v hM le_rfl le_rfl).trans_eq ?_)
              (abs_nonneg _)
            have hu_sq' := (hCj_spec j hj).2.2.1
            calc M * formNorm A (u (k - 1 - j) - uHat (k - 1 - j)) *
                  formNorm A (u (k - 1 - j) - uHat (k - 1 - j)) * formNorm A v =
                M * (formNorm A (u (k - 1 - j) - uHat (k - 1 - j)) ^ 2) * formNorm A v := by ring
              _ = M * ((aapnEquivRatio A L σ u uHat uTilde (k - 1 - j))⁻¹ ^ 2 *
                  r (k - 1 - j) ^ 2) * formNorm A v := by rw [hu_sq']
          have h2 : ∑ j ∈ Finset.Icc 1 m, |α k j| * (M *
                ((aapnEquivRatio A L σ u uHat uTilde (k - 1 - j))⁻¹ ^ 2 * r (k - 1 - j) ^ 2) *
                formNorm A v) ≤
              C_A * M * (∑ j ∈ Finset.Icc 1 m,
                (aapnEquivRatio A L σ u uHat uTilde (k - 1 - j))⁻¹ ^ 2 * r (k - 1 - j) ^ 2) *
                formNorm A v := by
            have hfac : ∑ j ∈ Finset.Icc 1 m, |α k j| * (M *
                  ((aapnEquivRatio A L σ u uHat uTilde (k - 1 - j))⁻¹ ^ 2 * r (k - 1 - j) ^ 2) *
                  formNorm A v) =
                (∑ j ∈ Finset.Icc 1 m, |α k j| *
                  ((aapnEquivRatio A L σ u uHat uTilde (k - 1 - j))⁻¹ ^ 2 * r (k - 1 - j) ^ 2)) *
                  M * formNorm A v := by
              rw [Finset.sum_mul, Finset.sum_mul]
              exact Finset.sum_congr rfl fun _ _ ↦ by ring
            rw [hfac]
            have hsum_bd : ∑ j ∈ Finset.Icc 1 m, |α k j| *
                ((aapnEquivRatio A L σ u uHat uTilde (k - 1 - j))⁻¹ ^ 2 * r (k - 1 - j) ^ 2) ≤
                C_A * ∑ j ∈ Finset.Icc 1 m,
                  (aapnEquivRatio A L σ u uHat uTilde (k - 1 - j))⁻¹ ^ 2 * r (k - 1 - j) ^ 2 := by
              rw [Finset.mul_sum]
              refine Finset.sum_le_sum fun j hj ↦ ?_
              have hαj : |α k j| ≤ C_A := by
                simpa [show k - 1 + 1 = k by omega] using
                  abs_weight_le_of_hasBoundedGeneralWeights hCA (k - 1) (by rwa [hmk])
              exact mul_le_mul_of_nonneg_right hαj (by positivity)
            exact (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hsum_bd hM) (formNorm_nonneg A v)).trans_eq (by ring)
          exact h1.trans h2
        calc -(1 - β k) * aapnmLeadingWeight α m (k - 1) *
              bStar (u (k - 1) - uHat (k - 1)) (u (k - 1) - uHat (k - 1)) v -
            (1 - β k) * (∑ j ∈ Finset.Icc 1 m, α k j *
              bStar (u (k - 1 - j) - uHat (k - 1 - j)) (u (k - 1 - j) - uHat (k - 1 - j)) v) =
            (1 - β k) * (-(aapnmLeadingWeight α m (k - 1) *
              bStar (u (k - 1) - uHat (k - 1)) (u (k - 1) - uHat (k - 1)) v) +
              -(∑ j ∈ Finset.Icc 1 m, α k j *
                bStar (u (k - 1 - j) - uHat (k - 1 - j))
                  (u (k - 1 - j) - uHat (k - 1 - j)) v)) := by
              ring
          _ ≤ (1 - β k) * (C_A * M * (C₁⁻¹ ^ 2 * r (k - 1) ^ 2) * formNorm A v +
              C_A * M * (∑ j ∈ Finset.Icc 1 m,
                (aapnEquivRatio A L σ u uHat uTilde (k - 1 - j))⁻¹ ^ 2 * r (k - 1 - j) ^ 2) *
                formNorm A v) := mul_le_mul_of_nonneg_left (add_le_add ha0 haj) h1mβ
          _ = (1 - β k) * C_A * M * (C₁⁻¹ ^ 2 * r (k - 1) ^ 2 +
              ∑ j ∈ Finset.Icc 1 m,
                (aapnEquivRatio A L σ u uHat uTilde (k - 1 - j))⁻¹ ^ 2 * r (k - 1 - j) ^ 2) *
              formNorm A v := by ring
      have hmul : (ν * (1 - σ) * formNorm A v) * formNorm A v ≤
          (θ * β k * σ * M * C₁⁻¹ ^ 2 * r (k - 1) ^ 2 +
            (1 - β k) * ((1 / 2 : ℝ) * θ * ν⁻¹ * M ^ 2 *
              (formNorm A (u k - u (k - 1)) ^ 2 + C₁⁻¹ ^ 4 * r (k - 1) ^ 4)) +
            (C_A * M * σ * Dext ^ 2) +
            (1 - β k) * ((1 / 2 : ℝ) * C_A * ν⁻¹ * M ^ 2 * Dext ^ 2 +
              (1 / 2 : ℝ) * ν⁻¹ * M ^ 2 *
                ∑ j ∈ Finset.Icc 1 m, |α k j| *
                  ((aapnEquivRatio A L σ u uHat uTilde (k - 1 - j))⁻¹ ^ 4 * r (k - 1 - j) ^ 4)) +
            (1 - β k) * C_A * M * (C₁⁻¹ ^ 2 * r (k - 1) ^ 2 +
              ∑ j ∈ Finset.Icc 1 m,
                (aapnEquivRatio A L σ u uHat uTilde (k - 1 - j))⁻¹ ^ 2 * r (k - 1 - j) ^ 2)) *
            formNorm A v := by
        linarith only [heq, hb_utk, hb_wut, hb_dw, hb_sum1, hb_sum2, hb_sum3]
      have hdiv : formNorm A v ≤
          (ν⁻¹ * M * C₁⁻¹ ^ 2 / (1 - σ)) * (β k * σ * θ + (1 - β k) * C_A) * r (k - 1) ^ 2 +
          (1 - β k) * (C_A * ν⁻¹ * M / (1 - σ)) *
            (∑ j ∈ Finset.Icc 1 m,
              (aapnEquivRatio A L σ u uHat uTilde (k - 1 - j))⁻¹ ^ 2 * r (k - 1 - j) ^ 2) +
          ((C_A * σ * ν⁻¹ * M + (1 - β k) * C_A * ν⁻¹ ^ 2 * M ^ 2) / (1 - σ)) * Dext ^ 2 +
          ((1 - β k) * θ * ν⁻¹ ^ 2 * M ^ 2 / (2 * (1 - σ))) * formNorm A (u k - u (k - 1)) ^ 2 +
          ((1 - β k) * θ * ν⁻¹ ^ 2 * M ^ 2 * C₁⁻¹ ^ 4 / (2 * (1 - σ))) * r (k - 1) ^ 4 +
          ((1 - β k) * ν⁻¹ ^ 2 * M ^ 2 / (2 * (1 - σ))) *
            (∑ j ∈ Finset.Icc 1 m, |α k j| *
              ((aapnEquivRatio A L σ u uHat uTilde (k - 1 - j))⁻¹ ^ 4 * r (k - 1 - j) ^ 4)) := by
        have hlin_comb : C_A * M * σ * Dext ^ 2 +
            (1 - β k) * ((1 / 2 : ℝ) * C_A * ν⁻¹ * M ^ 2 * Dext ^ 2) ≤
            (C_A * M * σ + (1 - β k) * C_A * ν⁻¹ * M ^ 2) * Dext ^ 2 := by
          have : 0 ≤ (1 - β k) * C_A * ν⁻¹ * M ^ 2 * Dext ^ 2 := by positivity
          linarith
        have hdiv' : formNorm A v ≤
            (θ * β k * σ * M * C₁⁻¹ ^ 2 * r (k - 1) ^ 2 +
              (1 - β k) * ((1 / 2 : ℝ) * θ * ν⁻¹ * M ^ 2 *
                (formNorm A (u k - u (k - 1)) ^ 2 + C₁⁻¹ ^ 4 * r (k - 1) ^ 4)) +
              (C_A * M * σ + (1 - β k) * C_A * ν⁻¹ * M ^ 2) * Dext ^ 2 +
              (1 - β k) * ((1 / 2 : ℝ) * ν⁻¹ * M ^ 2 *
                ∑ j ∈ Finset.Icc 1 m, |α k j| *
                  ((aapnEquivRatio A L σ u uHat uTilde (k - 1 - j))⁻¹ ^ 4 * r (k - 1 - j) ^ 4)) +
              (1 - β k) * C_A * M * (C₁⁻¹ ^ 2 * r (k - 1) ^ 2 +
                ∑ j ∈ Finset.Icc 1 m,
                  (aapnEquivRatio A L σ u uHat uTilde (k - 1 - j))⁻¹ ^ 2 * r (k - 1 - j) ^ 2)) /
            (ν * (1 - σ)) := by
          refine (le_div_iff₀' (mul_pos hν h1mσ)).mpr ?_
          linarith [le_of_mul_le_mul_right hmul hv_pos]
        refine hdiv'.trans_eq ?_
        field_simp [hν.ne', h1mσ.ne']; ring
      have hsum4_bd : ∑ j ∈ Finset.Icc 1 m, |α k j| *
          ((aapnEquivRatio A L σ u uHat uTilde (k - 1 - j))⁻¹ ^ 4 * r (k - 1 - j) ^ 4) ≤
          C_A * S ^ 2 * ∑ j ∈ Finset.Icc 1 m, r (k - 1 - j) ^ 4 := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hαj : |α k j| ≤ C_A := by
          simpa [show k - 1 + 1 = k by omega] using
            abs_weight_le_of_hasBoundedGeneralWeights hCA (k - 1) (by rwa [hmk])
        have hCj4 := (hCj_spec j hj).2.1
        calc |α k j| * ((aapnEquivRatio A L σ u uHat uTilde (k - 1 - j))⁻¹ ^ 4 *
              r (k - 1 - j) ^ 4) ≤
            C_A * (S ^ 2 * r (k - 1 - j) ^ 4) :=
              mul_le_mul hαj (mul_le_mul_of_nonneg_right hCj4 (by positivity))
                (by positivity) hCA_nn
          _ = C_A * S ^ 2 * r (k - 1 - j) ^ 4 := by ring
      have hT12_eq : T1 + T2 =
          (ν⁻¹ * M * C₁⁻¹ ^ 2 / (1 - σ)) * (β k * σ * θ + (1 - β k) * C_A) * r (k - 1) ^ 2 +
          (1 - β k) * (C_A * ν⁻¹ * M / (1 - σ)) *
            (∑ j ∈ Finset.Icc 1 m,
              (aapnEquivRatio A L σ u uHat uTilde (k - 1 - j))⁻¹ ^ 2 * r (k - 1 - j) ^ 2) := by
        dsimp only [T1, T2, r]; rw [show k - 1 + 1 = k by omega, hreindex]
      have hD_term : ((C_A * σ * ν⁻¹ * M + (1 - β k) * C_A * ν⁻¹ ^ 2 * M ^ 2) / (1 - σ)) *
            Dext ^ 2 ≤
          (((m : ℝ) + 1) * (C_A * σ * ν⁻¹ * M + (1 - β k) * C_A * ν⁻¹ ^ 2 * M ^ 2) /
            (1 - σ)) * Usum := by
        calc ((C_A * σ * ν⁻¹ * M + (1 - β k) * C_A * ν⁻¹ ^ 2 * M ^ 2) / (1 - σ)) * Dext ^ 2 ≤
            ((C_A * σ * ν⁻¹ * M + (1 - β k) * C_A * ν⁻¹ ^ 2 * M ^ 2) / (1 - σ)) *
              (((m : ℝ) + 1) * Usum) := mul_le_mul_of_nonneg_left hDext_sq (by positivity)
          _ = (((m : ℝ) + 1) * (C_A * σ * ν⁻¹ * M + (1 - β k) * C_A * ν⁻¹ ^ 2 * M ^ 2) /
              (1 - σ)) * Usum := by ring
      have hd0_term : ((1 - β k) * θ * ν⁻¹ ^ 2 * M ^ 2 / (2 * (1 - σ))) *
            formNorm A (u k - u (k - 1)) ^ 2 ≤
          ((1 - β k) * θ * ν⁻¹ ^ 2 * M ^ 2 / (2 * (1 - σ))) *
            aapnmStepDiffSqBound m A₀ B₀ D₀ d₀ r (k - 1) :=
        mul_le_mul_of_nonneg_left hd0_le (by positivity)
      have hr1_term : ((1 - β k) * θ * ν⁻¹ ^ 2 * M ^ 2 * C₁⁻¹ ^ 4 / (2 * (1 - σ))) *
            r (k - 1) ^ 4 ≤
          ((1 - β k) * θ * ν⁻¹ ^ 2 * M ^ 2 * S ^ 2 / (2 * (1 - σ))) * r (k - 1) ^ 4 := by
        gcongr
      have hrj_term : ((1 - β k) * ν⁻¹ ^ 2 * M ^ 2 / (2 * (1 - σ))) *
            (∑ j ∈ Finset.Icc 1 m, |α k j| *
              ((aapnEquivRatio A L σ u uHat uTilde (k - 1 - j))⁻¹ ^ 4 * r (k - 1 - j) ^ 4)) ≤
          ((1 - β k) * C_A * ν⁻¹ ^ 2 * M ^ 2 * S ^ 2 / (2 * (1 - σ))) *
            (∑ j ∈ Finset.Icc 1 m, r (k - 1 - j) ^ 4) := by
        calc ((1 - β k) * ν⁻¹ ^ 2 * M ^ 2 / (2 * (1 - σ))) *
              (∑ j ∈ Finset.Icc 1 m, |α k j| *
                ((aapnEquivRatio A L σ u uHat uTilde (k - 1 - j))⁻¹ ^ 4 * r (k - 1 - j) ^ 4)) ≤
            ((1 - β k) * ν⁻¹ ^ 2 * M ^ 2 / (2 * (1 - σ))) *
              (C_A * S ^ 2 * ∑ j ∈ Finset.Icc 1 m, r (k - 1 - j) ^ 4) :=
              mul_le_mul_of_nonneg_left hsum4_bd (by positivity)
          _ = ((1 - β k) * C_A * ν⁻¹ ^ 2 * M ^ 2 * S ^ 2 / (2 * (1 - σ))) *
              (∑ j ∈ Finset.Icc 1 m, r (k - 1 - j) ^ 4) := by ring
      have hsum4_terms :
          ((C_A * σ * ν⁻¹ * M + (1 - β k) * C_A * ν⁻¹ ^ 2 * M ^ 2) / (1 - σ)) * Dext ^ 2 +
            ((1 - β k) * θ * ν⁻¹ ^ 2 * M ^ 2 / (2 * (1 - σ))) * formNorm A (u k - u (k - 1)) ^ 2 +
            ((1 - β k) * θ * ν⁻¹ ^ 2 * M ^ 2 * C₁⁻¹ ^ 4 / (2 * (1 - σ))) * r (k - 1) ^ 4 +
            ((1 - β k) * ν⁻¹ ^ 2 * M ^ 2 / (2 * (1 - σ))) *
              (∑ j ∈ Finset.Icc 1 m, |α k j| *
                ((aapnEquivRatio A L σ u uHat uTilde (k - 1 - j))⁻¹ ^ 4 * r (k - 1 - j) ^ 4)) ≤
          h_rem :=
        add_le_add (add_le_add (add_le_add hD_term hd0_term) hr1_term) hrj_term
      rw [← hT12_eq] at hdiv
      exact sub_le_iff_le_add'.mpr ((hdiv.trans_eq (by ring)).trans
        (add_le_add_right hsum4_terms (T1 + T2))))

/-- Theorem 3.17 (`thm:aapnm`, `\eqref{eqn:convm}`): quadratic convergence of general-depth
AAPicard–Newton for every $k \ge m + 2$ under `\eqref{eqn:aam}`, Assumption `ass:ukbd`, and
$\sigma C_A \max\{1, L\}, \sigma < 1$. -/
theorem aapnm_quadratic_convergence (hA : IsInnerProductForm A) {M F C_A L : ℝ}
    (hν : 0 < ν) (hM : 0 ≤ M) (hF : 0 ≤ F) (hf : ∀ v : Vh, |f v| ≤ F * formNorm A v)
    (hskew : ∀ w v : Vh, bStar w v v = 0)
    (hbBound : ∀ x y z : Vh, |bStar x y z| ≤ M * formNorm A x * formNorm A y * formNorm A z)
    (htraj : IsAAPicardNewtonTrajectory A bStar ν f u uTilde uHat α β m)
    (hCA : HasBoundedGeneralWeights α m C_A) (hL : HasBoundedIterates A ν F u L)
    (hσ : oseenKappa M ν F < 1) (hσCL : oseenKappa M ν F * C_A * max 1 L < 1)
    {k : ℕ} (hk : m + 2 ≤ k) :
    formNorm A (uTilde (k + 1) - uHat k) ≤
      aapnmQuadraticRHS A m M ν F C_A L u uTilde uHat α β k := by
  have htraj_step := (isAAPicardNewtonTrajectory_iff _ _ _ _ _ _ _ _ _ _).mp htraj
  dsimp only [aapnmQuadraticRHS]; set σ := oseenKappa M ν F
  set θ := aapnmGain A u uTilde α m (k - 1)
  set C := aapnEquivRatio A L σ u uHat uTilde k
  set C₁ := aapnEquivRatio A L σ u uHat uTilde (k - 1)
  set S := 2 + 4 * σ ^ 2 * L ^ 2; set denom := 1 - σ * C_A * max 1 L
  set A₀ := (2 * ((m : ℝ) + 2) * ν⁻¹ * M * σ ^ 2 * C_A ^ 2) / denom
  set B₀ := ((S + 2 * ((m : ℝ) + 2)) * ν⁻¹ * M) / denom
  set D₀ := (2 * ((m : ℝ) + 2) * ν⁻¹ ^ 3 * M ^ 3 * S ^ 2) / denom
  set d₀ : ℕ → ℝ := fun j ↦ formNorm A (u (j + 1) - u j)
  set r : ℕ → ℝ := fun j ↦ formNorm A (uTilde (j + 1) - uHat j)
  set v := u k - uHat k
  have hCk := aapnEquivRatio_spec_of_aapnm hA hν hM hF hf hskew hbBound htraj hCA hL hσCL
    (k := k) (by omega)
  have hC₁ := aapnEquivRatio_spec_of_aapnm hA hν hM hF hf hskew hbBound htraj hCA hL hσCL
    (k := k - 1) (by omega)
  have hs := (isAAPicardNewtonStep_iff _ _ _ _ _ _ _ _ _ _ _).mp (htraj_step (k - 1))
  rw [show k - 1 + 1 = k by omega] at hs
  have hβ0 : 0 ≤ β k := hs.2.1.le; have h1mβ : 0 ≤ 1 - β k := sub_nonneg.mpr hs.2.2.1
  have hθ_nn : 0 ≤ θ := (aapnmGain_mem_Icc (htraj := htraj) (k := k - 1)).1
  have hCA_nn : 0 ≤ C_A := ((hasBoundedGeneralWeights_iff _ _ _).mp hCA).1.le
  have h1mσ : 0 < 1 - σ := sub_pos.mpr hσ; have hσ_nn : 0 ≤ σ := oseenKappa_nonneg hM hF
  have hS_nn : 0 ≤ S := by positivity
  have hC₁_sq : C₁⁻¹ ^ 2 ≤ S := by
    have h := pow_le_pow_left₀ (inv_nonneg.mpr hC₁.1.le) hC₁.2.2.2.1 2
    rwa [Real.sq_sqrt hS_nn] at h
  set Usum := ∑ i ∈ Finset.range (m + 1), aapnmStepDiffSqBound m A₀ B₀ D₀ d₀ r (k - 1 - i)
  have hUsum_nn : 0 ≤ Usum := Finset.sum_nonneg fun _ _ ↦ aapnmStepDiffSqBound_nonneg _ _ _ _ _ _ _
  have hU0_nn : 0 ≤ aapnmStepDiffSqBound m A₀ B₀ D₀ d₀ r (k - 1) :=
    aapnmStepDiffSqBound_nonneg _ _ _ _ _ _ _
  set T1 := (ν⁻¹ * M * C₁⁻¹ ^ 2 / (1 - σ)) * (β k * σ * θ + (1 - β k) * C_A) *
    formNorm A (uTilde k - uHat (k - 1)) ^ 2
  set T2 := (1 - β k) * (C_A * ν⁻¹ * M / (1 - σ)) *
    (∑ j ∈ Finset.Icc (k - m) (k - 1),
      (aapnEquivRatio A L σ u uHat uTilde (j - 1))⁻¹ ^ 2 *
        formNorm A (uTilde j - uHat (j - 1)) ^ 2)
  set q1 := (ν⁻¹ * M * S / (1 - σ)) * (β k * σ * θ + (1 - β k) * C_A) * r (k - 1) ^ 2
  set qsum := (1 - β k) * (C_A * ν⁻¹ * M * S / (1 - σ)) *
    (∑ j ∈ Finset.Icc (k - m) (k - 1), r (j - 1) ^ 2)
  set h_rem := (((m : ℝ) + 1) * (C_A * σ * ν⁻¹ * M + (1 - β k) * C_A * ν⁻¹ ^ 2 * M ^ 2) /
      (1 - σ)) * Usum +
    ((1 - β k) * θ * ν⁻¹ ^ 2 * M ^ 2 / (2 * (1 - σ))) *
      aapnmStepDiffSqBound m A₀ B₀ D₀ d₀ r (k - 1) +
    ((1 - β k) * θ * ν⁻¹ ^ 2 * M ^ 2 * S ^ 2 / (2 * (1 - σ))) * r (k - 1) ^ 4 +
    ((1 - β k) * C_A * ν⁻¹ ^ 2 * M ^ 2 * S ^ 2 / (2 * (1 - σ))) *
      (∑ j ∈ Finset.Icc 1 m, r (k - 1 - j) ^ 4)
  have hT1 : T1 ≤ q1 := by
    dsimp only [T1, q1, r]; rw [show k - 1 + 1 = k by omega]; gcongr
  have hT2 : T2 ≤ qsum := by
    dsimp only [T2, qsum]
    have hsum_le : ∑ j ∈ Finset.Icc (k - m) (k - 1),
        (aapnEquivRatio A L σ u uHat uTilde (j - 1))⁻¹ ^ 2 *
          formNorm A (uTilde j - uHat (j - 1)) ^ 2 ≤
        S * ∑ j ∈ Finset.Icc (k - m) (k - 1), r (j - 1) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun n hn ↦ ?_
      have hn_mem := Finset.mem_Icc.mp hn
      have hspec := aapnEquivRatio_spec_of_aapnm hA hν hM hF hf hskew hbBound htraj hCA hL hσCL
        (k := n - 1) (by omega)
      have hsq : (aapnEquivRatio A L σ u uHat uTilde (n - 1))⁻¹ ^ 2 ≤ S := by
        have h := pow_le_pow_left₀ (inv_nonneg.mpr hspec.1.le) hspec.2.2.2.1 2
        rwa [Real.sq_sqrt hS_nn] at h
      simp only [r, show n - 1 + 1 = n by omega]
      exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
    exact (mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans_eq (by ring)
  have hH : formNorm A v - (T1 + T2) ≤ h_rem :=
    aapnm_v_sub_T12_le hA hν hM hF hf hskew hbBound htraj hCA hL hσ hσCL hk
  have hT1_nn : 0 ≤ T1 :=
    mul_nonneg (mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg (inv_nonneg.mpr hν.le) hM)
      (sq_nonneg _)) h1mσ.le) (add_nonneg (mul_nonneg (mul_nonneg hβ0 hσ_nn) hθ_nn)
        (mul_nonneg h1mβ hCA_nn))) (sq_nonneg _)
  have hT2_nn : 0 ≤ T2 := by
    have hsum_nn : 0 ≤ ∑ j ∈ Finset.Icc (k - m) (k - 1),
        (aapnEquivRatio A L σ u uHat uTilde (j - 1))⁻¹ ^ 2 *
          formNorm A (uTilde j - uHat (j - 1)) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)
    exact mul_nonneg (mul_nonneg h1mβ (div_nonneg (mul_nonneg (mul_nonneg hCA_nn
      (inv_nonneg.mpr hν.le)) hM) h1mσ.le)) hsum_nn
  have hq1_nn : 0 ≤ q1 :=
    mul_nonneg (mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg (inv_nonneg.mpr hν.le) hM)
      hS_nn) h1mσ.le) (add_nonneg (mul_nonneg (mul_nonneg hβ0 hσ_nn) hθ_nn)
        (mul_nonneg h1mβ hCA_nn))) (sq_nonneg _)
  have hqsum_nn : 0 ≤ qsum := by
    have hsum_nn : 0 ≤ ∑ j ∈ Finset.Icc (k - m) (k - 1), r (j - 1) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    exact mul_nonneg (mul_nonneg h1mβ (div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hCA_nn
      (inv_nonneg.mpr hν.le)) hM) hS_nn) h1mσ.le)) hsum_nn
  have hrem_nn : 0 ≤ h_rem := by
    have hr4_nn : 0 ≤ ∑ j ∈ Finset.Icc 1 m, r (k - 1 - j) ^ 4 :=
      Finset.sum_nonneg fun _ _ ↦ pow_nonneg (formNorm_nonneg A _) 4
    have hm1 : 0 ≤ (m : ℝ) + 1 := add_nonneg (Nat.cast_nonneg m) zero_le_one
    have h2σ : 0 ≤ 2 * (1 - σ) := mul_nonneg zero_le_two h1mσ.le
    refine add_nonneg (add_nonneg (add_nonneg ?_ ?_) ?_) ?_
    · exact mul_nonneg (div_nonneg (mul_nonneg hm1 (add_nonneg
        (mul_nonneg (mul_nonneg (mul_nonneg hCA_nn hσ_nn) (inv_nonneg.mpr hν.le)) hM)
        (mul_nonneg (mul_nonneg (mul_nonneg h1mβ hCA_nn)
          (pow_nonneg (inv_nonneg.mpr hν.le) 2)) (sq_nonneg M)))) h1mσ.le) hUsum_nn
    · exact mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg h1mβ hθ_nn)
        (pow_nonneg (inv_nonneg.mpr hν.le) 2)) (sq_nonneg M)) h2σ) hU0_nn
    · exact mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg h1mβ hθ_nn)
        (pow_nonneg (inv_nonneg.mpr hν.le) 2)) (sq_nonneg M)) (sq_nonneg S)) h2σ)
        (pow_nonneg (formNorm_nonneg A _) 4)
    · exact mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg h1mβ hCA_nn)
        (pow_nonneg (inv_nonneg.mpr hν.le) 2)) (sq_nonneg M)) (sq_nonneg S)) h2σ) hr4_nn
  have h_bd : formNorm A (u k - uHat k) ≤ q1 + qsum + h_rem :=
    (sub_le_iff_le_add'.mp hH).trans (add_le_add_left (add_le_add hT1 hT2) h_rem)
  have hC_1 : C ≤ 1 + ν⁻¹ * M * (q1 + qsum + h_rem) :=
    (aapnEquivRatio_le_one_add_of_aapnm hA hν hM hskew hbBound htraj (k := k) (by omega)).trans
      (add_le_add_right (mul_le_mul_of_nonneg_left h_bd
        (mul_nonneg (inv_nonneg.mpr hν.le) hM)) 1)
  have hC_T2 : C * T2 ≤ T2 + ν⁻¹ * M * (q1 + qsum + h_rem) * qsum := by
    have h1 := mul_le_mul_of_nonneg_right hC_1 hT2_nn
    have h2 : ν⁻¹ * M * (q1 + qsum + h_rem) * T2 ≤ ν⁻¹ * M * (q1 + qsum + h_rem) * qsum :=
      mul_le_mul_of_nonneg_left hT2 (mul_nonneg (mul_nonneg (inv_nonneg.mpr hν.le) hM)
        (add_nonneg (add_nonneg hq1_nn hqsum_nn) hrem_nn))
    exact h1.trans ((by ring :
      (1 + ν⁻¹ * M * (q1 + qsum + h_rem)) * T2 = T2 + ν⁻¹ * M * (q1 + qsum + h_rem) * T2).le.trans
        (add_le_add_right h2 T2))
  have hC_high : C * (formNorm A v - (T1 + T2)) ≤
      (Real.sqrt (1 - max 1 L * C_A * σ))⁻¹ * h_rem := by
    by_cases hneg : formNorm A v - (T1 + T2) ≤ 0
    · exact (mul_nonpos_of_nonneg_of_nonpos hCk.1.le hneg).trans
        (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) hrem_nn)
    · exact mul_le_mul hCk.2.2.1 hH (le_of_not_ge hneg) (inv_nonneg.mpr (Real.sqrt_nonneg _))
  have hCk_eq : formNorm A (uTilde (k + 1) - uHat k) =
      C * T1 + C * T2 + C * (formNorm A v - (T1 + T2)) :=
    hCk.2.2.2.2.1.trans (by ring)
  rw [hCk_eq]
  have hCT1 : C * T1 = (ν⁻¹ * M * C₁⁻¹ ^ 2 * C / (1 - σ)) * (β k * σ * θ + (1 - β k) * C_A) *
      formNorm A (uTilde k - uHat (k - 1)) ^ 2 := by
    change C * ((ν⁻¹ * M * C₁⁻¹ ^ 2 / (1 - σ)) * (β k * σ * θ + (1 - β k) * C_A) *
      formNorm A (uTilde k - uHat (k - 1)) ^ 2) = _
    ring
  rw [hCT1]
  have hrem_eq : aapnmHigherOrderRemainder m M ν F C_A L (β k) θ d₀ r k =
      (Real.sqrt (1 - max 1 L * C_A * σ))⁻¹ * h_rem + ν⁻¹ * M * (q1 + qsum + h_rem) * qsum := by
    rfl
  have htot := add_le_add
    (add_le_add_right hC_T2 ((ν⁻¹ * M * C₁⁻¹ ^ 2 * C / (1 - σ)) *
      (β k * σ * θ + (1 - β k) * C_A) * formNorm A (uTilde k - uHat (k - 1)) ^ 2)) hC_high
  rw [hrem_eq]; exact htot.trans_eq (by ring)

/-- Remark 3.18 (`\eqref{eqn:convmbeta}`): specialization of Theorem `thm:aapnm` to
$\beta_k = 1$. -/
theorem aapnm_quadratic_convergence_beta_one (hA : IsInnerProductForm A) {M F C_A L : ℝ}
    (hν : 0 < ν) (hM : 0 ≤ M) (hF : 0 ≤ F) (hf : ∀ v : Vh, |f v| ≤ F * formNorm A v)
    (hskew : ∀ w v : Vh, bStar w v v = 0)
    (hbBound : ∀ x y z : Vh, |bStar x y z| ≤ M * formNorm A x * formNorm A y * formNorm A z)
    (htraj : IsAAPicardNewtonTrajectory A bStar ν f u uTilde uHat α β m)
    (hCA : HasBoundedGeneralWeights α m C_A) (hL : HasBoundedIterates A ν F u L)
    (hσ : oseenKappa M ν F < 1) (hσCL : oseenKappa M ν F * C_A * max 1 L < 1)
    {k : ℕ} (hk : m + 2 ≤ k) (hβ : β k = 1) :
    let σ := oseenKappa M ν F; let θ := aapnmGain A u uTilde α m (k - 1)
    let C := aapnEquivRatio A L σ u uHat uTilde k
    let C₁ := aapnEquivRatio A L σ u uHat uTilde (k - 1)
    formNorm A (uTilde (k + 1) - uHat k) ≤
      (ν⁻¹ * M * C₁⁻¹ ^ 2 * C / (1 - σ)) * σ * θ *
        formNorm A (uTilde k - uHat (k - 1)) ^ 2 +
      aapnmHigherOrderRemainder m M ν F C_A L 1 θ
        (fun j ↦ formNorm A (u (j + 1) - u j))
        (fun j ↦ formNorm A (uTilde (j + 1) - uHat j)) k := by
  have h := aapnm_quadratic_convergence hA hν hM hF hf hskew hbBound htraj hCA hL hσ hσCL hk
  rw [aapnmQuadraticRHS_def, hβ] at h
  refine h.trans_eq ?_; ring

end GeneralProofCore

section ConcreteGeneralConvergence

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

private lemma abs_apply_le_dualFormNorm_solenoidal_gen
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

/-- Concrete Theorem `thm:aapnm` on `solenoidalH10Submodule Ω`. -/
theorem solenoidal_aapnm_convergence (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hd1 : 1 ≤ d) (hd3 : d ≤ 3) {ν M C_A L : ℝ} (hν : 0 < ν) (hM : 0 ≤ M)
    (hbBound : ∀ x y z : solenoidalH10Submodule Ω,
      |galerkinTemamForm hb hd1 hd3 (solenoidalH10Submodule Ω) x y z| ≤
        M * formNorm (galerkinGradForm (solenoidalH10Submodule Ω)) x *
          formNorm (galerkinGradForm (solenoidalH10Submodule Ω)) y *
          formNorm (galerkinGradForm (solenoidalH10Submodule Ω)) z)
    (f : StrongDual ℝ (solenoidalH10Submodule Ω))
    {u uTilde uHat : ℕ → solenoidalH10Submodule Ω} {α : ℕ → ℕ → ℝ} {β : ℕ → ℝ} {m : ℕ}
    (htraj : IsAAPicardNewtonTrajectory (galerkinGradForm (solenoidalH10Submodule Ω))
      (galerkinTemamForm hb hd1 hd3 (solenoidalH10Submodule Ω)) ν f.toLinearMap u uTilde uHat α β m)
    (hCA : HasBoundedGeneralWeights α m C_A)
    (hL : HasBoundedIterates (galerkinGradForm (solenoidalH10Submodule Ω)) ν
      (dualFormNorm (galerkinGradForm (solenoidalH10Submodule Ω)) f.toLinearMap) u L)
    (hσ : oseenKappa M ν
      (dualFormNorm (galerkinGradForm (solenoidalH10Submodule Ω)) f.toLinearMap) < 1)
    (hσCL : oseenKappa M ν
      (dualFormNorm (galerkinGradForm (solenoidalH10Submodule Ω)) f.toLinearMap) * C_A *
        max 1 L < 1) {k : ℕ} (hk : m + 2 ≤ k) :
    formNorm (galerkinGradForm (solenoidalH10Submodule Ω)) (uTilde (k + 1) - uHat k) ≤
      aapnmQuadraticRHS (galerkinGradForm (solenoidalH10Submodule Ω)) m M ν
        (dualFormNorm (galerkinGradForm (solenoidalH10Submodule Ω)) f.toLinearMap)
        C_A L u uTilde uHat α β k :=
  aapnm_quadratic_convergence (isInnerProductForm_galerkinGradForm hb _) hν hM
    (dualFormNorm_nonneg _ _) (abs_apply_le_dualFormNorm_solenoidal_gen hb f)
    (galerkinTemamForm_self_eq_zero hb hd1 hd3 _) hbBound htraj hCA hL hσ hσCL hk

/-- Concrete Theorem `thm:aapnm` on Galerkin subspaces `Vh ≤ SobolevH10Vec Ω`. -/
theorem galerkin_aapnm_convergence (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hd1 : 1 ≤ d) (hd3 : d ≤ 3) (Vh : Submodule ℝ (SobolevH10Vec Ω)) [FiniteDimensional ℝ Vh]
    {ν M C_A L : ℝ} (hν : 0 < ν) (hM : 0 ≤ M)
    (hbBound : ∀ x y z : Vh, |galerkinTemamForm hb hd1 hd3 Vh x y z| ≤
      M * formNorm (galerkinGradForm Vh) x * formNorm (galerkinGradForm Vh) y *
        formNorm (galerkinGradForm Vh) z)
    (f : Vh →ₗ[ℝ] ℝ) {u uTilde uHat : ℕ → Vh} {α : ℕ → ℕ → ℝ} {β : ℕ → ℝ} {m : ℕ}
    (htraj : IsAAPicardNewtonTrajectory (galerkinGradForm Vh)
      (galerkinTemamForm hb hd1 hd3 Vh) ν f u uTilde uHat α β m)
    (hCA : HasBoundedGeneralWeights α m C_A)
    (hL : HasBoundedIterates (galerkinGradForm Vh) ν (dualFormNorm (galerkinGradForm Vh) f) u L)
    (hσ : oseenKappa M ν (dualFormNorm (galerkinGradForm Vh) f) < 1)
    (hσCL : oseenKappa M ν (dualFormNorm (galerkinGradForm Vh) f) * C_A * max 1 L < 1)
    {k : ℕ} (hk : m + 2 ≤ k) :
    formNorm (galerkinGradForm Vh) (uTilde (k + 1) - uHat k) ≤
      aapnmQuadraticRHS (galerkinGradForm Vh) m M ν (dualFormNorm (galerkinGradForm Vh) f)
        C_A L u uTilde uHat α β k :=
  aapnm_quadratic_convergence (isInnerProductForm_galerkinGradForm hb Vh) hν hM
    (dualFormNorm_nonneg _ _) (abs_apply_le_dualFormNorm_mul_of_finiteDimensional
      (isInnerProductForm_galerkinGradForm hb Vh) f)
    (galerkinTemamForm_self_eq_zero hb hd1 hd3 Vh) hbBound htraj hCA hL hσ hσCL hk

end ConcreteGeneralConvergence

end GeneralConvergence

/-! ### Section 3.2: Depth-Two AAPicard–Newton (`m = 2`: `alg:aapn2`, `lemma20m2`, `thm:aapn21`) -/

end Papers.arxiv_2501_08855
