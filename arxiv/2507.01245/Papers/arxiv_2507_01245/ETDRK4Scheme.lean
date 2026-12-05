module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wisdom Kwame Attipoe, Andreas Kleefeld,
   Emmanuel Asante-Asamani, "A fourth-order exponential time differencing scheme with real and
   distinct poles rational approximation for solving non-linear reaction-diffusion systems",
   arXiv:2507.01245 (v1), https://arxiv.org/abs/2507.01245v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.ExponentialIntegrator.AugmentedMatrix
public import PaperLib.NumericalAnalysis.TimeIntegration.ExponentialIntegrator.PhiSeries
public import Papers.arxiv_2507_01245.RDPRational
public import Papers.arxiv_2507_01245.RDPMatrixCauchy

import Mathlib.Tactic.Module

/-!
# ETDRK4 and ETDRK4RDP Operators and Weights (`arXiv:2507.01245`)

Formalization of Section 3.1 and the partial-fraction operator decompositions and weight
identities from Section 3.3 of Attipoe, Kleefeld, and Asante-Asamani, *A fourth-order exponential
time differencing scheme with real and distinct poles rational approximation for solving
non-linear reaction-diffusion systems*
(`ETDRK4RDP_Scheme_Paper.tex`, `arXiv:2507.01245v1`).

## Main declarations

- **Section 3.1**: `coxMatthewsPtilde`, `coxMatthewsP1`–`coxMatthewsP3`,
  `coxMatthewsP1_eq_etdrk4Alpha`, `two_smul_coxMatthewsP2_eq_etdrk4Beta`,
  `coxMatthewsP3_eq_etdrk4Gamma`, `coxMatthewsPtilde_eq_inv`,
  `coxMatthewsP1_eq_inv`–`coxMatthewsP3_eq_inv`, `coxMatthewsStageA`–`coxMatthewsStep`,
  `coxMatthewsStageA_eq_inv`–`coxMatthewsStep_eq_inv`.
- **Section 3.3 coefficients & partial-fraction operators**: `RDPParams.mu1`–`RDPParams.mu4`,
  `RDPParams.qCoeff`, `RDPParams.p1Coeff1`–`RDPParams.p1Coeff3`, `RDPParams.rCoeff`,
  `RDPParams.l1`–`RDPParams.l3`, `RDPParams.gCoeff`, `RDPParams.m1`–`RDPParams.m4`,
  `RDPParams.hCoeff`, `rdpPtildePF`, `rdpP1PF`–`rdpP3PF`, `rdpPtilde_eq_pf`,
  `eq2_44421_sign_erratum_counterexample`, `rdpP1_eq_pf`–`rdpP3_eq_pf`,
  `rdpP1_eq_pf_of_order_four`–`rdpP3_eq_pf_of_order_four`.
- **Weight sums and singularity-free operator identities**: `sum_weight_eq_one`,
  `sum_neg_qCoeff_eq`, `sum_rCoeff_eq`, `sum_gCoeff_eq`, `sum_hCoeff_eq`,
  `mul_rdpPtildePF_eq`, `mul_rdpP1_add_four_P2_add_P3_eq`, `rdpP1_add_four_P2_add_P3_eq_inv`.

## Source correspondence

- `ETDRK4RDP_Scheme_Paper.tex` (`arXiv:2507.01245v1`):
  - Section 3.1, Eqs. `\eqref{eqn2.21}`–`\eqref{eqn2.22}`, `(197)`–`(200)`:
    `coxMatthewsPtilde`–`coxMatthewsStep_eq_inv`.
  - Section 3.3, Eqs. `\eqref{eqn2.44421}`, `\eqref{eqn2.45}`–`\eqref{eqn2.47}`, lines 283–386:
    `RDPParams.mu1`–`RDPParams.hCoeff`, `rdpPtildePF`–`rdpP3PF`, `rdpPtilde_eq_pf`,
    `rdpP1_eq_pf`–`rdpP3_eq_pf`.

## Formalization Notes

- Eq. `\eqref{eqn2.21}` (line 173) prints `F(b_n, t_n + h/2)` instead of `t_n + k/2`; Eq.
  `\eqref{eqn2.22}` uses `t_n + k/2`, followed in `coxMatthewsStep_eq_inv`.
- Eq. `\eqref{eqn2.44421}` (line 279) prints `+q_i` instead of `-q_i` on $\tilde{P}(kA)$, while
  lines 305, 322, 338, 411, 413, 415 restore the minus sign via $w_i U_n - q_i F(\cdot)$.
  `rdpPtilde_eq_pf` proves the corrected identity and `eq2_44421_sign_erratum_counterexample`
  witnesses the sign discrepancy.
-/

@[expose] public section

namespace Papers.arxiv_2507_01245

open Polynomial
open scoped Matrix

/-! ### Section 3.1: Exact Cox–Matthews / Kassam–Trefethen ETDRK4 Scheme -/

section CoxMatthews

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Singularity-free Cox–Matthews half-step weight
$\tilde{P}(kA) = \frac{k}{2} \varphi_1\!\left(-\frac{k}{2} A\right)$. -/
noncomputable def coxMatthewsPtilde (k : ℝ) (A : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  (k / 2) • NumericalAnalysis.phiSeries 1 (-(k / 2) • A)
lemma coxMatthewsPtilde_def (k : ℝ) (A : Matrix ι ι ℝ) :
    coxMatthewsPtilde k A = (k / 2) • NumericalAnalysis.phiSeries 1 (-(k / 2) • A) := rfl

/-- Singularity-free Cox–Matthews weight
$P_1(kA) = k(\varphi_1(-kA) - 3\varphi_2(-kA) + 4\varphi_3(-kA))$. -/
noncomputable def coxMatthewsP1 (k : ℝ) (A : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  k • NumericalAnalysis.etdrk4Alpha (-(k • A))
lemma coxMatthewsP1_def (k : ℝ) (A : Matrix ι ι ℝ) :
    coxMatthewsP1 k A = k • (NumericalAnalysis.phiSeries 1 (-(k • A)) -
      (3 : ℝ) • NumericalAnalysis.phiSeries 2 (-(k • A)) +
      (4 : ℝ) • NumericalAnalysis.phiSeries 3 (-(k • A))) := by
  rw [coxMatthewsP1, NumericalAnalysis.etdrk4Alpha_apply]

/-- Canonical bridge identifying `coxMatthewsP1` with `NumericalAnalysis.etdrk4Alpha`. -/
theorem coxMatthewsP1_eq_etdrk4Alpha (k : ℝ) (A : Matrix ι ι ℝ) :
    coxMatthewsP1 k A = k • NumericalAnalysis.etdrk4Alpha (-(k • A)) := rfl

/-- Singularity-free Cox–Matthews weight $P_2(kA) = k(\varphi_2(-kA) - 2\varphi_3(-kA))$. -/
noncomputable def coxMatthewsP2 (k : ℝ) (A : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  (k / 2) • NumericalAnalysis.etdrk4Beta (-(k • A))
lemma coxMatthewsP2_def (k : ℝ) (A : Matrix ι ι ℝ) :
    coxMatthewsP2 k A =
      k • (NumericalAnalysis.phiSeries 2 (-(k • A)) -
        (2 : ℝ) • NumericalAnalysis.phiSeries 3 (-(k • A))) := by
  rw [coxMatthewsP2, NumericalAnalysis.etdrk4Beta_apply]
  module

/-- Canonical bridge identifying `2 • coxMatthewsP2` with `NumericalAnalysis.etdrk4Beta`. -/
theorem two_smul_coxMatthewsP2_eq_etdrk4Beta (k : ℝ) (A : Matrix ι ι ℝ) :
    (2 : ℝ) • coxMatthewsP2 k A = k • NumericalAnalysis.etdrk4Beta (-(k • A)) := by
  rw [coxMatthewsP2, smul_smul, mul_div_cancel₀ _ two_ne_zero]

/-- Singularity-free Cox–Matthews weight $P_3(kA) = k(-\varphi_2(-kA) + 4\varphi_3(-kA))$. -/
noncomputable def coxMatthewsP3 (k : ℝ) (A : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  k • NumericalAnalysis.etdrk4Gamma (-(k • A))
lemma coxMatthewsP3_def (k : ℝ) (A : Matrix ι ι ℝ) :
    coxMatthewsP3 k A = k • (-NumericalAnalysis.phiSeries 2 (-(k • A)) +
      (4 : ℝ) • NumericalAnalysis.phiSeries 3 (-(k • A))) := by
  rw [coxMatthewsP3, NumericalAnalysis.etdrk4Gamma_apply]

/-- Canonical bridge identifying `coxMatthewsP3` with `NumericalAnalysis.etdrk4Gamma`. -/
theorem coxMatthewsP3_eq_etdrk4Gamma (k : ℝ) (A : Matrix ι ι ℝ) :
    coxMatthewsP3 k A = k • NumericalAnalysis.etdrk4Gamma (-(k • A)) := rfl

private lemma matrix_pow_mul_phiSeries_one (M : Matrix ι ι ℝ) :
    M * NumericalAnalysis.phiSeries 1 M = NormedSpace.exp M - 1 := by
  have h := NumericalAnalysis.matrix_mul_phiSeries_succ 0 M
  rwa [NumericalAnalysis.matrix_phiSeries_zero, Nat.factorial_zero, Nat.cast_one, inv_one,
    one_smul] at h

private lemma matrix_sq_mul_phiSeries_two (M : Matrix ι ι ℝ) :
    M ^ 2 * NumericalAnalysis.phiSeries 2 M = NormedSpace.exp M - 1 - M := by
  have h2 := NumericalAnalysis.matrix_mul_phiSeries_succ 1 M
  rw [Nat.factorial_one, Nat.cast_one, inv_one, one_smul] at h2
  calc M ^ 2 * NumericalAnalysis.phiSeries 2 M
      = M * (M * NumericalAnalysis.phiSeries 2 M) := by rw [sq, mul_assoc]
    _ = M * (NumericalAnalysis.phiSeries 1 M - 1) := by rw [h2]
    _ = M * NumericalAnalysis.phiSeries 1 M - M := by rw [mul_sub, mul_one]
    _ = NormedSpace.exp M - 1 - M := by rw [matrix_pow_mul_phiSeries_one]

private lemma matrix_cube_mul_phiSeries_three (M : Matrix ι ι ℝ) :
    M ^ 3 * NumericalAnalysis.phiSeries 3 M = NormedSpace.exp M - 1 - M - (1 / 2 : ℝ) • M ^ 2 := by
  have h3 := NumericalAnalysis.matrix_mul_phiSeries_succ 2 M
  have hhalf : (((Nat.factorial 2 : ℚ)⁻¹)) • (1 : Matrix ι ι ℝ) = (1 / 2 : ℝ) • 1 := by
    ext i j; simp [Rat.smul_def]
  rw [hhalf] at h3
  calc M ^ 3 * NumericalAnalysis.phiSeries 3 M
      = M ^ 2 * (M * NumericalAnalysis.phiSeries 3 M) := by rw [pow_succ, mul_assoc]
    _ = M ^ 2 * (NumericalAnalysis.phiSeries 2 M - (1 / 2 : ℝ) • 1) := by rw [h3]
    _ = M ^ 2 * NumericalAnalysis.phiSeries 2 M - (1 / 2 : ℝ) • M ^ 2 := by
        rw [mul_sub, mul_smul_comm, mul_one]
    _ = NormedSpace.exp M - 1 - M - (1 / 2 : ℝ) • M ^ 2 := by rw [matrix_sq_mul_phiSeries_two]

private lemma matrix_eq_inv_cube_mul_of_mul {k : ℝ} (hk : k ≠ 0) {A X Y : Matrix ι ι ℝ}
    (hA : IsUnit A) (h : (-(k • A)) ^ 3 * X = Y) :
    k • X = (1 / k ^ 2) • ((-A) ^ 3)⁻¹ * Y := by
  have hA3 : IsUnit ((-A) ^ 3).det := (Matrix.isUnit_iff_isUnit_det _).mp (hA.neg.pow 3)
  have hk2 : k ^ 2 ≠ 0 := pow_ne_zero 2 hk
  have hcube : (-(k • A)) ^ 3 = (k ^ 3) • (-A) ^ 3 := by
    rw [show -(k • A) = k • (-A) by rw [smul_neg], smul_pow]
  have h1 : (k ^ 2) • ((-A) ^ 3 * (k • X)) = Y := by
    rw [mul_smul_comm, smul_smul, show k ^ 2 * k = k ^ 3 by ring, ← smul_mul_assoc, ← hcube, h]
  have h2 : (-A) ^ 3 * (k • X) = (1 / k ^ 2) • Y := by
    calc (-A) ^ 3 * (k • X) = ((1 / k ^ 2) * k ^ 2) • ((-A) ^ 3 * (k • X)) := by
          rw [one_div, inv_mul_cancel₀ hk2, one_smul]
      _ = (1 / k ^ 2) • ((k ^ 2) • ((-A) ^ 3 * (k • X))) := mul_smul _ _ _
      _ = (1 / k ^ 2) • Y := by rw [h1]
  have h3 := congrArg (fun Z : Matrix ι ι ℝ ↦ ((-A) ^ 3)⁻¹ * Z) h2
  rwa [Matrix.nonsing_inv_mul_cancel_left _ _ hA3, mul_smul_comm, ← smul_mul_assoc] at h3

private lemma coxMatthews_phi_expanded (k : ℝ) (A : Matrix ι ι ℝ) :
    (-(k • A)) ^ 3 * NumericalAnalysis.phiSeries 1 (-(k • A)) =
        k ^ 2 • (NormedSpace.exp (-(k • A)) * A ^ 2) - k ^ 2 • A ^ 2 ∧
      (-(k • A)) ^ 3 * NumericalAnalysis.phiSeries 2 (-(k • A)) =
        -k • (NormedSpace.exp (-(k • A)) * A) + k • A - k ^ 2 • A ^ 2 ∧
      (-(k • A)) ^ 3 * NumericalAnalysis.phiSeries 3 (-(k • A)) =
        NormedSpace.exp (-(k • A)) - 1 + k • A - (1 / 2 * k ^ 2) • A ^ 2 := by
  have hcA : Commute A (NormedSpace.exp (-(k • A))) := by
    rw [← NumericalAnalysis.matrix_phiSeries_zero]
    exact (NumericalAnalysis.matrix_commute_phiSeries 0
      (((Commute.refl A).smul_left k).neg_left)).symm
  have hsq : (-(k • A)) ^ 2 = k ^ 2 • A ^ 2 := by rw [neg_sq, smul_pow]
  refine ⟨?_, ?_, ?_⟩
  · calc (-(k • A)) ^ 3 * NumericalAnalysis.phiSeries 1 (-(k • A))
        = (-(k • A)) ^ 2 * ((-(k • A)) * NumericalAnalysis.phiSeries 1 (-(k • A))) := by
            rw [pow_succ, mul_assoc]
      _ = (k ^ 2 • A ^ 2) * (NormedSpace.exp (-(k • A)) - 1) := by
            rw [hsq, matrix_pow_mul_phiSeries_one]
      _ = k ^ 2 • (NormedSpace.exp (-(k • A)) * A ^ 2) - k ^ 2 • A ^ 2 := by
            rw [mul_sub, mul_one, smul_mul_assoc, (hcA.pow_left 2).eq]
  · calc (-(k • A)) ^ 3 * NumericalAnalysis.phiSeries 2 (-(k • A))
        = (-(k • A)) * ((-(k • A)) ^ 2 * NumericalAnalysis.phiSeries 2 (-(k • A))) := by
            rw [pow_succ', mul_assoc]
      _ = (-(k • A)) * (NormedSpace.exp (-(k • A)) - 1 - (-(k • A))) := by
            rw [matrix_sq_mul_phiSeries_two]
      _ = -k • (NormedSpace.exp (-(k • A)) * A) + k • A - k ^ 2 • A ^ 2 := by
            rw [mul_sub, mul_sub, mul_one, neg_mul_neg, ← sq (k • A), smul_pow, neg_mul,
              smul_mul_assoc, hcA.eq]; module
  · calc (-(k • A)) ^ 3 * NumericalAnalysis.phiSeries 3 (-(k • A))
        = NormedSpace.exp (-(k • A)) - 1 - (-(k • A)) - (1 / 2 : ℝ) • (-(k • A)) ^ 2 :=
            matrix_cube_mul_phiSeries_three (-(k • A))
      _ = NormedSpace.exp (-(k • A)) - 1 + k • A - (1 / 2 * k ^ 2) • A ^ 2 := by rw [hsq]; module

/-- Equivalence of `coxMatthewsPtilde` with Eq. (200) for invertible `A` and
nonzero step size `k`. -/
theorem coxMatthewsPtilde_eq_inv {k : ℝ} {A : Matrix ι ι ℝ} (hA : IsUnit A) (hk : k ≠ 0) :
    coxMatthewsPtilde k A = -A⁻¹ * (NormedSpace.exp (-(k / 2) • A) - 1) := by
  rw [coxMatthewsPtilde_def]
  have hAdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  have h1 := matrix_pow_mul_phiSeries_one (-(k / 2) • A)
  have h2 : (-A) * ((k / 2) • NumericalAnalysis.phiSeries 1 (-(k / 2) • A)) =
      NormedSpace.exp (-(k / 2) • A) - 1 := by
    have hk2 : (k / 2)⁻¹ * (k / 2) = 1 := inv_mul_cancel₀ (div_ne_zero hk two_ne_zero)
    calc (-A) * ((k / 2) • NumericalAnalysis.phiSeries 1 (-(k / 2) • A))
        = ((k / 2)⁻¹ * (k / 2)) • ((-(k / 2) • A) *
            NumericalAnalysis.phiSeries 1 (-(k / 2) • A)) := by
            rw [hk2, one_smul, mul_smul_comm, ← smul_mul_assoc, smul_neg, neg_smul]
      _ = NormedSpace.exp (-(k / 2) • A) - 1 := by rw [hk2, one_smul, h1]
  have h3 := congrArg (fun Z : Matrix ι ι ℝ ↦ (-A⁻¹) * Z) h2
  have hcancel : (-A⁻¹) * (-A) * ((k / 2) • NumericalAnalysis.phiSeries 1 (-(k / 2) • A)) =
      (k / 2) • NumericalAnalysis.phiSeries 1 (-(k / 2) • A) := by
    rw [neg_mul_neg, Matrix.nonsing_inv_mul A hAdet, one_mul]
  rwa [← mul_assoc, hcancel] at h3

/-- Equivalence of `coxMatthewsP1` with Eq. (197) for invertible `A` and nonzero step size `k`. -/
theorem coxMatthewsP1_eq_inv {k : ℝ} {A : Matrix ι ι ℝ} (hA : IsUnit A) (hk : k ≠ 0) :
    coxMatthewsP1 k A = (1 / k ^ 2) • ((-A) ^ 3)⁻¹ *
      ((-4 : ℝ) • 1 + k • A +
        NormedSpace.exp (-(k • A)) * ((4 : ℝ) • 1 + (3 * k) • A + k ^ 2 • A ^ 2)) := by
  rw [coxMatthewsP1_def]; refine matrix_eq_inv_cube_mul_of_mul hk hA ?_
  obtain ⟨h1, h2, h3⟩ := coxMatthews_phi_expanded k A
  rw [mul_add, mul_sub, mul_smul_comm, mul_smul_comm, h1, h2, h3]
  simp only [mul_add, mul_smul_comm, mul_one]; module

/-- Equivalence of `coxMatthewsP2` with Eq. (198) for invertible `A` and nonzero step size `k`. -/
theorem coxMatthewsP2_eq_inv {k : ℝ} {A : Matrix ι ι ℝ} (hA : IsUnit A) (hk : k ≠ 0) :
    coxMatthewsP2 k A = (1 / k ^ 2) • ((-A) ^ 3)⁻¹ *
      ((2 : ℝ) • 1 - k • A - NormedSpace.exp (-(k • A)) * ((2 : ℝ) • 1 + k • A)) := by
  rw [coxMatthewsP2_def]; refine matrix_eq_inv_cube_mul_of_mul hk hA ?_
  obtain ⟨_, h2, h3⟩ := coxMatthews_phi_expanded k A
  rw [mul_sub, mul_smul_comm, h2, h3]; simp only [mul_add, mul_smul_comm, mul_one]; module

/-- Equivalence of `coxMatthewsP3` with Eq. (199) for invertible `A` and nonzero step size `k`. -/
theorem coxMatthewsP3_eq_inv {k : ℝ} {A : Matrix ι ι ℝ} (hA : IsUnit A) (hk : k ≠ 0) :
    coxMatthewsP3 k A = (1 / k ^ 2) • ((-A) ^ 3)⁻¹ *
      ((-4 : ℝ) • 1 + (3 * k) • A - k ^ 2 • A ^ 2 +
        NormedSpace.exp (-(k • A)) * ((4 : ℝ) • 1 + k • A)) := by
  rw [coxMatthewsP3_def]; refine matrix_eq_inv_cube_mul_of_mul hk hA ?_
  obtain ⟨_, h2, h3⟩ := coxMatthews_phi_expanded k A
  rw [mul_add, mul_neg, mul_smul_comm, h2, h3]; simp only [mul_add, mul_smul_comm, mul_one]; module

/-- Exact Cox–Matthews first stage $a_n = \exp(-kA/2) U_n + \tilde{P}(kA) F(U_n, t_n)$. -/
noncomputable def coxMatthewsStageA (A : Matrix ι ι ℝ) (F : (ι → ℝ) → ℝ → (ι → ℝ))
    (k t : ℝ) (U : ι → ℝ) : ι → ℝ :=
  NumericalAnalysis.etdrk4StageA (-A) (fun s u ↦ F u s) t k U
lemma coxMatthewsStageA_def (A : Matrix ι ι ℝ) (F : (ι → ℝ) → ℝ → (ι → ℝ))
    (k t : ℝ) (U : ι → ℝ) : coxMatthewsStageA A F k t U =
      NormedSpace.exp (-(k / 2) • A) *ᵥ U + coxMatthewsPtilde k A *ᵥ F U t := by
  rw [coxMatthewsStageA, NumericalAnalysis.etdrk4StageA_apply, coxMatthewsPtilde_def,
    Matrix.smul_mulVec, smul_neg, ← neg_smul]

/-- Exact Cox–Matthews second stage $b_n = \exp(-kA/2) U_n + \tilde{P}(kA) F(a_n, t_n + k/2)$. -/
noncomputable def coxMatthewsStageB (A : Matrix ι ι ℝ) (F : (ι → ℝ) → ℝ → (ι → ℝ))
    (k t : ℝ) (U : ι → ℝ) : ι → ℝ :=
  NumericalAnalysis.etdrk4StageB (-A) (fun s u ↦ F u s) t k U
lemma coxMatthewsStageB_def (A : Matrix ι ι ℝ) (F : (ι → ℝ) → ℝ → (ι → ℝ))
    (k t : ℝ) (U : ι → ℝ) : coxMatthewsStageB A F k t U = NormedSpace.exp (-(k / 2) • A) *ᵥ U +
      coxMatthewsPtilde k A *ᵥ F (coxMatthewsStageA A F k t U) (t + k / 2) := by
  rw [coxMatthewsStageB, NumericalAnalysis.etdrk4StageB_apply, coxMatthewsStageA,
    coxMatthewsPtilde_def, Matrix.smul_mulVec, smul_neg, ← neg_smul]

/-- Exact Cox–Matthews third stage
$c_n = \exp(-kA/2) a_n + \tilde{P}(kA) [2 F(b_n, t_n + k/2) - F(U_n, t_n)]$. -/
noncomputable def coxMatthewsStageC (A : Matrix ι ι ℝ) (F : (ι → ℝ) → ℝ → (ι → ℝ))
    (k t : ℝ) (U : ι → ℝ) : ι → ℝ :=
  NumericalAnalysis.etdrk4StageC (-A) (fun s u ↦ F u s) t k U
lemma coxMatthewsStageC_def (A : Matrix ι ι ℝ) (F : (ι → ℝ) → ℝ → (ι → ℝ))
    (k t : ℝ) (U : ι → ℝ) : coxMatthewsStageC A F k t U =
      NormedSpace.exp (-(k / 2) • A) *ᵥ coxMatthewsStageA A F k t U + coxMatthewsPtilde k A *ᵥ
        ((2 : ℝ) • F (coxMatthewsStageB A F k t U) (t + k / 2) - F U t) := by
  rw [coxMatthewsStageC, NumericalAnalysis.etdrk4StageC_apply, coxMatthewsStageA,
    coxMatthewsStageB, coxMatthewsPtilde_def, Matrix.smul_mulVec, smul_neg, ← neg_smul]

/-- Exact Cox–Matthews / Kassam–Trefethen ETDRK4 single-step update (Eq. (2.22)). -/
noncomputable def coxMatthewsStep (A : Matrix ι ι ℝ) (F : (ι → ℝ) → ℝ → (ι → ℝ))
    (k t : ℝ) (U : ι → ℝ) : ι → ℝ :=
  NumericalAnalysis.etdrk4Update (-A) (fun s u ↦ F u s) t k U
lemma coxMatthewsStep_def (A : Matrix ι ι ℝ) (F : (ι → ℝ) → ℝ → (ι → ℝ))
    (k t : ℝ) (U : ι → ℝ) : coxMatthewsStep A F k t U =
      NormedSpace.exp (-(k • A)) *ᵥ U + coxMatthewsP1 k A *ᵥ F U t +
        ((2 : ℝ) • coxMatthewsP2 k A) *ᵥ (F (coxMatthewsStageA A F k t U) (t + k / 2) +
          F (coxMatthewsStageB A F k t U) (t + k / 2)) +
        coxMatthewsP3 k A *ᵥ F (coxMatthewsStageC A F k t U) (t + k) := by
  rw [coxMatthewsStep, NumericalAnalysis.etdrk4Update_apply, coxMatthewsStageA,
    coxMatthewsStageB, coxMatthewsStageC, coxMatthewsP1_eq_etdrk4Alpha,
    two_smul_coxMatthewsP2_eq_etdrk4Beta, coxMatthewsP3_eq_etdrk4Gamma, smul_neg, smul_add,
    smul_add, ← Matrix.smul_mulVec, ← Matrix.smul_mulVec, ← Matrix.smul_mulVec]
  module

/-- Canonical bridge identifying `coxMatthewsStep` with `NumericalAnalysis.etdrk4Update`. -/
theorem coxMatthewsStep_eq_etdrk4Update (A : Matrix ι ι ℝ) (F : (ι → ℝ) → ℝ → (ι → ℝ))
    (k t : ℝ) (U : ι → ℝ) :
    coxMatthewsStep A F k t U = NumericalAnalysis.etdrk4Update (-A) (fun s u ↦ F u s) t k U :=
  rfl

/-- Inverse-matrix representation of `coxMatthewsStageA` for invertible `A` and `k ≠ 0`. -/
theorem coxMatthewsStageA_eq_inv {A : Matrix ι ι ℝ} (hA : IsUnit A) {k : ℝ} (hk : k ≠ 0)
    (F : (ι → ℝ) → ℝ → (ι → ℝ)) (t : ℝ) (U : ι → ℝ) :
    coxMatthewsStageA A F k t U = NormedSpace.exp (-(k / 2) • A) *ᵥ U -
      (A⁻¹ * (NormedSpace.exp (-(k / 2) • A) - 1)) *ᵥ F U t := by
  rw [coxMatthewsStageA_def, coxMatthewsPtilde_eq_inv hA hk, neg_mul, Matrix.neg_mulVec,
    ← sub_eq_add_neg]

/-- Inverse-matrix representation of `coxMatthewsStageB` for invertible `A` and `k ≠ 0`. -/
theorem coxMatthewsStageB_eq_inv {A : Matrix ι ι ℝ} (hA : IsUnit A) {k : ℝ} (hk : k ≠ 0)
    (F : (ι → ℝ) → ℝ → (ι → ℝ)) (t : ℝ) (U : ι → ℝ) :
    coxMatthewsStageB A F k t U = NormedSpace.exp (-(k / 2) • A) *ᵥ U -
      (A⁻¹ * (NormedSpace.exp (-(k / 2) • A) - 1)) *ᵥ
        F (coxMatthewsStageA A F k t U) (t + k / 2) := by
  rw [coxMatthewsStageB_def, coxMatthewsPtilde_eq_inv hA hk, neg_mul, Matrix.neg_mulVec,
    ← sub_eq_add_neg]

/-- Inverse-matrix representation of `coxMatthewsStageC` for invertible `A` and `k ≠ 0`. -/
theorem coxMatthewsStageC_eq_inv {A : Matrix ι ι ℝ} (hA : IsUnit A) {k : ℝ} (hk : k ≠ 0)
    (F : (ι → ℝ) → ℝ → (ι → ℝ)) (t : ℝ) (U : ι → ℝ) :
    coxMatthewsStageC A F k t U =
      NormedSpace.exp (-(k / 2) • A) *ᵥ coxMatthewsStageA A F k t U -
        (A⁻¹ * (NormedSpace.exp (-(k / 2) • A) - 1)) *ᵥ
          ((2 : ℝ) • F (coxMatthewsStageB A F k t U) (t + k / 2) - F U t) := by
  rw [coxMatthewsStageC_def, coxMatthewsPtilde_eq_inv hA hk, neg_mul, Matrix.neg_mulVec,
    ← sub_eq_add_neg]

/-- Equivalence of `coxMatthewsStep` (Eq. (2.22)) with Eq. (2.21) (corrected `t + k / 2` in
`F(b_n, t_n + k / 2)`) for invertible `A` and `k ≠ 0`. -/
theorem coxMatthewsStep_eq_inv {A : Matrix ι ι ℝ} (hA : IsUnit A) {k : ℝ} (hk : k ≠ 0)
    (F : (ι → ℝ) → ℝ → (ι → ℝ)) (t : ℝ) (U : ι → ℝ) :
    let a := coxMatthewsStageA A F k t U; let b := coxMatthewsStageB A F k t U
    let c := coxMatthewsStageC A F k t U
    coxMatthewsStep A F k t U =
      NormedSpace.exp (-(k • A)) *ᵥ U + ((1 / k ^ 2) • ((-A) ^ 3)⁻¹ *
        ((-4 : ℝ) • 1 + k • A + NormedSpace.exp (-(k • A)) *
          ((4 : ℝ) • 1 + (3 * k) • A + k ^ 2 • A ^ 2))) *ᵥ F U t +
      ((2 / k ^ 2) • ((-A) ^ 3)⁻¹ *
        ((2 : ℝ) • 1 - k • A - NormedSpace.exp (-(k • A)) * ((2 : ℝ) • 1 + k • A))) *ᵥ
        (F a (t + k / 2) + F b (t + k / 2)) +
      ((1 / k ^ 2) • ((-A) ^ 3)⁻¹ * ((-4 : ℝ) • 1 + (3 * k) • A - k ^ 2 • A ^ 2 +
        NormedSpace.exp (-(k • A)) * ((4 : ℝ) • 1 + k • A))) *ᵥ F c (t + k) := by
  dsimp only
  rw [coxMatthewsStep_def, coxMatthewsP1_eq_inv hA hk, coxMatthewsP2_eq_inv hA hk,
    coxMatthewsP3_eq_inv hA hk]
  rw [show (2 : ℝ) • ((1 / k ^ 2) • ((-A) ^ 3)⁻¹ *
        ((2 : ℝ) • 1 - k • A - NormedSpace.exp (-(k • A)) * ((2 : ℝ) • 1 + k • A))) =
      (2 / k ^ 2) • ((-A) ^ 3)⁻¹ *
        ((2 : ℝ) • 1 - k • A - NormedSpace.exp (-(k • A)) * ((2 : ℝ) • 1 + k • A)) by
    rw [← smul_mul_assoc, smul_smul, mul_one_div]]

end CoxMatthews

/-! ### Section 3.3: ETDRK4RDP Scalar Parameters and Partial-Fraction Operator Weights -/

/-- Auxiliary parameter $\mu_1 = \frac{1}{2}(a_1 - \alpha)$ (Section 3.3, line 287). -/
noncomputable def RDPParams.mu1 (p : RDPParams) : ℝ := (1 / 2) * (p.a1 - p.alpha)
lemma RDPParams.mu1_def (p : RDPParams) : p.mu1 = (1 / 2) * (p.a1 - p.alpha) := rfl

/-- Auxiliary parameter $\mu_2 = \frac{1}{4}(a_2 - \beta)$ (Section 3.3, line 287). -/
noncomputable def RDPParams.mu2 (p : RDPParams) : ℝ := (1 / 4) * (p.a2 - p.beta)
lemma RDPParams.mu2_def (p : RDPParams) : p.mu2 = (1 / 4) * (p.a2 - p.beta) := rfl

/-- Auxiliary parameter $\mu_3 = \frac{1}{8}(a_3 - \gamma)$ (Section 3.3, line 288). -/
noncomputable def RDPParams.mu3 (p : RDPParams) : ℝ := (1 / 8) * (p.a3 - p.gamma)
lemma RDPParams.mu3_def (p : RDPParams) : p.mu3 = (1 / 8) * (p.a3 - p.gamma) := rfl

/-- Auxiliary parameter $\mu_4 = -\frac{1}{16} \rho$ (Section 3.3, line 288). -/
noncomputable def RDPParams.mu4 (p : RDPParams) : ℝ := -(1 / 16) * p.rho
lemma RDPParams.mu4_def (p : RDPParams) : p.mu4 = -(1 / 16) * p.rho := rfl

/-- Half-step partial-fraction coefficient $q_i(k)$ (Section 3.3, line 283). -/
noncomputable def RDPParams.qCoeff (p : RDPParams) (k : ℝ) (i : Fin 4) : ℝ :=
  k * (p.mu1 - 2 * (p.mu2 / p.b i) + 4 * (p.mu3 / p.b i ^ 2) - 8 * (p.mu4 / p.b i ^ 3)) /
    ∏ j ∈ Finset.univ.erase i, (1 - p.b j / p.b i)
lemma RDPParams.qCoeff_def (p : RDPParams) (k : ℝ) (i : Fin 4) : p.qCoeff k i =
    k * (p.mu1 - 2 * (p.mu2 / p.b i) + 4 * (p.mu3 / p.b i ^ 2) - 8 * (p.mu4 / p.b i ^ 3)) /
      ∏ j ∈ Finset.univ.erase i, (1 - p.b j / p.b i) := rfl

/-- First numerator coefficient $w_1 = 4\gamma - \beta - a_1 - 3a_2 - 4a_3$ of $P_1(kA)$
(Section 3.3, line 365; named `p1Coeff1` to avoid clashing with `RDPParams.weight`). -/
def RDPParams.p1Coeff1 (p : RDPParams) : ℝ := 4 * p.gamma - p.beta - p.a1 - 3 * p.a2 - 4 * p.a3
lemma RDPParams.p1Coeff1_def (p : RDPParams) :
    p.p1Coeff1 = 4 * p.gamma - p.beta - p.a1 - 3 * p.a2 - 4 * p.a3 := rfl

/-- Second numerator coefficient $w_2 = 4\rho - \gamma - a_2 - 3a_3$ of $P_1(kA)$ (line 365). -/
def RDPParams.p1Coeff2 (p : RDPParams) : ℝ := 4 * p.rho - p.gamma - p.a2 - 3 * p.a3
lemma RDPParams.p1Coeff2_def (p : RDPParams) :
    p.p1Coeff2 = 4 * p.rho - p.gamma - p.a2 - 3 * p.a3 := rfl

/-- Third numerator coefficient $w_3 = -\rho - a_3$ of $P_1(kA)$ (line 365). -/
def RDPParams.p1Coeff3 (p : RDPParams) : ℝ := -p.rho - p.a3
lemma RDPParams.p1Coeff3_def (p : RDPParams) : p.p1Coeff3 = -p.rho - p.a3 := rfl

/-- Full-step partial-fraction coefficient $r_i(k)$ of $P_1(kA)$ (Section 3.3, line 363). -/
noncomputable def RDPParams.rCoeff (p : RDPParams) (k : ℝ) (i : Fin 4) : ℝ :=
  (p.p1Coeff1 - p.p1Coeff2 / p.b i + p.p1Coeff3 / p.b i ^ 2) * k /
    ∏ j ∈ Finset.univ.erase i, (1 - p.b j / p.b i)
lemma RDPParams.rCoeff_def (p : RDPParams) (k : ℝ) (i : Fin 4) : p.rCoeff k i =
    (p.p1Coeff1 - p.p1Coeff2 / p.b i + p.p1Coeff3 / p.b i ^ 2) * k /
      ∏ j ∈ Finset.univ.erase i, (1 - p.b j / p.b i) := rfl

/-- First numerator coefficient $l_1 = -(2\gamma - \beta - (2a_3 + a_2))$ of $P_2(kA)$
(Section 3.3, line 375). -/
def RDPParams.l1 (p : RDPParams) : ℝ := -(2 * p.gamma - p.beta - (2 * p.a3 + p.a2))
lemma RDPParams.l1_def (p : RDPParams) :
    p.l1 = -(2 * p.gamma - p.beta - (2 * p.a3 + p.a2)) := rfl

/-- Second numerator coefficient $l_2 = -(2\rho - \gamma - a_3)$ of $P_2(kA)$ (line 375). -/
def RDPParams.l2 (p : RDPParams) : ℝ := -(2 * p.rho - p.gamma - p.a3)
lemma RDPParams.l2_def (p : RDPParams) : p.l2 = -(2 * p.rho - p.gamma - p.a3) := rfl

/-- Third numerator coefficient $l_3 = \rho$ of $P_2(kA)$ (line 375). -/
def RDPParams.l3 (p : RDPParams) : ℝ := p.rho
lemma RDPParams.l3_def (p : RDPParams) : p.l3 = p.rho := rfl

/-- Full-step partial-fraction coefficient $g_i(k)$ of $P_2(kA)$ (Section 3.3, line 372). -/
noncomputable def RDPParams.gCoeff (p : RDPParams) (k : ℝ) (i : Fin 4) : ℝ :=
  (p.l1 - p.l2 / p.b i + p.l3 / p.b i ^ 2) * k /
    ∏ j ∈ Finset.univ.erase i, (1 - p.b j / p.b i)
lemma RDPParams.gCoeff_def (p : RDPParams) (k : ℝ) (i : Fin 4) : p.gCoeff k i =
    (p.l1 - p.l2 / p.b i + p.l3 / p.b i ^ 2) * k /
      ∏ j ∈ Finset.univ.erase i, (1 - p.b j / p.b i) := rfl

/-- First numerator coefficient $m_1 = -(-4\gamma + 3\beta - \alpha + (a_2 + 4a_3))$ of $P_3(kA)$
(Section 3.3, line 385). -/
def RDPParams.m1 (p : RDPParams) : ℝ := -(-4 * p.gamma + 3 * p.beta - p.alpha + (p.a2 + 4 * p.a3))
lemma RDPParams.m1_def (p : RDPParams) :
    p.m1 = -(-4 * p.gamma + 3 * p.beta - p.alpha + (p.a2 + 4 * p.a3)) := rfl

/-- Second numerator coefficient $m_2 = -(-4\rho + 3\gamma - \beta + a_3)$ of $P_3(kA)$
(line 385). -/
def RDPParams.m2 (p : RDPParams) : ℝ := -(-4 * p.rho + 3 * p.gamma - p.beta + p.a3)
lemma RDPParams.m2_def (p : RDPParams) :
    p.m2 = -(-4 * p.rho + 3 * p.gamma - p.beta + p.a3) := rfl

/-- Third numerator coefficient $m_3 = -(3\rho - \gamma)$ of $P_3(kA)$ (line 385). -/
def RDPParams.m3 (p : RDPParams) : ℝ := -(3 * p.rho - p.gamma)
lemma RDPParams.m3_def (p : RDPParams) : p.m3 = -(3 * p.rho - p.gamma) := rfl

/-- Fourth numerator coefficient $m_4 = \rho$ of $P_3(kA)$ (line 385). -/
def RDPParams.m4 (p : RDPParams) : ℝ := p.rho
lemma RDPParams.m4_def (p : RDPParams) : p.m4 = p.rho := rfl

/-- Full-step partial-fraction coefficient $h_i(k)$ of $P_3(kA)$ (Section 3.3, line 382). -/
noncomputable def RDPParams.hCoeff (p : RDPParams) (k : ℝ) (i : Fin 4) : ℝ :=
  (p.m1 - p.m2 / p.b i + p.m3 / p.b i ^ 2 - p.m4 / p.b i ^ 3) * k /
    ∏ j ∈ Finset.univ.erase i, (1 - p.b j / p.b i)
lemma RDPParams.hCoeff_def (p : RDPParams) (k : ℝ) (i : Fin 4) : p.hCoeff k i =
    (p.m1 - p.m2 / p.b i + p.m3 / p.b i ^ 2 - p.m4 / p.b i ^ 3) * k /
      ∏ j ∈ Finset.univ.erase i, (1 - p.b j / p.b i) := rfl

private lemma neg_qCoeff_eq_pfWeight (p : RDPParams) (k : ℝ) {i : Fin 4} (hbi : p.b i ≠ 0) :
    -p.qCoeff k i =
      pfWeight (fun j ↦ p.b j / 2) (-k * p.mu1) (-k * p.mu2) (-k * p.mu3) (-k * p.mu4) i := by
  rw [RDPParams.qCoeff_def, pfWeight_def]
  have hprod : (∏ j ∈ Finset.univ.erase i, (1 - (p.b j / 2) / (p.b i / 2))) =
      ∏ j ∈ Finset.univ.erase i, (1 - p.b j / p.b i) :=
    Finset.prod_congr rfl fun j _ ↦ by field_simp [hbi]
  rw [hprod, ← neg_div]; congr 1; field_simp [hbi]; ring

private lemma rCoeff_eq_pfWeight (p : RDPParams) (k : ℝ) (i : Fin 4) :
    p.rCoeff k i = pfWeight p.b (k * p.p1Coeff1) (k * p.p1Coeff2) (k * p.p1Coeff3) 0 i := by
  rw [RDPParams.rCoeff_def, pfWeight_def]; congr 1; ring

private lemma gCoeff_eq_pfWeight (p : RDPParams) (k : ℝ) (i : Fin 4) :
    p.gCoeff k i = pfWeight p.b (k * p.l1) (k * p.l2) (k * p.l3) 0 i := by
  rw [RDPParams.gCoeff_def, pfWeight_def]; congr 1; ring

private lemma hCoeff_eq_pfWeight (p : RDPParams) (k : ℝ) (i : Fin 4) :
    p.hCoeff k i = pfWeight p.b (k * p.m1) (k * p.m2) (k * p.m3) (k * p.m4) i := by
  rw [RDPParams.hCoeff_def, pfWeight_def]; congr 1; ring

section RDPOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Partial-fraction operator $\tilde{P}_{\mathrm{PF}}(kA) =
\sum_{i=0}^3 (-q_i) (I + \frac{b_i}{2} k A)^{-1}$ (sign-repaired Eq. (2.44421)). -/
noncomputable def rdpPtildePF (p : RDPParams) (k : ℝ) (A : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  ∑ i : Fin 4, (-p.qCoeff k i) • (1 + (p.b i / 2 * k) • A)⁻¹
lemma rdpPtildePF_def (p : RDPParams) (k : ℝ) (A : Matrix ι ι ℝ) :
    rdpPtildePF p k A = ∑ i : Fin 4, (-p.qCoeff k i) • (1 + (p.b i / 2 * k) • A)⁻¹ := rfl

/-- Partial-fraction operator $P_{1,\mathrm{PF}}(kA) = \sum_{i=0}^3 r_i (I + b_i k A)^{-1}$
(Eq. (2.45)). -/
noncomputable def rdpP1PF (p : RDPParams) (k : ℝ) (A : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  ∑ i : Fin 4, p.rCoeff k i • (1 + (p.b i * k) • A)⁻¹
lemma rdpP1PF_def (p : RDPParams) (k : ℝ) (A : Matrix ι ι ℝ) :
    rdpP1PF p k A = ∑ i : Fin 4, p.rCoeff k i • (1 + (p.b i * k) • A)⁻¹ := rfl

/-- Partial-fraction operator $P_{2,\mathrm{PF}}(kA) = \sum_{i=0}^3 g_i (I + b_i k A)^{-1}$
(Eq. (2.46)). -/
noncomputable def rdpP2PF (p : RDPParams) (k : ℝ) (A : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  ∑ i : Fin 4, p.gCoeff k i • (1 + (p.b i * k) • A)⁻¹
lemma rdpP2PF_def (p : RDPParams) (k : ℝ) (A : Matrix ι ι ℝ) :
    rdpP2PF p k A = ∑ i : Fin 4, p.gCoeff k i • (1 + (p.b i * k) • A)⁻¹ := rfl

/-- Partial-fraction operator $P_{3,\mathrm{PF}}(kA) = \sum_{i=0}^3 h_i (I + b_i k A)^{-1}$
(Eq. (2.47)). -/
noncomputable def rdpP3PF (p : RDPParams) (k : ℝ) (A : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  ∑ i : Fin 4, p.hCoeff k i • (1 + (p.b i * k) • A)⁻¹
lemma rdpP3PF_def (p : RDPParams) (k : ℝ) (A : Matrix ι ι ℝ) :
    rdpP3PF p k A = ∑ i : Fin 4, p.hCoeff k i • (1 + (p.b i * k) • A)⁻¹ := rfl

private lemma aeval_cubic_matrix (c₀ c₁ c₂ c₃ : ℝ) (M : Matrix ι ι ℝ) :
    Polynomial.aeval M (C c₀ + C c₁ * X + C c₂ * X ^ 2 + C c₃ * X ^ 3) =
      c₀ • 1 + c₁ • M + c₂ • M ^ 2 + c₃ • M ^ 3 := by
  simp only [map_add, map_mul, map_pow, aeval_C, aeval_X, Algebra.algebraMap_eq_smul_one,
    smul_mul_assoc, one_mul]

private lemma aeval_denomNeg_matrix (p : RDPParams) (M : Matrix ι ι ℝ) :
    Polynomial.aeval M
        (1 + C p.alpha * X + C p.beta * X ^ 2 + C p.gamma * X ^ 3 + C p.rho * X ^ 4) =
      p.denomNegMatrix M := by
  rw [denomNegMatrix_eq_expanded]
  simp only [map_add, map_one, map_mul, map_pow, aeval_C, aeval_X,
    Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]

private lemma aeval_numNeg_matrix (p : RDPParams) (M : Matrix ι ι ℝ) :
    Polynomial.aeval M (1 + C p.a1 * X + C p.a2 * X ^ 2 + C p.a3 * X ^ 3) = p.numNegMatrix M := by
  rw [RDPParams.numNegMatrix_def]
  simp only [map_add, map_one, map_mul, map_pow, aeval_C, aeval_X,
    Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]

private lemma poly_eq_of_aeval_eq {P Q : ℝ[X]} (h : ∀ x : ℝ, P.eval x = Q.eval x) : P = Q :=
  Polynomial.funext h

private lemma matrix_inv_cube_eq_pf_of_poly {p : RDPParams} {k : ℝ} {A : Matrix ι ι ℝ}
    (c₀ c₁ c₂ c₃ : ℝ) (P₁ P₂ : ℝ[X])
    (hb0 : ∀ i, p.b i ≠ 0) (hbinj : Function.Injective p.b)
    (hA : IsUnit A) (hk : k ≠ 0) (hunit : ∀ i, IsUnit (1 + (p.b i * k) • A))
    (hpoly : ∀ x : ℝ,
      (-x) ^ 3 * (c₀ + c₁ * x + c₂ * x ^ 2 + c₃ * x ^ 3) =
        P₁.eval x * (1 + p.alpha * x + p.beta * x ^ 2 + p.gamma * x ^ 3 + p.rho * x ^ 4) +
          (1 + p.a1 * x + p.a2 * x ^ 2 + p.a3 * x ^ 3) * P₂.eval x) :
    (1 / k ^ 2) • ((-A) ^ 3)⁻¹ *
        (Polynomial.aeval (k • A) P₁ + p.evalNegMatrix (k • A) * Polynomial.aeval (k • A) P₂) =
      ∑ i : Fin 4, pfWeight p.b (k * c₀) (k * c₁) (k * c₂) (k * c₃) i •
        (1 + (p.b i * k) • A)⁻¹ := by
  let M : Matrix ι ι ℝ := k • A
  have hunitM : ∀ i, IsUnit (1 + p.b i • M) := fun i ↦ by dsimp [M]; rw [smul_smul]; exact hunit i
  have hD_det : IsUnit (p.denomNegMatrix M).det := (Matrix.isUnit_iff_isUnit_det _).mp <| by
    rw [RDPParams.denomNegMatrix_def]
    exact ((hunitM 0).mul (hunitM 1)).mul (hunitM 2) |>.mul (hunitM 3)
  have hp_eq : (-X) ^ 3 * (C c₀ + C c₁ * X + C c₂ * X ^ 2 + C c₃ * X ^ 3) =
      P₁ * (1 + C p.alpha * X + C p.beta * X ^ 2 + C p.gamma * X ^ 3 + C p.rho * X ^ 4) +
        (1 + C p.a1 * X + C p.a2 * X ^ 2 + C p.a3 * X ^ 3) * P₂ := by
    refine poly_eq_of_aeval_eq fun x ↦ ?_
    simp only [eval_mul, eval_add, eval_pow, eval_neg, eval_C, eval_X, eval_one]; exact hpoly x
  have hmat := congrArg (Polynomial.aeval M) hp_eq
  rw [map_mul, map_pow, map_neg, aeval_X, aeval_cubic_matrix, map_add, map_mul, map_mul,
    aeval_denomNeg_matrix, aeval_numNeg_matrix] at hmat
  have hcommD : Polynomial.aeval M P₂ * p.denomNegMatrix M =
      p.denomNegMatrix M * Polynomial.aeval M P₂ := by
    let Dp : ℝ[X] := 1 + C p.alpha * X + C p.beta * X ^ 2 + C p.gamma * X ^ 3 + C p.rho * X ^ 4
    simpa only [Dp, map_mul, aeval_denomNeg_matrix] using
      congrArg (Polynomial.aeval M) (mul_comm P₂ Dp)
  have hcomm_inv : Polynomial.aeval M P₂ * (p.denomNegMatrix M)⁻¹ =
      (p.denomNegMatrix M)⁻¹ * Polynomial.aeval M P₂ := by
    calc Polynomial.aeval M P₂ * (p.denomNegMatrix M)⁻¹
        = (p.denomNegMatrix M)⁻¹ * (p.denomNegMatrix M * Polynomial.aeval M P₂) *
            (p.denomNegMatrix M)⁻¹ := by rw [Matrix.nonsing_inv_mul_cancel_left _ _ hD_det]
      _ = (p.denomNegMatrix M)⁻¹ * (Polynomial.aeval M P₂ * p.denomNegMatrix M) *
            (p.denomNegMatrix M)⁻¹ := by rw [hcommD]
      _ = (p.denomNegMatrix M)⁻¹ * Polynomial.aeval M P₂ := by
            rw [mul_assoc, Matrix.mul_nonsing_inv_cancel_right _ _ hD_det]
  set Q : Matrix ι ι ℝ := c₀ • 1 + c₁ • M + c₂ • M ^ 2 + c₃ • M ^ 3
  have h1 : k • (Q * (p.denomNegMatrix M)⁻¹) = (1 / k ^ 2) • ((-A) ^ 3)⁻¹ *
      ((Polynomial.aeval M P₁ * p.denomNegMatrix M +
          p.numNegMatrix M * Polynomial.aeval M P₂) * (p.denomNegMatrix M)⁻¹) := by
    refine matrix_eq_inv_cube_mul_of_mul hk hA ?_; rw [← mul_assoc, hmat]
  have h2 : (Polynomial.aeval M P₁ * p.denomNegMatrix M +
        p.numNegMatrix M * Polynomial.aeval M P₂) * (p.denomNegMatrix M)⁻¹ =
      Polynomial.aeval M P₁ + p.evalNegMatrix M * Polynomial.aeval M P₂ := by
    rw [add_mul, Matrix.mul_nonsing_inv_cancel_right _ _ hD_det, mul_assoc, hcomm_inv,
      ← mul_assoc, ← RDPParams.evalNegMatrix_def]
  rw [h2, ← smul_mul_assoc] at h1
  have hQ : k • Q = (k * c₀) • 1 + (k * c₁) • M + (k * c₂) • M ^ 2 + (k * c₃) • M ^ 3 := by
    dsimp [Q]; simp only [smul_add, smul_smul]
  rw [← h1, hQ, RDPParams.denomNegMatrix_def,
    matrix_poly_deg3_mul_denom_inv_eq_sum hb0 hbinj (k * c₀) (k * c₁) (k * c₂) (k * c₃) hunitM]
  exact Finset.sum_congr rfl fun i _ ↦ by dsimp [M]; rw [smul_smul]

private lemma rdp_half_mul_poly_eq (p : RDPParams) (k : ℝ) (A : Matrix ι ι ℝ) :
    A * ((-k * p.mu1) • 1 + (-k * p.mu2) • (k • A) + (-k * p.mu3) • (k • A) ^ 2 +
        (-k * p.mu4) • (k • A) ^ 3) =
      p.denomNegMatrix ((k / 2) • A) - p.numNegMatrix ((k / 2) • A) := by
  let M : Matrix ι ι ℝ := k • A
  have hhalf : (k / 2) • A = (1 / 2 : ℝ) • M := by dsimp [M]; rw [smul_smul]; ring_nf
  have hpoly : X * (C (-p.mu1) + C (-p.mu2) * X + C (-p.mu3) * X ^ 2 + C (-p.mu4) * X ^ 3) =
      (1 + C (p.alpha / 2) * X + C (p.beta / 4) * X ^ 2 + C (p.gamma / 8) * X ^ 3 +
        C (p.rho / 16) * X ^ 4) -
        (1 + C (p.a1 / 2) * X + C (p.a2 / 4) * X ^ 2 + C (p.a3 / 8) * X ^ 3) := by
    refine poly_eq_of_aeval_eq fun x ↦ ?_
    rw [RDPParams.mu1_def, RDPParams.mu2_def, RDPParams.mu3_def, RDPParams.mu4_def]
    simp only [eval_mul, eval_add, eval_sub, eval_pow, eval_C, eval_X, eval_one]; ring
  have hmat := congrArg (Polynomial.aeval M) hpoly
  have hp2 : ((1 / 2 : ℝ) • M) ^ 2 = (1 / 4 : ℝ) • M ^ 2 := by rw [smul_pow]; norm_num
  have hp3 : ((1 / 2 : ℝ) • M) ^ 3 = (1 / 8 : ℝ) • M ^ 3 := by rw [smul_pow]; norm_num
  have hp4 : ((1 / 2 : ℝ) • M) ^ 4 = (1 / 16 : ℝ) • M ^ 4 := by rw [smul_pow]; norm_num
  have hD_exp : p.denomNegMatrix ((k / 2) • A) = Polynomial.aeval M
      (1 + C (p.alpha / 2) * X + C (p.beta / 4) * X ^ 2 +
        C (p.gamma / 8) * X ^ 3 + C (p.rho / 16) * X ^ 4) := by
    rw [denomNegMatrix_eq_expanded, hhalf, hp2, hp3, hp4]
    simp only [map_add, map_one, map_mul, map_pow, aeval_C, aeval_X,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_smul, mul_one_div]
  have hN_exp : p.numNegMatrix ((k / 2) • A) = Polynomial.aeval M
      (1 + C (p.a1 / 2) * X + C (p.a2 / 4) * X ^ 2 + C (p.a3 / 8) * X ^ 3) := by
    rw [RDPParams.numNegMatrix_def, hhalf, hp2, hp3]
    simp only [map_add, map_one, map_mul, map_pow, aeval_C, aeval_X,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_smul, mul_one_div]
  rw [map_mul, aeval_X, aeval_cubic_matrix, map_sub, ← hD_exp, ← hN_exp] at hmat
  have hQk : M * ((-p.mu1) • 1 + (-p.mu2) • M + (-p.mu3) • M ^ 2 + (-p.mu4) • M ^ 3) =
      A * ((-k * p.mu1) • 1 + (-k * p.mu2) • M + (-k * p.mu3) • M ^ 2 +
        (-k * p.mu4) • M ^ 3) := by
    dsimp [M]; rw [smul_mul_assoc, ← mul_smul_comm]
    congr 1; simp only [smul_add, smul_smul, mul_neg, neg_mul, mul_assoc]
  rwa [hQk] at hmat

private lemma rdpPtildePF_eq_Qk_mul_denom_inv (p : RDPParams) {k : ℝ} {A : Matrix ι ι ℝ}
    (hb0 : ∀ i, p.b i ≠ 0) (hbinj : Function.Injective p.b)
    (hunit_half : ∀ i, IsUnit (1 + (p.b i / 2 * k) • A)) :
    rdpPtildePF p k A =
      ((-k * p.mu1) • 1 + (-k * p.mu2) • (k • A) + (-k * p.mu3) • (k • A) ^ 2 +
          (-k * p.mu4) • (k • A) ^ 3) * (p.denomNegMatrix ((k / 2) • A))⁻¹ := by
  let M : Matrix ι ι ℝ := k • A
  have hhalf : (k / 2) • A = (1 / 2 : ℝ) • M := by dsimp [M]; rw [smul_smul]; ring_nf
  have hunitM : ∀ i, IsUnit (1 + (p.b i / 2) • M) := fun i ↦ by
    dsimp [M]; rw [smul_smul]; exact hunit_half i
  have hb_half0 : ∀ i, p.b i / 2 ≠ 0 := fun i ↦ div_ne_zero (hb0 i) two_ne_zero
  have hb_half_inj : Function.Injective (fun i ↦ p.b i / 2) := fun i j hij ↦ hbinj (by linarith)
  have hD_prod : p.denomNegMatrix ((k / 2) • A) = (1 + (p.b 0 / 2) • M) *
      (1 + (p.b 1 / 2) • M) * (1 + (p.b 2 / 2) • M) * (1 + (p.b 3 / 2) • M) := by
    rw [RDPParams.denomNegMatrix_def, hhalf]; simp only [smul_smul, mul_one_div]
  rw [hD_prod, matrix_poly_deg3_mul_denom_inv_eq_sum hb_half0 hb_half_inj
    (-k * p.mu1) (-k * p.mu2) (-k * p.mu3) (-k * p.mu4) hunitM, rdpPtildePF_def]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [← neg_qCoeff_eq_pfWeight p k (hb0 i)]; dsimp [M]; rw [smul_smul]

private lemma denomNegMatrix_half_isUnit (p : RDPParams) (k : ℝ) (A : Matrix ι ι ℝ)
    (hunit : ∀ i, IsUnit (1 + (p.b i / 2 * k) • A)) :
    IsUnit (p.denomNegMatrix ((k / 2) • A)) := by
  rw [RDPParams.denomNegMatrix_def]
  have hfac : ∀ i, (1 : Matrix ι ι ℝ) + p.b i • ((k / 2) • A) = 1 + (p.b i / 2 * k) • A :=
    fun i ↦ by rw [smul_smul]; congr 2; ring
  rw [hfac 0, hfac 1, hfac 2, hfac 3]
  exact ((hunit 0).mul (hunit 1)).mul (hunit 2) |>.mul (hunit 3)

/-- Exact matrix partial-fraction identity for $\tilde{P}(kA)$ (sign-repaired Eq. (2.44421)):
$-A^{-1} (R(-kA/2) - I) = \sum_{i=0}^3 (-q_i) (I + \frac{b_i}{2} k A)^{-1}$. -/
theorem rdpPtilde_eq_pf (p : RDPParams) {k : ℝ} {A : Matrix ι ι ℝ}
    (hb0 : ∀ i, p.b i ≠ 0) (hbinj : Function.Injective p.b)
    (hA : IsUnit A) (hunit : ∀ i, IsUnit (1 + (p.b i / 2 * k) • A)) :
    -A⁻¹ * (p.evalNegMatrix ((k / 2) • A) - 1) = rdpPtildePF p k A := by
  have hD_det : IsUnit (p.denomNegMatrix ((k / 2) • A)).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (denomNegMatrix_half_isUnit p k A hunit)
  have hA_det : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  have hsub : -(p.evalNegMatrix ((k / 2) • A) - 1) =
      (p.denomNegMatrix ((k / 2) • A) - p.numNegMatrix ((k / 2) • A)) *
        (p.denomNegMatrix ((k / 2) • A))⁻¹ := by
    rw [neg_sub, sub_mul, Matrix.mul_nonsing_inv _ hD_det, RDPParams.evalNegMatrix_def]
  rw [neg_mul, ← mul_neg, hsub, ← rdp_half_mul_poly_eq p k A, ← mul_assoc,
    Matrix.nonsing_inv_mul_cancel_left A _ hA_det,
    rdpPtildePF_eq_Qk_mul_denom_inv p hb0 hbinj hunit]

/-- Exact matrix partial-fraction identity for $P_1(kA)$ (Eq. (2.45)) under $a_1 = \alpha - 1$
and $a_2 = \beta - \alpha + 1/2$. -/
theorem rdpP1_eq_pf (p : RDPParams) {k : ℝ} {A : Matrix ι ι ℝ}
    (ha1 : p.a1 = p.alpha - 1) (ha2 : p.a2 = p.beta - p.alpha + 1 / 2)
    (hb0 : ∀ i, p.b i ≠ 0) (hbinj : Function.Injective p.b)
    (hA : IsUnit A) (hk : k ≠ 0) (hunit : ∀ i, IsUnit (1 + (p.b i * k) • A)) :
    (1 / k ^ 2) • ((-A) ^ 3)⁻¹ * ((-4 : ℝ) • 1 + k • A +
      p.evalNegMatrix (k • A) * ((4 : ℝ) • 1 + (3 * k) • A + k ^ 2 • A ^ 2)) = rdpP1PF p k A := by
  have hstep := matrix_inv_cube_eq_pf_of_poly p.p1Coeff1 p.p1Coeff2 p.p1Coeff3 0
    (C (-4 : ℝ) + X) (C (4 : ℝ) + C (3 : ℝ) * X + X ^ 2) hb0 hbinj hA hk hunit fun x ↦ by
      rw [RDPParams.p1Coeff1_def, RDPParams.p1Coeff2_def, RDPParams.p1Coeff3_def, ha1, ha2]
      simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X]; ring
  have hP1 : Polynomial.aeval (k • A) (C (-4 : ℝ) + X) = (-4 : ℝ) • 1 + k • A := by
    simp only [map_add, aeval_C, aeval_X, Algebra.algebraMap_eq_smul_one]
  have hP2 : Polynomial.aeval (k • A) (C (4 : ℝ) + C (3 : ℝ) * X + X ^ 2) =
      (4 : ℝ) • 1 + (3 * k) • A + k ^ 2 • A ^ 2 := by
    simp only [map_add, map_mul, map_pow, aeval_C, aeval_X, Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, one_mul, smul_pow, mul_smul]
  rw [hP1, hP2] at hstep; rw [hstep, rdpP1PF_def]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_zero, ← rCoeff_eq_pfWeight]

/-- Exact matrix partial-fraction identity for $P_2(kA)$ (Eq. (2.46)) under $a_1 = \alpha - 1$
and $a_2 = \beta - \alpha + 1/2$. -/
theorem rdpP2_eq_pf (p : RDPParams) {k : ℝ} {A : Matrix ι ι ℝ}
    (ha1 : p.a1 = p.alpha - 1) (ha2 : p.a2 = p.beta - p.alpha + 1 / 2)
    (hb0 : ∀ i, p.b i ≠ 0) (hbinj : Function.Injective p.b)
    (hA : IsUnit A) (hk : k ≠ 0) (hunit : ∀ i, IsUnit (1 + (p.b i * k) • A)) :
    (1 / k ^ 2) • ((-A) ^ 3)⁻¹ *
        ((2 : ℝ) • 1 - k • A - p.evalNegMatrix (k • A) * ((2 : ℝ) • 1 + k • A)) =
      rdpP2PF p k A := by
  have hstep := matrix_inv_cube_eq_pf_of_poly p.l1 p.l2 p.l3 0
    (C (2 : ℝ) - X) (-(C (2 : ℝ) + X)) hb0 hbinj hA hk hunit fun x ↦ by
      rw [RDPParams.l1_def, RDPParams.l2_def, RDPParams.l3_def, ha1, ha2]
      simp only [eval_sub, eval_neg, eval_add, eval_C, eval_X]; ring
  have hP1 : Polynomial.aeval (k • A) (C (2 : ℝ) - X) = (2 : ℝ) • 1 - k • A := by
    simp only [map_sub, aeval_C, aeval_X, Algebra.algebraMap_eq_smul_one]
  have hP2 : Polynomial.aeval (k • A) (-(C (2 : ℝ) + X)) = -((2 : ℝ) • 1 + k • A) := by
    simp only [map_neg, map_add, aeval_C, aeval_X, Algebra.algebraMap_eq_smul_one]
  rw [hP1, hP2, mul_neg, ← sub_eq_add_neg] at hstep; rw [hstep, rdpP2PF_def]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_zero, ← gCoeff_eq_pfWeight]

/-- Exact matrix partial-fraction identity for $P_3(kA)$ (Eq. (2.47)) under $a_1 = \alpha - 1$
and $a_2 = \beta - \alpha + 1/2$. -/
theorem rdpP3_eq_pf (p : RDPParams) {k : ℝ} {A : Matrix ι ι ℝ}
    (ha1 : p.a1 = p.alpha - 1) (ha2 : p.a2 = p.beta - p.alpha + 1 / 2)
    (hb0 : ∀ i, p.b i ≠ 0) (hbinj : Function.Injective p.b)
    (hA : IsUnit A) (hk : k ≠ 0) (hunit : ∀ i, IsUnit (1 + (p.b i * k) • A)) :
    (1 / k ^ 2) • ((-A) ^ 3)⁻¹ * ((-4 : ℝ) • 1 + (3 * k) • A - k ^ 2 • A ^ 2 +
      p.evalNegMatrix (k • A) * ((4 : ℝ) • 1 + k • A)) = rdpP3PF p k A := by
  have hstep := matrix_inv_cube_eq_pf_of_poly p.m1 p.m2 p.m3 p.m4
    (C (-4 : ℝ) + C (3 : ℝ) * X - X ^ 2) (C (4 : ℝ) + X) hb0 hbinj hA hk hunit fun x ↦ by
      rw [RDPParams.m1_def, RDPParams.m2_def, RDPParams.m3_def, RDPParams.m4_def, ha1, ha2]
      simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_C, eval_X]; ring
  have hP1 : Polynomial.aeval (k • A) (C (-4 : ℝ) + C (3 : ℝ) * X - X ^ 2) =
      (-4 : ℝ) • 1 + (3 * k) • A - k ^ 2 • A ^ 2 := by
    simp only [map_sub, map_add, map_mul, map_pow, aeval_C, aeval_X,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_pow, mul_smul]
  have hP2 : Polynomial.aeval (k • A) (C (4 : ℝ) + X) = (4 : ℝ) • 1 + k • A := by
    simp only [map_add, aeval_C, aeval_X, Algebra.algebraMap_eq_smul_one]
  rw [hP1, hP2] at hstep; rw [hstep, rdpP3PF_def]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [← hCoeff_eq_pfWeight]

/-- Order-4 specialization of `rdpP1_eq_pf`. -/
theorem rdpP1_eq_pf_of_order_four (p : RDPParams) {k : ℝ} {A : Matrix ι ι ℝ}
    (hord : Polynomial.IsExpRationalOrder p.numPoly p.denomPoly 4)
    (hb0 : ∀ i, p.b i ≠ 0) (hbinj : Function.Injective p.b)
    (hA : IsUnit A) (hk : k ≠ 0) (hunit : ∀ i, IsUnit (1 + (p.b i * k) • A)) :
    (1 / k ^ 2) • ((-A) ^ 3)⁻¹ * ((-4 : ℝ) • 1 + k • A +
      p.evalNegMatrix (k • A) * ((4 : ℝ) • 1 + (3 * k) • A + k ^ 2 • A ^ 2)) = rdpP1PF p k A :=
  rdpP1_eq_pf p ((isExpRationalOrder_four_iff p).mp hord).1
    ((isExpRationalOrder_four_iff p).mp hord).2.1 hb0 hbinj hA hk hunit

/-- Order-4 specialization of `rdpP2_eq_pf`. -/
theorem rdpP2_eq_pf_of_order_four (p : RDPParams) {k : ℝ} {A : Matrix ι ι ℝ}
    (hord : Polynomial.IsExpRationalOrder p.numPoly p.denomPoly 4)
    (hb0 : ∀ i, p.b i ≠ 0) (hbinj : Function.Injective p.b)
    (hA : IsUnit A) (hk : k ≠ 0) (hunit : ∀ i, IsUnit (1 + (p.b i * k) • A)) :
    (1 / k ^ 2) • ((-A) ^ 3)⁻¹ *
        ((2 : ℝ) • 1 - k • A - p.evalNegMatrix (k • A) * ((2 : ℝ) • 1 + k • A)) =
      rdpP2PF p k A :=
  rdpP2_eq_pf p ((isExpRationalOrder_four_iff p).mp hord).1
    ((isExpRationalOrder_four_iff p).mp hord).2.1 hb0 hbinj hA hk hunit

/-- Order-4 specialization of `rdpP3_eq_pf`. -/
theorem rdpP3_eq_pf_of_order_four (p : RDPParams) {k : ℝ} {A : Matrix ι ι ℝ}
    (hord : Polynomial.IsExpRationalOrder p.numPoly p.denomPoly 4)
    (hb0 : ∀ i, p.b i ≠ 0) (hbinj : Function.Injective p.b)
    (hA : IsUnit A) (hk : k ≠ 0) (hunit : ∀ i, IsUnit (1 + (p.b i * k) • A)) :
    (1 / k ^ 2) • ((-A) ^ 3)⁻¹ * ((-4 : ℝ) • 1 + (3 * k) • A - k ^ 2 • A ^ 2 +
      p.evalNegMatrix (k • A) * ((4 : ℝ) • 1 + k • A)) = rdpP3PF p k A :=
  rdpP3_eq_pf p ((isExpRationalOrder_four_iff p).mp hord).1
    ((isExpRationalOrder_four_iff p).mp hord).2.1 hb0 hbinj hA hk hunit

end RDPOperators

/-- Counterexample to the printed `+q_i` sign in Eq. (2.44421) (Section 3.3, line 279): for
`p = exactOrder4RDPParams`, `k = 1`, and `A = 1`, `-A⁻¹ * (p.evalNegMatrix ((k / 2) • A) - 1)`
disagrees with the literal `+q_i` sum $\sum_{i=0}^3 q_i (I + \frac{b_i}{2} k A)^{-1}$. -/
theorem eq2_44421_sign_erratum_counterexample :
    -(1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ *
        (exactOrder4RDPParams.evalNegMatrix (((1 : ℝ) / 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) -
          1) ≠
      ∑ i : Fin 4, exactOrder4RDPParams.qCoeff 1 i •
        (1 + (exactOrder4RDPParams.b i / 2 * 1) • (1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹ := by
  set p := exactOrder4RDPParams; set k : ℝ := 1; set A : Matrix (Fin 1) (Fin 1) ℝ := 1
  intro heq
  have hb0 : ∀ i, p.b i ≠ 0 := fun i ↦ (exactOrder4RDPParams_poles_pos i).ne'
  have hunit : ∀ i : Fin 4, IsUnit (1 + (p.b i / 2 * k) • A) := fun i ↦ by
    rw [Matrix.isUnit_iff_isUnit_det]
    have hdet : (1 + (p.b i / 2 * k) • A).det = 1 + p.b i / 2 := by simp [A, k]
    rw [hdet, isUnit_iff_ne_zero]; linarith [exactOrder4RDPParams_poles_pos i]
  have hcorr := rdpPtilde_eq_pf p hb0 exactOrder4RDPParams_poles_injective isUnit_one hunit
  have hzero : (-A⁻¹ * (p.evalNegMatrix ((k / 2) • A) - 1)) 0 0 = 0 := by
    have hsum : rdpPtildePF p k A +
        ∑ i : Fin 4, p.qCoeff k i • (1 + (p.b i / 2 * k) • A)⁻¹ = 0 := by
      rw [rdpPtildePF_def, ← Finset.sum_add_distrib]
      exact Finset.sum_eq_zero fun i _ ↦ by rw [← add_smul, neg_add_cancel, zero_smul]
    have hpair : -A⁻¹ * (p.evalNegMatrix ((k / 2) • A) - 1) +
        -A⁻¹ * (p.evalNegMatrix ((k / 2) • A) - 1) = 0 :=
      (congrArg₂ (· + ·) hcorr heq).trans hsum
    have h2 : (-A⁻¹ * (p.evalNegMatrix ((k / 2) • A) - 1) +
        -A⁻¹ * (p.evalNegMatrix ((k / 2) • A) - 1)) 0 0 = 0 := by rw [hpair]; rfl
    rw [Matrix.add_apply] at h2; linarith
  have hD00 : p.denomNegMatrix ((k / 2) • A) 0 0 =
      (1 + p.b 0 / 2) * (1 + p.b 1 / 2) * (1 + p.b 2 / 2) * (1 + p.b 3 / 2) := by
    rw [RDPParams.denomNegMatrix_def]
    simp only [A, k, Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, Matrix.add_apply, Matrix.one_apply_eq, Matrix.smul_apply,
      smul_eq_mul, mul_one]; ring
  have hDpos : p.denomNegMatrix ((k / 2) • A) 0 0 ≠ 0 := by
    rw [hD00]; norm_num [p, exactOrder4RDPParams_def]
  have hDinv : (p.denomNegMatrix ((k / 2) • A))⁻¹ 0 0 =
      (p.denomNegMatrix ((k / 2) • A) 0 0)⁻¹ := by
    have hd : IsUnit (p.denomNegMatrix ((k / 2) • A)).det := by
      rw [Matrix.det_fin_one, isUnit_iff_ne_zero]; exact hDpos
    have hm : (p.denomNegMatrix ((k / 2) • A) * (p.denomNegMatrix ((k / 2) • A))⁻¹) 0 0 = 1 := by
      rw [Matrix.mul_nonsing_inv _ hd]; simp
    simp only [Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
      at hm
    exact eq_inv_of_mul_eq_one_right hm
  have hN00 : p.numNegMatrix ((k / 2) • A) 0 0 = 1 + p.a1 / 2 + p.a2 / 4 + p.a3 / 8 := by
    rw [RDPParams.numNegMatrix_def]
    have hA2 : ((k / 2) • A) ^ 2 = (1 / 4 : ℝ) • 1 := by simp [A, k, sq, smul_smul]; norm_num
    have hA3 : ((k / 2) • A) ^ 3 = (1 / 8 : ℝ) • 1 := by
      rw [pow_succ _ 2, hA2]; simp [A, k, smul_smul]; norm_num
    rw [hA2, hA3]; simp [A, k]; ring
  have hval : (-A⁻¹ * (p.evalNegMatrix ((k / 2) • A) - 1)) 0 0 =
      -(p.numNegMatrix ((k / 2) • A) 0 0 * (p.denomNegMatrix ((k / 2) • A) 0 0)⁻¹ - 1) := by
    have hAinv : A⁻¹ = 1 := by simp [A]
    rw [hAinv, neg_one_mul, RDPParams.evalNegMatrix_def]
    simp only [Matrix.neg_apply, Matrix.sub_apply, Matrix.mul_apply, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, Matrix.one_apply_eq, hDinv]
  rw [hval, hN00, hD00] at hzero; norm_num [p, exactOrder4RDPParams_def] at hzero

/-! ### Weight Sums and Singularity-Free Partial-Fraction Operator Identities -/

section OperatorIdentities

private lemma sum_pfWeight_eq_const {b : Fin 4 → ℝ} (hb0 : ∀ i, b i ≠ 0)
    (hbinj : Function.Injective b) (c₀ c₁ c₂ c₃ : ℝ) :
    ∑ i : Fin 4, pfWeight b c₀ c₁ c₂ c₃ i = c₀ := by
  have hpoly := congrArg (fun P : ℝ[X] ↦ P.eval 0)
    (poly_deg3_eq_sum_partialFraction_num hb0 hbinj c₀ c₁ c₂ c₃)
  simpa only [eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_finsetSum, eval_prod,
    eval_one, mul_zero, add_zero, zero_pow (by decide : 2 ≠ 0), zero_pow (by decide : 3 ≠ 0),
    Finset.prod_const, Finset.prod_const_one, one_pow, mul_one] using hpoly.symm

/-- Sum of partial-fraction weights $\sum_{i=0}^3 w_i = 1$ for distinct nonzero poles. -/
theorem sum_weight_eq_one (p : RDPParams) (hb0 : ∀ i, p.b i ≠ 0)
    (hbinj : Function.Injective p.b) : ∑ i : Fin 4, p.weight i = 1 := by
  simp_rw [weight_eq_pfWeight]; exact sum_pfWeight_eq_const hb0 hbinj 1 p.a1 p.a2 p.a3

/-- Sum of half-step weights $\sum_{i=0}^3 (-q_i(k)) = \frac{k}{2}$ whenever $a_1 = \alpha - 1$. -/
theorem sum_neg_qCoeff_eq (p : RDPParams) (k : ℝ) (ha1 : p.a1 = p.alpha - 1)
    (hb0 : ∀ i, p.b i ≠ 0) (hbinj : Function.Injective p.b) :
    ∑ i : Fin 4, (-p.qCoeff k i) = k / 2 := by
  have hb_half0 : ∀ i, p.b i / 2 ≠ 0 := fun i ↦ div_ne_zero (hb0 i) two_ne_zero
  have hb_half_inj : Function.Injective (fun i ↦ p.b i / 2) := fun i j hij ↦ hbinj (by linarith)
  have hsum : (∑ i : Fin 4, (-p.qCoeff k i)) = ∑ i : Fin 4,
      pfWeight (fun j ↦ p.b j / 2) (-k * p.mu1) (-k * p.mu2) (-k * p.mu3) (-k * p.mu4) i :=
    Finset.sum_congr rfl fun i _ ↦ neg_qCoeff_eq_pfWeight p k (hb0 i)
  rw [hsum, sum_pfWeight_eq_const hb_half0 hb_half_inj, RDPParams.mu1_def, ha1]; ring

/-- Sum of $P_1$-weights $\sum_{i=0}^3 r_i(k) = \frac{k}{6}$ under order-4 exponential accuracy. -/
theorem sum_rCoeff_eq (p : RDPParams) (k : ℝ)
    (hord : Polynomial.IsExpRationalOrder p.numPoly p.denomPoly 4)
    (hb0 : ∀ i, p.b i ≠ 0) (hbinj : Function.Injective p.b) :
    ∑ i : Fin 4, p.rCoeff k i = k / 6 := by
  obtain ⟨ha1, ha2, ha3, _⟩ := (isExpRationalOrder_four_iff p).mp hord
  simp_rw [rCoeff_eq_pfWeight]
  rw [sum_pfWeight_eq_const hb0 hbinj, RDPParams.p1Coeff1_def, ha1, ha2, ha3]; ring

/-- Sum of $P_2$-weights $\sum_{i=0}^3 g_i(k) = \frac{k}{6}$ under order-4 exponential accuracy. -/
theorem sum_gCoeff_eq (p : RDPParams) (k : ℝ)
    (hord : Polynomial.IsExpRationalOrder p.numPoly p.denomPoly 4)
    (hb0 : ∀ i, p.b i ≠ 0) (hbinj : Function.Injective p.b) :
    ∑ i : Fin 4, p.gCoeff k i = k / 6 := by
  obtain ⟨_, ha2, ha3, _⟩ := (isExpRationalOrder_four_iff p).mp hord
  simp_rw [gCoeff_eq_pfWeight]
  rw [sum_pfWeight_eq_const hb0 hbinj, RDPParams.l1_def, ha2, ha3]; ring

/-- Sum of $P_3$-weights $\sum_{i=0}^3 h_i(k) = \frac{k}{6}$ under order-4 exponential accuracy. -/
theorem sum_hCoeff_eq (p : RDPParams) (k : ℝ)
    (hord : Polynomial.IsExpRationalOrder p.numPoly p.denomPoly 4)
    (hb0 : ∀ i, p.b i ≠ 0) (hbinj : Function.Injective p.b) :
    ∑ i : Fin 4, p.hCoeff k i = k / 6 := by
  obtain ⟨_, ha2, ha3, _⟩ := (isExpRationalOrder_four_iff p).mp hord
  simp_rw [hCoeff_eq_pfWeight]
  rw [sum_pfWeight_eq_const hb0 hbinj, RDPParams.m1_def, ha2, ha3]; ring

section MatrixIdentities

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma evalNegMatrix_half_mul_eq (p : RDPParams) (k : ℝ) (A : Matrix ι ι ℝ)
    (hb0 : ∀ i, p.b i ≠ 0) (hbinj : Function.Injective p.b)
    (hunit_half : ∀ i, IsUnit (1 + (p.b i / 2 * k) • A)) :
    p.evalNegMatrix ((k / 2) • A) = p.evalNegMatrixPF ((k / 2) • A) := by
  refine evalNegMatrix_eq_evalNegMatrixPF p hb0 hbinj fun i ↦ ?_
  rw [smul_smul, show p.b i * (k / 2) = p.b i / 2 * k by ring]; exact hunit_half i

private lemma comm_inv_of_comm {M X : Matrix ι ι ℝ} (hX : IsUnit X) (hcomm : M * X = X * M) :
    M * X⁻¹ = X⁻¹ * M := by
  have hdet : IsUnit X.det := (Matrix.isUnit_iff_isUnit_det X).mp hX
  calc M * X⁻¹ = X⁻¹ * (X * M) * X⁻¹ := by rw [Matrix.nonsing_inv_mul_cancel_left _ _ hdet]
    _ = X⁻¹ * (M * X) * X⁻¹ := by rw [hcomm]
    _ = X⁻¹ * M := by rw [mul_assoc, Matrix.mul_nonsing_inv_cancel_right _ _ hdet]

/-- Singularity-free identity $A \tilde{P}_{\mathrm{PF}}(kA) = 1 - R_{\mathrm{PF}}(-kA/2)$
(requiring no $A^{-1}$, valid even for singular matrices $A$). -/
theorem mul_rdpPtildePF_eq (p : RDPParams) {k : ℝ} {A : Matrix ι ι ℝ}
    (hb0 : ∀ i, p.b i ≠ 0) (hbinj : Function.Injective p.b)
    (hunit_half : ∀ i, IsUnit (1 + (p.b i / 2 * k) • A)) :
    A * rdpPtildePF p k A = 1 - p.evalNegMatrixPF ((k / 2) • A) := by
  by_cases hk : k = 0
  · subst hk; have hw := sum_weight_eq_one p hb0 hbinj
    have hPF : p.evalNegMatrixPF ((0 / 2 : ℝ) • A) = 1 := by
      rw [RDPParams.evalNegMatrixPF_def]
      simp only [zero_div, zero_smul, smul_zero, add_zero, inv_one, ← Finset.sum_smul, hw,
        one_smul]
    have hPt : rdpPtildePF p 0 A = 0 := by
      rw [rdpPtildePF_def]; exact Finset.sum_eq_zero fun i _ ↦ by
        rw [RDPParams.qCoeff_def, zero_mul, zero_div, neg_zero, zero_smul]
    rw [hPt, hPF, mul_zero, sub_self]
  have hD_det : IsUnit (p.denomNegMatrix ((k / 2) • A)).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (denomNegMatrix_half_isUnit p k A hunit_half)
  rw [rdpPtildePF_eq_Qk_mul_denom_inv p hb0 hbinj hunit_half, ← mul_assoc,
    rdp_half_mul_poly_eq p k A, sub_mul, Matrix.mul_nonsing_inv _ hD_det,
    ← RDPParams.evalNegMatrix_def, evalNegMatrix_half_mul_eq p k A hb0 hbinj hunit_half]

/-- Singularity-free steady-state identity
$A (P_{1,\mathrm{PF}} + 4 P_{2,\mathrm{PF}} + P_{3,\mathrm{PF}})(kA) = 1 - R_{\mathrm{PF}}(-kA)$. -/
theorem mul_rdpP1_add_four_P2_add_P3_eq (p : RDPParams) {k : ℝ} {A : Matrix ι ι ℝ}
    (ha1 : p.a1 = p.alpha - 1) (ha2 : p.a2 = p.beta - p.alpha + 1 / 2)
    (ha3 : p.a3 = p.gamma - p.beta + p.alpha / 2 - 1 / 6)
    (hb0 : ∀ i, p.b i ≠ 0) (hbinj : Function.Injective p.b)
    (hunit_full : ∀ i, IsUnit (1 + (p.b i * k) • A)) :
    A * (rdpP1PF p k A + (4 : ℝ) • rdpP2PF p k A + rdpP3PF p k A) =
      1 - p.evalNegMatrixPF (k • A) := by
  by_cases hk : k = 0
  · subst hk; have hw := sum_weight_eq_one p hb0 hbinj
    have hPF : p.evalNegMatrixPF ((0 : ℝ) • A) = 1 := by
      rw [RDPParams.evalNegMatrixPF_def]
      simp only [zero_smul, smul_zero, add_zero, inv_one, ← Finset.sum_smul, hw, one_smul]
    have hr0 : rdpP1PF p 0 A = 0 := by
      rw [rdpP1PF_def]; exact Finset.sum_eq_zero fun i _ ↦ by
        rw [RDPParams.rCoeff_def, mul_zero, zero_div, zero_smul]
    have hg0 : rdpP2PF p 0 A = 0 := by
      rw [rdpP2PF_def]; exact Finset.sum_eq_zero fun i _ ↦ by
        rw [RDPParams.gCoeff_def, mul_zero, zero_div, zero_smul]
    have hh0 : rdpP3PF p 0 A = 0 := by
      rw [rdpP3PF_def]; exact Finset.sum_eq_zero fun i _ ↦ by
        rw [RDPParams.hCoeff_def, mul_zero, zero_div, zero_smul]
    rw [hr0, hg0, hh0, smul_zero, add_zero, add_zero, hPF, mul_zero, sub_self]
  let M : Matrix ι ι ℝ := k • A
  have hunitM : ∀ i, IsUnit (1 + p.b i • M) := fun i ↦ by
    dsimp [M]; rw [smul_smul]; exact hunit_full i
  have hD_det : IsUnit (p.denomNegMatrix M).det := (Matrix.isUnit_iff_isUnit_det _).mp <| by
    rw [RDPParams.denomNegMatrix_def]
    exact ((hunitM 0).mul (hunitM 1)).mul (hunitM 2) |>.mul (hunitM 3)
  set s₀ := p.p1Coeff1 + 4 * p.l1 + p.m1; set s₁ := p.p1Coeff2 + 4 * p.l2 + p.m2
  set s₂ := p.p1Coeff3 + 4 * p.l3 + p.m3; set s₃ := p.m4
  have hpoly : X * (C s₀ + C s₁ * X + C s₂ * X ^ 2 + C s₃ * X ^ 3) =
      (1 + C p.alpha * X + C p.beta * X ^ 2 + C p.gamma * X ^ 3 + C p.rho * X ^ 4) -
        (1 + C p.a1 * X + C p.a2 * X ^ 2 + C p.a3 * X ^ 3) := by
    refine poly_eq_of_aeval_eq fun x ↦ ?_
    dsimp [s₀, s₁, s₂, s₃]
    rw [RDPParams.p1Coeff1_def, RDPParams.p1Coeff2_def, RDPParams.p1Coeff3_def,
      RDPParams.l1_def, RDPParams.l2_def, RDPParams.l3_def,
      RDPParams.m1_def, RDPParams.m2_def, RDPParams.m3_def, RDPParams.m4_def, ha1, ha2, ha3]
    simp only [eval_mul, eval_add, eval_sub, eval_pow, eval_C, eval_X, eval_one]; ring
  have hmat := congrArg (Polynomial.aeval M) hpoly
  rw [map_mul, aeval_X, aeval_cubic_matrix, map_sub, aeval_denomNeg_matrix,
    aeval_numNeg_matrix] at hmat
  set Qk : Matrix ι ι ℝ := (k * s₀) • 1 + (k * s₁) • M + (k * s₂) • M ^ 2 + (k * s₃) • M ^ 3
  have hQk : M * (s₀ • 1 + s₁ • M + s₂ • M ^ 2 + s₃ • M ^ 3) = A * Qk := by
    dsimp [M, Qk]; rw [smul_mul_assoc, ← mul_smul_comm]
    congr 1; simp only [smul_add, smul_smul, mul_assoc]
  rw [hQk] at hmat
  have hsum_op : rdpP1PF p k A + (4 : ℝ) • rdpP2PF p k A + rdpP3PF p k A =
      Qk * (p.denomNegMatrix M)⁻¹ := by
    rw [RDPParams.denomNegMatrix_def,
      matrix_poly_deg3_mul_denom_inv_eq_sum hb0 hbinj (k * s₀) (k * s₁) (k * s₂) (k * s₃)
        hunitM, rdpP1PF_def, rdpP2PF_def, rdpP3PF_def, Finset.smul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_smul, ← add_smul, ← add_smul]
    congr 1
    · dsimp [s₀, s₁, s₂, s₃]
      rw [RDPParams.rCoeff_def, RDPParams.gCoeff_def, RDPParams.hCoeff_def, pfWeight_def]; ring
    · dsimp [M]; rw [smul_smul]
  rw [hsum_op, ← mul_assoc, hmat, sub_mul, Matrix.mul_nonsing_inv _ hD_det,
    ← RDPParams.evalNegMatrix_def, evalNegMatrix_eq_evalNegMatrixPF p hb0 hbinj hunitM]

private lemma comm_rdpPsum (p : RDPParams) (k : ℝ) (A : Matrix ι ι ℝ)
    (hunit_full : ∀ i, IsUnit (1 + (p.b i * k) • A)) :
    (rdpP1PF p k A + (4 : ℝ) • rdpP2PF p k A + rdpP3PF p k A) * A =
      A * (rdpP1PF p k A + (4 : ℝ) • rdpP2PF p k A + rdpP3PF p k A) := by
  have hcomm_inv : ∀ i : Fin 4, A * (1 + (p.b i * k) • A)⁻¹ = (1 + (p.b i * k) • A)⁻¹ * A :=
    fun i ↦ comm_inv_of_comm (hunit_full i) <| by
      rw [mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc]
  have hcomm_sum : ∀ c : Fin 4 → ℝ, A * (∑ i : Fin 4, c i • (1 + (p.b i * k) • A)⁻¹) =
      (∑ i : Fin 4, c i • (1 + (p.b i * k) • A)⁻¹) * A := fun c ↦ by
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_smul_comm, smul_mul_assoc, hcomm_inv i]
  rw [add_mul, add_mul, smul_mul_assoc, mul_add, mul_add, mul_smul_comm,
    rdpP1PF_def, rdpP2PF_def, rdpP3PF_def, hcomm_sum, hcomm_sum, hcomm_sum]

/-- Invertible-$A$ form of `mul_rdpP1_add_four_P2_add_P3_eq`. -/
theorem rdpP1_add_four_P2_add_P3_eq_inv (p : RDPParams) {k : ℝ} {A : Matrix ι ι ℝ}
    (hord : Polynomial.IsExpRationalOrder p.numPoly p.denomPoly 4)
    (hb0 : ∀ i, p.b i ≠ 0) (hbinj : Function.Injective p.b)
    (hA : IsUnit A) (hunit_full : ∀ i, IsUnit (1 + (p.b i * k) • A)) :
    rdpP1PF p k A + (4 : ℝ) • rdpP2PF p k A + rdpP3PF p k A =
      (1 - p.evalNegMatrixPF (k • A)) * A⁻¹ := by
  obtain ⟨ha1, ha2, ha3, _⟩ := (isExpRationalOrder_four_iff p).mp hord
  have hAdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  have hmul := mul_rdpP1_add_four_P2_add_P3_eq p ha1 ha2 ha3 hb0 hbinj hunit_full
  rw [← comm_rdpPsum p k A hunit_full] at hmul
  calc rdpP1PF p k A + (4 : ℝ) • rdpP2PF p k A + rdpP3PF p k A
      = (rdpP1PF p k A + (4 : ℝ) • rdpP2PF p k A + rdpP3PF p k A) * A * A⁻¹ := by
        rw [Matrix.mul_nonsing_inv_cancel_right _ _ hAdet]
    _ = (1 - p.evalNegMatrixPF (k • A)) * A⁻¹ := by rw [hmul]

end MatrixIdentities

end OperatorIdentities

end Papers.arxiv_2507_01245
