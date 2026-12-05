module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yingcong Li, Davoud Ataee Tarzanagh, Ankit
   Singh Rawat, Maryam Fazel, Samet Oymak, "Gating is Weighting: Understanding Gated Linear
   Attention through In-context Learning", arXiv:2504.04308 (v1),
   https://arxiv.org/abs/2504.04308. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_04308.WpgdStationary

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.ConjSqrt
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Order.Compact
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Topology.Instances.Matrix

/-!
# Preconditioner Convexity, Scaling Invariance, and Existence of Global Minima

This module establishes strict convexity (completing the square) of the WPGD population risk in
the preconditioner `P` for fixed nonzero weight vector `ω`, closed-form optimal-`P` risk values
(both for general `covX.PosDef` and for `covX = 1`), hyperbolic scaling invariance `(t P, t⁻¹ ω)`,
and existence of a global minimizer `(P₀, ω₀)` via compactness of the Euclidean unit sphere,
formalizing the analytic core of `supp/supp_wpgd_unique.tex` of `arXiv:2504.04308v1` under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2504_04308.wpgdRiskPoly_complete_square_P`,
  `Papers.arxiv_2504_04308.wpgdRiskPoly_optP_le`,
  `Papers.arxiv_2504_04308.wpgdRiskPoly_optP_val`,
  `Papers.arxiv_2504_04308.wpgdRiskPoly_optP_identity`: completing the square in `P` and
  closed-form risk at the optimal preconditioner.
* `Papers.arxiv_2504_04308.wpgdRiskPoly_smul_pair`,
  `Papers.arxiv_2504_04308.wpgdRiskPoly_smul_inv`: scaling dependence on `α * β` and hyperbolic
  scaling invariance `(t P, t⁻¹ ω)`.
* `Papers.arxiv_2504_04308.exists_isWpgdGlobalMin`: global minimizer existence via unit-sphere
  compactness and hyperbolic scaling invariance.

## Source correspondence

* Appendix `Optimization landscape of WPGD` (`supp/supp_wpgd_unique.tex`): `eqn:p:opt1`,
  `eqn:ABC`, and existence of a global minimizer of `L_WPGD(P, ω)`.

## Formalization Notes

* In `supp/supp_wpgd_unique.tex`, existence of a global minimizer is justified by invoking
  coercivity of `L(P, ω)`, whereas `L(t P, t⁻¹ ω) = L(P, ω)` is constant along hyperbolic rays
  (`wpgdRiskPoly_smul_inv`). `exists_isWpgdGlobalMin` proves global minimizer existence rigorously
  by minimizing the reduced risk over the compact Euclidean unit sphere `‖ω‖ = 1`.
-/

@[expose] public section

noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal MatrixOrder

namespace Papers.arxiv_2504_04308

/-! ## Strict Convexity in `P`, Scaling Invariance, and Global-Minimum Existence -/

section ConvexityAndExistence

private lemma dotProduct_self_pos {m : ℕ} {x : Fin m → ℝ} (hx : x ≠ 0) : 0 < x ⬝ᵥ x :=
  lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)
    fun h ↦ hx (dotProduct_self_eq_zero.mp h.symm)

private lemma trace_covX_sq_conj_eq {d : ℕ} {covX : Matrix (Fin d) (Fin d) ℝ}
    (hcov : covX.PosSemidef) (Δ : Matrix (Fin d) (Fin d) ℝ) :
    (covX * covX * Δᵀ * covX * Δ).trace =
      ((CFC.sqrt covX * Δ * covX)ᵀ * (CFC.sqrt covX * Δ * covX)).trace := by
  have hsq : CFC.sqrt covX * CFC.sqrt covX = covX := CFC.sqrt_mul_sqrt_self covX hcov.nonneg
  have hsqrt_sym : (CFC.sqrt covX)ᵀ = CFC.sqrt covX :=
    (CFC.sqrt_nonneg covX).posSemidef.isHermitian.isSymm.eq
  have hcov_sym : covXᵀ = covX := hcov.isHermitian.isSymm.eq
  calc
    (covX * covX * Δᵀ * covX * Δ).trace = (covX * (covX * Δᵀ * covX * Δ)).trace := by
        simp only [Matrix.mul_assoc]
    _ = (covX * Δᵀ * covX * Δ * covX).trace := Matrix.trace_mul_comm _ _
    _ = ((CFC.sqrt covX * Δ * covX)ᵀ * (CFC.sqrt covX * Δ * covX)).trace := by
        simp only [Matrix.transpose_mul, hsqrt_sym, hcov_sym, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (CFC.sqrt covX) (CFC.sqrt covX), hsq]

private lemma trace_covX_sq_mul_conj_eq {d : ℕ} {covX A : Matrix (Fin d) (Fin d) ℝ}
    (hcov : covX.PosSemidef) (hA : A.PosSemidef) :
    (covX * covX * A).trace = ((CFC.sqrt A * covX)ᵀ * (CFC.sqrt A * covX)).trace := by
  have hsq : CFC.sqrt A * CFC.sqrt A = A := CFC.sqrt_mul_sqrt_self A hA.nonneg
  have hsqrt_sym : (CFC.sqrt A)ᵀ = CFC.sqrt A :=
    (CFC.sqrt_nonneg A).posSemidef.isHermitian.isSymm.eq
  have hcov_sym : covXᵀ = covX := hcov.isHermitian.isSymm.eq
  calc
    (covX * covX * A).trace = (covX * (covX * A)).trace := by simp only [Matrix.mul_assoc]
    _ = (covX * A * covX).trace := Matrix.trace_mul_comm _ _
    _ = ((CFC.sqrt A * covX)ᵀ * (CFC.sqrt A * covX)).trace := by
        simp only [Matrix.transpose_mul, hsqrt_sym, hcov_sym, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (CFC.sqrt A) (CFC.sqrt A), hsq]

/-- Nonnegativity of `tr(covX Δᵀ covX Δ)` for positive-semidefinite `covX`. -/
theorem trace_covX_mul_transpose_mul_covX_mul_nonneg {d : ℕ} {covX : Matrix (Fin d) (Fin d) ℝ}
    (hcov : covX.PosSemidef) (Δ : Matrix (Fin d) (Fin d) ℝ) :
    0 ≤ (covX * Δᵀ * covX * Δ).trace := by
  rw [trace_mul_transpose_mul_cfcSqrt_conj hcov Δ]
  exact trace_transpose_mul_self_nonneg _

/-- For positive-definite `covX`, `tr(covX Δᵀ covX Δ) = 0` iff `Δ = 0`. -/
theorem trace_covX_mul_transpose_mul_covX_mul_eq_zero_iff {d : ℕ}
    {covX : Matrix (Fin d) (Fin d) ℝ} (hcov : covX.PosDef) (Δ : Matrix (Fin d) (Fin d) ℝ) :
    (covX * Δᵀ * covX * Δ).trace = 0 ↔ Δ = 0 := by
  rw [trace_mul_transpose_mul_cfcSqrt_conj hcov.posSemidef Δ, trace_transpose_mul_self_eq_zero_iff]
  have hunit := cfcSqrt_isUnit hcov
  exact ⟨fun h ↦ hunit.mul_left_cancel
      (hunit.mul_right_cancel (by simpa [Matrix.mul_assoc] using h)),
    fun h ↦ by simp [h]⟩

/-- Nonnegativity of `tr(covX² Δᵀ covX Δ)` for positive-semidefinite `covX`. -/
theorem trace_covX_sq_mul_transpose_mul_covX_mul_nonneg {d : ℕ} {covX : Matrix (Fin d) (Fin d) ℝ}
    (hcov : covX.PosSemidef) (Δ : Matrix (Fin d) (Fin d) ℝ) :
    0 ≤ (covX * covX * Δᵀ * covX * Δ).trace := by
  rw [trace_covX_sq_conj_eq hcov Δ]
  exact trace_transpose_mul_self_nonneg _

/-- For positive-definite `covX`, `tr(covX² Δᵀ covX Δ) = 0` iff `Δ = 0`. -/
theorem trace_covX_sq_mul_transpose_mul_covX_mul_eq_zero_iff {d : ℕ}
    {covX : Matrix (Fin d) (Fin d) ℝ} (hcov : covX.PosDef) (Δ : Matrix (Fin d) (Fin d) ℝ) :
    (covX * covX * Δᵀ * covX * Δ).trace = 0 ↔ Δ = 0 := by
  rw [trace_covX_sq_conj_eq hcov.posSemidef Δ, trace_transpose_mul_self_eq_zero_iff]
  have hunit := cfcSqrt_isUnit hcov
  exact ⟨fun h ↦ hcov.isUnit.mul_right_cancel
      (hunit.mul_left_cancel (by simpa [Matrix.mul_assoc] using h)),
    fun h ↦ by simp [h]⟩

/-- Positive-definiteness of `(M * (ω ⬝ᵥ ω)) • 1 + (ω ⬝ᵥ ω + ω ⬝ᵥ (R *ᵥ ω)) • covX` for `ω ≠ 0`. -/
theorem posDef_R_omega {n d : ℕ} [NeZero d] {covX : Matrix (Fin d) (Fin d) ℝ}
    {R : Matrix (Fin n) (Fin n) ℝ} (hcov : covX.PosDef) (hR : R.PosSemidef) {σ : ℝ}
    {ω : Fin n → ℝ} (hω : ω ≠ 0) :
    let M := covX.trace + σ ^ 2
    ((M * (ω ⬝ᵥ ω)) • (1 : Matrix (Fin d) (Fin d) ℝ) +
      (ω ⬝ᵥ ω + ω ⬝ᵥ (R *ᵥ ω)) • covX).PosDef := by
  have hM : 0 < covX.trace + σ ^ 2 := by linarith [hcov.trace_pos, sq_nonneg σ]
  have hww := dotProduct_self_pos hω
  have hwRw : 0 ≤ ω ⬝ᵥ (R *ᵥ ω) := by
    simpa [star_trivial] using hR.dotProduct_mulVec_nonneg ω
  exact (Matrix.PosDef.one.smul (mul_pos hM hww)).add (hcov.smul (by linarith))

private lemma optP_linear_vanish {n d : ℕ} [NeZero d] {covX : Matrix (Fin d) (Fin d) ℝ}
    {R : Matrix (Fin n) (Fin n) ℝ} (r : Fin n → ℝ) {σ : ℝ}
    (hcov : covX.PosDef) (hR : R.PosSemidef) {ω : Fin n → ℝ} (hω : ω ≠ 0)
    (H : Matrix (Fin d) (Fin d) ℝ) :
    let M := covX.trace + σ ^ 2
    let c₁ := M * (ω ⬝ᵥ ω)
    let c₂ := ω ⬝ᵥ ω + ω ⬝ᵥ (R *ᵥ ω)
    let P_opt := (ω ⬝ᵥ r) • (c₁ • (1 : Matrix (Fin d) (Fin d) ℝ) + c₂ • covX)⁻¹;
    -(ω ⬝ᵥ r) * (covX * covX * H).trace + c₁ * (covX * P_optᵀ * covX * H).trace +
      c₂ * (covX * covX * P_optᵀ * covX * H).trace = 0 := by
  let M := covX.trace + σ ^ 2
  let c₁ := M * (ω ⬝ᵥ ω)
  let c₂ := ω ⬝ᵥ ω + ω ⬝ᵥ (R *ᵥ ω)
  let Rω := c₁ • (1 : Matrix (Fin d) (Fin d) ℝ) + c₂ • covX
  let P_opt := (ω ⬝ᵥ r) • Rω⁻¹
  have hRω := posDef_R_omega hcov hR hω (σ := σ)
  let _ := hRω.isUnit.invertible
  have hRω_sym : Rω⁻¹ᵀ = Rω⁻¹ := hRω.inv.isHermitian.isSymm.eq
  have hPopt_sym : P_optᵀ = P_opt := by
    simp [P_opt, Matrix.transpose_smul, hRω_sym]
  have hsum_mat : -(ω ⬝ᵥ r) • (covX * covX) + c₁ • (covX * P_optᵀ * covX) +
      c₂ • (covX * covX * P_optᵀ * covX) = 0 := by
    rw [hPopt_sym]
    have hRω_mul : Rω * Rω⁻¹ = 1 := Matrix.mul_inv_of_invertible _
    have hlin : -(ω ⬝ᵥ r) • (1 : Matrix (Fin d) (Fin d) ℝ) + Rω * P_opt = 0 := by
      simp [P_opt, hRω_mul]
    calc
      -(ω ⬝ᵥ r) • (covX * covX) + c₁ • (covX * P_opt * covX) +
          c₂ • (covX * covX * P_opt * covX)
          = covX * (-(ω ⬝ᵥ r) • 1 + Rω * P_opt) * covX := by
            simp only [Rω, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
              Matrix.one_mul, Matrix.mul_assoc, add_assoc]
      _ = 0 := by rw [hlin, Matrix.mul_zero, Matrix.zero_mul]
  have htr := congrArg (fun X ↦ (X * H).trace) hsum_mat
  simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.zero_mul, Matrix.trace_add,
    Matrix.trace_smul, Matrix.trace_zero, smul_eq_mul, Matrix.mul_assoc] at htr
  simpa only [M, c₁, c₂, P_opt, Rω, Matrix.mul_assoc] using htr

/-- Completing-the-square identity in `P` for fixed `ω ≠ 0`. -/
theorem wpgdRiskPoly_complete_square_P {n d : ℕ} [NeZero d]
    {covX : Matrix (Fin d) (Fin d) ℝ} {R : Matrix (Fin n) (Fin n) ℝ} (r : Fin n → ℝ) {σ : ℝ}
    (hcov : covX.PosDef) (hR : R.PosSemidef) (P : Matrix (Fin d) (Fin d) ℝ)
    {ω : Fin n → ℝ} (hω : ω ≠ 0) :
    let M := covX.trace + σ ^ 2
    let c₁ := M * (ω ⬝ᵥ ω)
    let c₂ := ω ⬝ᵥ ω + ω ⬝ᵥ (R *ᵥ ω)
    let P_opt := (ω ⬝ᵥ r) • (c₁ • (1 : Matrix (Fin d) (Fin d) ℝ) + c₂ • covX)⁻¹
    wpgdRiskPoly covX R r σ P ω = wpgdRiskPoly covX R r σ P_opt ω +
      c₁ * (covX * (P - P_opt)ᵀ * covX * (P - P_opt)).trace +
      c₂ * (covX * covX * (P - P_opt)ᵀ * covX * (P - P_opt)).trace := by
  let M := covX.trace + σ ^ 2
  let c₁ := M * (ω ⬝ᵥ ω)
  let c₂ := ω ⬝ᵥ ω + ω ⬝ᵥ (R *ᵥ ω)
  let P_opt := (ω ⬝ᵥ r) • (c₁ • (1 : Matrix (Fin d) (Fin d) ℝ) + c₂ • covX)⁻¹
  let Δ := P - P_opt
  have hP : P = P_opt + Δ := (add_sub_cancel P_opt P).symm
  have hcov_sym : covXᵀ = covX := hcov.isHermitian.isSymm.eq
  have hsym1 : (covX * Δᵀ * covX * P_opt).trace = (covX * P_optᵀ * covX * Δ).trace := by
    calc
      (covX * Δᵀ * covX * P_opt).trace = ((covX * Δᵀ * covX * P_opt)ᵀ).trace :=
          (Matrix.trace_transpose _).symm
      _ = (P_optᵀ * covX * Δ * covX).trace := by
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hcov_sym, Matrix.mul_assoc]
      _ = (covX * P_optᵀ * covX * Δ).trace := by
          rw [Matrix.trace_mul_comm (P_optᵀ * covX * Δ) covX]; simp only [Matrix.mul_assoc]
  have hsym2 : (covX * covX * Δᵀ * covX * P_opt).trace =
      (covX * covX * P_optᵀ * covX * Δ).trace := by
    calc
      (covX * covX * Δᵀ * covX * P_opt).trace = ((covX * covX * Δᵀ * covX * P_opt)ᵀ).trace :=
          (Matrix.trace_transpose _).symm
      _ = (P_optᵀ * covX * Δ * (covX * covX)).trace := by
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hcov_sym, Matrix.mul_assoc]
      _ = (covX * covX * P_optᵀ * covX * Δ).trace := by
          rw [Matrix.trace_mul_comm (P_optᵀ * covX * Δ) (covX * covX)]; simp only [Matrix.mul_assoc]
  have hc := optP_linear_vanish r hcov hR hω Δ (σ := σ)
  dsimp only
  rw [hP, wpgdRiskPoly_def, wpgdRiskPoly_def]
  simp only [Matrix.transpose_add, Matrix.mul_add, Matrix.add_mul, Matrix.trace_add, hsym1, hsym2]
  dsimp only [M, c₁, c₂, P_opt, Δ] at hc ⊢
  simp only [add_sub_cancel_left]
  linarith

/-- Strict global optimality in `P` for fixed `ω ≠ 0`. -/
theorem wpgdRiskPoly_optP_le {n d : ℕ} [NeZero d]
    {covX : Matrix (Fin d) (Fin d) ℝ} {R : Matrix (Fin n) (Fin n) ℝ} (r : Fin n → ℝ) {σ : ℝ}
    (hcov : covX.PosDef) (hR : R.PosSemidef) (P : Matrix (Fin d) (Fin d) ℝ)
    {ω : Fin n → ℝ} (hω : ω ≠ 0) :
    let M := covX.trace + σ ^ 2
    let Rω := (M * (ω ⬝ᵥ ω)) • (1 : Matrix (Fin d) (Fin d) ℝ) +
      (ω ⬝ᵥ ω + ω ⬝ᵥ (R *ᵥ ω)) • covX
    let P_opt := (ω ⬝ᵥ r) • Rω⁻¹
    wpgdRiskPoly covX R r σ P_opt ω ≤ wpgdRiskPoly covX R r σ P ω ∧
      (wpgdRiskPoly covX R r σ P ω = wpgdRiskPoly covX R r σ P_opt ω ↔ P = P_opt) := by
  let M := covX.trace + σ ^ 2
  let c₁ := M * (ω ⬝ᵥ ω)
  let c₂ := ω ⬝ᵥ ω + ω ⬝ᵥ (R *ᵥ ω)
  let P_opt := (ω ⬝ᵥ r) • (c₁ • (1 : Matrix (Fin d) (Fin d) ℝ) + c₂ • covX)⁻¹
  have hc1 : 0 < c₁ := mul_pos (by linarith [hcov.trace_pos, sq_nonneg σ]) (dotProduct_self_pos hω)
  have hc2 : 0 < c₂ := by
    have := hR.dotProduct_mulVec_nonneg ω
    simp only [star_trivial] at this
    linarith [dotProduct_self_pos hω]
  have ht1 := trace_covX_mul_transpose_mul_covX_mul_nonneg hcov.posSemidef (P - P_opt)
  have ht2 := trace_covX_sq_mul_transpose_mul_covX_mul_nonneg hcov.posSemidef (P - P_opt)
  have hcomp := wpgdRiskPoly_complete_square_P r hcov hR P hω (σ := σ)
  refine ⟨by linarith [mul_nonneg hc1.le ht1, mul_nonneg hc2.le ht2],
    ⟨fun heq ↦ ?_, fun h ↦ by rw [h]⟩⟩
  have ht1_0 : (covX * (P - P_opt)ᵀ * covX * (P - P_opt)).trace = 0 := by
    nlinarith [mul_nonneg hc1.le ht1, mul_nonneg hc2.le ht2]
  exact sub_eq_zero.mp ((trace_covX_mul_transpose_mul_covX_mul_eq_zero_iff hcov _).mp ht1_0)

/-- Value of `wpgdRiskPoly` at the optimal preconditioner `P_opt(ω)` for `ω ≠ 0`. -/
theorem wpgdRiskPoly_optP_val {n d : ℕ} [NeZero d]
    {covX : Matrix (Fin d) (Fin d) ℝ} {R : Matrix (Fin n) (Fin n) ℝ} (r : Fin n → ℝ) {σ : ℝ}
    (hcov : covX.PosDef) (hR : R.PosSemidef) {ω : Fin n → ℝ} (hω : ω ≠ 0) :
    let M := covX.trace + σ ^ 2
    let Rω := (M * (ω ⬝ᵥ ω)) • (1 : Matrix (Fin d) (Fin d) ℝ) +
      (ω ⬝ᵥ ω + ω ⬝ᵥ (R *ᵥ ω)) • covX
    let P_opt := (ω ⬝ᵥ r) • Rω⁻¹
    wpgdRiskPoly covX R r σ P_opt ω = M - (ω ⬝ᵥ r) ^ 2 * (covX * covX * Rω⁻¹).trace := by
  let M := covX.trace + σ ^ 2
  let Rω := (M * (ω ⬝ᵥ ω)) • (1 : Matrix (Fin d) (Fin d) ℝ) +
    (ω ⬝ᵥ ω + ω ⬝ᵥ (R *ᵥ ω)) • covX
  let P_opt := (ω ⬝ᵥ r) • Rω⁻¹
  have hc := optP_linear_vanish r hcov hR hω P_opt (σ := σ)
  have hPopt_tr : (covX * covX * P_opt).trace = (ω ⬝ᵥ r) * (covX * covX * Rω⁻¹).trace := by
    simp only [P_opt, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Matrix.mul_assoc]
  dsimp only
  rw [wpgdRiskPoly_def]
  dsimp only [M, P_opt, Rω] at hc hPopt_tr ⊢
  rw [hPopt_tr] at hc ⊢
  ring_nf at hc ⊢
  linarith

/-- Closed-form optimal risk in `P` when `covX = 1` and `ω ≠ 0`, plus lower bound for all `P`. -/
theorem wpgdRiskPoly_optP_identity {n d : ℕ} [NeZero d]
    {R : Matrix (Fin n) (Fin n) ℝ} (r : Fin n → ℝ) (σ : ℝ)
    (hR : R.PosSemidef) (P : Matrix (Fin d) (Fin d) ℝ) {ω : Fin n → ℝ} (hω : ω ≠ 0) :
    let denom := (d + σ ^ 2 + 1) * (ω ⬝ᵥ ω) + ω ⬝ᵥ (R *ᵥ ω)
    let P_opt := ((ω ⬝ᵥ r) / denom) • (1 : Matrix (Fin d) (Fin d) ℝ)
    wpgdRiskPoly (1 : Matrix (Fin d) (Fin d) ℝ) R r σ P_opt ω =
        d + σ ^ 2 - d * (ω ⬝ᵥ r) ^ 2 / denom ∧
      d + σ ^ 2 - d * (ω ⬝ᵥ r) ^ 2 / denom ≤
        wpgdRiskPoly (1 : Matrix (Fin d) (Fin d) ℝ) R r σ P ω := by
  have hww := dotProduct_self_pos hω
  have hwRw : 0 ≤ ω ⬝ᵥ (R *ᵥ ω) := by simpa [star_trivial] using hR.dotProduct_mulVec_nonneg ω
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  let denom := (d + σ ^ 2 + 1) * (ω ⬝ᵥ ω) + ω ⬝ᵥ (R *ᵥ ω)
  have hdenom_pos : 0 < denom := by nlinarith [sq_nonneg σ]
  have hRω_eq : (((1 : Matrix (Fin d) (Fin d) ℝ).trace + σ ^ 2) * (ω ⬝ᵥ ω)) •
      (1 : Matrix (Fin d) (Fin d) ℝ) + (ω ⬝ᵥ ω + ω ⬝ᵥ (R *ᵥ ω)) •
      (1 : Matrix (Fin d) (Fin d) ℝ) = denom • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    rw [← add_smul]; congr 1
    simp only [Matrix.trace_one, Fintype.card_fin]; dsimp only [denom]; ring
  have hinv_eq : (denom • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ =
      denom⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ hdenom_pos.ne',
      one_smul]
  have hPopt_eq : (ω ⬝ᵥ r) • ((((1 : Matrix (Fin d) (Fin d) ℝ).trace + σ ^ 2) * (ω ⬝ᵥ ω)) •
      (1 : Matrix (Fin d) (Fin d) ℝ) + (ω ⬝ᵥ ω + ω ⬝ᵥ (R *ᵥ ω)) •
      (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ =
      ((ω ⬝ᵥ r) / denom) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    rw [hRω_eq, hinv_eq, smul_smul, div_eq_mul_inv]
  have hval := wpgdRiskPoly_optP_val r (covX := (1 : Matrix (Fin d) (Fin d) ℝ))
    Matrix.PosDef.one hR hω (σ := σ)
  have hle := (wpgdRiskPoly_optP_le r (covX := (1 : Matrix (Fin d) (Fin d) ℝ))
    Matrix.PosDef.one hR P hω (σ := σ)).1
  dsimp only at hval hle
  rw [hPopt_eq] at hval hle
  have htr : ((1 : Matrix (Fin d) (Fin d) ℝ) * 1 *
      ((((1 : Matrix (Fin d) (Fin d) ℝ).trace + σ ^ 2) * (ω ⬝ᵥ ω)) • 1 +
      (ω ⬝ᵥ ω + ω ⬝ᵥ (R *ᵥ ω)) • 1)⁻¹).trace = d / denom := by
    rw [hRω_eq, hinv_eq, Matrix.one_mul, Matrix.one_mul, Matrix.trace_smul, Matrix.trace_one,
      Fintype.card_fin, smul_eq_mul, div_eq_mul_inv, mul_comm]
  rw [htr, Matrix.trace_one, Fintype.card_fin] at hval
  have hval' : wpgdRiskPoly (1 : Matrix (Fin d) (Fin d) ℝ) R r σ
      (((ω ⬝ᵥ r) / denom) • (1 : Matrix (Fin d) (Fin d) ℝ)) ω =
      d + σ ^ 2 - d * (ω ⬝ᵥ r) ^ 2 / denom := by
    rw [hval]; ring
  exact ⟨hval', hval' ▸ hle⟩

/-- Scaling invariance of `wpgdRiskPoly` under `(α • P, β • ω)` depending only on `α * β`. -/
theorem wpgdRiskPoly_smul_pair {n d : ℕ} (covX : Matrix (Fin d) (Fin d) ℝ)
    (R : Matrix (Fin n) (Fin n) ℝ) (r : Fin n → ℝ) (σ α β : ℝ)
    (P : Matrix (Fin d) (Fin d) ℝ) (ω : Fin n → ℝ) :
    wpgdRiskPoly covX R r σ (α • P) (β • ω) =
      (covX.trace + σ ^ 2) - 2 * (α * β) * (covX * covX * P).trace * (ω ⬝ᵥ r) +
        (α * β) ^ 2 * ((covX.trace + σ ^ 2) * (ω ⬝ᵥ ω) * (covX * Pᵀ * covX * P).trace +
          (ω ⬝ᵥ ω + ω ⬝ᵥ (R *ᵥ ω)) * (covX * covX * Pᵀ * covX * P).trace) := by
  rw [wpgdRiskPoly_def]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.transpose_smul, Matrix.trace_smul,
    smul_dotProduct, dotProduct_smul, Matrix.mulVec_smul, smul_eq_mul]
  ring

/-- Hyperbolic scaling invariance `wpgdRiskPoly ... (t • P) (t⁻¹ • ω) = wpgdRiskPoly ... P ω`. -/
theorem wpgdRiskPoly_smul_inv {n d : ℕ} (covX : Matrix (Fin d) (Fin d) ℝ)
    (R : Matrix (Fin n) (Fin n) ℝ) (r : Fin n → ℝ) (σ : ℝ) {t : ℝ} (ht : t ≠ 0)
    (P : Matrix (Fin d) (Fin d) ℝ) (ω : Fin n → ℝ) :
    wpgdRiskPoly covX R r σ (t • P) (t⁻¹ • ω) = wpgdRiskPoly covX R r σ P ω := by
  rw [wpgdRiskPoly_smul_pair, mul_inv_cancel₀ ht, one_pow, wpgdRiskPoly_def]; ring

/-- Value of `wpgdRiskPoly` at `ω = 0`. -/
@[simp]
theorem wpgdRiskPoly_zero_right {n d : ℕ} (covX : Matrix (Fin d) (Fin d) ℝ)
    (R : Matrix (Fin n) (Fin n) ℝ) (r : Fin n → ℝ) (σ : ℝ) (P : Matrix (Fin d) (Fin d) ℝ) :
    wpgdRiskPoly covX R r σ P 0 = covX.trace + σ ^ 2 := by simp [wpgdRiskPoly_def]

/-- Value of `wpgdRiskPoly` at `P = 0`. -/
@[simp]
theorem wpgdRiskPoly_zero_left {n d : ℕ} (covX : Matrix (Fin d) (Fin d) ℝ)
    (R : Matrix (Fin n) (Fin n) ℝ) (r : Fin n → ℝ) (σ : ℝ) (ω : Fin n → ℝ) :
    wpgdRiskPoly covX R r σ 0 ω = covX.trace + σ ^ 2 := by simp [wpgdRiskPoly_def]

/-- Nonnegativity of `tr(covX² A)` for positive-semidefinite `covX, A`. -/
theorem trace_covX_sq_mul_posDef_nonneg {d : ℕ} {covX A : Matrix (Fin d) (Fin d) ℝ}
    (hcov : covX.PosSemidef) (hA : A.PosSemidef) :
    0 ≤ (covX * covX * A).trace := by
  rw [trace_covX_sq_mul_conj_eq hcov hA]
  exact trace_transpose_mul_self_nonneg _

/-- Strict positivity of `tr(covX² A)` when `d > 0` and `covX, A` are positive definite. -/
theorem trace_covX_sq_mul_posDef_pos {d : ℕ} [NeZero d]
    {covX A : Matrix (Fin d) (Fin d) ℝ} (hcov : covX.PosDef) (hA : A.PosDef) :
    0 < (covX * covX * A).trace := by
  refine lt_of_le_of_ne (trace_covX_sq_mul_posDef_nonneg hcov.posSemidef hA.posSemidef) fun h0 ↦ ?_
  rw [trace_covX_sq_mul_conj_eq hcov.posSemidef hA.posSemidef] at h0
  symm at h0
  rw [trace_transpose_mul_self_eq_zero_iff] at h0
  have hcov0 : covX = 0 := (cfcSqrt_isUnit hA).mul_left_cancel (by simpa using h0)
  have htr0 := hcov.trace_pos
  simp [hcov0] at htr0

/-- Continuity of `wpgdRiskPoly covX R r σ` on `Matrix (Fin d) (Fin d) ℝ × (Fin n → ℝ)`. -/
theorem continuous_wpgdRiskPoly {n d : ℕ} (covX : Matrix (Fin d) (Fin d) ℝ)
    (R : Matrix (Fin n) (Fin n) ℝ) (r : Fin n → ℝ) (σ : ℝ) :
    Continuous (fun p : Matrix (Fin d) (Fin d) ℝ × (Fin n → ℝ) ↦
      wpgdRiskPoly covX R r σ p.1 p.2) := by
  let M := covX.trace + σ ^ 2
  have hdot : ∀ {α : Type} [TopologicalSpace α] {f g : α → Fin n → ℝ},
      Continuous f → Continuous g → Continuous (fun x ↦ f x ⬝ᵥ g x) := by
    intro α _ f g hf hg
    change Continuous (fun x ↦ ∑ i, f x i * g x i); fun_prop
  have hmv : Continuous (fun u : Fin n → ℝ ↦ R *ᵥ u) := continuous_pi_iff.mpr fun i ↦ by
    change Continuous (fun u : Fin n → ℝ ↦ ∑ j, R i j * u j); fun_prop
  have htr : ∀ {α : Type} [TopologicalSpace α] {f : α → Matrix (Fin d) (Fin d) ℝ},
      Continuous f → Continuous (fun x ↦ (f x).trace) := by
    intro α _ f hf
    change Continuous (fun x ↦ ∑ i, f x i i); fun_prop
  have h1 : Continuous (fun p : Matrix (Fin d) (Fin d) ℝ × (Fin n → ℝ) ↦
      (covX * covX * p.1).trace * (p.2 ⬝ᵥ r)) :=
    (htr (continuous_const.mul continuous_fst)).mul (hdot continuous_snd continuous_const)
  have h2 : Continuous (fun p : Matrix (Fin d) (Fin d) ℝ × (Fin n → ℝ) ↦
      M * (p.2 ⬝ᵥ p.2) * (covX * p.1ᵀ * covX * p.1).trace) :=
    (continuous_const.mul (hdot continuous_snd continuous_snd)).mul
      (htr (((continuous_const.mul continuous_fst.matrix_transpose).mul continuous_const).mul
        continuous_fst))
  have h3 : Continuous (fun p : Matrix (Fin d) (Fin d) ℝ × (Fin n → ℝ) ↦
      (p.2 ⬝ᵥ p.2 + p.2 ⬝ᵥ (R *ᵥ p.2)) * (covX * covX * p.1ᵀ * covX * p.1).trace) :=
    ((hdot continuous_snd continuous_snd).add (hdot continuous_snd (hmv.comp continuous_snd))).mul
      (htr (((continuous_const.mul continuous_fst.matrix_transpose).mul continuous_const).mul
        continuous_fst))
  have heq : (fun p : Matrix (Fin d) (Fin d) ℝ × (Fin n → ℝ) ↦ wpgdRiskPoly covX R r σ p.1 p.2) =
      fun p ↦ M - 2 * ((covX * covX * p.1).trace * (p.2 ⬝ᵥ r)) +
        M * (p.2 ⬝ᵥ p.2) * (covX * p.1ᵀ * covX * p.1).trace +
        (p.2 ⬝ᵥ p.2 + p.2 ⬝ᵥ (R *ᵥ p.2)) * (covX * covX * p.1ᵀ * covX * p.1).trace := by
    ext p; rw [wpgdRiskPoly_def]; dsimp only [M]; ring
  rw [heq]
  exact ((continuous_const.sub (continuous_const.mul h1)).add h2).add h3

/-- Existence of a global minimizer `(P₀, ω₀)` for `wpgdRisk S` via compactness of the unit sphere
in `ℝⁿ` and hyperbolic scaling invariance `(t P, t⁻¹ ω)`. -/
theorem exists_isWpgdGlobalMin {n d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {S : MultitaskSpace n d Ω} (hS : IsMultitaskLaw S) :
    ∃ P₀ ω₀, IsWpgdGlobalMin S P₀ ω₀ := by
  have : NeZero d := ⟨hS.correlatedTask.pos_d.ne'⟩
  have : NeZero n := ⟨hS.pos_n.ne'⟩
  let covX := S.covX; let R := S.taskCorrMat; let r := S.taskCorrVec; let σ := S.noiseStd
  let M := covX.trace + σ ^ 2
  have hcov := hS.covX_posDef; have hR := hS.correlatedTask.taskCorrMat_posSemidef
  let Rmat : (Fin n → ℝ) → Matrix (Fin d) (Fin d) ℝ := fun u ↦
    (M * (u ⬝ᵥ u)) • (1 : Matrix (Fin d) (Fin d) ℝ) + (u ⬝ᵥ u + u ⬝ᵥ (R *ᵥ u)) • covX
  let Popt : (Fin n → ℝ) → Matrix (Fin d) (Fin d) ℝ := fun u ↦ (u ⬝ᵥ r) • (Rmat u)⁻¹
  let Φ : EuclideanSpace ℝ (Fin n) → ℝ := fun u ↦ wpgdRiskPoly covX R r σ (Popt u.ofLp) u.ofLp
  let K : Set (EuclideanSpace ℝ (Fin n)) := Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1
  have hK_ne : K.Nonempty := ⟨WithLp.toLp 2 (Pi.single 0 1), by
    rw [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq]
    simp [Pi.single_apply]⟩
  have hdot : ∀ {α : Type} [TopologicalSpace α] {f g : α → Fin n → ℝ},
      Continuous f → Continuous g → Continuous (fun x ↦ f x ⬝ᵥ g x) := by
    intro α _ f g hf hg
    change Continuous (fun x ↦ ∑ i, f x i * g x i); fun_prop
  have hmv : Continuous (fun u : Fin n → ℝ ↦ R *ᵥ u) := continuous_pi_iff.mpr fun i ↦ by
    change Continuous (fun u : Fin n → ℝ ↦ ∑ j, R i j * u j); fun_prop
  have hRmat_cont : Continuous Rmat :=
    (Continuous.smul (Continuous.mul continuous_const
      (hdot (α := Fin n → ℝ) continuous_id continuous_id)) continuous_const).add
      (Continuous.smul ((hdot (α := Fin n → ℝ) continuous_id continuous_id).add
        (hdot (α := Fin n → ℝ) continuous_id hmv)) continuous_const)
  have hofLp_cont : Continuous (WithLp.ofLp : EuclideanSpace ℝ (Fin n) → (Fin n → ℝ)) :=
    PiLp.continuous_ofLp 2 (fun _ : Fin n ↦ ℝ)
  have hpoly_cont := continuous_wpgdRiskPoly covX R r σ
  have hΦ_cont : ContinuousOn Φ K := fun u hu ↦ by
    have hu_ne : u.ofLp ≠ 0 := fun h0 ↦ by
      have : ‖u‖ = 0 := by rw [EuclideanSpace.norm_eq]; simp [h0]
      rw [Metric.mem_sphere, dist_zero_right] at hu; linarith
    have hR_at : ContinuousAt (fun y : EuclideanSpace ℝ (Fin n) ↦ Rmat y.ofLp) u :=
      (hRmat_cont.comp hofLp_cont).continuousAt
    have hinv_cont : ContinuousAt (fun y : EuclideanSpace ℝ (Fin n) ↦ (Rmat y.ofLp)⁻¹) u :=
      ContinuousAt.matrix_inv hR_at (posDef_R_omega hcov hR hu_ne).det_pos.ne'
    have hPopt_cont : ContinuousAt (fun y : EuclideanSpace ℝ (Fin n) ↦ Popt y.ofLp) u :=
      (hdot hofLp_cont continuous_const).continuousAt.smul hinv_cont
    have ht : ContinuousAt ((fun p : Matrix (Fin d) (Fin d) ℝ × (Fin n → ℝ) ↦
        wpgdRiskPoly covX R r σ p.1 p.2) ∘
        (fun c : EuclideanSpace ℝ (Fin n) ↦ (Popt c.ofLp, c.ofLp))) u :=
      Filter.Tendsto.comp (hpoly_cont.continuousAt (x := (Popt u.ofLp, u.ofLp)))
        (hPopt_cont.prodMk_nhds (hofLp_cont.continuousAt (x := u)))
    exact ht.continuousWithinAt.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl) rfl
  obtain ⟨u₀, hu₀_mem, hu₀_min⟩ :=
    (isCompact_sphere (0 : EuclideanSpace ℝ (Fin n)) 1).exists_isMinOn hK_ne hΦ_cont
  have hu₀_ne : u₀.ofLp ≠ 0 := fun h0 ↦ by
    have : ‖u₀‖ = 0 := by rw [EuclideanSpace.norm_eq]; simp [h0]
    rw [Metric.mem_sphere, dist_zero_right] at hu₀_mem; linarith
  refine ⟨Popt u₀.ofLp, u₀.ofLp, fun P' ω' ↦ ?_⟩
  rw [wpgdRisk_eq_wpgdRiskPoly hS, wpgdRisk_eq_wpgdRiskPoly hS]
  by_cases hω' : ω' = 0
  · subst hω'; rw [wpgdRiskPoly_zero_right]
    have hval := wpgdRiskPoly_optP_val r hcov hR hu₀_ne (σ := σ)
    have htr_nn := trace_covX_sq_mul_posDef_nonneg hcov.posSemidef
      (posDef_R_omega hcov hR hu₀_ne (σ := σ)).inv.posSemidef
    have hsq_nn := mul_nonneg (sq_nonneg (u₀.ofLp ⬝ᵥ r)) htr_nn
    dsimp only [Popt, Rmat, M] at hval ⊢; linarith
  · let wE : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 ω'
    have hw_pos : 0 < ‖wE‖ := norm_pos_iff.mpr fun h0 ↦ hω' (congrArg WithLp.ofLp h0)
    let t := ‖wE‖; let u' := t⁻¹ • wE
    have hu'_mem : u' ∈ K := by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hw_pos), inv_mul_cancel₀ hw_pos.ne']
    have hu'_ne : u'.ofLp ≠ 0 := fun h0 ↦ by
      have : ‖u'‖ = 0 := by rw [EuclideanSpace.norm_eq]; simp [h0]
      rw [Metric.mem_sphere, dist_zero_right] at hu'_mem; linarith
    have h3 : wpgdRiskPoly covX R r σ (t • P') u'.ofLp = wpgdRiskPoly covX R r σ P' ω' :=
      wpgdRiskPoly_smul_inv covX R r σ hw_pos.ne' P' ω'
    exact (hu₀_min hu'_mem).trans
      ((wpgdRiskPoly_optP_le r hcov hR (t • P') hu'_ne (σ := σ)).1.trans_eq h3)

end ConvexityAndExistence

end Papers.arxiv_2504_04308
