module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arnab Bhattacharyya, Weiming Feng, Piyush
   Srivastava, "Approximating the Total Variation Distance between Gaussians", arXiv:2503.11099
   (v1), https://arxiv.org/abs/2503.11099v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_11099.ApproximateDiagonalization
public import Papers.arxiv_2503_11099.DiscreteProductDet
public import Papers.arxiv_2503_11099.DiscreteProductIS
public import Papers.arxiv_2503_11099.GaussianDiscretization
public import Papers.arxiv_2503_11099.GaussianTVBounds
public import Papers.arxiv_2503_11099.MainExactAlg
public import Papers.arxiv_2503_11099.Preliminaries
public import Papers.arxiv_2503_11099.SpectralAndKLBounds

import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Bit-Complexity Multivariate Gaussian TV Algorithm and Joint Non-Vacuity Witness

Complete deterministic polynomial-time algorithm using approximate matrix diagonalization
(`\label{sec:algor-with-appr}`, combining `\label{thm:error}` and `\label{lem:TVlower}`), together
with joint non-vacuity witnesses instantiating `multGaussianTVDetProg_spec`,
`multGaussianTVRandProg_spec`, and `approxDiagMultGaussianTVDetProg_spec` simultaneously on
non-diagonal rank-2 rational positive-definite covariances from `arXiv:2503.11099v1`
(*Approximating the Total Variation Distance between Gaussians* by Arnab Bhattacharyya, Weiming
Feng, and Piyush Srivastava). The exact-diagonalization algorithms are formalized in `MainExactAlg`.

## Main declarations

* `approxDiagMultGaussianTVDetProg`, `approxDiagMultGaussianTVDetProg_spec`,
  `approxDiagMultGaussianTVDetProg_bit_spec`: zero-exact-diagonalization deterministic algorithm,
  polynomial runtime guarantee, and rational bit-length preservation.
* `exists_nondiag_multGaussianTV_witness`: joint non-vacuity witness on non-diagonal rank-2 rational
  positive-definite covariances verifying all hypotheses of `multGaussianTVDetProg_spec`,
  `multGaussianTVRandProg_spec`, and `approxDiagMultGaussianTVDetProg_spec`.

## Source correspondence

* `arXiv:2503.11099v1` (`ms.tex`), Section 1.1 (`Our Contribution`, lines 178–231):
  `\label{prob:TV}`, `\label{thm-gauss-rand}` (in `MainExactAlg`).
* Appendix B (`sec:algor-with-appr`, lines 1415–1451): `approxDiagMultGaussianTVDetProg`,
  `approxDiagMultGaussianTVDetProg_spec`, `approxDiagMultGaussianTVDetProg_bit_spec`.

## Formalization notes

* `approxDiagMultGaussianTVDetProg_spec` relies on the repaired KL–Pinsker bounds proved in
  `SpectralAndKLBounds` and `ApproximateDiagonalization`; see `Papers/arxiv_2503_11099/README.md`
  (`## Formalization Notes`).
-/

public section

noncomputable section

open scoped ENNReal NNReal Real Matrix MatrixOrder RealInnerProductSpace
open scoped Matrix.Norms.L2Operator
open MeasureTheory ProbabilityTheory Real Set

namespace Papers.arxiv_2503_11099

/-! ### 1. Bit-Complexity Algorithm with Approximate Diagonalization (`sec:algor-with-appr`) -/

section ApproxDiagMainTheorem

private lemma mul_rel_approx_three_with_diag {D D_diag D₁ z ε : ℝ} (hD : 0 ≤ D)
    (hε0 : 0 < ε) (hε1 : ε < 1) (h0 : |D - D_diag| ≤ (ε / 100) * D)
    (h₁ : |D₁ - D_diag| ≤ (ε / 6) * D_diag)
    (h₂ : (1 - ε / 2) * D₁ ≤ z ∧ z ≤ (1 + ε / 2) * D₁) :
    (1 - ε) * D ≤ z ∧ z ≤ (1 + ε) * D := by
  have hdiag_lo : (1 - ε / 100) * D ≤ D_diag := by linarith [(abs_le.mp h0).2]
  have hdiag_hi : D_diag ≤ (1 + ε / 100) * D := by linarith [(abs_le.mp h0).1]
  have h1_lo : (1 - ε / 6) * D_diag ≤ D₁ := by linarith [(abs_le.mp h₁).1]
  have h1_hi : D₁ ≤ (1 + ε / 6) * D_diag := by linarith [(abs_le.mp h₁).2]
  have hD₁_lo : (1 - ε / 6) * ((1 - ε / 100) * D) ≤ D₁ :=
    (mul_le_mul_of_nonneg_left hdiag_lo (by linarith)).trans h1_lo
  have hD₁_hi : D₁ ≤ (1 + ε / 6) * ((1 + ε / 100) * D) :=
    h1_hi.trans (mul_le_mul_of_nonneg_left hdiag_hi (by linarith))
  have hz_lo : (1 - ε / 2) * ((1 - ε / 6) * ((1 - ε / 100) * D)) ≤ z :=
    (mul_le_mul_of_nonneg_left hD₁_lo (by linarith)).trans h₂.1
  have hz_hi : z ≤ (1 + ε / 2) * ((1 + ε / 6) * ((1 + ε / 100) * D)) :=
    h₂.2.trans (mul_le_mul_of_nonneg_left hD₁_hi (by linarith))
  have hsq : ε ^ 2 * D ≤ ε * D := mul_le_mul_of_nonneg_right (by nlinarith) hD
  have hcu : ε ^ 3 * D ≤ ε * D := mul_le_mul_of_nonneg_right (by nlinarith) hD
  constructor <;> nlinarith

/-- Zero-exact-diagonalization deterministic Real-RAM algorithm solving `\multnormtv{}` given
approximate diagonalization outputs `(s₂, Q₂)` of `S₂` and `(s₁, Q₁)` of
`approxTransformedCov S₁ s₂ Q₂` (`\label{sec:algor-with-appr}`, `ms.tex:1415–1451`). -/
def approxDiagMultGaussianTVDetProg {n : ℕ} (μ₁ μ₂ s₂ : Fin n → ℚ)
    (Q₂ : Matrix (Fin n) (Fin n) ℚ) (s₁ : Fin n → ℚ) (Q₁ : Matrix (Fin n) (Fin n) ℚ)
    (ε : ℝ) : RealRAMProg ℝ :=
  (approxDiagStage2Prog (fun i ↦ (μ₁ i : ℝ)) (fun i ↦ (μ₂ i : ℝ))
    (fun i ↦ (s₂ i : ℝ)) (Q₂.map (Rat.cast : ℚ → ℝ)) (fun i ↦ (s₁ i : ℝ))
    (Q₁.map (Rat.cast : ℚ → ℝ))).bind fun (μ_out, S_out) ↦
    (diagGaussianReductionProg μ_out (fun i ↦ S_out i i) (ε / 2)).bind fun ⟨_, p, q⟩ ↦
      disProdTVDetProg p q (ε / 2)

private lemma log_M_bound_approx {n : ℕ} (hn : 1 ≤ n) {ε Δ M : ℝ}
    (hε₀ : 0 < ε) (hε₁ : ε < 1) (hΔ₀ : 0 < Δ) (hΔ₁ : Δ ≤ 1) (hM1 : 1 ≤ M)
    (hM_le : M ≤ 400000 * ((n : ℝ) / ε) * Real.log (8 * (n : ℝ) / (ε * Δ))) :
    Real.log M ≤ 9 * (Real.log (8 * (n : ℝ) / ε) + Real.log (Real.log (8 / Δ))) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  set u := Real.log (8 * (n : ℝ) / ε)
  set v := Real.log (8 / Δ)
  have hu_ge : 2 ≤ u := by
    have h8 : (8 : ℝ) ≤ 8 * (n : ℝ) / ε := by rw [le_div_iff₀ hε₀]; nlinarith
    exact log_eight_ge_two.trans (Real.log_le_log (by norm_num) h8)
  have hv_ge : 2 ≤ v := by
    have h8 : (8 : ℝ) ≤ 8 / Δ := (le_div_iff₀ hΔ₀).mpr (by linarith)
    exact log_eight_ge_two.trans (Real.log_le_log (by norm_num) h8)
  have hlogv_pos : 0 < Real.log v := Real.log_pos (by linarith)
  have hlog_uv : Real.log (8 * (n : ℝ) / (ε * Δ)) ≤ u + v := by
    have hmul_le : 8 * (n : ℝ) / (ε * Δ) ≤ (8 * (n : ℝ) / ε) * (8 / Δ) := by
      rw [show (8 * (n : ℝ) / ε) * (8 / Δ) = 64 * (n : ℝ) / (ε * Δ) by ring]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    exact (Real.log_le_log (by positivity) hmul_le).trans_eq
      (Real.log_mul (by positivity) (by positivity))
  have huv_prod : u + v ≤ u * v := by nlinarith
  have hpos_inner : 0 < Real.log (8 * (n : ℝ) / (ε * Δ)) := by
    have h8 : (8 : ℝ) ≤ 8 * (n : ℝ) / (ε * Δ) := by
      rw [le_div_iff₀ (by positivity)]
      have : ε * Δ ≤ 1 := by nlinarith
      nlinarith
    exact lt_of_lt_of_le (by norm_num) (log_eight_ge_two.trans (Real.log_le_log (by norm_num) h8))
  have hlog_log : Real.log (Real.log (8 * (n : ℝ) / (ε * Δ))) ≤ u + Real.log v := by
    have hle1 : Real.log (Real.log (8 * (n : ℝ) / (ε * Δ))) ≤ Real.log (u * v) :=
      Real.log_le_log hpos_inner (hlog_uv.trans huv_prod)
    rw [Real.log_mul (by linarith) (by linarith)] at hle1
    have hlogu : Real.log u ≤ u :=
      (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
    linarith
  have hlog400k : Real.log 400000 ≤ 14 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have he : (27 / 10 : ℝ) ≤ Real.exp 1 :=
      le_of_lt (lt_of_le_of_lt (by norm_num) Real.exp_one_gt_d9)
    have hpow : (400000 : ℝ) ≤ (27 / 10 : ℝ) ^ 14 := by norm_num
    have hexp14 : (Real.exp 1) ^ 14 = Real.exp 14 := by rw [← Real.exp_nat_mul]; norm_num
    exact hpow.trans ((pow_le_pow_left₀ (by norm_num) he 14).trans_eq hexp14)
  have hlog_neps : Real.log ((n : ℝ) / ε) ≤ u :=
    Real.log_le_log (by positivity) (div_le_div_of_nonneg_right (by linarith) hε₀.le)
  have hlogM_le : Real.log M ≤
      Real.log 400000 + Real.log ((n : ℝ) / ε) +
        Real.log (Real.log (8 * (n : ℝ) / (ε * Δ))) := by
    refine (Real.log_le_log (by linarith) hM_le).trans_eq ?_
    rw [Real.log_mul (by positivity) hpos_inner.ne', Real.log_mul (by norm_num) (by positivity)]
  linarith

private lemma n3_le_approx_complexity {n : ℕ} (hn : 1 ≤ n) {ε Δ : ℝ}
    (hε₀ : 0 < ε) (hε₁ : ε < 1) (hΔ₀ : 0 < Δ) (hΔ₁ : Δ ≤ 1) :
    (n : ℝ) ^ 3 ≤ (((n : ℝ) ^ 3 / ε ^ 2) *
      (Real.log (8 * (n : ℝ) / (ε * Δ))) ^ 2 *
      (Real.log (8 * (n : ℝ) / ε) + Real.log (Real.log (8 / Δ)))) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hlog1 : 2 ≤ Real.log (8 * (n : ℝ) / (ε * Δ)) := by
    have h8 : (8 : ℝ) ≤ 8 * (n : ℝ) / (ε * Δ) := by
      rw [le_div_iff₀ (by positivity)]
      have : ε * Δ ≤ 1 := by nlinarith
      nlinarith
    exact log_eight_ge_two.trans (Real.log_le_log (by norm_num) h8)
  have hlog2 : 2 ≤ Real.log (8 * (n : ℝ) / ε) := by
    have h8 : (8 : ℝ) ≤ 8 * (n : ℝ) / ε := by rw [le_div_iff₀ hε₀]; nlinarith
    exact log_eight_ge_two.trans (Real.log_le_log (by norm_num) h8)
  have hv_ge : 2 ≤ Real.log (8 / Δ) := by
    have h8 : (8 : ℝ) ≤ 8 / Δ := (le_div_iff₀ hΔ₀).mpr (by linarith)
    exact log_eight_ge_two.trans (Real.log_le_log (by norm_num) h8)
  have hlogv : 0 < Real.log (Real.log (8 / Δ)) := Real.log_pos (by linarith)
  have hinv_eps2 : (1 : ℝ) ≤ 1 / ε ^ 2 := by
    rw [one_le_div (sq_pos_of_pos hε₀)]; nlinarith
  have hfac : 1 ≤ (Real.log (8 * (n : ℝ) / (ε * Δ))) ^ 2 *
      (Real.log (8 * (n : ℝ) / ε) + Real.log (Real.log (8 / Δ))) := by nlinarith
  have hn3_nn : (0 : ℝ) ≤ (n : ℝ) ^ 3 := by positivity
  calc (n : ℝ) ^ 3 = (n : ℝ) ^ 3 * 1 := (mul_one _).symm
    _ ≤ (n : ℝ) ^ 3 * (1 / ε ^ 2) := mul_le_mul_of_nonneg_left hinv_eps2 hn3_nn
    _ = ((n : ℝ) ^ 3 / ε ^ 2) * 1 := by ring
    _ ≤ ((n : ℝ) ^ 3 / ε ^ 2) * ((Real.log (8 * (n : ℝ) / (ε * Δ))) ^ 2 *
          (Real.log (8 * (n : ℝ) / ε) + Real.log (Real.log (8 / Δ)))) :=
        mul_le_mul_of_nonneg_left hfac (by positivity)
    _ = ((n : ℝ) ^ 3 / ε ^ 2) * (Real.log (8 * (n : ℝ) / (ε * Δ))) ^ 2 *
          (Real.log (8 * (n : ℝ) / ε) + Real.log (Real.log (8 / Δ))) := by ring

private lemma approx_diag_cost_bound {n M stage2_ac red_ac tail_ac : ℕ} (hn : 1 ≤ n)
    {ε Δ D_diag D_disc : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) (hΔ_pos : 0 < Δ) (hΔ_le1 : Δ ≤ 1)
    (hD_diag_ge : (99 / 100 : ℝ) * Δ ≤ D_diag) (hD_diag_le1 : D_diag ≤ 1) (hM1 : 1 ≤ M)
    (hM_le : (M : ℝ) ≤
      200000 * ((n : ℝ) / (ε / 2)) * Real.log (2 * (n : ℝ) / ((ε / 2) * D_diag)))
    (hs2_ac : stage2_ac ≤ 11 * n ^ 3)
    (hred_ac : (red_ac : ℝ) ≤
      10 ^ 16 * ((n : ℝ) ^ 2 / (ε / 2)) * (Real.log (2 * (n : ℝ) / ((ε / 2) * D_diag))) ^ 3)
    (hD_disc_le1 : D_disc ≤ 1) (hred_err : |D_disc - D_diag| ≤ ((ε / 2) / 3) * D_diag)
    (h0_nm : M ≤ 1 → tail_ac = 0)
    (hcost_tail : 2 ≤ M → 0 < D_disc → (tail_ac : ℝ) ≤
      100000 * ((M : ℝ) * (n : ℝ) ^ 2 / (ε / 2)) * Real.log (M : ℝ) *
        (Real.log ((n : ℝ) / ((ε / 2) * D_disc)) + 1)) :
    ((stage2_ac + red_ac + tail_ac : ℕ) : ℝ) ≤ 10 ^ 17 *
      (((n : ℝ) ^ 3 / ε ^ 2) * (Real.log (8 * (n : ℝ) / (ε * Δ))) ^ 2 *
          (Real.log (8 * (n : ℝ) / ε) + Real.log (Real.log (8 / Δ))) +
        ((n : ℝ) ^ 2 / ε) * (Real.log (8 * (n : ℝ) / (ε * Δ))) ^ 3) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hε2_0 : 0 < ε / 2 := by positivity
  have hD_diag_pos : 0 < D_diag := by nlinarith
  have hlog_diag_le : Real.log (2 * (n : ℝ) / ((ε / 2) * D_diag)) ≤
      Real.log (8 * (n : ℝ) / (ε * Δ)) := by
    refine Real.log_le_log (by positivity) ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : 2 * (n : ℝ) * (ε * Δ) ≤ 8 * (n : ℝ) * ((ε / 2) * ((99 / 100 : ℝ) * Δ)) := by
      have hne : (0 : ℝ) ≤ (n : ℝ) * ε * Δ := by positivity
      linarith
    have h2 : 8 * (n : ℝ) * ((ε / 2) * ((99 / 100 : ℝ) * Δ)) ≤
        8 * (n : ℝ) * ((ε / 2) * D_diag) := by
      have : (0 : ℝ) ≤ 8 * (n : ℝ) * (ε / 2) := by positivity
      nlinarith [hD_diag_ge]
    exact h1.trans h2
  have hlog_diag_pos : 0 < Real.log (2 * (n : ℝ) / ((ε / 2) * D_diag)) := by
    have h2 : (2 : ℝ) ≤ 2 * (n : ℝ) / ((ε / 2) * D_diag) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    exact lt_of_lt_of_le (by norm_num) (log_two_ge_half.trans (Real.log_le_log (by norm_num) h2))
  have hlog8_ge : 2 ≤ Real.log (8 * (n : ℝ) / (ε * Δ)) := by
    have h8 : (8 : ℝ) ≤ 8 * (n : ℝ) / (ε * Δ) := by
      rw [le_div_iff₀ (by positivity)]
      have : ε * Δ ≤ 1 := by nlinarith
      nlinarith
    exact log_eight_ge_two.trans (Real.log_le_log (by norm_num) h8)
  have hM_le' : (M : ℝ) ≤ 400000 * ((n : ℝ) / ε) * Real.log (8 * (n : ℝ) / (ε * Δ)) := by
    refine hM_le.trans ?_
    have hfac : 200000 * ((n : ℝ) / (ε / 2)) = 400000 * ((n : ℝ) / ε) := by ring
    rw [hfac]
    exact mul_le_mul_of_nonneg_left hlog_diag_le (by positivity)
  have hred_ac' : (red_ac : ℝ) ≤
      2 * 10 ^ 16 * ((n : ℝ) ^ 2 / ε) * (Real.log (8 * (n : ℝ) / (ε * Δ))) ^ 3 := by
    refine hred_ac.trans ?_
    have h1 : 10 ^ 16 * ((n : ℝ) ^ 2 / (ε / 2)) = 2 * 10 ^ 16 * ((n : ℝ) ^ 2 / ε) := by ring
    rw [h1]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog_diag_pos.le hlog_diag_le 3)
      (by positivity)
  have hD_disc_ge : (1 / 2 : ℝ) * Δ ≤ D_disc := by
    have h1 : (1 - ε / 6) * D_diag ≤ D_disc := by linarith [(abs_le.mp hred_err).1]
    have h2 : (5 / 6 : ℝ) * ((99 / 100 : ℝ) * Δ) ≤ (1 - ε / 6) * D_diag := by nlinarith [hD_diag_ge]
    nlinarith
  have hD_disc_pos : 0 < D_disc := by nlinarith
  have hlog_eps : 2 ≤ Real.log (8 * (n : ℝ) / ε) := by
    have h8 : (8 : ℝ) ≤ 8 * (n : ℝ) / ε := by rw [le_div_iff₀ hε₀]; nlinarith
    exact log_eight_ge_two.trans (Real.log_le_log (by norm_num) h8)
  have hlog_del_nn : 0 ≤ Real.log (Real.log (8 / Δ)) := by
    have h8 : (8 : ℝ) ≤ 8 / Δ := (le_div_iff₀ hΔ_pos).mpr (by linarith)
    have hv : 2 ≤ Real.log (8 / Δ) := log_eight_ge_two.trans (Real.log_le_log (by norm_num) h8)
    exact (Real.log_pos (by linarith only [hv])).le
  have hterm1_nn : 0 ≤ ((n : ℝ) ^ 3 / ε ^ 2) * (Real.log (8 * (n : ℝ) / (ε * Δ))) ^ 2 *
      (Real.log (8 * (n : ℝ) / ε) + Real.log (Real.log (8 / Δ))) := by positivity
  have hterm2_nn : 0 ≤ ((n : ℝ) ^ 2 / ε) * (Real.log (8 * (n : ℝ) / (ε * Δ))) ^ 3 := by positivity
  have htail_ac' : (tail_ac : ℝ) ≤
      2160000000000 * (((n : ℝ) ^ 3 / ε ^ 2) * (Real.log (8 * (n : ℝ) / (ε * Δ))) ^ 2 *
        (Real.log (8 * (n : ℝ) / ε) + Real.log (Real.log (8 / Δ)))) := by
    by_cases hM2 : 2 ≤ M
    · have hct := hcost_tail hM2 hD_disc_pos
      have hlogM := log_M_bound_approx hn hε₀ hε₁ hΔ_pos hΔ_le1 (by exact_mod_cast hM1) hM_le'
      have hlogM_nn : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast hM1)
      have hlog_disc : Real.log ((n : ℝ) / ((ε / 2) * D_disc)) + 1 ≤
          3 * Real.log (8 * (n : ℝ) / (ε * Δ)) := by
        have harg : (n : ℝ) / ((ε / 2) * D_disc) ≤ 8 * (n : ℝ) / (ε * Δ) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have h1 : (n : ℝ) * (ε * Δ) ≤ 8 * (n : ℝ) * ((ε / 2) * ((1 / 2 : ℝ) * Δ)) := by
            have hne : (0 : ℝ) ≤ (n : ℝ) * ε * Δ := by positivity
            linarith
          have h2 : 8 * (n : ℝ) * ((ε / 2) * ((1 / 2 : ℝ) * Δ)) ≤
              8 * (n : ℝ) * ((ε / 2) * D_disc) := by
            have : (0 : ℝ) ≤ 8 * (n : ℝ) * (ε / 2) := by positivity
            nlinarith [hD_disc_ge]
          exact h1.trans h2
        have hlg := Real.log_le_log (by positivity) harg
        calc Real.log ((n : ℝ) / ((ε / 2) * D_disc)) + 1
            ≤ Real.log (8 * (n : ℝ) / (ε * Δ)) + 1 := add_le_add hlg le_rfl
          _ ≤ 3 * Real.log (8 * (n : ℝ) / (ε * Δ)) := by linarith only [hlog8_ge]
      have hlog_disc_nn : 0 ≤ Real.log ((n : ℝ) / ((ε / 2) * D_disc)) + 1 := by
        have h1 : (1 : ℝ) ≤ (n : ℝ) / ((ε / 2) * D_disc) := by
          rw [one_le_div (by positivity)]; nlinarith
        exact add_nonneg (Real.log_nonneg h1) zero_le_one
      have hfac1 : (M : ℝ) * (n : ℝ) ^ 2 / (ε / 2) ≤
          800000 * ((n : ℝ) ^ 3 / ε ^ 2) * Real.log (8 * (n : ℝ) / (ε * Δ)) := by
        have hmul_n2 : (M : ℝ) * (n : ℝ) ^ 2 ≤
            (400000 * ((n : ℝ) / ε) * Real.log (8 * (n : ℝ) / (ε * Δ))) * (n : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right hM_le' (sq_nonneg (n : ℝ))
        exact (div_le_div_of_nonneg_right hmul_n2 hε2_0.le).trans_eq (by ring)
      have hfac1_nn : 0 ≤ 800000 * ((n : ℝ) ^ 3 / ε ^ 2) * Real.log (8 * (n : ℝ) / (ε * Δ)) := by
        positivity
      have hprod_nn : 0 ≤ 100000 *
          (800000 * ((n : ℝ) ^ 3 / ε ^ 2) * Real.log (8 * (n : ℝ) / (ε * Δ))) *
            (9 * (Real.log (8 * (n : ℝ) / ε) + Real.log (Real.log (8 / Δ)))) := by
        positivity
      have hmul1 : 100000 * ((M : ℝ) * (n : ℝ) ^ 2 / (ε / 2)) * Real.log (M : ℝ) ≤
          100000 * (800000 * ((n : ℝ) ^ 3 / ε ^ 2) * Real.log (8 * (n : ℝ) / (ε * Δ))) *
            (9 * (Real.log (8 * (n : ℝ) / ε) + Real.log (Real.log (8 / Δ)))) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hfac1 (by norm_num)) hlogM hlogM_nn
          (mul_nonneg (by norm_num) hfac1_nn)
      have hmul2 := mul_le_mul hmul1 hlog_disc hlog_disc_nn hprod_nn
      refine hct.trans (hmul2.trans_eq ?_)
      ring
    · have hM1' : M ≤ 1 := by omega
      rw [h0_nm hM1', Nat.cast_zero]
      exact mul_nonneg (by norm_num) hterm1_nn
  have hs2_ac_r : (stage2_ac : ℝ) ≤ 11 * (n : ℝ) ^ 3 := by exact_mod_cast hs2_ac
  have hn3 := n3_le_approx_complexity hn hε₀ hε₁ hΔ_pos hΔ_le1
  have hT1_le : (stage2_ac : ℝ) ≤ 11 *
      (((n : ℝ) ^ 3 / ε ^ 2) * (Real.log (8 * (n : ℝ) / (ε * Δ))) ^ 2 *
        (Real.log (8 * (n : ℝ) / ε) + Real.log (Real.log (8 / Δ)))) :=
    hs2_ac_r.trans (mul_le_mul_of_nonneg_left hn3 (by norm_num))
  have hsum := add_le_add (add_le_add hT1_le hred_ac') htail_ac'
  have h1 : (11 : ℝ) *
        (((n : ℝ) ^ 3 / ε ^ 2) * (Real.log (8 * (n : ℝ) / (ε * Δ))) ^ 2 *
          (Real.log (8 * (n : ℝ) / ε) + Real.log (Real.log (8 / Δ)))) +
      2160000000000 *
        (((n : ℝ) ^ 3 / ε ^ 2) * (Real.log (8 * (n : ℝ) / (ε * Δ))) ^ 2 *
          (Real.log (8 * (n : ℝ) / ε) + Real.log (Real.log (8 / Δ)))) ≤
      10 ^ 17 *
        (((n : ℝ) ^ 3 / ε ^ 2) * (Real.log (8 * (n : ℝ) / (ε * Δ))) ^ 2 *
          (Real.log (8 * (n : ℝ) / ε) + Real.log (Real.log (8 / Δ)))) := by
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (by norm_num) hterm1_nn
  have h2 : 2 * 10 ^ 16 * (((n : ℝ) ^ 2 / ε) * (Real.log (8 * (n : ℝ) / (ε * Δ))) ^ 3) ≤
      10 ^ 17 * (((n : ℝ) ^ 2 / ε) * (Real.log (8 * (n : ℝ) / (ε * Δ))) ^ 3) :=
    mul_le_mul_of_nonneg_right (by norm_num) hterm2_nn
  push_cast
  calc (stage2_ac : ℝ) + (red_ac : ℝ) + (tail_ac : ℝ)
      ≤ 11 * (((n : ℝ) ^ 3 / ε ^ 2) * (Real.log (8 * (n : ℝ) / (ε * Δ))) ^ 2 *
          (Real.log (8 * (n : ℝ) / ε) + Real.log (Real.log (8 / Δ)))) +
        2 * 10 ^ 16 * ((n : ℝ) ^ 2 / ε) * (Real.log (8 * (n : ℝ) / (ε * Δ))) ^ 3 +
        2160000000000 * (((n : ℝ) ^ 3 / ε ^ 2) * (Real.log (8 * (n : ℝ) / (ε * Δ))) ^ 2 *
          (Real.log (8 * (n : ℝ) / ε) + Real.log (Real.log (8 / Δ)))) := hsum
    _ = (11 * (((n : ℝ) ^ 3 / ε ^ 2) * (Real.log (8 * (n : ℝ) / (ε * Δ))) ^ 2 *
          (Real.log (8 * (n : ℝ) / ε) + Real.log (Real.log (8 / Δ)))) +
        2160000000000 * (((n : ℝ) ^ 3 / ε ^ 2) * (Real.log (8 * (n : ℝ) / (ε * Δ))) ^ 2 *
          (Real.log (8 * (n : ℝ) / ε) + Real.log (Real.log (8 / Δ))))) +
        2 * 10 ^ 16 * (((n : ℝ) ^ 2 / ε) * (Real.log (8 * (n : ℝ) / (ε * Δ))) ^ 3) := by ring
    _ ≤ 10 ^ 17 * (((n : ℝ) ^ 3 / ε ^ 2) * (Real.log (8 * (n : ℝ) / (ε * Δ))) ^ 2 *
          (Real.log (8 * (n : ℝ) / ε) + Real.log (Real.log (8 / Δ)))) +
        10 ^ 17 * (((n : ℝ) ^ 2 / ε) * (Real.log (8 * (n : ℝ) / (ε * Δ))) ^ 3) :=
        add_le_add h1 h2
    _ = 10 ^ 17 *
        (((n : ℝ) ^ 3 / ε ^ 2) * (Real.log (8 * (n : ℝ) / (ε * Δ))) ^ 2 *
            (Real.log (8 * (n : ℝ) / ε) + Real.log (Real.log (8 / Δ))) +
          ((n : ℝ) ^ 2 / ε) * (Real.log (8 * (n : ℝ) / (ε * Δ))) ^ 3) := by ring

/-- Complete correctness, zero-exact-diagonalization (`diagSizes = []`), and polynomial arithmetic
complexity specification of `approxDiagMultGaussianTVDetProg` paired with `approxDiagStage1Prog`
(`ms.tex:1415–1451`), parameterized by a lower bound `Δ ≤ D` and condition upper bound `κ`. -/
theorem approxDiagMultGaussianTVDetProg_spec {n : ℕ} [NeZero n] {ε Δ κ : ℝ}
    (hε₀ : 0 < ε) (hε₁ : ε < 1)
    (μ₁ μ₂ : Fin n → ℚ) (S₁ S₂ : Matrix (Fin n) (Fin n) ℚ)
    (hS₁ : (S₁.map (Rat.cast : ℚ → ℝ)).PosDef)
    (hS₂ : (S₂.map (Rat.cast : ℚ → ℝ)).PosDef)
    (hΔ_pos : 0 < Δ)
    (hΔ_le : Δ ≤ probTVDist
      (multivariateGaussian (WithLp.toLp 2 (fun i ↦ (μ₁ i : ℝ))) (S₁.map (Rat.cast : ℚ → ℝ)))
      (multivariateGaussian (WithLp.toLp 2 (fun i ↦ (μ₂ i : ℝ))) (S₂.map (Rat.cast : ℚ → ℝ))))
    (hκ₁ : condNumber (S₁.map (Rat.cast : ℚ → ℝ)) hS₁ ≤ κ)
    (hκ₂ : condNumber (S₂.map (Rat.cast : ℚ → ℝ)) hS₂ ≤ κ)
    (s₂ : Fin n → ℚ) (Q₂ : Matrix (Fin n) (Fin n) ℚ)
    (happrox₂ : IsApproxDiag (S₂.map (Rat.cast : ℚ → ℝ)) (approxDiagDelta n ε Δ κ)
      (fun i ↦ (s₂ i : ℝ)) (Q₂.map (Rat.cast : ℚ → ℝ)))
    (s₁ : Fin n → ℚ) (Q₁ : Matrix (Fin n) (Fin n) ℚ)
    (happrox₁ : IsApproxDiag
      ((approxTransformedCov S₁ s₂ Q₂).map (Rat.cast : ℚ → ℝ)) (approxDiagDelta n ε Δ κ)
      (fun i ↦ (s₁ i : ℝ)) (Q₁.map (Rat.cast : ℚ → ℝ))) :
    let stage1 := approxDiagStage1Prog (S₁.map (Rat.cast : ℚ → ℝ))
      (fun i ↦ (s₂ i : ℝ)) (Q₂.map (Rat.cast : ℚ → ℝ))
    let prog := approxDiagMultGaussianTVDetProg μ₁ μ₂ s₂ Q₂ s₁ Q₁ ε
    stage1.IsDeterministic ∧
    stage1.diagSizes = [] ∧
    stage1.arithCost ≤ 9 * n ^ 3 ∧
    stage1.runDet = (approxTransformedCov S₁ s₂ Q₂).map (Rat.cast : ℚ → ℝ) ∧
    prog.IsDeterministic ∧
    prog.diagSizes = [] ∧
    IsMultGaussianTVApprox (fun i ↦ (μ₁ i : ℝ)) (fun i ↦ (μ₂ i : ℝ))
      (S₁.map (Rat.cast : ℚ → ℝ)) (S₂.map (Rat.cast : ℚ → ℝ)) ε prog.runDet ∧
    (prog.arithCost : ℝ) ≤ 10 ^ 17 *
      (((n : ℝ) ^ 3 / ε ^ 2) * (Real.log (8 * (n : ℝ) / (ε * Δ))) ^ 2 *
          (Real.log (8 * (n : ℝ) / ε) + Real.log (Real.log (8 / Δ))) +
        ((n : ℝ) ^ 2 / ε) * (Real.log (8 * (n : ℝ) / (ε * Δ))) ^ 3) := by
  intro stage1 prog
  obtain ⟨hs1_det, hs1_run, hs1_ac⟩ := approxDiagStage1Prog_correct_and_cost S₁ s₂ Q₂
  have hs1_dg : stage1.diagSizes = [] := approxDiagStage1Prog_diagSizes _ _ _
  obtain ⟨hs2_det, hs2_run, hs2_ac⟩ := approxDiagStage2Prog_correct_and_cost μ₁ μ₂ s₂ Q₂ s₁ Q₁
  set stage2 := approxDiagStage2Prog (fun i ↦ (μ₁ i : ℝ)) (fun i ↦ (μ₂ i : ℝ))
    (fun i ↦ (s₂ i : ℝ)) (Q₂.map (Rat.cast : ℚ → ℝ)) (fun i ↦ (s₁ i : ℝ))
    (Q₁.map (Rat.cast : ℚ → ℝ))
  have hs2_dg : stage2.diagSizes = [] := approxDiagStage2Prog_diagSizes _ _ _ _ _ _
  obtain ⟨_, _, _, _, _, herr_diag⟩ := approxDiagReduce_error_bound hε₀ μ₁ μ₂ S₁ S₂ hS₁ hS₂
    hΔ_pos hΔ_le hκ₁ hκ₂ s₂ Q₂ happrox₂ s₁ Q₁ happrox₁
  set out := approxDiagReduce μ₁ μ₂ s₂ Q₂ s₁ Q₁
  let μ_outR : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i ↦ (out.1 i : ℝ))
  let S_outR : Matrix (Fin n) (Fin n) ℝ := out.2.map (Rat.cast : ℚ → ℝ)
  let D := probTVDist
    (multivariateGaussian (WithLp.toLp 2 (fun i ↦ (μ₁ i : ℝ))) (S₁.map (Rat.cast : ℚ → ℝ)))
    (multivariateGaussian (WithLp.toLp 2 (fun i ↦ (μ₂ i : ℝ))) (S₂.map (Rat.cast : ℚ → ℝ)))
  let D_diag := probTVDist (multivariateGaussian μ_outR S_outR) (multivariateGaussian 0 1)
  have hs2_fst : stage2.runDet.1 = fun i ↦ (out.1 i : ℝ) := congrArg Prod.fst hs2_run
  have hs2_snd : stage2.runDet.2 = S_outR := congrArg Prod.snd hs2_run
  have hS_out_diag_val : S_outR = Matrix.diagonal (fun i ↦ stage2.runDet.2 i i) := by
    rw [hs2_snd]; dsimp only [S_outR, out]; rw [approxDiagReduce_def]
    ext i j; by_cases hij : i = j <;> simp [hij]
  have hd_pos : ∀ i : Fin n, 0 < stage2.runDet.2 i i := fun i ↦ by
    rw [hs2_snd]; dsimp only [S_outR, out]; rw [approxDiagReduce_def]
    simpa only [Matrix.map_apply, Matrix.diagonal_apply_eq, Rat.cast_pow] using
      sq_pos_of_pos (happrox₁.s_pos i)
  have hD_le1 : D ≤ 1 := probTVDist_le_one _ _
  have hΔ_le1 : Δ ≤ 1 := hΔ_le.trans hD_le1
  have hD_diag_ge : (99 / 100 : ℝ) * Δ ≤ D_diag := by
    have h1 := (abs_le.mp herr_diag).2
    have h2 : (1 - ε / 100) * D ≤ D_diag := by linarith
    have hDnn : 0 ≤ D := probTVDist_nonneg _ _
    have h3 : (99 / 100 : ℝ) * D ≤ (1 - ε / 100) * D := by nlinarith [hDnn]
    have hΔ_le' : Δ ≤ D := hΔ_le
    linarith
  have hD_diag_pos : 0 < D_diag := by nlinarith
  have hε2_0 : 0 < ε / 2 := by positivity
  have hε2_1 : ε / 2 < 1 := by linarith
  have hn : 1 ≤ n := NeZero.pos n
  have hD_diag_eq : probTVDist
      (multivariateGaussian (WithLp.toLp 2 stage2.runDet.1)
        (Matrix.diagonal (fun i ↦ stage2.runDet.2 i i)))
      (multivariateGaussian 0 1) = D_diag := by
    rw [← hS_out_diag_val, hs2_fst]
  obtain ⟨hred_det, hred_dg, hred_ac, hM1, hM_le, hp, hq, hred_err⟩ :=
    diagGaussianReductionProg_spec_real hn stage2.runDet.1 hd_pos hε2_0 hε2_1
      (hD_diag_eq.symm ▸ hD_diag_pos)
  rw [hD_diag_eq] at hred_ac hM_le hred_err
  set red := diagGaussianReductionProg stage2.runDet.1 (fun i ↦ stage2.runDet.2 i i) (ε / 2)
  set M := red.runDet.1
  set p := red.runDet.2.1
  set q := red.runDet.2.2
  obtain ⟨htail_det, htail_dg, htail_approx, _, h0_nm, _, hcost_tail⟩ :=
    disProdTVDetProg_spec hp hq hε2_0 hε2_1
  have hcont_det : ((red.bind fun ⟨_, p', q'⟩ ↦ disProdTVDetProg p' q' (ε / 2))).IsDeterministic :=
    isDeterministic_bind_of_det hred_det htail_det
  have hprog_det : prog.IsDeterministic := by
    dsimp only [prog, approxDiagMultGaussianTVDetProg]
    exact isDeterministic_bind_of_det hs2_det hcont_det
  have hcont_dg : ((red.bind fun ⟨_, p', q'⟩ ↦ disProdTVDetProg p' q' (ε / 2))).diagSizes = [] := by
    rw [diagSizes_bind_of_det hred_det, hred_dg, List.nil_append]; exact htail_dg
  have hprog_dg : prog.diagSizes = [] := by
    dsimp only [prog, approxDiagMultGaussianTVDetProg]
    rw [diagSizes_bind_of_det hs2_det, hs2_dg, List.nil_append]; exact hcont_dg
  have hprog_run : prog.runDet = (disProdTVDetProg p q (ε / 2)).runDet := by
    dsimp only [prog, approxDiagMultGaussianTVDetProg]
    rw [RealRAMProg.runDet_bind hs2_det, RealRAMProg.runDet_bind hred_det]
  have hprog_approx : IsMultGaussianTVApprox (fun i ↦ (μ₁ i : ℝ)) (fun i ↦ (μ₂ i : ℝ))
      (S₁.map (Rat.cast : ℚ → ℝ)) (S₂.map (Rat.cast : ℚ → ℝ)) ε prog.runDet := by
    rw [isMultGaussianTVApprox_iff, hprog_run]
    rw [isDisProdTVApprox_iff] at htail_approx
    have hred_err' : |probTVDist (Measure.pi fun i ↦ (hp i).toPMF.toMeasure)
        (Measure.pi fun i ↦ (hq i).toPMF.toMeasure) - D_diag| ≤ (ε / 6) * D_diag := by
      linarith
    exact mul_rel_approx_three_with_diag (probTVDist_nonneg _ _) hε₀ hε₁ herr_diag hred_err'
      htail_approx
  refine ⟨hs1_det, hs1_dg, hs1_ac, hs1_run, hprog_det, hprog_dg, hprog_approx, ?_⟩
  set P := fun i ↦ (hp i).toPMF
  set Q := fun i ↦ (hq i).toPMF
  set D_disc := probTVDist (discreteProdMeasure P) (discreteProdMeasure Q)
  change |D_disc - D_diag| ≤ ((ε / 2) / 3) * D_diag at hred_err
  have hac_split : prog.arithCost =
      stage2.arithCost + red.arithCost + (disProdTVDetProg p q (ε / 2)).arithCost := by
    dsimp only [prog, approxDiagMultGaussianTVDetProg]
    rw [arithCost_bind_of_det hs2_det, arithCost_bind_of_det hred_det]
    exact (Nat.add_assoc _ _ _).symm
  rw [hac_split]
  exact approx_diag_cost_bound hn hε₀ hε₁ hΔ_pos hΔ_le1 hD_diag_ge
    (probTVDist_le_one _ _) hM1 hM_le hs2_ac hred_ac (probTVDist_le_one _ _) hred_err
    (fun hM ↦ h0_nm (Or.inr hM)) (fun hM hDp ↦ hcost_tail hn hM hDp)

/-- Bit-complexity instantiation of `approxDiagMultGaussianTVDetProg` (`ms.tex:1441–1451`) using
`\label{lem:TVlower}` (`probTVDist_multivariateGaussian_rat_posDef_lower`) and the polynomial
bit-length bounds `ratBitLen_approxTransformedCov_le` and `ratBitLen_approxDiagReduce_le`: when
distinct rational Gaussians `(μ₁, S₁) ≠ (μ₂, S₂)` have input bit-lengths `≤ L_in` and oracle
outputs `(s₂, Q₂)` and `(s₁, Q₁)` have bit-lengths `≤ L`, all intermediate rational matrices and
outputs have bit-lengths `≤ 24 * (n + 1)^3 * L`, `diagSizes = []`, and `prog.arithCost` is
explicitly polynomial in `(n, 1 / ε, L_in)`. -/
theorem approxDiagMultGaussianTVDetProg_bit_spec {n L_in L : ℕ} [NeZero n] {ε κ : ℝ}
    (hε₀ : 0 < ε) (hε₁ : ε < 1)
    (μ₁ μ₂ : Fin n → ℚ) (S₁ S₂ : Matrix (Fin n) (Fin n) ℚ)
    (hS₁ : (S₁.map (Rat.cast : ℚ → ℝ)).PosDef)
    (hS₂ : (S₂.map (Rat.cast : ℚ → ℝ)).PosDef)
    (hne : μ₁ ≠ μ₂ ∨ S₁ ≠ S₂)
    (hμ₁_in : ∀ i, ratBitLen (μ₁ i) ≤ L_in)
    (hμ₂_in : ∀ i, ratBitLen (μ₂ i) ≤ L_in)
    (hS₁_in : ∀ i j, ratBitLen (S₁ i j) ≤ L_in)
    (hS₂_in : ∀ i j, ratBitLen (S₂ i j) ≤ L_in)
    (hLin : L_in ≤ L)
    (hκ₁ : condNumber (S₁.map (Rat.cast : ℚ → ℝ)) hS₁ ≤ κ)
    (hκ₂ : condNumber (S₂.map (Rat.cast : ℚ → ℝ)) hS₂ ≤ κ)
    (s₂ : Fin n → ℚ) (Q₂ : Matrix (Fin n) (Fin n) ℚ)
    (hs₂_len : ∀ i, ratBitLen (s₂ i) ≤ L) (hQ₂_len : ∀ i j, ratBitLen (Q₂ i j) ≤ L)
    (s₁ : Fin n → ℚ) (Q₁ : Matrix (Fin n) (Fin n) ℚ)
    (hs₁_len : ∀ i, ratBitLen (s₁ i) ≤ L) (hQ₁_len : ∀ i j, ratBitLen (Q₁ i j) ≤ L) :
    let a := 2 * L_in + 2
    let Δ : ℝ := (1 / 200 : ℝ) * (2 : ℝ) ^ (-(3 * (a : ℤ) + 4))
    IsApproxDiag (S₂.map (Rat.cast : ℚ → ℝ)) (approxDiagDelta n ε Δ κ)
        (fun i ↦ (s₂ i : ℝ)) (Q₂.map (Rat.cast : ℚ → ℝ)) →
      IsApproxDiag ((approxTransformedCov S₁ s₂ Q₂).map (Rat.cast : ℚ → ℝ))
          (approxDiagDelta n ε Δ κ) (fun i ↦ (s₁ i : ℝ)) (Q₁.map (Rat.cast : ℚ → ℝ)) →
        let stage1 := approxDiagStage1Prog (S₁.map (Rat.cast : ℚ → ℝ))
          (fun i ↦ (s₂ i : ℝ)) (Q₂.map (Rat.cast : ℚ → ℝ))
        let out := approxDiagReduce μ₁ μ₂ s₂ Q₂ s₁ Q₁
        let prog := approxDiagMultGaussianTVDetProg μ₁ μ₂ s₂ Q₂ s₁ Q₁ ε
        stage1.IsDeterministic ∧ stage1.diagSizes = [] ∧
        (∀ i j, ratBitLen ((approxTransformedCov S₁ s₂ Q₂) i j) ≤ 24 * (n + 1) ^ 3 * L) ∧
        (∀ i, ratBitLen (out.1 i) ≤ 24 * (n + 1) ^ 3 * L) ∧
        (∀ i j, ratBitLen (out.2 i j) ≤ 24 * (n + 1) ^ 3 * L) ∧
        prog.IsDeterministic ∧ prog.diagSizes = [] ∧
        IsMultGaussianTVApprox (fun i ↦ (μ₁ i : ℝ)) (fun i ↦ (μ₂ i : ℝ))
          (S₁.map (Rat.cast : ℚ → ℝ)) (S₂.map (Rat.cast : ℚ → ℝ)) ε prog.runDet ∧
        (prog.arithCost : ℝ) ≤ 10 ^ 17 *
          (((n : ℝ) ^ 3 / ε ^ 2) *
              (Real.log (8 * (n : ℝ) / ε) + 6 * (L_in : ℝ) + 21) ^ 2 *
              (Real.log (8 * (n : ℝ) / ε) + Real.log (6 * (L_in : ℝ) + 21)) +
            ((n : ℝ) ^ 2 / ε) *
              (Real.log (8 * (n : ℝ) / ε) + 6 * (L_in : ℝ) + 21) ^ 3) := by
  intro a Δ happrox₂ happrox₁ stage1 out prog
  have hΔ_pos : 0 < Δ := by dsimp only [Δ]; positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hL_a : L_in ≤ a := by dsimp only [a]; omega
  have hΔ_le : Δ ≤ probTVDist
      (multivariateGaussian (WithLp.toLp 2 (fun i ↦ (μ₁ i : ℝ))) (S₁.map (Rat.cast : ℚ → ℝ)))
      (multivariateGaussian (WithLp.toLp 2 (fun i ↦ (μ₂ i : ℝ))) (S₂.map (Rat.cast : ℚ → ℝ))) :=
    probTVDist_multivariateGaussian_rat_posDef_lower μ₁ μ₂ S₁ S₂ hS₁ hS₂
      (fun i ↦ isRatBitBounded_of_ratBitLen_le ((hμ₁_in i).trans hL_a))
      (fun i ↦ isRatBitBounded_of_ratBitLen_le ((hμ₂_in i).trans hL_a))
      (fun i j ↦ isRatBitBounded_of_ratBitLen_le ((hS₁_in i j).trans hL_a))
      (fun i j ↦ isRatBitBounded_of_ratBitLen_le ((hS₂_in i j).trans hL_a)) hne
  obtain ⟨hs1_det, hs1_dg, _, _, hprog_det, hprog_dg, hprog_approx, hprog_ac⟩ :=
    approxDiagMultGaussianTVDetProg_spec hε₀ hε₁ μ₁ μ₂ S₁ S₂ hS₁ hS₂ hΔ_pos hΔ_le hκ₁ hκ₂
      s₂ Q₂ happrox₂ s₁ Q₁ happrox₁
  have hS1_L : ∀ i j, ratBitLen (S₁ i j) ≤ L := fun i j ↦ (hS₁_in i j).trans hLin
  have hμ1_L : ∀ i, ratBitLen (μ₁ i) ≤ L := fun i ↦ (hμ₁_in i).trans hLin
  have hμ2_L : ∀ i, ratBitLen (μ₂ i) ≤ L := fun i ↦ (hμ₂_in i).trans hLin
  have hcov_bits := ratBitLen_approxTransformedCov_le S₁ s₂ Q₂ hS1_L hs₂_len hQ₂_len
  obtain ⟨hout1_bits, hout2_bits⟩ :=
    ratBitLen_approxDiagReduce_le μ₁ μ₂ s₂ Q₂ s₁ Q₁ hμ1_L hμ2_L hs₂_len hQ₂_len hs₁_len hQ₁_len
  refine ⟨hs1_det, hs1_dg, hcov_bits, hout1_bits, hout2_bits, hprog_det, hprog_dg, hprog_approx, ?_⟩
  have h8_div_Δ : 8 / Δ ≤ (2 : ℝ) ^ (6 * L_in + 21) := by
    dsimp only [Δ, a]
    have hinv : ((1 / 200 : ℝ) * (2 : ℝ) ^ (-(3 * ((2 * L_in + 2 : ℕ) : ℤ) + 4)))⁻¹ =
        200 * (2 : ℝ) ^ (6 * L_in + 10) := by
      rw [mul_inv, inv_div, ← zpow_neg, show -( -(3 * ((2 * L_in + 2 : ℕ) : ℤ) + 4) ) =
        ((6 * L_in + 10 : ℕ) : ℤ) by push_cast; omega, zpow_natCast]
      norm_num
    rw [div_eq_mul_inv, hinv, show (6 * L_in + 21 : ℕ) = 11 + (6 * L_in + 10) by omega]
    rw [pow_add (2 : ℝ) 11 (6 * L_in + 10)]
    have h1600 : (8 * 200 : ℝ) ≤ (2 : ℝ) ^ 11 := by norm_num
    have hpow_nn : (0 : ℝ) ≤ (2 : ℝ) ^ (6 * L_in + 10) := by positivity
    calc 8 * (200 * (2 : ℝ) ^ (6 * L_in + 10))
        = (8 * 200 : ℝ) * (2 : ℝ) ^ (6 * L_in + 10) := by ring
      _ ≤ (2 : ℝ) ^ 11 * (2 : ℝ) ^ (6 * L_in + 10) :=
          mul_le_mul_of_nonneg_right h1600 hpow_nn
  have hlog2_le1 : Real.log 2 ≤ 1 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
  have hlog8Δ : Real.log (8 / Δ) ≤ 6 * (L_in : ℝ) + 21 := by
    have h1 := Real.log_le_log (by positivity) h8_div_Δ
    rw [Real.log_pow] at h1
    push_cast at h1
    nlinarith [show (0 : ℝ) ≤ 6 * (L_in : ℝ) + 21 by positivity]
  have hlog8Δ_pos : 0 < Real.log (8 / Δ) := by
    have hΔ_le1 : Δ ≤ 1 := hΔ_le.trans (probTVDist_le_one _ _)
    have h8 : (8 : ℝ) ≤ 8 / Δ := (le_div_iff₀ hΔ_pos).mpr (by linarith)
    exact lt_of_lt_of_le (by norm_num) (log_eight_ge_two.trans (Real.log_le_log (by norm_num) h8))
  have hloglog8Δ : Real.log (Real.log (8 / Δ)) ≤ Real.log (6 * (L_in : ℝ) + 21) :=
    Real.log_le_log hlog8Δ_pos hlog8Δ
  have hlog_full : Real.log (8 * (n : ℝ) / (ε * Δ)) ≤
      Real.log (8 * (n : ℝ) / ε) + 6 * (L_in : ℝ) + 21 := by
    have hmul : 8 * (n : ℝ) / (ε * Δ) ≤ (8 * (n : ℝ) / ε) * (8 / Δ) := by
      rw [show (8 * (n : ℝ) / ε) * (8 / Δ) = 64 * (n : ℝ) / (ε * Δ) by ring]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    have h1 := (Real.log_le_log (by positivity) hmul).trans_eq
      (Real.log_mul (by positivity) (by positivity))
    linarith
  have hlog_full_pos : 0 < Real.log (8 * (n : ℝ) / (ε * Δ)) := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr (NeZero.pos n)
    have hΔ_le1 : Δ ≤ 1 := hΔ_le.trans (probTVDist_le_one _ _)
    have h8 : (8 : ℝ) ≤ 8 * (n : ℝ) / (ε * Δ) := by
      rw [le_div_iff₀ (by positivity)]
      have : ε * Δ ≤ 1 := by nlinarith
      nlinarith
    exact lt_of_lt_of_le (by norm_num) (log_eight_ge_two.trans (Real.log_le_log (by norm_num) h8))
  have hlog8_ge : 2 ≤ Real.log (8 * (n : ℝ) / ε) := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr (NeZero.pos n)
    have h8 : (8 : ℝ) ≤ 8 * (n : ℝ) / ε := by rw [le_div_iff₀ hε₀]; nlinarith
    exact log_eight_ge_two.trans (Real.log_le_log (by norm_num) h8)
  have hlog_6L_nn : 0 ≤ Real.log (6 * (L_in : ℝ) + 21) :=
    Real.log_nonneg (by linarith : (1 : ℝ) ≤ 6 * (L_in : ℝ) + 21)
  have hpow2 : (Real.log (8 * (n : ℝ) / (ε * Δ))) ^ 2 ≤
      (Real.log (8 * (n : ℝ) / ε) + 6 * (L_in : ℝ) + 21) ^ 2 :=
    pow_le_pow_left₀ hlog_full_pos.le hlog_full 2
  have hpow3 : (Real.log (8 * (n : ℝ) / (ε * Δ))) ^ 3 ≤
      (Real.log (8 * (n : ℝ) / ε) + 6 * (L_in : ℝ) + 21) ^ 3 :=
    pow_le_pow_left₀ hlog_full_pos.le hlog_full 3
  have hprod1 : (Real.log (8 * (n : ℝ) / (ε * Δ))) ^ 2 *
      (Real.log (8 * (n : ℝ) / ε) + Real.log (Real.log (8 / Δ))) ≤
      (Real.log (8 * (n : ℝ) / ε) + 6 * (L_in : ℝ) + 21) ^ 2 *
        (Real.log (8 * (n : ℝ) / ε) + Real.log (6 * (L_in : ℝ) + 21)) := by
    refine mul_le_mul hpow2 (by linarith) ?_ (by positivity)
    have h8 : (8 : ℝ) ≤ 8 / Δ :=
      (le_div_iff₀ hΔ_pos).mpr (by linarith [hΔ_le.trans (probTVDist_le_one _ _)])
    have hv : 2 ≤ Real.log (8 / Δ) := log_eight_ge_two.trans (Real.log_le_log (by norm_num) h8)
    linarith [Real.log_pos (by linarith : 1 < Real.log (8 / Δ))]
  refine hprog_ac.trans (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity))
  · rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left hprod1 (by positivity)
  · exact mul_le_mul_of_nonneg_left hpow3 (by positivity)

end ApproxDiagMainTheorem

/-! ### 2. Joint Non-Vacuity Witness on Non-Diagonal Rational Covariances -/

section NonVacuityWitness

private lemma multGaussian_coord0_proj_tv {n : ℕ} [NeZero n] (μ₁ μ₂ : EuclideanSpace ℝ (Fin n))
    {S₁ S₂ : Matrix (Fin n) (Fin n) ℝ} (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) :
    probTVDist (gaussianReal (μ₁.ofLp 0) (Real.toNNReal (S₁ 0 0)))
        (gaussianReal (μ₂.ofLp 0) (Real.toNNReal (S₂ 0 0))) ≤
      probTVDist (multivariateGaussian μ₁ S₁) (multivariateGaussian μ₂ S₂) := by
  let A : Matrix (Fin 1) (Fin n) ℝ := Matrix.of fun _ j ↦ if j = 0 then 1 else 0
  have hcov (S : Matrix (Fin n) (Fin n) ℝ) :
      A * S * Aᵀ = Matrix.diagonal (fun _ : Fin 1 ↦ S 0 0) := by
    rw [Matrix.mul_assoc]; ext i j; fin_cases i; fin_cases j
    simp [A, Matrix.mul_apply]
  have hmean (μ : EuclideanSpace ℝ (Fin n)) :
      (A.toEuclideanLin μ + 0).ofLp 0 = μ.ofLp 0 := by
    rw [add_zero, Matrix.toLpLin_apply]; simp [A, Matrix.mulVec, dotProduct]
  have hS1_0 : 0 < S₁ 0 0 := by
    have hx : (Pi.single 0 (1 : ℝ) : Fin n → ℝ) ≠ 0 :=
      Function.ne_iff.mpr ⟨0, by simp⟩
    have := hS₁.dotProduct_mulVec_pos hx
    simpa [star_trivial, Matrix.mulVec_single, dotProduct, Pi.single_apply, ite_mul] using this
  have hS2_0 : 0 < S₂ 0 0 := by
    have hx : (Pi.single 0 (1 : ℝ) : Fin n → ℝ) ≠ 0 :=
      Function.ne_iff.mpr ⟨0, by simp⟩
    have := hS₂.dotProduct_mulVec_pos hx
    simpa [star_trivial, Matrix.mulVec_single, dotProduct, Pi.single_apply, ite_mul] using this
  have haff₁ := multivariateGaussian_affine_map μ₁ hS₁.posSemidef A 0
  have haff₂ := multivariateGaussian_affine_map μ₂ hS₂.posSemidef A 0
  rw [hcov S₁, multivariateGaussian_diagonal_eq_map_pi _ (fun _ ↦ hS1_0.le)] at haff₁
  rw [hcov S₂, multivariateGaussian_diagonal_eq_map_pi _ (fun _ ↦ hS2_0.le)] at haff₂
  let proj : EuclideanSpace ℝ (Fin 1) → ℝ := fun y ↦ y.ofLp 0
  have hproj_m : Measurable proj :=
    (measurable_pi_apply (0 : Fin 1)).comp (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.measurable
  have hmap_m : Measurable (fun x : EuclideanSpace ℝ (Fin n) ↦ A.toEuclideanLin x + 0) :=
    (A.toEuclideanLin.continuous_of_finiteDimensional.add continuous_const).measurable
  have hproj_eq (μ : EuclideanSpace ℝ (Fin n)) (S : Matrix (Fin n) (Fin n) ℝ)
      (hS : S.PosSemidef) (hS0 : 0 ≤ S 0 0)
      (haff : (multivariateGaussian μ S).map (fun x ↦ A.toEuclideanLin x + 0) =
        (Measure.pi fun _ : Fin 1 ↦
          gaussianReal ((A.toEuclideanLin μ + 0).ofLp 0) (Real.toNNReal (S 0 0))).map
          (WithLp.toLp 2)) :
      ((multivariateGaussian μ S).map fun x ↦ A.toEuclideanLin x + 0).map proj =
        gaussianReal (μ.ofLp 0) (Real.toNNReal (S 0 0)) := by
    rw [haff]
    change ((Measure.pi _).map (MeasurableEquiv.toLp 2 (Fin 1 → ℝ))).map proj = _
    rw [Measure.map_map hproj_m (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).measurable, hmean μ]
    exact (MeasureTheory.measurePreserving_eval
      (μ := fun _ : Fin 1 ↦ gaussianReal (μ.ofLp 0) (Real.toNNReal (S 0 0))) (0 : Fin 1)).map_eq
  rw [← hproj_eq μ₁ S₁ hS₁.posSemidef hS1_0.le haff₁,
    ← hproj_eq μ₂ S₂ hS₂.posSemidef hS2_0.le haff₂]
  have h1 := probTVDist_map_le (multivariateGaussian μ₁ S₁) (multivariateGaussian μ₂ S₂) hmap_m
  have h2 := probTVDist_map_le ((multivariateGaussian μ₁ S₁).map fun x ↦ A.toEuclideanLin x + 0)
    ((multivariateGaussian μ₂ S₂).map fun x ↦ A.toEuclideanLin x + 0) hproj_m
  exact h2.trans h1

/-- Joint non-vacuity witness instantiating `multGaussianTVDetProg_spec`,
`multGaussianTVRandProg_spec`, and `approxDiagMultGaussianTVDetProg_spec` simultaneously on
non-diagonal rank-2 rational positive-definite covariances `(S₁, S₂)` where `(s₁, Q₁)` is a genuine
strictly approximate diagonalization (`S₁ ≠ Q₁ * diag(s₁^2) * Q₁ᵀ`). -/
theorem exists_nondiag_multGaussianTV_witness :
    ∃ (μ₁ μ₂ : Fin 2 → ℚ) (S₁ S₂ : Matrix (Fin 2) (Fin 2) ℚ)
      (s₂ : Fin 2 → ℚ) (Q₂ : Matrix (Fin 2) (Fin 2) ℚ)
      (s₁ : Fin 2 → ℚ) (Q₁ : Matrix (Fin 2) (Fin 2) ℚ)
      (hS₁ : (S₁.map (Rat.cast : ℚ → ℝ)).PosDef)
      (hS₂ : (S₂.map (Rat.cast : ℚ → ℝ)).PosDef),
      ¬ S₁.IsDiag ∧
      S₁ ≠ Q₁ * Matrix.diagonal (fun i ↦ (s₁ i) ^ 2) * Q₁ᵀ ∧
      (1 / 200 : ℝ) ≤ probTVDist
        (multivariateGaussian (WithLp.toLp 2 (fun i ↦ (μ₁ i : ℝ))) (S₁.map (Rat.cast : ℚ → ℝ)))
        (multivariateGaussian (WithLp.toLp 2 (fun i ↦ (μ₂ i : ℝ))) (S₂.map (Rat.cast : ℚ → ℝ))) ∧
      condNumber (S₁.map (Rat.cast : ℚ → ℝ)) hS₁ ≤ 10 ∧
      condNumber (S₂.map (Rat.cast : ℚ → ℝ)) hS₂ ≤ 10 ∧
      IsApproxDiag (S₂.map (Rat.cast : ℚ → ℝ)) (approxDiagDelta 2 (1 / 2) (1 / 200) 10)
        (fun i ↦ (s₂ i : ℝ)) (Q₂.map (Rat.cast : ℚ → ℝ)) ∧
      IsApproxDiag ((approxTransformedCov S₁ s₂ Q₂).map (Rat.cast : ℚ → ℝ))
        (approxDiagDelta 2 (1 / 2) (1 / 200) 10)
        (fun i ↦ (s₁ i : ℝ)) (Q₁.map (Rat.cast : ℚ → ℝ)) ∧
      (multGaussianTVDetProg (fun i ↦ (μ₁ i : ℝ)) (fun i ↦ (μ₂ i : ℝ))
        (S₁.map (Rat.cast : ℚ → ℝ)) (S₂.map (Rat.cast : ℚ → ℝ)) (1 / 2)).IsDeterministic ∧
      (3 / 4 : ℝ) ≤ (multGaussianTVRandProg (fun i ↦ (μ₁ i : ℝ)) (fun i ↦ (μ₂ i : ℝ))
        (S₁.map (Rat.cast : ℚ → ℝ)) (S₂.map (Rat.cast : ℚ → ℝ)) (1 / 2) (1 / 4)).prob
          (IsMultGaussianTVApprox (fun i ↦ (μ₁ i : ℝ)) (fun i ↦ (μ₂ i : ℝ))
            (S₁.map (Rat.cast : ℚ → ℝ)) (S₂.map (Rat.cast : ℚ → ℝ)) (1 / 2)) ∧
      IsMultGaussianTVApprox (fun i ↦ (μ₁ i : ℝ)) (fun i ↦ (μ₂ i : ℝ))
        (S₁.map (Rat.cast : ℚ → ℝ)) (S₂.map (Rat.cast : ℚ → ℝ)) (1 / 2)
        (approxDiagMultGaussianTVDetProg μ₁ μ₂ s₂ Q₂ s₁ Q₁ (1 / 2)).runDet := by
  let Q₀ : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of fun i j : Fin 2 ↦
    if i = 0 then (if j = 0 then (3 / 5 : ℚ) else -4 / 5)
    else (if j = 0 then (4 / 5 : ℚ) else 3 / 5)
  let s₁ : Fin 2 → ℚ := ![2, 1]
  let s₂ : Fin 2 → ℚ := ![1, 1]
  let η : ℚ := 1 / 10 ^ 15
  let A₀ : Matrix (Fin 2) (Fin 2) ℚ := Q₀ * Matrix.diagonal (fun i ↦ (s₁ i) ^ 2) * Q₀ᵀ
  let S₁ : Matrix (Fin 2) (Fin 2) ℚ := A₀ + η • (1 : Matrix (Fin 2) (Fin 2) ℚ)
  let S₂ : Matrix (Fin 2) (Fin 2) ℚ := 1
  let μ₁ : Fin 2 → ℚ := ![0, 0]
  let μ₂ : Fin 2 → ℚ := ![0, 0]
  let Q₀R : Matrix (Fin 2) (Fin 2) ℝ := Q₀.map (Rat.cast : ℚ → ℝ)
  let S₁R : Matrix (Fin 2) (Fin 2) ℝ := S₁.map (Rat.cast : ℚ → ℝ)
  let S₂R : Matrix (Fin 2) (Fin 2) ℝ := S₂.map (Rat.cast : ℚ → ℝ)
  have hQtQ : Q₀Rᵀ * Q₀R = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Q₀R, Q₀, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hS₁R_eq : S₁R = Q₀R * Matrix.diagonal (fun i : Fin 2 ↦ ((s₁ i : ℝ)) ^ 2) * Q₀Rᵀ +
      (η : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [S₁R, S₁, A₀, Q₀R, Q₀, s₁, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply]
  have hS₁_pd : S₁R.PosDef := by
    have hsym : S₁R.IsHermitian := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [S₁R, S₁, A₀, Q₀, s₁, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply] <;>
        norm_num
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hsym fun x hx ↦ ?_
    simp only [star_trivial]
    have hx_pos : 0 < x ⬝ᵥ x := Matrix.dotProduct_self_star_pos_iff.mpr hx
    have hpsd :
        0 ≤ x ⬝ᵥ ((Q₀R * Matrix.diagonal (fun i : Fin 2 ↦ ((s₁ i : ℝ)) ^ 2) * Q₀Rᵀ) *ᵥ x) := by
      have hconj := (Matrix.PosSemidef.diagonal fun i : Fin 2 ↦
        sq_nonneg (s₁ i : ℝ)).mul_mul_conjTranspose_same Q₀R
      simpa only [RCLike.re_to_real, Matrix.conjTranspose_eq_transpose_of_trivial,
        star_trivial] using hconj.re_dotProduct_nonneg x
    have hη_pos : (0 : ℝ) < (η : ℝ) := by dsimp only [η]; norm_num
    have hadd : x ⬝ᵥ (S₁R *ᵥ x) =
        x ⬝ᵥ ((Q₀R * Matrix.diagonal (fun i : Fin 2 ↦ ((s₁ i : ℝ)) ^ 2) * Q₀Rᵀ) *ᵥ x) +
          (η : ℝ) * (x ⬝ᵥ x) := by
      rw [hS₁R_eq, Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_smul, smul_eq_mul]
    nlinarith [hx_pos, hη_pos, hpsd]
  have hS₂_pd : S₂R.PosDef := by
    rw [show S₂R = (1 : Matrix (Fin 2) (Fin 2) ℝ) from by ext i j; simp [S₂R, S₂]]
    exact Matrix.PosDef.one
  have hnondiag : ¬ S₁.IsDiag := fun hd ↦ by
    have h01 := hd (by decide : (0 : Fin 2) ≠ 1)
    have hval : S₁ 0 1 = 36 / 25 := by
      simp [S₁, A₀, Q₀, s₁, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply]; norm_num
    linarith
  have hne_exact : S₁ ≠ Q₀ * Matrix.diagonal (fun i ↦ (s₁ i) ^ 2) * Q₀ᵀ := fun heq ↦ by
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℚ ↦ M 0 0) heq
    dsimp [S₁, A₀, η] at h00; simp at h00
  have hD_lo : (1 / 200 : ℝ) ≤ probTVDist
      (multivariateGaussian (WithLp.toLp 2 (fun i ↦ (μ₁ i : ℝ))) S₁R)
      (multivariateGaussian (WithLp.toLp 2 (fun i ↦ (μ₂ i : ℝ))) S₂R) := by
    have hproj := multGaussian_coord0_proj_tv (WithLp.toLp 2 (fun i ↦ (μ₁ i : ℝ)))
      (WithLp.toLp 2 (fun i ↦ (μ₂ i : ℝ))) hS₁_pd hS₂_pd
    have h00_val : S₁R 0 0 = 52 / 25 + (η : ℝ) := by
      simp [S₁R, S₁, A₀, Q₀, s₁, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply]
      norm_num
    have hS2_00 : S₂R 0 0 = 1 := by simp [S₂R, S₂]
    have hv₁_ne : Real.toNNReal (S₁R 0 0) ≠ 0 := by
      rw [h00_val]; simp [Real.toNNReal_eq_zero]; dsimp [η]; norm_num
    have hproj' : probTVDist (gaussianReal 0 (Real.toNNReal (S₁R 0 0))) (gaussianReal 0 1) ≤
        probTVDist (multivariateGaussian (WithLp.toLp 2 (fun i ↦ (μ₁ i : ℝ))) S₁R)
          (multivariateGaussian (WithLp.toLp 2 (fun i ↦ (μ₂ i : ℝ))) S₂R) := by
      simpa [μ₁, μ₂, hS2_00] using hproj
    have hlow := probTVDist_gaussianReal_std_lower 0 hv₁_ne
    have hv_coe : ((Real.toNNReal (S₁R 0 0) : ℝ≥0) : ℝ) = 52 / 25 + (η : ℝ) := by
      rw [Real.coe_toNNReal _ (by rw [h00_val]; dsimp [η]; positivity), h00_val]
    rw [hv_coe] at hlow
    have hmin_ge : 1 ≤ max |1 - (52 / 25 + (η : ℝ))| (40 * |(0 : ℝ)|) := by
      refine le_max_of_le_left ?_
      rw [le_abs]; right; dsimp only [η]; norm_num
    have hlow1 : (1 / 200 : ℝ) ≤ (1 / 200 : ℝ) *
        min 1 (max |1 - (52 / 25 + (η : ℝ))| (40 * |(0 : ℝ)|)) := by
      rw [min_eq_left hmin_ge, mul_one]
    exact hlow1.trans (hlow.trans hproj')
  have hκ₁ : condNumber S₁R hS₁_pd ≤ 10 := by
    have hquad_bounds (u : EuclideanSpace ℝ (Fin 2)) (hu : ‖u‖ = 1) :
        1 ≤ u.ofLp ⬝ᵥ (S₁R *ᵥ u.ofLp) ∧ u.ofLp ⬝ᵥ (S₁R *ᵥ u.ofLp) ≤ 5 := by
      let y : Fin 2 → ℝ := Q₀Rᵀ *ᵥ u.ofLp
      have hu2 : u.ofLp ⬝ᵥ u.ofLp = 1 := by
        have := real_inner_self_eq_norm_sq u
        rw [hu, one_pow, PiLp.inner_apply] at this
        simpa [dotProduct, sq] using this
      have hy_sq : y ⬝ᵥ y = 1 := by
        calc y ⬝ᵥ y
            = (u.ofLp ᵥ* Q₀R) ⬝ᵥ (Q₀Rᵀ *ᵥ u.ofLp) := by
                simp only [y, Matrix.mulVec_transpose]
          _ = u.ofLp ⬝ᵥ (Q₀R *ᵥ (Q₀Rᵀ *ᵥ u.ofLp)) :=
              (Matrix.dotProduct_mulVec u.ofLp Q₀R (Q₀Rᵀ *ᵥ u.ofLp)).symm
          _ = u.ofLp ⬝ᵥ ((Q₀R * Q₀Rᵀ) *ᵥ u.ofLp) := by rw [Matrix.mulVec_mulVec]
          _ = u.ofLp ⬝ᵥ u.ofLp := by
              have hQQ : Q₀R * Q₀Rᵀ = 1 := by
                ext i j; fin_cases i <;> fin_cases j <;>
                  simp [Q₀R, Q₀, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
              rw [hQQ, Matrix.one_mulVec]
          _ = 1 := hu2
      have hquad_eq : u.ofLp ⬝ᵥ (S₁R *ᵥ u.ofLp) =
          4 * (y 0) ^ 2 + (y 1) ^ 2 + (η : ℝ) * (y ⬝ᵥ y) := by
        rw [hS₁R_eq, Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, Matrix.one_mulVec,
          dotProduct_smul, smul_eq_mul, hu2, ← hy_sq]
        have h1 : u.ofLp ⬝ᵥ ((Q₀R * Matrix.diagonal (fun i : Fin 2 ↦ ((s₁ i : ℝ)) ^ 2) * Q₀Rᵀ) *ᵥ
            u.ofLp) = y ⬝ᵥ (Matrix.diagonal (fun i : Fin 2 ↦ ((s₁ i : ℝ)) ^ 2) *ᵥ y) := by
          calc u.ofLp ⬝ᵥ ((Q₀R * Matrix.diagonal (fun i : Fin 2 ↦ ((s₁ i : ℝ)) ^ 2) * Q₀Rᵀ) *ᵥ
                u.ofLp)
              = u.ofLp ⬝ᵥ (Q₀R *ᵥ (Matrix.diagonal (fun i : Fin 2 ↦ ((s₁ i : ℝ)) ^ 2) *ᵥ
                  (Q₀Rᵀ *ᵥ u.ofLp))) := by
                simp only [Matrix.mul_assoc, Matrix.mulVec_mulVec]
            _ = (u.ofLp ᵥ* Q₀R) ⬝ᵥ (Matrix.diagonal (fun i : Fin 2 ↦ ((s₁ i : ℝ)) ^ 2) *ᵥ y) := by
                rw [Matrix.dotProduct_mulVec]
            _ = y ⬝ᵥ (Matrix.diagonal (fun i : Fin 2 ↦ ((s₁ i : ℝ)) ^ 2) *ᵥ y) := by
                rw [← Matrix.mulVec_transpose]
        rw [h1]
        simp [dotProduct, Fin.sum_univ_two, Matrix.mulVec_diagonal, s₁]; ring
      have hy01 : (y 0) ^ 2 + (y 1) ^ 2 = 1 := by
        simpa [dotProduct, Fin.sum_univ_two, sq] using hy_sq
      have hη_lo : (0 : ℝ) ≤ (η : ℝ) := by dsimp [η]; positivity
      have hη_hi : (η : ℝ) ≤ 1 := by dsimp [η]; norm_num
      rw [hquad_eq, hy_sq, mul_one]
      constructor <;> nlinarith [sq_nonneg (y 0), sq_nonneg (y 1)]
    let kmax : Fin (Fintype.card (Fin 2)) := ⟨0, Fintype.card_pos⟩
    let kmin : Fin (Fintype.card (Fin 2)) := ⟨Fintype.card (Fin 2) - 1,
      Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin 2)))
    let umax : EuclideanSpace ℝ (Fin 2) := hS₁_pd.isHermitian.eigenvectorBasis (e kmax)
    let umin : EuclideanSpace ℝ (Fin 2) := hS₁_pd.isHermitian.eigenvectorBasis (e kmin)
    have hmax_le : maxEigenvalue S₁R hS₁_pd ≤ 5 := by
      have humax : ‖umax‖ = 1 := hS₁_pd.isHermitian.eigenvectorBasis.norm_eq_one (e kmax)
      have heig : maxEigenvalue S₁R hS₁_pd = umax.ofLp ⬝ᵥ (S₁R *ᵥ umax.ofLp) := by
        rw [maxEigenvalue_def]
        have h1 : hS₁_pd.isHermitian.eigenvalues₀ kmax =
            hS₁_pd.isHermitian.eigenvalues (e kmax) := by
          simp [Matrix.IsHermitian.eigenvalues, e]
        have h2 : S₁R.toEuclideanLin umax = (hS₁_pd.isHermitian.eigenvalues (e kmax)) • umax := by
          apply WithLp.ofLp_injective 2
          rw [Matrix.toLpLin_apply]; exact hS₁_pd.isHermitian.mulVec_eigenvectorBasis (e kmax)
        have h3 : ⟪umax, S₁R.toEuclideanLin umax⟫ = hS₁_pd.isHermitian.eigenvalues (e kmax) := by
          rw [h2, inner_smul_right, real_inner_self_eq_norm_sq, humax]; ring
        rw [h1, ← h3, PiLp.inner_apply]
        simp [dotProduct, Matrix.toLpLin_apply, mul_comm]
      rw [heig]; exact (hquad_bounds umax humax).2
    have hmin_ge : 1 ≤ minEigenvalue S₁R hS₁_pd := by
      have humin : ‖umin‖ = 1 := hS₁_pd.isHermitian.eigenvectorBasis.norm_eq_one (e kmin)
      have heig : minEigenvalue S₁R hS₁_pd = umin.ofLp ⬝ᵥ (S₁R *ᵥ umin.ofLp) := by
        rw [minEigenvalue_def]
        have h1 : hS₁_pd.isHermitian.eigenvalues₀ kmin =
            hS₁_pd.isHermitian.eigenvalues (e kmin) := by
          simp [Matrix.IsHermitian.eigenvalues, e]
        have h2 : S₁R.toEuclideanLin umin = (hS₁_pd.isHermitian.eigenvalues (e kmin)) • umin := by
          apply WithLp.ofLp_injective 2
          rw [Matrix.toLpLin_apply]; exact hS₁_pd.isHermitian.mulVec_eigenvectorBasis (e kmin)
        have h3 : ⟪umin, S₁R.toEuclideanLin umin⟫ = hS₁_pd.isHermitian.eigenvalues (e kmin) := by
          rw [h2, inner_smul_right, real_inner_self_eq_norm_sq, humin]; ring
        rw [h1, ← h3, PiLp.inner_apply]
        simp [dotProduct, Matrix.toLpLin_apply, mul_comm]
      rw [heig]; exact (hquad_bounds umin humin).1
    rw [condNumber_def, div_le_iff₀ (minEigenvalue_pos S₁R hS₁_pd)]
    nlinarith
  have hκ₂ : condNumber S₂R hS₂_pd ≤ 10 := by
    have hnorm1 : ‖S₂R‖ ≤ 1 := by
      rw [show S₂R = (1 : Matrix (Fin 2) (Fin 2) ℝ) from by ext i j; simp [S₂R, S₂]]
      exact Matrix.l2_opNorm_one_le
    have hinv1 : ‖S₂R⁻¹‖ ≤ 1 := by
      rw [show S₂R = (1 : Matrix (Fin 2) (Fin 2) ℝ) from by ext i j; simp [S₂R, S₂], inv_one]
      exact Matrix.l2_opNorm_one_le
    rw [condNumber_def, maxEigenvalue_eq_norm S₂R hS₂_pd, div_eq_mul_inv,
      ← norm_inv_eq_inv_minEigenvalue S₂R hS₂_pd]
    nlinarith [norm_nonneg S₂R, norm_nonneg S₂R⁻¹]
  set δ := approxDiagDelta 2 (1 / 2) (1 / 200) 10
  have hδ_pos : 0 < δ := approxDiagDelta_pos (by norm_num) (by norm_num) (by norm_num)
  have hδ_val : (1 / 10 ^ 15 : ℝ) ≤ δ * ‖S₁R‖ := by
    have hδ_ge : (1 / 10 ^ 15 : ℝ) ≤ δ := by
      dsimp only [δ]; rw [approxDiagDelta_def]; norm_num
    have hS1_ge : (1 : ℝ) ≤ ‖S₁R‖ := by
      have h00 := Matrix.norm_apply_le_l2_opNorm S₁R 0 0
      have hval : S₁R 0 0 = 52 / 25 + (η : ℝ) := by
        simp [S₁R, S₁, A₀, Q₀, s₁, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply]
        norm_num
      rw [hval, Real.norm_eq_abs, abs_of_pos (by dsimp [η]; positivity)] at h00
      linarith
    exact le_mul_of_one_le_right hδ_pos.le hS1_ge |>.trans' hδ_ge
  have happrox₂ : IsApproxDiag S₂R δ (fun i ↦ (s₂ i : ℝ)) ((1 : Matrix (Fin 2) (Fin 2) ℚ).map
      (Rat.cast : ℚ → ℝ)) := by
    rw [isApproxDiag_iff]
    refine ⟨fun i ↦ by fin_cases i <;> norm_num [s₂], fun v ↦ ?_, ?_⟩
    · have h1v : ((1 : Matrix (Fin 2) (Fin 2) ℚ).map (Rat.cast : ℚ → ℝ)).toEuclideanLin v = v := by
        apply WithLp.ofLp_injective 2
        rw [Matrix.toLpLin_apply]; simp
      rw [h1v]
      exact ⟨mul_le_of_le_one_left (norm_nonneg v) (by linarith),
        le_mul_of_one_le_left (norm_nonneg v) (by linarith)⟩
    · have hsub : S₂R - ((1 : Matrix (Fin 2) (Fin 2) ℚ).map (Rat.cast : ℚ → ℝ)) *
          Matrix.diagonal (fun i ↦ ((s₂ i : ℝ)) ^ 2) *
          ((1 : Matrix (Fin 2) (Fin 2) ℚ).map (Rat.cast : ℚ → ℝ))ᵀ = 0 := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [S₂R, S₂, s₂]
      rw [hsub, norm_zero]
      exact mul_nonneg hδ_pos.le (norm_nonneg S₂R)
  have hcov_eq : approxTransformedCov S₁ s₂ 1 = S₁ := by
    have hw : approxWhiteningMatrix s₂ 1 = 1 := by
      rw [approxWhiteningMatrix_def]; ext i j; fin_cases i <;> fin_cases j <;> simp [s₂]
    rw [approxTransformedCov_def, hw, Matrix.transpose_one, Matrix.mul_one, Matrix.one_mul]
  have happrox₁ : IsApproxDiag ((approxTransformedCov S₁ s₂ 1).map (Rat.cast : ℚ → ℝ)) δ
      (fun i ↦ (s₁ i : ℝ)) Q₀R := by
    rw [hcov_eq, isApproxDiag_iff]
    refine ⟨fun i ↦ by fin_cases i <;> norm_num [s₁], fun v ↦ ?_, ?_⟩
    · have hnorm_sq : ‖Q₀R.toEuclideanLin v‖ ^ 2 = ‖v‖ ^ 2 := by
        have h1 : ⟪v, (Q₀Rᵀ * Q₀R).toEuclideanLin v⟫ = ‖Q₀R.toEuclideanLin v‖ ^ 2 := by
          rw [Matrix.toLpLin_apply, PiLp.inner_apply]
          have h2 : v.ofLp ⬝ᵥ ((Q₀Rᵀ * Q₀R) *ᵥ v.ofLp) = (Q₀R *ᵥ v.ofLp) ⬝ᵥ (Q₀R *ᵥ v.ofLp) := by
            rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
          have h3 : ‖Q₀R.toEuclideanLin v‖ ^ 2 = (Q₀R *ᵥ v.ofLp) ⬝ᵥ (Q₀R *ᵥ v.ofLp) := by
            rw [EuclideanSpace.norm_sq_eq, Matrix.toLpLin_apply]
            simp [dotProduct, Real.norm_eq_abs, sq]
          rw [← h3] at h2
          simpa [dotProduct, Matrix.toLpLin_apply, mul_comm] using h2
        rw [hQtQ] at h1
        have h2 : (1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin v = v :=
          WithLp.ofLp_injective 2 (by simp)
        rw [h2, real_inner_self_eq_norm_sq] at h1
        exact h1.symm
      have hnorm : ‖Q₀R.toEuclideanLin v‖ = ‖v‖ := by
        nlinarith [norm_nonneg (Q₀R.toEuclideanLin v), norm_nonneg v]
      rw [hnorm]
      exact ⟨mul_le_of_le_one_left (norm_nonneg v) (by linarith),
        le_mul_of_one_le_left (norm_nonneg v) (by linarith)⟩
    · have hsub : S₁R - Q₀R * Matrix.diagonal (fun i : Fin 2 ↦ ((s₁ i : ℝ)) ^ 2) * Q₀Rᵀ =
          (η : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
        rw [hS₁R_eq]; abel
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos (by dsimp [η]; positivity)]
      have h1 : ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ ≤ 1 := Matrix.l2_opNorm_one_le
      have h2 : (η : ℝ) * ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ ≤ 1 / 10 ^ 15 := by
        have hη_val : (η : ℝ) = 1 / 10 ^ 15 := by dsimp [η]; push_cast; ring
        nlinarith [show (0 : ℝ) ≤ (η : ℝ) by dsimp [η]; positivity]
      exact h2.trans hδ_val
  obtain ⟨hdet, _, _, _, _, _⟩ := multGaussianTVDetProg_spec (fun i ↦ (μ₁ i : ℝ))
    (fun i ↦ (μ₂ i : ℝ)) hS₁_pd.posSemidef hS₂_pd.posSemidef (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num)
  obtain ⟨hrand, _, _, _, _⟩ := multGaussianTVRandProg_spec (fun i ↦ (μ₁ i : ℝ))
    (fun i ↦ (μ₂ i : ℝ)) hS₁_pd.posSemidef hS₂_pd.posSemidef (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num) (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num)
  obtain ⟨_, _, _, _, _, _, happrox_prog, _⟩ := approxDiagMultGaussianTVDetProg_spec
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) μ₁ μ₂ S₁ S₂ hS₁_pd hS₂_pd
    (by norm_num) hD_lo hκ₁ hκ₂ s₂ 1 happrox₂ s₁ Q₀ happrox₁
  exact ⟨μ₁, μ₂, S₁, S₂, s₂, 1, s₁, Q₀, hS₁_pd, hS₂_pd, hnondiag, hne_exact, hD_lo, hκ₁, hκ₂,
    happrox₂, happrox₁, hdet, by linarith, happrox_prog⟩

end NonVacuityWitness

end Papers.arxiv_2503_11099
