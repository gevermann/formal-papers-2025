module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nam Anh Nguyen, Arnold Reusken,
   "Discretization error analysis for a radially symmetric harmonic map heat flow problem",
   arXiv:2503.03525, https://arxiv.org/abs/2503.03525, DOI:
   https://doi.org/10.1093/imanum/draf078. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_03525.Linearization

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Optimal-Order Discretization Error Bounds for Radial HMHF

This module formalizes Theorem `\label{mainthm}`, the inhomogeneous
discretization error extension (Remark 2.1), the discrete single-step increment bound used in
Section 5, and a Belavin–Polyakov non-vacuity witness for Nam Anh Nguyen and Arnold Reusken,
*Discretization error analysis for a radially symmetric harmonic map heat flow problem*
(`arXiv:2503.03525`, `HMHFdiscreteRevision.tex`).

Using the discrete radial Hardy–Poincaré coercivity inequality from `ScaledNorms`, the nonlinear
term `E₂` is absorbed directly into the radial stiffness bilinear form `h ⟨D C e^{n+1}, e^{n+1}⟩`,
establishing the optimal-order discretization error bound with an `(h, Δt)`-independent constant
`hmhfErrorConst`.

## Main declarations (in `Papers.arxiv_2503_03525`)

* `diagScaledL2Norm_discretizationError_sq_succ_le`
* `diagScaledL2Norm_discretizationError_le_hmhfCoreErrorConst_of_isInhomogeneous`,
  `diagScaledL2Norm_discretizationError_le_of_isInhomogeneous`,
  `diagScaledL2Norm_discretizationError_le`,
  `diagScaledL2Norm_discretizationError_le_of_sin_eq_sq`
* `diagScaledL2Norm_sub_succ_le`, `diagScaledL2Norm_sub_succ_le_hmhfErrorConst`
* `exists_nonvacuous_radialHMHF_error_witness`

## Source correspondence

`HMHFdiscreteRevision.tex`:
* Section 2 (Remark 2.1, lines 190–192):
  `diagScaledL2Norm_discretizationError_le_of_isInhomogeneous`.
* Section 4 (`\label{mainthm}`, lines 394–487):
  `diagScaledL2Norm_discretizationError_sq_succ_le`,
  `diagScaledL2Norm_discretizationError_le_hmhfCoreErrorConst_of_isInhomogeneous`,
  `diagScaledL2Norm_discretizationError_le`, `diagScaledL2Norm_discretizationError_le_of_sin_eq_sq`,
  `exists_nonvacuous_radialHMHF_error_witness`.
* Section 5 (line 571): `diagScaledL2Norm_sub_succ_le`,
  `diagScaledL2Norm_sub_succ_le_hmhfErrorConst`.

## Formalization Notes

See `README.md#formalization-notes` for how discrete radial Hardy–Poincaré coercivity bypasses
the missing `h^(-1/2)` factor in the standalone intermediate bound `\eqref{estE2}` / `\eqref{R5}`
to recover Theorem `\label{mainthm}` verbatim with `(h, Δt)`-independent `hmhfErrorConst`.
-/

@[expose] public section

open scoped Matrix Topology

namespace Papers.arxiv_2503_03525

/-! ### 1. Coercivity Absorption of `E₂` and One-Step Squared Error Recursion -/

private lemma norm_gridDiagPow_half_mulVec_le {N : ℕ} (v : Fin N → ℝ) :
    ‖gridDiagPow N (1 / 2) *ᵥ v‖ ≤ ‖v‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg v)).mpr fun i ↦ ?_
  rw [Real.norm_eq_abs, gridDiagPow_mulVec_apply, abs_mul,
    abs_of_pos (Real.rpow_pos_of_pos (gridPoint_pos N i) (1 / 2))]
  have hrp_le : (gridPoint N i) ^ (1 / 2 : ℝ) ≤ 1 :=
    Real.rpow_le_one (gridPoint_pos N i).le (gridPoint_le_one N i) (by norm_num)
  exact (mul_le_mul_of_nonneg_right hrp_le (abs_nonneg _)).trans
    ((one_mul _).trans_le (norm_le_pi_norm v i))

private lemma scaledL2Norm_neg {N : ℕ} (v : Fin N → ℝ) :
    scaledL2Norm (-v) = scaledL2Norm v := by
  have hneg : -v = (-1 : ℝ) • v := by simp
  rw [hneg, scaledL2Norm_smul, abs_neg, abs_one, one_mul]

private lemma one_le_inv_sqrt_log_two_mul_abs_log_meshStep {N : ℕ} (hN : 0 < N) :
    1 ≤ (1 / Real.sqrt (Real.log 2)) * |Real.log (meshStep N)| ^ (1 / 2 : ℝ) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hsq2_pos : 0 < Real.sqrt (Real.log 2) := Real.sqrt_pos.mpr hlog2_pos
  have hN1_ge_two : (2 : ℝ) ≤ (N : ℝ) + 1 := by
    exact_mod_cast (show 2 ≤ N + 1 by omega)
  have hlog_ge : Real.log 2 ≤ |Real.log (meshStep N)| := by
    rw [meshStep_def, one_div, Real.log_inv, abs_neg,
      abs_of_nonneg (hlog2_pos.trans_le (Real.log_le_log two_pos hN1_ge_two)).le]
    exact Real.log_le_log two_pos hN1_ge_two
  have hsqrt_le : Real.sqrt (Real.log 2) ≤ |Real.log (meshStep N)| ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    exact Real.sqrt_le_sqrt hlog_ge
  rw [one_div_mul_eq_div, le_div_iff₀ hsq2_pos, one_mul]
  exact hsqrt_le

private lemma neg_two_mul_scaledL2Inner_nonlinErrorSplitE2_le (N : ℕ) {T b α dα : ℝ}
    (hα : α ∈ Set.Ioo (1 / 2) 1) {u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hu : IsInhomogeneousRadialHMHFSolution T b u₀ u) (hreg : IsSmoothRadialHMHFProfile T u)
    {M n : ℕ} (hM : 0 < M) (hn : n < M) {uSeq : ℕ → Fin N → ℝ}
    (hbound : ∀ i : Fin N, (gridPoint N i) ^ (-α) * |uSeq n i| ≤ dα) :
    -2 * scaledL2Inner (nonlinErrorSplitE2 N T M u uSeq n)
        (gridDiagPow N (1 / 2) *ᵥ discretizationError N T M u uSeq (n + 1)) ≤
      (hmhfSecondSpaceLinConst T dα u ^ 2 / (2 * α - 1)) *
          diagScaledL2Norm (discretizationError N T M u uSeq n) ^ 2 +
        2 * scaledL2Inner
          ((gridDiagMatrix N * radialLinearMatrix N) *ᵥ
            discretizationError N T M u uSeq (n + 1))
          (discretizationError N T M u uSeq (n + 1)) := by
  set K : ℝ := hmhfSecondSpaceLinConst T dα u
  set β : ℝ := 2 * α - 1
  set e0 : Fin N → ℝ := discretizationError N T M u uSeq n
  set e1 : Fin N → ℝ := discretizationError N T M u uSeq (n + 1)
  have hβ_pos : 0 < β := by dsimp [β]; linarith [hα.1]
  have hβ_mem : β ∈ Set.Ioc 0 2 := ⟨hβ_pos, by dsimp [β]; linarith [hα.2]⟩
  have hterm : ∀ i : Fin N,
      -2 * (nonlinErrorSplitE2 N T M u uSeq n i * (gridDiagPow N (1 / 2) *ᵥ e1) i) ≤
        (K ^ 2 / β) * ((gridDiagPow N (1 / 2) *ᵥ e0) i * (gridDiagPow N (1 / 2) *ᵥ e0) i) +
          β * ((gridPoint N i) ^ β * (e1 i) ^ 2) := by
    intro i
    set x_i : ℝ := gridPoint N i
    have hxi_pos : 0 < x_i := gridPoint_pos N i
    have habsE2 := abs_nonlinErrorSplitE2_apply_le N hα hu hreg hM hn hbound i
    rw [gridDiagPow_mulVec_apply, gridDiagPow_mulVec_apply]
    have h1 : -(nonlinErrorSplitE2 N T M u uSeq n i * (x_i ^ (1 / 2 : ℝ) * e1 i)) ≤
        |nonlinErrorSplitE2 N T M u uSeq n i| * (x_i ^ (1 / 2 : ℝ) * |e1 i|) := by
      calc
        -(nonlinErrorSplitE2 N T M u uSeq n i * (x_i ^ (1 / 2 : ℝ) * e1 i))
          ≤ |nonlinErrorSplitE2 N T M u uSeq n i * (x_i ^ (1 / 2 : ℝ) * e1 i)| := neg_le_abs _
        _ = |nonlinErrorSplitE2 N T M u uSeq n i| * (x_i ^ (1 / 2 : ℝ) * |e1 i|) := by
            rw [abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hxi_pos _)]
    have h2 : |nonlinErrorSplitE2 N T M u uSeq n i| * (x_i ^ (1 / 2 : ℝ) * |e1 i|) ≤
        (K * (x_i ^ (1 / 2 : ℝ) * |e0 i|)) * (x_i ^ (α - 1 / 2) * |e1 i|) := by
      have hmul := mul_le_mul_of_nonneg_right habsE2
        (mul_nonneg (Real.rpow_nonneg hxi_pos.le (1 / 2 : ℝ)) (abs_nonneg (e1 i)))
      have hrp : x_i ^ (α - 1) * x_i ^ (1 / 2 : ℝ) = x_i ^ (α - 1 / 2) := by
        rw [← Real.rpow_add hxi_pos]; congr 1; ring
      refine hmul.trans_eq ?_
      change K * x_i ^ (α - 1) * (x_i ^ (1 / 2 : ℝ) * |e0 i|) * (x_i ^ (1 / 2 : ℝ) * |e1 i|) =
        (K * (x_i ^ (1 / 2 : ℝ) * |e0 i|)) * (x_i ^ (α - 1 / 2) * |e1 i|)
      rw [← hrp]
      ring
    set A : ℝ := K * (x_i ^ (1 / 2 : ℝ) * |e0 i|)
    set B : ℝ := x_i ^ (α - 1 / 2) * |e1 i|
    have hyoung : 2 * (A * B) ≤ A ^ 2 / β + β * B ^ 2 := by
      rw [show A ^ 2 / β + β * B ^ 2 = (A ^ 2 + β ^ 2 * B ^ 2) / β by field_simp [hβ_pos.ne'],
        le_div_iff₀ hβ_pos]
      nlinarith [sq_nonneg (A - β * B)]
    have hA_sq : A ^ 2 / β = (K ^ 2 / β) * ((x_i ^ (1 / 2 : ℝ) * e0 i) *
        (x_i ^ (1 / 2 : ℝ) * e0 i)) := by
      dsimp [A]
      rw [mul_pow, mul_pow, sq_abs]
      ring
    have hB_sq : B ^ 2 = x_i ^ β * (e1 i) ^ 2 := by
      dsimp [B, β]
      rw [mul_pow, sq_abs, ← Real.rpow_natCast (x_i ^ (α - 1 / 2)) 2, ← Real.rpow_mul hxi_pos.le]
      congr 1; congr 1; ring
    rw [hA_sq, hB_sq] at hyoung
    dsimp only [x_i] at h1 h2 hyoung ⊢
    linarith
  have hsum_le :
      -2 * scaledL2Inner (nonlinErrorSplitE2 N T M u uSeq n) (gridDiagPow N (1 / 2) *ᵥ e1) ≤
        (K ^ 2 / β) * diagScaledL2Norm e0 ^ 2 +
          β * (meshStep N * ∑ i : Fin N, (gridPoint N i) ^ β * (e1 i) ^ 2) := by
    rw [scaledL2Inner_def, diagScaledL2Norm_def, scaledL2Norm_sq, dotProduct, dotProduct]
    have hlhs : -2 * (meshStep N * ∑ i : Fin N,
        nonlinErrorSplitE2 N T M u uSeq n i * (gridDiagPow N (1 / 2) *ᵥ e1) i) =
        meshStep N * ∑ i : Fin N,
          (-2 * (nonlinErrorSplitE2 N T M u uSeq n i * (gridDiagPow N (1 / 2) *ᵥ e1) i)) := by
      calc
        -2 * (meshStep N * ∑ i : Fin N,
            nonlinErrorSplitE2 N T M u uSeq n i * (gridDiagPow N (1 / 2) *ᵥ e1) i)
          = meshStep N * (-2 * ∑ i : Fin N,
              nonlinErrorSplitE2 N T M u uSeq n i * (gridDiagPow N (1 / 2) *ᵥ e1) i) := by ring
        _ = meshStep N * ∑ i : Fin N,
              (-2 * (nonlinErrorSplitE2 N T M u uSeq n i * (gridDiagPow N (1 / 2) *ᵥ e1) i)) := by
            congr 1
            exact Finset.mul_sum _ _ _
    have hrhs : (K ^ 2 / β) * (meshStep N * ∑ i : Fin N,
          (gridDiagPow N (1 / 2) *ᵥ e0) i * (gridDiagPow N (1 / 2) *ᵥ e0) i) +
        β * (meshStep N * ∑ i : Fin N, (gridPoint N i) ^ β * (e1 i) ^ 2) =
        meshStep N * ∑ i : Fin N,
          ((K ^ 2 / β) * ((gridDiagPow N (1 / 2) *ᵥ e0) i * (gridDiagPow N (1 / 2) *ᵥ e0) i) +
            β * ((gridPoint N i) ^ β * (e1 i) ^ 2)) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring
    rw [hlhs, hrhs]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hterm i) (meshStep_pos N).le
  have hcoerc := meshStep_mul_sum_gridPoint_rpow_mul_sq_le_radialStiffness hβ_mem e1
  have hmul_c : β * (meshStep N * ∑ i : Fin N, (gridPoint N i) ^ β * (e1 i) ^ 2) ≤
      2 * scaledL2Inner ((gridDiagMatrix N * radialLinearMatrix N) *ᵥ e1) e1 := by
    calc
      β * (meshStep N * ∑ i : Fin N, (gridPoint N i) ^ β * (e1 i) ^ 2)
        ≤ β * ((2 / β) * scaledL2Inner ((gridDiagMatrix N * radialLinearMatrix N) *ᵥ e1) e1) :=
          mul_le_mul_of_nonneg_left hcoerc hβ_pos.le
      _ = 2 * scaledL2Inner ((gridDiagMatrix N * radialLinearMatrix N) *ᵥ e1) e1 := by
          field_simp [hβ_pos.ne']
  linarith

private lemma scaledL2Norm_hmhfCombinedResidual_le {N : ℕ} (hN : 0 < N) {T b : ℝ}
    {u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ} (hu : IsInhomogeneousRadialHMHFSolution T b u₀ u)
    (hreg : IsSmoothRadialHMHFProfile T u) {M n : ℕ} (hM : 0 < M) (hn : n < M) :
    scaledL2Norm
        (-nonlinErrorSplitE1 N T M u n -
          timeStep T M • (gridDiagPow N (1 / 2) *ᵥ timeTruncError N T M u n) +
          meshStep N ^ 2 •
            (gridDiagPow N (1 / 2) *ᵥ secondSpaceTruncError N b u (timeNode T M (n + 1))) +
          meshStep N ^ 2 •
            (gridDiagPow N (-1 / 2) *ᵥ firstSpaceTruncError N b u (timeNode T M (n + 1)))) ≤
      (hmhfFirstSpaceLinConst T u + hmhfTruncConst T u) *
        (timeStep T M + meshStep N ^ 2 * |Real.log (meshStep N)| ^ (1 / 2 : ℝ)) := by
  rcases (isInhomogeneousRadialHMHFSolution_def T b u₀ u).mp hu with ⟨hT, -, -, -, -, -, -, hbc, -⟩
  rcases hreg with ⟨hx_reg, ht_reg, hx_bdd, ht_bdd⟩
  have hdt_pos : 0 < timeStep T M := timeStep_pos hT hM
  have hh_pos : 0 < meshStep N := meshStep_pos N
  have hC1_nn : 0 ≤ hmhfFirstSpaceLinConst T u := hmhfFirstSpaceLinConst_nonneg T u
  have ha1 := scaledL2Norm_add_le
    (-nonlinErrorSplitE1 N T M u n -
      timeStep T M • (gridDiagPow N (1 / 2) *ᵥ timeTruncError N T M u n) +
      meshStep N ^ 2 •
        (gridDiagPow N (1 / 2) *ᵥ secondSpaceTruncError N b u (timeNode T M (n + 1))))
    (meshStep N ^ 2 •
      (gridDiagPow N (-1 / 2) *ᵥ firstSpaceTruncError N b u (timeNode T M (n + 1))))
  have ha2 := scaledL2Norm_add_le
    (-nonlinErrorSplitE1 N T M u n -
      timeStep T M • (gridDiagPow N (1 / 2) *ᵥ timeTruncError N T M u n))
    (meshStep N ^ 2 •
      (gridDiagPow N (1 / 2) *ᵥ secondSpaceTruncError N b u (timeNode T M (n + 1))))
  have ha3 := scaledL2Norm_sub_le
    (-nonlinErrorSplitE1 N T M u n)
    (timeStep T M • (gridDiagPow N (1 / 2) *ᵥ timeTruncError N T M u n))
  rw [scaledL2Norm_neg, scaledL2Norm_smul, abs_of_pos hdt_pos] at ha3
  rw [scaledL2Norm_smul, abs_of_pos (sq_pos_of_pos hh_pos)] at ha2 ha1
  have ht1 : timeNode T M (n + 1) ∈ Set.Icc 0 T :=
    timeNode_mem_Icc hT.le hM (Nat.succ_le_of_lt hn)
  have hE1 := scaledL2Norm_nonlinErrorSplitE1_le N hu ⟨hx_reg, ht_reg, hx_bdd, ht_bdd⟩ hM hn
  have htt : scaledL2Norm (gridDiagPow N (1 / 2) *ᵥ timeTruncError N T M u n) ≤
      (1 / 2) * partialTSupNorm 2 T u :=
    (scaledL2Norm_le_norm _).trans ((norm_gridDiagPow_half_mulVec_le _).trans
      (norm_timeTruncError_le N hT hM hn ht_reg (ht_bdd 2 (by decide))))
  have hs2 : scaledL2Norm
      (gridDiagPow N (1 / 2) *ᵥ secondSpaceTruncError N b u (timeNode T M (n + 1))) ≤
      (1 / 12) * partialXSupNorm 4 T u :=
    (scaledL2Norm_le_norm _).trans ((norm_gridDiagPow_half_mulVec_le _).trans
      (norm_secondSpaceTruncError_le N ht1 (hbc _ ht1).1 (hbc _ ht1).2 (hx_reg _ ht1)
        (hx_bdd 4 (by decide))))
  have hs1 : scaledL2Norm
      (gridDiagPow N (-1 / 2) *ᵥ firstSpaceTruncError N b u (timeNode T M (n + 1))) ≤
      (1 / 6) * Real.sqrt (1 / Real.log 2 + 1) * partialXSupNorm 3 T u *
        |Real.log (meshStep N)| ^ (1 / 2 : ℝ) :=
    scaledL2Norm_gridDiagPow_neg_half_firstSpaceTruncError_le hN ht1 (hbc _ ht1).1
      (hbc _ ht1).2 ((hx_reg _ ht1).of_le (by norm_num)) (hx_bdd 3 (by decide))
  have hlog_fac := one_le_inv_sqrt_log_two_mul_abs_log_meshStep hN
  set k : ℝ := 1 / Real.sqrt (Real.log 2) + 1
  set A4 : ℝ := (1 / 12) * partialXSupNorm 4 T u
  set A3 : ℝ := (1 / 6) * Real.sqrt (1 / Real.log 2 + 1) * partialXSupNorm 3 T u
  set L : ℝ := |Real.log (meshStep N)| ^ (1 / 2 : ℝ)
  have hL_nn : 0 ≤ L := Real.rpow_nonneg (abs_nonneg _) _
  have hA4_nn : 0 ≤ A4 := mul_nonneg (by norm_num) (partialXSupNorm_nonneg 4 T u)
  have hA3_nn : 0 ≤ A3 := by
    dsimp [A3]
    have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
    have hx3 := partialXSupNorm_nonneg 3 T u
    positivity
  have h1_le_kL : 1 ≤ k * L :=
    hlog_fac.trans (mul_le_mul_of_nonneg_right (by dsimp [k]; linarith) hL_nn)
  have hL_le_kL : L ≤ k * L :=
    le_mul_of_one_le_left hL_nn
      (by dsimp [k]; linarith [div_nonneg zero_le_one (Real.sqrt_nonneg (Real.log 2))])
  have hspace_comb :
      meshStep N ^ 2 * A4 + meshStep N ^ 2 * (A3 * L) ≤ k * (A4 + A3) * (meshStep N ^ 2 * L) := by
    have hc : A4 + A3 * L ≤ k * (A4 + A3) * L := by
      linarith [le_mul_of_one_le_right hA4_nn h1_le_kL,
        mul_le_mul_of_nonneg_left hL_le_kL hA3_nn]
    linarith [mul_le_mul_of_nonneg_left hc (sq_nonneg (meshStep N))]
  have hdt_le_sum : timeStep T M ≤ timeStep T M + meshStep N ^ 2 * L :=
    le_add_of_nonneg_right (mul_nonneg (sq_nonneg (meshStep N)) hL_nn)
  have htrunc_le : timeStep T M * ((1 / 2) * partialTSupNorm 2 T u) +
      meshStep N ^ 2 * A4 + meshStep N ^ 2 * (A3 * L) ≤
      hmhfTruncConst T u * (timeStep T M + meshStep N ^ 2 * L) := by
    rw [hmhfTruncConst_def]
    have ht2_nn := partialTSupNorm_nonneg 2 T u
    have ht_term :=
      mul_le_mul_of_nonneg_left hdt_le_sum (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) ht2_nn)
    have hextra : 0 ≤ k * (A4 + A3) * timeStep T M :=
      mul_nonneg (mul_nonneg (by dsimp [k]; positivity) (add_nonneg hA4_nn hA3_nn)) hdt_pos.le
    change timeStep T M * ((1 / 2) * partialTSupNorm 2 T u) +
        meshStep N ^ 2 * A4 + meshStep N ^ 2 * (A3 * L) ≤
      ((1 / 2) * partialTSupNorm 2 T u + k * (A4 + A3)) * (timeStep T M + meshStep N ^ 2 * L)
    rw [add_mul, mul_add (k * (A4 + A3)), mul_comm (timeStep T M)]
    linarith
  have hE1_le : hmhfFirstSpaceLinConst T u * timeStep T M ≤
      hmhfFirstSpaceLinConst T u * (timeStep T M + meshStep N ^ 2 * L) :=
    mul_le_mul_of_nonneg_left hdt_le_sum hC1_nn
  have hmul_tt := mul_le_mul_of_nonneg_left htt hdt_pos.le
  have hmul_s2 := mul_le_mul_of_nonneg_left hs2 (sq_nonneg (meshStep N))
  have hmul_s1 := mul_le_mul_of_nonneg_left hs1 (sq_nonneg (meshStep N))
  rw [add_mul]
  linarith

/-- One-step squared error recursion via discrete Hardy–Poincaré coercivity:
`‖e^{n+1}‖_{D, h}^2 ≤ (1 + (1 / T + K^2 / (2α - 1)) Δt) ‖e^n‖_{D, h}^2 +`
`2 T Δt ((C_{E₁} + C_trunc) (Δt + h^2 |ln h|^(1/2)))^2`. -/
theorem diagScaledL2Norm_discretizationError_sq_succ_le (N : ℕ) {T b α dα : ℝ}
    (hα : α ∈ Set.Ioo (1 / 2) 1) {u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hu : IsInhomogeneousRadialHMHFSolution T b u₀ u) (hreg : IsSmoothRadialHMHFProfile T u)
    {M n : ℕ} (hM : 0 < M) (hn : n < M) {uSeq : ℕ → Fin N → ℝ}
    (hsol : IsInhomogeneousDiscreteHMHFSolution N M T b u₀ uSeq)
    (hu_pi : ‖uSeq n‖ ≤ Real.pi / 2)
    (hbound : ∀ i : Fin N, (gridPoint N i) ^ (-α) * |uSeq n i| ≤ dα) :
    diagScaledL2Norm (discretizationError N T M u uSeq (n + 1)) ^ 2 ≤
      (1 + (1 / T + hmhfSecondSpaceLinConst T dα u ^ 2 / (2 * α - 1)) * timeStep T M) *
          diagScaledL2Norm (discretizationError N T M u uSeq n) ^ 2 +
        2 * T * timeStep T M *
          ((hmhfFirstSpaceLinConst T u + hmhfTruncConst T u) *
            (timeStep T M + meshStep N ^ 2 * |Real.log (meshStep N)| ^ (1 / 2 : ℝ))) ^ 2 := by
  have hT : 0 < T := ((isInhomogeneousRadialHMHFSolution_def T b u₀ u).mp hu).1
  have hdt_pos : 0 < timeStep T M := timeStep_pos hT hM
  have hh_pos : 0 < meshStep N := meshStep_pos N
  have hdt_le_T : timeStep T M ≤ T := by
    rw [timeStep_def, div_le_iff₀ (Nat.cast_pos.mpr hM)]
    exact le_mul_of_one_le_right hT.le (by exact_mod_cast hM)
  have hC1_nn : 0 ≤ hmhfFirstSpaceLinConst T u := hmhfFirstSpaceLinConst_nonneg T u
  have hCt_nn : 0 ≤ hmhfTruncConst T u := hmhfTruncConst_nonneg T u
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have hzero : ∀ v : Fin 0 → ℝ, diagScaledL2Norm v = 0 := fun v ↦ by
      simp [diagScaledL2Norm_def, scaledL2Norm_def]
    rw [hzero, hzero, sq (0 : ℝ), mul_zero, mul_zero, zero_add]
    exact mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hT.le) hdt_pos.le) (sq_nonneg _)
  · set dt : ℝ := timeStep T M
    set h : ℝ := meshStep N
    set e0 : Fin N → ℝ := discretizationError N T M u uSeq n
    set e1 : Fin N → ℝ := discretizationError N T M u uSeq (n + 1)
    set w0 : Fin N → ℝ := gridDiagPow N (1 / 2) *ᵥ e0
    set w1 : Fin N → ℝ := gridDiagPow N (1 / 2) *ᵥ e1
    set R : Fin N → ℝ :=
      -nonlinErrorSplitE1 N T M u n -
        dt • (gridDiagPow N (1 / 2) *ᵥ timeTruncError N T M u n) +
        h ^ 2 • (gridDiagPow N (1 / 2) *ᵥ secondSpaceTruncError N b u (timeNode T M (n + 1))) +
        h ^ 2 • (gridDiagPow N (-1 / 2) *ᵥ firstSpaceTruncError N b u (timeNode T M (n + 1)))
    have hstep := scaled_discretizationError_step_eq_of_isInhomogeneous N hu hsol hM hn
    have hstep_R :
        symmStepMatrix N dt (uSeq n) *ᵥ w1 =
          w0 - dt • nonlinErrorSplitE2 N T M u uSeq n + dt • R := by
      rw [hstep]
      ext i
      dsimp only [w0, e0, R, dt, h]
      simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have hlhs_coerc :
        diagScaledL2Norm e1 ^ 2 +
            dt * scaledL2Inner ((gridDiagMatrix N * radialLinearMatrix N) *ᵥ e1) e1 ≤
          scaledL2Inner (symmStepMatrix N dt (uSeq n) *ᵥ w1) w1 := by
      have hlin_vec :
          (gridDiagPow N (1 / 2) * radialLinearMatrix N * gridDiagPow N (-1 / 2)) *ᵥ w1 =
            gridDiagPow N (1 / 2) *ᵥ (radialLinearMatrix N *ᵥ e1) := by
        dsimp only [w1]
        rw [Matrix.mulVec_mulVec, Matrix.mul_assoc (gridDiagPow N (1 / 2) * radialLinearMatrix N),
          gridDiagPow_mul_gridDiagPow, show (-1 / 2 : ℝ) + 1 / 2 = 0 by ring, gridDiagPow_zero,
          Matrix.mul_one, ← Matrix.mulVec_mulVec]
      rw [diagScaledL2Norm_def, scaledL2Norm_sq]
      change meshStep N * (w1 ⬝ᵥ w1) +
          dt * scaledL2Inner ((gridDiagMatrix N * radialLinearMatrix N) *ᵥ e1) e1 ≤
        scaledL2Inner (symmStepMatrix N dt (uSeq n) *ᵥ w1) w1
      simp only [scaledL2Inner_def, symmStepMatrix_def, symmSpatialMatrix_def,
        Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, hlin_vec,
        dotProduct]
      have hlhs_sum :
          meshStep N * ∑ i : Fin N, w1 i * w1 i +
              dt * (meshStep N * ∑ i : Fin N,
                ((gridDiagMatrix N * radialLinearMatrix N) *ᵥ e1) i * e1 i) =
            meshStep N * ∑ i : Fin N,
              (w1 i * w1 i +
                dt * (((gridDiagMatrix N * radialLinearMatrix N) *ᵥ e1) i * e1 i)) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        ring
      rw [hlhs_sum]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) hh_pos.le
      have hlhs_i : ((gridDiagMatrix N * radialLinearMatrix N) *ᵥ e1) i * e1 i =
          (gridPoint N i ^ (1 / 2 : ℝ) * (radialLinearMatrix N *ᵥ e1) i) * w1 i := by
        dsimp only [w1]
        rw [← Matrix.mulVec_mulVec, gridDiagMatrix_def, Matrix.mulVec_diagonal,
          gridDiagPow_mulVec_apply]
        have hsq : gridPoint N i ^ (1 / 2 : ℝ) * gridPoint N i ^ (1 / 2 : ℝ) = gridPoint N i := by
          rw [← Real.rpow_add (gridPoint_pos N i), show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num,
            Real.rpow_one]
        calc
          gridPoint N i * (radialLinearMatrix N *ᵥ e1) i * e1 i
            = (gridPoint N i ^ (1 / 2 : ℝ) * gridPoint N i ^ (1 / 2 : ℝ)) *
                (radialLinearMatrix N *ᵥ e1) i * e1 i := by rw [hsq]
          _ = (gridPoint N i ^ (1 / 2 : ℝ) * (radialLinearMatrix N *ᵥ e1) i) *
                (gridPoint N i ^ (1 / 2 : ℝ) * e1 i) := by ring
      have hnonlin_i : ((nonlinDiagMatrix (uSeq n) * gridDiagPow N (-2)) *ᵥ w1) i =
          hmhfNonlinFactor (uSeq n i) * (gridPoint N i) ^ (-2 : ℝ) * w1 i := by
        rw [nonlinDiagMatrix_def, gridDiagPow_def, Matrix.diagonal_mul_diagonal,
          Matrix.mulVec_diagonal]
      have hrhs_i :
          (w1 + dt • (gridDiagPow N (1 / 2) *ᵥ (radialLinearMatrix N *ᵥ e1) +
            (nonlinDiagMatrix (uSeq n) * gridDiagPow N (-2)) *ᵥ w1)) i * w1 i =
            (w1 i * w1 i +
              dt * ((gridPoint N i ^ (1 / 2 : ℝ) * (radialLinearMatrix N *ᵥ e1) i) * w1 i)) +
              dt * hmhfNonlinFactor (uSeq n i) * (gridPoint N i) ^ (-2 : ℝ) * (w1 i * w1 i) := by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, gridDiagPow_mulVec_apply, hnonlin_i]
        ring
      have hg_nn : 0 ≤ hmhfNonlinFactor (uSeq n i) :=
        hmhfNonlinFactor_nonneg_of_abs_le_pi_div_two
          ((Real.norm_eq_abs _ ▸ norm_le_pi_norm (uSeq n) i).trans hu_pi)
      rw [hlhs_i, hrhs_i]
      exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg (mul_nonneg hdt_pos.le hg_nn)
        (Real.rpow_nonneg (gridPoint_pos N i).le (-2 : ℝ))) (mul_self_nonneg (w1 i)))
    have hRw_split : scaledL2Inner R w1 = scaledL2Inner R w0 + scaledL2Inner R (w1 - w0) := by
      rw [scaledL2Inner_def, scaledL2Inner_def, scaledL2Inner_def, ← mul_add, ← dotProduct_add]
      congr 2; ext i; simp
    have hpair_eq :
        2 * scaledL2Inner (symmStepMatrix N dt (uSeq n) *ᵥ w1) w1 - 2 * scaledL2Inner w0 w1 =
          -2 * dt * scaledL2Inner (nonlinErrorSplitE2 N T M u uSeq n) w1 +
            2 * dt * scaledL2Inner R w0 + 2 * dt * scaledL2Inner R (w1 - w0) := by
      rw [hstep_R, scaledL2Inner_add_left, scaledL2Inner_sub_left,
        scaledL2Inner_smul_left, scaledL2Inner_smul_left, hRw_split]
      ring
    have hpol := two_mul_scaledL2Inner_sub_left w1 w0
    rw [scaledL2Inner_sub_left, scaledL2Inner_self, ← diagScaledL2Norm_def e0,
      ← diagScaledL2Norm_def e1] at hpol
    have hE2_dist :
        -2 * dt * scaledL2Inner (nonlinErrorSplitE2 N T M u uSeq n) w1 ≤
          dt * (hmhfSecondSpaceLinConst T dα u ^ 2 / (2 * α - 1)) * diagScaledL2Norm e0 ^ 2 +
            2 * dt * scaledL2Inner ((gridDiagMatrix N * radialLinearMatrix N) *ᵥ e1) e1 := by
      have hraw := mul_le_mul_of_nonneg_left
        (neg_two_mul_scaledL2Inner_nonlinErrorSplitE2_le N hα hu hreg hM hn hbound) hdt_pos.le
      change dt * (-2 * scaledL2Inner (nonlinErrorSplitE2 N T M u uSeq n) w1) ≤
        dt * ((hmhfSecondSpaceLinConst T dα u ^ 2 / (2 * α - 1)) * diagScaledL2Norm e0 ^ 2 +
          2 * scaledL2Inner ((gridDiagMatrix N * radialLinearMatrix N) *ᵥ e1) e1) at hraw
      linarith
    have hRw0 : 2 * dt * scaledL2Inner R w0 ≤
        (dt / T) * diagScaledL2Norm e0 ^ 2 + (dt * T) * scaledL2Norm R ^ 2 := by
      have h1 : scaledL2Inner R w0 ≤ scaledL2Norm R * scaledL2Norm w0 :=
        (le_abs_self _).trans (abs_scaledL2Inner_le_mul_scaledL2Norm R w0)
      have hy : 2 * (scaledL2Norm R * scaledL2Norm w0) ≤
          scaledL2Norm w0 ^ 2 / T + T * scaledL2Norm R ^ 2 := by
        rw [show scaledL2Norm w0 ^ 2 / T + T * scaledL2Norm R ^ 2 =
            (scaledL2Norm w0 ^ 2 + T ^ 2 * scaledL2Norm R ^ 2) / T by field_simp [hT.ne'],
          le_div_iff₀ hT]
        nlinarith [sq_nonneg (scaledL2Norm w0 - T * scaledL2Norm R)]
      have hmul := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left h1 zero_le_two).trans hy)
        hdt_pos.le
      rw [← diagScaledL2Norm_def e0] at hmul
      linarith [show dt * (diagScaledL2Norm e0 ^ 2 / T + T * scaledL2Norm R ^ 2) =
        (dt / T) * diagScaledL2Norm e0 ^ 2 + (dt * T) * scaledL2Norm R ^ 2 by ring]
    have hRdiff : 2 * dt * scaledL2Inner R (w1 - w0) ≤
        (dt * T) * scaledL2Norm R ^ 2 + scaledL2Norm (w1 - w0) ^ 2 := by
      have hcs := (le_abs_self _).trans (abs_scaledL2Inner_le_mul_scaledL2Norm R (w1 - w0))
      have hmul := mul_le_mul_of_nonneg_left hcs (mul_nonneg zero_le_two hdt_pos.le)
      have h1 : 2 * dt * scaledL2Inner R (w1 - w0) ≤
          dt ^ 2 * scaledL2Norm R ^ 2 + scaledL2Norm (w1 - w0) ^ 2 := by
        nlinarith [sq_nonneg (dt * scaledL2Norm R - scaledL2Norm (w1 - w0))]
      have hdt_sq : dt ^ 2 * scaledL2Norm R ^ 2 ≤ (dt * T) * scaledL2Norm R ^ 2 :=
        mul_le_mul_of_nonneg_right
          (by rw [sq]; exact mul_le_mul_of_nonneg_left hdt_le_T hdt_pos.le) (sq_nonneg _)
      linarith
    have hR_bound : scaledL2Norm R ≤
        (hmhfFirstSpaceLinConst T u + hmhfTruncConst T u) *
          (dt + h ^ 2 * |Real.log h| ^ (1 / 2 : ℝ)) :=
      scaledL2Norm_hmhfCombinedResidual_le hN hu hreg hM hn
    have hR_sq : scaledL2Norm R ^ 2 ≤
        ((hmhfFirstSpaceLinConst T u + hmhfTruncConst T u) *
          (dt + h ^ 2 * |Real.log h| ^ (1 / 2 : ℝ))) ^ 2 := by
      refine sq_le_sq.mpr ?_
      rw [abs_of_nonneg (scaledL2Norm_nonneg R),
        abs_of_nonneg (mul_nonneg (add_nonneg hC1_nn hCt_nn)
          (add_nonneg hdt_pos.le (mul_nonneg (sq_nonneg h) (Real.rpow_nonneg (abs_nonneg _) _))))]
      exact hR_bound
    have hR_sq_mul := mul_le_mul_of_nonneg_left hR_sq
      (mul_nonneg (mul_nonneg zero_le_two hT.le) hdt_pos.le)
    have hcomb_eq :
        diagScaledL2Norm e0 ^ 2 +
            dt * (hmhfSecondSpaceLinConst T dα u ^ 2 / (2 * α - 1)) * diagScaledL2Norm e0 ^ 2 +
            (dt / T) * diagScaledL2Norm e0 ^ 2 +
            ((dt * T) * scaledL2Norm R ^ 2 + (dt * T) * scaledL2Norm R ^ 2) =
          (1 + (1 / T + hmhfSecondSpaceLinConst T dα u ^ 2 / (2 * α - 1)) * dt) *
              diagScaledL2Norm e0 ^ 2 +
            2 * T * dt * scaledL2Norm R ^ 2 := by ring
    have hcoerc2 := mul_le_mul_of_nonneg_left hlhs_coerc zero_le_two
    change diagScaledL2Norm e1 ^ 2 ≤
      (1 + (1 / T + hmhfSecondSpaceLinConst T dα u ^ 2 / (2 * α - 1)) * dt) *
          diagScaledL2Norm e0 ^ 2 +
        2 * T * dt *
          ((hmhfFirstSpaceLinConst T u + hmhfTruncConst T u) *
            (dt + h ^ 2 * |Real.log h| ^ (1 / 2 : ℝ))) ^ 2
    linarith

/-! ### 4. Discrete Grönwall Induction and Global Error Bounds -/

private lemma discrete_gronwall_le {e : ℕ → ℝ} {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (he0 : e 0 ≤ 0) {M : ℕ} (hstep : ∀ k < M, e (k + 1) ≤ (1 + A) * e k + B) {n : ℕ}
    (hn : n ≤ M) : e n ≤ (n : ℝ) * Real.exp ((n : ℝ) * A) * B := by
  induction n with
  | zero => simpa using he0
  | succ k ih =>
      have hk_lt : k < M := Nat.lt_of_succ_le hn
      have h1 := hstep k hk_lt
      have h2 := ih hk_lt.le
      have h1A_nn : 0 ≤ 1 + A := by linarith
      have hexp1 : 1 + A ≤ Real.exp A := by
        simpa [add_comm] using Real.add_one_le_exp A
      have hexp_k : (1 + A) * Real.exp ((k : ℝ) * A) ≤ Real.exp (((k + 1 : ℕ) : ℝ) * A) := by
        calc
          (1 + A) * Real.exp ((k : ℝ) * A) ≤ Real.exp A * Real.exp ((k : ℝ) * A) :=
            mul_le_mul_of_nonneg_right hexp1 (Real.exp_pos _).le
          _ = Real.exp (A + (k : ℝ) * A) := (Real.exp_add A ((k : ℝ) * A)).symm
          _ = Real.exp (((k + 1 : ℕ) : ℝ) * A) := by
              push_cast; congr 1; ring
      have hexp_one : 1 ≤ Real.exp (((k + 1 : ℕ) : ℝ) * A) :=
        Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) hA)
      calc
        e (k + 1) ≤ (1 + A) * e k + B := h1
        _ ≤ (1 + A) * ((k : ℝ) * Real.exp ((k : ℝ) * A) * B) + B := by
            gcongr
        _ = (k : ℝ) * ((1 + A) * Real.exp ((k : ℝ) * A)) * B + 1 * B := by ring
        _ ≤ (k : ℝ) * Real.exp (((k + 1 : ℕ) : ℝ) * A) * B +
              Real.exp (((k + 1 : ℕ) : ℝ) * A) * B :=
            add_le_add
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hexp_k (Nat.cast_nonneg _)) hB)
              (mul_le_mul_of_nonneg_right hexp_one hB)
        _ = ((k + 1 : ℕ) : ℝ) * Real.exp (((k + 1 : ℕ) : ℝ) * A) * B := by
            push_cast; ring

/-- Sharp `(h, Δt)`-independent core inhomogeneous error bound (Remark 2.1):
`‖e^n‖_{D, h} ≤ hmhfCoreErrorConst T α d_α u * (Δt + h^2 |ln h|^(1/2))` under
`max ‖u(·, 0)‖_∞ |b| ≤ c_α` with `d_α = max ‖D^(-α) u(·, 0)‖_∞ |b|`. -/
theorem diagScaledL2Norm_discretizationError_le_hmhfCoreErrorConst_of_isInhomogeneous (N : ℕ)
    {T b α : ℝ} (hα : α ∈ Set.Ioo (1 / 2) 1) {u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hu : IsInhomogeneousRadialHMHFSolution T b u₀ u) (hreg : IsSmoothRadialHMHFProfile T u)
    (hu₀ : max ‖gridRestrict N u₀‖ |b| ≤ criticalThreshold α) {M : ℕ} (hM : 0 < M)
    {uSeq : ℕ → Fin N → ℝ} (hsol : IsInhomogeneousDiscreteHMHFSolution N M T b u₀ uSeq)
    {n : ℕ} (hn : n ≤ M) :
    diagScaledL2Norm (discretizationError N T M u uSeq n) ≤
      hmhfCoreErrorConst T α (max ‖gridDiagPow N (-α) *ᵥ gridRestrict N u₀‖ |b|) u *
        (timeStep T M + meshStep N ^ 2 * |Real.log (meshStep N)| ^ (1 / 2 : ℝ)) := by
  rcases (isInhomogeneousRadialHMHFSolution_def T b u₀ u).mp hu with
    ⟨hT, -, -, -, -, -, hinit, -, -⟩
  have hα_ico : α ∈ Set.Ico (0 : ℝ) 1 := ⟨by linarith [hα.1], hα.2⟩
  set dα : ℝ := max ‖gridDiagPow N (-α) *ᵥ gridRestrict N u₀‖ |b|
  set K : ℝ := hmhfSecondSpaceLinConst T dα u
  set rate : ℝ := 1 / T + K ^ 2 / (2 * α - 1)
  set E : ℝ := timeStep T M + meshStep N ^ 2 * |Real.log (meshStep N)| ^ (1 / 2 : ℝ)
  set Csum : ℝ := hmhfFirstSpaceLinConst T u + hmhfTruncConst T u
  have hdt_pos : 0 < timeStep T M := timeStep_pos hT hM
  have h2a_pos : 0 < 2 * α - 1 := by linarith [hα.1]
  have hrate_nn : 0 ≤ rate := by dsimp [rate]; positivity
  have hA_nn : 0 ≤ rate * timeStep T M := mul_nonneg hrate_nn hdt_pos.le
  have hE_nn : 0 ≤ E :=
    add_nonneg hdt_pos.le (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (abs_nonneg _) _))
  have hCsum_nn : 0 ≤ Csum :=
    add_nonneg (hmhfFirstSpaceLinConst_nonneg T u) (hmhfTruncConst_nonneg T u)
  have hB_nn : 0 ≤ 2 * T * timeStep T M * (Csum * E) ^ 2 := by positivity
  have he0 : diagScaledL2Norm (discretizationError N T M u uSeq 0) ^ 2 ≤ 0 := by
    rw [discretizationError_zero_of_isInhomogeneousDiscreteHMHFSolution hsol hinit]
    simp [diagScaledL2Norm_def, scaledL2Norm_def]
  have hgron := discrete_gronwall_le
    (e := fun k ↦ diagScaledL2Norm (discretizationError N T M u uSeq k) ^ 2)
    hA_nn hB_nn he0 (M := M) (fun k hk ↦ ?_) hn
  · have hndt_le_T : (n : ℝ) * timeStep T M ≤ T := by
      rw [timeStep_def, ← mul_div_assoc, div_le_iff₀ (Nat.cast_pos.mpr hM), mul_comm]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hn) hT.le
    have hexp_le :
        Real.exp ((n : ℝ) * (rate * timeStep T M)) ≤
          Real.exp (1 + K ^ 2 * T / (2 * α - 1)) := by
      refine Real.exp_le_exp.mpr ?_
      have h1 : (n : ℝ) * (rate * timeStep T M) = rate * ((n : ℝ) * timeStep T M) := by ring
      have h2 : rate * T = 1 + K ^ 2 * T / (2 * α - 1) := by
        dsimp [rate]; field_simp [hT.ne', h2a_pos.ne']
      rw [h1, ← h2]
      exact mul_le_mul_of_nonneg_left hndt_le_T hrate_nn
    have hsq_bound : diagScaledL2Norm (discretizationError N T M u uSeq n) ^ 2 ≤
        (hmhfCoreErrorConst T α dα u * E) ^ 2 := by
      refine hgron.trans ?_
      have hrhs_sq : (hmhfCoreErrorConst T α dα u * E) ^ 2 =
          T * Real.exp (1 + K ^ 2 * T / (2 * α - 1)) * (2 * T * (Csum * E) ^ 2) := by
        rw [hmhfCoreErrorConst_def]
        dsimp only [K, Csum]
        have hexp_sq :
            Real.exp (1 / 2 + K ^ 2 * T / (2 * (2 * α - 1))) ^ 2 =
              Real.exp (1 + K ^ 2 * T / (2 * α - 1)) := by
          rw [sq, ← Real.exp_add]
          congr 1
          field_simp [h2a_pos.ne']
          ring
        have hsqrt2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
        calc
          (Real.sqrt 2 * T * Real.exp (1 / 2 + K ^ 2 * T / (2 * (2 * α - 1))) * Csum * E) ^ 2
            = Real.sqrt 2 ^ 2 * T ^ 2 *
                Real.exp (1 / 2 + K ^ 2 * T / (2 * (2 * α - 1))) ^ 2 * (Csum * E) ^ 2 := by ring
          _ = 2 * T ^ 2 * Real.exp (1 + K ^ 2 * T / (2 * α - 1)) * (Csum * E) ^ 2 := by
                rw [hsqrt2_sq, hexp_sq]
          _ = T * Real.exp (1 + K ^ 2 * T / (2 * α - 1)) * (2 * T * (Csum * E) ^ 2) := by ring
      rw [hrhs_sq]
      calc
        (n : ℝ) * Real.exp ((n : ℝ) * (rate * timeStep T M)) *
            (2 * T * timeStep T M * (Csum * E) ^ 2)
          = ((n : ℝ) * timeStep T M) * Real.exp ((n : ℝ) * (rate * timeStep T M)) *
              (2 * T * (Csum * E) ^ 2) := by ring
        _ ≤ T * Real.exp (1 + K ^ 2 * T / (2 * α - 1)) * (2 * T * (Csum * E) ^ 2) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul hndt_le_T hexp_le (Real.exp_pos _).le hT.le)
              (by positivity)
    exact (sq_le_sq₀ (diagScaledL2Norm_nonneg _)
      (mul_nonneg (hmhfCoreErrorConst_nonneg hT.le α dα u) hE_nn)).mp hsq_bound
  · have h0_eq : uSeq 0 = gridRestrict N u₀ :=
      ((isInhomogeneousDiscreteHMHFSolution_def N M T b u₀ uSeq).mp hsol).1
    have hu_k_pi : ‖uSeq k‖ ≤ Real.pi / 2 := by
      refine (norm_le_max_of_isInhomogeneousDiscreteHMHFSolution hT hM
        (hu₀.trans (criticalThreshold_le_pi_div_two hα_ico)) hsol hk.le).trans ?_
      rw [h0_eq]
      exact hu₀.trans (criticalThreshold_le_pi_div_two hα_ico)
    have hu_k_bound : ∀ i : Fin N, (gridPoint N i) ^ (-α) * |uSeq k i| ≤ dα := by
      intro i
      have h1 := norm_le_pi_norm (gridDiagPow N (-α) *ᵥ uSeq k) i
      rw [Real.norm_eq_abs, gridDiagPow_mulVec_apply, abs_mul,
        abs_of_pos (Real.rpow_pos_of_pos (gridPoint_pos N i) (-α))] at h1
      refine h1.trans ?_
      refine (norm_gridDiagPow_neg_le_max_of_isInhomogeneousDiscreteHMHFSolution hT hM hα_ico
        hu₀ hsol hk.le).trans_eq ?_
      rw [h0_eq]
    exact diagScaledL2Norm_discretizationError_sq_succ_le N hα hu hreg hM hk hsol
      hu_k_pi hu_k_bound

/-- Inhomogeneous extension of Theorem `\label{mainthm}` (Remark 2.1): optimal-order error bound
`‖e^n‖_{D, h} ≤ c (Δt + h^2 |ln h|^(1/2))` with `(h, Δt)`-independent `c = hmhfErrorConst` under
`max ‖u(·, 0)‖_∞ |b| ≤ c_α` and `d_α = max ‖D^(-α) u(·, 0)‖_∞ |b|`. -/
theorem diagScaledL2Norm_discretizationError_le_of_isInhomogeneous (N : ℕ) {T b α : ℝ}
    (hα : α ∈ Set.Ioo (1 / 2) 1) {u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hu : IsInhomogeneousRadialHMHFSolution T b u₀ u) (hreg : IsSmoothRadialHMHFProfile T u)
    (hu₀ : max ‖gridRestrict N u₀‖ |b| ≤ criticalThreshold α) {M : ℕ} (hM : 0 < M)
    {uSeq : ℕ → Fin N → ℝ} (hsol : IsInhomogeneousDiscreteHMHFSolution N M T b u₀ uSeq)
    {n : ℕ} (hn : n ≤ M) :
    diagScaledL2Norm (discretizationError N T M u uSeq n) ≤
      hmhfErrorConst T α (max ‖gridDiagPow N (-α) *ᵥ gridRestrict N u₀‖ |b|) u *
        (timeStep T M + meshStep N ^ 2 * |Real.log (meshStep N)| ^ (1 / 2 : ℝ)) := by
  have hT : 0 < T := ((isInhomogeneousRadialHMHFSolution_def T b u₀ u).mp hu).1
  have hE_nn : 0 ≤ timeStep T M + meshStep N ^ 2 * |Real.log (meshStep N)| ^ (1 / 2 : ℝ) :=
    add_nonneg (timeStep_pos hT hM).le
      (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (abs_nonneg _) _))
  exact (diagScaledL2Norm_discretizationError_le_hmhfCoreErrorConst_of_isInhomogeneous N hα hu hreg
    hu₀ hM hsol hn).trans
    (mul_le_mul_of_nonneg_right (hmhfCoreErrorConst_le_hmhfErrorConst _ _ _ _) hE_nn)

/-- Theorem `\label{mainthm}` (`\eqref{optboound}`): for `α ∈ (1 / 2, 1)` and `‖u⁰‖_∞ ≤ c_α`,
the homogeneous semi-implicit Euler discretization satisfies
`‖e^n‖_{D, h} ≤ c (Δt + h^2 |ln h|^(1/2))` for `0 ≤ n ≤ M`, with `(h, Δt)`-independent constant
`c = hmhfErrorConst T α ‖D^(-α) u⁰‖_∞ u` depending only on `T`, `α`, `‖D^(-α) u⁰‖_∞`,
`‖∂_x^j u‖_∞` (`j ≤ 4`), and `‖∂_t^j u‖_∞` (`j ≤ 2`). -/
theorem diagScaledL2Norm_discretizationError_le (N : ℕ) {T α : ℝ} (hα : α ∈ Set.Ioo (1 / 2) 1)
    {u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ} (hu : IsRadialHMHFSolution T u₀ u)
    (hreg : IsSmoothRadialHMHFProfile T u) (hu₀ : ‖gridRestrict N u₀‖ ≤ criticalThreshold α)
    {M : ℕ} (hM : 0 < M) {uSeq : ℕ → Fin N → ℝ} (hsol : IsDiscreteHMHFSolution N M T u₀ uSeq)
    {n : ℕ} (hn : n ≤ M) :
    diagScaledL2Norm (discretizationError N T M u uSeq n) ≤
      hmhfErrorConst T α ‖gridDiagPow N (-α) *ᵥ gridRestrict N u₀‖ u *
        (timeStep T M + meshStep N ^ 2 * |Real.log (meshStep N)| ^ (1 / 2 : ℝ)) := by
  have hu₀_max : max ‖gridRestrict N u₀‖ |(0 : ℝ)| ≤ criticalThreshold α := by
    rw [abs_zero, max_eq_left (norm_nonneg _)]
    exact hu₀
  have h := diagScaledL2Norm_discretizationError_le_of_isInhomogeneous N hα
    ((isRadialHMHFSolution_def T u₀ u).mp hu) hreg hu₀_max hM
    ((isInhomogeneousDiscreteHMHFSolution_zero_iff N M T u₀ uSeq).mpr hsol) hn
  rwa [abs_zero, max_eq_left (norm_nonneg _)] at h

/-- Paper-signature formulation of Theorem `\label{mainthm}` taking `c_α ∈ (0, π / 2]` with
`sin (2 * c_α) / (2 * c_α) = α ^ 2` explicitly as hypotheses. -/
theorem diagScaledL2Norm_discretizationError_le_of_sin_eq_sq (N : ℕ) {T α cα : ℝ}
    (hα : α ∈ Set.Ioo (1 / 2) 1) (hcα : cα ∈ Set.Ioc 0 (Real.pi / 2))
    (hsin : Real.sin (2 * cα) / (2 * cα) = α ^ 2) {u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hu : IsRadialHMHFSolution T u₀ u) (hreg : IsSmoothRadialHMHFProfile T u)
    (hu₀ : ‖gridRestrict N u₀‖ ≤ cα) {M : ℕ} (hM : 0 < M) {uSeq : ℕ → Fin N → ℝ}
    (hsol : IsDiscreteHMHFSolution N M T u₀ uSeq) {n : ℕ} (hn : n ≤ M) :
    diagScaledL2Norm (discretizationError N T M u uSeq n) ≤
      hmhfErrorConst T α ‖gridDiagPow N (-α) *ᵥ gridRestrict N u₀‖ u *
        (timeStep T M + meshStep N ^ 2 * |Real.log (meshStep N)| ^ (1 / 2 : ℝ)) := by
  have hα_ico : α ∈ Set.Ico (0 : ℝ) 1 := ⟨by linarith [hα.1], hα.2⟩
  have hcα_eq : cα = criticalThreshold α :=
    (eq_criticalThreshold_iff hα_ico).mpr ⟨hcα, by rw [hmhfNonlinFactor_of_ne_zero hcα.1.ne', hsin]⟩
  exact diagScaledL2Norm_discretizationError_le N hα hu hreg (hcα_eq ▸ hu₀) hM hsol hn

/-! ### 5. Single-Step Discrete Increment Bound (Section 5, line 571) -/

/-- Discrete single-step increment bound `‖u^{n+1} - u^n‖_{D, h} ≤ 2 c' (Δt + h^2 |ln h|^(1/2))`
with `c' = c + (1 / 2) * ‖u_t‖_∞`, deduced from Theorem `\label{mainthm}` via
`u^{n+1} - u^n = (u(t_{n+1}) - u(t_n)) - e^{n+1} + e^n` (Section 5, line 571). -/
theorem diagScaledL2Norm_sub_succ_le (N : ℕ) {T c : ℝ} (hT : 0 < T) {u : ℝ → ℝ → ℝ}
    (hreg : IsSmoothRadialHMHFProfile T u) {M n : ℕ} (hM : 0 < M) (hn : n < M)
    {uSeq : ℕ → Fin N → ℝ}
    (herr : ∀ k ≤ M,
      diagScaledL2Norm (discretizationError N T M u uSeq k) ≤
        c * (timeStep T M + meshStep N ^ 2 * |Real.log (meshStep N)| ^ (1 / 2 : ℝ))) :
    diagScaledL2Norm (uSeq (n + 1) - uSeq n) ≤
      2 * (c + (1 / 2) * partialTSupNorm 1 T u) *
        (timeStep T M + meshStep N ^ 2 * |Real.log (meshStep N)| ^ (1 / 2 : ℝ)) := by
  rcases hreg with ⟨-, ht_reg, -, ht_bdd⟩
  have hdt_pos : 0 < timeStep T M := timeStep_pos hT hM
  have hL_nn : 0 ≤ timeStep T M + meshStep N ^ 2 * |Real.log (meshStep N)| ^ (1 / 2 : ℝ) :=
    add_nonneg hdt_pos.le (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (abs_nonneg _) _))
  have hsplit : uSeq (n + 1) - uSeq n =
      (gridRestrict N (fun x ↦ u x (timeNode T M (n + 1))) -
        gridRestrict N (fun x ↦ u x (timeNode T M n))) -
        discretizationError N T M u uSeq (n + 1) +
        discretizationError N T M u uSeq n := by
    ext i
    simp only [discretizationError_apply, gridRestrict_apply, Pi.sub_apply, Pi.add_apply]
    ring
  have hudiff : diagScaledL2Norm
      (gridRestrict N (fun x ↦ u x (timeNode T M (n + 1))) -
        gridRestrict N (fun x ↦ u x (timeNode T M n))) ≤
      timeStep T M * partialTSupNorm 1 T u :=
    (diagScaledL2Norm_le_scaledL2Norm _).trans ((scaledL2Norm_le_norm _).trans
      (norm_gridRestrict_timeNode_succ_sub_le N hT hM hn
        (fun x hx ↦ (ht_reg x hx).of_le (by norm_num)) (ht_bdd 1 (by decide))))
  have he1 := herr (n + 1) (Nat.succ_le_of_lt hn)
  have he0 := herr n hn.le
  have htri : diagScaledL2Norm (uSeq (n + 1) - uSeq n) ≤
      diagScaledL2Norm
        (gridRestrict N (fun x ↦ u x (timeNode T M (n + 1))) -
          gridRestrict N (fun x ↦ u x (timeNode T M n))) +
        diagScaledL2Norm (discretizationError N T M u uSeq (n + 1)) +
        diagScaledL2Norm (discretizationError N T M u uSeq n) := by
    rw [hsplit]
    calc
      diagScaledL2Norm
          ((gridRestrict N (fun x ↦ u x (timeNode T M (n + 1))) -
              gridRestrict N (fun x ↦ u x (timeNode T M n))) -
            discretizationError N T M u uSeq (n + 1) +
            discretizationError N T M u uSeq n)
        ≤ diagScaledL2Norm
            ((gridRestrict N (fun x ↦ u x (timeNode T M (n + 1))) -
                gridRestrict N (fun x ↦ u x (timeNode T M n))) -
              discretizationError N T M u uSeq (n + 1)) +
            diagScaledL2Norm (discretizationError N T M u uSeq n) := diagScaledL2Norm_add_le _ _
      _ ≤ diagScaledL2Norm
            (gridRestrict N (fun x ↦ u x (timeNode T M (n + 1))) -
              gridRestrict N (fun x ↦ u x (timeNode T M n))) +
            diagScaledL2Norm (discretizationError N T M u uSeq (n + 1)) +
            diagScaledL2Norm (discretizationError N T M u uSeq n) := by
          gcongr
          exact diagScaledL2Norm_sub_le _ _
  have hdt_le :
      timeStep T M ≤ timeStep T M + meshStep N ^ 2 * |Real.log (meshStep N)| ^ (1 / 2 : ℝ) :=
    le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (abs_nonneg _) _))
  have hct_nn := partialTSupNorm_nonneg 1 T u
  nlinarith

/-- Specialization of `diagScaledL2Norm_sub_succ_le` to smooth radial HMHF solutions with the
`(h, Δt)`-independent constant `hmhfErrorConst` (`2 c (Δt + h^2 |ln h|^(1/2))`, Section 5,
line 571). -/
theorem diagScaledL2Norm_sub_succ_le_hmhfErrorConst (N : ℕ) {T α : ℝ} (hα : α ∈ Set.Ioo (1 / 2) 1)
    {u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ} (hu : IsRadialHMHFSolution T u₀ u)
    (hreg : IsSmoothRadialHMHFProfile T u) (hu₀ : ‖gridRestrict N u₀‖ ≤ criticalThreshold α)
    {M n : ℕ} (hM : 0 < M) (hn : n < M) {uSeq : ℕ → Fin N → ℝ}
    (hsol : IsDiscreteHMHFSolution N M T u₀ uSeq) :
    diagScaledL2Norm (uSeq (n + 1) - uSeq n) ≤
      2 * hmhfErrorConst T α ‖gridDiagPow N (-α) *ᵥ gridRestrict N u₀‖ u *
        (timeStep T M + meshStep N ^ 2 * |Real.log (meshStep N)| ^ (1 / 2 : ℝ)) := by
  have hu' := (isRadialHMHFSolution_def T u₀ u).mp hu
  have hT : 0 < T := ((isInhomogeneousRadialHMHFSolution_def T 0 u₀ u).mp hu').1
  have hu₀_max : max ‖gridRestrict N u₀‖ |(0 : ℝ)| ≤ criticalThreshold α := by
    rw [abs_zero, max_eq_left (norm_nonneg _)]; exact hu₀
  rw [hmhfErrorConst_def]
  exact diagScaledL2Norm_sub_succ_le N hT hreg hM hn fun k hk ↦ by
    have h := diagScaledL2Norm_discretizationError_le_hmhfCoreErrorConst_of_isInhomogeneous N hα
      hu' hreg hu₀_max hM ((isInhomogeneousDiscreteHMHFSolution_zero_iff N M T u₀ uSeq).mpr hsol) hk
    rwa [abs_zero, max_eq_left (norm_nonneg _)] at h

/-! ### 6. Non-Vacuity Witness via the Stationary Belavin–Polyakov Harmonic Map -/

/-- Non-vacuity witness showing that all hypotheses of
`diagScaledL2Norm_discretizationError_le_of_isInhomogeneous` are jointly satisfied on a genuine
non-constant smooth harmonic map solution `u(x, t) = 2 * arctan(x / 12)` with `α = 3 / 4` and
`N = 1`, `M = 1`. -/
theorem exists_nonvacuous_radialHMHF_error_witness :
    ∃ (N M : ℕ) (T b α : ℝ) (u₀ : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (uSeq : ℕ → Fin N → ℝ),
      0 < N ∧ 0 < M ∧ 0 < T ∧
        α ∈ Set.Ioo (1 / 2 : ℝ) 1 ∧
        IsInhomogeneousRadialHMHFSolution T b u₀ u ∧
        IsSmoothRadialHMHFProfile T u ∧
        max ‖gridRestrict N u₀‖ |b| ≤ criticalThreshold α ∧
        IsInhomogeneousDiscreteHMHFSolution N M T b u₀ uSeq ∧
        (∀ n ≤ M,
          diagScaledL2Norm (discretizationError N T M u uSeq n) ≤
            hmhfErrorConst T α (max ‖gridDiagPow N (-α) *ᵥ gridRestrict N u₀‖ |b|) u *
              (timeStep T M + meshStep N ^ 2 * |Real.log (meshStep N)| ^ (1 / 2 : ℝ))) := by
  let a : ℝ := 1 / 12
  have ha : 0 < a := by norm_num
  let u₀ : ℝ → ℝ := fun x ↦ 2 * Real.arctan (a * x)
  let u : ℝ → ℝ → ℝ := fun x _ ↦ u₀ x
  let b : ℝ := 2 * Real.arctan a
  let α : ℝ := 3 / 4
  have hα : α ∈ Set.Ioo (1 / 2 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hα_ico : α ∈ Set.Ico (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hu_sol : IsInhomogeneousRadialHMHFSolution 1 b u₀ u :=
    isInhomogeneousRadialHMHFSolution_two_mul_arctan zero_lt_one a
  have hu_smooth : ContDiff ℝ 4 u.uncurry := by
    change ContDiff ℝ 4 (fun p : ℝ × ℝ ↦ 2 * Real.arctan (a * p.1))
    exact contDiff_const.mul ((Real.contDiff_arctan (n := 4)).comp
      (contDiff_const.mul contDiff_fst))
  have hu_reg : IsSmoothRadialHMHFProfile 1 u := isSmoothRadialHMHFProfile_of_contDiff 1 hu_smooth
  have hb_pos : 0 < b := mul_pos two_pos (Real.arctan_pos.mpr ha)
  have hb_le_pi12 : b ≤ Real.pi / 12 := by
    have hatan : Real.arctan a ≤ a := (Real.arctan_le_self ha.le).trans_eq (by simp)
    have hpi2 := Real.two_le_pi
    dsimp [b, a] at hatan ⊢
    linarith
  have hc_ge_pi12 : Real.pi / 12 ≤ criticalThreshold α := by
    by_contra hlt
    push Not at hlt
    have hgt : hmhfNonlinFactor (criticalThreshold α) < hmhfNonlinFactor (Real.pi / 12) := by
      rw [hmhfNonlinFactor_criticalThreshold hα_ico,
        hmhfNonlinFactor_of_ne_zero (by positivity [Real.pi_pos]),
        show 2 * (Real.pi / 12) = Real.pi / 6 by ring, Real.sin_pi_div_six]
      have hval : (1 / 2 : ℝ) / (Real.pi / 6) = 3 / Real.pi := by
        field_simp [Real.pi_pos.ne']; ring
      rw [hval, lt_div_iff₀ Real.pi_pos]
      dsimp [α]
      linarith [Real.pi_le_four]
    have hanti : hmhfNonlinFactor (Real.pi / 12) ≤ hmhfNonlinFactor (criticalThreshold α) := by
      have hc_pos : 0 < criticalThreshold α := criticalThreshold_pos hα_ico
      have h1 : Real.pi / 12 ∈ Set.Icc (0 : ℝ) (Real.pi / 2) :=
        ⟨by positivity [Real.pi_pos], by linarith [Real.pi_pos]⟩
      have h2 : criticalThreshold α ∈ Set.Icc (0 : ℝ) (Real.pi / 2) :=
        Set.Ioc_subset_Icc_self (criticalThreshold_mem_Ioc hα_ico)
      exact Real.strictAntiOn_sinc_Icc.antitoneOn
        ⟨by linarith [h1.1], by linarith [h1.2]⟩
        ⟨by linarith [h2.1], by linarith [h2.2]⟩ (by linarith)
    linarith
  have hu₀_bound : max ‖gridRestrict 1 u₀‖ |b| ≤ criticalThreshold α := by
    have hgrid : ‖gridRestrict 1 u₀‖ ≤ b := by
      refine (pi_norm_le_iff_of_nonneg hb_pos.le).mpr fun i ↦ ?_
      rw [Real.norm_eq_abs, gridRestrict_apply]
      dsimp [u₀, b]
      have hx_pos := gridPoint_pos 1 i
      have hx_le := gridPoint_le_one 1 i
      rw [abs_of_pos (mul_pos two_pos (Real.arctan_pos.mpr (mul_pos ha hx_pos)))]
      exact mul_le_mul_of_nonneg_left (Real.arctan_mono (by nlinarith)) zero_le_two
    rw [abs_of_pos hb_pos]
    exact (max_le hgrid le_rfl).trans (hb_le_pi12.trans hc_ge_pi12)
  let uSeq : ℕ → Fin 1 → ℝ := inhomogDiscreteHMHFSeq 1 (timeStep 1 1) b (gridRestrict 1 u₀)
  have hdisc : IsInhomogeneousDiscreteHMHFSolution 1 1 1 b u₀ uSeq :=
    isInhomogeneousDiscreteHMHFSolution_inhomogDiscreteHMHFSeq zero_lt_one Nat.one_pos
      (hu₀_bound.trans (criticalThreshold_le_pi_div_two hα_ico))
  exact ⟨1, 1, 1, b, α, u₀, u, uSeq, Nat.one_pos, Nat.one_pos, zero_lt_one, hα, hu_sol, hu_reg,
    hu₀_bound, hdisc, fun n hn ↦
      diagScaledL2Norm_discretizationError_le_of_isInhomogeneous 1 hα hu_sol hu_reg hu₀_bound
        Nat.one_pos hdisc hn⟩

end Papers.arxiv_2503_03525
