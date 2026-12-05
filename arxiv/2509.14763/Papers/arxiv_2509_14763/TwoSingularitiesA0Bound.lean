module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stephen Jonathan Chapman, "Large-order
   perturbation theory of linear eigenvalue problems", arXiv:2509.14763,
   https://arxiv.org/abs/2509.14763. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_14763.TwoSingularitiesKernels

import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Pole Subtraction and Darboux Bounds for `P_2(z) A_0(z)` (`arXiv:2509.14763`, Section 5)

Proves the exact simple-pole decomposition of `P_2(z) A_0(z)` at the conjugate singulant branch
points `χ_0` and `\bar{χ}_0`:
`P_2(z) A_0(z) + (1 - χ_0 / \bar{χ}_0) / (16 (χ_0 - z))`
`+ (1 - \bar{χ}_0 / χ_0) / (16 (\bar{χ}_0 - z)) = tsP2A0Sub b c z`,
establishes the slit-disk Darboux bound `O(1 / (√(r + 1) ‖χ_0‖^r))` on `tsP2A0Sub`, and deduces
both `tsA0Coeff_eq_sub_poles` (driving the `-1 / 16` inner recurrence shift and `m = 1` pole
cancellation) and the global bound `exists_tsA0Coeff_bound`.
-/

public section

noncomputable section

open Complex Filter Function Metric Set Topology
open scoped Real

namespace Papers.arxiv_2509_14763

/-- Pole-subtracted `P_2(z) A_0(z)` kernel removing the explicit simple poles
`-(1 - χ_0 / \bar{χ}_0) / (16 (χ_0 - z))` and `-(1 - \bar{χ}_0 / χ_0) / (16 (\bar{χ}_0 - z))`. -/
def tsP2A0Sub (b c : ℝ) (z : ℂ) : ℂ :=
  tsP2 b c z * tsA0 b c z +
    (1 - tsSingulant₀ b c / starRingEnd ℂ (tsSingulant₀ b c)) / (16 * (tsSingulant₀ b c - z)) +
    (1 - starRingEnd ℂ (tsSingulant₀ b c) / tsSingulant₀ b c) /
      (16 * (starRingEnd ℂ (tsSingulant₀ b c) - z))

theorem tsP2A0Sub_def (b c : ℝ) (z : ℂ) :
    tsP2A0Sub b c z =
      tsP2 b c z * tsA0 b c z +
        (1 - tsSingulant₀ b c / starRingEnd ℂ (tsSingulant₀ b c)) /
          (16 * (tsSingulant₀ b c - z)) +
        (1 - starRingEnd ℂ (tsSingulant₀ b c) / tsSingulant₀ b c) /
          (16 * (starRingEnd ℂ (tsSingulant₀ b c) - z)) := by
  rw [tsP2A0Sub]

theorem differentiableOn_tsP2A0Sub {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    DifferentiableOn ℂ (tsP2A0Sub b c) (tsShrunkPacMan b c) := by
  rw [funext (tsP2A0Sub_def b c)]
  have hp1 : DifferentiableOn ℂ
      (fun z ↦ (1 - tsSingulant₀ b c / starRingEnd ℂ (tsSingulant₀ b c)) /
        (16 * (tsSingulant₀ b c - z))) (tsShrunkPacMan b c) :=
    (differentiableOn_const _).div
      (((differentiableOn_const _).sub differentiableOn_id).const_mul 16)
      fun z hz ↦ mul_ne_zero (by norm_num) (tsSub_chi0_ne_zero hb hc hz).1
  have hp2 : DifferentiableOn ℂ
      (fun z ↦ (1 - starRingEnd ℂ (tsSingulant₀ b c) / tsSingulant₀ b c) /
        (16 * (starRingEnd ℂ (tsSingulant₀ b c) - z))) (tsShrunkPacMan b c) :=
    (differentiableOn_const _).div
      (((differentiableOn_const _).sub differentiableOn_id).const_mul 16)
      fun z hz ↦ mul_ne_zero (by norm_num) (tsSub_chi0_ne_zero hb hc hz).2
  exact (((differentiableOn_tsP2 b c _).mul (differentiableOn_tsA0 hb hc)).add hp1).add hp2

theorem tsP2A0Sub_conj {b c : ℝ} {z : ℂ} (hb : 0 < b) (hc : 0 < c)
    (hz : z ∈ tsShrunkPacMan b c) :
    tsP2A0Sub b c (starRingEnd ℂ z) = starRingEnd ℂ (tsP2A0Sub b c z) := by
  have hX := tsInvSingulant_conj hb hc (tsShrunkPacMan_subset hb hc hz)
  have hS : tsS b c (starRingEnd ℂ (tsInvSingulant b c z)) =
      starRingEnd ℂ (tsS b c (tsInvSingulant b c z)) := by simp [tsS_def]
  have hD : tsD b c (starRingEnd ℂ (tsInvSingulant b c z)) =
      starRingEnd ℂ (tsD b c (tsInvSingulant b c z)) := by simp [tsD_def]
  have hA0_c : tsA0 b c (starRingEnd ℂ z) = starRingEnd ℂ (tsA0 b c z) := by
    rw [tsA0_def, tsA0_def, tsXoZ_conj hb hc hz, hX, hS, hD]
    simp [map_ofNat]
  rw [tsP2A0Sub_def, tsP2A0Sub_def, tsP2_conj, hA0_c]
  simp only [map_add, map_div₀, map_sub, map_one, map_mul, map_ofNat, Complex.conj_conj]
  ring

private lemma a0_branchPlus_num_factor (b c : ℝ) (X : ℂ) :
    let w : ℂ := X - tsBranchPlus b c
    16 * tsD b c X ^ 2 * ((2 * X + (c : ℂ)) * tsS b c X - X * ((c : ℂ) + X) ^ 2) +
        ((c : ℂ) - Complex.I * (b : ℂ)) ^ 2 * X * (X - tsBranchMinus b c) ^ 4 =
      w * (16 * tsD b c X ^ 2 * (2 * X + (c : ℂ)) * (X - tsBranchMinus b c) +
        ((c : ℂ) - Complex.I * (b : ℂ)) ^ 2 * X *
          ((w + 2 * Complex.I * (b : ℂ)) ^ 3 + (w + 2 * Complex.I * (b : ℂ)) ^ 2 *
              (2 * Complex.I * (b : ℂ)) +
            (w + 2 * Complex.I * (b : ℂ)) * (2 * Complex.I * (b : ℂ)) ^ 2 +
            (2 * Complex.I * (b : ℂ)) ^ 3) -
        16 * (c : ℂ) * X *
          (tsD b c X + Complex.I * (b : ℂ) * ((c : ℂ) - Complex.I * (b : ℂ))) *
          ((c : ℂ) + X) ^ 2 -
        16 * (Complex.I * (b : ℂ) * ((c : ℂ) - Complex.I * (b : ℂ))) ^ 2 * X *
          ((c : ℂ) + X + Complex.I * (b : ℂ))) := by
  intro w
  have hS : tsS b c X = w * (X - tsBranchMinus b c) := tsS_eq_mul_branches b c X
  have hX_rew : X = tsBranchPlus b c + w := by dsimp only [w]; ring
  rw [hS, hX_rew, tsD_def, tsBranchPlus_def, tsBranchMinus_def]
  apply Complex.ext <;>
  · simp [pow_succ, pow_zero]
    ring

private lemma one_le_sqrt_R_mul_rpow_neg_half {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    ∃ K₀ > 0, ∀ z ∈ tsShrunkPacMan b c,
      1 ≤ K₀ * (‖tsSingulant₀ b c - z‖ ^ (-(1 / 2 : ℝ)) +
        ‖starRingEnd ℂ (tsSingulant₀ b c) - z‖ ^ (-(1 / 2 : ℝ))) := by
  set R_ub : ℝ := 3 * ‖tsSingulant₀ b c‖ + 1
  have hR_pos : 0 < R_ub := by dsimp only [R_ub]; positivity
  refine ⟨Real.sqrt R_ub, Real.sqrt_pos.mpr hR_pos, fun z hz ↦ ?_⟩
  have hd_le : ‖tsSingulant₀ b c - z‖ ≤ R_ub := by
    rw [tsShrunkPacMan_def, pacManDomain_def] at hz
    have hlt := (mem_ball_zero_iff.mp hz.1).le
    have hδ8 := tsPacManDelta_le_eighth b c
    have htri := norm_sub_le (tsSingulant₀ b c) z
    dsimp only [R_ub]; nlinarith [norm_nonneg (tsSingulant₀ b c)]
  have hd_pos : 0 < ‖tsSingulant₀ b c - z‖ :=
    norm_pos_iff.mpr (tsSub_chi0_ne_zero hb hc hz).1
  have h1 : (Real.sqrt R_ub)⁻¹ ≤ ‖tsSingulant₀ b c - z‖ ^ (-(1 / 2 : ℝ)) := by
    rw [Real.rpow_neg hd_pos.le, ← Real.sqrt_eq_rpow]
    exact inv_anti₀ (Real.sqrt_pos.mpr hd_pos) (Real.sqrt_le_sqrt hd_le)
  have h2 : 0 ≤ ‖starRingEnd ℂ (tsSingulant₀ b c) - z‖ ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_nonneg (norm_nonneg _) _
  calc
    1 = Real.sqrt R_ub * (Real.sqrt R_ub)⁻¹ :=
      (mul_inv_cancel₀ (Real.sqrt_pos.mpr hR_pos).ne').symm
    _ ≤ Real.sqrt R_ub * (‖tsSingulant₀ b c - z‖ ^ (-(1 / 2 : ℝ)) +
          ‖starRingEnd ℂ (tsSingulant₀ b c) - z‖ ^ (-(1 / 2 : ℝ))) :=
      mul_le_mul_of_nonneg_left (by linarith) (Real.sqrt_nonneg _)

/-- Local Lipschitz bound on the rational quotient `Q_rat(X(z)) - Q_0` near `X_+`. -/
private lemma tsP2A0Sub_Q_diff_bound {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    ∃ M_Qdiff > 0, ∀ z ∈ tsShrunkPacMan b c,
      let X := tsInvSingulant b c z
      Real.sqrt (b ^ 2 + c ^ 2) / 2 ≤ ‖X‖ →
      b ≤ ‖X - tsBranchMinus b c‖ →
      ‖tsD b c X ^ 2 * ((2 * X + (c : ℂ)) * tsS b c X - X * ((c : ℂ) + X) ^ 2) /
          (X * (X - tsBranchMinus b c) ^ 4) -
        (-((c : ℂ) - Complex.I * (b : ℂ)) ^ 2 / 16)‖ ≤
        M_Qdiff * ‖X - tsBranchPlus b c‖ := by
  have hbc_pos : 0 < Real.sqrt (b ^ 2 + c ^ 2) := Real.sqrt_pos.mpr (by positivity)
  set M_X : ℝ := tsMaxX b c
  have hMX_pos : 0 < M_X := by dsimp only [M_X]; rw [tsMaxX_def]; positivity
  set M_D : ℝ := b ^ 2 + c * (c + M_X)
  have hMD_pos : 0 < M_D := by dsimp only [M_D]; positivity
  set M_Qfac : ℝ := 16 * M_D ^ 2 * (2 * M_X + c) * (M_X + b + c + 1) +
    (b ^ 2 + c ^ 2) * (M_X + 1) * 4 * (M_X + 3 * b + c + 1) ^ 3 +
    16 * c * M_X * (M_D + b * Real.sqrt (b ^ 2 + c ^ 2)) * (c + M_X) ^ 2 +
    16 * (b * Real.sqrt (b ^ 2 + c ^ 2)) ^ 2 * M_X * (c + M_X + b) + 1
  have hMQfac_pos : 0 < M_Qfac := by dsimp only [M_Qfac]; positivity
  set M_Qdiff : ℝ := M_Qfac / (16 * (Real.sqrt (b ^ 2 + c ^ 2) / 2) * b ^ 4)
  refine ⟨M_Qdiff, by dsimp only [M_Qdiff]; positivity, fun z hz hX_lb hwm_ge_b ↦ ?_⟩
  set X := tsInvSingulant b c z
  set w := X - tsBranchPlus b c
  have hX_ne : X ≠ 0 := by rw [← norm_pos_iff]; exact (half_pos hbc_pos).trans_le hX_lb
  have hm_ne : X - tsBranchMinus b c ≠ 0 := by rw [← norm_pos_iff]; exact hb.trans_le hwm_ge_b
  have hcm_norm : ‖(c : ℂ) - Complex.I * (b : ℂ)‖ = Real.sqrt (b ^ 2 + c ^ 2) := by
    have heq : (c : ℂ) - Complex.I * (b : ℂ) =
        ((c : ℝ) : ℂ) + ((-b : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [heq, Complex.norm_def, Complex.normSq_add_mul_I]; congr 1; ring
  have hfac := a0_branchPlus_num_factor b c X
  have hdiv_rw : tsD b c X ^ 2 * ((2 * X + (c : ℂ)) * tsS b c X - X * ((c : ℂ) + X) ^ 2) /
      (X * (X - tsBranchMinus b c) ^ 4) - -((c : ℂ) - Complex.I * (b : ℂ)) ^ 2 / 16 =
      (16 * tsD b c X ^ 2 * ((2 * X + (c : ℂ)) * tsS b c X - X * ((c : ℂ) + X) ^ 2) +
        ((c : ℂ) - Complex.I * (b : ℂ)) ^ 2 * X * (X - tsBranchMinus b c) ^ 4) /
        (16 * X * (X - tsBranchMinus b c) ^ 4) := by
    field_simp [hX_ne, hm_ne]; ring
  change ‖tsD b c X ^ 2 * ((2 * X + (c : ℂ)) * tsS b c X - X * ((c : ℂ) + X) ^ 2) /
      (X * (X - tsBranchMinus b c) ^ 4) - -((c : ℂ) - Complex.I * (b : ℂ)) ^ 2 / 16‖ ≤
    M_Qdiff * ‖w‖
  rw [hdiv_rw, hfac, norm_div, norm_mul]
  have hX_ub : ‖X‖ ≤ M_X := norm_tsInvSingulant_le hb hc (tsShrunkPacMan_subset hb hc hz)
  have hD_ub : ‖tsD b c X‖ ≤ M_D := by
    rw [tsD_def]
    have ht1 := norm_add_le ((b : ℂ) ^ 2) ((c : ℂ) * ((c : ℂ) + X))
    have ht2 := norm_add_le (c : ℂ) X
    rw [Complex.norm_pow, Complex.norm_of_nonneg hb.le, norm_mul,
      Complex.norm_of_nonneg hc.le] at ht1
    rw [Complex.norm_of_nonneg hc.le] at ht2
    have hmul_c : c * ‖(c : ℂ) + X‖ ≤ c * (c + M_X) :=
      mul_le_mul_of_nonneg_left (by linarith) hc.le
    dsimp only [M_D]; linarith
  have h2Xc : ‖2 * X + (c : ℂ)‖ ≤ 2 * M_X + c := by
    have := norm_add_le (2 * X) (c : ℂ)
    rw [norm_mul, norm_ofNat, Complex.norm_of_nonneg hc.le] at this; linarith
  have hXm : ‖X - tsBranchMinus b c‖ ≤ M_X + b + c + 1 := by
    have ht := norm_sub_le X (tsBranchMinus b c)
    have hbm : ‖tsBranchMinus b c‖ ≤ b + c := by
      rw [tsBranchMinus_def]
      have h1 := norm_sub_le (-(c : ℂ)) (Complex.I * (b : ℂ))
      rw [norm_neg, Complex.norm_of_nonneg hc.le, norm_mul, norm_I, one_mul,
        Complex.norm_of_nonneg hb.le] at h1
      linarith
    linarith
  have hw2ib : ‖w + 2 * Complex.I * (b : ℂ)‖ ≤ M_X + 3 * b + c + 1 := by
    have hrw : w + 2 * Complex.I * (b : ℂ) = X - tsBranchMinus b c := by
      dsimp only [w]; rw [tsBranchPlus_def, tsBranchMinus_def]; ring
    rw [hrw]; linarith
  have h2ib : ‖2 * Complex.I * (b : ℂ)‖ ≤ M_X + 3 * b + c + 1 := by
    rw [norm_mul, norm_mul, norm_ofNat, norm_I, mul_one, Complex.norm_of_nonneg hb.le]
    linarith
  have hcX : ‖(c : ℂ) + X‖ ≤ c + M_X := by
    have := norm_add_le (c : ℂ) X; rw [Complex.norm_of_nonneg hc.le] at this; linarith
  have hcXib : ‖(c : ℂ) + X + Complex.I * (b : ℂ)‖ ≤ c + M_X + b := by
    have := norm_add_le ((c : ℂ) + X) (Complex.I * (b : ℂ))
    rw [norm_mul, norm_I, one_mul, Complex.norm_of_nonneg hb.le] at this; linarith
  have hB_le : ‖16 * tsD b c X ^ 2 * (2 * X + (c : ℂ)) * (X - tsBranchMinus b c) +
      ((c : ℂ) - Complex.I * (b : ℂ)) ^ 2 * X *
        ((w + 2 * Complex.I * (b : ℂ)) ^ 3 + (w + 2 * Complex.I * (b : ℂ)) ^ 2 *
            (2 * Complex.I * (b : ℂ)) +
          (w + 2 * Complex.I * (b : ℂ)) * (2 * Complex.I * (b : ℂ)) ^ 2 +
          (2 * Complex.I * (b : ℂ)) ^ 3) -
      16 * (c : ℂ) * X *
        (tsD b c X + Complex.I * (b : ℂ) * ((c : ℂ) - Complex.I * (b : ℂ))) *
        ((c : ℂ) + X) ^ 2 -
      16 * (Complex.I * (b : ℂ) * ((c : ℂ) - Complex.I * (b : ℂ))) ^ 2 * X *
        ((c : ℂ) + X + Complex.I * (b : ℂ))‖ ≤ M_Qfac := by
    have hp_t1 : ‖16 * tsD b c X ^ 2 * (2 * X + (c : ℂ)) * (X - tsBranchMinus b c)‖ ≤
        16 * M_D ^ 2 * (2 * M_X + c) * (M_X + b + c + 1) := by
      rw [norm_mul, norm_mul, norm_mul, norm_ofNat, Complex.norm_pow]
      gcongr
    have hp_t2 : ‖((c : ℂ) - Complex.I * (b : ℂ)) ^ 2 * X *
        ((w + 2 * Complex.I * (b : ℂ)) ^ 3 + (w + 2 * Complex.I * (b : ℂ)) ^ 2 *
            (2 * Complex.I * (b : ℂ)) +
          (w + 2 * Complex.I * (b : ℂ)) * (2 * Complex.I * (b : ℂ)) ^ 2 +
          (2 * Complex.I * (b : ℂ)) ^ 3)‖ ≤
        (b ^ 2 + c ^ 2) * (M_X + 1) * 4 * (M_X + 3 * b + c + 1) ^ 3 := by
      rw [norm_mul, norm_mul, Complex.norm_pow, hcm_norm, Real.sq_sqrt (by positivity)]
      set S_cub := M_X + 3 * b + c + 1
      have hS_cub_nn : 0 ≤ S_cub := by dsimp only [S_cub]; positivity
      have hs4 : ‖(w + 2 * Complex.I * (b : ℂ)) ^ 3 + (w + 2 * Complex.I * (b : ℂ)) ^ 2 *
          (2 * Complex.I * (b : ℂ)) +
          (w + 2 * Complex.I * (b : ℂ)) * (2 * Complex.I * (b : ℂ)) ^ 2 +
          (2 * Complex.I * (b : ℂ)) ^ 3‖ ≤ 4 * S_cub ^ 3 := by
        have hc1 : ‖(w + 2 * Complex.I * (b : ℂ)) ^ 3‖ ≤ S_cub ^ 3 := by
          rw [Complex.norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hw2ib 3
        have hc2 : ‖(w + 2 * Complex.I * (b : ℂ)) ^ 2 * (2 * Complex.I * (b : ℂ))‖ ≤
            S_cub ^ 3 := by
          rw [norm_mul, Complex.norm_pow]
          exact (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hw2ib 2) h2ib
            (norm_nonneg _) (by positivity)).trans_eq (by ring)
        have hc3 : ‖(w + 2 * Complex.I * (b : ℂ)) * (2 * Complex.I * (b : ℂ)) ^ 2‖ ≤
            S_cub ^ 3 := by
          rw [norm_mul, Complex.norm_pow]
          exact (mul_le_mul hw2ib (pow_le_pow_left₀ (norm_nonneg _) h2ib 2)
            (by positivity) hS_cub_nn).trans_eq (by ring)
        have hc4 : ‖(2 * Complex.I * (b : ℂ)) ^ 3‖ ≤ S_cub ^ 3 := by
          rw [Complex.norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) h2ib 3
        have ha1 := (norm_add_le _ _).trans (add_le_add
          ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hc1 hc2))
            hc3)) hc4)
        exact ha1.trans_eq (by ring)
      have hX1 : ‖X‖ ≤ M_X + 1 := by linarith
      calc
        (b ^ 2 + c ^ 2) * ‖X‖ * _ ≤ (b ^ 2 + c ^ 2) * (M_X + 1) * (4 * S_cub ^ 3) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hX1 (by positivity)) hs4
            (norm_nonneg _) (by positivity)
        _ = (b ^ 2 + c ^ 2) * (M_X + 1) * 4 * S_cub ^ 3 := by ring
    have hp_t3 : ‖16 * (c : ℂ) * X *
        (tsD b c X + Complex.I * (b : ℂ) * ((c : ℂ) - Complex.I * (b : ℂ))) *
        ((c : ℂ) + X) ^ 2‖ ≤
        16 * c * M_X * (M_D + b * Real.sqrt (b ^ 2 + c ^ 2)) * (c + M_X) ^ 2 := by
      rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_ofNat, Complex.norm_of_nonneg hc.le,
        Complex.norm_pow]
      have hin : ‖tsD b c X + Complex.I * (b : ℂ) * ((c : ℂ) - Complex.I * (b : ℂ))‖ ≤
          M_D + b * Real.sqrt (b ^ 2 + c ^ 2) := by
        have ha := norm_add_le (tsD b c X)
          (Complex.I * (b : ℂ) * ((c : ℂ) - Complex.I * (b : ℂ)))
        rw [norm_mul, norm_mul, norm_I, one_mul, Complex.norm_of_nonneg hb.le, hcm_norm] at ha
        linarith
      gcongr
    have hp_t5 : ‖16 * (Complex.I * (b : ℂ) * ((c : ℂ) - Complex.I * (b : ℂ))) ^ 2 * X *
        ((c : ℂ) + X + Complex.I * (b : ℂ))‖ ≤
        16 * (b * Real.sqrt (b ^ 2 + c ^ 2)) ^ 2 * M_X * (c + M_X + b) := by
      rw [norm_mul, norm_mul, norm_mul, norm_ofNat, Complex.norm_pow, norm_mul, norm_mul,
        norm_I, one_mul, Complex.norm_of_nonneg hb.le, hcm_norm]
      gcongr
    have hcomb := (norm_sub_le _ _).trans (add_le_add
      ((norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hp_t1 hp_t2))
        hp_t3)) hp_t5)
    dsimp only [M_Qfac]
    exact hcomb.trans (by linarith)
  have hden_lb : 16 * (Real.sqrt (b ^ 2 + c ^ 2) / 2) * b ^ 4 ≤
      ‖16 * X * (X - tsBranchMinus b c) ^ 4‖ := by
    rw [norm_mul, norm_mul, norm_ofNat, Complex.norm_pow]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hX_lb (by norm_num))
      (pow_le_pow_left₀ hb.le hwm_ge_b 4) (by positivity) (by positivity)
  calc
    ‖(X - tsBranchPlus b c)‖ * _ / ‖16 * X * (X - tsBranchMinus b c) ^ 4‖
      ≤ ‖w‖ * M_Qfac / (16 * (Real.sqrt (b ^ 2 + c ^ 2) / 2) * b ^ 4) :=
        div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hB_le (norm_nonneg w))
          (by positivity) hden_lb
    _ = M_Qdiff * ‖w‖ := by dsimp only [M_Qdiff]; ring

/-- Local square-root singularity bound `O(‖χ_0 - z‖^{-1/2})` on `tsP2A0Sub` near `X_+`. -/
private lemma tsP2A0Sub_plus_loc_bound {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    ∃ r_loc > 0, ∃ M_loc > 0, ∀ z ∈ tsShrunkPacMan b c,
      ‖tsInvSingulant b c z - tsBranchPlus b c‖ ≤ r_loc →
      ‖tsP2A0Sub b c z‖ ≤ M_loc * ‖tsSingulant₀ b c - z‖ ^ (-(1 / 2 : ℝ)) := by
  obtain ⟨c₁, hc₁_pos, C₁, hC₁_pos, hbr⟩ := exists_branch_dist_equiv hb hc
  obtain ⟨rp, hrp_pos, C_q, hCq_pos, hquad⟩ := tsInvSingulant_quad_branchPlus hb hc
  obtain ⟨M_Qdiff, hMQdiff_pos, hQdiff_lem⟩ := tsP2A0Sub_Q_diff_bound hb hc
  set χ₀ := tsSingulant₀ b c
  have hχ_ne : χ₀ ≠ 0 := tsSingulant₀_ne_zero hb.ne' hc
  have hχb_ne : starRingEnd ℂ χ₀ ≠ 0 := star_ne_zero.mpr hχ_ne
  have hR₀ : 0 < ‖χ₀‖ := norm_pos_iff.mpr hχ_ne
  have hbc_pos : 0 < Real.sqrt (b ^ 2 + c ^ 2) := Real.sqrt_pos.mpr (by positivity)
  set r_loc : ℝ := min rp (min b (Real.sqrt (b ^ 2 + c ^ 2) / 2))
  have hr_loc_pos : 0 < r_loc := lt_min hrp_pos (lt_min hb (half_pos hbc_pos))
  set C_gz : ℝ := 12 / ‖χ₀‖
  set M_Q0 : ℝ := (b ^ 2 + c ^ 2) / 16
  set K₁ : ℝ := 5 * M_Qdiff * C₁ + C_gz * M_Q0 * (r_loc / c₁)
  set K₂ : ℝ := 2 * (b ^ 2 + c ^ 2) * (C_q * C₁ ^ 3) *
    (C₁ ^ 2 / Real.sqrt (b ^ 2 + c ^ 2) + 1)
  set K₃ : ℝ := (2 / (16 * (b / C₁) ^ 2)) * (r_loc / c₁)
  set M_loc : ℝ := K₁ / c₁ ^ 4 + K₂ / (16 * c₁ ^ 4) + K₃ + 1
  refine ⟨r_loc, hr_loc_pos, M_loc, by dsimp only [M_loc, K₁, K₂, K₃, C_gz, M_Q0]; positivity,
    fun z hz hw_le ↦ ?_⟩
  obtain ⟨hp1, hp2, _, hm2⟩ := hbr z hz
  obtain ⟨hd1_ne, hd2_ne⟩ := tsSub_chi0_ne_zero hb hc hz
  have hd1_pos : 0 < ‖χ₀ - z‖ := norm_pos_iff.mpr hd1_ne
  have hd2_pos : 0 < ‖starRingEnd ℂ χ₀ - z‖ := norm_pos_iff.mpr hd2_ne
  set s := Real.sqrt ‖χ₀ - z‖
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hd1_pos
  have hs_rpow : ‖χ₀ - z‖ ^ (1 / 2 : ℝ) = s := (Real.sqrt_eq_rpow _).symm
  have hs_neg : ‖χ₀ - z‖ ^ (-(1 / 2 : ℝ)) = s⁻¹ := by
    rw [Real.rpow_neg hd1_pos.le, hs_rpow]
  have hs_sq : ‖χ₀ - z‖ = s ^ 2 := (Real.sq_sqrt hd1_pos.le).symm
  set X := tsInvSingulant b c z
  set w := X - tsBranchPlus b c
  have hw_ge : c₁ * s ≤ ‖w‖ := by rwa [← hs_rpow]
  have hw_ub : ‖w‖ ≤ C₁ * s := by rwa [← hs_rpow]
  have hs_le_rloc : s ≤ r_loc / c₁ := (le_div_iff₀' hc₁_pos).mpr (hw_ge.trans hw_le)
  have hw_ne : w ≠ 0 := by rw [← norm_pos_iff]; exact (mul_pos hc₁_pos hs_pos).trans_le hw_ge
  have hcm_norm : ‖(c : ℂ) - Complex.I * (b : ℂ)‖ = Real.sqrt (b ^ 2 + c ^ 2) := by
    have heq : (c : ℂ) - Complex.I * (b : ℂ) =
        ((c : ℝ) : ℂ) + ((-b : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [heq, Complex.norm_def, Complex.normSq_add_mul_I]; congr 1; ring
  have hX_lb : Real.sqrt (b ^ 2 + c ^ 2) / 2 ≤ ‖X‖ := by
    have hXp : ‖tsBranchPlus b c‖ = Real.sqrt (b ^ 2 + c ^ 2) := by
      have heq : tsBranchPlus b c = ((-c : ℝ) : ℂ) + ((b : ℝ) : ℂ) * Complex.I := by
        rw [tsBranchPlus_def]; push_cast; ring
      rw [heq, Complex.norm_def, Complex.normSq_add_mul_I]; congr 1; ring
    have htri : ‖tsBranchPlus b c‖ - ‖w‖ ≤ ‖X‖ := by
      have := norm_sub_norm_le (tsBranchPlus b c) (-w)
      have hrw : tsBranchPlus b c - -w = X := by dsimp only [w]; ring
      rwa [hrw, norm_neg] at this
    have hw_half : ‖w‖ ≤ Real.sqrt (b ^ 2 + c ^ 2) / 2 :=
      hw_le.trans ((min_le_right _ _).trans (min_le_right _ _))
    linarith
  have hX_ne : X ≠ 0 := by rw [← norm_pos_iff]; exact (half_pos hbc_pos).trans_le hX_lb
  have hz_ne : z ≠ 0 := by
    intro h0
    have hX0 : X = 0 := by dsimp only [X]; rw [h0, tsInvSingulant_zero hb hc]
    exact hX_ne hX0
  have hwm_ge_b : b ≤ ‖X - tsBranchMinus b c‖ := by
    have hdiff : tsBranchPlus b c - tsBranchMinus b c = 2 * Complex.I * (b : ℂ) := by
      rw [tsBranchPlus_def, tsBranchMinus_def]; ring
    have htri : ‖tsBranchPlus b c - tsBranchMinus b c‖ ≤
        ‖X - tsBranchMinus b c‖ + ‖w‖ := by
      have := norm_sub_le (X - tsBranchMinus b c) w
      have hrw : (X - tsBranchMinus b c) - w = tsBranchPlus b c - tsBranchMinus b c := by
        dsimp only [w]; ring
      rwa [hrw] at this
    rw [hdiff, norm_mul, norm_mul, norm_ofNat, norm_I, mul_one,
      Complex.norm_of_nonneg hb.le] at htri
    have hw_b : ‖w‖ ≤ b := hw_le.trans ((min_le_right _ _).trans (min_le_left _ _))
    linarith
  have hm_ne : X - tsBranchMinus b c ≠ 0 := by rw [← norm_pos_iff]; exact hb.trans_le hwm_ge_b
  set G_z : ℂ := (z / χ₀) * (1 - z / starRingEnd ℂ χ₀)
  set G_0 : ℂ := 1 - χ₀ / starRingEnd ℂ χ₀
  set Q_rat : ℂ := tsD b c X ^ 2 * ((2 * X + (c : ℂ)) * tsS b c X - X * ((c : ℂ) + X) ^ 2) /
    (X * (X - tsBranchMinus b c) ^ 4)
  set Q_0 : ℂ := -((c : ℂ) - Complex.I * (b : ℂ)) ^ 2 / 16
  have hP2A0_eq : tsP2 b c z * tsA0 b c z = (χ₀ - z) * G_z * Q_rat / w ^ 4 := by
    have hXoZ_eq : tsXoZ b c z = X / z := by
      rw [tsXoZ_def, dslope_of_ne _ hz_ne, slope_def_field, tsInvSingulant_zero hb hc,
        sub_zero, sub_zero]
    have hS4 : tsS b c X ^ 4 = w ^ 4 * (X - tsBranchMinus b c) ^ 4 := by
      rw [tsS_eq_mul_branches, mul_pow]
    have hP2_rw : tsP2 b c z = ((χ₀ - z) / χ₀) * (1 - z / starRingEnd ℂ χ₀) := by
      rw [tsP2_def]; dsimp only [χ₀] at hχ_ne ⊢; congr 1; field_simp [hχ_ne]
    rw [hP2_rw, tsA0_def, hXoZ_eq]
    dsimp only [G_z, Q_rat, X] at hS4 hX_ne hw_ne hm_ne ⊢
    rw [hS4]
    field_simp [hχ_ne, hz_ne, hX_ne, hw_ne, hm_ne]
  have hQ_diff : ‖Q_rat - Q_0‖ ≤ M_Qdiff * ‖w‖ := hQdiff_lem z hz hX_lb hwm_ge_b
  have hz_norm_le : ‖z‖ ≤ (3 / 2) * ‖χ₀‖ := by
    rw [tsShrunkPacMan_def, pacManDomain_def] at hz
    have hlt := (mem_ball_zero_iff.mp hz.1).le
    have hδ8 := tsPacManDelta_le_eighth b c
    calc
      ‖z‖ ≤ ‖χ₀‖ * (1 + 2 * (tsPacManDelta b c / 2)) := hlt
      _ ≤ ‖χ₀‖ * (1 + 2 * ((1 / 8) / 2)) :=
        mul_le_mul_of_nonneg_left (by linarith) hR₀.le
      _ ≤ (3 / 2) * ‖χ₀‖ := by linarith
  have hGz_le5 : ‖G_z‖ ≤ 5 := by
    dsimp only [G_z]
    rw [norm_mul, norm_div]
    have h1 : ‖z‖ / ‖χ₀‖ ≤ 3 / 2 := (div_le_iff₀ hR₀).mpr hz_norm_le
    have h2 : ‖1 - z / starRingEnd ℂ χ₀‖ ≤ 5 / 2 := by
      have ht := norm_sub_le (1 : ℂ) (z / starRingEnd ℂ χ₀)
      rw [norm_one, norm_div, Complex.norm_conj] at ht
      linarith
    exact (mul_le_mul h1 h2 (norm_nonneg _) (by norm_num)).trans (by norm_num)
  have hGz_diff : ‖G_z - G_0‖ ≤ C_gz * ‖χ₀ - z‖ := by
    have hrw : G_z - G_0 = -(χ₀ - z) / χ₀ *
        (1 - (χ₀ + z) / starRingEnd ℂ χ₀) := by
      dsimp only [G_z, G_0]; field_simp [hχ_ne, hχb_ne]; ring
    rw [hrw, norm_mul, norm_div, norm_neg]
    have hfac2 : ‖1 - (χ₀ + z) / starRingEnd ℂ χ₀‖ ≤ 12 := by
      have ht1 := norm_sub_le (1 : ℂ) ((χ₀ + z) / starRingEnd ℂ χ₀)
      have ht2 := norm_add_le χ₀ z
      rw [norm_one, norm_div, Complex.norm_conj] at ht1
      have hdiv : ‖χ₀ + z‖ / ‖χ₀‖ ≤ 5 / 2 := (div_le_iff₀ hR₀).mpr (by linarith)
      linarith
    calc
      ‖χ₀ - z‖ / ‖χ₀‖ * ‖1 - (χ₀ + z) / starRingEnd ℂ χ₀‖
        ≤ ‖χ₀ - z‖ / ‖χ₀‖ * 12 := mul_le_mul_of_nonneg_left hfac2 (by positivity)
      _ = C_gz * ‖χ₀ - z‖ := by dsimp only [C_gz]; ring
  have hG0_le2 : ‖G_0‖ ≤ 2 := by
    dsimp only [G_0]
    have ht := norm_sub_le (1 : ℂ) (χ₀ / starRingEnd ℂ χ₀)
    rw [norm_one, norm_div, Complex.norm_conj, div_self hR₀.ne'] at ht
    linarith
  have hQ0_norm : ‖Q_0‖ = M_Q0 := by
    dsimp only [Q_0, M_Q0]
    rw [norm_div, norm_neg, Complex.norm_pow, norm_ofNat, hcm_norm, Real.sq_sqrt (by positivity)]
  have hsub_split : tsP2A0Sub b c z =
      (χ₀ - z) * (G_z * (Q_rat - Q_0) + (G_z - G_0) * Q_0) / w ^ 4 +
      G_0 * (-((c : ℂ) - Complex.I * (b : ℂ)) ^ 2 * (χ₀ - z) / (16 * w ^ 4) +
        1 / (16 * (χ₀ - z))) +
      (1 - starRingEnd ℂ χ₀ / χ₀) / (16 * (starRingEnd ℂ χ₀ - z)) := by
    have hχ' : tsSingulant₀ b c = χ₀ := rfl
    have hd1' : χ₀ - z ≠ 0 := hd1_ne
    have hd2' : starRingEnd ℂ χ₀ - z ≠ 0 := hd2_ne
    rw [tsP2A0Sub_def, hχ', hP2A0_eq]
    dsimp only [G_0, Q_0]
    field_simp [hw_ne, hd1', hd2']; ring
  rw [hsub_split]
  have hw4_lb : c₁ ^ 4 * s ^ 4 ≤ ‖w‖ ^ 4 := by
    exact (pow_le_pow_left₀ (by positivity) hw_ge 4).trans_eq' (by ring)
  have hp_rem1 : ‖(χ₀ - z) * (G_z * (Q_rat - Q_0) + (G_z - G_0) * Q_0) / w ^ 4‖ ≤
      (K₁ / c₁ ^ 4) * s⁻¹ := by
    rw [norm_div, norm_mul, Complex.norm_pow, hs_sq]
    have hin : ‖G_z * (Q_rat - Q_0) + (G_z - G_0) * Q_0‖ ≤ K₁ * s := by
      have ht := norm_add_le (G_z * (Q_rat - Q_0)) ((G_z - G_0) * Q_0)
      rw [norm_mul G_z, norm_mul (G_z - G_0), hQ0_norm] at ht
      have ha1 : ‖G_z‖ * ‖Q_rat - Q_0‖ ≤ 5 * M_Qdiff * C₁ * s := by
        calc
          ‖G_z‖ * ‖Q_rat - Q_0‖ ≤ 5 * (M_Qdiff * ‖w‖) :=
            mul_le_mul hGz_le5 hQ_diff (norm_nonneg _) (by norm_num)
          _ ≤ 5 * (M_Qdiff * (C₁ * s)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hw_ub hMQdiff_pos.le) (by norm_num)
          _ = 5 * M_Qdiff * C₁ * s := by ring
      have ha2 : ‖G_z - G_0‖ * M_Q0 ≤ C_gz * M_Q0 * (r_loc / c₁) * s := by
        have hs2_le : s ^ 2 ≤ (r_loc / c₁) * s := by
          calc
            s ^ 2 = s * s := sq s
            _ ≤ (r_loc / c₁) * s := mul_le_mul_of_nonneg_right hs_le_rloc hs_pos.le
        calc
          ‖G_z - G_0‖ * M_Q0 ≤ (C_gz * s ^ 2) * M_Q0 := by
            rw [← hs_sq]
            exact mul_le_mul_of_nonneg_right hGz_diff (by dsimp only [M_Q0]; positivity)
          _ ≤ (C_gz * ((r_loc / c₁) * s)) * M_Q0 :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hs2_le (by dsimp only [C_gz]; positivity))
              (by dsimp only [M_Q0]; positivity)
          _ = C_gz * M_Q0 * (r_loc / c₁) * s := by ring
      dsimp only [K₁]; linarith
    calc
      s ^ 2 * ‖G_z * (Q_rat - Q_0) + (G_z - G_0) * Q_0‖ / ‖w‖ ^ 4
        ≤ s ^ 2 * (K₁ * s) / (c₁ ^ 4 * s ^ 4) :=
          div_le_div₀ (by dsimp only [K₁, C_gz, M_Q0]; positivity)
            (mul_le_mul_of_nonneg_left hin (sq_nonneg s)) (by positivity) hw4_lb
      _ = (K₁ / c₁ ^ 4) * s⁻¹ := by field_simp [hs_pos.ne', hc₁_pos.ne']
  have hp_rem2 : ‖G_0 * (-((c : ℂ) - Complex.I * (b : ℂ)) ^ 2 * (χ₀ - z) / (16 * w ^ 4) +
      1 / (16 * (χ₀ - z)))‖ ≤ (K₂ / (16 * c₁ ^ 4)) * s⁻¹ := by
    set γ : ℂ := (c : ℂ) - Complex.I * (b : ℂ)
    have hγ_ne : γ ≠ 0 := by rw [← norm_pos_iff, hcm_norm]; exact hbc_pos
    have hfrac : -γ ^ 2 * (χ₀ - z) / (16 * w ^ 4) + 1 / (16 * (χ₀ - z)) =
        -(γ ^ 2 * ((χ₀ - z) - w ^ 2 / γ) * ((χ₀ - z) + w ^ 2 / γ)) /
          (16 * w ^ 4 * (χ₀ - z)) := by
      field_simp [hγ_ne, hw_ne, hd1_ne]; ring
    rw [hfrac, norm_mul, norm_div, norm_neg, norm_mul, norm_mul, Complex.norm_pow, hcm_norm,
      Real.sq_sqrt (by positivity), norm_mul, norm_mul, norm_ofNat, Complex.norm_pow, hs_sq,
      ← mul_div_assoc]
    have hz_big := tsShrunkPacMan_subset hb hc hz
    have hw_rp : ‖w‖ ≤ rp := hw_le.trans (min_le_left _ _)
    have hq_diff : ‖(χ₀ - z) - w ^ 2 / γ‖ ≤ C_q * C₁ ^ 3 * s ^ 3 := by
      calc
        ‖(χ₀ - z) - w ^ 2 / γ‖ ≤ C_q * ‖w‖ ^ 3 := hquad z hz_big hw_rp
        _ ≤ C_q * (C₁ * s) ^ 3 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg w) hw_ub 3) hCq_pos.le
        _ = C_q * C₁ ^ 3 * s ^ 3 := by ring
    have hq_sum : ‖(χ₀ - z) + w ^ 2 / γ‖ ≤ (C₁ ^ 2 / Real.sqrt (b ^ 2 + c ^ 2) + 1) * s ^ 2 := by
      have ht := norm_add_le (χ₀ - z) (w ^ 2 / γ)
      rw [hs_sq, norm_div, Complex.norm_pow, hcm_norm] at ht
      have hw2 : ‖w‖ ^ 2 / Real.sqrt (b ^ 2 + c ^ 2) ≤
          (C₁ ^ 2 / Real.sqrt (b ^ 2 + c ^ 2)) * s ^ 2 := by
        calc
          ‖w‖ ^ 2 / Real.sqrt (b ^ 2 + c ^ 2)
            ≤ (C₁ * s) ^ 2 / Real.sqrt (b ^ 2 + c ^ 2) :=
              div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg w) hw_ub 2) hbc_pos.le
          _ = (C₁ ^ 2 / Real.sqrt (b ^ 2 + c ^ 2)) * s ^ 2 := by ring
      linarith
    have hnum_le : ‖G_0‖ * ((b ^ 2 + c ^ 2) * ‖(χ₀ - z) - w ^ 2 / γ‖ *
        ‖(χ₀ - z) + w ^ 2 / γ‖) ≤ K₂ * s ^ 5 := by
      have hm1 : ‖(χ₀ - z) - w ^ 2 / γ‖ * ‖(χ₀ - z) + w ^ 2 / γ‖ ≤
          (C_q * C₁ ^ 3) * (C₁ ^ 2 / Real.sqrt (b ^ 2 + c ^ 2) + 1) * s ^ 5 := by
        exact (mul_le_mul hq_diff hq_sum (norm_nonneg _) (by positivity)).trans_eq (by ring)
      have hm2' := mul_le_mul_of_nonneg_left hm1 (show 0 ≤ b ^ 2 + c ^ 2 by positivity)
      calc
        ‖G_0‖ * ((b ^ 2 + c ^ 2) * ‖(χ₀ - z) - w ^ 2 / γ‖ * ‖(χ₀ - z) + w ^ 2 / γ‖)
          = ‖G_0‖ * ((b ^ 2 + c ^ 2) *
              (‖(χ₀ - z) - w ^ 2 / γ‖ * ‖(χ₀ - z) + w ^ 2 / γ‖)) := by ring
        _ ≤ 2 * ((b ^ 2 + c ^ 2) *
              ((C_q * C₁ ^ 3) * (C₁ ^ 2 / Real.sqrt (b ^ 2 + c ^ 2) + 1) * s ^ 5)) :=
            mul_le_mul hG0_le2 hm2' (by positivity) (by norm_num)
        _ = K₂ * s ^ 5 := by dsimp only [K₂]; ring
    have hden_le : 16 * c₁ ^ 4 * s ^ 6 ≤ 16 * ‖w‖ ^ 4 * s ^ 2 := by
      calc
        16 * c₁ ^ 4 * s ^ 6 = 16 * (c₁ ^ 4 * s ^ 4) * s ^ 2 := by ring
        _ ≤ 16 * ‖w‖ ^ 4 * s ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw4_lb (by norm_num))
            (sq_nonneg s)
    calc
      ‖G_0‖ * ((b ^ 2 + c ^ 2) * ‖(χ₀ - z) - w ^ 2 / γ‖ * ‖(χ₀ - z) + w ^ 2 / γ‖) /
          (16 * ‖w‖ ^ 4 * s ^ 2)
        ≤ (K₂ * s ^ 5) / (16 * c₁ ^ 4 * s ^ 6) :=
          div_le_div₀ (by dsimp only [K₂]; positivity) hnum_le (by positivity) hden_le
      _ = (K₂ / (16 * c₁ ^ 4)) * s⁻¹ := by field_simp [hs_pos.ne', hc₁_pos.ne']
  have hp_rem3 : ‖(1 - starRingEnd ℂ χ₀ / χ₀) / (16 * (starRingEnd ℂ χ₀ - z))‖ ≤ K₃ * s⁻¹ := by
    rw [norm_div, norm_mul, norm_ofNat]
    have hnum2 : ‖1 - starRingEnd ℂ χ₀ / χ₀‖ ≤ 2 := by
      have ht := norm_sub_le (1 : ℂ) (starRingEnd ℂ χ₀ / χ₀)
      rw [norm_one, norm_div, Complex.norm_conj, div_self hR₀.ne'] at ht; linarith
    have hd2_lb : (b / C₁) ^ 2 ≤ ‖starRingEnd ℂ χ₀ - z‖ := by
      have h1 : b / C₁ ≤ ‖starRingEnd ℂ χ₀ - z‖ ^ (1 / 2 : ℝ) :=
        (div_le_iff₀' hC₁_pos).mpr (hwm_ge_b.trans hm2)
      have hsq := pow_le_pow_left₀ (by positivity) h1 2
      rwa [← Real.sqrt_eq_rpow, Real.sq_sqrt hd2_pos.le] at hsq
    have h1_le : 1 ≤ (r_loc / c₁) * s⁻¹ := by
      calc
        1 = s * s⁻¹ := (mul_inv_cancel₀ hs_pos.ne').symm
        _ ≤ (r_loc / c₁) * s⁻¹ :=
          mul_le_mul_of_nonneg_right hs_le_rloc (inv_nonneg.mpr hs_pos.le)
    calc
      ‖1 - starRingEnd ℂ χ₀ / χ₀‖ / (16 * ‖starRingEnd ℂ χ₀ - z‖)
        ≤ (2 / (16 * (b / C₁) ^ 2)) * 1 := by
          rw [mul_one]
          exact div_le_div₀ (by norm_num) hnum2 (by positivity)
            (mul_le_mul_of_nonneg_left hd2_lb (by norm_num))
      _ ≤ (2 / (16 * (b / C₁) ^ 2)) * ((r_loc / c₁) * s⁻¹) :=
          mul_le_mul_of_nonneg_left h1_le (by positivity)
      _ = K₃ * s⁻¹ := by dsimp only [K₃]; ring
  have htri := (norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add hp_rem1 hp_rem2)) hp_rem3)
  rw [hs_neg]
  refine htri.trans ?_
  have hextra : 0 ≤ 1 * s⁻¹ := by positivity
  dsimp only [M_loc]
  linarith

/-- Darboux bound `O(1 / (√(r + 1) * ‖χ_0‖^r))` on the pole-subtracted kernel `tsP2A0Sub`. -/
theorem exists_tsP2A0Sub_bound {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    ∃ C_sub > 0, ∀ r : ℕ,
      ‖tsTaylorCoeff (tsP2A0Sub b c) r‖ ≤
        C_sub / (Real.sqrt (r + 1) * ‖tsSingulant₀ b c‖ ^ r) := by
  obtain ⟨_, _, C₁, hC₁_pos, hbr⟩ := exists_branch_dist_equiv hb hc
  obtain ⟨r_loc, hr_loc_pos, M_loc, hMloc_pos, hloc⟩ := tsP2A0Sub_plus_loc_bound hb hc
  obtain ⟨K₀, hK₀_pos, hK₀⟩ := one_le_sqrt_R_mul_rpow_neg_half hb hc
  obtain ⟨c_Xz, hcXz_pos, hXoZ_lb⟩ := exists_norm_tsXoZ_ge hb hc
  set χ₀ := tsSingulant₀ b c
  have hχ_ne : χ₀ ≠ 0 := tsSingulant₀_ne_zero hb.ne' hc
  have hχb_ne : starRingEnd ℂ χ₀ ≠ 0 := star_ne_zero.mpr hχ_ne
  have hR₀ : 0 < ‖χ₀‖ := norm_pos_iff.mpr hχ_ne
  set M_X : ℝ := tsMaxX b c
  have hMX_pos : 0 < M_X := by dsimp only [M_X]; rw [tsMaxX_def]; positivity
  set M_D : ℝ := b ^ 2 + c * (c + M_X)
  have hMD_pos : 0 < M_D := by dsimp only [M_D]; positivity
  set R_ub : ℝ := 3 * ‖χ₀‖ + 1
  set M_A0_far : ℝ := M_D ^ 2 *
    ((2 * M_X + c) * (b ^ 2 + (c + M_X) ^ 2) + M_X * (c + M_X) ^ 2) / (c_Xz * r_loc ^ 8)
  set M_far : ℝ := (R_ub ^ 2 / ‖χ₀‖ ^ 2) * M_A0_far +
    2 / (16 * (r_loc / C₁) ^ 2) + 2 / (16 * (r_loc / C₁) ^ 2) + 1
  have hMfar_pos : 0 < M_far := by
    dsimp only [M_far, M_A0_far, R_ub]; positivity
  set M_tot : ℝ := M_loc + M_far * K₀
  have hMtot_pos : 0 < M_tot := by dsimp only [M_tot]; positivity
  have hP2A0Sub_ub : ∀ z ∈ tsShrunkPacMan b c,
      ‖tsP2A0Sub b c z‖ ≤ M_tot * (‖χ₀ - z‖ ^ (-(1 / 2 : ℝ)) +
        ‖starRingEnd ℂ χ₀ - z‖ ^ (-(1 / 2 : ℝ))) := by
    intro z hz
    obtain ⟨_, hp2, _, hm2⟩ := hbr z hz
    obtain ⟨hd1_ne, hd2_ne⟩ := tsSub_chi0_ne_zero hb hc hz
    have hd1_pos : 0 < ‖χ₀ - z‖ := norm_pos_iff.mpr hd1_ne
    have hd2_pos : 0 < ‖starRingEnd ℂ χ₀ - z‖ := norm_pos_iff.mpr hd2_ne
    rcases le_or_gt ‖tsInvSingulant b c z - tsBranchPlus b c‖ r_loc with hwp | hwp
    · have h1 := hloc z hz hwp
      have hr2_nn : 0 ≤ ‖starRingEnd ℂ χ₀ - z‖ ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hd2_pos.le _
      have hr1_nn : 0 ≤ ‖χ₀ - z‖ ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hd1_pos.le _
      have hfk_nn : 0 ≤ (M_far * K₀) * (‖χ₀ - z‖ ^ (-(1 / 2 : ℝ)) +
          ‖starRingEnd ℂ χ₀ - z‖ ^ (-(1 / 2 : ℝ))) :=
        mul_nonneg (mul_nonneg hMfar_pos.le hK₀_pos.le) (add_nonneg hr1_nn hr2_nn)
      have hl_nn : 0 ≤ M_loc * ‖starRingEnd ℂ χ₀ - z‖ ^ (-(1 / 2 : ℝ)) :=
        mul_nonneg hMloc_pos.le hr2_nn
      dsimp only [M_tot]
      linarith
    · rcases le_or_gt ‖tsInvSingulant b c z - tsBranchMinus b c‖ r_loc with hwm | hwm
      · have hcz : starRingEnd ℂ z ∈ tsShrunkPacMan b c := conj_mem_tsShrunkPacMan hz
        have hz_big := tsShrunkPacMan_subset hb hc hz
        have hbp_conj : starRingEnd ℂ (tsBranchMinus b c) = tsBranchPlus b c := by
          rw [tsBranchMinus_def, tsBranchPlus_def]; simp
        have hwp_cz : ‖tsInvSingulant b c (starRingEnd ℂ z) - tsBranchPlus b c‖ ≤ r_loc := by
          rw [tsInvSingulant_conj hb hc hz_big, ← hbp_conj, ← map_sub, Complex.norm_conj]
          exact hwm
        have h2 := hloc (starRingEnd ℂ z) hcz hwp_cz
        have hd_cz : ‖χ₀ - starRingEnd ℂ z‖ = ‖starRingEnd ℂ χ₀ - z‖ := by
          have hrw : starRingEnd ℂ (χ₀ - starRingEnd ℂ z) = starRingEnd ℂ χ₀ - z := by simp
          rw [← Complex.norm_conj (χ₀ - starRingEnd ℂ z), hrw]
        rw [tsP2A0Sub_conj hb hc hz, Complex.norm_conj, hd_cz] at h2
        have hr1_nn : 0 ≤ ‖χ₀ - z‖ ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hd1_pos.le _
        have hr2_nn : 0 ≤ ‖starRingEnd ℂ χ₀ - z‖ ^ (-(1 / 2 : ℝ)) :=
          Real.rpow_nonneg hd2_pos.le _
        have hfk_nn : 0 ≤ (M_far * K₀) * (‖χ₀ - z‖ ^ (-(1 / 2 : ℝ)) +
            ‖starRingEnd ℂ χ₀ - z‖ ^ (-(1 / 2 : ℝ))) :=
          mul_nonneg (mul_nonneg hMfar_pos.le hK₀_pos.le) (add_nonneg hr1_nn hr2_nn)
        have hl_nn : 0 ≤ M_loc * ‖χ₀ - z‖ ^ (-(1 / 2 : ℝ)) :=
          mul_nonneg hMloc_pos.le hr1_nn
        dsimp only [M_tot]
        linarith
      · -- Both `‖X(z) - X_+‖ > r_loc` and `‖X(z) - X_-‖ > r_loc`
        have hd1_lb : (r_loc / C₁) ^ 2 ≤ ‖χ₀ - z‖ := by
          have h1 : r_loc / C₁ ≤ ‖χ₀ - z‖ ^ (1 / 2 : ℝ) :=
            (div_le_iff₀' hC₁_pos).mpr (hwp.le.trans hp2)
          have hsq := pow_le_pow_left₀ (by positivity) h1 2
          rwa [← Real.sqrt_eq_rpow, Real.sq_sqrt hd1_pos.le] at hsq
        have hd2_lb : (r_loc / C₁) ^ 2 ≤ ‖starRingEnd ℂ χ₀ - z‖ := by
          have h1 : r_loc / C₁ ≤ ‖starRingEnd ℂ χ₀ - z‖ ^ (1 / 2 : ℝ) :=
            (div_le_iff₀' hC₁_pos).mpr (hwm.le.trans hm2)
          have hsq := pow_le_pow_left₀ (by positivity) h1 2
          rwa [← Real.sqrt_eq_rpow, Real.sq_sqrt hd2_pos.le] at hsq
        have hS_lb : r_loc ^ 2 ≤ ‖tsS b c (tsInvSingulant b c z)‖ := by
          rw [tsS_eq_mul_branches, norm_mul]
          exact (mul_le_mul hwp.le hwm.le hr_loc_pos.le (norm_nonneg _)).trans_eq' (sq r_loc).symm
        have hP2_ub : ‖tsP2 b c z‖ ≤ R_ub ^ 2 / ‖χ₀‖ ^ 2 := by
          have h1 : 1 - z / χ₀ = (χ₀ - z) / χ₀ := by field_simp [hχ_ne]
          have h2 : 1 - z / starRingEnd ℂ χ₀ = (starRingEnd ℂ χ₀ - z) / starRingEnd ℂ χ₀ := by
            field_simp [hχb_ne]
          rw [tsP2_def, h1, h2, norm_mul, norm_div, norm_div, Complex.norm_conj,
            div_mul_div_comm, ← sq]
          have hz_lt : ‖z‖ ≤ (3 / 2) * ‖χ₀‖ := by
            rw [tsShrunkPacMan_def, pacManDomain_def] at hz
            have hlt := (mem_ball_zero_iff.mp hz.1).le
            have hδ8 := tsPacManDelta_le_eighth b c
            calc
              ‖z‖ ≤ ‖χ₀‖ * (1 + 2 * (tsPacManDelta b c / 2)) := hlt
              _ ≤ ‖χ₀‖ * (1 + 2 * ((1 / 8) / 2)) :=
                mul_le_mul_of_nonneg_left (by linarith) hR₀.le
              _ ≤ (3 / 2) * ‖χ₀‖ := by linarith
          have hd1_ub : ‖χ₀ - z‖ ≤ R_ub := by
            have ht := norm_sub_le χ₀ z; dsimp only [R_ub]; linarith
          have hd2_ub : ‖starRingEnd ℂ χ₀ - z‖ ≤ R_ub := by
            have ht := norm_sub_le (starRingEnd ℂ χ₀) z
            rw [Complex.norm_conj] at ht; dsimp only [R_ub]; linarith
          exact div_le_div_of_nonneg_right
            ((mul_le_mul hd1_ub hd2_ub (norm_nonneg _) (by dsimp only [R_ub]; positivity)).trans_eq
              (sq R_ub).symm) (sq_nonneg _)
        have hA0_ub : ‖tsA0 b c z‖ ≤ M_A0_far := by
          rw [tsA0_def, norm_div, norm_mul, Complex.norm_pow, norm_mul, Complex.norm_pow]
          set X := tsInvSingulant b c z
          have hX_ub : ‖X‖ ≤ M_X := norm_tsInvSingulant_le hb hc (tsShrunkPacMan_subset hb hc hz)
          have hcX : ‖(c : ℂ) + X‖ ≤ c + M_X := by
            have := norm_add_le (c : ℂ) X; rw [Complex.norm_of_nonneg hc.le] at this; linarith
          have h2Xc : ‖2 * X + (c : ℂ)‖ ≤ 2 * M_X + c := by
            have := norm_add_le (2 * X) (c : ℂ)
            rw [norm_mul, norm_ofNat, Complex.norm_of_nonneg hc.le] at this; linarith
          have hS_ub : ‖tsS b c X‖ ≤ b ^ 2 + (c + M_X) ^ 2 := by
            rw [tsS_def]
            have ht := norm_add_le ((b : ℂ) ^ 2) (((c : ℂ) + X) ^ 2)
            rw [Complex.norm_pow, Complex.norm_of_nonneg hb.le, Complex.norm_pow] at ht
            linarith [pow_le_pow_left₀ (norm_nonneg _) hcX 2]
          have hD_ub : ‖tsD b c X‖ ≤ M_D := by
            rw [tsD_def]
            have ht := norm_add_le ((b : ℂ) ^ 2) ((c : ℂ) * ((c : ℂ) + X))
            rw [Complex.norm_pow, Complex.norm_of_nonneg hb.le, norm_mul,
              Complex.norm_of_nonneg hc.le] at ht
            have hmul_c := mul_le_mul_of_nonneg_left hcX hc.le
            dsimp only [M_D]; linarith
          have hnum_in : ‖(2 * X + (c : ℂ)) * tsS b c X - X * ((c : ℂ) + X) ^ 2‖ ≤
              (2 * M_X + c) * (b ^ 2 + (c + M_X) ^ 2) + M_X * (c + M_X) ^ 2 := by
            have ht := norm_sub_le ((2 * X + (c : ℂ)) * tsS b c X) (X * ((c : ℂ) + X) ^ 2)
            rw [norm_mul, norm_mul, Complex.norm_pow] at ht
            have hp_a := mul_le_mul h2Xc hS_ub (norm_nonneg _) (by positivity)
            have hp_b := mul_le_mul hX_ub (pow_le_pow_left₀ (norm_nonneg _) hcX 2)
              (by positivity) hMX_pos.le
            linarith
          have hS4_lb : r_loc ^ 8 ≤ ‖tsS b c X‖ ^ 4 :=
            (pow_le_pow_left₀ (by positivity) hS_lb 4).trans_eq' (by ring)
          have hnum_all : ‖tsD b c X‖ ^ 2 *
              ‖(2 * X + (c : ℂ)) * tsS b c X - X * ((c : ℂ) + X) ^ 2‖ ≤
              M_D ^ 2 *
                ((2 * M_X + c) * (b ^ 2 + (c + M_X) ^ 2) + M_X * (c + M_X) ^ 2) :=
            mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hD_ub 2) hnum_in
              (norm_nonneg _) (by positivity)
          have hden_lb : c_Xz * r_loc ^ 8 ≤ ‖tsXoZ b c z‖ * ‖tsS b c X‖ ^ 4 :=
            mul_le_mul (hXoZ_lb z hz) hS4_lb (by positivity) (norm_nonneg _)
          dsimp only [M_A0_far]
          exact div_le_div₀ (by positivity) hnum_all (by positivity) hden_lb
        have hpole1 : ‖(1 - χ₀ / starRingEnd ℂ χ₀) / (16 * (χ₀ - z))‖ ≤
            2 / (16 * (r_loc / C₁) ^ 2) := by
          rw [norm_div, norm_mul, norm_ofNat]
          have hn2 : ‖1 - χ₀ / starRingEnd ℂ χ₀‖ ≤ 2 := by
            have ht := norm_sub_le (1 : ℂ) (χ₀ / starRingEnd ℂ χ₀)
            rw [norm_one, norm_div, Complex.norm_conj, div_self hR₀.ne'] at ht; linarith
          exact div_le_div₀ (by norm_num) hn2 (by positivity)
            (mul_le_mul_of_nonneg_left hd1_lb (by norm_num))
        have hpole2 : ‖(1 - starRingEnd ℂ χ₀ / χ₀) / (16 * (starRingEnd ℂ χ₀ - z))‖ ≤
            2 / (16 * (r_loc / C₁) ^ 2) := by
          rw [norm_div, norm_mul, norm_ofNat]
          have hn2 : ‖1 - starRingEnd ℂ χ₀ / χ₀‖ ≤ 2 := by
            have ht := norm_sub_le (1 : ℂ) (starRingEnd ℂ χ₀ / χ₀)
            rw [norm_one, norm_div, Complex.norm_conj, div_self hR₀.ne'] at ht; linarith
          exact div_le_div₀ (by norm_num) hn2 (by positivity)
            (mul_le_mul_of_nonneg_left hd2_lb (by norm_num))
        have hub_far : ‖tsP2A0Sub b c z‖ ≤ M_far := by
          rw [tsP2A0Sub_def]
          have hp_pa := mul_le_mul hP2_ub hA0_ub (norm_nonneg _) (by positivity)
          have htri := (norm_add_le _ _).trans (add_le_add
            ((norm_add_le _ _).trans (add_le_add
              ((norm_mul _ _).le.trans hp_pa) hpole1)) hpole2)
          dsimp only [M_far]
          exact htri.trans (by linarith)
        have hr1_nn : 0 ≤ ‖χ₀ - z‖ ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hd1_pos.le _
        have hr2_nn : 0 ≤ ‖starRingEnd ℂ χ₀ - z‖ ^ (-(1 / 2 : ℝ)) :=
          Real.rpow_nonneg hd2_pos.le _
        have hfar_k := mul_le_mul_of_nonneg_left (hK₀ z hz) hMfar_pos.le
        rw [mul_one] at hfar_k
        have htot_step : ‖tsP2A0Sub b c z‖ ≤
            (M_far * K₀) * (‖χ₀ - z‖ ^ (-(1 / 2 : ℝ)) +
              ‖starRingEnd ℂ χ₀ - z‖ ^ (-(1 / 2 : ℝ))) :=
          (hub_far.trans hfar_k).trans_eq (by ring)
        have hl_nn : 0 ≤ M_loc * (‖χ₀ - z‖ ^ (-(1 / 2 : ℝ)) +
            ‖starRingEnd ℂ χ₀ - z‖ ^ (-(1 / 2 : ℝ))) :=
          mul_nonneg hMloc_pos.le (add_nonneg hr1_nn hr2_nn)
        dsimp only [M_tot]
        linarith
  exact tsShrunkPacMan_taylorCoeff_bound hb hc hMtot_pos.le
    (differentiableOn_tsP2A0Sub hb hc) hP2A0Sub_ub

/-- Exact Taylor decomposition of `tsA0Coeff b c r` into `tsP2A0Sub` plus the two `-1 / 16` simple
poles at `χ_0` and `\bar{χ}_0`. -/
theorem tsA0Coeff_eq_sub_poles {b c : ℝ} (hb : 0 < b) (hc : 0 < c) (r : ℕ) :
    tsA0Coeff b c r =
      tsTaylorCoeff (tsP2A0Sub b c) r -
        (1 - tsSingulant₀ b c / starRingEnd ℂ (tsSingulant₀ b c)) /
          (16 * tsSingulant₀ b c ^ (r + 1)) -
        (1 - starRingEnd ℂ (tsSingulant₀ b c) / tsSingulant₀ b c) /
          (16 * starRingEnd ℂ (tsSingulant₀ b c) ^ (r + 1)) := by
  set χ₀ := tsSingulant₀ b c
  have hχ_ne : χ₀ ≠ 0 := tsSingulant₀_ne_zero hb.ne' hc
  have hχb_ne : starRingEnd ℂ χ₀ ≠ 0 := star_ne_zero.mpr hχ_ne
  set c_p : ℂ := (1 - χ₀ / starRingEnd ℂ χ₀) / 16
  set c_m : ℂ := (1 - starRingEnd ℂ χ₀ / χ₀) / 16
  have hev : (fun z ↦ tsP2 b c z * tsA0 b c z) =ᶠ[𝓝 0]
      fun z ↦ tsP2A0Sub b c z - c_p * (χ₀ - z) ^ (-((1 : ℕ) : ℤ)) -
        c_m * (starRingEnd ℂ χ₀ - z) ^ (-((1 : ℕ) : ℤ)) := by
    filter_upwards [(isOpen_tsShrunkPacMan hb hc).mem_nhds (zero_mem_tsShrunkPacMan hb hc)]
      with z hz
    obtain ⟨hd1, hd2⟩ := tsSub_chi0_ne_zero hb hc hz
    have hd1' : χ₀ - z ≠ 0 := hd1
    have hd2' : starRingEnd ℂ χ₀ - z ≠ 0 := hd2
    have hχ' : tsSingulant₀ b c = χ₀ := rfl
    rw [tsP2A0Sub_def, hχ']
    dsimp only [c_p, c_m]
    simp only [Nat.cast_one, zpow_neg_one]
    field_simp [hd1', hd2']
    ring
  have hsub_an : AnalyticAt ℂ (tsP2A0Sub b c) 0 :=
    (differentiableOn_tsP2A0Sub hb hc).analyticAt
      ((isOpen_tsShrunkPacMan hb hc).mem_nhds (zero_mem_tsShrunkPacMan hb hc))
  have hp1_an : AnalyticAt ℂ (fun z ↦ (χ₀ - z) ^ (-((1 : ℕ) : ℤ))) 0 :=
    (analyticAt_const.sub analyticAt_id).zpow (by simpa using hχ_ne)
  have hp2_an : AnalyticAt ℂ (fun z ↦ (starRingEnd ℂ χ₀ - z) ^ (-((1 : ℕ) : ℤ))) 0 :=
    (analyticAt_const.sub analyticAt_id).zpow (by simpa using hχb_ne)
  have hcp1_an : AnalyticAt ℂ (fun z ↦ c_p * (χ₀ - z) ^ (-((1 : ℕ) : ℤ))) 0 :=
    analyticAt_const.mul hp1_an
  have hcm2_an : AnalyticAt ℂ (fun z ↦ c_m * (starRingEnd ℂ χ₀ - z) ^ (-((1 : ℕ) : ℤ))) 0 :=
    analyticAt_const.mul hp2_an
  have hsub1_an : AnalyticAt ℂ
      (fun z ↦ tsP2A0Sub b c z - c_p * (χ₀ - z) ^ (-((1 : ℕ) : ℤ))) 0 :=
    hsub_an.sub hcp1_an
  rw [tsA0Coeff_def, tsTaylorCoeff_congr_nhds hev,
    tsTaylorCoeff_sub hsub1_an hcm2_an r,
    tsTaylorCoeff_sub hsub_an hcp1_an r,
    tsTaylorCoeff_const_mul c_p hp1_an r, tsTaylorCoeff_const_mul c_m hp2_an r,
    tsTaylorCoeff_inv_sub_pow hχ_ne le_rfl r, tsTaylorCoeff_inv_sub_pow hχb_ne le_rfl r]
  have hgam_eq : Real.Gamma ((1 : ℕ) + (r : ℝ)) / (Real.Gamma (1 : ℕ) * r.factorial) = 1 := by
    have hrw : ((1 : ℕ) : ℝ) + (r : ℝ) = (r : ℝ) + 1 := by push_cast; ring
    rw [hrw, Real.Gamma_nat_eq_factorial, Nat.cast_one, Real.Gamma_one, one_mul, div_self]
    exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
  rw [hgam_eq, Complex.ofReal_one, show 1 + r = r + 1 by omega]
  dsimp only [c_p, c_m, χ₀]
  ring

/-- Global Taylor bound `‖tsA0Coeff b c r‖ ≤ C_A0 / ‖χ_0‖^r`. -/
theorem exists_tsA0Coeff_bound {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    ∃ C_A0 > 0, ∀ r : ℕ,
      ‖tsA0Coeff b c r‖ ≤ C_A0 / ‖tsSingulant₀ b c‖ ^ r := by
  obtain ⟨C_sub, hCsub_pos, hCsub⟩ := exists_tsP2A0Sub_bound hb hc
  set χ₀ := tsSingulant₀ b c
  have hR₀ : 0 < ‖χ₀‖ := norm_pos_iff.mpr (tsSingulant₀_ne_zero hb.ne' hc)
  refine ⟨C_sub + 1 / (4 * ‖χ₀‖) + 1, by positivity, fun r ↦ ?_⟩
  rw [tsA0Coeff_eq_sub_poles hb hc r]
  have h1 : ‖tsTaylorCoeff (tsP2A0Sub b c) r‖ ≤ C_sub / ‖χ₀‖ ^ r := by
    have hsq : 1 ≤ Real.sqrt (r + 1) := by
      calc
        (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt ((r : ℝ) + 1) :=
          Real.sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α := ℝ) r])
    exact (hCsub r).trans (div_le_div_of_nonneg_left hCsub_pos.le (pow_pos hR₀ r)
      (le_mul_of_one_le_left (pow_nonneg hR₀.le r) hsq))
  have hp1 : ‖(1 - χ₀ / starRingEnd ℂ χ₀) / (16 * χ₀ ^ (r + 1))‖ ≤
      (1 / (8 * ‖χ₀‖)) / ‖χ₀‖ ^ r := by
    rw [norm_div, norm_mul, norm_ofNat, Complex.norm_pow, pow_succ]
    have hn2 : ‖1 - χ₀ / starRingEnd ℂ χ₀‖ ≤ 2 := by
      have ht := norm_sub_le (1 : ℂ) (χ₀ / starRingEnd ℂ χ₀)
      rw [norm_one, norm_div, Complex.norm_conj, div_self hR₀.ne'] at ht; linarith
    calc
      ‖1 - χ₀ / starRingEnd ℂ χ₀‖ / (16 * (‖χ₀‖ ^ r * ‖χ₀‖))
        ≤ 2 / (16 * (‖χ₀‖ ^ r * ‖χ₀‖)) := div_le_div_of_nonneg_right hn2 (by positivity)
      _ = (1 / (8 * ‖χ₀‖)) / ‖χ₀‖ ^ r := by field_simp [hR₀.ne']; ring
  have hp2 : ‖(1 - starRingEnd ℂ χ₀ / χ₀) / (16 * starRingEnd ℂ χ₀ ^ (r + 1))‖ ≤
      (1 / (8 * ‖χ₀‖)) / ‖χ₀‖ ^ r := by
    rw [norm_div, norm_mul, norm_ofNat, Complex.norm_pow, Complex.norm_conj, pow_succ]
    have hn2 : ‖1 - starRingEnd ℂ χ₀ / χ₀‖ ≤ 2 := by
      have ht := norm_sub_le (1 : ℂ) (starRingEnd ℂ χ₀ / χ₀)
      rw [norm_one, norm_div, Complex.norm_conj, div_self hR₀.ne'] at ht; linarith
    calc
      ‖1 - starRingEnd ℂ χ₀ / χ₀‖ / (16 * (‖χ₀‖ ^ r * ‖χ₀‖))
        ≤ 2 / (16 * (‖χ₀‖ ^ r * ‖χ₀‖)) := div_le_div_of_nonneg_right hn2 (by positivity)
      _ = (1 / (8 * ‖χ₀‖)) / ‖χ₀‖ ^ r := by field_simp [hR₀.ne']; ring
  have ht1 := norm_sub_le
    (tsTaylorCoeff (tsP2A0Sub b c) r - (1 - χ₀ / starRingEnd ℂ χ₀) / (16 * χ₀ ^ (r + 1)))
    ((1 - starRingEnd ℂ χ₀ / χ₀) / (16 * starRingEnd ℂ χ₀ ^ (r + 1)))
  have ht2 := norm_sub_le (tsTaylorCoeff (tsP2A0Sub b c) r)
    ((1 - χ₀ / starRingEnd ℂ χ₀) / (16 * χ₀ ^ (r + 1)))
  have hcomb : C_sub / ‖χ₀‖ ^ r + (1 / (8 * ‖χ₀‖)) / ‖χ₀‖ ^ r + (1 / (8 * ‖χ₀‖)) / ‖χ₀‖ ^ r ≤
      (C_sub + 1 / (4 * ‖χ₀‖) + 1) / ‖χ₀‖ ^ r := by
    have heq : C_sub / ‖χ₀‖ ^ r + (1 / (8 * ‖χ₀‖)) / ‖χ₀‖ ^ r + (1 / (8 * ‖χ₀‖)) / ‖χ₀‖ ^ r =
        (C_sub + 1 / (4 * ‖χ₀‖)) / ‖χ₀‖ ^ r := by ring
    rw [heq]
    exact div_le_div_of_nonneg_right (by linarith) (pow_nonneg hR₀.le r)
  linarith

end Papers.arxiv_2509_14763
