module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayantan Choudhury, Nicolas Loizou,
   "Extragradient Method for $(L_0, L_1)$-Lipschitz Root-finding Problems", arXiv:2510.22421,
   https://arxiv.org/abs/2510.22421v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2510_22421/README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2510_22421.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Papers.arxiv_2510_22421.EquivFormulation
import Papers.arxiv_2510_22421.OneStep

/-!
# Weak Minty Counterexample Operator and One-Step Bounds (`arXiv:2510.22421`)

Constructs the planar radial rotation operator
`wmCounterExOp x = (‖x‖² / (‖x‖⁴ + 1)) • J x` on `EuclideanSpace ℝ (Fin 2)` and proves its
`(1 / 100)`-symmetric `(0, 1)`-Lipschitzness, `0`-weak Minty property, and one-step extragradient
bounds used in `WeakMinty01Disproof.lean` to refute the literal Theorem 3.9 display
(`\label{theorem:weak_minty_alpha01}`, `main.tex` lines 520–529) of Sayantan Choudhury and
Nicolas Loizou, *Extragradient Method for $(L_0, L_1)$-Lipschitz Root-finding Problems*
(`arXiv:2510.22421`).

## Main declarations

- `Papers.arxiv_2510_22421.wmCounterExOp`: counterexample operator `x ↦ (‖x‖²/(‖x‖⁴+1)) • J x`.
- `Papers.arxiv_2510_22421.wmCounterExOp_norm`,
  `Papers.arxiv_2510_22421.wmCounterExOp_norm_sq_le`,
  `Papers.arxiv_2510_22421.wmCounterExOp_zero`,
  `Papers.arxiv_2510_22421.wmCounterExOp_isAlphaSymL0L1`,
  `Papers.arxiv_2510_22421.wmCounterExOp_weakMinty`.
- `Papers.arxiv_2510_22421.wmStep`, `Papers.arxiv_2510_22421.wmStep_eq`,
  `Papers.arxiv_2510_22421.wm_step_drop`, `Papers.arxiv_2510_22421.wm_ge_interval`,
  `Papers.arxiv_2510_22421.wm_mid_bound`, `Papers.arxiv_2510_22421.wm_dec_all`.

## Source correspondence

- Section 3.3 Theorem 3.9: counterexample operator and
  one-step trajectory bounds.

## Formalization Notes

See `README.md#formalization-notes` and `WeakMinty01Disproof.lean`.
-/

@[expose] public section

namespace Papers.arxiv_2510_22421

open Filter Set
open scoped InnerProductSpace Topology

section WeakMinty01Operator

private lemma two_mul_sqrt_two_eq_rpow : 2 * Real.sqrt 2 = (2 : ℝ) ^ (3 / 2 : ℝ) := by
  calc 2 * Real.sqrt 2 = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (1 / 2 : ℝ) := by
        rw [Real.rpow_one, Real.sqrt_eq_rpow]
    _ = (2 : ℝ) ^ (1 + 1 / 2 : ℝ) := (Real.rpow_add two_pos _ _).symm
    _ = (2 : ℝ) ^ (3 / 2 : ℝ) := by norm_num

private lemma le_rpow_inv100_of_pow100_le {a b : ℝ} (ha : 0 ≤ a) (h : a ^ (100 : ℕ) ≤ b) :
    a ≤ b ^ (1 / 100 : ℝ) := by
  have hr := Real.rpow_le_rpow (pow_nonneg ha 100) h (by norm_num : (0 : ℝ) ≤ 1 / 100)
  rw [← Real.rpow_natCast a 100, ← Real.rpow_mul ha] at hr
  norm_num at hr
  exact hr

private noncomputable def rotJ :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (Matrix.toEuclideanLin (Matrix.of ![![0, -1], ![1, 0]])).toContinuousLinearMap

private lemma rotJ_zero (x : EuclideanSpace ℝ (Fin 2)) :
    (rotJ x).ofLp 0 = -(x.ofLp 1) := by
  simp [rotJ, Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_two]

private lemma rotJ_one (x : EuclideanSpace ℝ (Fin 2)) :
    (rotJ x).ofLp 1 = x.ofLp 0 := by
  simp [rotJ, Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_two]

private lemma rotJ_norm_sq (x : EuclideanSpace ℝ (Fin 2)) :
    ‖rotJ x‖ ^ 2 = ‖x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_two, rotJ_zero, rotJ_one]
  ring

private lemma rotJ_inner_self (x : EuclideanSpace ℝ (Fin 2)) :
    ⟪rotJ x, x⟫_ℝ = 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Fin.sum_univ_two, rotJ_zero, rotJ_one]
  ring

private lemma rotJ_rotJ (x : EuclideanSpace ℝ (Fin 2)) :
    rotJ (rotJ x) = -x := by
  ext i
  fin_cases i
  · simp [rotJ_zero, rotJ_one]
  · simp [rotJ_zero, rotJ_one]

/-- Planar counterexample operator `x ↦ (‖x‖² / (‖x‖⁴ + 1)) • J x` on `EuclideanSpace ℝ (Fin 2)`
for the literal Theorem 3.9 display. -/
noncomputable def wmCounterExOp (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  (⟪x, x⟫_ℝ / (⟪x, x⟫_ℝ ^ 2 + 1)) • WithLp.toLp 2 ![-(x.ofLp 1), x.ofLp 0]

private lemma wmCounterExOp_eq_rotJ (x : EuclideanSpace ℝ (Fin 2)) :
    wmCounterExOp x = (⟪x, x⟫_ℝ / (⟪x, x⟫_ℝ ^ 2 + 1)) • rotJ x := by
  dsimp only [wmCounterExOp]
  congr 1
  ext i
  fin_cases i <;> simp [rotJ_zero, rotJ_one]

private lemma wmCounterExOp_eq_norm_rotJ :
    wmCounterExOp = fun y : EuclideanSpace ℝ (Fin 2) ↦
      (‖y‖ ^ 2 / ((‖y‖ ^ 2) ^ 2 + 1)) • rotJ y := by
  funext y
  rw [wmCounterExOp_eq_rotJ, real_inner_self_eq_norm_sq]

private lemma wmCounterExOp_deriv (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt wmCounterExOp
      ((⟪x, x⟫_ℝ / (⟪x, x⟫_ℝ ^ 2 + 1)) • rotJ +
        ((2 * (1 - ⟪x, x⟫_ℝ ^ 2) / (⟪x, x⟫_ℝ ^ 2 + 1) ^ 2) • innerSL ℝ x).smulRight
          (rotJ x)) x := by
  have hs : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2) (2 • innerSL ℝ x) x :=
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have hden_ne : (‖x‖ ^ 2) ^ 2 + 1 ≠ 0 := by positivity
  have hg : HasDerivAt (fun t : ℝ ↦ t / (t ^ 2 + 1))
      ((1 - (‖x‖ ^ 2) ^ 2) / ((‖x‖ ^ 2) ^ 2 + 1) ^ 2) (‖x‖ ^ 2) := by
    have h := (hasDerivAt_id (‖x‖ ^ 2)).div ((hasDerivAt_pow 2 (‖x‖ ^ 2)).add_const (1 : ℝ))
      hden_ne
    refine h.congr_deriv ?_
    simp only [id_eq, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    field_simp [hden_ne]
    ring
  have hphi : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2 / ((‖y‖ ^ 2) ^ 2 + 1))
      ((2 * (1 - (‖x‖ ^ 2) ^ 2) / ((‖x‖ ^ 2) ^ 2 + 1) ^ 2) • innerSL ℝ x) x := by
    have hc := hg.comp_hasFDerivAt x hs
    refine hc.congr_fderiv ?_
    ext v
    simp [coe_innerSL_apply, smul_eq_mul]
    ring
  have hsm := hphi.smul (rotJ.hasFDerivAt (x := x))
  change HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦
    (‖y‖ ^ 2 / ((‖y‖ ^ 2) ^ 2 + 1)) • rotJ y) _ x at hsm
  rw [← wmCounterExOp_eq_norm_rotJ] at hsm
  refine hsm.congr_fderiv ?_
  ext v
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, coe_innerSL_apply,
    smul_eq_mul, real_inner_self_eq_norm_sq]

private lemma wmCounterExOp_contDiff : ContDiff ℝ 1 wmCounterExOp := by
  rw [wmCounterExOp_eq_norm_rotJ]
  have hs_cd : ContDiff ℝ 1 (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2) := contDiff_norm_sq ℝ
  have hphi_cd :
      ContDiff ℝ 1 (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2 / ((‖y‖ ^ 2) ^ 2 + 1)) :=
    hs_cd.div ((hs_cd.pow 2).add contDiff_const) fun y ↦ by positivity
  exact hphi_cd.smul rotJ.contDiff

/-- Exact Euclidean norm `‖wmCounterExOp x‖ = ‖x‖³ / (‖x‖⁴ + 1)`. -/
theorem wmCounterExOp_norm (x : EuclideanSpace ℝ (Fin 2)) :
    ‖wmCounterExOp x‖ = ‖x‖ ^ 3 / (‖x‖ ^ 4 + 1) := by
  rw [wmCounterExOp_eq_rotJ, real_inner_self_eq_norm_sq, norm_smul,
    Real.norm_of_nonneg (by positivity)]
  have hJr : ‖rotJ x‖ = ‖x‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (rotJ_norm_sq x)
  rw [hJr]
  ring

/-- Global squared norm bound `‖wmCounterExOp y‖² ≤ 1 / 3` for all `y`. -/
theorem wmCounterExOp_norm_sq_le (y : EuclideanSpace ℝ (Fin 2)) :
    ‖wmCounterExOp y‖ ^ 2 ≤ 1 / 3 := by
  rw [wmCounterExOp_norm y]
  set s := ‖y‖ ^ 2
  have hs_nn : 0 ≤ s := sq_nonneg _
  have hs4 : ‖y‖ ^ 4 = s ^ 2 := by dsimp only [s]; ring
  have hs_pow : (‖y‖ ^ 3) ^ 2 = s ^ 3 := by dsimp only [s]; ring
  rw [div_pow, hs4, hs_pow, div_le_iff₀ (by positivity)]
  have h1 : 0 ≤ (s ^ 2 - 3 / 2 * s - 1 / 4) ^ 2 := sq_nonneg _
  have h2 : 0 ≤ (s - 3 / 2 : ℝ) ^ 2 := sq_nonneg _
  nlinarith

private lemma wm_hsos_mid {s : ℝ} (hs_nn : 0 ≤ s) :
    25 * s * |3 - s ^ 2| ≤ 24 * (s ^ 2 + 1) ^ 2 := by
  rcases le_or_gt (s ^ 2) 3 with hs2_le | hs2_gt
  · rw [abs_of_nonneg (sub_nonneg.mpr hs2_le)]
    have hsos_pos : 0 ≤ 19 * s ^ 4 + (5 / 4 : ℝ) * (2 * s ^ 2 + 5 * s - 3) ^ 2 +
        (127 * s - 75) ^ 2 / 508 + 213 / 127 := by positivity
    linarith [show 24 * (s ^ 2 + 1) ^ 2 - 25 * s * (3 - s ^ 2) =
      19 * s ^ 4 + (5 / 4 : ℝ) * (2 * s ^ 2 + 5 * s - 3) ^ 2 +
        (127 * s - 75) ^ 2 / 508 + 213 / 127 by ring]
  · rw [abs_of_neg (sub_neg.mpr hs2_gt)]
    have hsos_pos : 0 ≤ s ^ 2 * ((4 * s - 4) ^ 2 + 8 * s ^ 2 + 7 * s + 32) +
        75 * s + 24 := by positivity
    linarith [show 24 * (s ^ 2 + 1) ^ 2 - 25 * s * (s ^ 2 - 3) =
      s ^ 2 * ((4 * s - 4) ^ 2 + 8 * s ^ 2 + 7 * s + 32) + 75 * s + 24 by ring]

/-- `wmCounterExOp` is `(1 / 100)`-symmetric `(0, 1)`-Lipschitz globally on `ℝ²`. -/
theorem wmCounterExOp_isAlphaSymL0L1 :
    IsAlphaSymL0L1 (1 / 100) 0 1 wmCounterExOp := by
  rw [isAlphaSymL0L1_iff_norm_fderiv_le wmCounterExOp_contDiff]
  refine ⟨by norm_num, by norm_num, le_rfl, zero_le_one, fun x ↦ ?_⟩
  rw [zero_add, one_mul]
  set r : ℝ := ‖x‖
  set s : ℝ := r ^ 2
  have hr_nn : 0 ≤ r := norm_nonneg x
  have hs_nn : 0 ≤ s := sq_nonneg r
  have hinner_eq : ⟪x, x⟫_ℝ = s := real_inner_self_eq_norm_sq x
  have hfd : fderiv ℝ wmCounterExOp x =
      ((s / (s ^ 2 + 1)) • rotJ +
        ((2 * (1 - s ^ 2) / (s ^ 2 + 1) ^ 2) • innerSL ℝ x).smulRight (rotJ x)) := by
    rw [(wmCounterExOp_deriv x).fderiv, hinner_eq]
  have hop_le : ‖fderiv ℝ wmCounterExOp x‖ ≤
      max (|s * (3 - s ^ 2)| / (s ^ 2 + 1) ^ 2) (s / (s ^ 2 + 1)) := by
    rcases eq_or_ne x 0 with rfl | hx
    · have hs0 : s = 0 := by simp [s, r]
      rw [hfd, hs0]
      simp
    · have hs_pos : 0 < s := by positivity
      set M : ℝ := max (|s * (3 - s ^ 2)| / (s ^ 2 + 1) ^ 2) (s / (s ^ 2 + 1))
      have hM_nn : 0 ≤ M := le_max_of_le_right (by positivity)
      rw [hfd]
      refine ContinuousLinearMap.opNorm_le_bound _ hM_nn fun v ↦ ?_
      set a : ℝ := ⟪x, v⟫_ℝ / s
      set b : ℝ := ⟪rotJ x, v⟫_ℝ / s
      have hv_eq : v = a • x + b • rotJ x := by
        ext i
        have hs_coord : x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 = s := by
          dsimp only [s, r]
          rw [EuclideanSpace.norm_sq_eq]
          simp [Fin.sum_univ_two]
        have ha_eq : a = (x.ofLp 0 * v.ofLp 0 + x.ofLp 1 * v.ofLp 1) / s := by
          dsimp only [a]
          rw [EuclideanSpace.inner_eq_star_dotProduct]
          simp [dotProduct, Fin.sum_univ_two]
          ring
        have hb_eq : b = (-(x.ofLp 1) * v.ofLp 0 + x.ofLp 0 * v.ofLp 1) / s := by
          dsimp only [b]
          rw [EuclideanSpace.inner_eq_star_dotProduct]
          simp [dotProduct, Fin.sum_univ_two, rotJ_zero, rotJ_one]
          ring
        fin_cases i
        · change v.ofLp 0 = a * x.ofLp 0 + b * (rotJ x).ofLp 0
          rw [rotJ_zero, ha_eq, hb_eq]
          field_simp [hs_pos.ne']
          rw [← hs_coord]
          ring
        · change v.ofLp 1 = a * x.ofLp 1 + b * (rotJ x).ofLp 1
          rw [rotJ_one, ha_eq, hb_eq]
          field_simp [hs_pos.ne']
          rw [← hs_coord]
          ring
      have hv_norm_sq : ‖v‖ ^ 2 = s * (a ^ 2 + b ^ 2) := by
        conv_lhs => rw [hv_eq]
        rw [norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
          real_inner_comm (rotJ x) x, rotJ_inner_self, mul_zero, mul_zero, mul_zero, add_zero,
          mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, rotJ_norm_sq]
        dsimp only [s, r]
        ring
      have happly :
          ((s / (s ^ 2 + 1)) • rotJ +
            ((2 * (1 - s ^ 2) / (s ^ 2 + 1) ^ 2) • innerSL ℝ x).smulRight (rotJ x)) v =
          (a * (s * (3 - s ^ 2) / (s ^ 2 + 1) ^ 2)) • rotJ x -
            (b * (s / (s ^ 2 + 1))) • x := by
        have hin : ⟪x, v⟫_ℝ = a * s := by dsimp only [a]; exact (div_mul_cancel₀ _ hs_pos.ne').symm
        have hJv : rotJ v = a • rotJ x - b • x := by
          conv_lhs => rw [hv_eq]
          rw [map_add, map_smul, map_smul, rotJ_rotJ, smul_neg, sub_eq_add_neg]
        simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
          ContinuousLinearMap.smulRight_apply, coe_innerSL_apply, smul_eq_mul, hJv, hin]
        have hs_ne : (s ^ 2 + 1) ^ 2 ≠ 0 := by positivity
        have hcoef : s / (s ^ 2 + 1) * a + 2 * (1 - s ^ 2) / (s ^ 2 + 1) ^ 2 * (a * s) =
            a * (s * (3 - s ^ 2) / (s ^ 2 + 1) ^ 2) := by
          field_simp [hs_ne]; ring
        calc (s / (s ^ 2 + 1)) • (a • rotJ x - b • x) +
              (2 * (1 - s ^ 2) / (s ^ 2 + 1) ^ 2 * (a * s)) • rotJ x
            = (s / (s ^ 2 + 1) * a + 2 * (1 - s ^ 2) / (s ^ 2 + 1) ^ 2 * (a * s)) • rotJ x -
                (b * (s / (s ^ 2 + 1))) • x := by module
          _ = (a * (s * (3 - s ^ 2) / (s ^ 2 + 1) ^ 2)) • rotJ x -
                (b * (s / (s ^ 2 + 1))) • x := by rw [hcoef]
      have hsq : ‖((s / (s ^ 2 + 1)) • rotJ +
            ((2 * (1 - s ^ 2) / (s ^ 2 + 1) ^ 2) • innerSL ℝ x).smulRight (rotJ x)) v‖ ^ 2 ≤
          (M * ‖v‖) ^ 2 := by
        rw [happly, norm_sub_sq_real, norm_smul, norm_smul, real_inner_smul_left,
          real_inner_smul_right, rotJ_inner_self, mul_zero, mul_zero, mul_zero, sub_zero,
          mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, rotJ_norm_sq]
        have hc1 : (|a * (s * (3 - s ^ 2) / (s ^ 2 + 1) ^ 2)|) ^ 2 ≤ a ^ 2 * M ^ 2 := by
          rw [sq_abs, mul_pow]
          have hle : |s * (3 - s ^ 2)| / (s ^ 2 + 1) ^ 2 ≤ M := le_max_left _ _
          have hsq1 : (s * (3 - s ^ 2) / (s ^ 2 + 1) ^ 2) ^ 2 ≤ M ^ 2 := by
            have hpos_s2 : 0 < (s ^ 2 + 1) ^ 2 := by positivity
            rw [← sq_abs, abs_div, abs_of_pos hpos_s2]
            exact pow_le_pow_left₀ (by positivity) hle 2
          exact mul_le_mul_of_nonneg_left hsq1 (sq_nonneg _)
        have hc2 : (|b * (s / (s ^ 2 + 1))|) ^ 2 ≤ b ^ 2 * M ^ 2 := by
          rw [sq_abs, mul_pow]
          have hle : s / (s ^ 2 + 1) ≤ M := le_max_right _ _
          have hsq2 : (s / (s ^ 2 + 1)) ^ 2 ≤ M ^ 2 :=
            pow_le_pow_left₀ (by positivity) hle 2
          exact mul_le_mul_of_nonneg_left hsq2 (sq_nonneg _)
        calc (|a * (s * (3 - s ^ 2) / (s ^ 2 + 1) ^ 2)|) ^ 2 * ‖x‖ ^ 2 +
              (|b * (s / (s ^ 2 + 1))|) ^ 2 * ‖x‖ ^ 2
            ≤ (a ^ 2 * M ^ 2) * s + (b ^ 2 * M ^ 2) * s := by
              change _ ≤ (a ^ 2 * M ^ 2) * ‖x‖ ^ 2 + (b ^ 2 * M ^ 2) * ‖x‖ ^ 2
              gcongr
          _ = M ^ 2 * (s * (a ^ 2 + b ^ 2)) := by ring
          _ = (M * ‖v‖) ^ 2 := by rw [mul_pow, ← hv_norm_sq]
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  refine hop_le.trans (max_le ?_ ?_)
  · rw [wmCounterExOp_norm x]
    have hs2 : s ^ 2 = r ^ 4 := by dsimp only [s]; ring
    have hpos_den : 0 < r ^ 4 + 1 := by positivity
    rcases eq_or_lt_of_le hr_nn with hr0 | hr_pos
    · have hx0 : x = 0 := norm_eq_zero.mp hr0.symm
      simp [hx0, s, r]
    · have hlhs_eq : |s * (3 - s ^ 2)| / (s ^ 2 + 1) ^ 2 =
          (r ^ 2 * |3 - r ^ 4|) / (r ^ 4 + 1) ^ 2 := by
        rw [abs_mul, abs_of_nonneg hs_nn, hs2]
      rw [hlhs_eq]
      rcases le_or_gt r (1 / 2 : ℝ) with hr_lo | hr_gt_half
      · have hpow100 : ((r ^ 2 * |3 - r ^ 4|) / (r ^ 4 + 1) ^ 2) ^ (100 : ℕ) ≤
            r ^ 3 / (r ^ 4 + 1) := by
          have hr2 : r ^ 2 ≤ 1 / 4 := by nlinarith
          have hr4_le : r ^ 4 ≤ 3 := by nlinarith
          have hstep1 : r ^ 2 * |3 - r ^ 4| / (r ^ 4 + 1) ^ 2 ≤ 3 * r ^ 2 := by
            rw [abs_of_nonneg (sub_nonneg.mpr hr4_le)]
            have h1 : 1 ≤ (r ^ 4 + 1) ^ 2 := one_le_pow₀ (by linarith [pow_nonneg hr_nn 4])
            have h2 : r ^ 2 * (3 - r ^ 4) ≤ r ^ 2 * 3 := by
              gcongr; linarith [pow_nonneg hr_nn 4]
            calc r ^ 2 * (3 - r ^ 4) / (r ^ 4 + 1) ^ 2
                ≤ r ^ 2 * (3 - r ^ 4) / 1 := div_le_div_of_nonneg_left (by positivity) one_pos h1
              _ = 3 * r ^ 2 - r ^ 2 * r ^ 4 := by ring
              _ ≤ 3 * r ^ 2 := by linarith [mul_nonneg (sq_nonneg r) (pow_nonneg hr_nn 4)]
          have hpow_le : (r ^ 2 * |3 - r ^ 4| / (r ^ 4 + 1) ^ 2) ^ (100 : ℕ) ≤
              (3 * r ^ 2) ^ (100 : ℕ) :=
            pow_le_pow_left₀ (by positivity) hstep1 100
          have h3_pow : (3 : ℝ) ^ (100 : ℕ) ≤ (2 : ℝ) ^ (160 : ℕ) := by
            have h35 : (3 : ℝ) ^ 5 ≤ (2 : ℝ) ^ 8 := by norm_num
            have h20 := pow_le_pow_left₀ (by positivity) h35 20
            simpa only [← pow_mul] using h20
          have hr197 : r ^ (197 : ℕ) ≤ (1 / 2 : ℝ) ^ (197 : ℕ) :=
            pow_le_pow_left₀ hr_nn hr_lo 197
          have hr4_bound : r ^ 4 + 1 ≤ 2 := by nlinarith
          have hr3_le : (3 * r ^ 2) ^ (100 : ℕ) ≤ r ^ 3 / 2 := by
            rw [mul_pow, ← pow_mul, show (2 * 100 : ℕ) = 3 + 197 by norm_num, pow_add,
              ← mul_assoc]
            have hcoeff : (3 : ℝ) ^ 100 * r ^ 197 ≤ 1 / 2 := by
              calc (3 : ℝ) ^ 100 * r ^ 197
                  ≤ (2 : ℝ) ^ 160 * (1 / 2 : ℝ) ^ 197 :=
                    mul_le_mul h3_pow hr197 (by positivity) (by positivity)
                _ = (2 : ℝ) ^ 160 * ((1 / 2 : ℝ) ^ 160 * (1 / 2 : ℝ) ^ 37) := by
                    rw [← pow_add]
                _ = ((2 : ℝ) * (1 / 2 : ℝ)) ^ 160 * (1 / 2 : ℝ) ^ 37 := by
                    rw [mul_pow, mul_assoc]
                _ = (1 / 2 : ℝ) ^ 37 := by norm_num
                _ ≤ 1 / 2 := by
                  rw [pow_succ]
                  exact mul_le_of_le_one_left (by norm_num)
                    (pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))
            have hmul := mul_le_mul_of_nonneg_right hcoeff (pow_nonneg hr_nn 3)
            linarith [show (1 / 2 : ℝ) * r ^ 3 = r ^ 3 / 2 by ring]
          have hr3_div : r ^ 3 / 2 ≤ r ^ 3 / (r ^ 4 + 1) :=
            div_le_div_of_nonneg_left (pow_nonneg hr_nn 3) hpos_den hr4_bound
          exact hpow_le.trans (hr3_le.trans hr3_div)
        exact le_rpow_inv100_of_pow100_le (by positivity) hpow100
      · rcases le_or_gt r (2 : ℝ) with hr_hi | hr_gt2
        · have hsos : 25 * s * |3 - s ^ 2| ≤ 24 * (s ^ 2 + 1) ^ 2 := wm_hsos_mid hs_nn
          have hbr_le : (r ^ 2 * |3 - r ^ 4|) / (r ^ 4 + 1) ^ 2 ≤ 24 / 25 := by
            rw [← hs2, div_le_iff₀ (by positivity)]
            linarith [show |s * (3 - s ^ 2)| = s * |3 - s ^ 2| by
              rw [abs_mul, abs_of_nonneg hs_nn]]
          have hr_val_ge : (2 / 17 : ℝ) ≤ r ^ 3 / (r ^ 4 + 1) := by
            rw [div_le_div_iff₀ (by norm_num) hpos_den]
            have hfac : 0 ≤ (2 * r - 1) * (r ^ 2 * (8 - r) + 4 * r + 2) := by
              refine mul_nonneg (by linarith) ?_
              have h8 : 0 ≤ r ^ 2 * (8 - r) := mul_nonneg (sq_nonneg r) (by linarith)
              linarith
            linarith
          have h2425_pow : ((24 / 25 : ℝ)) ^ (100 : ℕ) ≤ 2 / 17 := by
            have h5 : (24 / 25 : ℝ) ^ 5 ≤ 82 / 100 := by norm_num
            have h20 : (24 / 25 : ℝ) ^ 20 ≤ 46 / 100 := by
              calc (24 / 25 : ℝ) ^ 20 = ((24 / 25 : ℝ) ^ 5) ^ 4 := by ring
                _ ≤ (82 / 100 : ℝ) ^ 4 := pow_le_pow_left₀ (by norm_num) h5 4
                _ ≤ 46 / 100 := by norm_num
            calc (24 / 25 : ℝ) ^ 100 = ((24 / 25 : ℝ) ^ 20) ^ 5 := by ring
              _ ≤ (46 / 100 : ℝ) ^ 5 := pow_le_pow_left₀ (by norm_num) h20 5
              _ ≤ 2 / 17 := by norm_num
          have hpow_α : (24 / 25 : ℝ) ≤ (2 / 17 : ℝ) ^ (1 / 100 : ℝ) :=
            le_rpow_inv100_of_pow100_le (by norm_num) h2425_pow
          exact hbr_le.trans (hpow_α.trans
            (Real.rpow_le_rpow (by norm_num) hr_val_ge (by norm_num)))
        · have hpow100 : ((r ^ 2 * |3 - r ^ 4|) / (r ^ 4 + 1) ^ 2) ^ (100 : ℕ) ≤
              r ^ 3 / (r ^ 4 + 1) := by
            have hr2_ge : 4 ≤ r ^ 2 := by nlinarith
            have hr4_gt : 3 < r ^ 4 := by nlinarith
            have hstep1 : r ^ 2 * |3 - r ^ 4| / (r ^ 4 + 1) ^ 2 ≤ 1 / r ^ 2 := by
              rw [abs_of_neg (sub_neg.mpr hr4_gt), div_le_div_iff₀ (by positivity) (by positivity)]
              have hr4_nn : 0 ≤ r ^ 4 := pow_nonneg hr_nn 4
              linarith [show 1 * (r ^ 4 + 1) ^ 2 - r ^ 2 * (r ^ 4 - 3) * r ^ 2 =
                5 * r ^ 4 + 1 by ring]
            have hpow_le : (r ^ 2 * |3 - r ^ 4| / (r ^ 4 + 1) ^ 2) ^ (100 : ℕ) ≤
                (1 / r ^ 2) ^ (100 : ℕ) :=
              pow_le_pow_left₀ (by positivity) hstep1 100
            have hr_rhs : 1 / (2 * r) ≤ r ^ 3 / (r ^ 4 + 1) := by
              rw [div_le_div_iff₀ (by positivity) hpos_den]
              linarith [show r ^ 3 * (2 * r) - 1 * (r ^ 4 + 1) = r ^ 4 - 1 by ring]
            have hr_lhs : (1 / r ^ 2) ^ (100 : ℕ) ≤ 1 / (2 * r) := by
              rw [one_div_pow, ← pow_mul, one_div, one_div, inv_le_inv₀ (by positivity)
                (by positivity)]
              have h2r : 2 * r ≤ r ^ 2 := by nlinarith
              have hr1_le : 1 ≤ r ^ 198 := one_le_pow₀ (by linarith)
              calc 2 * r ≤ r ^ 2 := h2r
                _ = r ^ 2 * 1 := (mul_one _).symm
                _ ≤ r ^ 2 * r ^ 198 := by gcongr
                _ = r ^ (2 + 198) := (pow_add r 2 198).symm
            exact hpow_le.trans (hr_lhs.trans hr_rhs)
          exact le_rpow_inv100_of_pow100_le (by positivity) hpow100
  · rw [wmCounterExOp_norm x]
    have hs2 : s ^ 2 = r ^ 4 := by dsimp only [s]; ring
    rw [hs2]
    have hpow100 : (s / (r ^ 4 + 1)) ^ (100 : ℕ) ≤ r ^ 3 / (r ^ 4 + 1) := by
      rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
      have hs100 : s ^ 100 = r ^ 200 := by dsimp only [s]; rw [← pow_mul]
      rw [hs100, show (r ^ 4 + 1) ^ 100 = (r ^ 4 + 1) ^ 99 * (r ^ 4 + 1) from (pow_succ _ 99).symm,
        ← mul_assoc]
      have hden_nn : 0 ≤ r ^ 4 + 1 := by positivity
      rcases le_or_gt r 1 with hr1 | hr1
      · have h1 : 1 ≤ (r ^ 4 + 1) ^ 99 := one_le_pow₀ (by linarith [pow_nonneg hr_nn 4])
        have h2 : r ^ 200 ≤ r ^ 3 := pow_le_pow_of_le_one hr_nn hr1 (by norm_num)
        have h3 : r ^ 200 ≤ r ^ 3 * (r ^ 4 + 1) ^ 99 :=
          h2.trans (le_mul_of_one_le_right (pow_nonneg hr_nn 3) h1)
        exact mul_le_mul_of_nonneg_right h3 hden_nn
      · have h2 : r ^ 200 ≤ r ^ 399 := pow_le_pow_right₀ hr1.le (by norm_num)
        have h3 : (r ^ 4) ^ 99 ≤ (r ^ 4 + 1) ^ 99 :=
          pow_le_pow_left₀ (by positivity) (by linarith) 99
        have h4 : r ^ 399 = r ^ 3 * (r ^ 4) ^ 99 := by
          rw [← pow_mul, ← pow_add]
        have h5 : r ^ 200 ≤ r ^ 3 * (r ^ 4 + 1) ^ 99 := by
          calc r ^ 200 ≤ r ^ 399 := h2
            _ = r ^ 3 * (r ^ 4) ^ 99 := h4
            _ ≤ r ^ 3 * (r ^ 4 + 1) ^ 99 := mul_le_mul_of_nonneg_left h3 (pow_nonneg hr_nn 3)
        exact mul_le_mul_of_nonneg_right h5 hden_nn
    exact le_rpow_inv100_of_pow100_le (by positivity) hpow100

@[simp]
theorem wmCounterExOp_zero : wmCounterExOp 0 = 0 := by
  simp [wmCounterExOp]

/-- `wmCounterExOp` satisfies the `0`-weak Minty condition at `x_* = 0`. -/
theorem wmCounterExOp_weakMinty : IsWeakMinty 0 0 wmCounterExOp := by
  refine ⟨le_rfl, fun x ↦ ?_⟩
  rw [zero_mul, neg_zero, sub_zero, wmCounterExOp_eq_rotJ]
  rw [real_inner_smul_left, rotJ_inner_self, mul_zero]

/-- Adaptive extragradient step-size schedule `stepMono01 wmCounterExOp (1 / 100) 0 1`. -/
noncomputable def wmStep : EuclideanSpace ℝ (Fin 2) → ℝ :=
  stepMono01 wmCounterExOp (1 / 100) 0 1

theorem wmStep_eq : wmStep = stepMono01 wmCounterExOp (1 / 100) 0 1 := rfl

private lemma wm_cStep_ge :
    (5614 / 1000 : ℝ) ≤ 2 * Real.sqrt 2 * propK1 (1 / 100) 1 +
      (2 : ℝ) ^ (3 * (1 - (1 / 100 : ℝ)) / 2) * propK2 (1 / 100) 1 ^ (1 - (1 / 100 : ℝ)) := by
  have hsqrt2_ge : (141421 / 100000 : ℝ) ≤ Real.sqrt 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 141421 / 100000)]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hK1 : propK1 (1 / 100) 1 = (2 : ℝ) ^ (1 / 9900 : ℝ) := by
    rw [propK1_def, one_mul]; congr 1; norm_num
  have hK1_ge : 1 ≤ propK1 (1 / 100) 1 := by
    rw [hK1]; exact Real.one_le_rpow one_le_two (by norm_num)
  have hK2 : propK2 (1 / 100) 1 = (2 : ℝ) ^ (1 / 9900 : ℝ) * (3 : ℝ) ^ (1 / 100 : ℝ) *
      (99 / 100 : ℝ) ^ (1 / 99 : ℝ) := by
    rw [propK2_def, Real.one_rpow, one_mul]
    congr 2 <;> norm_num
  have hK2_pow : propK2 (1 / 100) 1 ^ (1 - (1 / 100 : ℝ)) =
      (2 : ℝ) ^ (1 / 10000 : ℝ) * (3 : ℝ) ^ (99 / 10000 : ℝ) * (99 / 100 : ℝ) ^ (1 / 100 : ℝ) := by
    rw [hK2, show (1 - (1 / 100 : ℝ)) = 99 / 100 by norm_num]
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul two_pos.le, ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num)]
    norm_num
  have hK2_pow_ge : (4999 / 5000 : ℝ) ≤ propK2 (1 / 100) 1 ^ (1 - (1 / 100 : ℝ)) := by
    rw [hK2_pow]
    have h1 : 1 ≤ (2 : ℝ) ^ (1 / 10000 : ℝ) := Real.one_le_rpow one_le_two (by norm_num)
    have h2 : 1 ≤ (3 : ℝ) ^ (99 / 10000 : ℝ) := Real.one_le_rpow (by norm_num) (by norm_num)
    have h3 : 4999 / 5000 ≤ (99 / 100 : ℝ) ^ (1 / 100 : ℝ) := by
      have h' : (4999 / 5000 : ℝ) ^ (100 : ℕ) ≤ 99 / 100 := by
        have hstep : (4999 / 5000 : ℝ) ^ 10 ≤ 1 - 19 / 10000 := by norm_num
        have h100 : ((4999 / 5000 : ℝ) ^ 10) ^ 10 ≤ (1 - 19 / 10000 : ℝ) ^ 10 :=
          pow_le_pow_left₀ (by positivity) hstep 10
        have hnum : (1 - 19 / 10000 : ℝ) ^ 10 ≤ 99 / 100 := by norm_num
        calc (4999 / 5000 : ℝ) ^ 100 = ((4999 / 5000 : ℝ) ^ 10) ^ 10 := by rw [← pow_mul]
          _ ≤ (1 - 19 / 10000 : ℝ) ^ 10 := h100
          _ ≤ 99 / 100 := hnum
      exact le_rpow_inv100_of_pow100_le (by norm_num) h'
    have h12 : 1 ≤ (2 : ℝ) ^ (1 / 10000 : ℝ) * (3 : ℝ) ^ (99 / 10000 : ℝ) := by nlinarith
    have h123 := mul_le_mul h12 h3 (by norm_num) (by positivity)
    linarith
  have h2_3200 : (2 : ℝ) ^ (3 / 200 : ℝ) ≤ 91 / 90 := by
    have h1 : (8 : ℝ) ≤ (91 / 90 : ℝ) ^ (200 : ℕ) := by
      have ha : (1116 / 1000 : ℝ) ≤ (91 / 90 : ℝ) ^ 10 := by norm_num
      have hb : (173 / 100 : ℝ) ≤ (1116 / 1000 : ℝ) ^ 5 := by norm_num
      have hc : (8 : ℝ) ≤ (173 / 100 : ℝ) ^ 4 := by norm_num
      have hba : (173 / 100 : ℝ) ≤ (91 / 90 : ℝ) ^ 50 := by
        calc (173 / 100 : ℝ) ≤ (1116 / 1000 : ℝ) ^ 5 := hb
          _ ≤ ((91 / 90 : ℝ) ^ 10) ^ 5 := pow_le_pow_left₀ (by norm_num) ha 5
          _ = (91 / 90 : ℝ) ^ 50 := by rw [← pow_mul]
      calc (8 : ℝ) ≤ (173 / 100 : ℝ) ^ 4 := hc
        _ ≤ ((91 / 90 : ℝ) ^ 50) ^ 4 := pow_le_pow_left₀ (by norm_num) hba 4
        _ = (91 / 90 : ℝ) ^ 200 := by rw [← pow_mul]
    have hr := Real.rpow_le_rpow (by norm_num) h1 (by norm_num : (0 : ℝ) ≤ 1 / 200)
    rw [← Real.rpow_natCast (91 / 90 : ℝ) 200, ← Real.rpow_mul (by norm_num)] at hr
    have h8eq : (8 : ℝ) ^ (1 / 200 : ℝ) = (2 : ℝ) ^ (3 / 200 : ℝ) := by
      rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) by norm_num, ← Real.rpow_mul two_pos.le]
      congr 1; norm_num
    rw [h8eq] at hr
    simpa using hr
  have h2_297200 : (2797 / 1000 : ℝ) ≤ (2 : ℝ) ^ (3 * (1 - (1 / 100 : ℝ)) / 2) := by
    have heq : (2 : ℝ) ^ (3 * (1 - (1 / 100 : ℝ)) / 2) =
        (2 * Real.sqrt 2) / (2 : ℝ) ^ (3 / 200 : ℝ) := by
      rw [two_mul_sqrt_two_eq_rpow, ← Real.rpow_sub two_pos]
      congr 1; norm_num
    rw [heq, le_div_iff₀ (Real.rpow_pos_of_pos two_pos _)]
    have h1 : (2797 / 1000 : ℝ) * (2 : ℝ) ^ (3 / 200 : ℝ) ≤ (2797 / 1000 : ℝ) * (91 / 90) := by
      gcongr
    have h2 : (2797 / 1000 : ℝ) * (91 / 90) ≤ 2 * (141421 / 100000 : ℝ) := by norm_num
    linarith
  have h1 : 2 * (141421 / 100000 : ℝ) * 1 ≤ 2 * Real.sqrt 2 * propK1 (1 / 100) 1 := by gcongr
  have h2 : (2797 / 1000 : ℝ) * (4999 / 5000) ≤
      (2 : ℝ) ^ (3 * (1 - (1 / 100 : ℝ)) / 2) * propK2 (1 / 100) 1 ^ (1 - (1 / 100 : ℝ)) :=
    mul_le_mul h2_297200 hK2_pow_ge (by norm_num) (by positivity)
  linarith

/-- Step-size upper bound and single-step squared-norm drop upper bound when
`8 / 17 ≤ ‖wmCounterExOp y‖`. -/
theorem wm_step_drop (y : EuclideanSpace ℝ (Fin 2))
    (hFy_ge : (8 / 17 : ℝ) ≤ ‖wmCounterExOp y‖) :
    wmStep y ≤ 180 / 1000 ∧
      ‖y‖ ^ 2 - ‖extragradientStep wmCounterExOp (wmStep y) (wmStep y / 2) y‖ ^ 2 ≤
        (3 / 4 : ℝ) * (180 / 1000 : ℝ) ^ 2 *
          ‖wmCounterExOp (extragradientMid wmCounterExOp (wmStep y) y)‖ ^ 2 := by
  set c_step : ℝ := 2 * Real.sqrt 2 * propK1 (1 / 100) 1 +
    (2 : ℝ) ^ (3 * (1 - (1 / 100 : ℝ)) / 2) * propK2 (1 / 100) 1 ^ (1 - (1 / 100 : ℝ))
  have hc_step_ge : (5614 / 1000 : ℝ) ≤ c_step := wm_cStep_ge
  have hFy_pow_ge : (100 / 101 : ℝ) ≤ ‖wmCounterExOp y‖ ^ (1 / 100 : ℝ) := by
    have hpow100 : (100 / 101 : ℝ) ^ (100 : ℕ) ≤ 8 / 17 := by
      have h10 : (100 / 101 : ℝ) ^ 10 ≤ 9053 / 10000 := by norm_num
      have h100 : ((100 / 101 : ℝ) ^ 10) ^ 10 ≤ (9053 / 10000 : ℝ) ^ 10 :=
        pow_le_pow_left₀ (by positivity) h10 10
      have hnum : (9053 / 10000 : ℝ) ^ 10 ≤ 8 / 17 := by norm_num
      calc (100 / 101 : ℝ) ^ 100 = ((100 / 101 : ℝ) ^ 10) ^ 10 := by rw [← pow_mul]
        _ ≤ (9053 / 10000 : ℝ) ^ 10 := h100
        _ ≤ 8 / 17 := hnum
    have h1 := le_rpow_inv100_of_pow100_le (by norm_num) hpow100
    exact h1.trans (Real.rpow_le_rpow (by norm_num) hFy_ge (by norm_num))
  have hK0 : propK0 (1 / 100) 0 = 0 := by simp [propK0_def]
  have hden_eq : 2 * Real.sqrt 2 * propK0 (1 / 100) 0 +
        (2 * Real.sqrt 2 * propK1 (1 / 100) 1 +
          2 ^ (3 * (1 - (1 / 100 : ℝ)) / 2) * propK2 (1 / 100) 1 ^ (1 - (1 / 100 : ℝ))) *
          ‖wmCounterExOp y‖ ^ (1 / 100 : ℝ) =
      c_step * ‖wmCounterExOp y‖ ^ (1 / 100 : ℝ) := by
    rw [hK0, mul_zero, zero_add]
  have hden_ge : (5614 / 1000 : ℝ) * (100 / 101) ≤ c_step * ‖wmCounterExOp y‖ ^ (1 / 100 : ℝ) :=
    mul_le_mul hc_step_ge hFy_pow_ge (by norm_num) (by positivity)
  have hγ_le : wmStep y ≤ 180 / 1000 := by
    dsimp only [wmStep]
    rw [stepMono01_apply, hden_eq, div_le_iff₀ (by linarith)]
    linarith
  have hγ_nn : 0 ≤ wmStep y := by
    dsimp only [wmStep]; rw [stepMono01_apply, hden_eq]
    exact div_nonneg zero_le_one (by linarith)
  refine ⟨hγ_le, ?_⟩
  set s := ‖y‖ ^ 2
  set yHat := extragradientMid wmCounterExOp (wmStep y) y
  set u := ‖yHat‖ ^ 2
  set a := wmStep y * (s / (s ^ 2 + 1))
  set b := (wmStep y / 2) * (u / (u ^ 2 + 1))
  have hF_y_eq : wmCounterExOp y = (s / (s ^ 2 + 1)) • rotJ y := by
    rw [wmCounterExOp_eq_rotJ, real_inner_self_eq_norm_sq]
  have hyHat_eq : yHat = y - a • rotJ y := by
    dsimp only [yHat, extragradientMid_apply, a]
    rw [hF_y_eq, smul_smul]
  have hu_eq : u = s * (1 + a ^ 2) := by
    dsimp only [u]
    rw [hyHat_eq, norm_sub_sq_real, norm_smul, real_inner_smul_right,
      real_inner_comm (rotJ y) y, rotJ_inner_self, mul_zero, mul_zero, sub_zero, mul_pow,
      Real.norm_eq_abs, sq_abs, rotJ_norm_sq]
    dsimp only [s]; ring
  have hF_yHat_eq : wmCounterExOp yHat = (u / (u ^ 2 + 1)) • (rotJ y + a • y) := by
    rw [wmCounterExOp_eq_rotJ, real_inner_self_eq_norm_sq]
    have hJr : rotJ yHat = rotJ y + a • y := by
      rw [hyHat_eq, map_sub, map_smul, rotJ_rotJ, smul_neg, sub_neg_eq_add]
    rw [hJr]
  have hyNext_eq :
      extragradientStep wmCounterExOp (wmStep y) (wmStep y / 2) y =
        (1 - a * b) • y - b • rotJ y := by
    dsimp only [extragradientStep_apply]
    change y - (wmStep y / 2) • wmCounterExOp yHat = _
    rw [hF_yHat_eq, smul_smul]
    dsimp only [b]
    module
  have hyNext_sq :
      ‖extragradientStep wmCounterExOp (wmStep y) (wmStep y / 2) y‖ ^ 2 =
        ((1 - a * b) ^ 2 + b ^ 2) * s := by
    rw [hyNext_eq, norm_sub_sq_real, norm_smul, norm_smul, real_inner_smul_left,
      real_inner_smul_right, real_inner_comm (rotJ y) y, rotJ_inner_self, mul_zero, mul_zero,
      mul_zero, sub_zero, mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
      rotJ_norm_sq]
    dsimp only [s]; ring
  have hFyHat_sq : ‖wmCounterExOp yHat‖ ^ 2 = u ^ 3 / (u ^ 2 + 1) ^ 2 := by
    rw [wmCounterExOp_norm yHat]
    have hu2 : ‖yHat‖ ^ 4 = u ^ 2 := by dsimp only [u]; ring
    have hu3 : (‖yHat‖ ^ 3) ^ 2 = u ^ 3 := by dsimp only [u]; ring
    rw [div_pow, hu2, hu3]
  have hs_diff : s - ‖extragradientStep wmCounterExOp (wmStep y) (wmStep y / 2) y‖ ^ 2 =
      wmStep y ^ 2 * ((s ^ 2 / (s ^ 2 + 1)) * (u / (u ^ 2 + 1)) -
        (1 / 4 : ℝ) * (u ^ 3 / (u ^ 2 + 1) ^ 2)) := by
    rw [hyNext_sq]
    have h1 : s - ((1 - a * b) ^ 2 + b ^ 2) * s = 2 * a * b * s - b ^ 2 * (s * (1 + a ^ 2)) := by
      ring
    rw [h1, ← hu_eq]
    dsimp only [a, b]
    have hs_ne : s ^ 2 + 1 ≠ 0 := by positivity
    have hu_ne : u ^ 2 + 1 ≠ 0 := by positivity
    field_simp [hs_ne, hu_ne]
    ring
  have hs_le_u : s ≤ u := by
    rw [hu_eq]
    exact le_mul_of_one_le_right (sq_nonneg _) (by linarith [sq_nonneg a])
  have hmono_frac : s ^ 2 / (s ^ 2 + 1) ≤ u ^ 2 / (u ^ 2 + 1) := by
    have hs2_le : s ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hs_le_u 2
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have hprod_eq : (u ^ 2 / (u ^ 2 + 1)) * (u / (u ^ 2 + 1)) = u ^ 3 / (u ^ 2 + 1) ^ 2 := by
    have hu_ne : u ^ 2 + 1 ≠ 0 := by positivity
    field_simp [hu_ne]
  have hbr_le : (s ^ 2 / (s ^ 2 + 1)) * (u / (u ^ 2 + 1)) -
        (1 / 4 : ℝ) * (u ^ 3 / (u ^ 2 + 1) ^ 2) ≤
      (3 / 4 : ℝ) * (u ^ 3 / (u ^ 2 + 1) ^ 2) := by
    have hu_nn : 0 ≤ u / (u ^ 2 + 1) := by positivity
    have hmul := mul_le_mul_of_nonneg_right hmono_frac hu_nn
    rw [hprod_eq] at hmul
    linarith
  have hγ2_le : wmStep y ^ 2 ≤ (180 / 1000 : ℝ) ^ 2 := pow_le_pow_left₀ hγ_nn hγ_le 2
  have hdrop1 : s - ‖extragradientStep wmCounterExOp (wmStep y) (wmStep y / 2) y‖ ^ 2 ≤
      wmStep y ^ 2 * ((3 / 4 : ℝ) * ‖wmCounterExOp yHat‖ ^ 2) := by
    rw [hs_diff, hFyHat_sq]
    exact mul_le_mul_of_nonneg_left hbr_le (sq_nonneg _)
  have hdrop2 : wmStep y ^ 2 * ((3 / 4 : ℝ) * ‖wmCounterExOp yHat‖ ^ 2) ≤
      (180 / 1000 : ℝ) ^ 2 * ((3 / 4 : ℝ) * ‖wmCounterExOp yHat‖ ^ 2) :=
    mul_le_mul_of_nonneg_right hγ2_le (by positivity)
  linarith [hdrop1, hdrop2]

/-- Lower bound `8 / 17 ≤ ‖wmCounterExOp y‖` on the annular band `95 / 100 ≤ ‖y‖² ≤ 4`. -/
theorem wm_ge_interval (y : EuclideanSpace ℝ (Fin 2))
    (hs_lo : 95 / 100 ≤ ‖y‖ ^ 2) (hs_hi : ‖y‖ ^ 2 ≤ 4) : (8 / 17 : ℝ) ≤ ‖wmCounterExOp y‖ := by
  rw [wmCounterExOp_norm y]
  set s := ‖y‖ ^ 2
  have hsq : (8 / 17 : ℝ) ^ 2 ≤ (‖y‖ ^ 3 / (‖y‖ ^ 4 + 1)) ^ 2 := by
    have hs4 : ‖y‖ ^ 4 = s ^ 2 := by dsimp only [s]; ring
    have hs6 : (‖y‖ ^ 3) ^ 2 = s ^ 3 := by dsimp only [s]; ring
    rw [div_pow, div_pow, hs4, hs6, div_le_div_iff₀ (by norm_num) (by positivity)]
    have hfac : 0 ≤ (4 - s) * (64 * s ^ 3 - 33 * s ^ 2 - 4 * s - 16) := by
      refine mul_nonneg (by linarith) ?_
      have h1 : 95 / 100 ≤ s := hs_lo
      nlinarith [sq_nonneg (s - 95 / 100)]
    linarith
  exact (sq_le_sq₀ (by norm_num) (by positivity)).mp hsq

/-- Midpoint radius band `‖y‖² ≤ ‖ŷ‖² ≤ 402 / 100` when `8 / 17 ≤ ‖wmCounterExOp y‖` and
`‖y‖² ≤ 4`. -/
theorem wm_mid_bound (y : EuclideanSpace ℝ (Fin 2))
    (hFy_ge : (8 / 17 : ℝ) ≤ ‖wmCounterExOp y‖) (hy_hi : ‖y‖ ^ 2 ≤ 4) :
    ‖y‖ ^ 2 ≤ ‖extragradientMid wmCounterExOp (wmStep y) y‖ ^ 2 ∧
      ‖extragradientMid wmCounterExOp (wmStep y) y‖ ^ 2 ≤ 402 / 100 := by
  have hγ_le := (wm_step_drop y hFy_ge).1
  set s := ‖y‖ ^ 2
  set a := wmStep y * (s / (s ^ 2 + 1))
  have hu_eq : ‖extragradientMid wmCounterExOp (wmStep y) y‖ ^ 2 =
      s + wmStep y ^ 2 * (s ^ 3 / (s ^ 2 + 1) ^ 2) := by
    have hF_y_eq : wmCounterExOp y = (s / (s ^ 2 + 1)) • rotJ y := by
      rw [wmCounterExOp_eq_rotJ, real_inner_self_eq_norm_sq]
    have hmid : extragradientMid wmCounterExOp (wmStep y) y = y - a • rotJ y := by
      dsimp only [extragradientMid_apply, a]; rw [hF_y_eq, smul_smul]
    rw [hmid, norm_sub_sq_real, norm_smul, real_inner_smul_right,
      real_inner_comm (rotJ y) y, rotJ_inner_self, mul_zero, mul_zero, sub_zero, mul_pow,
      Real.norm_eq_abs, sq_abs, rotJ_norm_sq]
    have hs_ne : s ^ 2 + 1 ≠ 0 := by positivity
    dsimp only [a]
    change s + (wmStep y * (s / (s ^ 2 + 1))) ^ 2 * s =
      s + wmStep y ^ 2 * (s ^ 3 / (s ^ 2 + 1) ^ 2)
    field_simp [hs_ne]
  have hFy_sq : s ^ 3 / (s ^ 2 + 1) ^ 2 = ‖wmCounterExOp y‖ ^ 2 := by
    rw [wmCounterExOp_norm y, div_pow]
    have hs4 : ‖y‖ ^ 4 = s ^ 2 := by dsimp only [s]; ring
    have hs6 : (‖y‖ ^ 3) ^ 2 = s ^ 3 := by dsimp only [s]; ring
    rw [hs4, hs6]
  rw [hu_eq, hFy_sq]
  have hadd_nn : 0 ≤ wmStep y ^ 2 * ‖wmCounterExOp y‖ ^ 2 := by positivity
  have hγ_nn : 0 ≤ wmStep y := by
    have hK1 : 0 ≤ propK1 (1 / 100) 1 := propK1_nonneg zero_le_one
    have hK2 : 0 ≤ propK2 (1 / 100) 1 := propK2_nonneg (by norm_num) zero_le_one
    dsimp only [wmStep]
    rw [stepMono01_apply, propK0_def, zero_mul, mul_zero, zero_add]
    exact div_nonneg zero_le_one (by positivity)
  have hγ2_le : wmStep y ^ 2 ≤ (180 / 1000 : ℝ) ^ 2 := pow_le_pow_left₀ hγ_nn hγ_le 2
  have hF_le := wmCounterExOp_norm_sq_le y
  have hadd_le : wmStep y ^ 2 * ‖wmCounterExOp y‖ ^ 2 ≤ (180 / 1000 : ℝ) ^ 2 * (1 / 3) :=
    mul_le_mul hγ2_le hF_le (sq_nonneg _) (by positivity)
  exact ⟨by linarith, by linarith⟩

/-- Every weak Minty update step is non-expansive in Euclidean norm. -/
theorem wm_dec_all (y : EuclideanSpace ℝ (Fin 2)) :
    ‖extragradientStep wmCounterExOp (wmStep y) (wmStep y / 2) y‖ ^ 2 ≤ ‖y‖ ^ 2 := by
  have hγ_nn : 0 ≤ wmStep y := by
    have hK1 : 0 ≤ propK1 (1 / 100) 1 := propK1_nonneg zero_le_one
    have hK2 : 0 ≤ propK2 (1 / 100) 1 := propK2_nonneg (by norm_num) zero_le_one
    dsimp only [wmStep]
    rw [stepMono01_apply, propK0_def, zero_mul, mul_zero, zero_add]
    exact div_nonneg zero_le_one (by positivity)
  have hwm1 := extragradient_weakMinty_oneStep wmCounterExOp_weakMinty y (wmStep y) hγ_nn
  have hstep_sq := stepMono01_sq_norm_sub_le wmCounterExOp_isAlphaSymL0L1 (by norm_num) y
  rw [← wmStep_eq] at hstep_sq
  simp only [sub_zero, mul_zero] at hwm1
  have ha : 0 ≤ (wmStep y / 4) * wmStep y *
      ‖wmCounterExOp (extragradientMid wmCounterExOp (wmStep y) y)‖ ^ 2 := by positivity
  have hb : 0 ≤ (wmStep y ^ 2 / 2) *
      (‖wmCounterExOp y‖ ^ 2 -
        ‖wmCounterExOp y - wmCounterExOp (extragradientMid wmCounterExOp (wmStep y) y)‖ ^ 2) := by
    have hsq_nn : 0 ≤ wmStep y ^ 2 * ‖wmCounterExOp y‖ ^ 2 := by positivity
    nlinarith
  change ‖extragradientStep wmCounterExOp (wmStep y) (wmStep y / 2) y‖ ^ 2 ≤
    ‖y‖ ^ 2 - (wmStep y / 4) * wmStep y *
        ‖wmCounterExOp (extragradientMid wmCounterExOp (wmStep y) y)‖ ^ 2 -
      (wmStep y ^ 2 / 2) * (‖wmCounterExOp y‖ ^ 2 -
        ‖wmCounterExOp y - wmCounterExOp (extragradientMid wmCounterExOp (wmStep y) y)‖ ^ 2) at hwm1
  linarith

end WeakMinty01Operator

end Papers.arxiv_2510_22421
