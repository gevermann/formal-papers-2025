module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yixiao Wang, Zishan Shao, Ting Jiang,
   Aditya Devarakonda, "Enhanced Cyclic Coordinate Descent Methods for Elastic Net Penalized
   Linear Models", arXiv:2510.19999 (v1), https://arxiv.org/abs/2510.19999. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2510_19999.ElasticNetCD

import Mathlib.Tactic

/-!
# Block Coordinate Descent Surrogate, Matrix Subgradient Form, and Instability Witness

This module formalizes the simultaneous Block Coordinate Descent (BCD) block surrogate, the BCD
update rule, global variational optimality of the simultaneous BCD step, a concrete `2 × 2`
period-2 oscillation and non-convergence witness for BCD, and the matrix subgradient formulation
from Section 4.1 and Appendix A.1 (Equations (15)-(21)) of Wang, Shao, Jiang, and Devarakonda
(`arXiv:2510.19999v1`), under standard Lean axioms.

## Main declarations

- **BCD Surrogate and Simultaneous Update**: `bcdBlockSurrogate`, `bcdBlockUpdate`,
  `bcdBlockSurrogate_eq_sum_quadL1`, `bcdBlockSurrogate_min_iff_eq_bcdBlockUpdate`,
  `bcdBlockSurrogate_one_eq_cdCoordSurrogate`.
- **BCD Period-2 Oscillation and Non-Convergence Witness**: `bcdInstabX`, `bcdInstabY`,
  `bcdInstability_step_zero`, `bcdInstability_step_one`, `bcdInstability_iterate`,
  `bcdInstability_obj_values`, `bcdInstability_deviance`, `bcdInstability_sequential_cd`,
  `bcd_instability_witness`.
- **BCD Matrix Subgradient Form, Counterexamples, and Repair**: `bcdBlockGrad`, `bcdBlockHess`,
  `IsBlockL1Subgrad`, `bcd_matrix_subgrad_iff_eq_bcdBlockUpdate`,
  `bcd_matrix_inv_eq_bcdBlockUpdate`, `bcdErratumX`, `bcdErratumY`,
  `bcd_matrix_eq_singular_counterexample`, `bcd_matrix_eq_wrong_sign_counterexample`.

## Source correspondence

Anchored to `arXiv:2510.19999v1`:
- Section 4.1 (`text/methodology.tex`) and Appendix A.1, Equations (15)-(17) and (21)
  (`\label{prf:BCD}`, `text/appendix_theory.tex`): `bcdBlockSurrogate`, `bcdBlockUpdate`,
  `bcdBlockSurrogate_min_iff_eq_bcdBlockUpdate`, `bcdBlockSurrogate_one_eq_cdCoordSurrogate`,
  and the `2 × 2` BCD instability witness (`bcd_instability_witness`).
- Appendix A.1, Equations (18)-(20) (`text/appendix_theory.tex`, lines 109-126):
  `bcdBlockGrad`, `bcdBlockHess`, `IsBlockL1Subgrad`, `bcd_matrix_subgrad_iff_eq_bcdBlockUpdate`,
  `bcd_matrix_inv_eq_bcdBlockUpdate`, and the counterexamples
  `bcd_matrix_eq_singular_counterexample` and `bcd_matrix_eq_wrong_sign_counterexample`.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2510_19999

/-! ### Block Coordinate Descent (BCD) Surrogate and Simultaneous Update -/

section BlockCoordinateDescent

/-- Block second-order Taylor surrogate objective around `β` over block `idx : Fin s → Fin p`
with diagonal Hessian approximation `coordHess M X β₀ β (idx m)`. -/
noncomputable def bcdBlockSurrogate {n p s : ℕ} (M : CanonicalGLM)
    (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (lam α β₀ : ℝ)
    (β : Fin p → ℝ) (idx : Fin s → Fin p) (u : Fin s → ℝ) : ℝ :=
  -(1 / (n : ℝ)) * (glmLogLik M X y β₀ β +
    ∑ m : Fin s, coordGrad M X y β₀ β (idx m) * (u m - β (idx m)) +
    (1 / 2) * ∑ m : Fin s, coordHess M X β₀ β (idx m) * (u m - β (idx m)) ^ 2) +
    lam * ((1 - α) / 2 * (∑ m : Fin s, (u m) ^ 2) + α * (∑ m : Fin s, |u m|))

/-- Definitional unfolding of `bcdBlockSurrogate`. -/
theorem bcdBlockSurrogate_def {n p s : ℕ} (M : CanonicalGLM)
    (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (lam α β₀ : ℝ)
    (β : Fin p → ℝ) (idx : Fin s → Fin p) (u : Fin s → ℝ) :
    bcdBlockSurrogate M X y lam α β₀ β idx u =
      -(1 / (n : ℝ)) * (glmLogLik M X y β₀ β +
        ∑ m : Fin s, coordGrad M X y β₀ β (idx m) * (u m - β (idx m)) +
        (1 / 2) * ∑ m : Fin s, coordHess M X β₀ β (idx m) * (u m - β (idx m)) ^ 2) +
        lam * ((1 - α) / 2 * (∑ m : Fin s, (u m) ^ 2) + α * (∑ m : Fin s, |u m|)) := rfl

/-- Simultaneous Block Coordinate Descent (BCD) update for block index `m : Fin s`. -/
noncomputable def bcdBlockUpdate {n p s : ℕ} (M : CanonicalGLM)
    (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (lam α β₀ : ℝ)
    (β : Fin p → ℝ) (idx : Fin s → Fin p) (m : Fin s) : ℝ :=
  cdCoordUpdate M X y lam α β₀ β (idx m)

/-- Definitional unfolding of `bcdBlockUpdate`. -/
theorem bcdBlockUpdate_def {n p s : ℕ} (M : CanonicalGLM) (X : Matrix (Fin n) (Fin p) ℝ)
    (y : Fin n → ℝ) (lam α β₀ : ℝ) (β : Fin p → ℝ) (idx : Fin s → Fin p) (m : Fin s) :
    bcdBlockUpdate M X y lam α β₀ β idx m = cdCoordUpdate M X y lam α β₀ β (idx m) := rfl

/-- Coordinate evaluation of `bcdBlockUpdate`. -/
@[simp]
theorem bcdBlockUpdate_apply {n p s : ℕ} (M : CanonicalGLM) (X : Matrix (Fin n) (Fin p) ℝ)
    (y : Fin n → ℝ) (lam α β₀ : ℝ) (β : Fin p → ℝ) (idx : Fin s → Fin p) (m : Fin s) :
    bcdBlockUpdate M X y lam α β₀ β idx m = cdCoordUpdate M X y lam α β₀ β (idx m) := rfl

/-- Separable quadratic-plus-`ℓ₁` normal-form expansion of `bcdBlockSurrogate`. -/
theorem bcdBlockSurrogate_eq_sum_quadL1 {n p s : ℕ} (M : CanonicalGLM)
    (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (lam α β₀ : ℝ)
    (β : Fin p → ℝ) (idx : Fin s → Fin p) (u : Fin s → ℝ) :
    bcdBlockSurrogate M X y lam α β₀ β idx u =
      (∑ m : Fin s,
        ((1 / 2) * (-(1 / (n : ℝ)) * coordHess M X β₀ β (idx m) + lam * (1 - α)) * (u m) ^ 2 -
          ((1 / (n : ℝ)) * coordGrad M X y β₀ β (idx m) -
            (1 / (n : ℝ)) * coordHess M X β₀ β (idx m) * β (idx m)) * u m +
          (lam * α) * |u m|)) +
        (-(1 / (n : ℝ)) * (glmLogLik M X y β₀ β -
          ∑ m : Fin s, coordGrad M X y β₀ β (idx m) * β (idx m) +
          (1 / 2) * ∑ m : Fin s, coordHess M X β₀ β (idx m) * (β (idx m)) ^ 2)) := by
  rw [bcdBlockSurrogate_def]
  simp only [mul_add, ← mul_assoc, Finset.mul_sum, sub_eq_add_neg, add_assoc,
    ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  rw [← add_assoc, add_comm _ (-(1 / (n : ℝ)) * glmLogLik M X y β₀ β), add_assoc,
    ← Finset.sum_add_distrib]
  exact congrArg _ (Finset.sum_congr rfl fun m _ ↦ by ring)

/-- Global optimality of the simultaneous BCD block update: when every block coordinate has
strictly positive curvature denominator and `0 ≤ lam * α`, `u` globally minimizes
`bcdBlockSurrogate M X y lam α β₀ β idx` over `Fin s → ℝ` if and only if
`u = bcdBlockUpdate M X y lam α β₀ β idx`. -/
theorem bcdBlockSurrogate_min_iff_eq_bcdBlockUpdate {n p s : ℕ} (M : CanonicalGLM)
    (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (lam α β₀ : ℝ) (β : Fin p → ℝ)
    (idx : Fin s → Fin p) (u : Fin s → ℝ)
    (hden : ∀ m : Fin s, 0 < -(1 / (n : ℝ)) * coordHess M X β₀ β (idx m) + lam * (1 - α))
    (hγ : 0 ≤ lam * α) :
    (∀ u' : Fin s → ℝ,
      bcdBlockSurrogate M X y lam α β₀ β idx u ≤
        bcdBlockSurrogate M X y lam α β₀ β idx u') ↔
      u = bcdBlockUpdate M X y lam α β₀ β idx := by
  let a : Fin s → ℝ := fun m ↦ -(1 / (n : ℝ)) * coordHess M X β₀ β (idx m) + lam * (1 - α)
  let b : Fin s → ℝ := fun m ↦
    (1 / (n : ℝ)) * coordGrad M X y β₀ β (idx m) -
      (1 / (n : ℝ)) * coordHess M X β₀ β (idx m) * β (idx m)
  let q : Fin s → ℝ → ℝ := fun m t ↦ (1 / 2) * a m * t ^ 2 - b m * t + (lam * α) * |t|
  have hbcd_eq : ∀ m : Fin s, bcdBlockUpdate M X y lam α β₀ β idx m =
      Real.softThreshold (lam * α) (b m) / a m := fun m ↦ by
    rw [bcdBlockUpdate_def, cdCoordUpdate_def]
  have hgap : ∀ (m : Fin s) (t : ℝ),
      q m (bcdBlockUpdate M X y lam α β₀ β idx m) +
        (1 / 2) * a m * (t - bcdBlockUpdate M X y lam α β₀ β idx m) ^ 2 ≤ q m t := fun m t ↦ by
    rw [hbcd_eq m]
    exact quadL1_gap (hden m) hγ (b m) t
  constructor
  · intro hmin
    have hle := hmin (bcdBlockUpdate M X y lam α β₀ β idx)
    rw [bcdBlockSurrogate_eq_sum_quadL1, bcdBlockSurrogate_eq_sum_quadL1, add_le_add_iff_right]
      at hle
    have hsum_gap :
        (∑ m : Fin s, q m (bcdBlockUpdate M X y lam α β₀ β idx m)) +
          ∑ m : Fin s, (1 / 2) * a m * (u m - bcdBlockUpdate M X y lam α β₀ β idx m) ^ 2 ≤
          ∑ m : Fin s, q m (u m) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun m _ ↦ hgap m (u m)
    have hsum_le_zero :
        ∑ m : Fin s, (1 / 2) * a m * (u m - bcdBlockUpdate M X y lam α β₀ β idx m) ^ 2 ≤ 0 := by
      change (∑ m : Fin s, q m (u m)) ≤
        ∑ m : Fin s, q m (bcdBlockUpdate M X y lam α β₀ β idx m) at hle
      linarith
    have hsum_nonneg :
        0 ≤ ∑ m : Fin s, (1 / 2) * a m * (u m - bcdBlockUpdate M X y lam α β₀ β idx m) ^ 2 :=
      Finset.sum_nonneg fun m _ ↦ by
        have ham : 0 < a m := hden m
        positivity
    have hterm_zero :=
      (Finset.sum_eq_zero_iff_of_nonneg fun m _ ↦ by
        have ham : 0 < a m := hden m
        positivity).mp (le_antisymm hsum_le_zero hsum_nonneg)
    ext m
    have hm := hterm_zero m (Finset.mem_univ m)
    have hpos_coeff : (1 / 2) * a m ≠ 0 := by
      have ham : 0 < a m := hden m
      linarith
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hm).resolve_left hpos_coeff))
  · rintro rfl u'
    rw [bcdBlockSurrogate_eq_sum_quadL1, bcdBlockSurrogate_eq_sum_quadL1, add_le_add_iff_right]
    refine Finset.sum_le_sum fun m _ ↦ ?_
    have h1 := hgap m (u' m)
    have ham : 0 < a m := hden m
    have hsq : 0 ≤ (1 / 2) * a m * (u' m - bcdBlockUpdate M X y lam α β₀ β idx m) ^ 2 := by
      positivity
    change q m (bcdBlockUpdate M X y lam α β₀ β idx m) ≤ q m (u' m)
    linarith

/-- For block size `s = 1`, `bcdBlockSurrogate` coincides with `cdCoordSurrogate` at `idx 0`. -/
theorem bcdBlockSurrogate_one_eq_cdCoordSurrogate {n p : ℕ} (M : CanonicalGLM)
    (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (lam α β₀ : ℝ)
    (β : Fin p → ℝ) (idx : Fin 1 → Fin p) (u : Fin 1 → ℝ) :
    bcdBlockSurrogate M X y lam α β₀ β idx u =
      cdCoordSurrogate M X y lam α β₀ β (idx 0) (u 0) := by
  rw [bcdBlockSurrogate_def, cdCoordSurrogate_def, Fin.sum_univ_one, Fin.sum_univ_one,
    Fin.sum_univ_one, Fin.sum_univ_one]
  ring

/-- Concrete `2 × 2` design matrix `X = [[1, 1], [1, 1]]` with standardized column norms
(`‖X_{·,j}‖₂² = 2`) demonstrating simultaneous BCD oscillation. -/
def bcdInstabX : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![1, 1]]

/-- Definitional unfolding of `bcdInstabX`. -/
theorem bcdInstabX_def : bcdInstabX = Matrix.of ![![1, 1], ![1, 1]] := rfl

/-- Concrete response vector `y = (1, 1)` for the `2 × 2` BCD instability witness. -/
def bcdInstabY : Fin 2 → ℝ := ![1, 1]

/-- Definitional unfolding of `bcdInstabY`. -/
theorem bcdInstabY_def : bcdInstabY = ![1, 1] := rfl

/-- Every entry of `bcdInstabX` equals `1`. -/
@[simp]
theorem bcdInstabX_apply (i j : Fin 2) : bcdInstabX i j = 1 := by
  rw [bcdInstabX_def]; fin_cases i <;> fin_cases j <;> rfl

/-- Every entry of `bcdInstabY` equals `1`. -/
@[simp]
theorem bcdInstabY_apply (i : Fin 2) : bcdInstabY i = 1 := by
  rw [bcdInstabY_def]; fin_cases i <;> rfl

/-- Both columns of `bcdInstabX` have squared `ℓ₂`-norm equal to `n = 2`. -/
theorem bcdInstabX_col_sq_norm (j : Fin 2) : ∑ i : Fin 2, (bcdInstabX i j) ^ 2 = (2 : ℝ) := by
  rw [Fin.sum_univ_two, bcdInstabX_apply, bcdInstabX_apply]; norm_num

private lemma bcdInstab_coordGrad (β : Fin 2 → ℝ) (j : Fin 2) :
    coordGrad (gaussianGLM 1) bcdInstabX bcdInstabY 0 β j = 2 * (1 - (β 0 + β 1)) := by
  rw [coordGrad_def, Fin.sum_univ_two]
  simp only [gaussianGLM_meanFn, gaussianGLM_dispersion, linearPredictor_apply,
    Matrix.mulVec_apply_eq_sum, Fin.sum_univ_two, bcdInstabX_apply, bcdInstabY_apply]
  ring

private lemma bcdInstab_coordHess (β : Fin 2 → ℝ) (j : Fin 2) :
    coordHess (gaussianGLM 1) bcdInstabX 0 β j = -2 := by
  rw [coordHess_def, Fin.sum_univ_two]
  simp only [gaussianGLM_varFn, gaussianGLM_dispersion, bcdInstabX_apply]
  norm_num

private lemma bcdInstab_cdCoordUpdate_zero (β : Fin 2 → ℝ) :
    cdCoordUpdate (gaussianGLM 1) bcdInstabX bcdInstabY 0 0 0 β 0 = 1 - β 1 := by
  rw [cdCoordUpdate_def, bcdInstab_coordGrad, bcdInstab_coordHess, zero_mul,
    Real.softThreshold_zero_left]
  ring

private lemma bcdInstab_cdCoordUpdate_one (β : Fin 2 → ℝ) :
    cdCoordUpdate (gaussianGLM 1) bcdInstabX bcdInstabY 0 0 0 β 1 = 1 - β 0 := by
  rw [cdCoordUpdate_def, bcdInstab_coordGrad, bcdInstab_coordHess, zero_mul,
    Real.softThreshold_zero_left]
  ring

/-- Starting at `β⁰ = 0`, one simultaneous BCD step (`s = 2`, `idx = id`) maps `0` to `![1, 1]`. -/
theorem bcdInstability_step_zero :
    bcdBlockUpdate (gaussianGLM 1) bcdInstabX bcdInstabY 0 0 0 0 id = ![1, 1] := by
  refine funext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
  · rw [bcdBlockUpdate_apply, id_eq, bcdInstab_cdCoordUpdate_zero]
    change 1 - (0 : ℝ) = 1; norm_num
  · rw [bcdBlockUpdate_apply, id_eq, bcdInstab_cdCoordUpdate_one]
    change 1 - (0 : ℝ) = 1; norm_num

/-- From `![1, 1]`, a second simultaneous BCD step (`s = 2`, `idx = id`) returns to `0`. -/
theorem bcdInstability_step_one :
    bcdBlockUpdate (gaussianGLM 1) bcdInstabX bcdInstabY 0 0 0 ![1, 1] id = 0 := by
  refine funext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
  · rw [bcdBlockUpdate_apply, id_eq, bcdInstab_cdCoordUpdate_zero]
    change 1 - (1 : ℝ) = 0; norm_num
  · rw [bcdBlockUpdate_apply, id_eq, bcdInstab_cdCoordUpdate_one]
    change 1 - (1 : ℝ) = 0; norm_num

/-- Iterating simultaneous BCD from `0` oscillates forever with period 2 between `0` and
`![1, 1]`. -/
theorem bcdInstability_iterate (k : ℕ) :
    Nat.iterate (fun β ↦ bcdBlockUpdate (gaussianGLM 1) bcdInstabX bcdInstabY 0 0 0 β id) k 0 =
      if Even k then 0 else ![1, 1] := by
  induction k with
  | zero => simp only [Nat.iterate, Even.zero, ↓reduceIte]
  | succ k ih =>
    simp only [Function.iterate_succ_apply', ih, Nat.even_add_one, ite_not]
    split_ifs with heven
    · exact bcdInstability_step_zero
    · exact bcdInstability_step_one

private lemma bcdInstab_elasticNetObj_eq (β : Fin 2 → ℝ) :
    elasticNetObj (gaussianGLM 1) bcdInstabX bcdInstabY 0 0 0 β =
      -(1 / 2) + (1 / 2) * (β 0 + β 1 - 1) ^ 2 := by
  rw [elasticNetObj_def, glmLogLik_def, elasticNetPenalty_zero_lam, add_zero, Fin.sum_univ_two]
  simp only [gaussianGLM_cumulant, gaussianGLM_dispersion, linearPredictor_apply,
    Matrix.mulVec_apply_eq_sum, Fin.sum_univ_two, bcdInstabX_apply, bcdInstabY_apply]
  ring

private lemma bcdInstab_glmDeviance_eq (β : Fin 2 → ℝ) :
    glmDeviance (gaussianGLM 1) bcdInstabX bcdInstabY 0 β bcdInstabY =
      2 * (β 0 + β 1 - 1) ^ 2 := by
  rw [glmDeviance_def, glmLogLik_def, glmSatLogLik_def, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [gaussianGLM_cumulant, gaussianGLM_dispersion, linearPredictor_apply,
    Matrix.mulVec_apply_eq_sum, Fin.sum_univ_two, bcdInstabX_apply, bcdInstabY_apply]
  ring

/-- The unpenalized objective `elasticNetObj` equals `0` at both `0` and `![1, 1]` (zero progress),
and attains its global minimum `-(1 / 2)` on `Set.univ` at `![1 / 2, 1 / 2]`. -/
theorem bcdInstability_obj_values :
    elasticNetObj (gaussianGLM 1) bcdInstabX bcdInstabY 0 0 0 0 = 0 ∧
      elasticNetObj (gaussianGLM 1) bcdInstabX bcdInstabY 0 0 0 ![1, 1] = 0 ∧
      elasticNetObj (gaussianGLM 1) bcdInstabX bcdInstabY 0 0 0 ![1 / 2, 1 / 2] = -(1 / 2) ∧
      IsMinOn (elasticNetObj (gaussianGLM 1) bcdInstabX bcdInstabY 0 0 0)
        Set.univ ![1 / 2, 1 / 2] := by
  have h0 : elasticNetObj (gaussianGLM 1) bcdInstabX bcdInstabY 0 0 0 0 = 0 := by
    rw [bcdInstab_elasticNetObj_eq]; change -(1 / 2) + (1 / 2) * ((0 : ℝ) + 0 - 1) ^ 2 = 0
    norm_num
  have h1 : elasticNetObj (gaussianGLM 1) bcdInstabX bcdInstabY 0 0 0 ![1, 1] = 0 := by
    rw [bcdInstab_elasticNetObj_eq]; change -(1 / 2) + (1 / 2) * ((1 : ℝ) + 1 - 1) ^ 2 = 0
    norm_num
  have hhalf :
      elasticNetObj (gaussianGLM 1) bcdInstabX bcdInstabY 0 0 0 ![1 / 2, 1 / 2] = -(1 / 2) := by
    rw [bcdInstab_elasticNetObj_eq]
    change -(1 / 2) + (1 / 2) * ((1 / 2 : ℝ) + 1 / 2 - 1) ^ 2 = -(1 / 2); norm_num
  have hmin :
      IsMinOn (elasticNetObj (gaussianGLM 1) bcdInstabX bcdInstabY 0 0 0)
        Set.univ ![1 / 2, 1 / 2] := by
    rw [isMinOn_univ_iff]; intro β; rw [hhalf, bcdInstab_elasticNetObj_eq]
    have hsq : 0 ≤ (1 / 2) * (β 0 + β 1 - 1) ^ 2 := by positivity
    linarith
  exact ⟨h0, h1, hhalf, hmin⟩

/-- Normalized squared-error loss `(1 / (2 * n)) * glmDeviance` remains `1 / 2` along the
simultaneous BCD oscillation `0 ↔ ![1, 1]`, whereas `![1 / 2, 1 / 2]` has deviance `0`. -/
theorem bcdInstability_deviance :
    (1 / 4) * glmDeviance (gaussianGLM 1) bcdInstabX bcdInstabY 0 0 bcdInstabY = 1 / 2 ∧
      (1 / 4) * glmDeviance (gaussianGLM 1) bcdInstabX bcdInstabY 0 ![1, 1] bcdInstabY = 1 / 2 ∧
      glmDeviance (gaussianGLM 1) bcdInstabX bcdInstabY 0 ![1 / 2, 1 / 2] bcdInstabY = 0 := by
  rw [bcdInstab_glmDeviance_eq, bcdInstab_glmDeviance_eq, bcdInstab_glmDeviance_eq]
  change (1 / 4) * (2 * ((0 : ℝ) + 0 - 1) ^ 2) = 1 / 2 ∧
    (1 / 4) * (2 * ((1 : ℝ) + 1 - 1) ^ 2) = 1 / 2 ∧
    2 * ((1 / 2 : ℝ) + 1 / 2 - 1) ^ 2 = 0
  norm_num

/-- In contrast to simultaneous BCD, one sequential CD pass (`s = 1`, updating coordinate `0` and
then coordinate `1`) starting from `0` reaches `![1, 0]` with `elasticNetObj = -(1 / 2)` and
`glmDeviance = 0`, achieving exact global optimality on `Set.univ`. -/
theorem bcdInstability_sequential_cd :
    let β₁ := Function.update (0 : Fin 2 → ℝ) 0
      (cdCoordUpdate (gaussianGLM 1) bcdInstabX bcdInstabY 0 0 0 0 0)
    let β₂ := Function.update β₁ 1
      (cdCoordUpdate (gaussianGLM 1) bcdInstabX bcdInstabY 0 0 0 β₁ 1)
    β₂ = ![1, 0] ∧
      elasticNetObj (gaussianGLM 1) bcdInstabX bcdInstabY 0 0 0 β₂ = -(1 / 2) ∧
      glmDeviance (gaussianGLM 1) bcdInstabX bcdInstabY 0 β₂ bcdInstabY = 0 ∧
      IsMinOn (elasticNetObj (gaussianGLM 1) bcdInstabX bcdInstabY 0 0 0) Set.univ β₂ := by
  intro β₁ β₂
  have hβ₁ : β₁ = ![1, 0] := by
    refine funext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
    · dsimp only [β₁]; rw [Function.update_self, bcdInstab_cdCoordUpdate_zero]
      change 1 - (0 : ℝ) = 1; norm_num
    · dsimp only [β₁]; rw [Function.update_of_ne one_ne_zero]; rfl
  have hβ₂ : β₂ = ![1, 0] := by
    refine funext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
    · dsimp only [β₂]; rw [hβ₁, Function.update_of_ne zero_ne_one]
    · dsimp only [β₂]; rw [hβ₁, Function.update_self, bcdInstab_cdCoordUpdate_one]
      change 1 - (1 : ℝ) = 0; norm_num
  have hobj : elasticNetObj (gaussianGLM 1) bcdInstabX bcdInstabY 0 0 0 β₂ = -(1 / 2) := by
    rw [hβ₂, bcdInstab_elasticNetObj_eq]
    change -(1 / 2) + (1 / 2) * ((1 : ℝ) + 0 - 1) ^ 2 = -(1 / 2); norm_num
  have hdev : glmDeviance (gaussianGLM 1) bcdInstabX bcdInstabY 0 β₂ bcdInstabY = 0 := by
    rw [hβ₂, bcdInstab_glmDeviance_eq]; change 2 * ((1 : ℝ) + 0 - 1) ^ 2 = 0; norm_num
  have hmin :
      IsMinOn (elasticNetObj (gaussianGLM 1) bcdInstabX bcdInstabY 0 0 0) Set.univ β₂ := by
    rw [isMinOn_univ_iff]; intro β; rw [hobj, bcdInstab_elasticNetObj_eq]
    have hsq : 0 ≤ (1 / 2) * (β 0 + β 1 - 1) ^ 2 := by positivity
    linarith
  exact ⟨hβ₂, hobj, hdev, hmin⟩

/-- Complete BCD instability witness combining period-2 oscillation, zero objective progress,
strict suboptimality relative to `(1 / 2, 1 / 2)`, and global optimality of 1-pass CD. -/
theorem bcd_instability_witness :
    (∀ j : Fin 2, ∑ i : Fin 2, (bcdInstabX i j) ^ 2 = (2 : ℝ)) ∧
      (∀ k : ℕ,
        Nat.iterate (fun β ↦ bcdBlockUpdate (gaussianGLM 1) bcdInstabX bcdInstabY 0 0 0 β id) k 0 =
          if Even k then 0 else ![1, 1]) ∧
      elasticNetObj (gaussianGLM 1) bcdInstabX bcdInstabY 0 0 0 0 = 0 ∧
      elasticNetObj (gaussianGLM 1) bcdInstabX bcdInstabY 0 0 0 ![1, 1] = 0 ∧
      IsMinOn (elasticNetObj (gaussianGLM 1) bcdInstabX bcdInstabY 0 0 0)
        Set.univ ![1 / 2, 1 / 2] ∧
      IsMinOn (elasticNetObj (gaussianGLM 1) bcdInstabX bcdInstabY 0 0 0) Set.univ
        (Function.update
          (Function.update (0 : Fin 2 → ℝ) 0
            (cdCoordUpdate (gaussianGLM 1) bcdInstabX bcdInstabY 0 0 0 0 0)) 1
          (cdCoordUpdate (gaussianGLM 1) bcdInstabX bcdInstabY 0 0 0
            (Function.update (0 : Fin 2 → ℝ) 0
              (cdCoordUpdate (gaussianGLM 1) bcdInstabX bcdInstabY 0 0 0 0 0)) 1)) := by
  obtain ⟨h0, h1, _, hmin⟩ := bcdInstability_obj_values
  obtain ⟨_, _, _, hmin₂⟩ := bcdInstability_sequential_cd
  exact ⟨bcdInstabX_col_sq_norm, bcdInstability_iterate, h0, h1, hmin, hmin₂⟩

end BlockCoordinateDescent

/-! ### BCD Matrix Subgradient Form, Counterexamples, and Repair (Appendix A.1) -/

section BCDMatrixForm

/-- Block log-likelihood gradient vector `∇_(block) ∈ ℝ^s` with entries `g_{idx m}`. -/
noncomputable def bcdBlockGrad {n p s : ℕ} (M : CanonicalGLM) (X : Matrix (Fin n) (Fin p) ℝ)
    (y : Fin n → ℝ) (β₀ : ℝ) (β : Fin p → ℝ) (idx : Fin s → Fin p) : Fin s → ℝ :=
  fun m ↦ coordGrad M X y β₀ β (idx m)

/-- Definitional unfolding of `bcdBlockGrad`. -/
theorem bcdBlockGrad_def {n p s : ℕ} (M : CanonicalGLM) (X : Matrix (Fin n) (Fin p) ℝ)
    (y : Fin n → ℝ) (β₀ : ℝ) (β : Fin p → ℝ) (idx : Fin s → Fin p) :
    bcdBlockGrad M X y β₀ β idx = fun m ↦ coordGrad M X y β₀ β (idx m) := rfl

/-- Coordinate evaluation of `bcdBlockGrad`. -/
@[simp]
theorem bcdBlockGrad_apply {n p s : ℕ} (M : CanonicalGLM) (X : Matrix (Fin n) (Fin p) ℝ)
    (y : Fin n → ℝ) (β₀ : ℝ) (β : Fin p → ℝ) (idx : Fin s → Fin p) (m : Fin s) :
    bcdBlockGrad M X y β₀ β idx m = coordGrad M X y β₀ β (idx m) := rfl

/-- Diagonal block Hessian matrix `H_(block) = diag(h_{idx 0}, ..., h_{idx (s-1)}) ∈ ℝ^{s × s}`
from Appendix A.1, Equation (17). -/
noncomputable def bcdBlockHess {n p s : ℕ} (M : CanonicalGLM) (X : Matrix (Fin n) (Fin p) ℝ)
    (β₀ : ℝ) (β : Fin p → ℝ) (idx : Fin s → Fin p) : Matrix (Fin s) (Fin s) ℝ :=
  Matrix.diagonal (fun m ↦ coordHess M X β₀ β (idx m))

/-- Definitional unfolding of `bcdBlockHess`. -/
theorem bcdBlockHess_def {n p s : ℕ} (M : CanonicalGLM) (X : Matrix (Fin n) (Fin p) ℝ)
    (β₀ : ℝ) (β : Fin p → ℝ) (idx : Fin s → Fin p) :
    bcdBlockHess M X β₀ β idx = Matrix.diagonal (fun m ↦ coordHess M X β₀ β (idx m)) := rfl

/-- Coordinate-wise `ℓ₁` subgradient condition `s ∈ ∂‖u‖₁` on `Fin s → ℝ`:
`|s m| ≤ 1` and `s m * u m = |u m|` for every `m : Fin s`. -/
def IsBlockL1Subgrad {s : ℕ} (u sg : Fin s → ℝ) : Prop :=
  ∀ m : Fin s, |sg m| ≤ 1 ∧ sg m * u m = |u m|

/-- Definitional unfolding of `IsBlockL1Subgrad`. -/
theorem isBlockL1Subgrad_def {s : ℕ} (u sg : Fin s → ℝ) :
    IsBlockL1Subgrad u sg = ∀ m : Fin s, |sg m| ≤ 1 ∧ sg m * u m = |u m| := rfl

/-- Logical characterization of `IsBlockL1Subgrad`. -/
theorem isBlockL1Subgrad_iff {s : ℕ} (u sg : Fin s → ℝ) :
    IsBlockL1Subgrad u sg ↔ ∀ m : Fin s, |sg m| ≤ 1 ∧ sg m * u m = |u m| := Iff.rfl

/-- Exact matrix-subgradient characterization of `bcdBlockUpdate` (repairing Appendix A.1,
Equations (19)-(20)): when every block denominator `-(1 / n) * h_{idx m} + λ * (1 - α)` is
strictly positive and `0 ≤ λ * α`, a vector `u : Fin s → ℝ` equals
`bcdBlockUpdate M X y lam α β₀ β idx` if and only if there exists `sg : Fin s → ℝ` with
`IsBlockL1Subgrad u sg` satisfying
`(-(1 / n) • H_(block) + λ * (1 - α) • I_s) *ᵥ u =`
`(1 / n) • (∇_(block) - H_(block) *ᵥ β_block) - (λ * α) • sg`. -/
theorem bcd_matrix_subgrad_iff_eq_bcdBlockUpdate {n p s : ℕ} (M : CanonicalGLM)
    (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (lam α β₀ : ℝ) (β : Fin p → ℝ)
    (idx : Fin s → Fin p) (u : Fin s → ℝ)
    (hden : ∀ m : Fin s, 0 < -(1 / (n : ℝ)) * coordHess M X β₀ β (idx m) + lam * (1 - α))
    (hγ : 0 ≤ lam * α) :
    (∃ sg : Fin s → ℝ, IsBlockL1Subgrad u sg ∧
      ((-(1 / (n : ℝ))) • bcdBlockHess M X β₀ β idx +
        (lam * (1 - α)) • (1 : Matrix (Fin s) (Fin s) ℝ)) *ᵥ u =
        (1 / (n : ℝ)) • (bcdBlockGrad M X y β₀ β idx -
          bcdBlockHess M X β₀ β idx *ᵥ (fun m ↦ β (idx m))) -
          (lam * α) • sg) ↔
      u = bcdBlockUpdate M X y lam α β₀ β idx := by
  let d : Fin s → ℝ := fun m ↦ -(1 / (n : ℝ)) * coordHess M X β₀ β (idx m) + lam * (1 - α)
  have hmat_eq :
      (-(1 / (n : ℝ))) • bcdBlockHess M X β₀ β idx +
        (lam * (1 - α)) • (1 : Matrix (Fin s) (Fin s) ℝ) =
      Matrix.diagonal d := by
    ext m k
    simp only [Matrix.add_apply, Matrix.smul_apply, bcdBlockHess_def, Matrix.diagonal_apply,
      Matrix.one_apply, smul_eq_mul, d]
    by_cases hmk : m = k
    · subst hmk; simp only [↓reduceIte]; ring
    · simp only [hmk, ↓reduceIte, mul_zero, add_zero]
  have hlhs_apply :
      ∀ m : Fin s,
        (((-(1 / (n : ℝ))) • bcdBlockHess M X β₀ β idx +
          (lam * (1 - α)) • (1 : Matrix (Fin s) (Fin s) ℝ)) *ᵥ u) m = d m * u m := fun m ↦ by
    rw [hmat_eq, Matrix.mulVec_diagonal]
  have hrhs_apply :
      ∀ (sg : Fin s → ℝ) (m : Fin s),
        ((1 / (n : ℝ)) • (bcdBlockGrad M X y β₀ β idx -
          bcdBlockHess M X β₀ β idx *ᵥ (fun k ↦ β (idx k))) - (lam * α) • sg) m =
        (1 / (n : ℝ)) * coordGrad M X y β₀ β (idx m) -
          (1 / (n : ℝ)) * coordHess M X β₀ β (idx m) * β (idx m) - (lam * α) * sg m :=
    fun sg m ↦ by
      simp only [Pi.sub_apply, Pi.smul_apply, bcdBlockGrad_apply, bcdBlockHess_def,
        Matrix.mulVec_diagonal, smul_eq_mul]
      ring
  have hcoord_iff :
      ∀ m : Fin s,
        (∃ sgm : ℝ, (|sgm| ≤ 1 ∧ sgm * u m = |u m|) ∧
          d m * u m =
            (1 / (n : ℝ)) * coordGrad M X y β₀ β (idx m) -
              (1 / (n : ℝ)) * coordHess M X β₀ β (idx m) * β (idx m) - (lam * α) * sgm) ↔
        u m = bcdBlockUpdate M X y lam α β₀ β idx m := fun m ↦ by
    have hdm : 0 < d m := hden m
    rw [bcdBlockUpdate_apply, cdCoordUpdate_def, eq_div_iff hdm.ne']
    set g := (1 / (n : ℝ)) * coordGrad M X y β₀ β (idx m)
    set h := (1 / (n : ℝ)) * coordHess M X β₀ β (idx m)
    set z := g - h * β (idx m)
    set γ := lam * α
    have hdm_eq : d m = -h + lam * (1 - α) := by dsimp only [d, h]; ring
    rcases lt_trichotomy (u m) 0 with hneg | hzero | hpos
    · constructor
      · rintro ⟨sgm, ⟨_, hsu⟩, heq⟩
        rw [abs_of_neg hneg] at hsu
        have hsgm : sgm = -1 := by
          have hmul : (sgm + 1) * u m = 0 := by linarith
          exact add_eq_zero_iff_eq_neg.mp ((mul_eq_zero.mp hmul).resolve_right hneg.ne)
        rw [hsgm] at heq
        have hz_lt : z ≤ -γ := by
          have hprod : d m * u m < 0 := mul_neg_of_pos_of_neg hdm hneg
          linarith
        rw [Real.softThreshold_of_le_neg hγ hz_lt]
        linarith
      · intro heq
        have hst_neg : Real.softThreshold γ z < 0 := by
          rw [← heq]; exact mul_neg_of_neg_of_pos hneg hdm
        have hz_lt : z < -γ := (Real.softThreshold_neg_iff hγ).mp hst_neg
        rw [Real.softThreshold_of_le_neg hγ hz_lt.le] at heq
        refine ⟨-1, ⟨by norm_num, ?_⟩, ?_⟩
        · rw [abs_of_neg hneg]; ring
        · linarith
    · rw [hzero, zero_mul]
      constructor
      · rintro ⟨sgm, ⟨hs1, _⟩, heq⟩
        have hz_le : |z| ≤ γ := by
          have hz_val : z = γ * sgm := by linarith
          rw [hz_val, abs_mul, abs_of_nonneg hγ]
          calc
            γ * |sgm| ≤ γ * 1 := mul_le_mul_of_nonneg_left hs1 hγ
            _ = γ := mul_one _
        exact ((Real.softThreshold_eq_zero_iff hγ).mpr hz_le).symm
      · intro heq
        have hz_le : |z| ≤ γ := (Real.softThreshold_eq_zero_iff hγ).mp heq.symm
        rcases eq_or_lt_of_le hγ with hγ0 | hγ_pos
        · rw [← hγ0] at hz_le ⊢
          have hz0 : z = 0 := abs_nonpos_iff.mp hz_le
          exact ⟨0, ⟨by norm_num, by simp⟩, by linarith⟩
        · refine ⟨z / γ, ⟨?_, by simp⟩, ?_⟩
          · rw [abs_div, abs_of_pos hγ_pos]; exact (div_le_one hγ_pos).mpr hz_le
          · have hcancel : γ * (z / γ) = z := mul_div_cancel₀ _ hγ_pos.ne'
            linarith
    · constructor
      · rintro ⟨sgm, ⟨_, hsu⟩, heq⟩
        rw [abs_of_pos hpos] at hsu
        have hsgm : sgm = 1 := by
          have hmul : (sgm - 1) * u m = 0 := by linarith
          exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hpos.ne')
        rw [hsgm] at heq
        have hz_gt : γ ≤ z := by
          have hprod : 0 < u m * d m := mul_pos hpos hdm
          linarith
        rw [Real.softThreshold_of_ge hγ hz_gt]
        linarith
      · intro heq
        have hst_pos : 0 < Real.softThreshold γ z := by
          rw [← heq]; exact mul_pos hpos hdm
        have hz_gt : γ < z := (Real.softThreshold_pos_iff hγ).mp hst_pos
        rw [Real.softThreshold_of_ge hγ hz_gt.le] at heq
        refine ⟨1, ⟨by norm_num, ?_⟩, ?_⟩
        · rw [abs_of_pos hpos]; ring
        · linarith
  constructor
  · rintro ⟨sg, hsg, heq⟩
    ext m
    have hm_eq : d m * u m =
        (1 / (n : ℝ)) * coordGrad M X y β₀ β (idx m) -
          (1 / (n : ℝ)) * coordHess M X β₀ β (idx m) * β (idx m) - (lam * α) * sg m := by
      have hpoint := congrFun heq m
      rwa [hlhs_apply m, hrhs_apply sg m] at hpoint
    exact (hcoord_iff m).mp ⟨sg m, hsg m, hm_eq⟩
  · intro hu
    have hex : ∀ m : Fin s, ∃ sgm : ℝ, (|sgm| ≤ 1 ∧ sgm * u m = |u m|) ∧
        d m * u m =
          (1 / (n : ℝ)) * coordGrad M X y β₀ β (idx m) -
            (1 / (n : ℝ)) * coordHess M X β₀ β (idx m) * β (idx m) - (lam * α) * sgm :=
      fun m ↦ (hcoord_iff m).mpr (congrFun hu m)
    choose sg hsg heq using hex
    refine ⟨sg, hsg, ?_⟩
    ext m
    rw [hlhs_apply m, hrhs_apply sg m]
    exact heq m

/-- Explicit matrix-inverse form of the repaired BCD block update equation: when every diagonal
entry `d m = -(1 / n) * h_{idx m} + λ * (1 - α)` is strictly positive, the repaired matrix
`A = -(1 / n) • H_(block) + λ * (1 - α) • I_s` has two-sided inverse `A⁻¹ = diag(d⁻¹)`, and
`u = A⁻¹ *ᵥ ((1 / n) • (∇_(block) - H_(block) *ᵥ β_block) - (λ * α) • sg)` whenever
`IsBlockL1Subgrad u sg` and `u = bcdBlockUpdate M X y lam α β₀ β idx`. -/
theorem bcd_matrix_inv_eq_bcdBlockUpdate {n p s : ℕ} (M : CanonicalGLM)
    (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (lam α β₀ : ℝ) (β : Fin p → ℝ)
    (idx : Fin s → Fin p)
    (hden : ∀ m : Fin s, 0 < -(1 / (n : ℝ)) * coordHess M X β₀ β (idx m) + lam * (1 - α))
    (hγ : 0 ≤ lam * α) :
    let A : Matrix (Fin s) (Fin s) ℝ :=
      (-(1 / (n : ℝ))) • bcdBlockHess M X β₀ β idx +
        (lam * (1 - α)) • (1 : Matrix (Fin s) (Fin s) ℝ)
    let Ainv : Matrix (Fin s) (Fin s) ℝ :=
      Matrix.diagonal (fun m ↦ (-(1 / (n : ℝ)) * coordHess M X β₀ β (idx m) + lam * (1 - α))⁻¹)
    A * Ainv = 1 ∧ Ainv * A = 1 ∧
      ∃ sg : Fin s → ℝ, IsBlockL1Subgrad (bcdBlockUpdate M X y lam α β₀ β idx) sg ∧
        bcdBlockUpdate M X y lam α β₀ β idx =
          Ainv *ᵥ ((1 / (n : ℝ)) • (bcdBlockGrad M X y β₀ β idx -
            bcdBlockHess M X β₀ β idx *ᵥ (fun m ↦ β (idx m))) - (lam * α) • sg) := by
  intro A Ainv
  let d : Fin s → ℝ := fun m ↦ -(1 / (n : ℝ)) * coordHess M X β₀ β (idx m) + lam * (1 - α)
  have hA_diag : A = Matrix.diagonal d := by
    ext m k
    simp only [A, Matrix.add_apply, Matrix.smul_apply, bcdBlockHess_def, Matrix.diagonal_apply,
      Matrix.one_apply, smul_eq_mul, d]
    by_cases hmk : m = k
    · subst hmk; simp only [↓reduceIte]; ring
    · simp only [hmk, ↓reduceIte, mul_zero, add_zero]
  have hAinv_diag : Ainv = Matrix.diagonal (fun m ↦ (d m)⁻¹) := rfl
  have hmul1 : A * Ainv = 1 := by
    rw [hA_diag, hAinv_diag, Matrix.diagonal_mul_diagonal]
    ext m k
    simp only [Matrix.diagonal_apply, Matrix.one_apply]
    by_cases hmk : m = k
    · subst hmk; simp only [↓reduceIte]; exact mul_inv_cancel₀ (hden m).ne'
    · simp only [hmk, ↓reduceIte]
  have hmul2 : Ainv * A = 1 := by
    rw [hA_diag, hAinv_diag, Matrix.diagonal_mul_diagonal]
    ext m k
    simp only [Matrix.diagonal_apply, Matrix.one_apply]
    by_cases hmk : m = k
    · subst hmk; simp only [↓reduceIte]; exact inv_mul_cancel₀ (hden m).ne'
    · simp only [hmk, ↓reduceIte]
  obtain ⟨sg, hsg, heq⟩ :=
    (bcd_matrix_subgrad_iff_eq_bcdBlockUpdate M X y lam α β₀ β idx
      (bcdBlockUpdate M X y lam α β₀ β idx) hden hγ).mpr rfl
  refine ⟨hmul1, hmul2, sg, hsg, ?_⟩
  calc
    bcdBlockUpdate M X y lam α β₀ β idx
        = (1 : Matrix (Fin s) (Fin s) ℝ) *ᵥ bcdBlockUpdate M X y lam α β₀ β idx :=
          (Matrix.one_mulVec _).symm
    _ = (Ainv * A) *ᵥ bcdBlockUpdate M X y lam α β₀ β idx := by rw [hmul2]
    _ = Ainv *ᵥ (A *ᵥ bcdBlockUpdate M X y lam α β₀ β idx) := by rw [Matrix.mulVec_mulVec]
    _ = Ainv *ᵥ ((1 / (n : ℝ)) • (bcdBlockGrad M X y β₀ β idx -
          bcdBlockHess M X β₀ β idx *ᵥ (fun m ↦ β (idx m))) - (lam * α) • sg) := by
          change Ainv *ᵥ (((-(1 / (n : ℝ))) • bcdBlockHess M X β₀ β idx +
            (lam * (1 - α)) • (1 : Matrix (Fin s) (Fin s) ℝ)) *ᵥ
              bcdBlockUpdate M X y lam α β₀ β idx) = _
          rw [heq]

/-- Standardized `4 × 2` Hadamard-type design matrix `[[1, 1], [1, -1], [-1, 1], [-1, -1]]`
whose columns are centered (`∑_i X_{i,j} = 0`) and scaled to squared norm `n = 4`. -/
def bcdErratumX : Matrix (Fin 4) (Fin 2) ℝ :=
  Matrix.of ![![1, 1], ![1, -1], ![-1, 1], ![-1, -1]]

/-- Definitional unfolding of `bcdErratumX`. -/
theorem bcdErratumX_def :
    bcdErratumX = Matrix.of ![![1, 1], ![1, -1], ![-1, 1], ![-1, -1]] := rfl

/-- Response vector `y = (4, 4, 0, 0)` on `Fin 4` for the Appendix A.1 Equations (19)-(20)
witness. -/
def bcdErratumY : Fin 4 → ℝ := ![4, 4, 0, 0]

/-- Definitional unfolding of `bcdErratumY`. -/
theorem bcdErratumY_def : bcdErratumY = ![4, 4, 0, 0] := rfl

/-- Every column of `bcdErratumX` has zero sample mean (`∑ i, X_{i, j} = 0`). -/
theorem bcdErratumX_col_centered (j : Fin 2) : ∑ i : Fin 4, bcdErratumX i j = 0 := by
  rw [Fin.sum_univ_four, bcdErratumX_def]
  fin_cases j <;> norm_num

/-- Every column of `bcdErratumX` has squared `ℓ₂`-norm equal to `n = 4`. -/
theorem bcdErratumX_col_sq_norm (j : Fin 2) : ∑ i : Fin 4, (bcdErratumX i j) ^ 2 = (4 : ℝ) := by
  rw [Fin.sum_univ_four, bcdErratumX_def]
  fin_cases j <;> norm_num

private lemma bcdErratum_coordHess (β : Fin 2 → ℝ) (j : Fin 2) :
    coordHess (gaussianGLM 1) bcdErratumX 0 β j = -4 := by
  rw [coordHess_def, Fin.sum_univ_four]
  simp only [gaussianGLM_varFn, gaussianGLM_dispersion, bcdErratumX_def]
  fin_cases j <;> norm_num

private lemma bcdErratum_coordGrad_zero :
    coordGrad (gaussianGLM 1) bcdErratumX bcdErratumY 0 0 0 = 8 := by
  rw [coordGrad_def, Fin.sum_univ_four]
  simp only [gaussianGLM_meanFn, gaussianGLM_dispersion, linearPredictor_zero,
    bcdErratumX_def, bcdErratumY_def]
  norm_num

private lemma bcdErratum_coordGrad_one :
    coordGrad (gaussianGLM 1) bcdErratumX bcdErratumY 0 0 1 = 0 := by
  rw [coordGrad_def, Fin.sum_univ_four]
  simp only [gaussianGLM_meanFn, gaussianGLM_dispersion, linearPredictor_zero,
    bcdErratumX_def, bcdErratumY_def]
  norm_num

/-- Singularity counterexample to Appendix A.1, Equations (19)-(20): on the standardized `4 × 2`
design matrix `bcdErratumX` with `gaussianGLM 1`, `λ = 8`, `α = 1 / 2`, and `idx = id`, the
matrix `H_(block) + λ * (1 - α) * I_2` in Equations (19)-(20) is identically zero (and therefore
not invertible), whereas the true BCD update `bcdBlockUpdate` is well-defined with positive
curvature denominators (`= 5`) and the repaired matrix `-(1 / 4) * H_(block) + λ * (1 - α) * I_2`
is invertible. -/
theorem bcd_matrix_eq_singular_counterexample :
    let M := gaussianGLM 1
    let lam : ℝ := 8
    let α : ℝ := 1 / 2
    let badMat : Matrix (Fin 2) (Fin 2) ℝ :=
      bcdBlockHess M bcdErratumX 0 0 id + (lam * (1 - α)) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    badMat = 0 ∧ ¬ IsUnit badMat ∧
      (∀ m : Fin 2,
        -(1 / (4 : ℝ)) * coordHess M bcdErratumX 0 0 (id m) + lam * (1 - α) = 5) ∧
      IsUnit ((-(1 / (4 : ℝ))) • bcdBlockHess M bcdErratumX 0 0 id +
        (lam * (1 - α)) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
  intro M lam α badMat
  have heq0 : badMat = 0 := by
    ext m k
    simp only [badMat, M, lam, α, Matrix.add_apply, Matrix.smul_apply, bcdBlockHess_def,
      Matrix.diagonal_apply, Matrix.one_apply, Matrix.zero_apply, smul_eq_mul, id_eq]
    by_cases hmk : m = k
    · subst hmk; simp only [↓reduceIte, bcdErratum_coordHess]; norm_num
    · simp only [hmk, ↓reduceIte, mul_zero, add_zero]
  have hnot_unit : ¬ IsUnit badMat := by
    rw [heq0]
    rintro ⟨u, hu⟩
    have h1 := congrFun (congrFun u.val_inv 0) 0
    rw [hu] at h1
    simp only [Matrix.zero_mul, Matrix.zero_apply, Matrix.one_apply_eq] at h1
    exact zero_ne_one h1
  have hden : ∀ m : Fin 2,
      -(1 / (4 : ℝ)) * coordHess M bcdErratumX 0 0 (id m) + lam * (1 - α) = 5 := fun m ↦ by
    dsimp only [M, lam, α, id_eq]
    rw [bcdErratum_coordHess]; norm_num
  have hrep_unit :
      IsUnit ((-(1 / (4 : ℝ))) • bcdBlockHess M bcdErratumX 0 0 id +
        (lam * (1 - α)) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
    obtain ⟨hmul1, hmul2, _⟩ :=
      bcd_matrix_inv_eq_bcdBlockUpdate M bcdErratumX bcdErratumY lam α 0 0 id
        (fun m ↦ by dsimp only [M, lam, α, id_eq]; rw [bcdErratum_coordHess]; norm_num)
        (by dsimp only [lam, α]; norm_num)
    exact ⟨⟨_, _, hmul1, hmul2⟩, rfl⟩
  exact ⟨heq0, hnot_unit, hden, hrep_unit⟩

/-- Sign and value counterexample to Appendix A.1, Equations (19)-(20) when invertible: on
`bcdErratumX` and `bcdErratumY` with `gaussianGLM 1`, `λ = 2`, `α = 1 / 2`, `β₀ = 0`, `β = 0`,
and `idx = id`, the true BCD update is `u = ![1 / 2, 0]` (with `sign(u) = ![1, 0]`). Even though
`H_(block) + λ * (1 - α) * I_2 = -3 • I_2` is invertible, the right-hand side of Equations
(19)-(20) evaluates to `![-1, 0] ≠ u` (and even with the repaired inverse `(2 • I_2)⁻¹`, keeping
`+ λ * α * sign(u)` yields `![3 / 2, 0] ≠ u`), whereas the repaired matrix equation with
`-(1 / n) * H_(block)` and `- λ * α * sign(u)` recovers `u = ![1 / 2, 0]` exactly. -/
theorem bcd_matrix_eq_wrong_sign_counterexample :
    let M := gaussianGLM 1
    let lam : ℝ := 2
    let α : ℝ := 1 / 2
    let u := bcdBlockUpdate M bcdErratumX bcdErratumY lam α 0 0 id
    let sgn : Fin 2 → ℝ := fun m ↦ if 0 < u m then 1 else if u m < 0 then -1 else 0
    let badInv : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal (fun _ ↦ (-3 : ℝ)⁻¹)
    let repInv : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal (fun _ ↦ (2 : ℝ)⁻¹)
    let badVec := (1 / (4 : ℝ)) • (bcdBlockGrad M bcdErratumX bcdErratumY 0 0 id -
      bcdBlockHess M bcdErratumX 0 0 id *ᵥ (0 : Fin 2 → ℝ)) + (lam * α) • sgn
    let repVec := (1 / (4 : ℝ)) • (bcdBlockGrad M bcdErratumX bcdErratumY 0 0 id -
      bcdBlockHess M bcdErratumX 0 0 id *ᵥ (0 : Fin 2 → ℝ)) - (lam * α) • sgn
    u = ![1 / 2, 0] ∧
      IsBlockL1Subgrad u sgn ∧
      badInv *ᵥ badVec ≠ u ∧
      repInv *ᵥ badVec ≠ u ∧
      repInv *ᵥ repVec = u := by
  intro M lam α u sgn badInv repInv badVec repVec
  have hu : u = ![1 / 2, 0] := by
    refine funext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
    · dsimp only [u, M, lam, α]
      rw [bcdBlockUpdate_apply, id_eq, cdCoordUpdate_def, bcdErratum_coordGrad_zero,
        bcdErratum_coordHess]
      simp only [Pi.zero_apply]
      rw [Real.softThreshold_of_ge (by norm_num) (by norm_num)]
      norm_num
    · dsimp only [u, M, lam, α]
      rw [bcdBlockUpdate_apply, id_eq, cdCoordUpdate_def, bcdErratum_coordGrad_one,
        bcdErratum_coordHess]
      simp only [Pi.zero_apply, Nat.cast_ofNat]
      have hst : Real.softThreshold (2 * (1 / 2))
          (1 / (4 : ℝ) * 0 - 1 / (4 : ℝ) * (-4) * 0) = 0 := by
        rw [Real.softThreshold_eq_zero_iff (by norm_num)]
        norm_num
      rw [hst]; norm_num
  have hsgn : sgn = ![1, 0] := by
    refine funext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
    · dsimp only [sgn]; rw [hu]; norm_num
    · dsimp only [sgn]; rw [hu]; norm_num
  have hsub : IsBlockL1Subgrad u sgn := by
    intro m; rw [hu, hsgn]; fin_cases m <;> norm_num
  have hbadVec : badVec = ![3, 0] := by
    refine funext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
    · dsimp only [badVec, M, lam, α]
      rw [hsgn]; simp only [Pi.add_apply, Pi.smul_apply, Matrix.mulVec_zero, sub_zero,
        bcdBlockGrad_apply, id_eq, bcdErratum_coordGrad_zero, smul_eq_mul, Matrix.cons_val_zero]
      norm_num
    · dsimp only [badVec, M, lam, α]
      rw [hsgn]; simp only [Pi.add_apply, Pi.smul_apply, Matrix.mulVec_zero, sub_zero,
        bcdBlockGrad_apply, id_eq, bcdErratum_coordGrad_one, smul_eq_mul, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      norm_num
  have hrepVec : repVec = ![1, 0] := by
    refine funext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
    · dsimp only [repVec, M, lam, α]
      rw [hsgn]; simp only [Pi.sub_apply, Pi.smul_apply, Matrix.mulVec_zero, sub_zero,
        bcdBlockGrad_apply, id_eq, bcdErratum_coordGrad_zero, smul_eq_mul, Matrix.cons_val_zero]
      norm_num
    · dsimp only [repVec, M, lam, α]
      rw [hsgn]; simp only [Pi.sub_apply, Pi.smul_apply, Matrix.mulVec_zero, sub_zero,
        bcdBlockGrad_apply, id_eq, bcdErratum_coordGrad_one, smul_eq_mul, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      norm_num
  have hne1 : badInv *ᵥ badVec ≠ u := by
    intro h
    have h0 := congrFun h 0
    rw [hbadVec, hu] at h0
    dsimp only [badInv] at h0
    rw [Matrix.mulVec_diagonal] at h0
    simp only [Matrix.cons_val_zero] at h0
    norm_num at h0
  have hne2 : repInv *ᵥ badVec ≠ u := by
    intro h
    have h0 := congrFun h 0
    rw [hbadVec, hu] at h0
    dsimp only [repInv] at h0
    rw [Matrix.mulVec_diagonal] at h0
    simp only [Matrix.cons_val_zero] at h0
    norm_num at h0
  have heq_rep : repInv *ᵥ repVec = u := by
    refine funext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
    · rw [hrepVec, hu]; dsimp only [repInv]; rw [Matrix.mulVec_diagonal]; norm_num
    · rw [hrepVec, hu]; dsimp only [repInv]; rw [Matrix.mulVec_diagonal]; norm_num
  exact ⟨hu, hsub, hne1, hne2, heq_rep⟩

end BCDMatrixForm

end Papers.arxiv_2510_19999
