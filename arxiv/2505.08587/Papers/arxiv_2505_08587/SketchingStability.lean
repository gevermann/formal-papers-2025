module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicol\'as A. Barnafi, Massimiliano Lupo
   Pasini, "Two-Level Sketching Alternating Anderson acceleration for Complex Physics
   Applications", arXiv:2505.08587 (v2), https://arxiv.org/abs/2505.08587. Original paper
   copyright (c) 2025-2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_08587.AlternatingAndersonPicard
public import Papers.arxiv_2505_08587.TwoLevelSketching

import PaperLib.NumericalAnalysis.LinearAlgebra.SketchedLeastSquares

/-!
# Two-Level Sketched Alternating Anderson–Picard Trajectory and Backward Stability Analysis

Formalization of Sections 3–4 (`\label{section:aar sketching}` and
`\label{section:sketching analysis}`, lines 174–296) of Nicolás A. Barnafi and Massimiliano Lupo
Pasini, *Two-Level Sketching Alternating Anderson Acceleration for Complex Physics Applications*
(`arXiv:2505.08587`, `main.tex`):

1. **Two-level sketched AAP mixing, step, and adaptive trajectory** (`sketchedAndersonWeights`,
   `sketchedAndersonMixStep`, `sketchedAapStep`, `sketchedAapTrajectory`): static `M₁` composed
   with dynamic `M₂ k`, `restrictionProj` weight equivalence, `X`-free buffer update, reduction to
   `aapTrajectory`, and root stationarity.
2. **Rigal–Gaches backward error and projection-perturbed secant operators**
   (`isLeast_backwardError_andersonWeights`, `projectedColMatrix`, `colPerturbationMatrix`,
   `projectedResidualVec`, `residualPerturbationVec`, `lhsPerturbationNorm`).
3. **Thin-QR pseudoinverse, weight bound, and adaptive stability (`\label{thm:adaptive}`)**:
   `(Q * R)⁺ = R⁻¹ * Qᵀ`, positivity of `R.minSingularValue`, perturbed weight bound, and cleared,
   guarded-quotient, and summable-series forms of adaptive sketching stability.
4. **Signed-series counterexample and joint witness on `EuclideanSpace ℝ (Fin 2)`**
   (`exists_unsigned_tsum_lhsPerturbationNorm_gt_fin_two`,
   `exists_joint_sketchingStability_witness_fin_two`).

## Main declarations

All declarations reside in `namespace Papers.arxiv_2505_08587`:
- Trajectory & mixing: `sketchedAndersonWeights`, `sketchedAndersonWeights_eq_twoLevelRestriction`,
  `isLeastSquaresSol_sketchedAndersonWeights`, `sketchedAndersonWeights_eq_restrictionProj`,
  `sketchedAndersonMixStep`, `sketchedAndersonMixStep_eq_sub_update`, `sketchedAapStep`,
  `sketchedAapStep_of_dvd`, `sketchedAapStep_of_not_dvd`, `sketchedAapTrajectory`,
  `sketchedAapTrajectory_succ_of_pos`, `sketchedAapTrajectory_succ_of_not_dvd`,
  `sketchedAapTrajectory_succ_of_dvd`, `sketchedAapTrajectory_one_one`,
  `sketchedAapTrajectory_add_eq_of_apply_eq_zero`, `sketchedAapTrajectory_eq_of_apply_eq_zero`.
- Backward error & perturbations: `isLeast_backwardError_andersonWeights`,
  `normwiseBackwardError_andersonWeights_eq_zero_iff`, `projectedColMatrix`,
  `projectedColMatrix_const`, `colPerturbationMatrix`, `colMatrix_add_colPerturbationMatrix`,
  `projectedResidualVec`, `residualPerturbationVec`, `add_residualPerturbationVec`,
  `lhsPerturbationNorm`, `lhsPerturbationNorm_eq_norm_colMatrix`,
  `lhsPerturbationNorm_le_sum_norm_Δf`, `lhsPerturbationNorm_le_sum_of_lipschitz`,
  `lhsPerturbationNorm_le_sum_of_lipschitzWith`.
- Thin-QR stability & witnesses: `pinv_mul_of_isUnitaryCols_of_isUnit`,
  `minSingularValue_pos_of_isUnit`, `norm_transpose_toEuclideanLin_le_of_isUnitaryCols`,
  `norm_andersonWeights_qr_le`, `lhsPerturbationNorm_le_sum_qr`,
  `lhsPerturbationNorm_le_of_qr_mul`, `lhsPerturbationNorm_le_of_qr_div`,
  `lhsPerturbationNorm_le_tsum_of_qr_div`, `exists_unsigned_tsum_lhsPerturbationNorm_gt_fin_two`,
  `exists_joint_sketchingStability_witness_fin_two`.

## Source correspondence

Anchored to `main.tex`:
- Section 3 (`\label{alg:new aar}`, `\label{alg:allocation}`, lines 174–228):
  `sketchedAndersonWeights`, `sketchedAndersonWeights_eq_restrictionProj`,
  `sketchedAndersonMixStep`, `sketchedAndersonMixStep_eq_sub_update`, `sketchedAapStep`,
  `sketchedAapTrajectory`, `sketchedAapTrajectory_one_one`.
- Section 4 (`\label{eq:ls}`–`\label{eq:pert bound}`, lines 233–261):
  `isLeast_backwardError_andersonWeights`, `projectedColMatrix`, `colPerturbationMatrix`,
  `colMatrix_add_colPerturbationMatrix`, `projectedResidualVec`, `residualPerturbationVec`,
  `add_residualPerturbationVec`, `lhsPerturbationNorm`, `lhsPerturbationNorm_le_sum_of_lipschitz`.
- Theorem 4.1 (`\label{thm:adaptive}`, `\label{eq:stability hyp}`, `\label{eq:pert bound 2}`,
  lines 263–294): `pinv_mul_of_isUnitaryCols_of_isUnit`, `minSingularValue_pos_of_isUnit`,
  `norm_transpose_toEuclideanLin_le_of_isUnitaryCols`, `norm_andersonWeights_qr_le`,
  `lhsPerturbationNorm_le_sum_qr`, `lhsPerturbationNorm_le_of_qr_mul`,
  `lhsPerturbationNorm_le_of_qr_div`, `lhsPerturbationNorm_le_tsum_of_qr_div`.

-/

@[expose] public section

open scoped Matrix NNReal

namespace Papers.arxiv_2505_08587

/-! ### 1. Two-Level Sketched AAP Mixing, Step, and Adaptive Trajectory -/

section SketchedWeights
variable {n ℓ₁ ℓ₂ ι : Type*} [Fintype n] [DecidableEq n] [Fintype ℓ₁] [DecidableEq ℓ₁]
  [Fintype ℓ₂] [DecidableEq ℓ₂] [Fintype ι]

/-- Two-level sketched Moore–Penrose Anderson mixing weights
`[M₂ (M₁ F)]⁺ (M₂ (M₁ f)) : EuclideanSpace ℝ ι` for restrictions `M₁` and `M₂`. -/
noncomputable def sketchedAndersonWeights (M₁ : Matrix ℓ₁ n ℝ) (M₂ : Matrix ℓ₂ ℓ₁ ℝ)
    (F : Matrix n ι ℝ) (f : EuclideanSpace ℝ n) : EuclideanSpace ℝ ι :=
  andersonWeights (M₂ * (M₁ * F)) (M₂.toEuclideanLin (M₁.toEuclideanLin f))
/-- Definitional formula for `Papers.arxiv_2505_08587.sketchedAndersonWeights`. -/
theorem sketchedAndersonWeights_def (M₁ : Matrix ℓ₁ n ℝ) (M₂ : Matrix ℓ₂ ℓ₁ ℝ)
    (F : Matrix n ι ℝ) (f : EuclideanSpace ℝ n) : sketchedAndersonWeights M₁ M₂ F f =
      andersonWeights (M₂ * (M₁ * F)) (M₂.toEuclideanLin (M₁.toEuclideanLin f)) := rfl
/-- `sketchedAndersonWeights` equals `andersonWeights` applied to `twoLevelRestriction M₁ M₂`. -/
theorem sketchedAndersonWeights_eq_twoLevelRestriction (M₁ : Matrix ℓ₁ n ℝ) (M₂ : Matrix ℓ₂ ℓ₁ ℝ)
    (F : Matrix n ι ℝ) (f : EuclideanSpace ℝ n) : sketchedAndersonWeights M₁ M₂ F f =
      andersonWeights (twoLevelRestriction M₁ M₂ * F)
        ((twoLevelRestriction M₁ M₂).toEuclideanLin f) := by
  rw [sketchedAndersonWeights_def, twoLevelRestriction_mul,
    twoLevelRestriction_toEuclideanLin_apply]
@[simp, grind =] theorem sketchedAndersonWeights_zero_right (M₁ : Matrix ℓ₁ n ℝ)
    (M₂ : Matrix ℓ₂ ℓ₁ ℝ) (F : Matrix n ι ℝ) : sketchedAndersonWeights M₁ M₂ F 0 = 0 := by
  simp [sketchedAndersonWeights_def]
/-- `sketchedAndersonWeights M₁ M₂ F f` minimizes `‖(M₂ * (M₁ * F)) α - M₂ (M₁ f)‖`. -/
theorem isLeastSquaresSol_sketchedAndersonWeights [DecidableEq ι] (M₁ : Matrix ℓ₁ n ℝ)
    (M₂ : Matrix ℓ₂ ℓ₁ ℝ) (F : Matrix n ι ℝ) (f : EuclideanSpace ℝ n) :
    (M₂ * (M₁ * F)).IsLeastSquaresSol (M₂.toEuclideanLin (M₁.toEuclideanLin f))
      (sketchedAndersonWeights M₁ M₂ F f) := by
  rw [sketchedAndersonWeights_def]; exact isLeastSquaresSol_andersonWeights _ _
/-- Under `M₁ᵀ.IsUnitaryCols` and `M₂ᵀ.IsUnitaryCols`, `sketchedAndersonWeights M₁ M₂ F f` coincides
with `andersonWeights` of `(P * F, P f)` where `P = restrictionProj (twoLevelRestriction M₁ M₂)`. -/
theorem sketchedAndersonWeights_eq_restrictionProj {M₁ : Matrix ℓ₁ n ℝ} {M₂ : Matrix ℓ₂ ℓ₁ ℝ}
    (hM₁ : M₁ᵀ.IsUnitaryCols) (hM₂ : M₂ᵀ.IsUnitaryCols) (F : Matrix n ι ℝ)
    (f : EuclideanSpace ℝ n) : sketchedAndersonWeights M₁ M₂ F f =
      andersonWeights (restrictionProj (twoLevelRestriction M₁ M₂) * F)
        ((restrictionProj (twoLevelRestriction M₁ M₂)).toEuclideanLin f) := by
  have hU := isUnitaryCols_twoLevelRestriction_transpose hM₁ hM₂
  rw [sketchedAndersonWeights_eq_twoLevelRestriction, andersonWeights_def, andersonWeights_def,
    pinv_restriction_toEuclideanLin_eq hU F f]
end SketchedWeights

section SketchedWeightsOneOne
variable {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι]

/-- At `M₁ = 1` and `M₂ = 1`, `sketchedAndersonWeights` reduces to `andersonWeights F f`. -/
@[simp, grind =] theorem sketchedAndersonWeights_one_one (F : Matrix n ι ℝ)
    (f : EuclideanSpace ℝ n) :
    sketchedAndersonWeights (1 : Matrix n n ℝ) (1 : Matrix n n ℝ) F f = andersonWeights F f := by
  simp [sketchedAndersonWeights_def, Matrix.toEuclideanLin]
end SketchedWeightsOneOne

section SketchedMixingAndStep
variable {n ℓ₁ ℓ₂ ι : Type*} [Fintype n] [DecidableEq n] [Fintype ℓ₁] [DecidableEq ℓ₁]
  [Fintype ℓ₂] [DecidableEq ℓ₂] [Fintype ι] [DecidableEq ι]

/-- Single two-level sketched Anderson mixing update
`x - ω • f - (X - ω • F).toEuclideanLin (sketchedAndersonWeights M₁ M₂ F f)`. -/
noncomputable def sketchedAndersonMixStep (ω : ℝ) (M₁ : Matrix ℓ₁ n ℝ) (M₂ : Matrix ℓ₂ ℓ₁ ℝ)
    (x f : EuclideanSpace ℝ n) (X F : Matrix n ι ℝ) : EuclideanSpace ℝ n :=
  x - ω • f - (X - ω • F).toEuclideanLin (sketchedAndersonWeights M₁ M₂ F f)
/-- Definitional formula for `Papers.arxiv_2505_08587.sketchedAndersonMixStep`. -/
theorem sketchedAndersonMixStep_def (ω : ℝ) (M₁ : Matrix ℓ₁ n ℝ) (M₂ : Matrix ℓ₂ ℓ₁ ℝ)
    (x f : EuclideanSpace ℝ n) (X F : Matrix n ι ℝ) :
    sketchedAndersonMixStep ω M₁ M₂ x f X F =
      x - ω • f - (X - ω • F).toEuclideanLin (sketchedAndersonWeights M₁ M₂ F f) := rfl
@[simp, grind =] theorem sketchedAndersonMixStep_zero_residual (ω : ℝ) (M₁ : Matrix ℓ₁ n ℝ)
    (M₂ : Matrix ℓ₂ ℓ₁ ℝ) (x : EuclideanSpace ℝ n) (X F : Matrix n ι ℝ) :
    sketchedAndersonMixStep ω M₁ M₂ x 0 X F = x := by simp [sketchedAndersonMixStep_def]
/-- **Memory-reduced `X`-free buffer update.** Expressing `G = X - ω • F`, `F_pi = M₁ * F`, and
`f_pi = M₁ f` eliminates `X` and full `F` from the mixing update. -/
theorem sketchedAndersonMixStep_eq_sub_update (ω : ℝ) (M₁ : Matrix ℓ₁ n ℝ) (M₂ : Matrix ℓ₂ ℓ₁ ℝ)
    (x f : EuclideanSpace ℝ n) {X F G : Matrix n ι ℝ} {F_pi : Matrix ℓ₁ ι ℝ}
    {f_pi : EuclideanSpace ℝ ℓ₁} (hG : G = X - ω • F) (hF_pi : F_pi = M₁ * F)
    (hf_pi : f_pi = M₁.toEuclideanLin f) :
    sketchedAndersonMixStep ω M₁ M₂ x f X F =
      x - ω • f - G.toEuclideanLin (andersonWeights (M₂ * F_pi) (M₂.toEuclideanLin f_pi)) := by
  rw [sketchedAndersonMixStep_def, sketchedAndersonWeights_def, hG, hF_pi, hf_pi]

/-- Single two-level sketched Alternating Anderson–Picard (`AAP`) step of period `p : ℕ` and
relaxation `ω : ℝ`: performs `sketchedAndersonMixStep` when `k % p = 0`, and `x - ω • f` else. -/
noncomputable def sketchedAapStep (p : ℕ) (ω : ℝ) (k : ℕ) (M₁ : Matrix ℓ₁ n ℝ)
    (M₂ : Matrix ℓ₂ ℓ₁ ℝ) (x f : EuclideanSpace ℝ n) (X F : Matrix n ι ℝ) : EuclideanSpace ℝ n :=
  if k % p = 0 then sketchedAndersonMixStep ω M₁ M₂ x f X F else x - ω • f
/-- Definitional formula for `Papers.arxiv_2505_08587.sketchedAapStep`. -/
theorem sketchedAapStep_def (p : ℕ) (ω : ℝ) (k : ℕ) (M₁ : Matrix ℓ₁ n ℝ) (M₂ : Matrix ℓ₂ ℓ₁ ℝ)
    (x f : EuclideanSpace ℝ n) (X F : Matrix n ι ℝ) :
    sketchedAapStep p ω k M₁ M₂ x f X F =
      if k % p = 0 then sketchedAndersonMixStep ω M₁ M₂ x f X F else x - ω • f := rfl
/-- When `p ∣ k`, `sketchedAapStep` executes `sketchedAndersonMixStep`. -/
theorem sketchedAapStep_of_dvd {p k : ℕ} (h : p ∣ k) (ω : ℝ) (M₁ : Matrix ℓ₁ n ℝ)
    (M₂ : Matrix ℓ₂ ℓ₁ ℝ) (x f : EuclideanSpace ℝ n) (X F : Matrix n ι ℝ) :
    sketchedAapStep p ω k M₁ M₂ x f X F = sketchedAndersonMixStep ω M₁ M₂ x f X F := by
  simp [sketchedAapStep_def, Nat.mod_eq_zero_of_dvd h]
/-- When `¬ p ∣ k`, `sketchedAapStep` executes the relaxed Picard update `x - ω • f`. -/
theorem sketchedAapStep_of_not_dvd {p k : ℕ} (h : ¬ p ∣ k) (ω : ℝ) (M₁ : Matrix ℓ₁ n ℝ)
    (M₂ : Matrix ℓ₂ ℓ₁ ℝ) (x f : EuclideanSpace ℝ n) (X F : Matrix n ι ℝ) :
    sketchedAapStep p ω k M₁ M₂ x f X F = x - ω • f := by
  simp [sketchedAapStep_def, mt Nat.dvd_of_mod_eq_zero h]
/-- Period `p = 1` executes `sketchedAndersonMixStep` at every iteration. -/
@[simp, grind =] theorem sketchedAapStep_one_left (ω : ℝ) (k : ℕ) (M₁ : Matrix ℓ₁ n ℝ)
    (M₂ : Matrix ℓ₂ ℓ₁ ℝ) (x f : EuclideanSpace ℝ n) (X F : Matrix n ι ℝ) :
    sketchedAapStep 1 ω k M₁ M₂ x f X F = sketchedAndersonMixStep ω M₁ M₂ x f X F :=
  sketchedAapStep_of_dvd (one_dvd k) ω M₁ M₂ x f X F
@[simp, grind =] theorem sketchedAapStep_zero_residual (p : ℕ) (ω : ℝ) (k : ℕ)
    (M₁ : Matrix ℓ₁ n ℝ) (M₂ : Matrix ℓ₂ ℓ₁ ℝ) (x : EuclideanSpace ℝ n) (X F : Matrix n ι ℝ) :
    sketchedAapStep p ω k M₁ M₂ x 0 X F = x := by
  by_cases h : k % p = 0 <;> simp [sketchedAapStep_def, h]
end SketchedMixingAndStep

section SketchedMixingAndStepOneOne
variable {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι] [DecidableEq ι]

/-- At `M₁ = 1` and `M₂ = 1`, `sketchedAndersonMixStep` reduces to `andersonMixStep`. -/
@[simp, grind =] theorem sketchedAndersonMixStep_one_one (ω : ℝ) (x f : EuclideanSpace ℝ n)
    (X F : Matrix n ι ℝ) :
    sketchedAndersonMixStep ω (1 : Matrix n n ℝ) (1 : Matrix n n ℝ) x f X F =
      andersonMixStep ω x f X F := by
  rw [sketchedAndersonMixStep_def, sketchedAndersonWeights_one_one, andersonMixStep_def]
/-- At `M₁ = 1` and `M₂ = 1`, `sketchedAapStep` reduces to `aapStep`. -/
@[simp, grind =] theorem sketchedAapStep_one_one (p : ℕ) (ω : ℝ) (k : ℕ)
    (x f : EuclideanSpace ℝ n) (X F : Matrix n ι ℝ) :
    sketchedAapStep p ω k (1 : Matrix n n ℝ) (1 : Matrix n n ℝ) x f X F =
      aapStep p ω k x f X F := by
  by_cases h : k % p = 0 <;> simp [sketchedAapStep_def, aapStep_def, h]
end SketchedMixingAndStepOneOne

section SketchedAAPTrajectory
variable {n ℓ₁ ℓ₂ : Type*} [Fintype n] [DecidableEq n] [Fintype ℓ₁] [DecidableEq ℓ₁]
  [Fintype ℓ₂] [DecidableEq ℓ₂]

/-- Adaptive two-level sketched Alternating Anderson–Picard (`AAP`) trajectory of window size `m`,
period `p`, relaxation `ω`, static first-level restriction `M₁`, dynamic step-indexed second-level
restriction `M₂`, residual operator `T`, and initial state `x₀`. -/
noncomputable def sketchedAapTrajectory (T : EuclideanSpace ℝ n → EuclideanSpace ℝ n)
    (m p : ℕ) (ω : ℝ) (M₁ : Matrix ℓ₁ n ℝ) (M₂ : ℕ → Matrix ℓ₂ ℓ₁ ℝ)
    (x₀ : EuclideanSpace ℝ n) : ℕ → EuclideanSpace ℝ n
  | 0 => x₀
  | 1 => x₀ - T x₀
  | k + 2 =>
    let w := min (k + 1) m
    sketchedAapStep p ω (k + 1) M₁ (M₂ (k + 1))
      (sketchedAapTrajectory T m p ω M₁ M₂ x₀ (k + 1))
      (T (sketchedAapTrajectory T m p ω M₁ M₂ x₀ (k + 1)))
      (colMatrix fun j : Fin w ↦
        sketchedAapTrajectory T m p ω M₁ M₂ x₀ (k + 1 - w + j.1 + 1) -
          sketchedAapTrajectory T m p ω M₁ M₂ x₀ (k + 1 - w + j.1))
      (colMatrix fun j : Fin w ↦
        T (sketchedAapTrajectory T m p ω M₁ M₂ x₀ (k + 1 - w + j.1 + 1)) -
          T (sketchedAapTrajectory T m p ω M₁ M₂ x₀ (k + 1 - w + j.1)))
  termination_by k => k
  decreasing_by all_goals omega
@[simp, grind =] theorem sketchedAapTrajectory_zero (T : EuclideanSpace ℝ n → EuclideanSpace ℝ n)
    (m p : ℕ) (ω : ℝ) (M₁ : Matrix ℓ₁ n ℝ) (M₂ : ℕ → Matrix ℓ₂ ℓ₁ ℝ) (x₀ : EuclideanSpace ℝ n) :
    sketchedAapTrajectory T m p ω M₁ M₂ x₀ 0 = x₀ := by rw [sketchedAapTrajectory]
@[simp, grind =] theorem sketchedAapTrajectory_one (T : EuclideanSpace ℝ n → EuclideanSpace ℝ n)
    (m p : ℕ) (ω : ℝ) (M₁ : Matrix ℓ₁ n ℝ) (M₂ : ℕ → Matrix ℓ₂ ℓ₁ ℝ) (x₀ : EuclideanSpace ℝ n) :
    sketchedAapTrajectory T m p ω M₁ M₂ x₀ 1 = x₀ - T x₀ := by rw [sketchedAapTrajectory]
/-- Unfolding recurrence for `sketchedAapTrajectory` at step `k + 1` (`0 < k`). -/
theorem sketchedAapTrajectory_succ_of_pos (T : EuclideanSpace ℝ n → EuclideanSpace ℝ n) (m p : ℕ)
    (ω : ℝ) (M₁ : Matrix ℓ₁ n ℝ) (M₂ : ℕ → Matrix ℓ₂ ℓ₁ ℝ) (x₀ : EuclideanSpace ℝ n) {k : ℕ}
    (hk : 0 < k) : sketchedAapTrajectory T m p ω M₁ M₂ x₀ (k + 1) =
      sketchedAapStep p ω k M₁ (M₂ k)
        (sketchedAapTrajectory T m p ω M₁ M₂ x₀ k) (T (sketchedAapTrajectory T m p ω M₁ M₂ x₀ k))
        (colMatrix fun j : Fin (min k m) ↦
          sketchedAapTrajectory T m p ω M₁ M₂ x₀ (k - min k m + j.1 + 1) -
            sketchedAapTrajectory T m p ω M₁ M₂ x₀ (k - min k m + j.1))
        (colMatrix fun j : Fin (min k m) ↦
          T (sketchedAapTrajectory T m p ω M₁ M₂ x₀ (k - min k m + j.1 + 1)) -
            T (sketchedAapTrajectory T m p ω M₁ M₂ x₀ (k - min k m + j.1))) := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'; rw [sketchedAapTrajectory]
/-- At non-mixing steps (`0 < k` and `¬ p ∣ k`), `sketchedAapTrajectory` uses `relaxedPicard`. -/
theorem sketchedAapTrajectory_succ_of_not_dvd (T : EuclideanSpace ℝ n → EuclideanSpace ℝ n)
    (m p : ℕ) (ω : ℝ) (M₁ : Matrix ℓ₁ n ℝ) (M₂ : ℕ → Matrix ℓ₂ ℓ₁ ℝ) (x₀ : EuclideanSpace ℝ n)
    {k : ℕ} (hk : 0 < k) (hp : ¬ p ∣ k) : sketchedAapTrajectory T m p ω M₁ M₂ x₀ (k + 1) =
      relaxedPicard T ω (sketchedAapTrajectory T m p ω M₁ M₂ x₀ k) := by
  rw [sketchedAapTrajectory_succ_of_pos T m p ω M₁ M₂ x₀ hk, sketchedAapStep_of_not_dvd hp,
    relaxedPicard_apply]
/-- At mixing steps (`0 < k`, `p ∣ k`), `sketchedAapTrajectory` uses `sketchedAndersonMixStep`. -/
theorem sketchedAapTrajectory_succ_of_dvd (T : EuclideanSpace ℝ n → EuclideanSpace ℝ n) (m p : ℕ)
    (ω : ℝ) (M₁ : Matrix ℓ₁ n ℝ) (M₂ : ℕ → Matrix ℓ₂ ℓ₁ ℝ) (x₀ : EuclideanSpace ℝ n) {k : ℕ}
    (hk : 0 < k) (hp : p ∣ k) : sketchedAapTrajectory T m p ω M₁ M₂ x₀ (k + 1) =
      sketchedAndersonMixStep ω M₁ (M₂ k)
        (sketchedAapTrajectory T m p ω M₁ M₂ x₀ k) (T (sketchedAapTrajectory T m p ω M₁ M₂ x₀ k))
        (colMatrix fun j : Fin (min k m) ↦
          sketchedAapTrajectory T m p ω M₁ M₂ x₀ (k - min k m + j.1 + 1) -
            sketchedAapTrajectory T m p ω M₁ M₂ x₀ (k - min k m + j.1))
        (colMatrix fun j : Fin (min k m) ↦
          T (sketchedAapTrajectory T m p ω M₁ M₂ x₀ (k - min k m + j.1 + 1)) -
            T (sketchedAapTrajectory T m p ω M₁ M₂ x₀ (k - min k m + j.1))) := by
  rw [sketchedAapTrajectory_succ_of_pos T m p ω M₁ M₂ x₀ hk, sketchedAapStep_of_dvd hp]
private lemma sketchedAapTrajectory_add_eq_of_pos_of_apply_eq_zero
    {T : EuclideanSpace ℝ n → EuclideanSpace ℝ n} {m p : ℕ} {ω : ℝ} {M₁ : Matrix ℓ₁ n ℝ}
    {M₂ : ℕ → Matrix ℓ₂ ℓ₁ ℝ} {x₀ : EuclideanSpace ℝ n} {k : ℕ} (hk0 : 0 < k)
    (hk : T (sketchedAapTrajectory T m p ω M₁ M₂ x₀ k) = 0) :
    ∀ d : ℕ, sketchedAapTrajectory T m p ω M₁ M₂ x₀ (k + d) =
      sketchedAapTrajectory T m p ω M₁ M₂ x₀ k
  | 0 => rfl
  | d + 1 => by
    have ih := sketchedAapTrajectory_add_eq_of_pos_of_apply_eq_zero hk0 hk d
    rw [← Nat.add_assoc,
      sketchedAapTrajectory_succ_of_pos T m p ω M₁ M₂ x₀ (Nat.add_pos_left hk0 d)]
    have hTd : T (sketchedAapTrajectory T m p ω M₁ M₂ x₀ (k + d)) = 0 := by rw [ih, hk]
    rw [hTd, sketchedAapStep_zero_residual, ih]
/-- **Fixed-point stationarity.** Once `T (sketchedAapTrajectory T m p ω M₁ M₂ x₀ k) = 0`, every
subsequent iterate `k + d` remains at `sketchedAapTrajectory T m p ω M₁ M₂ x₀ k`. -/
theorem sketchedAapTrajectory_add_eq_of_apply_eq_zero
    {T : EuclideanSpace ℝ n → EuclideanSpace ℝ n} {m p : ℕ} {ω : ℝ} {M₁ : Matrix ℓ₁ n ℝ}
    {M₂ : ℕ → Matrix ℓ₂ ℓ₁ ℝ} {x₀ : EuclideanSpace ℝ n} {k : ℕ}
    (hk : T (sketchedAapTrajectory T m p ω M₁ M₂ x₀ k) = 0) (d : ℕ) :
    sketchedAapTrajectory T m p ω M₁ M₂ x₀ (k + d) =
      sketchedAapTrajectory T m p ω M₁ M₂ x₀ k := by
  rcases k with _ | k
  · have h0 : T x₀ = 0 := by simpa using hk
    rcases d with _ | d
    · rfl
    · have h1 : sketchedAapTrajectory T m p ω M₁ M₂ x₀ 1 = x₀ := by simp [h0]
      have hT1 : T (sketchedAapTrajectory T m p ω M₁ M₂ x₀ 1) = 0 := by rw [h1, h0]
      calc sketchedAapTrajectory T m p ω M₁ M₂ x₀ (0 + (d + 1))
          = sketchedAapTrajectory T m p ω M₁ M₂ x₀ (1 + d) := by rw [Nat.zero_add, Nat.add_comm]
        _ = sketchedAapTrajectory T m p ω M₁ M₂ x₀ 1 :=
            sketchedAapTrajectory_add_eq_of_pos_of_apply_eq_zero Nat.one_pos hT1 d
        _ = sketchedAapTrajectory T m p ω M₁ M₂ x₀ 0 := by simp [h1]
  · exact sketchedAapTrajectory_add_eq_of_pos_of_apply_eq_zero (Nat.succ_pos k) hk d
/-- **Initial root stationarity.** If `T x₀ = 0`, `sketchedAapTrajectory` stays at `x₀`. -/
theorem sketchedAapTrajectory_eq_of_apply_eq_zero {T : EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    {m p : ℕ} {ω : ℝ} {M₁ : Matrix ℓ₁ n ℝ} {M₂ : ℕ → Matrix ℓ₂ ℓ₁ ℝ} {x₀ : EuclideanSpace ℝ n}
    (h0 : T x₀ = 0) (k : ℕ) : sketchedAapTrajectory T m p ω M₁ M₂ x₀ k = x₀ := by
  simpa using sketchedAapTrajectory_add_eq_of_apply_eq_zero (T := T) (m := m) (p := p) (ω := ω)
    (M₁ := M₁) (M₂ := M₂) (x₀ := x₀) (k := 0) (by simpa using h0) k
end SketchedAAPTrajectory

section SketchedAAPTrajectoryOneOne
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- With `M₁ = 1` and `M₂ = fun _ ↦ 1`, `sketchedAapTrajectory` coincides with `aapTrajectory`. -/
theorem sketchedAapTrajectory_one_one (T : EuclideanSpace ℝ n → EuclideanSpace ℝ n)
    (m p : ℕ) (ω : ℝ) (x₀ : EuclideanSpace ℝ n) (k : ℕ) :
    sketchedAapTrajectory T m p ω (1 : Matrix n n ℝ) (fun _ ↦ (1 : Matrix n n ℝ)) x₀ k =
      aapTrajectory T m p ω x₀ k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | _ | k <;> [simp; simp; skip]
    rw [sketchedAapTrajectory_succ_of_pos T m p ω _ _ x₀ (Nat.succ_pos k),
      aapTrajectory_succ_of_pos T m p ω x₀ (Nat.succ_pos k),
      ih (k + 1) (Nat.lt_succ_self (k + 1))]
    have h1 (j : Fin (min (k + 1) m)) := ih (k + 1 - min (k + 1) m + j.1 + 1) (by omega)
    have h0 (j : Fin (min (k + 1) m)) := ih (k + 1 - min (k + 1) m + j.1) (by omega)
    simp only [h1, h0, sketchedAapStep_one_one]
end SketchedAAPTrajectoryOneOne

/-! ### 2. Normwise Backward Error & Perturbed Secant Matrices -/

section BackwardError
open scoped Matrix.Norms.L2Operator
variable {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι] [DecidableEq ι]

/-- **Optimal normwise backward error of `andersonWeights`.** For `0 ≤ a`, `0 ≤ b`, and
`0 < a * ‖andersonWeights F f‖ + b`, `F.normwiseBackwardError f (andersonWeights F f) a b` is the
least `ε ≥ 0` admitting `(δF, δf)` with `(F + δF) α = f + δf`, `‖δF‖ ≤ ε * a`, `‖δf‖ ≤ ε * b`. -/
theorem isLeast_backwardError_andersonWeights (F : Matrix n ι ℝ) (f : EuclideanSpace ℝ n)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hδ : 0 < a * ‖andersonWeights F f‖ + b) :
    IsLeast
      {ε : ℝ | 0 ≤ ε ∧ ∃ (δF : Matrix n ι ℝ) (δf : EuclideanSpace ℝ n),
        (F + δF).toEuclideanLin (andersonWeights F f) = f + δf ∧ ‖δF‖ ≤ ε * a ∧ ‖δf‖ ≤ ε * b}
      (F.normwiseBackwardError f (andersonWeights F f) a b) :=
  F.isLeast_normwiseBackwardError f (andersonWeights F f) ha hb hδ
/-- Under `0 < a * ‖andersonWeights F f‖ + b`, the normwise backward error of `andersonWeights F f`
vanishes if and only if `f ∈ LinearMap.range F.toEuclideanLin`. -/
theorem normwiseBackwardError_andersonWeights_eq_zero_iff {F : Matrix n ι ℝ}
    {f : EuclideanSpace ℝ n} {a b : ℝ} (hδ : 0 < a * ‖andersonWeights F f‖ + b) :
    F.normwiseBackwardError f (andersonWeights F f) a b = 0 ↔
      f ∈ LinearMap.range F.toEuclideanLin := by
  rw [F.normwiseBackwardError_eq_zero_iff_of_pos hδ]
  exact ⟨fun h ↦ ⟨andersonWeights F f, h⟩, toEuclideanLin_andersonWeights_of_mem_range⟩
end BackwardError

section PerturbedSecantDefs
variable {n ι : Type*} [Fintype n] [DecidableEq n]

/-- Columnwise projected residual-increment matrix `[P_1 Δf^1, …, P_k Δf^k]` in `Matrix n ι ℝ`. -/
noncomputable def projectedColMatrix (P : ι → Matrix n n ℝ)
    (Δf : ι → EuclideanSpace ℝ n) : Matrix n ι ℝ :=
  colMatrix fun j ↦ (P j).toEuclideanLin (Δf j)
/-- Definitional formula for `Papers.arxiv_2505_08587.projectedColMatrix`. -/
theorem projectedColMatrix_def (P : ι → Matrix n n ℝ) (Δf : ι → EuclideanSpace ℝ n) :
    projectedColMatrix P Δf = colMatrix fun j ↦ (P j).toEuclideanLin (Δf j) := rfl
@[simp, grind =] theorem projectedColMatrix_apply (P : ι → Matrix n n ℝ)
    (Δf : ι → EuclideanSpace ℝ n) (i : n) (j : ι) :
    projectedColMatrix P Δf i j = (P j).toEuclideanLin (Δf j) i := rfl

/-- Left-hand residual-increment perturbation matrix `δF = -[(1 - P_1) Δf^1, …, (1 - P_k) Δf^k]`. -/
noncomputable def colPerturbationMatrix (P : ι → Matrix n n ℝ)
    (Δf : ι → EuclideanSpace ℝ n) : Matrix n ι ℝ :=
  -colMatrix fun j ↦ (1 - P j).toEuclideanLin (Δf j)
/-- Definitional formula for `Papers.arxiv_2505_08587.colPerturbationMatrix`. -/
theorem colPerturbationMatrix_def (P : ι → Matrix n n ℝ) (Δf : ι → EuclideanSpace ℝ n) :
    colPerturbationMatrix P Δf = -colMatrix fun j ↦ (1 - P j).toEuclideanLin (Δf j) := rfl
@[simp, grind =] theorem colPerturbationMatrix_apply (P : ι → Matrix n n ℝ)
    (Δf : ι → EuclideanSpace ℝ n) (i : n) (j : ι) :
    colPerturbationMatrix P Δf i j = -((1 - P j).toEuclideanLin (Δf j) i) := rfl

/-- Projected right-hand residual vector `P f` on `EuclideanSpace ℝ n`. -/
noncomputable def projectedResidualVec (P : Matrix n n ℝ)
    (f : EuclideanSpace ℝ n) : EuclideanSpace ℝ n := P.toEuclideanLin f
/-- Definitional formula for `Papers.arxiv_2505_08587.projectedResidualVec`. -/
theorem projectedResidualVec_def (P : Matrix n n ℝ) (f : EuclideanSpace ℝ n) :
    projectedResidualVec P f = P.toEuclideanLin f := rfl

/-- Right-hand residual perturbation vector `δf = -(1 - P) f`. -/
noncomputable def residualPerturbationVec (P : Matrix n n ℝ)
    (f : EuclideanSpace ℝ n) : EuclideanSpace ℝ n := -(1 - P).toEuclideanLin f
/-- Definitional formula for `Papers.arxiv_2505_08587.residualPerturbationVec`. -/
theorem residualPerturbationVec_def (P : Matrix n n ℝ) (f : EuclideanSpace ℝ n) :
    residualPerturbationVec P f = -(1 - P).toEuclideanLin f := rfl

@[simp, grind =] theorem projectedColMatrix_one (Δf : ι → EuclideanSpace ℝ n) :
    projectedColMatrix (1 : ι → Matrix n n ℝ) Δf = colMatrix Δf := by
  rw [projectedColMatrix_def]
  exact congrArg colMatrix (funext fun j ↦ by simp [Matrix.toEuclideanLin])
@[simp, grind =] theorem colPerturbationMatrix_one (Δf : ι → EuclideanSpace ℝ n) :
    colPerturbationMatrix (1 : ι → Matrix n n ℝ) Δf = 0 := by
  rw [colPerturbationMatrix_def]
  have h0 : (fun j : ι ↦ ((1 : Matrix n n ℝ) - (1 : ι → Matrix n n ℝ) j).toEuclideanLin
      (Δf j)) = 0 := funext fun j ↦ by simp
  rw [h0, colMatrix_zero, neg_zero]
/-- Constant operator `P₀` gives `projectedColMatrix (fun _ ↦ P₀) Δf = P₀ * colMatrix Δf`. -/
@[simp] theorem projectedColMatrix_const (P₀ : Matrix n n ℝ) (Δf : ι → EuclideanSpace ℝ n) :
    projectedColMatrix (fun _ ↦ P₀) Δf = P₀ * colMatrix Δf := by
  rw [projectedColMatrix_def, mul_colMatrix]
@[simp, grind =] theorem projectedResidualVec_one (f : EuclideanSpace ℝ n) :
    projectedResidualVec (1 : Matrix n n ℝ) f = f := by
  simp [projectedResidualVec_def, Matrix.toEuclideanLin]
@[simp, grind =] theorem projectedResidualVec_zero_right (P : Matrix n n ℝ) :
    projectedResidualVec P 0 = 0 := by simp [projectedResidualVec_def]
@[simp, grind =] theorem residualPerturbationVec_one (f : EuclideanSpace ℝ n) :
    residualPerturbationVec (1 : Matrix n n ℝ) f = 0 := by simp [residualPerturbationVec_def]
@[simp, grind =] theorem residualPerturbationVec_zero_right (P : Matrix n n ℝ) :
    residualPerturbationVec P 0 = 0 := by simp [residualPerturbationVec_def]
/-- **Perturbed secant matrix decomposition:** `colMatrix Δf + δF = projectedColMatrix P Δf`. -/
theorem colMatrix_add_colPerturbationMatrix (P : ι → Matrix n n ℝ)
    (Δf : ι → EuclideanSpace ℝ n) :
    colMatrix Δf + colPerturbationMatrix P Δf = projectedColMatrix P Δf := by
  rw [colPerturbationMatrix_def, projectedColMatrix_def, ← sub_eq_add_neg, ← colMatrix_fun_sub]
  refine congrArg colMatrix (funext fun j ↦ ?_)
  rw [map_sub, LinearMap.sub_apply]; simp [Matrix.toEuclideanLin]
/-- **Perturbed residual vector decomposition:** `f + δf = projectedResidualVec P f`. -/
theorem add_residualPerturbationVec (P : Matrix n n ℝ) (f : EuclideanSpace ℝ n) :
    f + residualPerturbationVec P f = projectedResidualVec P f := by
  rw [residualPerturbationVec_def, projectedResidualVec_def, map_sub, LinearMap.sub_apply]
  simp [Matrix.toEuclideanLin]
end PerturbedSecantDefs

section PerturbationNormAndBounds
variable {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι] [DecidableEq ι]

/-- Euclidean left-hand perturbation norm `δ^k = ‖(colPerturbationMatrix P Δf) α_hat‖₂`. -/
noncomputable def lhsPerturbationNorm (P : ι → Matrix n n ℝ)
    (Δf : ι → EuclideanSpace ℝ n) (α_hat : EuclideanSpace ℝ ι) : ℝ :=
  ‖(colPerturbationMatrix P Δf).toEuclideanLin α_hat‖
/-- Definitional formula for `Papers.arxiv_2505_08587.lhsPerturbationNorm`. -/
theorem lhsPerturbationNorm_def (P : ι → Matrix n n ℝ)
    (Δf : ι → EuclideanSpace ℝ n) (α_hat : EuclideanSpace ℝ ι) :
    lhsPerturbationNorm P Δf α_hat = ‖(colPerturbationMatrix P Δf).toEuclideanLin α_hat‖ := rfl
@[simp, grind =] theorem lhsPerturbationNorm_one (Δf : ι → EuclideanSpace ℝ n)
    (α_hat : EuclideanSpace ℝ ι) :
    lhsPerturbationNorm (1 : ι → Matrix n n ℝ) Δf α_hat = 0 := by simp [lhsPerturbationNorm_def]
@[simp, grind =] theorem lhsPerturbationNorm_zero_right (P : ι → Matrix n n ℝ)
    (Δf : ι → EuclideanSpace ℝ n) :
    lhsPerturbationNorm P Δf 0 = 0 := by simp [lhsPerturbationNorm_def]
@[simp] theorem lhsPerturbationNorm_nonneg (P : ι → Matrix n n ℝ) (Δf : ι → EuclideanSpace ℝ n)
    (α_hat : EuclideanSpace ℝ ι) :
    0 ≤ lhsPerturbationNorm P Δf α_hat := norm_nonneg _
/-- Unsigned column-matrix form of `lhsPerturbationNorm`. -/
theorem lhsPerturbationNorm_eq_norm_colMatrix (P : ι → Matrix n n ℝ)
    (Δf : ι → EuclideanSpace ℝ n) (α_hat : EuclideanSpace ℝ ι) :
    lhsPerturbationNorm P Δf α_hat =
      ‖(colMatrix fun j ↦ (1 - P j).toEuclideanLin (Δf j)).toEuclideanLin α_hat‖ := by
  rw [lhsPerturbationNorm_def, colPerturbationMatrix_def, map_neg, LinearMap.neg_apply, norm_neg]

/-- **Columnwise operator-norm bound:**
`lhsPerturbationNorm P Δf α_hat ≤ ∑ j, ‖α_hat‖ * ‖1 - P j‖_{2 → 2} * ‖Δf j‖`. -/
theorem lhsPerturbationNorm_le_sum_norm_Δf (P : ι → Matrix n n ℝ)
    (Δf : ι → EuclideanSpace ℝ n) (α_hat : EuclideanSpace ℝ ι) :
    lhsPerturbationNorm P Δf α_hat ≤
      ∑ j : ι, ‖α_hat‖ * ‖(1 - P j).toEuclideanLin.toContinuousLinearMap‖ * ‖Δf j‖ := by
  rw [lhsPerturbationNorm_eq_norm_colMatrix, colMatrix_toEuclideanLin_apply]
  calc ‖∑ j : ι, α_hat j • (1 - P j).toEuclideanLin (Δf j)‖
      ≤ ∑ j : ι, ‖α_hat j • (1 - P j).toEuclideanLin (Δf j)‖ := norm_sum_le _ _
    _ ≤ ∑ j : ι, ‖α_hat‖ * ‖(1 - P j).toEuclideanLin.toContinuousLinearMap‖ * ‖Δf j‖ := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [norm_smul, mul_assoc]
        have hcoord : ‖α_hat j‖ ≤ ‖α_hat‖ :=
          (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
            rw [EuclideanSpace.norm_sq_eq]
            exact Finset.single_le_sum (f := fun k : ι ↦ ‖α_hat k‖ ^ 2)
              (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
        exact mul_le_mul hcoord (((1 - P j).toEuclideanLin.toContinuousLinearMap).le_opNorm (Δf j))
          (norm_nonneg _) (norm_nonneg _)

/-- **Lipschitz secant bound on `lhsPerturbationNorm`** under `‖T x₁ - T x₂‖ ≤ L * ‖x₁ - x₂‖`. -/
theorem lhsPerturbationNorm_le_sum_of_lipschitz
    {T : EuclideanSpace ℝ n → EuclideanSpace ℝ n} {L : ℝ}
    (hL : ∀ x₁ x₂, ‖T x₁ - T x₂‖ ≤ L * ‖x₁ - x₂‖)
    (P : ι → Matrix n n ℝ) (x_next x_curr : ι → EuclideanSpace ℝ n)
    (α_hat : EuclideanSpace ℝ ι) :
    lhsPerturbationNorm P (fun j ↦ T (x_next j) - T (x_curr j)) α_hat ≤
      ∑ j : ι, L * ‖α_hat‖ * ‖(1 - P j).toEuclideanLin.toContinuousLinearMap‖ *
        ‖x_next j - x_curr j‖ := by
  refine le_trans (lhsPerturbationNorm_le_sum_norm_Δf P _ α_hat) (Finset.sum_le_sum fun j _ ↦ ?_)
  calc ‖α_hat‖ * ‖(1 - P j).toEuclideanLin.toContinuousLinearMap‖ * ‖T (x_next j) - T (x_curr j)‖
      ≤ ‖α_hat‖ * ‖(1 - P j).toEuclideanLin.toContinuousLinearMap‖ *
          (L * ‖x_next j - x_curr j‖) :=
        mul_le_mul_of_nonneg_left (hL (x_next j) (x_curr j)) (by positivity)
    _ = L * ‖α_hat‖ * ‖(1 - P j).toEuclideanLin.toContinuousLinearMap‖ *
          ‖x_next j - x_curr j‖ := by ring
/-- `LipschitzWith` specialization of `lhsPerturbationNorm_le_sum_of_lipschitz`. -/
theorem lhsPerturbationNorm_le_sum_of_lipschitzWith
    {T : EuclideanSpace ℝ n → EuclideanSpace ℝ n} {K : ℝ≥0} (hT : LipschitzWith K T)
    (P : ι → Matrix n n ℝ) (x_next x_curr : ι → EuclideanSpace ℝ n)
    (α_hat : EuclideanSpace ℝ ι) :
    lhsPerturbationNorm P (fun j ↦ T (x_next j) - T (x_curr j)) α_hat ≤
      ∑ j : ι, (K : ℝ) * ‖α_hat‖ * ‖(1 - P j).toEuclideanLin.toContinuousLinearMap‖ *
        ‖x_next j - x_curr j‖ :=
  lhsPerturbationNorm_le_sum_of_lipschitz hT.norm_sub_le P x_next x_curr α_hat
end PerturbationNormAndBounds

/-! ### 3. Thin QR Pseudoinverse, Weight Bound, and Adaptive Sketching Stability -/

section ThinQRPinv
private lemma toEuclideanLin_mul_apply {n r p : Type*} [Fintype r] [DecidableEq r] [Fintype p]
    [DecidableEq p] (A : Matrix n r ℝ) (B : Matrix r p ℝ) (x : EuclideanSpace ℝ p) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) :=
  WithLp.ofLp_injective 2 (by simp [Matrix.mulVec_mulVec])

/-- **Thin-QR Moore–Penrose pseudoinverse formula:** `Q.IsUnitaryCols → IsUnit R →
(Q * R).pinv = R⁻¹ * Qᵀ`. -/
theorem pinv_mul_of_isUnitaryCols_of_isUnit {n ι : Type*} [Fintype n] [Fintype ι] [DecidableEq ι]
    {Q : Matrix n ι ℝ} {R : Matrix ι ι ℝ} (hQ : Q.IsUnitaryCols) (hR : IsUnit R) :
    (Q * R).pinv = R⁻¹ * Qᵀ := by
  have hQQ : Qᵀ * Q = 1 := by
    simpa [Matrix.isUnitaryCols_iff, Matrix.conjTranspose_eq_transpose_of_trivial] using hQ
  have hdetR : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det R).mp hR
  have hRRinv : R * R⁻¹ = 1 := Matrix.mul_nonsing_inv R hdetR
  have hRinvR : R⁻¹ * R = 1 := Matrix.nonsing_inv_mul R hdetR
  rw [Matrix.pinv_eq_iff_isMoorePenroseInverse, Matrix.isMoorePenroseInverse_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc (Q * R) * (R⁻¹ * Qᵀ) * (Q * R) = Q * (R * R⁻¹) * (Qᵀ * Q) * R := by
          simp only [Matrix.mul_assoc]
      _ = Q * R := by rw [hRRinv, hQQ, Matrix.mul_one, Matrix.mul_one]
  · calc (R⁻¹ * Qᵀ) * (Q * R) * (R⁻¹ * Qᵀ) = R⁻¹ * (Qᵀ * Q) * (R * R⁻¹) * Qᵀ := by
          simp only [Matrix.mul_assoc]
      _ = R⁻¹ * Qᵀ := by rw [hQQ, hRRinv, Matrix.mul_one, Matrix.mul_one]
  · have hprod : (Q * R) * (R⁻¹ * Qᵀ) = Q * Qᵀ := by
      rw [Matrix.mul_assoc Q R, ← Matrix.mul_assoc R, hRRinv, Matrix.one_mul]
    rw [hprod, Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_mul, Matrix.transpose_transpose]
  · have hprod : (R⁻¹ * Qᵀ) * (Q * R) = 1 := by
      rw [Matrix.mul_assoc R⁻¹, ← Matrix.mul_assoc Qᵀ, hQQ, Matrix.one_mul, hRinvR]
    rw [hprod]; exact Matrix.isHermitian_one
/-- Every invertible `R : Matrix ι ι ℝ` on `[Nonempty ι]` satisfies `0 < R.minSingularValue`. -/
theorem minSingularValue_pos_of_isUnit {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {R : Matrix ι ι ℝ} (hR : IsUnit R) : 0 < R.minSingularValue := by
  rw [R.minSingularValue_pos_iff]
  refine ⟨‹Nonempty ι›, fun x y hxy ↦ ?_⟩
  have hmul := congrArg R⁻¹.toEuclideanLin hxy
  rw [← toEuclideanLin_mul_apply, ← toEuclideanLin_mul_apply,
    Matrix.nonsing_inv_mul R ((Matrix.isUnit_iff_isUnit_det R).mp hR)] at hmul
  simpa [Matrix.toEuclideanLin] using hmul
/-- If `Q : Matrix n ι ℝ` satisfies `Q.IsUnitaryCols`, `‖Qᵀ.toEuclideanLin v‖ ≤ ‖v‖`. -/
theorem norm_transpose_toEuclideanLin_le_of_isUnitaryCols {n ι : Type*} [Fintype n] [DecidableEq n]
    [Fintype ι] [DecidableEq ι] {Q : Matrix n ι ℝ} (hQ : Q.IsUnitaryCols)
    (v : EuclideanSpace ℝ n) : ‖Qᵀ.toEuclideanLin v‖ ≤ ‖v‖ := by
  have hQT : (Qᵀ)ᵀ.IsUnitaryCols := by rwa [Matrix.transpose_transpose]
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm_sq_eq_add_norm_sub_restrictionProj_sq hQT v]
  exact le_add_of_nonneg_right (sq_nonneg _)
end ThinQRPinv

section AdaptiveStabilityTheorem
variable {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι] [DecidableEq ι]

/-- **Perturbed Anderson weight bound from thin QR:** for `[Nonempty ι]`, `F_hat = Q_hat * R_hat`
(`Q_hat.IsUnitaryCols`, `IsUnit R_hat`), and `‖δf‖ ≤ ε * ‖f‖`,
`‖andersonWeights F_hat (f + δf)‖ ≤ (1 + ε) / R_hat.minSingularValue * ‖f‖`. -/
theorem norm_andersonWeights_qr_le [Nonempty ι] {F_hat Q_hat : Matrix n ι ℝ}
    {R_hat : Matrix ι ι ℝ} (hF : F_hat = Q_hat * R_hat) (hQ : Q_hat.IsUnitaryCols)
    (hR : IsUnit R_hat) {f δf : EuclideanSpace ℝ n} {ε : ℝ} (hδf : ‖δf‖ ≤ ε * ‖f‖) :
    ‖andersonWeights F_hat (f + δf)‖ ≤ (1 + ε) / R_hat.minSingularValue * ‖f‖ := by
  have hσ : 0 < R_hat.minSingularValue := minSingularValue_pos_of_isUnit hR
  have hσ_inv : 0 ≤ R_hat.minSingularValue⁻¹ := inv_nonneg.mpr hσ.le
  rw [andersonWeights_def, hF, pinv_mul_of_isUnitaryCols_of_isUnit hQ hR, toEuclideanLin_mul_apply]
  calc ‖R_hat⁻¹.toEuclideanLin (Q_hatᵀ.toEuclideanLin (f + δf))‖
      ≤ ‖R_hat⁻¹.toEuclideanLin.toContinuousLinearMap‖ * ‖Q_hatᵀ.toEuclideanLin (f + δf)‖ :=
        R_hat⁻¹.toEuclideanLin.toContinuousLinearMap.le_opNorm _
    _ ≤ R_hat.minSingularValue⁻¹ * ‖Q_hatᵀ.toEuclideanLin (f + δf)‖ :=
        mul_le_mul_of_nonneg_right (Matrix.opNorm_inv_le_inv_minSingularValue hR hσ)
          (norm_nonneg _)
    _ ≤ R_hat.minSingularValue⁻¹ * ‖f + δf‖ :=
        mul_le_mul_of_nonneg_left (norm_transpose_toEuclideanLin_le_of_isUnitaryCols hQ (f + δf))
          hσ_inv
    _ ≤ R_hat.minSingularValue⁻¹ * (‖f‖ + ‖δf‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le f δf) hσ_inv
    _ ≤ R_hat.minSingularValue⁻¹ * (‖f‖ + ε * ‖f‖) :=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl hδf) hσ_inv
    _ = (1 + ε) / R_hat.minSingularValue * ‖f‖ := by rw [div_eq_mul_inv]; ring

/-- **Thin-QR Lipschitz bound on `lhsPerturbationNorm`.** -/
theorem lhsPerturbationNorm_le_sum_qr [Nonempty ι] {T : EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    {L ε : ℝ} (hL0 : 0 ≤ L) (hL : ∀ x₁ x₂, ‖T x₁ - T x₂‖ ≤ L * ‖x₁ - x₂‖)
    {F_hat Q_hat : Matrix n ι ℝ} {R_hat : Matrix ι ι ℝ} (hF : F_hat = Q_hat * R_hat)
    (hQ : Q_hat.IsUnitaryCols) (hR : IsUnit R_hat) {f δf : EuclideanSpace ℝ n}
    (hδf : ‖δf‖ ≤ ε * ‖f‖) (P : ι → Matrix n n ℝ) (x_next x_curr : ι → EuclideanSpace ℝ n) :
    lhsPerturbationNorm P (fun j ↦ T (x_next j) - T (x_curr j)) (andersonWeights F_hat (f + δf)) ≤
      ∑ j : ι, L * (1 + ε) / R_hat.minSingularValue * ‖f‖ *
        ‖(1 - P j).toEuclideanLin.toContinuousLinearMap‖ * ‖x_next j - x_curr j‖ := by
  have hw := norm_andersonWeights_qr_le hF hQ hR hδf
  refine le_trans (lhsPerturbationNorm_le_sum_of_lipschitz hL P x_next x_curr _)
    (Finset.sum_le_sum fun j _ ↦ ?_)
  calc L * ‖andersonWeights F_hat (f + δf)‖ *
        ‖(1 - P j).toEuclideanLin.toContinuousLinearMap‖ * ‖x_next j - x_curr j‖
      ≤ L * ((1 + ε) / R_hat.minSingularValue * ‖f‖) *
          (‖(1 - P j).toEuclideanLin.toContinuousLinearMap‖ * ‖x_next j - x_curr j‖) := by
        rw [mul_assoc (L * _)]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw hL0) (by positivity)
    _ = L * (1 + ε) / R_hat.minSingularValue * ‖f‖ *
          ‖(1 - P j).toEuclideanLin.toContinuousLinearMap‖ * ‖x_next j - x_curr j‖ := by ring
/-- **Adaptive sketching stability (cleared-denominator finite-window form).** Holds on any finite
`ι` (including `IsEmpty ι`) for `0 ≤ L` and `∑ j : ι, η j = C` without sign conditions on `η`. -/
theorem lhsPerturbationNorm_le_of_qr_mul {T : EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    {L ε C : ℝ} {η : ι → ℝ} (hL0 : 0 ≤ L) (hC : ∑ j : ι, η j = C)
    (hL : ∀ x₁ x₂, ‖T x₁ - T x₂‖ ≤ L * ‖x₁ - x₂‖) {F_hat Q_hat : Matrix n ι ℝ}
    {R_hat : Matrix ι ι ℝ} (hF : F_hat = Q_hat * R_hat) (hQ : Q_hat.IsUnitaryCols)
    (hR : IsUnit R_hat) {f δf : EuclideanSpace ℝ n} (hδf : ‖δf‖ ≤ ε * ‖f‖)
    (P : ι → Matrix n n ℝ) (x_next x_curr : ι → EuclideanSpace ℝ n)
    (hstab : ∀ j : ι, ‖(1 - P j).toEuclideanLin.toContinuousLinearMap‖ *
      (L * ‖f‖ * ‖x_next j - x_curr j‖ * (1 + ε)) ≤ η j * R_hat.minSingularValue) :
    lhsPerturbationNorm P (fun j ↦ T (x_next j) - T (x_curr j))
      (andersonWeights F_hat (f + δf)) ≤ C := by
  rcases isEmpty_or_nonempty ι with _ | _
  · have hα : andersonWeights F_hat (f + δf) = 0 := Subsingleton.elim _ _
    rw [hα, lhsPerturbationNorm_zero_right, ← hC]; simp
  · have hσ : 0 < R_hat.minSingularValue := minSingularValue_pos_of_isUnit hR
    rw [← hC]
    refine le_trans (lhsPerturbationNorm_le_sum_qr hL0 hL hF hQ hR hδf P x_next x_curr)
      (Finset.sum_le_sum fun j _ ↦ ?_)
    have hrew : L * (1 + ε) / R_hat.minSingularValue * ‖f‖ *
        ‖(1 - P j).toEuclideanLin.toContinuousLinearMap‖ * ‖x_next j - x_curr j‖ =
      (‖(1 - P j).toEuclideanLin.toContinuousLinearMap‖ *
        (L * ‖f‖ * ‖x_next j - x_curr j‖ * (1 + ε))) / R_hat.minSingularValue := by ring
    exact hrew ▸ (div_le_iff₀ hσ).mpr (hstab j)
/-- **Adaptive sketching stability (guarded fraction form)** under `0 < L`, `0 < ε`, `f ≠ 0`, and
`∀ j, x_next j ≠ x_curr j`. -/
theorem lhsPerturbationNorm_le_of_qr_div {T : EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    {L ε C : ℝ} {η : ι → ℝ} (hL_pos : 0 < L) (hε_pos : 0 < ε) (hC : ∑ j : ι, η j = C)
    (hL : ∀ x₁ x₂, ‖T x₁ - T x₂‖ ≤ L * ‖x₁ - x₂‖) {F_hat Q_hat : Matrix n ι ℝ}
    {R_hat : Matrix ι ι ℝ} (hF : F_hat = Q_hat * R_hat) (hQ : Q_hat.IsUnitaryCols)
    (hR : IsUnit R_hat) {f δf : EuclideanSpace ℝ n} (hf : f ≠ 0) (hδf : ‖δf‖ ≤ ε * ‖f‖)
    (P : ι → Matrix n n ℝ) (x_next x_curr : ι → EuclideanSpace ℝ n)
    (hΔx : ∀ j : ι, x_next j ≠ x_curr j)
    (hstab : ∀ j : ι, ‖(1 - P j).toEuclideanLin.toContinuousLinearMap‖ ≤
      η j * (R_hat.minSingularValue / (L * ‖f‖ * ‖x_next j - x_curr j‖ * (1 + ε)))) :
    lhsPerturbationNorm P (fun j ↦ T (x_next j) - T (x_curr j))
      (andersonWeights F_hat (f + δf)) ≤ C := by
  refine lhsPerturbationNorm_le_of_qr_mul hL_pos.le hC hL hF hQ hR hδf P x_next x_curr fun j ↦ ?_
  have hf_pos : 0 < ‖f‖ := norm_pos_iff.mpr hf
  have hΔx_pos : 0 < ‖x_next j - x_curr j‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hΔx j))
  have hε1_pos : 0 < 1 + ε := by linarith
  have hden_pos : 0 < L * ‖f‖ * ‖x_next j - x_curr j‖ * (1 + ε) := by positivity
  exact (le_div_iff₀ hden_pos).mp (by simpa only [mul_div_assoc] using hstab j)
/-- **Adaptive sketching stability (infinite summable sequence form)** for nonnegative summable
`η : ℕ → ℝ` (`∀ j, 0 ≤ η j`, `Summable η`, `∑' j, η j = C`) along `idx : ι ↪ ℕ`. -/
theorem lhsPerturbationNorm_le_tsum_of_qr_div {T : EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    {L ε C : ℝ} {η : ℕ → ℝ} (hL_pos : 0 < L) (hε_pos : 0 < ε) (hη_nonneg : ∀ j, 0 ≤ η j)
    (hη_sum : Summable η) (hC : (∑' j, η j) = C) (idx : ι ↪ ℕ)
    (hL : ∀ x₁ x₂, ‖T x₁ - T x₂‖ ≤ L * ‖x₁ - x₂‖) {F_hat Q_hat : Matrix n ι ℝ}
    {R_hat : Matrix ι ι ℝ} (hF : F_hat = Q_hat * R_hat) (hQ : Q_hat.IsUnitaryCols)
    (hR : IsUnit R_hat) {f δf : EuclideanSpace ℝ n} (hf : f ≠ 0) (hδf : ‖δf‖ ≤ ε * ‖f‖)
    (P : ι → Matrix n n ℝ) (x_next x_curr : ι → EuclideanSpace ℝ n)
    (hΔx : ∀ j : ι, x_next j ≠ x_curr j)
    (hstab : ∀ j : ι, ‖(1 - P j).toEuclideanLin.toContinuousLinearMap‖ ≤
      η (idx j) * (R_hat.minSingularValue / (L * ‖f‖ * ‖x_next j - x_curr j‖ * (1 + ε)))) :
    lhsPerturbationNorm P (fun j ↦ T (x_next j) - T (x_curr j))
        (andersonWeights F_hat (f + δf)) ≤ ∑ j : ι, η (idx j) ∧
      lhsPerturbationNorm P (fun j ↦ T (x_next j) - T (x_curr j))
        (andersonWeights F_hat (f + δf)) ≤ C := by
  have hwin := lhsPerturbationNorm_le_of_qr_div hL_pos hε_pos rfl hL hF hQ hR hf hδf P x_next x_curr
    hΔx hstab
  refine ⟨hwin, hwin.trans ?_⟩
  rw [← hC, ← Finset.sum_map Finset.univ idx η]
  exact hη_sum.sum_le_tsum (Finset.univ.map idx) fun k _ ↦ hη_nonneg k
end AdaptiveStabilityTheorem

/-! ### 4. Signed-Series Counterexample & Joint Main-Theorem Witness on `EuclideanSpace ℝ (Fin
2)` -/

section FinTwoWitnesses
private def pythagVecFinTwo : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3, 4]
private def firstCoordProjFinTwo : Matrix (Fin 2) (Fin 2) ℝ := Matrix.rowBlockProj (Fin 2) {0}
private def unitColFinTwo : Matrix (Fin 2) (Fin 1) ℝ := colMatrix fun _ ↦ WithLp.toLp 2 ![1, 0]
private def scaleThreeFinOne : Matrix (Fin 1) (Fin 1) ℝ := (3 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)

private lemma norm_vec_fin_two_eq {a b c : ℝ} (hc : 0 ≤ c) (h : a ^ 2 + b ^ 2 = c ^ 2) :
    ‖(WithLp.toLp 2 ![a, b] : EuclideanSpace ℝ (Fin 2))‖ = c := by
  refine (sq_eq_sq₀ (norm_nonneg _) hc).mp ?_
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simpa [Real.norm_eq_abs, sq_abs] using h
private lemma norm_pythagVecFinTwo : ‖pythagVecFinTwo‖ = 5 :=
  norm_vec_fin_two_eq (by norm_num) (by norm_num)
private lemma pythagVecFinTwo_ne_zero : pythagVecFinTwo ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [norm_pythagVecFinTwo]; norm_num)
private lemma firstCoordProjFinTwo_ne_one : firstCoordProjFinTwo ≠ 1 := fun h ↦ by
  have h11 := congr_fun (congr_fun h 1) 1
  simp [firstCoordProjFinTwo, Matrix.rowBlockProj_apply] at h11
private lemma opNorm_one_sub_firstCoordProjFinTwo :
    ‖(1 - firstCoordProjFinTwo).toEuclideanLin.toContinuousLinearMap‖ = 1 := by
  have hM := norm_one_sub_restrictionProj_coordRestriction_fin_two
  have heq : restrictionProj (coordRestriction (Fin 2) (Matrix.singleRowEmbed 0)) =
      firstCoordProjFinTwo := by
    rw [restrictionProj_coordRestriction, Matrix.map_univ_singleRowEmbed, firstCoordProjFinTwo]
  simpa only [heq] using hM.2.2
private lemma firstCoordProjFinTwo_pythagVec :
    firstCoordProjFinTwo.toEuclideanLin pythagVecFinTwo = WithLp.toLp 2 ![3, 0] := by
  apply WithLp.ofLp_injective 2; ext i; fin_cases i <;>
    simp [firstCoordProjFinTwo, pythagVecFinTwo, Matrix.rowBlockProj_def, Matrix.toLpLin_apply,
      Matrix.mulVec_diagonal]
private lemma one_sub_firstCoordProjFinTwo_pythagVec :
    (1 - firstCoordProjFinTwo).toEuclideanLin pythagVecFinTwo = WithLp.toLp 2 ![0, 4] := by
  rw [map_sub, LinearMap.sub_apply, firstCoordProjFinTwo_pythagVec]
  apply WithLp.ofLp_injective 2; ext i; fin_cases i <;>
    simp [pythagVecFinTwo, Matrix.toEuclideanLin]
private lemma norm_residualPerturbationVec_pythagVec :
    ‖residualPerturbationVec firstCoordProjFinTwo pythagVecFinTwo‖ = 4 := by
  rw [residualPerturbationVec_def, norm_neg, one_sub_firstCoordProjFinTwo_pythagVec]
  exact norm_vec_fin_two_eq (by norm_num) (by norm_num)
private lemma isUnitaryCols_unitColFinTwo : unitColFinTwo.IsUnitaryCols := by
  rw [Matrix.isUnitaryCols_iff]; ext i j; fin_cases i; fin_cases j
  simp [unitColFinTwo, Matrix.mul_apply, Fin.sum_univ_two]
private lemma isUnit_scaleThreeFinOne : IsUnit scaleThreeFinOne := by
  let B : Matrix (Fin 1) (Fin 1) ℝ := (3⁻¹ : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)
  exact ⟨⟨scaleThreeFinOne, B,
    by ext i j; fin_cases i; fin_cases j; simp [scaleThreeFinOne, B],
    by ext i j; fin_cases i; fin_cases j; simp [scaleThreeFinOne, B]⟩, rfl⟩
private lemma projectedColMatrix_fin_two_eq_qr :
    projectedColMatrix (fun _ : Fin 1 ↦ firstCoordProjFinTwo) (fun _ : Fin 1 ↦ pythagVecFinTwo) =
      unitColFinTwo * scaleThreeFinOne := by
  ext i j; fin_cases j; fin_cases i <;>
    simp [firstCoordProjFinTwo_pythagVec, unitColFinTwo, scaleThreeFinOne, Matrix.mul_apply]

open scoped Matrix.Norms.L2Operator in
private lemma minSingularValue_scaleThreeFinOne : scaleThreeFinOne.minSingularValue = 3 := by
  rw [Matrix.minSingularValue_def, Fintype.card_fin, Nat.sub_self,
    ← Matrix.l2_opNorm_eq_singularValues_zero, Matrix.l2_opNorm_def]
  have hact (v : EuclideanSpace ℝ (Fin 1)) :
      scaleThreeFinOne.toEuclideanLin v = (3 : ℝ) • v := by
    simp [scaleThreeFinOne, Matrix.toEuclideanLin]
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v ↦ ?_) ?_
  · change ‖scaleThreeFinOne.toEuclideanLin v‖ ≤ 3 * ‖v‖
    rw [hact, norm_smul, Real.norm_of_nonneg (by norm_num)]
  · let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    have hle := scaleThreeFinOne.toEuclideanLin.toContinuousLinearMap.le_opNorm e₀
    change ‖scaleThreeFinOne.toEuclideanLin e₀‖ ≤ _ * ‖e₀‖ at hle
    have he₀ : ‖e₀‖ = 1 := by simp [e₀]
    rw [hact, norm_smul, Real.norm_of_nonneg (by norm_num), he₀, mul_one, mul_one] at hle
    exact hle

private lemma lhsPerturbationNorm_fin_two_eq_four :
    lhsPerturbationNorm (fun _ : Fin 1 ↦ firstCoordProjFinTwo) (fun _ : Fin 1 ↦ pythagVecFinTwo)
        (andersonWeights (unitColFinTwo * scaleThreeFinOne)
          (pythagVecFinTwo + residualPerturbationVec firstCoordProjFinTwo pythagVecFinTwo)) =
      4 := by
  have hinv : scaleThreeFinOne⁻¹ = (3⁻¹ : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) :=
    Matrix.inv_eq_right_inv (by ext i j; fin_cases i; fin_cases j; simp [scaleThreeFinOne])
  have hw : andersonWeights (unitColFinTwo * scaleThreeFinOne)
      (pythagVecFinTwo + residualPerturbationVec firstCoordProjFinTwo pythagVecFinTwo) =
      EuclideanSpace.single 0 1 := by
    rw [add_residualPerturbationVec, projectedResidualVec_def, firstCoordProjFinTwo_pythagVec,
      andersonWeights_def,
      pinv_mul_of_isUnitaryCols_of_isUnit isUnitaryCols_unitColFinTwo isUnit_scaleThreeFinOne, hinv]
    apply WithLp.ofLp_injective 2; ext j; fin_cases j
    simp [unitColFinTwo, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      EuclideanSpace.single]
  rw [hw, lhsPerturbationNorm_eq_norm_colMatrix, colMatrix_toEuclideanLin_single,
    one_sub_firstCoordProjFinTwo_pythagVec]
  exact norm_vec_fin_two_eq (by norm_num) (by norm_num)
private lemma rhs_perturbation_le_fin_two :
    ‖residualPerturbationVec firstCoordProjFinTwo pythagVecFinTwo‖ ≤ 1 * ‖pythagVecFinTwo‖ := by
  rw [norm_residualPerturbationVec_pythagVec, norm_pythagVecFinTwo]; norm_num
private lemma stab_hyp_fin_two {η : ℕ → ℝ} (hη0 : η 0 = 40) (j : Fin 1) :
    ‖(1 - firstCoordProjFinTwo).toEuclideanLin.toContinuousLinearMap‖ ≤
      η (Fin.valEmbedding j) * (scaleThreeFinOne.minSingularValue /
        (1 * ‖pythagVecFinTwo‖ * ‖pythagVecFinTwo - 0‖ * (1 + 1))) := by
  fin_cases j
  rw [opNorm_one_sub_firstCoordProjFinTwo, minSingularValue_scaleThreeFinOne, sub_zero,
    norm_pythagVecFinTwo]
  change (1 : ℝ) ≤ η 0 * (3 / (1 * 5 * 5 * (1 + 1))); rw [hη0]; norm_num

/-- **Counterexample to unguarded signed infinite-series stability on `EuclideanSpace ℝ (Fin 2)`.**
Omitting `∀ j, 0 ≤ η j` in `lhsPerturbationNorm_le_tsum_of_qr_div` allows `η 0 = 40`, `η 1 = -39`,
`η (j + 2) = 0` (`∑' j, η j = 1 = C > 0`) to satisfy all remaining hypotheses while producing
`lhsPerturbationNorm = 4 > 1 = C`. -/
theorem exists_unsigned_tsum_lhsPerturbationNorm_gt_fin_two :
    ∃ (T : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (L ε C : ℝ) (η : ℕ → ℝ)
      (P : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ) (x_next x_curr : Fin 1 → EuclideanSpace ℝ (Fin 2))
      (F_hat Q_hat : Matrix (Fin 2) (Fin 1) ℝ) (R_hat : Matrix (Fin 1) (Fin 1) ℝ)
      (f δf : EuclideanSpace ℝ (Fin 2)),
      0 < L ∧ 0 < ε ∧ 0 < C ∧ Summable η ∧ (∑' j, η j) = C ∧
      (∀ x₁ x₂, ‖T x₁ - T x₂‖ ≤ L * ‖x₁ - x₂‖) ∧
      F_hat = projectedColMatrix P (fun j ↦ T (x_next j) - T (x_curr j)) ∧
      F_hat = Q_hat * R_hat ∧ Q_hat.IsUnitaryCols ∧ IsUnit R_hat ∧ f ≠ 0 ∧
      (∀ j, x_next j ≠ x_curr j) ∧ δf = residualPerturbationVec (P 0) f ∧ ‖δf‖ ≤ ε * ‖f‖ ∧
      (∀ j : Fin 1, ‖(1 - P j).toEuclideanLin.toContinuousLinearMap‖ ≤ η (Fin.valEmbedding j) *
        (R_hat.minSingularValue / (L * ‖f‖ * ‖x_next j - x_curr j‖ * (1 + ε)))) ∧
      C < lhsPerturbationNorm P (fun j ↦ T (x_next j) - T (x_curr j))
            (andersonWeights F_hat (f + δf)) := by
  let η : ℕ → ℝ | 0 => 40 | 1 => -39 | _ + 2 => 0
  have hsupp : ∀ k ∉ ({0, 1} : Finset ℕ), η k = 0 := fun k hk ↦ by
    rcases k with _ | _ | k <;> [exact False.elim (hk (by simp));
      exact False.elim (hk (by simp)); rfl]
  have htsum : (∑' j, η j) = 1 := by
    rw [tsum_eq_sum hsupp, Finset.sum_pair zero_ne_one]; norm_num [η]
  refine ⟨id, 1, 1, 1, η, fun _ ↦ firstCoordProjFinTwo, fun _ ↦ pythagVecFinTwo, fun _ ↦ 0,
    unitColFinTwo * scaleThreeFinOne, unitColFinTwo, scaleThreeFinOne, pythagVecFinTwo,
    residualPerturbationVec firstCoordProjFinTwo pythagVecFinTwo, zero_lt_one, zero_lt_one,
    zero_lt_one, summable_of_ne_finset_zero hsupp, htsum, fun _ _ ↦ by simp,
    by simpa using projectedColMatrix_fin_two_eq_qr.symm, rfl, isUnitaryCols_unitColFinTwo,
    isUnit_scaleThreeFinOne, pythagVecFinTwo_ne_zero, fun _ ↦ pythagVecFinTwo_ne_zero, rfl,
    rhs_perturbation_le_fin_two, stab_hyp_fin_two rfl, ?_⟩
  simpa using (show (1 : ℝ) < 4 by norm_num).trans_eq lhsPerturbationNorm_fin_two_eq_four.symm

/-- **Joint non-vacuity witness on `EuclideanSpace ℝ (Fin 2)`** (`ι = Fin 1`, `P 0 ≠ 1`, `δf ≠ 0`)
satisfying all hypotheses of `lhsPerturbationNorm_le_tsum_of_qr_div` with `0 < δ^k ≤ C`. -/
theorem exists_joint_sketchingStability_witness_fin_two :
    ∃ (T : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (L ε C : ℝ) (η : ℕ → ℝ)
      (P : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ) (x_next x_curr : Fin 1 → EuclideanSpace ℝ (Fin 2))
      (F_hat Q_hat : Matrix (Fin 2) (Fin 1) ℝ) (R_hat : Matrix (Fin 1) (Fin 1) ℝ)
      (f δf : EuclideanSpace ℝ (Fin 2)),
      0 < L ∧ 0 < ε ∧ 0 < C ∧ (∀ j, 0 ≤ η j) ∧ Summable η ∧ (∑' j, η j) = C ∧ P 0 ≠ 1 ∧
      (∀ x₁ x₂, ‖T x₁ - T x₂‖ ≤ L * ‖x₁ - x₂‖) ∧
      F_hat = projectedColMatrix P (fun j ↦ T (x_next j) - T (x_curr j)) ∧
      F_hat = Q_hat * R_hat ∧ Q_hat.IsUnitaryCols ∧ IsUnit R_hat ∧ f ≠ 0 ∧
      (∀ j, x_next j ≠ x_curr j) ∧ δf = residualPerturbationVec (P 0) f ∧ δf ≠ 0 ∧
      ‖δf‖ ≤ ε * ‖f‖ ∧
      (∀ j : Fin 1, ‖(1 - P j).toEuclideanLin.toContinuousLinearMap‖ ≤ η (Fin.valEmbedding j) *
        (R_hat.minSingularValue / (L * ‖f‖ * ‖x_next j - x_curr j‖ * (1 + ε)))) ∧
      0 < lhsPerturbationNorm P (fun j ↦ T (x_next j) - T (x_curr j))
            (andersonWeights F_hat (f + δf)) ∧
      lhsPerturbationNorm P (fun j ↦ T (x_next j) - T (x_curr j))
            (andersonWeights F_hat (f + δf)) ≤ C := by
  let η : ℕ → ℝ | 0 => 40 | _ + 1 => 0
  have hη_nonneg : ∀ j, 0 ≤ η j := fun j ↦ by rcases j with _ | j <;> norm_num [η]
  have hsupp : ∀ k ∉ ({0} : Finset ℕ), η k = 0 := fun k hk ↦ by
    rcases k with _ | k <;> [exact False.elim (hk (by simp)); rfl]
  have hsum : Summable η := summable_of_ne_finset_zero hsupp
  have htsum : (∑' j, η j) = 40 := by rw [tsum_eq_sum hsupp, Finset.sum_singleton]
  have hδf_ne : residualPerturbationVec firstCoordProjFinTwo pythagVecFinTwo ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [norm_residualPerturbationVec_pythagVec]; norm_num)
  have hbound := (lhsPerturbationNorm_le_tsum_of_qr_div (T := id) (L := 1) (ε := 1) (C := 40)
    zero_lt_one zero_lt_one hη_nonneg hsum htsum Fin.valEmbedding (fun _ _ ↦ by simp) rfl
    isUnitaryCols_unitColFinTwo isUnit_scaleThreeFinOne pythagVecFinTwo_ne_zero
    rhs_perturbation_le_fin_two (fun _ ↦ firstCoordProjFinTwo) (fun _ ↦ pythagVecFinTwo)
    (fun _ ↦ 0) (fun _ ↦ pythagVecFinTwo_ne_zero) (stab_hyp_fin_two rfl)).2
  refine ⟨id, 1, 1, 40, η, fun _ ↦ firstCoordProjFinTwo, fun _ ↦ pythagVecFinTwo, fun _ ↦ 0,
    unitColFinTwo * scaleThreeFinOne, unitColFinTwo, scaleThreeFinOne, pythagVecFinTwo,
    residualPerturbationVec firstCoordProjFinTwo pythagVecFinTwo, zero_lt_one, zero_lt_one,
    by norm_num, hη_nonneg, hsum, htsum, firstCoordProjFinTwo_ne_one, fun _ _ ↦ by simp,
    by simpa using projectedColMatrix_fin_two_eq_qr.symm, rfl, isUnitaryCols_unitColFinTwo,
    isUnit_scaleThreeFinOne, pythagVecFinTwo_ne_zero, fun _ ↦ pythagVecFinTwo_ne_zero, rfl,
    hδf_ne, rhs_perturbation_le_fin_two, stab_hyp_fin_two rfl, ?_, hbound⟩
  simpa using (show (0 : ℝ) < 4 by norm_num).trans_eq lhsPerturbationNorm_fin_two_eq_four.symm
end FinTwoWitnesses

end Papers.arxiv_2505_08587
