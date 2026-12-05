module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ignacio Huerta, Pablo Monzón,
   "Detectability via observability in a nonuniform framework: dual relationship with
   controllability and stabilizability", arXiv:2508.09918v1, https://arxiv.org/abs/2508.09918.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_09918.Detectability
public import Papers.arxiv_2508_09918.Examples

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Counterexamples for Source Discrepancies and Intended-Domain Non-Vacuity Witnesses

Compiling counterexamples on genuine locally bounded measurable `Matrix (Fin n) (Fin m) ℝ`
systems satisfying all standing assumptions of `arXiv:2508.09918v1`, documenting each source
discrepancy repaired in this formalization, together with intended-domain non-vacuity witnesses
applying `theorem_9_nuco_implies_nued` and `theorem_10_nucc_stabilizability` to the non-UCO,
NUCO + NUBG system `(example4A, example4C)` from Section 4 and its dual.

## Main declarations

- **Erratum 1a (pointwise `σ₀(t)` breaks Lemma 1, Theorems 1–2, Theorem 7)**:
  `erratum1aA`, `erratum1aB`, `erratum_1a_pointwise_nucc_not_nonuniformKalman`.
- **Erratum 1b (pointwise `σ₀(t)` breaks Theorem 6)**:
  `erratum1bA`, `erratum1bC`, `erratum_1b_pointwise_nuco_dual_not_controllable`.
- **Erratum 1c (pointwise `σ₀(t)` breaks Theorem 9 even for `A = 1`)**:
  `erratum1cSupport`, `erratum1cA`, `erratum1cC`, `erratum_1c_pointwise_nuco_ubg_not_nued`.
- **Erratum 2 (half-line duality in Remark 5 requires backward windows)**:
  `erratum2A`, `erratum2C`, `erratum_2_halfline_dual_not_forward_nucc`.
- **Erratum 3 (Theorem 8 fails without `δ < β`)**:
  `erratum3V`, `erratum_3_weak_nues_not_adjoint_or_dual`.
- **Erratum 4a (negative Riccati solution destabilizes `A - B F`)**:
  `erratum4aA`, `erratum4aB`, `erratum4aNegRiccati`,
  `erratum_4a_negative_riccati_solution_destabilizes`.
- **Erratum 4b (Theorem 9 proof-sketch gap: uniform-`σ₀` NUCO on `ℝ` does not imply `(H1)`)**:
  `erratum4bPotential`, `erratum4bA`, `erratum4bC`, `erratum_4b_nuco_not_nubg`.
- **Erratum 5 (printed `-2 t²` observer gain in Example 5 / Sec. 6.3 Ex. 1 destabilizes)**:
  `example5LPrinted`, `erratum_5_example5_printed_observer_unstable`.
- **Intended-domain non-vacuity witnesses**:
  `nonvacuity_theorem_9_example4`, `nonvacuity_theorem_10_dual_example4`.

## Source correspondence

Documents verified counterexamples and repairs for `arXiv:2508.09918v1`:
- Errata 1a–1c: Definitions 5, 6, and 8, Lemma 1, Theorems 1, 2, 6, 7, 9.
- Erratum 2: Remark 5.
- Erratum 3: Definition 11 and Theorem 8.
- Errata 4a–4b: Equation (6.1), Theorem 10, and Theorem 9
  (`\label{ObsImplicaDetect}`, proof-sketch appeal at L2263).
- Erratum 5: Example 5 (Section 6.3, Example 1, L2410–2418).

## Formalization Notes

See `README.md#formalization-notes` for full discussion of each item proved here.
-/

public section

namespace Papers.arxiv_2508_09918

open Filter MeasureTheory Set intervalIntegral
open scoped InnerProductSpace Matrix MatrixOrder Matrix.Norms.L2Operator NNReal Topology

/-! ### 0. Scalar `1 × 1` Matrix Helpers -/

section ScalarHelpers

private lemma fin1_eq_smul_one (M : Matrix (Fin 1) (Fin 1) ℝ) :
    M = M 0 0 • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  ext i j; fin_cases i; fin_cases j; simp

private lemma norm_smul_one_fin1 (c : ℝ) : ‖c • (1 : Matrix (Fin 1) (Fin 1) ℝ)‖ = |c| := by
  refine le_antisymm ?_ ?_
  · rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg c) Matrix.l2_opNorm_one_le
  · have h0 := Matrix.norm_apply_le_l2_opNorm (c • (1 : Matrix (Fin 1) (Fin 1) ℝ)) 0 0
    rwa [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, Real.norm_eq_abs] at h0

private lemma smul_one_le_smul_one_fin1 {a b : ℝ} (hab : a ≤ b) :
    a • (1 : Matrix (Fin 1) (Fin 1) ℝ) ≤ b • (1 : Matrix (Fin 1) (Fin 1) ℝ) :=
  smul_le_smul_of_nonneg_right hab Matrix.PosSemidef.one.nonneg

private lemma smul_one_transpose_fin1 (c : ℝ) :
    (c • (1 : Matrix (Fin 1) (Fin 1) ℝ))ᵀ = c • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  rw [Matrix.transpose_smul, Matrix.transpose_one]

private lemma smul_one_mul_fin1 (a b : ℝ) :
    (a • (1 : Matrix (Fin 1) (Fin 1) ℝ)) * (b • (1 : Matrix (Fin 1) (Fin 1) ℝ)) =
      (a * b) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]

private lemma fin1_intervalIntegral_smul_one (f : ℝ → ℝ) (a b : ℝ) :
    (∫ s in a..b, f s • (1 : Matrix (Fin 1) (Fin 1) ℝ)) =
      (∫ s in a..b, f s) • (1 : Matrix (Fin 1) (Fin 1) ℝ) :=
  intervalIntegral.integral_smul_const f (1 : Matrix (Fin 1) (Fin 1) ℝ)

private lemma isLocallyBoundedMeasurable_indicator_one {S : Set ℝ} (hS : MeasurableSet S) :
    IsLocallyBoundedMeasurable (Set.indicator S (fun _ : ℝ ↦ (1 : ℝ))) := by
  refine isLocallyBoundedMeasurable_of_bounded
    (measurable_const.indicator hS).aestronglyMeasurable ⟨1, fun t ↦ ?_⟩
  rw [Real.norm_eq_abs]
  by_cases ht : t ∈ S <;> simp [ht]

private lemma isLocallyBoundedMeasurable_indicator_mat {S : Set ℝ} (hS : MeasurableSet S) :
    IsLocallyBoundedMeasurable
      (fun t : ℝ ↦ Set.indicator S (fun _ ↦ (1 : ℝ)) t • (1 : Matrix (Fin 1) (Fin 1) ℝ)) :=
  (isLocallyBoundedMeasurable_indicator_one hS).smul_fun (isLocallyBoundedMeasurable_const 1)

private lemma indicator_one_mul_self (S : Set ℝ) (s : ℝ) :
    Set.indicator S (fun _ ↦ (1 : ℝ)) s * Set.indicator S (fun _ ↦ (1 : ℝ)) s =
      Set.indicator S (fun _ ↦ (1 : ℝ)) s := by
  by_cases hs : s ∈ S <;> simp [hs]

private lemma transitionMatrix_eq_exp_sub_fin1 {A : ℝ → Matrix (Fin 1) (Fin 1) ℝ}
    (hA : IsLocallyBoundedMeasurable A) (g : ℝ → ℝ)
    (hg : ∀ r : ℝ, HasDerivAt g (A r 0 0) r) (t τ : ℝ) :
    transitionMatrix A t τ = Real.exp (g t - g τ) • 1 := by
  rw [fin1_eq_smul_one (transitionMatrix A t τ), transitionMatrix_fin_one_of_hasDerivAt hA hg t τ]

private lemma transitionMatrix_const_smul_one_fin1 (c t τ : ℝ) :
    transitionMatrix (fun _ : ℝ ↦ c • (1 : Matrix (Fin 1) (Fin 1) ℝ)) t τ =
      Real.exp (c * (t - τ)) • 1 := by
  rw [transitionMatrix_eq_exp_sub_fin1 (isLocallyBoundedMeasurable_const _) (fun u : ℝ ↦ c * u)
    (fun r ↦ by simpa [Matrix.smul_apply, Matrix.one_apply_eq] using (hasDerivAt_id r).const_mul c)
    t τ, ← mul_sub]

private lemma transitionMatrix_zero_fin1 (t τ : ℝ) :
    transitionMatrix (fun _ : ℝ ↦ (0 : Matrix (Fin 1) (Fin 1) ℝ)) t τ = 1 := by
  have h0 : (fun _ : ℝ ↦ (0 : Matrix (Fin 1) (Fin 1) ℝ)) = fun _ ↦ (0 : ℝ) • 1 :=
    funext fun _ ↦ (zero_smul ℝ _).symm
  rw [h0, transitionMatrix_const_smul_one_fin1]; simp

private lemma not_posDef_zero_fin1 : ¬ (0 : Matrix (Fin 1) (Fin 1) ℝ).PosDef := fun h ↦ by
  have hv : (![(1 : ℝ)] : Fin 1 → ℝ) ≠ 0 := fun heq ↦ by simpa using congrFun heq 0
  simpa using (Matrix.posDef_iff_dotProduct_mulVec.mp h).2 hv

end ScalarHelpers

/-! ### 1. Erratum 1a: Pointwise `σ₀(t)` Breaks Lemma 1 and Theorems 1, 2, 7 -/

section Erratum1a

/-- Plant matrix `A(t) = (4 t³) • 1` for Erratum 1a. -/
@[expose] def erratum1aA (t : ℝ) : Matrix (Fin 1) (Fin 1) ℝ := (4 * t ^ 3) • 1

/-- Definitional unfolding of `erratum1aA`. -/
theorem erratum1aA_def (t : ℝ) : erratum1aA t = (4 * t ^ 3) • 1 := rfl

/-- Input matrix `B(t) = exp(t⁴) • 1` for Erratum 1a. -/
@[expose] noncomputable def erratum1aB (t : ℝ) : Matrix (Fin 1) (Fin 1) ℝ :=
  Real.exp (t ^ 4) • 1

/-- Definitional unfolding of `erratum1aB`. -/
theorem erratum1aB_def (t : ℝ) : erratum1aB t = Real.exp (t ^ 4) • 1 := rfl

/-- `erratum1aA` is locally bounded measurable on `ℝ`. -/
theorem isLocallyBoundedMeasurable_erratum1aA : IsLocallyBoundedMeasurable erratum1aA :=
  isLocallyBoundedMeasurable_of_continuous
    ((continuous_const.mul (continuous_pow 3)).smul continuous_const)

/-- `erratum1aB` is locally bounded measurable on `ℝ`. -/
theorem isLocallyBoundedMeasurable_erratum1aB : IsLocallyBoundedMeasurable erratum1aB :=
  isLocallyBoundedMeasurable_of_continuous
    ((Real.continuous_exp.comp (continuous_pow 4)).smul continuous_const)

private lemma transitionMatrix_erratum1aA (t τ : ℝ) :
    transitionMatrix erratum1aA t τ = Real.exp (t ^ 4 - τ ^ 4) • 1 :=
  transitionMatrix_eq_exp_sub_fin1 isLocallyBoundedMeasurable_erratum1aA (fun u : ℝ ↦ u ^ 4)
    (fun r ↦ by simpa [erratum1aA_def, Matrix.smul_apply, Matrix.one_apply_eq] using
      hasDerivAt_pow 4 r) t τ

private lemma ctrlGramian_erratum1a (t σ : ℝ) :
    ctrlGramian erratum1aA erratum1aB t (t + σ) =
      (σ * Real.exp (2 * t ^ 4)) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  rw [ctrlGramian_def]
  have hcongr : (∫ s in t..(t + σ),
      transitionMatrix erratum1aA t s * erratum1aB s * (erratum1aB s)ᵀ *
        (transitionMatrix erratum1aA t s)ᵀ) =
      ∫ _ in t..(t + σ), Real.exp (2 * t ^ 4) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [transitionMatrix_erratum1aA, erratum1aB_def, smul_one_transpose_fin1,
      smul_one_transpose_fin1, smul_one_mul_fin1, smul_one_mul_fin1, smul_one_mul_fin1]
    congr 1; rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  rw [hcongr, intervalIntegral.integral_const, smul_smul, add_sub_cancel_left]

private lemma ctrlForwardGramian_erratum1a (t σ : ℝ) :
    ctrlForwardGramian erratum1aA erratum1aB t (t + σ) =
      (σ * Real.exp (2 * (t + σ) ^ 4)) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  rw [ctrlForwardGramian_def, transitionMatrix_erratum1aA, ctrlGramian_erratum1a,
    smul_one_transpose_fin1, smul_one_mul_fin1, smul_one_mul_fin1]
  congr 1
  calc Real.exp ((t + σ) ^ 4 - t ^ 4) * (σ * Real.exp (2 * t ^ 4)) *
        Real.exp ((t + σ) ^ 4 - t ^ 4)
      = σ * (Real.exp ((t + σ) ^ 4 - t ^ 4) * Real.exp (2 * t ^ 4) *
          Real.exp ((t + σ) ^ 4 - t ^ 4)) := by ring
    _ = σ * Real.exp (2 * (t + σ) ^ 4) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 2; ring

/-- **Erratum 1a (`arXiv:2508.09918v1`, Lemma 1, Theorems 1–2 & 7)**: the smooth `1 × 1` system
`A(t) = 4 t³`, `B(t) = exp(t⁴)` satisfies literal pointwise-`σ₀(t)` NUCC on both `ℝ` and
`[0, ∞)` (with `μ₀ = μ₁ = μ̃₀ = μ̃₁ = 0` and `σ₀(t) = |t| + 1`), yet fails `HasNonuniformKalmanOn`
on `[0, ∞)` and on `ℝ`. -/
theorem erratum_1a_pointwise_nucc_not_nonuniformKalman :
    IsLocallyBoundedMeasurable erratum1aA ∧ IsLocallyBoundedMeasurable erratum1aB ∧
      IsPointwiseNUCCOn erratum1aA erratum1aB univ ∧
      IsPointwiseNUCCOn erratum1aA erratum1aB (Ici 0) ∧
      ¬ HasNonuniformKalmanOn erratum1aA (Ici 0) ∧
      ¬ HasNonuniformKalmanOn erratum1aA univ := by
  have hpt : ∀ J : Set ℝ, IsPointwiseNUCCOn erratum1aA erratum1aB J := fun J ↦ by
    rw [isPointwiseNUCCOn_def]
    refine ⟨0, 0, 0, 0, le_rfl, le_rfl, le_rfl, le_rfl,
      fun σ ↦ max σ 1, fun σ ↦ max σ 1 * Real.exp (2 * σ ^ 4),
      fun σ ↦ max σ 1, fun σ ↦ max σ 1 * Real.exp (32 * σ ^ 4),
      fun σ _ ↦ lt_of_lt_of_le zero_lt_one (le_max_right _ _),
      fun σ _ ↦ mul_pos (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) (Real.exp_pos _),
      fun σ _ ↦ lt_of_lt_of_le zero_lt_one (le_max_right _ _),
      fun σ _ ↦ mul_pos (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) (Real.exp_pos _),
      fun t _ ↦ ⟨|t| + 1, by linarith [abs_nonneg t], fun σ hσ ↦ ?_⟩⟩
    have hσ1 : 1 ≤ σ := by linarith [abs_nonneg t]
    have ht2 : t ^ 2 ≤ σ ^ 2 :=
      (sq_abs t).symm ▸ pow_le_pow_left₀ (abs_nonneg t) (by linarith) 2
    have hts : |t + σ| ≤ 2 * σ :=
      (abs_add_le t σ).trans (by rw [abs_of_nonneg (by linarith : 0 ≤ σ)]; linarith)
    have hts2 : (t + σ) ^ 2 ≤ (2 * σ) ^ 2 :=
      (sq_abs (t + σ)).symm ▸ pow_le_pow_left₀ (abs_nonneg _) hts 2
    have ht4 : 2 * t ^ 4 ≤ 2 * σ ^ 4 := by nlinarith [sq_nonneg t, sq_nonneg σ]
    have hts4 : 2 * (t + σ) ^ 4 ≤ 32 * σ ^ 4 := by
      have h4 : (t + σ) ^ 4 ≤ (2 * σ) ^ 4 := by nlinarith [sq_nonneg (t + σ), sq_nonneg (2 * σ)]
      linarith [show (2 * σ) ^ 4 = 16 * σ ^ 4 by ring]
    simp only [mul_zero, zero_mul, Real.exp_zero, one_mul, max_eq_left hσ1, ctrlGramian_erratum1a,
      ctrlForwardGramian_erratum1a]
    refine ⟨smul_one_le_smul_one_fin1 (le_mul_of_one_le_right (by linarith)
        (Real.one_le_exp (by positivity))),
      smul_one_le_smul_one_fin1 (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ht4) (by linarith)),
      smul_one_le_smul_one_fin1 (le_mul_of_one_le_right (by linarith)
        (Real.one_le_exp (by positivity))),
      smul_one_le_smul_one_fin1 (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hts4)
        (by linarith))⟩
  have hnot_Ici : ¬ HasNonuniformKalmanOn erratum1aA (Ici 0) := by
    rw [hasNonuniformKalmanOn_def]
    rintro ⟨ν, _, α, hα_pos, _, hbd⟩
    have hα1 : 0 < α 1 := hα_pos 1 zero_le_one
    let R : ℝ := max 2 (ν + max 0 (Real.log (α 1)) + 1)
    have hR2 : 2 ≤ R := le_max_left _ _
    have hR_lg : ν + max 0 (Real.log (α 1)) + 1 ≤ R := le_max_right _ _
    have hstep := hbd (R + 1) (show (0 : ℝ) ≤ R + 1 by linarith) R (show (0 : ℝ) ≤ R by linarith)
    rw [transitionMatrix_erratum1aA, norm_smul_one_fin1, abs_of_pos (Real.exp_pos _),
      abs_of_nonneg (by linarith : 0 ≤ R),
      show |R + 1 - R| = 1 by rw [show R + 1 - R = 1 by ring, abs_one]] at hstep
    have hlog : (R + 1) ^ 4 - R ^ 4 ≤ ν * R + Real.log (α 1) :=
      Real.exp_le_exp.mp (hstep.trans_eq (by rw [Real.exp_add, Real.exp_log hα1]))
    have hlog_le : Real.log (α 1) ≤ max 0 (Real.log (α 1)) := le_max_right _ _
    have hmax_nn : 0 ≤ max 0 (Real.log (α 1)) := le_max_left _ _
    have hpoly : (R + 1) ^ 4 - R ^ 4 = 4 * R ^ 3 + 6 * R ^ 2 + 4 * R + 1 := by ring
    have hR3 : R ^ 2 ≤ R ^ 3 := by nlinarith
    have hRsq : (ν + max 0 (Real.log (α 1)) + 1) * R ≤ R ^ 2 := by nlinarith
    nlinarith
  have hnot_univ : ¬ HasNonuniformKalmanOn erratum1aA univ := fun h ↦ by
    apply hnot_Ici; rw [hasNonuniformKalmanOn_def] at h ⊢
    obtain ⟨ν, hν, α, hα_pos, hα_bdd, hbd⟩ := h
    exact ⟨ν, hν, α, hα_pos, hα_bdd, fun t _ τ _ ↦ hbd t trivial τ trivial⟩
  exact ⟨isLocallyBoundedMeasurable_erratum1aA, isLocallyBoundedMeasurable_erratum1aB,
    hpt univ, hpt (Ici 0), hnot_Ici, hnot_univ⟩

end Erratum1a

/-! ### 2. Erratum 1b: Pointwise `σ₀(t)` Breaks Theorem 6 (Dual Controllability) -/

section Erratum1b

/-- Zero plant matrix `A(t) = 0` for Erratum 1b. -/
@[expose] def erratum1bA (_ : ℝ) : Matrix (Fin 1) (Fin 1) ℝ := 0

/-- Definitional unfolding of `erratum1bA`. -/
theorem erratum1bA_def (t : ℝ) : erratum1bA t = 0 := rfl

/-- Step output matrix `C(t) = 1_{(0, ∞)}(t) • 1` for Erratum 1b. -/
@[expose] noncomputable def erratum1bC (t : ℝ) : Matrix (Fin 1) (Fin 1) ℝ :=
  Set.indicator (Ioi (0 : ℝ)) (fun _ ↦ (1 : ℝ)) t • 1

/-- Definitional unfolding of `erratum1bC`. -/
theorem erratum1bC_def (t : ℝ) :
    erratum1bC t = Set.indicator (Ioi (0 : ℝ)) (fun _ ↦ (1 : ℝ)) t • 1 := rfl

/-- `erratum1bA` is locally bounded measurable on `ℝ`. -/
theorem isLocallyBoundedMeasurable_erratum1bA : IsLocallyBoundedMeasurable erratum1bA :=
  isLocallyBoundedMeasurable_const 0

/-- `erratum1bC` is locally bounded measurable on `ℝ`. -/
theorem isLocallyBoundedMeasurable_erratum1bC : IsLocallyBoundedMeasurable erratum1bC :=
  isLocallyBoundedMeasurable_indicator_mat measurableSet_Ioi

private lemma obsGramian_erratum1b_eq (t σ : ℝ) :
    obsGramian erratum1bA erratum1bC t (t + σ) =
      (∫ s in t..(t + σ), Set.indicator (Ioi (0 : ℝ)) (fun _ ↦ (1 : ℝ)) s) •
        (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  rw [obsGramian_def, ← fin1_intervalIntegral_smul_one]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [show erratum1bA = fun _ : ℝ ↦ (0 : Matrix (Fin 1) (Fin 1) ℝ) from rfl,
    transitionMatrix_zero_fin1, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one,
    erratum1bC_def, smul_one_transpose_fin1, smul_one_mul_fin1, indicator_one_mul_self]

private lemma intervalIntegral_indicator_Ioi_bounds (t σ : ℝ) (hσ : 2 * |t| + 1 ≤ σ) :
    σ / 2 ≤ (∫ s in t..(t + σ), Set.indicator (Ioi (0 : ℝ)) (fun _ ↦ (1 : ℝ)) s) ∧
      (∫ s in t..(t + σ), Set.indicator (Ioi (0 : ℝ)) (fun _ ↦ (1 : ℝ)) s) ≤ σ := by
  have hσ_pos : 0 < σ := by linarith [abs_nonneg t]
  have hint : ∀ a b : ℝ, IntervalIntegrable
      (Set.indicator (Ioi (0 : ℝ)) (fun _ ↦ (1 : ℝ))) volume a b :=
    fun a b ↦ (isLocallyBoundedMeasurable_indicator_one measurableSet_Ioi).intervalIntegrable a b
  have hhi : (∫ s in t..(t + σ), Set.indicator (Ioi (0 : ℝ)) (fun _ ↦ (1 : ℝ)) s) ≤ σ := by
    calc (∫ s in t..(t + σ), Set.indicator (Ioi (0 : ℝ)) (fun _ ↦ (1 : ℝ)) s)
        ≤ ∫ _ in t..(t + σ), (1 : ℝ) := intervalIntegral.integral_mono_on (by linarith)
            (hint t (t + σ)) intervalIntegrable_const fun s _ ↦ by
              by_cases hs : (0 : ℝ) < s <;> simp [Set.mem_Ioi, hs]
      _ = σ := by simp
  have hlo : σ / 2 ≤ ∫ s in t..(t + σ), Set.indicator (Ioi (0 : ℝ)) (fun _ ↦ (1 : ℝ)) s := by
    let a : ℝ := max t 0
    have hatσ : a ≤ t + σ := max_le (by linarith) (by linarith [neg_abs_le t])
    have hsplit := (intervalIntegral.integral_add_adjacent_intervals
      (hint t a) (hint a (t + σ))).symm
    have h1_nn : 0 ≤ ∫ s in t..a, Set.indicator (Ioi (0 : ℝ)) (fun _ ↦ (1 : ℝ)) s :=
      intervalIntegral.integral_nonneg (le_max_left t 0) fun s _ ↦ by
        by_cases hs : (0 : ℝ) < s <;> simp [Set.mem_Ioi, hs]
    have h2_eq : (∫ s in a..(t + σ), Set.indicator (Ioi (0 : ℝ)) (fun _ ↦ (1 : ℝ)) s) =
        t + σ - a := by
      rw [intervalIntegral.integral_of_le hatσ]
      have hae : Set.indicator (Ioi (0 : ℝ)) (fun _ ↦ (1 : ℝ)) =ᵐ[volume.restrict (Ioc a (t + σ))]
          fun _ ↦ (1 : ℝ) :=
        (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun s hs ↦ by
          simp [Set.indicator_of_mem (mem_Ioi.mpr (lt_of_le_of_lt (le_max_right t 0) hs.1))])
      rw [MeasureTheory.integral_congr_ae hae, ← intervalIntegral.integral_of_le hatσ]; simp
    have hgap : σ / 2 ≤ t + σ - a := by
      rcases le_total 0 t with ht0 | ht0
      · rw [show a = t from max_eq_left ht0]; linarith
      · rw [show a = 0 from max_eq_right ht0]; rw [abs_of_nonpos ht0] at hσ; linarith
    linarith
  exact ⟨hlo, hhi⟩

/-- **Erratum 1b (`arXiv:2508.09918v1`, Theorem 6)**: the system `A(t) = 0`,
`C(t) = 1_{(0, ∞)}(t)` satisfies literal pointwise-`σ₀(t)` NUCO on `ℝ` (with `σ₀(t) = 2 |t| + 1`),
yet its dual `(dualA A, dualB C)` is not controllable at `t = 0` (since `dualB C s = 0` for all
`s ≥ 0`), and therefore fails both `IsPointwiseNUCCOn` and `IsNUCCOn` on `ℝ`. -/
theorem erratum_1b_pointwise_nuco_dual_not_controllable :
    IsLocallyBoundedMeasurable erratum1bA ∧ IsLocallyBoundedMeasurable erratum1bC ∧
      IsPointwiseNUCOOn erratum1bA erratum1bC univ ∧
      ¬ ControllableAt (dualA erratum1bA) (dualB erratum1bC) 0 ∧
      ¬ IsPointwiseNUCCOn (dualA erratum1bA) (dualB erratum1bC) univ ∧
      ¬ IsNUCCOn (dualA erratum1bA) (dualB erratum1bC) univ := by
  have hpt : IsPointwiseNUCOOn erratum1bA erratum1bC univ := by
    rw [isPointwiseNUCOOn_def]
    refine ⟨0, 0, 0, 0, le_rfl, le_rfl, le_rfl, le_rfl,
      fun σ ↦ max σ 1 / 2, fun σ ↦ max σ 1, fun σ ↦ max σ 1 / 2, fun σ ↦ max σ 1,
      fun σ _ ↦ half_pos (lt_of_lt_of_le zero_lt_one (le_max_right _ _)),
      fun σ _ ↦ lt_of_lt_of_le zero_lt_one (le_max_right _ _),
      fun σ _ ↦ half_pos (lt_of_lt_of_le zero_lt_one (le_max_right _ _)),
      fun σ _ ↦ lt_of_lt_of_le zero_lt_one (le_max_right _ _),
      fun t _ ↦ ⟨2 * |t| + 1, by linarith [abs_nonneg t], fun σ hσ ↦ ?_⟩⟩
    have hσ1 : 1 ≤ σ := by linarith [abs_nonneg t]
    have hb := intervalIntegral_indicator_Ioi_bounds t σ hσ
    have hN : obsBackwardGramian erratum1bA erratum1bC t (t + σ) =
        obsGramian erratum1bA erratum1bC t (t + σ) := by
      rw [obsBackwardGramian_def,
        show erratum1bA = fun _ : ℝ ↦ (0 : Matrix (Fin 1) (Fin 1) ℝ) from rfl,
        transitionMatrix_zero_fin1, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
    simp only [mul_zero, zero_mul, Real.exp_zero, one_mul, max_eq_left hσ1, hN,
      obsGramian_erratum1b_eq]
    exact ⟨smul_one_le_smul_one_fin1 hb.1, smul_one_le_smul_one_fin1 hb.2,
      smul_one_le_smul_one_fin1 hb.1, smul_one_le_smul_one_fin1 hb.2⟩
  have hnot_ctrl : ¬ ControllableAt (dualA erratum1bA) (dualB erratum1bC) 0 := by
    rw [controllableAt_iff_exists_posDef_ctrlGramian
      (isLocallyBoundedMeasurable_dualA isLocallyBoundedMeasurable_erratum1bA)
      (isLocallyBoundedMeasurable_dualB isLocallyBoundedMeasurable_erratum1bC) 0]
    rintro ⟨tf, htf, hpd⟩
    have hW0 : ctrlGramian (dualA erratum1bA) (dualB erratum1bC) 0 tf = 0 := by
      rw [ctrlGramian_def, intervalIntegral.integral_congr (g := fun _ ↦ 0) fun s hs ↦ by
        rw [uIcc_of_le htf.le] at hs
        have hnot : -s ∉ Ioi (0 : ℝ) := not_lt.mpr (neg_nonpos.mpr hs.1)
        simp [dualB_apply, erratum1bC_def, Set.indicator_of_notMem hnot],
        intervalIntegral.integral_zero]
    rw [hW0] at hpd; exact not_posDef_zero_fin1 hpd
  have hnot_pt : ¬ IsPointwiseNUCCOn (dualA erratum1bA) (dualB erratum1bC) univ := fun h ↦
    hnot_ctrl ((isCompletelyControllableOn_def _ _ _).mp
      (h.isCompletelyControllableOn
        (isLocallyBoundedMeasurable_dualA isLocallyBoundedMeasurable_erratum1bA)
        (isLocallyBoundedMeasurable_dualB isLocallyBoundedMeasurable_erratum1bC)) 0 trivial)
  exact ⟨isLocallyBoundedMeasurable_erratum1bA, isLocallyBoundedMeasurable_erratum1bC,
    hpt, hnot_ctrl, hnot_pt, fun h ↦ hnot_pt h.isPointwiseNUCCOn⟩

end Erratum1b

/-! ### 3. Erratum 1c: Pointwise `σ₀(t)` Breaks Theorem 9 Even for `A = 1` -/

section Erratum1c

/-- Support set `S = ⋃_{k ≥ 1} [k!, k! + 1]` of the sparse output bursts in Erratum 1c. -/
@[expose] def erratum1cSupport : Set ℝ :=
  ⋃ k : ℕ, ⋃ (_ : 1 ≤ k), Icc (Nat.factorial k : ℝ) ((Nat.factorial k : ℝ) + 1)

/-- Constant unstable plant `A(t) = 1` for Erratum 1c. -/
@[expose] def erratum1cA (_ : ℝ) : Matrix (Fin 1) (Fin 1) ℝ := 1

/-- Definitional unfolding of `erratum1cA`. -/
theorem erratum1cA_def (t : ℝ) : erratum1cA t = 1 := rfl

/-- Sparse burst output matrix `C(t) = 1_S(t) • 1` on `S = ⋃_{k ≥ 1} [k!, k! + 1]` (Erratum 1c). -/
@[expose] noncomputable def erratum1cC (t : ℝ) : Matrix (Fin 1) (Fin 1) ℝ :=
  Set.indicator erratum1cSupport (fun _ ↦ (1 : ℝ)) t • 1

/-- Definitional unfolding of `erratum1cC`. -/
theorem erratum1cC_def (t : ℝ) :
    erratum1cC t = Set.indicator erratum1cSupport (fun _ ↦ (1 : ℝ)) t • 1 := rfl

/-- `erratum1cA` is locally bounded measurable on `ℝ`. -/
theorem isLocallyBoundedMeasurable_erratum1cA : IsLocallyBoundedMeasurable erratum1cA :=
  isLocallyBoundedMeasurable_const 1

private lemma measurableSet_erratum1cSupport : MeasurableSet erratum1cSupport :=
  MeasurableSet.iUnion fun _ ↦ MeasurableSet.iUnion fun _ ↦ measurableSet_Icc

/-- `erratum1cC` is locally bounded measurable on `ℝ`. -/
theorem isLocallyBoundedMeasurable_erratum1cC : IsLocallyBoundedMeasurable erratum1cC :=
  isLocallyBoundedMeasurable_indicator_mat measurableSet_erratum1cSupport

private lemma transitionMatrix_erratum1cA (t τ : ℝ) :
    transitionMatrix erratum1cA t τ = Real.exp (t - τ) • 1 := by
  rw [show erratum1cA = fun _ : ℝ ↦ (1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) from
    funext fun _ ↦ by simp [erratum1cA_def], transitionMatrix_const_smul_one_fin1, one_mul]

private lemma erratum1c_disjoint_gap {k : ℕ} {s : ℝ}
    (hs1 : (Nat.factorial k : ℝ) + 1 < s) (hs2 : s < (Nat.factorial (k + 1) : ℝ)) :
    s ∉ erratum1cSupport := by
  simp only [erratum1cSupport, mem_iUnion, mem_Icc, not_exists]
  intro j _ hmem
  rcases le_or_gt j k with hjk | hkj
  · have : (Nat.factorial j : ℝ) ≤ (Nat.factorial k : ℝ) := by exact_mod_cast Nat.factorial_le hjk
    linarith [hmem.2]
  · have : (Nat.factorial (k + 1) : ℝ) ≤ (Nat.factorial j : ℝ) := by
      exact_mod_cast Nat.factorial_le hkj
    linarith [hmem.1]

private lemma erratum1c_obsGramian_bounds (t : ℝ) :
    ∃ σ₀ : ℝ, 0 < σ₀ ∧ ∀ σ ≥ σ₀,
      ((Real.exp 2 - 1) / 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ) ≤
        obsGramian erratum1cA erratum1cC t (t + σ) ∧
      obsGramian erratum1cA erratum1cC t (t + σ) ≤ ((Real.exp (2 * σ) - 1) / 2) • 1 ∧
      (Real.exp (-2 * σ) * ((Real.exp 2 - 1) / 2)) • 1 ≤
        obsBackwardGramian erratum1cA erratum1cC t (t + σ) ∧
      obsBackwardGramian erratum1cA erratum1cC t (t + σ) ≤ ((1 - Real.exp (-2 * σ)) / 2) • 1 := by
  obtain ⟨n, hn⟩ := exists_nat_gt t
  let k : ℕ := max n 1
  have hk : 1 ≤ k := le_max_right n 1
  let fk : ℝ := (Nat.factorial k : ℝ)
  have htk : t ≤ fk := by
    have hle : (n : ℝ) ≤ (Nat.factorial k : ℝ) := by
      exact_mod_cast (le_max_left n 1).trans (Nat.self_le_factorial k)
    linarith [show fk = (Nat.factorial k : ℝ) from rfl]
  refine ⟨fk - t + 1, by linarith, fun σ hσ ↦ ?_⟩
  let g : ℝ → ℝ := fun s ↦
    Real.exp (2 * (s - t)) * Set.indicator erratum1cSupport (fun _ ↦ (1 : ℝ)) s
  have hM_eq : obsGramian erratum1cA erratum1cC t (t + σ) =
      (∫ s in t..(t + σ), g s) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [obsGramian_def, ← fin1_intervalIntegral_smul_one]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [transitionMatrix_erratum1cA, erratum1cC_def, smul_one_transpose_fin1,
      smul_one_transpose_fin1, smul_one_mul_fin1, smul_one_mul_fin1, smul_one_mul_fin1]
    congr 1; dsimp only [g]
    calc Real.exp (s - t) * Set.indicator erratum1cSupport (fun _ ↦ (1 : ℝ)) s *
          Set.indicator erratum1cSupport (fun _ ↦ (1 : ℝ)) s * Real.exp (s - t)
        = (Real.exp (s - t) * Real.exp (s - t)) *
            (Set.indicator erratum1cSupport (fun _ ↦ (1 : ℝ)) s *
              Set.indicator erratum1cSupport (fun _ ↦ (1 : ℝ)) s) := by ring
      _ = Real.exp (2 * (s - t)) * Set.indicator erratum1cSupport (fun _ ↦ (1 : ℝ)) s := by
          rw [← Real.exp_add, indicator_one_mul_self, show s - t + (s - t) = 2 * (s - t) by ring]
  have hint_f : ∀ a b : ℝ, IntervalIntegrable g volume a b := fun a b ↦
    ((isLocallyBoundedMeasurable_of_continuous (by fun_prop : Continuous fun s ↦
      Real.exp (2 * (s - t)))).smul_fun
      (isLocallyBoundedMeasurable_indicator_one measurableSet_erratum1cSupport)).intervalIntegrable
      a b
  have hexp_int : ∀ a b : ℝ,
      (∫ s in a..b, Real.exp (2 * (s - t))) =
        (Real.exp (2 * (b - t)) - Real.exp (2 * (a - t))) / 2 := fun a b ↦ by
    have hd : ∀ s ∈ uIcc a b, HasDerivAt (fun u ↦ Real.exp (2 * (u - t)) / 2)
        (Real.exp (2 * (s - t))) s := fun s _ ↦ by
      have hlin : HasDerivAt (fun u ↦ 2 * (u - t)) 2 s := by
        simpa using ((hasDerivAt_id s).sub_const t).const_mul 2
      exact (((Real.hasDerivAt_exp _).comp s hlin).div_const 2).congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous fun s ↦ Real.exp (2 * (s - t))).intervalIntegrable a b), sub_div]
  have hM_hi : (∫ s in t..(t + σ), g s) ≤ (Real.exp (2 * σ) - 1) / 2 := by
    calc (∫ s in t..(t + σ), g s) ≤ ∫ s in t..(t + σ), Real.exp (2 * (s - t)) :=
          intervalIntegral.integral_mono_on (by linarith) (hint_f t (t + σ))
            ((by fun_prop : Continuous fun s ↦ Real.exp (2 * (s - t))).intervalIntegrable _ _)
            fun s _ ↦ by dsimp only [g]; by_cases hs : s ∈ erratum1cSupport <;>
              simp [hs, (Real.exp_pos _).le]
      _ = (Real.exp (2 * σ) - 1) / 2 := by rw [hexp_int]; simp [add_sub_cancel_left]
  have hM_lo : (Real.exp 2 - 1) / 2 ≤ ∫ s in t..(t + σ), g s := by
    have hnn : ∀ a b : ℝ, a ≤ b → 0 ≤ ∫ s in a..b, g s := fun a b hab ↦
      intervalIntegral.integral_nonneg hab fun s _ ↦ by
        dsimp only [g]; by_cases hs : s ∈ erratum1cSupport <;> simp [hs, (Real.exp_pos _).le]
    have hs1 := (intervalIntegral.integral_add_adjacent_intervals
      (hint_f t fk) (hint_f fk (t + σ))).symm
    have hs2 := (intervalIntegral.integral_add_adjacent_intervals
      (hint_f fk (fk + 1)) (hint_f (fk + 1) (t + σ))).symm
    have hmid : (∫ s in fk..(fk + 1), g s) =
        (Real.exp (2 * (fk + 1 - t)) - Real.exp (2 * (fk - t))) / 2 := by
      rw [intervalIntegral.integral_congr (g := fun s ↦ Real.exp (2 * (s - t))) fun s hs ↦ by
        rw [uIcc_of_le (by linarith)] at hs
        have hmem : s ∈ erratum1cSupport := by
          simp only [erratum1cSupport, mem_iUnion]; exact ⟨k, hk, hs⟩
        simp [g, Set.indicator_of_mem hmem], hexp_int]
    have hfac : Real.exp (2 * (fk + 1 - t)) - Real.exp (2 * (fk - t)) =
        Real.exp (2 * (fk - t)) * (Real.exp 2 - 1) := by
      rw [show 2 * (fk + 1 - t) = 2 * (fk - t) + 2 by ring, Real.exp_add]; ring
    have hge1 : 1 ≤ Real.exp (2 * (fk - t)) := Real.one_le_exp (by linarith)
    have he2 : 0 ≤ Real.exp 2 - 1 := sub_nonneg.mpr (Real.one_le_exp (by norm_num))
    have hdiff : (Real.exp 2 - 1) / 2 ≤
        (Real.exp (2 * (fk + 1 - t)) - Real.exp (2 * (fk - t))) / 2 := by rw [hfac]; nlinarith
    linarith [hnn t fk htk, hnn (fk + 1) (t + σ) (by linarith)]
  have hN_eq : obsBackwardGramian erratum1cA erratum1cC t (t + σ) =
      (Real.exp (-2 * σ) * ∫ s in t..(t + σ), g s) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [obsBackwardGramian_def, transitionMatrix_erratum1cA, hM_eq, smul_one_transpose_fin1,
      smul_one_mul_fin1, smul_one_mul_fin1]
    congr 1
    calc Real.exp (t - (t + σ)) * (∫ s in t..(t + σ), g s) * Real.exp (t - (t + σ))
        = (Real.exp (t - (t + σ)) * Real.exp (t - (t + σ))) * ∫ s in t..(t + σ), g s := by ring
      _ = Real.exp (-2 * σ) * ∫ s in t..(t + σ), g s := by rw [← Real.exp_add]; congr 2; ring
  have hN_hi_eq : Real.exp (-2 * σ) * ((Real.exp (2 * σ) - 1) / 2) =
      (1 - Real.exp (-2 * σ)) / 2 := by
    have he : Real.exp (-2 * σ) * Real.exp (2 * σ) = 1 := by
      rw [← Real.exp_add, show -2 * σ + 2 * σ = 0 by ring, Real.exp_zero]
    linarith [show Real.exp (-2 * σ) * ((Real.exp (2 * σ) - 1) / 2) =
      (Real.exp (-2 * σ) * Real.exp (2 * σ) - Real.exp (-2 * σ)) / 2 by ring]
  rw [hM_eq, hN_eq]
  exact ⟨smul_one_le_smul_one_fin1 hM_lo, smul_one_le_smul_one_fin1 hM_hi,
    smul_one_le_smul_one_fin1 (mul_le_mul_of_nonneg_left hM_lo (Real.exp_pos _).le),
    smul_one_le_smul_one_fin1 ((mul_le_mul_of_nonneg_left hM_hi (Real.exp_pos _).le).trans_eq
      hN_hi_eq)⟩

private lemma erratum1c_not_nued : ¬ IsNUED erratum1cA erratum1cC := by
  rw [isNUED_def]
  rintro ⟨L, hL, hNUES⟩
  obtain ⟨M, β, δ, hW⟩ := (isNUESForward_def _).mp hNUES
  obtain ⟨hM, hβ, _, hbd⟩ := (isNUESForwardWith_def _ _ _ _).mp hW
  have hV : IsLocallyBoundedMeasurable (fun t ↦ erratum1cA t - L t * erratum1cC t) :=
    isLocallyBoundedMeasurable_erratum1cA.sub
      (isLocallyBoundedMeasurable_mul hL isLocallyBoundedMeasurable_erratum1cC)
  obtain ⟨k, hk⟩ := exists_nat_gt (max 2 (2 * δ + Real.log M + 2))
  have hk2 : 2 ≤ k := by exact_mod_cast (lt_of_le_of_lt (le_max_left _ _) hk).le
  let s : ℝ := (Nat.factorial k : ℝ) + 1
  let t : ℝ := (Nat.factorial (k + 1) : ℝ)
  have hst : s < t := by
    have hfk : 2 ≤ Nat.factorial k := (by decide : 2 = Nat.factorial 2) ▸ Nat.factorial_le hk2
    have hfk1 : Nat.factorial (k + 1) = (k + 1) * Nat.factorial k := Nat.factorial_succ k
    have hcast : ((Nat.factorial k + 1 : ℕ) : ℝ) < (Nat.factorial (k + 1) : ℝ) := by
      exact_mod_cast (by nlinarith : Nat.factorial k + 1 < Nat.factorial (k + 1))
    simpa only [s, t, Nat.cast_add, Nat.cast_one] using hcast
  have hPhi_eq : transitionMatrix (fun r ↦ erratum1cA r - L r * erratum1cC r) t s =
      Real.exp (t - s) • 1 := by
    let Φ : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun r ↦ Real.exp (r - s) • 1
    have hsol : ∀ r ∈ Icc s t, Φ r = 1 + ∫ u in s..r,
        (erratum1cA u - L u * erratum1cC u) * Φ u := fun r hr ↦ by
      have hae : (fun u ↦ (erratum1cA u - L u * erratum1cC u) * Φ u) =ᵐ[volume.restrict (Ioc s r)]
          fun u ↦ Real.exp (u - s) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
        have hne_t : ∀ᵐ u ∂volume.restrict (Ioc s r), u ≠ t :=
          ae_restrict_of_ae (by rw [ae_iff]; simp)
        filter_upwards [ae_restrict_mem measurableSet_Ioc, hne_t] with u hu hut
        have hnot : u ∉ erratum1cSupport :=
          erratum1c_disjoint_gap hu.1 (lt_of_le_of_ne (hu.2.trans hr.2) hut)
        simp [erratum1cA_def, erratum1cC_def, Set.indicator_of_notMem hnot, Φ]
      rw [intervalIntegral.integral_of_le hr.1, MeasureTheory.integral_congr_ae hae,
        ← intervalIntegral.integral_of_le hr.1, fin1_intervalIntegral_smul_one]
      have hint : (∫ u in s..r, Real.exp (u - s)) = Real.exp (r - s) - 1 := by
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun v ↦ Real.exp (v - s))
          (fun u _ ↦ by simpa using ((hasDerivAt_id u).sub_const s).exp)
          ((by fun_prop : Continuous fun u ↦ Real.exp (u - s)).intervalIntegrable s r),
          sub_self, Real.exp_zero]
      rw [hint, sub_smul, one_smul, add_sub_cancel]
    exact (eq_transitionMatrix_of_eq_one_add_integral hV (left_mem_Icc.mpr hst.le)
      ((Real.continuous_exp.comp (continuous_id.sub continuous_const)).smul
        continuous_const).continuousOn hsol t (right_mem_Icc.mpr hst.le)).symm
  have hstep := hbd s t hst.le
  rw [hPhi_eq, norm_smul_one_fin1, abs_of_pos (Real.exp_pos _),
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ s)] at hstep
  have hMpos : 0 < M := by linarith
  have hlog : t - s ≤ Real.log M + δ * s - β * (t - s) :=
    Real.exp_le_exp.mp (hstep.trans_eq (by
      rw [show Real.log M + δ * s - β * (t - s) = (Real.log M + δ * s) + -β * (t - s) by ring,
        Real.exp_add, Real.exp_add, Real.exp_log hMpos]))
  have hfk_ge : (2 : ℝ) ≤ (Nat.factorial k : ℝ) := by
    exact_mod_cast ((by decide : 2 = Nat.factorial 2) ▸ Nat.factorial_le hk2)
  have hts_eq : t - s = (k : ℝ) * (Nat.factorial k : ℝ) - 1 := by
    dsimp only [t, s]; rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]; ring
  have hβ_term : 0 ≤ β * (t - s) := mul_nonneg hβ.le (sub_nonneg.mpr hst.le)
  have hk_gt : 2 * δ + Real.log M + 2 < (k : ℝ) := lt_of_le_of_lt (le_max_right _ _) hk
  have hs_le : s ≤ 2 * (Nat.factorial k : ℝ) := by dsimp only [s]; linarith
  have hlogM_le : Real.log M ≤ Real.log M * (Nat.factorial k : ℝ) := by
    nlinarith [Real.log_nonneg hM]
  nlinarith

/-- **Erratum 1c (`arXiv:2508.09918v1`, Theorem 9)**: even for the constant unstable scalar plant
`A(t) = 1` (which satisfies both UBG and NUBG on `ℝ`), the sparse burst output
`C(t) = 1_{⋃_{k ≥ 1} [k!, k! + 1]}(t)` satisfies literal pointwise-`σ₀(t)` NUCO on `ℝ`, yet
`(A, C)` is not NUED on `ℝ`. -/
theorem erratum_1c_pointwise_nuco_ubg_not_nued :
    IsLocallyBoundedMeasurable erratum1cA ∧ IsLocallyBoundedMeasurable erratum1cC ∧
      HasUBGOn erratum1cA univ ∧ HasNUBGOn erratum1cA univ ∧
      IsPointwiseNUCOOn erratum1cA erratum1cC univ ∧ ¬ IsNUED erratum1cA erratum1cC := by
  have hubg : HasUBGOn erratum1cA univ := by
    rw [hasUBGOn_def]
    refine ⟨1, zero_lt_one, 1, zero_lt_one, fun t _ τ _ ↦ ?_⟩
    rw [transitionMatrix_erratum1cA, norm_smul_one_fin1, abs_of_pos (Real.exp_pos _), one_mul,
      one_mul]
    exact Real.exp_le_exp.mpr (le_abs_self (t - τ))
  have hpt : IsPointwiseNUCOOn erratum1cA erratum1cC univ := by
    rw [isPointwiseNUCOOn_def]
    have he2 : 0 < (Real.exp 2 - 1) / 2 :=
      half_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr (by norm_num)))
    refine ⟨0, 0, 0, 0, le_rfl, le_rfl, le_rfl, le_rfl,
      fun _ ↦ (Real.exp 2 - 1) / 2, fun σ ↦ (Real.exp (2 * max σ 1) - 1) / 2,
      fun σ ↦ Real.exp (-2 * σ) * ((Real.exp 2 - 1) / 2),
      fun σ ↦ (1 - Real.exp (-2 * max σ 1)) / 2, fun _ _ ↦ he2,
      fun σ _ ↦ half_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr (by linarith [le_max_right σ 1]))),
      fun σ _ ↦ mul_pos (Real.exp_pos _) he2,
      fun σ _ ↦ half_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith [le_max_right σ 1]))),
      fun t _ ↦ ?_⟩
    obtain ⟨σ₀, _, hbd⟩ := erratum1c_obsGramian_bounds t
    refine ⟨max σ₀ 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun σ hσ ↦ ?_⟩
    simpa only [mul_zero, zero_mul, Real.exp_zero, one_mul,
      max_eq_left ((le_max_right _ _).trans hσ)] using hbd σ ((le_max_left _ _).trans hσ)
  exact ⟨isLocallyBoundedMeasurable_erratum1cA, isLocallyBoundedMeasurable_erratum1cC,
    hubg, hubg.hasNUBGOn, hpt, erratum1c_not_nued⟩

end Erratum1c

/-! ### 4. Erratum 2: Half-Line Duality in Remark 5 Maps to Backward NUCC -/

section Erratum2

/-- Zero plant matrix `A(t) = 0` for Erratum 2. -/
@[expose] def erratum2A (_ : ℝ) : Matrix (Fin 1) (Fin 1) ℝ := 0

/-- Definitional unfolding of `erratum2A`. -/
theorem erratum2A_def (t : ℝ) : erratum2A t = 0 := rfl

/-- Half-line output matrix `C(t) = 1_{[0, ∞)}(t) • 1` for Erratum 2. -/
@[expose] noncomputable def erratum2C (t : ℝ) : Matrix (Fin 1) (Fin 1) ℝ :=
  Set.indicator (Ici (0 : ℝ)) (fun _ ↦ (1 : ℝ)) t • 1

/-- Definitional unfolding of `erratum2C`. -/
theorem erratum2C_def (t : ℝ) :
    erratum2C t = Set.indicator (Ici (0 : ℝ)) (fun _ ↦ (1 : ℝ)) t • 1 := rfl

/-- `erratum2A` is locally bounded measurable on `ℝ`. -/
theorem isLocallyBoundedMeasurable_erratum2A : IsLocallyBoundedMeasurable erratum2A :=
  isLocallyBoundedMeasurable_const 0

/-- `erratum2C` is locally bounded measurable on `ℝ`. -/
theorem isLocallyBoundedMeasurable_erratum2C : IsLocallyBoundedMeasurable erratum2C :=
  isLocallyBoundedMeasurable_indicator_mat measurableSet_Ici

/-- **Erratum 2 (`arXiv:2508.09918v1`, Remark 5 `\label{relacionintervalos}`)**: for `A(t) = 0`,
`C(t) = 1_{[0, ∞)}(t)`, the system `(A, C)` is UCO and NUCO on `[0, ∞)`, yet its dual
`(dualA A, dualB C)` is not controllable at `0` (hence not forward-window `IsNUCCOn` on
`(-∞, 0]`); instead it satisfies backward-window `IsBackwardNUCCOn` on `(-∞, 0]`. -/
theorem erratum_2_halfline_dual_not_forward_nucc :
    IsLocallyBoundedMeasurable erratum2A ∧ IsLocallyBoundedMeasurable erratum2C ∧
      IsUCOOn erratum2A erratum2C (Ici 0) ∧
      IsNUCOOn erratum2A erratum2C (Ici 0) ∧
      ¬ ControllableAt (dualA erratum2A) (dualB erratum2C) 0 ∧
      ¬ IsNUCCOn (dualA erratum2A) (dualB erratum2C) (Iic 0) ∧
      IsBackwardNUCCOn (dualA erratum2A) (dualB erratum2C) (Iic 0) := by
  have hΦ2 : ∀ t τ : ℝ, transitionMatrix erratum2A t τ = 1 := transitionMatrix_zero_fin1
  have hM_eq : ∀ t ∈ Ici (0 : ℝ), obsGramian erratum2A erratum2C t (t + 1) = 1 := fun t ht ↦ by
    have ht0 : (0 : ℝ) ≤ t := ht
    rw [obsGramian_def, intervalIntegral.integral_congr (g := fun _ ↦ 1) fun s hs ↦ by
      rw [uIcc_of_le (by linarith)] at hs
      rw [hΦ2 s t, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one, erratum2C_def,
        Set.indicator_of_mem (mem_Ici.mpr (ht0.trans hs.1)), one_smul, Matrix.transpose_one,
        Matrix.one_mul],
      intervalIntegral.integral_const, add_sub_cancel_left, one_smul]
  have huco : IsUCOOn erratum2A erratum2C (Ici 0) := by
    rw [isUCOOn_def]
    refine ⟨1, zero_lt_one, 1, zero_lt_one, 1, zero_lt_one, 1, zero_lt_one, 1, zero_lt_one,
      fun t ht ↦ ?_⟩
    have hN : obsBackwardGramian erratum2A erratum2C t (t + 1) = 1 := by
      rw [obsBackwardGramian_def, hΦ2 t (t + 1), Matrix.transpose_one, Matrix.one_mul,
        Matrix.mul_one, hM_eq t ht]
    rw [hM_eq t ht, hN, one_smul]; exact ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩
  have hnuco : IsNUCOOn erratum2A erratum2C (Ici 0) :=
    huco.isNUCOOn isLocallyBoundedMeasurable_erratum2A isLocallyBoundedMeasurable_erratum2C
      (Or.inr (Or.inl ⟨0, rfl⟩))
  have hbwd : IsBackwardNUCCOn (dualA erratum2A) (dualB erratum2C) (Iic 0) := by
    simpa only [neg_zero] using
      (theorem_6_dual_halfline_iff_backward isLocallyBoundedMeasurable_erratum2A
        isLocallyBoundedMeasurable_erratum2C 0).mp hnuco
  have hnot_ctrl : ¬ ControllableAt (dualA erratum2A) (dualB erratum2C) 0 := by
    rw [controllableAt_iff_exists_posDef_ctrlGramian
      (isLocallyBoundedMeasurable_dualA isLocallyBoundedMeasurable_erratum2A)
      (isLocallyBoundedMeasurable_dualB isLocallyBoundedMeasurable_erratum2C) 0]
    rintro ⟨tf, htf, hpd⟩
    have hW0 : ctrlGramian (dualA erratum2A) (dualB erratum2C) 0 tf = 0 := by
      rw [ctrlGramian_def, intervalIntegral.integral_of_le htf.le]
      have hae : (fun s ↦ transitionMatrix (dualA erratum2A) 0 s * dualB erratum2C s *
          (dualB erratum2C s)ᵀ * (transitionMatrix (dualA erratum2A) 0 s)ᵀ) =ᵐ[
            volume.restrict (Ioc (0 : ℝ) tf)] fun _ ↦ (0 : Matrix (Fin 1) (Fin 1) ℝ) :=
        (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun s hs ↦ by
          have hnot : -s ∉ Ici (0 : ℝ) := not_le.mpr (neg_lt_zero.mpr hs.1)
          simp [dualB_apply, erratum2C_def, Set.indicator_of_notMem hnot])
      rw [MeasureTheory.integral_congr_ae hae, MeasureTheory.integral_zero]
    rw [hW0] at hpd; exact not_posDef_zero_fin1 hpd
  have hnot_nucc : ¬ IsNUCCOn (dualA erratum2A) (dualB erratum2C) (Iic 0) := fun h ↦
    hnot_ctrl ((isCompletelyControllableOn_def _ _ _).mp
      (h.isCompletelyControllableOn
        (isLocallyBoundedMeasurable_dualA isLocallyBoundedMeasurable_erratum2A)
        (isLocallyBoundedMeasurable_dualB isLocallyBoundedMeasurable_erratum2C))
      0 (mem_Iic.mpr le_rfl))
  exact ⟨isLocallyBoundedMeasurable_erratum2A, isLocallyBoundedMeasurable_erratum2C,
    huco, hnuco, hnot_ctrl, hnot_nucc, hbwd⟩

end Erratum2

/-! ### 5. Erratum 3: Theorem 8 Fails Without Strong NUES (`δ < β`) -/

section Erratum3

/-- Bounded smooth scalar system `V(t) = (-tanh t) • 1` for Erratum 3. -/
@[expose] noncomputable def erratum3V (t : ℝ) : Matrix (Fin 1) (Fin 1) ℝ := (-Real.tanh t) • 1

/-- Definitional unfolding of `erratum3V`. -/
theorem erratum3V_def (t : ℝ) : erratum3V t = (-Real.tanh t) • 1 := rfl

/-- `erratum3V` is locally bounded measurable on `ℝ`. -/
theorem isLocallyBoundedMeasurable_erratum3V : IsLocallyBoundedMeasurable erratum3V := by
  have hc : Continuous Real.tanh := by
    rw [show Real.tanh = fun x ↦ Real.sinh x / Real.cosh x from funext Real.tanh_eq_sinh_div_cosh]
    exact Real.continuous_sinh.div Real.continuous_cosh fun x ↦ (Real.cosh_pos x).ne'
  exact isLocallyBoundedMeasurable_of_continuous (hc.neg.smul continuous_const)

private lemma transitionMatrix_erratum3V (t s : ℝ) :
    transitionMatrix erratum3V t s = (Real.cosh s / Real.cosh t) • 1 := by
  have hg : ∀ r : ℝ, HasDerivAt (fun u : ℝ ↦ -Real.log (Real.cosh u)) (erratum3V r 0 0) r :=
    fun r ↦ ((Real.hasDerivAt_cosh r).log (Real.cosh_pos r).ne').neg.congr_deriv
      (by simp [erratum3V_def, Real.tanh_eq_sinh_div_cosh])
  rw [transitionMatrix_eq_exp_sub_fin1 isLocallyBoundedMeasurable_erratum3V _ hg t s]
  congr 1
  rw [show -Real.log (Real.cosh t) - -Real.log (Real.cosh s) =
      Real.log (Real.cosh s) - Real.log (Real.cosh t) by ring,
    Real.exp_sub, Real.exp_log (Real.cosh_pos s), Real.exp_log (Real.cosh_pos t)]

private lemma cosh_bounds_exp_abs (x : ℝ) :
    Real.exp |x| / 2 ≤ Real.cosh x ∧ Real.cosh x ≤ Real.exp |x| := by
  rw [Real.cosh_eq]
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
    have hle : Real.exp (-x) ≤ Real.exp x := Real.exp_le_exp.mpr (by linarith)
    exact ⟨by linarith [Real.exp_pos (-x)], by linarith⟩
  · rw [abs_of_nonpos hx]
    have hle : Real.exp x ≤ Real.exp (-x) := Real.exp_le_exp.mpr (by linarith)
    exact ⟨by linarith [Real.exp_pos x], by linarith⟩

private lemma not_cosh_le_mul_exp_neg {M β : ℝ} (hM : 1 ≤ M) (hβ : 0 < β)
    (h : ∀ n : ℕ, Real.cosh (-(n : ℝ)) ≤ M * Real.exp (-β * (n : ℝ))) : False := by
  obtain ⟨n, hn⟩ := exists_nat_gt (Real.log (2 * M) / β)
  have hstep := h n
  have hlo : Real.exp (n : ℝ) / 2 ≤ Real.cosh (-(n : ℝ)) := by
    simpa [abs_neg, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)] using
      (cosh_bounds_exp_abs (-(n : ℝ))).1
  have h1 : Real.exp (n : ℝ) ≤ Real.exp (Real.log (2 * M) + -β * (n : ℝ)) := by
    rw [Real.exp_add, Real.exp_log (by linarith : 0 < 2 * M)]; linarith
  have hlog : (n : ℝ) ≤ Real.log (2 * M) - β * (n : ℝ) := by linarith [Real.exp_le_exp.mp h1]
  have hmul : Real.log (2 * M) < (n : ℝ) * β := (div_lt_iff₀ hβ).mp hn
  linarith [Nat.cast_nonneg (α := ℝ) n]

/-- **Erratum 3 (`arXiv:2508.09918v1`, Theorem 8 `\label{EstabilidadOriginalAdjunto}`)**: the
globally bounded smooth system `V(t) = -tanh(t)` satisfies weak forward NUES with
`(M, β, δ) = (2, 1, 2)` (so `δ ≥ β`), yet neither `adjointA V` is backward NUES nor `dualA V` is
forward NUES. -/
theorem erratum_3_weak_nues_not_adjoint_or_dual :
    IsLocallyBoundedMeasurable erratum3V ∧
      IsNUESForwardWith erratum3V 2 1 2 ∧
      IsNUESForward erratum3V ∧
      ¬ IsNUESBackward (adjointA erratum3V) ∧
      ¬ IsNUESForward (dualA erratum3V) := by
  have hfwd : IsNUESForwardWith erratum3V 2 1 2 := by
    rw [isNUESForwardWith_def]
    refine ⟨by norm_num, zero_lt_one, by norm_num, fun s t hst ↦ ?_⟩
    rw [transitionMatrix_erratum3V, norm_smul_one_fin1,
      abs_of_pos (div_pos (Real.cosh_pos s) (Real.cosh_pos t))]
    have hdiv : Real.cosh s / Real.cosh t ≤ 2 * Real.exp (|s| - |t|) := by
      rw [div_le_iff₀ (Real.cosh_pos t)]
      calc Real.cosh s ≤ Real.exp |s| := (cosh_bounds_exp_abs s).2
        _ = 2 * Real.exp (|s| - |t|) * (Real.exp |t| / 2) := by
            rw [Real.exp_sub]; field_simp [(Real.exp_pos |t|).ne']
        _ ≤ 2 * Real.exp (|s| - |t|) * Real.cosh t :=
            mul_le_mul_of_nonneg_left (cosh_bounds_exp_abs t).1 (by positivity)
    have hexp : |s| - |t| ≤ 2 * |s| + -1 * (t - s) := by
      linarith [le_abs_self t, neg_abs_le s]
    calc Real.cosh s / Real.cosh t ≤ 2 * Real.exp (|s| - |t|) := hdiv
      _ ≤ 2 * Real.exp (2 * |s| + -1 * (t - s)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (by norm_num)
      _ = 2 * Real.exp (2 * |s|) * Real.exp (-1 * (t - s)) := by rw [Real.exp_add, mul_assoc]
  have hnot_adj : ¬ IsNUESBackward (adjointA erratum3V) := by
    rw [isNUESBackward_def]
    rintro ⟨M, β, _, hW⟩
    obtain ⟨hM, hβ, _, hbd⟩ := (isNUESBackwardWith_def _ _ _ _).mp hW
    refine not_cosh_le_mul_exp_neg hM hβ fun n ↦ ?_
    have hstep := hbd 0 (-(n : ℝ)) (by linarith [Nat.cast_nonneg (α := ℝ) n])
    rw [norm_transitionMatrix_adjoint isLocallyBoundedMeasurable_erratum3V,
      transitionMatrix_erratum3V, norm_smul_one_fin1,
      abs_of_pos (div_pos (Real.cosh_pos _) (Real.cosh_pos 0)), Real.cosh_zero, div_one,
      abs_zero, mul_zero, Real.exp_zero, mul_one, sub_zero, mul_neg, ← neg_mul] at hstep
    exact hstep
  have hnot_dual : ¬ IsNUESForward (dualA erratum3V) := by
    rw [isNUESForward_def]
    rintro ⟨M, β, _, hW⟩
    obtain ⟨hM, hβ, _, hbd⟩ := (isNUESForwardWith_def _ _ _ _).mp hW
    refine not_cosh_le_mul_exp_neg hM hβ fun n ↦ ?_
    have hstep := hbd 0 (n : ℝ) (Nat.cast_nonneg n)
    rw [norm_transitionMatrix_dual isLocallyBoundedMeasurable_erratum3V,
      transitionMatrix_erratum3V, norm_smul_one_fin1,
      abs_of_pos (div_pos (Real.cosh_pos _) (Real.cosh_pos _)), neg_zero, Real.cosh_zero,
      div_one, abs_zero, mul_zero, Real.exp_zero, mul_one, sub_zero] at hstep
    exact hstep
  exact ⟨isLocallyBoundedMeasurable_erratum3V, hfwd,
    (isNUESForward_def _).mpr ⟨2, 1, 2, hfwd⟩, hnot_adj, hnot_dual⟩

end Erratum3

/-! ### 6. Erratum 4a: Negative Riccati Solution Destabilizes `A - B F` -/

section Erratum4a

/-- Zero plant matrix `A(t) = 0` for Erratum 4a. -/
@[expose] def erratum4aA (_ : ℝ) : Matrix (Fin 1) (Fin 1) ℝ := 0

/-- Definitional unfolding of `erratum4aA`. -/
theorem erratum4aA_def (t : ℝ) : erratum4aA t = 0 := rfl

/-- Unit input matrix `B(t) = 1` for Erratum 4a. -/
@[expose] def erratum4aB (_ : ℝ) : Matrix (Fin 1) (Fin 1) ℝ := 1

/-- Definitional unfolding of `erratum4aB`. -/
theorem erratum4aB_def (t : ℝ) : erratum4aB t = 1 := rfl

/-- Constant negative-definite equilibrium `S_neg(t) = (ℒ - √(ℒ² + 1)) • 1` of the shifted
differential Riccati equation (6.1) for `(A, B) = (0, 1)`. -/
@[expose] noncomputable def erratum4aNegRiccati (ℒ : ℝ) (_ : ℝ) : Matrix (Fin 1) (Fin 1) ℝ :=
  (ℒ - Real.sqrt (ℒ ^ 2 + 1)) • 1

/-- Definitional unfolding of `erratum4aNegRiccati`. -/
theorem erratum4aNegRiccati_def (ℒ t : ℝ) :
    erratum4aNegRiccati ℒ t = (ℒ - Real.sqrt (ℒ ^ 2 + 1)) • 1 := rfl

/-- **Erratum 4a (`arXiv:2508.09918v1`, Theorem 10 `\label{T2}` & Eq. (6.1) `\label{ER}`)**: for
`A = 0`, `B = 1` (which satisfies local bounded measurability, `HasNUBGOn`, and `IsNUCCOn`) and
any `ℒ > 0`, the constant matrix `S_neg(t) = (ℒ - √(ℒ² + 1)) • 1` is a symmetric global solution
of the Riccati equation (6.1), fails positive semidefiniteness, and its feedback
`F(t) = (1/2) B(t)ᵀ S_neg(t)` yields an exponentially unstable closed-loop system `A - B F` (not
NUES forward). -/
theorem erratum_4a_negative_riccati_solution_destabilizes (ℒ : ℝ) (hℒ : 0 < ℒ) :
    IsLocallyBoundedMeasurable erratum4aA ∧ IsLocallyBoundedMeasurable erratum4aB ∧
      HasNUBGOn erratum4aA univ ∧ IsNUCCOn erratum4aA erratum4aB univ ∧
      IsRiccatiSolution erratum4aA erratum4aB ℒ (erratum4aNegRiccati ℒ) ∧
      (∀ t : ℝ, (erratum4aNegRiccati ℒ t)ᵀ = erratum4aNegRiccati ℒ t) ∧
      ¬ (erratum4aNegRiccati ℒ 0).PosSemidef ∧
      ¬ IsNUESForward (fun t ↦ erratum4aA t -
        erratum4aB t * ((1 / 2 : ℝ) • ((erratum4aB t)ᵀ * erratum4aNegRiccati ℒ t))) := by
  have hA_loc : IsLocallyBoundedMeasurable erratum4aA := isLocallyBoundedMeasurable_const 0
  have hB_loc : IsLocallyBoundedMeasurable erratum4aB := isLocallyBoundedMeasurable_const 1
  have hnubg : HasNUBGOn erratum4aA univ := by
    rw [hasNUBGOn_def]
    refine ⟨1, 1, 1, zero_lt_one, zero_lt_one, zero_lt_one, fun t _ τ _ ↦ ?_⟩
    rw [show erratum4aA = fun _ : ℝ ↦ (0 : Matrix (Fin 1) (Fin 1) ℝ) from rfl,
      transitionMatrix_zero_fin1, show (1 : Matrix (Fin 1) (Fin 1) ℝ) = (1 : ℝ) • 1 from
        (one_smul ℝ _).symm, norm_smul_one_fin1, abs_one, one_mul, ← Real.exp_add]
    exact Real.one_le_exp (by positivity)
  have hnucc : IsNUCCOn erratum4aA erratum4aB univ := by
    rw [isNUCCOn_def]
    refine ⟨0, 0, 0, 0, le_rfl, le_rfl, le_rfl, le_rfl,
      fun σ ↦ max σ 1, fun σ ↦ max σ 1, fun σ ↦ max σ 1, fun σ ↦ max σ 1,
      fun σ _ ↦ lt_of_lt_of_le zero_lt_one (le_max_right _ _),
      fun σ _ ↦ lt_of_lt_of_le zero_lt_one (le_max_right _ _),
      fun σ _ ↦ lt_of_lt_of_le zero_lt_one (le_max_right _ _),
      fun σ _ ↦ lt_of_lt_of_le zero_lt_one (le_max_right _ _),
      1, zero_lt_one, fun t _ σ hσ ↦ ?_⟩
    have hW : ctrlGramian erratum4aA erratum4aB t (t + σ) = σ • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      rw [ctrlGramian_def,
        intervalIntegral.integral_congr (g := fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) fun s _ ↦ by
          rw [show erratum4aA = fun _ : ℝ ↦ (0 : Matrix (Fin 1) (Fin 1) ℝ) from rfl,
            transitionMatrix_zero_fin1, erratum4aB_def]; simp,
        intervalIntegral.integral_const, add_sub_cancel_left]
    have hK : ctrlForwardGramian erratum4aA erratum4aB t (t + σ) =
        σ • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      rw [ctrlForwardGramian_def, hW,
        show erratum4aA = fun _ : ℝ ↦ (0 : Matrix (Fin 1) (Fin 1) ℝ) from rfl,
        transitionMatrix_zero_fin1, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
    simp only [mul_zero, zero_mul, Real.exp_zero, one_mul, hW, hK, max_eq_left hσ]
    exact ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩
  let c : ℝ := ℒ - Real.sqrt (ℒ ^ 2 + 1)
  have hsq : Real.sqrt (ℒ ^ 2 + 1) ^ 2 = ℒ ^ 2 + 1 := Real.sq_sqrt (by positivity)
  have hroot : 2 * ℒ * c - c ^ 2 + 1 = 0 := by dsimp only [c]; nlinarith
  have hc_neg : c < 0 := by
    have hlt : ℒ < Real.sqrt (ℒ ^ 2 + 1) := by
      simpa only [Real.sqrt_sq hℒ.le] using Real.sqrt_lt_sqrt (sq_nonneg ℒ) (lt_add_one (ℒ ^ 2))
    linarith
  have hric : IsRiccatiSolution erratum4aA erratum4aB ℒ (erratum4aNegRiccati ℒ) := by
    rw [isRiccatiSolution_def]
    intro a b _; rw [isRiccatiSolutionOn_def]
    refine ⟨continuousOn_const, fun t _ ↦ ?_⟩
    have hrhs0 : ∀ s : ℝ, riccatiRHS erratum4aA erratum4aB ℒ s (erratum4aNegRiccati ℒ s) = 0 :=
      fun s ↦ by
        rw [riccatiRHS_apply, erratum4aA_def, erratum4aB_def, erratum4aNegRiccati_def, zero_add,
          smul_one_transpose_fin1, Matrix.transpose_one, Matrix.mul_one, Matrix.mul_one,
          smul_one_mul_fin1, smul_one_mul_fin1, smul_one_mul_fin1, ← add_smul, ← sub_smul]
        ext i j; fin_cases i; fin_cases j
        simp only [Matrix.neg_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq,
          Matrix.zero_apply, smul_eq_mul, mul_one]
        change -(ℒ * c + c * ℒ - c * c + 1) = 0; linarith [hroot]
    rw [show (∫ s in t..b, riccatiRHS erratum4aA erratum4aB ℒ s (erratum4aNegRiccati ℒ s)) = 0 by
      simp [hrhs0], sub_zero]; rfl
  have hnot_psd : ¬ (erratum4aNegRiccati ℒ 0).PosSemidef := fun hpsd ↦ by
    have h0 := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2 ![1]
    have hdot : (![(1 : ℝ)] : Fin 1 → ℝ) ⬝ᵥ ![1] = 1 := by simp [dotProduct]
    simp only [erratum4aNegRiccati_def, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul,
      smul_eq_mul, star_trivial, hdot, mul_one] at h0
    linarith
  have hnot_nues : ¬ IsNUESForward (fun t ↦ erratum4aA t -
      erratum4aB t * ((1 / 2 : ℝ) • ((erratum4aB t)ᵀ * erratum4aNegRiccati ℒ t))) := by
    have hcl : (fun t ↦ erratum4aA t -
        erratum4aB t * ((1 / 2 : ℝ) • ((erratum4aB t)ᵀ * erratum4aNegRiccati ℒ t))) =
        fun _ : ℝ ↦ (-(c / 2)) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := funext fun t ↦ by
      rw [erratum4aA_def, erratum4aB_def, erratum4aNegRiccati_def, Matrix.transpose_one,
        Matrix.one_mul, Matrix.one_mul, zero_sub, smul_smul, ← neg_smul]
      congr 1; dsimp only [c]; ring
    rw [hcl, isNUESForward_def]
    rintro ⟨M, β, _, hW⟩
    obtain ⟨hM, hβ, _, hbd⟩ := (isNUESForwardWith_def _ _ _ _).mp hW
    obtain ⟨t, ht⟩ := exists_nat_gt (Real.log M / β)
    have hstep := hbd 0 (t : ℝ) (Nat.cast_nonneg t)
    rw [transitionMatrix_const_smul_one_fin1, norm_smul_one_fin1, abs_of_pos (Real.exp_pos _),
      abs_zero, mul_zero, Real.exp_zero, mul_one, sub_zero] at hstep
    have hlog : -(c / 2) * (t : ℝ) ≤ Real.log M + -β * (t : ℝ) :=
      Real.exp_le_exp.mp (hstep.trans_eq
        (by rw [Real.exp_add, Real.exp_log (by linarith : 0 < M)]))
    have hpos_t : 0 ≤ -(c / 2) * (t : ℝ) := mul_nonneg (by linarith) (Nat.cast_nonneg t)
    have hmul : Real.log M < (t : ℝ) * β := (div_lt_iff₀ hβ).mp ht
    linarith
  exact ⟨hA_loc, hB_loc, hnubg, hnucc, hric,
    fun t ↦ by rw [erratum4aNegRiccati_def, smul_one_transpose_fin1], hnot_psd, hnot_nues⟩

end Erratum4a

/-! ### 7. Erratum 4b: Uniform-`σ₀` NUCO on `ℝ` Does Not Imply NUBG `(H1)` -/

section Erratum4b

/-- Primitive `g(t) = √(1 + t²) log(2 + t²)` generating the superlinear-exponent plant of
Erratum 4b. -/
@[expose] noncomputable def erratum4bPotential (t : ℝ) : ℝ :=
  Real.sqrt (1 + t ^ 2) * Real.log (2 + t ^ 2)

/-- Definitional unfolding of `erratum4bPotential`. -/
theorem erratum4bPotential_def (t : ℝ) :
    erratum4bPotential t = Real.sqrt (1 + t ^ 2) * Real.log (2 + t ^ 2) := rfl

/-- Smooth `1 × 1` plant matrix `A(t) = g'(t) • 1` for Erratum 4b, with explicit closed-form
derivative `t / √(1 + t²) · log(2 + t²) + 2 t √(1 + t²) / (2 + t²)`. -/
@[expose] noncomputable def erratum4bA (t : ℝ) : Matrix (Fin 1) (Fin 1) ℝ :=
  (t / Real.sqrt (1 + t ^ 2) * Real.log (2 + t ^ 2) +
    2 * t * Real.sqrt (1 + t ^ 2) / (2 + t ^ 2)) • 1

/-- Definitional unfolding of `erratum4bA`. -/
theorem erratum4bA_def (t : ℝ) :
    erratum4bA t = (t / Real.sqrt (1 + t ^ 2) * Real.log (2 + t ^ 2) +
      2 * t * Real.sqrt (1 + t ^ 2) / (2 + t ^ 2)) • 1 := rfl

/-- Constant identity output matrix `C(t) = 1` for Erratum 4b. -/
@[expose] def erratum4bC (_ : ℝ) : Matrix (Fin 1) (Fin 1) ℝ := 1

/-- Definitional unfolding of `erratum4bC`. -/
theorem erratum4bC_def (t : ℝ) : erratum4bC t = 1 := rfl

/-- `erratum4bA` is locally bounded measurable on `ℝ`. -/
theorem isLocallyBoundedMeasurable_erratum4bA : IsLocallyBoundedMeasurable erratum4bA := by
  have h1 : Continuous (fun t : ℝ ↦ Real.sqrt (1 + t ^ 2)) :=
    Real.continuous_sqrt.comp (continuous_const.add (continuous_pow 2))
  have h2 : Continuous (fun t : ℝ ↦ Real.log (2 + t ^ 2)) :=
    (continuous_const.add (continuous_pow 2)).log fun t ↦ (by positivity : (0 : ℝ) < 2 + t ^ 2).ne'
  have h3 : Continuous (fun t : ℝ ↦ t / Real.sqrt (1 + t ^ 2) * Real.log (2 + t ^ 2) +
      2 * t * Real.sqrt (1 + t ^ 2) / (2 + t ^ 2)) :=
    ((continuous_id.div h1 fun t ↦ (Real.sqrt_pos.mpr (by positivity)).ne').mul h2).add
      (((continuous_const.mul continuous_id).mul h1).div
        (continuous_const.add (continuous_pow 2)) fun t ↦ (by positivity : (0 : ℝ) < 2 + t ^ 2).ne')
  exact isLocallyBoundedMeasurable_of_continuous (h3.smul continuous_const)

/-- `erratum4bC` is locally bounded measurable on `ℝ`. -/
theorem isLocallyBoundedMeasurable_erratum4bC : IsLocallyBoundedMeasurable erratum4bC :=
  isLocallyBoundedMeasurable_const 1

private lemma hasDerivAt_erratum4bPotential (r : ℝ) :
    HasDerivAt erratum4bPotential (erratum4bA r 0 0) r := by
  have hsq2 : HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * r) r := by simpa using hasDerivAt_pow 2 r
  have hsqrt : HasDerivAt (fun u : ℝ ↦ Real.sqrt (1 + u ^ 2))
      (2 * r / (2 * Real.sqrt (1 + r ^ 2))) r :=
    (hsq2.const_add (1 : ℝ)).sqrt (by positivity : (0 : ℝ) < 1 + r ^ 2).ne'
  have hlog : HasDerivAt (fun u : ℝ ↦ Real.log (2 + u ^ 2)) (2 * r / (2 + r ^ 2)) r :=
    (hsq2.const_add (2 : ℝ)).log (by positivity : (0 : ℝ) < 2 + r ^ 2).ne'
  refine (hsqrt.mul hlog).congr_deriv ?_
  have hsp : Real.sqrt (1 + r ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have h2p : (2 + r ^ 2 : ℝ) ≠ 0 := (by positivity : (0 : ℝ) < 2 + r ^ 2).ne'
  simp only [erratum4bA_def, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
  field_simp [hsp, h2p]

private lemma transitionMatrix_erratum4bA (t τ : ℝ) :
    transitionMatrix erratum4bA t τ =
      Real.exp (erratum4bPotential t - erratum4bPotential τ) • 1 :=
  transitionMatrix_eq_exp_sub_fin1 isLocallyBoundedMeasurable_erratum4bA erratum4bPotential
    hasDerivAt_erratum4bPotential t τ

private lemma erratum4b_deriv_le_log (r : ℝ) :
    |erratum4bA r 0 0| ≤ 2 * Real.log (|r| + 2) + 2 := by
  have hsq_pos : 0 < Real.sqrt (1 + r ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hratio : |r| / Real.sqrt (1 + r ^ 2) ≤ 1 := by
    rw [div_le_one hsq_pos, ← Real.sqrt_sq (abs_nonneg r)]
    exact Real.sqrt_le_sqrt (by rw [sq_abs]; linarith)
  have hlog_nn : 0 ≤ Real.log (2 + r ^ 2) := Real.log_nonneg (by nlinarith [sq_nonneg r])
  have hlog_le : Real.log (2 + r ^ 2) ≤ 2 * Real.log (|r| + 2) := by
    have h1 : Real.log (2 + r ^ 2) ≤ Real.log ((|r| + 2) ^ 2) := Real.log_le_log (by positivity)
      (by rw [show (|r| + 2) ^ 2 = |r| ^ 2 + 4 * |r| + 4 by ring, sq_abs]; linarith [abs_nonneg r])
    rwa [Real.log_pow, Nat.cast_ofNat] at h1
  have hterm1 : |r / Real.sqrt (1 + r ^ 2) * Real.log (2 + r ^ 2)| ≤ 2 * Real.log (|r| + 2) := by
    rw [abs_mul, abs_div, abs_of_pos hsq_pos, abs_of_nonneg hlog_nn]
    exact (mul_le_mul_of_nonneg_right hratio hlog_nn).trans (by linarith)
  have hterm2 : |2 * r * Real.sqrt (1 + r ^ 2) / (2 + r ^ 2)| ≤ 2 := by
    rw [abs_div, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_pos hsq_pos, abs_of_pos (by positivity : 0 < 2 + r ^ 2),
      div_le_iff₀ (by positivity : 0 < 2 + r ^ 2)]
    have ham : |r| * Real.sqrt (1 + r ^ 2) ≤ 1 + r ^ 2 := le_of_pow_le_pow_left₀ two_ne_zero
      (by positivity)
      (by rw [mul_pow, sq_abs, Real.sq_sqrt (by positivity)]; nlinarith [sq_nonneg r])
    linarith
  simp only [erratum4bA_def, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
  exact (abs_add_le _ _).trans (add_le_add hterm1 hterm2)

private noncomputable def erratum4bPsi (r : ℝ) : ℝ :=
  3 * max r 0 + 2 + 2 * max r 0 * Real.log (2 * (max r 0 + 1))

private lemma erratum4bPsi_mono : Monotone erratum4bPsi := fun a b hab ↦ by
  dsimp only [erratum4bPsi]
  have hm : max a 0 ≤ max b 0 := max_le_max_right 0 hab
  have ha0 : 0 ≤ max a 0 := le_max_right a 0
  have hprod : max a 0 * Real.log (2 * (max a 0 + 1)) ≤
      max b 0 * Real.log (2 * (max b 0 + 1)) :=
    mul_le_mul hm (Real.log_le_log (by linarith) (by linarith))
      (Real.log_nonneg (by linarith)) (le_trans ha0 hm)
  linarith

private lemma erratum4b_potential_diff_le (t τ : ℝ) :
    |erratum4bPotential t - erratum4bPotential τ| ≤ |τ| + erratum4bPsi |t - τ| := by
  set d : ℝ := |t - τ|
  have hd_nn : 0 ≤ d := abs_nonneg _
  have hd1 : 0 < d + 1 := by linarith
  let C : ℝ := (|τ| + d + 2) / (d + 1) + 2 * Real.log (2 * (d + 1)) + 2
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := erratum4bPotential) (f' := fun r ↦ erratum4bA r 0 0)
    (s := Icc (min τ t) (max τ t)) (C := C)
    (fun r _ ↦ (hasDerivAt_erratum4bPotential r).hasDerivWithinAt)
    (fun r hr ↦ by
      rw [Real.norm_eq_abs]
      have hr_dist : |r - τ| ≤ d := by
        rcases le_total τ t with hτt | htτ
        · rw [min_eq_left hτt, max_eq_right hτt] at hr
          rw [abs_of_nonneg (sub_nonneg.mpr hr.1)]
          have hd_eq : d = t - τ := abs_of_nonneg (sub_nonneg.mpr hτt)
          linarith [hr.2]
        · rw [min_eq_right htτ, max_eq_left htτ] at hr
          rw [abs_of_nonpos (sub_nonpos.mpr hr.2)]
          have hd_eq : d = τ - t := by
            rw [show d = |t - τ| from rfl, abs_of_nonpos (sub_nonpos.mpr htτ)]; ring
          linarith [hr.1]
      have hr_abs : |r| ≤ |τ| + d := by
        calc |r| = |(r - τ) + τ| := by ring_nf
          _ ≤ |r - τ| + |τ| := abs_add_le _ _
          _ ≤ |τ| + d := by linarith
      have hc_pos : 0 < (2 * (d + 1))⁻¹ := inv_pos.mpr (by positivity)
      have hx_pos : 0 < |r| + 2 := by linarith [abs_nonneg r]
      have hlog_sub := Real.log_le_sub_one_of_pos (mul_pos hc_pos hx_pos)
      rw [Real.log_mul hc_pos.ne' hx_pos.ne', Real.log_inv] at hlog_sub
      have h1 : 2 * ((2 * (d + 1))⁻¹ * (|r| + 2)) = (|r| + 2) / (d + 1) := by field_simp [hd1.ne']
      have h2 : (|r| + 2) / (d + 1) ≤ (|τ| + d + 2) / (d + 1) :=
        div_le_div_of_nonneg_right (by linarith) hd1.le
      exact (erratum4b_deriv_le_log r).trans (by dsimp only [C]; linarith))
    (convex_Icc _ _) ⟨min_le_left τ t, le_max_left τ t⟩ ⟨min_le_right τ t, le_max_right τ t⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
  have hfirst : (|τ| + d + 2) / (d + 1) * d ≤ |τ| + d + 2 := by
    rw [show (|τ| + d + 2) / (d + 1) * d = (d / (d + 1)) * (|τ| + d + 2) by ring]
    exact (mul_le_mul_of_nonneg_right ((div_le_one hd1).mpr (by linarith))
      (by linarith [abs_nonneg τ])).trans_eq (one_mul _)
  exact hmvt.trans (by dsimp only [C, erratum4bPsi]; rw [max_eq_left hd_nn]; linarith)

private lemma erratum4b_hasNonuniformKalmanOn : HasNonuniformKalmanOn erratum4bA univ := by
  rw [hasNonuniformKalmanOn_def]
  refine ⟨1, zero_lt_one, fun r ↦ Real.exp (erratum4bPsi r), fun _ _ ↦ Real.exp_pos _,
    mapsBoundedToBounded_of_monotone fun _ _ hab ↦ Real.exp_le_exp.mpr (erratum4bPsi_mono hab),
    fun t _ τ _ ↦ ?_⟩
  rw [transitionMatrix_erratum4bA, norm_smul_one_fin1, abs_of_pos (Real.exp_pos _),
    one_mul, ← Real.exp_add]
  exact Real.exp_le_exp.mpr ((le_abs_self _).trans (erratum4b_potential_diff_le t τ))

private lemma erratum4b_isNUCOOn : IsNUCOOn erratum4bA erratum4bC univ := by
  have hM : HasNUCOGramianBoundsOn erratum4bA erratum4bC univ := by
    rw [hasNUCOGramianBoundsOn_def]
    refine ⟨1, 1, zero_le_one, zero_le_one,
      fun σ ↦ max σ 1 * Real.exp (-2 * erratum4bPsi (max σ 1)),
      fun σ ↦ max σ 1 * Real.exp (2 * erratum4bPsi (max σ 1)),
      fun σ _ ↦ mul_pos (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) (Real.exp_pos _),
      fun σ _ ↦ mul_pos (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) (Real.exp_pos _),
      1, zero_lt_one, fun t _ σ hσ ↦ ?_⟩
    have hM_eq : obsGramian erratum4bA erratum4bC t (t + σ) =
        (∫ s in t..(t + σ), Real.exp (2 * (erratum4bPotential s - erratum4bPotential t))) •
          (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      rw [obsGramian_def, ← fin1_intervalIntegral_smul_one]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      rw [transitionMatrix_erratum4bA, erratum4bC_def, Matrix.transpose_one,
        smul_one_transpose_fin1, Matrix.mul_one, Matrix.mul_one, smul_one_mul_fin1,
        ← Real.exp_add]
      congr 2; ring
    have hint : IntervalIntegrable
        (fun s ↦ Real.exp (2 * (erratum4bPotential s - erratum4bPotential t)))
        volume t (t + σ) := by
      have hcont : Continuous erratum4bPotential :=
        (Real.continuous_sqrt.comp (continuous_const.add (continuous_pow 2))).mul
          ((continuous_const.add (continuous_pow 2)).log fun x ↦
            (by positivity : (0 : ℝ) < 2 + x ^ 2).ne')
      exact (Real.continuous_exp.comp
        (continuous_const.mul (hcont.sub continuous_const))).intervalIntegrable t (t + σ)
    have hbd_pt : ∀ s ∈ Icc t (t + σ),
        Real.exp (-2 * |t|) * Real.exp (-2 * erratum4bPsi σ) ≤
          Real.exp (2 * (erratum4bPotential s - erratum4bPotential t)) ∧
        Real.exp (2 * (erratum4bPotential s - erratum4bPotential t)) ≤
          Real.exp (2 * |t|) * Real.exp (2 * erratum4bPsi σ) := fun s hs ↦ by
      have hst_abs : |s - t| ≤ σ := by rw [abs_of_nonneg (sub_nonneg.mpr hs.1)]; linarith [hs.2]
      have habs := abs_le.mp ((erratum4b_potential_diff_le s t).trans
        (add_le_add_right (erratum4bPsi_mono hst_abs) |t|))
      rw [← Real.exp_add, ← Real.exp_add]
      exact ⟨Real.exp_le_exp.mpr (by linarith [habs.1]), Real.exp_le_exp.mpr (by linarith [habs.2])⟩
    have hlo : Real.exp (-2 * 1 * |t|) * (σ * Real.exp (-2 * erratum4bPsi σ)) ≤
        ∫ s in t..(t + σ), Real.exp (2 * (erratum4bPotential s - erratum4bPotential t)) :=
      (by rw [intervalIntegral.integral_const, add_sub_cancel_left, smul_eq_mul]; ring_nf :
        Real.exp (-2 * 1 * |t|) * (σ * Real.exp (-2 * erratum4bPsi σ)) =
          ∫ _ in t..(t + σ), Real.exp (-2 * |t|) * Real.exp (-2 * erratum4bPsi σ)).trans_le
        (intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const hint
          fun s hs ↦ (hbd_pt s hs).1)
    have hhi : (∫ s in t..(t + σ), Real.exp (2 * (erratum4bPotential s - erratum4bPotential t))) ≤
        Real.exp (2 * 1 * |t|) * (σ * Real.exp (2 * erratum4bPsi σ)) :=
      (intervalIntegral.integral_mono_on (by linarith) hint intervalIntegrable_const
        fun s hs ↦ (hbd_pt s hs).2).trans_eq
        (by rw [intervalIntegral.integral_const, add_sub_cancel_left, smul_eq_mul]; ring_nf)
    simp only [hM_eq, max_eq_left hσ]
    exact ⟨smul_one_le_smul_one_fin1 hlo, smul_one_le_smul_one_fin1 hhi⟩
  have hN := (theorem_7_nuco_iff isLocallyBoundedMeasurable_erratum4bA
    isLocallyBoundedMeasurable_erratum4bC (Or.inl rfl)).2.1 ⟨hM, erratum4b_hasNonuniformKalmanOn⟩
  exact (isNUCOOn_iff_bounds erratum4bA erratum4bC univ).mpr ⟨hM, hN⟩

private lemma erratum4b_not_nubg : ¬ HasNUBGOn erratum4bA univ := by
  rw [hasNUBGOn_def]
  rintro ⟨K₀, a, _, hK₀, _, _, hbd⟩
  let L : ℝ := max 0 (Real.log K₀)
  let t : ℝ := Real.exp (a + L + 2)
  have hL_nn : 0 ≤ L := le_max_left _ _
  have hL_ge : Real.log K₀ ≤ L := le_max_right _ _
  have ht1 : 1 ≤ t := Real.one_le_exp (by linarith)
  have ht_pos : 0 < t := by linarith
  have hstep := hbd t trivial 0 trivial
  rw [transitionMatrix_erratum4bA, norm_smul_one_fin1, abs_of_pos (Real.exp_pos _),
    abs_zero, mul_zero, Real.exp_zero, mul_one, sub_zero, abs_of_pos ht_pos] at hstep
  have hlog : erratum4bPotential t - erratum4bPotential 0 ≤ Real.log K₀ + a * t :=
    Real.exp_le_exp.mp (hstep.trans_eq (by rw [Real.exp_add, Real.exp_log hK₀]))
  have hg0 : erratum4bPotential 0 ≤ 1 := by
    rw [erratum4bPotential_def]
    have : Real.sqrt (1 + (0 : ℝ) ^ 2) = 1 := by norm_num
    rw [this, one_mul, sq, mul_zero, add_zero]
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have ht_le_sq : t ≤ Real.sqrt (1 + t ^ 2) := by
    simpa only [Real.sqrt_sq ht_pos.le] using Real.sqrt_le_sqrt (by linarith : t ^ 2 ≤ 1 + t ^ 2)
  have hlog_t : a + L + 2 ≤ Real.log (2 + t ^ 2) := by
    rw [show a + L + 2 = Real.log t from (Real.log_exp _).symm]
    exact Real.log_le_log ht_pos (by nlinarith [sq_nonneg (t - 1)])
  have hgt : t * (a + L + 2) ≤ erratum4bPotential t := by
    rw [erratum4bPotential_def]
    exact (mul_le_mul_of_nonneg_left hlog_t ht_pos.le).trans
      (mul_le_mul_of_nonneg_right ht_le_sq (by linarith))
  nlinarith

/-- **Erratum 4b (`arXiv:2508.09918v1`, Theorem 9 proof-sketch gap at L2263)**: the smooth `1 × 1`
system `A(t) = (d/dt (√(1 + t²) log(2 + t²))) • 1`, `C(t) = 1` satisfies the nonuniform Kalman
condition and uniform-`σ₀` NUCO on `ℝ` (`σ₀ = 1`), yet fails nonuniform bounded growth
`HasNUBGOn A univ`, showing that Theorem 9's proof sketch cannot invoke Theorem 10 via `(H1)`;
Theorem 9 itself still holds without `(H1)`, and indeed `(erratum4bA, erratum4bC)` is strongly
NUED via `L(t) = A(t) + 1`. -/
theorem erratum_4b_nuco_not_nubg :
    IsLocallyBoundedMeasurable erratum4bA ∧ IsLocallyBoundedMeasurable erratum4bC ∧
      HasNonuniformKalmanOn erratum4bA univ ∧
      IsNUCOOn erratum4bA erratum4bC univ ∧
      ¬ HasNUBGOn erratum4bA univ ∧
      IsStrongNUED erratum4bA erratum4bC := by
  have hstrong : IsStrongNUED erratum4bA erratum4bC := by
    rw [isStrongNUED_def]
    let L : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun t ↦ erratum4bA t + 1
    have hL : IsLocallyBoundedMeasurable L :=
      isLocallyBoundedMeasurable_erratum4bA.add (isLocallyBoundedMeasurable_const 1)
    have hcl : (fun t ↦ erratum4bA t - L t * erratum4bC t) =
        fun _ : ℝ ↦ (-1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := funext fun t ↦ by
      simp [L, erratum4bC_def]
    refine ⟨L, hL, (isStrongNUESForward_def _).mpr ⟨1, 1, 0,
      (isNUESForwardWith_def _ _ _ _).mpr ⟨le_rfl, zero_lt_one, le_rfl, fun s t _ ↦ ?_⟩,
      zero_lt_one⟩⟩
    rw [hcl, transitionMatrix_const_smul_one_fin1, norm_smul_one_fin1,
      abs_of_pos (Real.exp_pos _), zero_mul, Real.exp_zero, one_mul, one_mul]
  exact ⟨isLocallyBoundedMeasurable_erratum4bA, isLocallyBoundedMeasurable_erratum4bC,
    erratum4b_hasNonuniformKalmanOn, erratum4b_isNUCOOn, erratum4b_not_nubg, hstrong⟩

end Erratum4b

/-! ### 8. Erratum 5: Printed `-2 t²` Observer Gain in Example 5 (Sec. 6.3 Ex. 1) Destabilizes -/

section Erratum5

/-- Printed observer gain `L_printed(t) = (0, -2 t²)ᵀ` from Example 5 (Section 6.3, Example 1,
L2410–2413) of `arXiv:2508.09918v1`. -/
@[expose] def example5LPrinted (t : ℝ) : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of ![![0], ![-(2 * t ^ 2)]]

/-- Definitional unfolding of `example5LPrinted`. -/
theorem example5LPrinted_def (t : ℝ) :
    example5LPrinted t = Matrix.of ![![0], ![-(2 * t ^ 2)]] := rfl

private def erratum5MatE00 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 0]
private def erratum5MatE11 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![0, 1]
private def erratum5MatL10 : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![0], ![1]]

/-- `example5LPrinted` is locally bounded measurable on `ℝ`. -/
theorem isLocallyBoundedMeasurable_example5LPrinted :
    IsLocallyBoundedMeasurable example5LPrinted := by
  rw [show example5LPrinted = fun t : ℝ ↦ -(2 * t ^ 2) • erratum5MatL10 from funext fun t ↦ by
    ext i j; fin_cases i <;> fin_cases j <;> simp [example5LPrinted_def, erratum5MatL10]]
  exact isLocallyBoundedMeasurable_of_continuous (by fun_prop)

private lemma erratum5_printed_closed_loop (t : ℝ) :
    example5A t - example5LPrinted t * example5C t = Matrix.diagonal ![-(t ^ 2), 3 * t ^ 2] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [example5A_def, example5C_def, example5LPrinted_def]; ring

private lemma transitionMatrix_erratum5_printed (t s : ℝ) :
    transitionMatrix (fun r ↦ example5A r - example5LPrinted r * example5C r) t s =
      Matrix.diagonal ![Real.exp ((s ^ 3 - t ^ 3) / 3), Real.exp (t ^ 3 - s ^ 3)] := by
  have hV : IsLocallyBoundedMeasurable (fun r ↦ example5A r - example5LPrinted r * example5C r) :=
    isLocallyBoundedMeasurable_example5A.sub
      (isLocallyBoundedMeasurable_mul isLocallyBoundedMeasurable_example5LPrinted
        isLocallyBoundedMeasurable_example5C)
  let Φ : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun r ↦
    Real.exp ((s ^ 3 - r ^ 3) / 3) • erratum5MatE00 +
      Real.exp (r ^ 3 - s ^ 3) • erratum5MatE11
  have hdiff : ∀ r : ℝ,
      HasDerivAt Φ ((example5A r - example5LPrinted r * example5C r) * Φ r) r := fun r ↦ by
    have hp : HasDerivAt (fun u : ℝ ↦ u ^ 3) (3 * r ^ 2) r := by simpa using hasDerivAt_pow 3 r
    have hsub : HasDerivAt (fun u : ℝ ↦ (s ^ 3 - u ^ 3) / 3) (-(r ^ 2)) r :=
      ((hp.const_sub (s ^ 3)).div_const 3).congr_deriv (by ring)
    have hd0 : HasDerivAt (fun u ↦ Real.exp ((s ^ 3 - u ^ 3) / 3))
        (-(r ^ 2) * Real.exp ((s ^ 3 - r ^ 3) / 3)) r :=
      ((Real.hasDerivAt_exp _).comp r hsub).congr_deriv (by ring)
    have hd1 : HasDerivAt (fun u ↦ Real.exp (u ^ 3 - s ^ 3))
        (3 * r ^ 2 * Real.exp (r ^ 3 - s ^ 3)) r :=
      ((Real.hasDerivAt_exp _).comp r (hp.sub_const (s ^ 3))).congr_deriv (by ring)
    refine ((hd0.smul_const erratum5MatE00).add (hd1.smul_const erratum5MatE11)).congr_deriv ?_
    rw [erratum5_printed_closed_loop]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Φ, erratum5MatE00, erratum5MatE11, Matrix.mul_apply]
  have hinit : Φ s = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Φ, erratum5MatE00, erratum5MatE11]
  refine (eq_transitionMatrix_of_hasDerivAt hV s hdiff hinit t).symm.trans ?_
  ext i j; fin_cases i <;> fin_cases j <;> simp [Φ, erratum5MatE00, erratum5MatE11]

/-- **Erratum 5 (`arXiv:2508.09918v1`, Example 5 / Section 6.3 Example 1, L2410–2418)**: with
the printed observer gain `L_printed(t) = (0, -2 t²)ᵀ`, the error dynamics equals
`diag(-t², 3 t²)`, whose `(1, 1)` entry grows as `exp(t³)` and therefore fails `IsNUESForward`; by
contrast, the repaired gain `example5L(t) = (0, 2 t²)ᵀ` renders `example5A - example5L * example5C`
UES. -/
theorem erratum_5_example5_printed_observer_unstable :
    IsLocallyBoundedMeasurable example5LPrinted ∧
      (∀ t : ℝ, example5A t - example5LPrinted t * example5C t =
        Matrix.diagonal ![-(t ^ 2), 3 * t ^ 2]) ∧
      ¬ IsNUESForward (fun t ↦ example5A t - example5LPrinted t * example5C t) ∧
      IsUES (fun t ↦ example5A t - example5L t * example5C t) := by
  refine ⟨isLocallyBoundedMeasurable_example5LPrinted, erratum5_printed_closed_loop, ?_,
    example_5_closed_loop_ues_and_nues.1⟩
  rw [isNUESForward_def]
  rintro ⟨M, β, _, hW⟩
  obtain ⟨hM, hβ, _, hbd⟩ := (isNUESForwardWith_def _ _ _ _).mp hW
  obtain ⟨n, hn⟩ := exists_nat_gt (max 1 (Real.log M))
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := (le_max_left _ _).trans hn.le
  have hn_log : Real.log M < (n : ℝ) := lt_of_le_of_lt (le_max_right _ _) hn
  have hstep := hbd 0 (n : ℝ) (by linarith)
  have hentry : Real.exp ((n : ℝ) ^ 3) ≤
      ‖transitionMatrix (fun r ↦ example5A r - example5LPrinted r * example5C r) (n : ℝ) 0‖ := by
    simpa [transitionMatrix_erratum5_printed, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] using
      Matrix.norm_apply_le_l2_opNorm
        (transitionMatrix (fun r ↦ example5A r - example5LPrinted r * example5C r) (n : ℝ) 0) 1 1
  rw [abs_zero, mul_zero, Real.exp_zero, mul_one, sub_zero] at hstep
  have hlog : (n : ℝ) ^ 3 ≤ Real.log M + -β * (n : ℝ) :=
    Real.exp_le_exp.mp (hentry.trans (hstep.trans_eq
      (by rw [Real.exp_add, Real.exp_log (by linarith : 0 < M)])))
  have hβn : 0 ≤ β * (n : ℝ) := mul_nonneg hβ.le (by linarith)
  have hsq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
  have hcube : (n : ℝ) ≤ (n : ℝ) ^ 3 := by nlinarith
  linarith

end Erratum5

/-! ### 9. Intended-Domain Non-Vacuity Witnesses for Theorems 9 and 10 -/

section NonVacuityWitnesses

/-- Intended-domain non-vacuity witness for **Theorem 9 (`theorem_9_nuco_implies_nued` and
`theorem_9_nuco_implies_strong_nued`)**: the genuine non-autonomous, non-Kalman, non-UCO,
NUBG + NUCO system `(example4A, example4C)` from Section 4 satisfies Theorem 9 (`IsNUCOOn`) and
is therefore strongly nonuniformly exponentially detectable (and NUED) on `ℝ`. -/
theorem nonvacuity_theorem_9_example4 :
    IsLocallyBoundedMeasurable example4A ∧ IsLocallyBoundedMeasurable example4C ∧
      ¬ IsUCOOn example4A example4C univ ∧
      IsNUCOOn example4A example4C univ ∧
      HasNUBGOn example4A univ ∧
      IsStrongNUED example4A example4C ∧
      IsNUED example4A example4C :=
  ⟨isLocallyBoundedMeasurable_example4A, isLocallyBoundedMeasurable_example4C,
    example_4_not_uco, example_4_nuco_and_co.1, example_4_nubg,
    theorem_9_nuco_implies_strong_nued isLocallyBoundedMeasurable_example4A
      isLocallyBoundedMeasurable_example4C example_4_nuco_and_co.1,
    theorem_9_nuco_implies_nued isLocallyBoundedMeasurable_example4A
      isLocallyBoundedMeasurable_example4C example_4_nuco_and_co.1⟩

/-- Intended-domain non-vacuity witness for **Theorem 10 (`theorem_10_nucc_stabilizability`)**:
the dual control system `(dualA example4A, dualB example4C)` of Example 4 is non-UCC on `ℝ`, yet
satisfies both `(H1)` (`HasNUBGOn`) and `(H2)` (`IsNUCCOn`), so Theorem 10 constructs a locally
bounded measurable feedback gain `F` rendering `dualA example4A - dualB example4C * F` strongly
NUES forward with arbitrarily prescribed exponential decay rate `β ≥ β_req` and `δ < β`. -/
theorem nonvacuity_theorem_10_dual_example4 :
    ¬ IsUCCOn (dualA example4A) (dualB example4C) univ ∧
      HasNUBGOn (dualA example4A) univ ∧
      IsNUCCOn (dualA example4A) (dualB example4C) univ ∧
      ∀ β_req : ℝ, ∃ F : ℝ → Matrix (Fin 1) (Fin 1) ℝ, IsLocallyBoundedMeasurable F ∧
        ∃ M β δ : ℝ, β_req ≤ β ∧ δ < β ∧
          IsNUESForwardWith (fun t ↦ dualA example4A t - dualB example4C t * F t) M β δ := by
  have hAd := isLocallyBoundedMeasurable_dualA isLocallyBoundedMeasurable_example4A
  have hBd := isLocallyBoundedMeasurable_dualB isLocallyBoundedMeasurable_example4C
  have hnot_ucc : ¬ IsUCCOn (dualA example4A) (dualB example4C) univ := fun hucc ↦
    example_4_not_uco ((theorem_uco_dual_iff isLocallyBoundedMeasurable_example4A
      isLocallyBoundedMeasurable_example4C).mpr hucc)
  have hnubg : HasNUBGOn (dualA example4A) univ :=
    (hasNUBGOn_dual_iff isLocallyBoundedMeasurable_example4A).mpr example_4_nubg
  have hnucc : IsNUCCOn (dualA example4A) (dualB example4C) univ :=
    (theorem_6_dual_nuco_iff_nucc isLocallyBoundedMeasurable_example4A
      isLocallyBoundedMeasurable_example4C).mp example_4_nuco_and_co.1
  refine ⟨hnot_ucc, hnubg, hnucc, fun β_req ↦ ?_⟩
  obtain ⟨K₀, a, η, hK₀, ha, hη, hAd_bd⟩ := (hasNUBGOn_def _ _).mp hnubg
  obtain ⟨hW, _⟩ := (isNUCCOn_iff_bounds _ _ _).mp hnucc
  obtain ⟨μ₀, μ₁, hμ₀, hμ₁, α₀, α₁, hα₀, hα₁, σ₀, hσ₀, hW_bd⟩ :=
    (hasNUCCGramianBoundsOn_def _ _ _).mp hW
  let θ₁ : ℝ := μ₁ + 4 * η
  let θ₂ : ℝ := η + 2 * (μ₁ + μ₀)
  let ℒ : ℝ := max (max (2 * θ₁ + 1) (2 * θ₁ + θ₂ + 1)) (β_req + θ₁)
  have hℒ_gt : 2 * θ₁ < ℒ :=
    lt_of_lt_of_le (by linarith) ((le_max_left _ _).trans (le_max_left _ _))
  have hβ_ge : β_req ≤ ℒ - θ₁ := by
    have h1 : β_req + θ₁ ≤ ℒ := le_max_right _ _
    linarith
  have hδ_lt : θ₁ + θ₂ < ℒ - θ₁ := by
    have h1 : 2 * θ₁ + θ₂ + 1 ≤ ℒ := (le_max_right _ _).trans (le_max_left _ _)
    linarith
  obtain ⟨F, hF, M, hNUES⟩ := theorem_10_nucc_stabilizability hAd hBd hK₀ ha hη hμ₀ hμ₁
    (fun t τ ↦ hAd_bd t trivial τ trivial) hα₀ hα₁ hσ₀ (fun t σ hσ ↦ hW_bd t trivial σ hσ)
    hℒ_gt
  exact ⟨F, hF, M, ℒ - θ₁, θ₁ + θ₂, hβ_ge, hδ_lt, hNUES⟩

end NonVacuityWitnesses

end Papers.arxiv_2508_09918
