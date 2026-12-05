module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexey Bychkov, Alexey Litvinov, "On dual
   regime in Yang-Baxter deformed $\mathrm{O}(2N)$ sigma models", arXiv:2505.22589 (v2),
   https://arxiv.org/abs/2505.22589, DOI: https://doi.org/10.1007/JHEP10(2025)080. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Trigonometric
public import Papers.arxiv_2505_22589.DualS5Flow
public import Papers.arxiv_2505_22589.GeneralizedRicciFlow
public import Papers.arxiv_2505_22589.O6DualElliptic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Papers.arxiv_2505_22589.DualS3Flow
import Papers.arxiv_2505_22589.GeneralSpheresFlow
import Papers.arxiv_2505_22589.SphereDeformation

/-!
# Exact-Gauge Generalized Ricci Flow for the $\mathrm{O}(6)$ Dual Pullback

This module completes Section 3.2 (`S5-S7-S5-dual`, eqs. (3.39)–(3.40)) of Bychkov and Litvinov,
*On dual regime in Yang-Baxter deformed $\mathrm{O}(2N)$ sigma models* (`arXiv:2505.22589v2`),
under standard Lean axioms:

1. `o6ExactGaugeOmegaShift`: the compensating gauge-vector shift
   $\partial_t \Omega_{\mathrm{gauge}}$ balancing the time-dependent exact 2-form
   `o6ExactGaugeBField = d(o6ExactGaugeOneForm)`.
2. `dualS5Scaled_gauge_solvesGeneralizedRicciFlowOn`: proves that the exact pullback target
   `(dualS5MetricScaled (-tanh t), dualS5BFieldScaled (-tanh t) + o6ExactGaugeBField t)` from
   `O6DualElliptic.o6Dual_coord_pullback` solves generalized Ricci flow with dilaton 1-form
   `dualS5V (-tanh t)` and compensated gauge 1-form
   `dualS5Omega (-tanh t) - o6ExactGaugeOmegaShift t`.
-/

public section

noncomputable section

namespace Papers.arxiv_2505_22589

open Filter Matrix Set
open scoped Topology

private theorem one_sub_tanh_sq_prod_pos' (s a b c : ℝ)
    (ha : a ^ 2 ≤ 1) (hb : b ^ 2 ≤ 1) (hc : c ^ 2 ≤ 1) :
    0 < 1 - Real.tanh s ^ 2 * a ^ 2 * b ^ 2 * c ^ 2 := by
  have hth2 : Real.tanh s ^ 2 < 1 := by
    have h := abs_lt.mp (show |Real.tanh s| < 1 from
      abs_lt.mpr ⟨Real.neg_one_lt_tanh s, Real.tanh_lt_one s⟩)
    nlinarith
  have hab : a ^ 2 * b ^ 2 ≤ 1 := by simpa using mul_le_mul ha hb (sq_nonneg b) zero_le_one
  have habc : a ^ 2 * b ^ 2 * c ^ 2 ≤ 1 := by
    simpa using mul_le_mul hab hc (sq_nonneg c) zero_le_one
  have hprod : Real.tanh s ^ 2 * (a ^ 2 * b ^ 2 * c ^ 2) ≤ Real.tanh s ^ 2 :=
    mul_le_of_le_one_right (sq_nonneg _) habc
  linarith [show Real.tanh s ^ 2 * a ^ 2 * b ^ 2 * c ^ 2 =
    Real.tanh s ^ 2 * (a ^ 2 * b ^ 2 * c ^ 2) by ring]

private theorem one_sub_sin12_ne_zero {y : Fin 5 → ℝ} (hy : y ∈ dualS5RegularSet) :
    1 - Real.sin (y 0) ^ 2 * Real.sin (y 1) ^ 2 ≠ 0 := by
  have hy' := (mem_dualS5RegularSet_iff y).mp hy
  have hc1 : 0 < Real.cos (y 0) ^ 2 := sq_pos_of_ne_zero (hy' 0).2
  have hs1 : Real.sin (y 0) ^ 2 < 1 := by linarith [Real.sin_sq_add_cos_sq (y 0)]
  have hs10 : 0 ≤ Real.sin (y 0) ^ 2 := sq_nonneg _
  have hs20 : 0 ≤ Real.sin (y 1) ^ 2 := sq_nonneg _
  have hs21 : Real.sin (y 1) ^ 2 ≤ 1 := Real.sin_sq_le_one (y 1)
  nlinarith

private theorem one_sub_tanh_sq_sin12_pos (s : ℝ) (y : Fin 5 → ℝ) :
    0 < 1 - Real.tanh s ^ 2 * (Real.sin (y 0) ^ 2 * Real.sin (y 1) ^ 2) := by
  have hpos := one_sub_tanh_sq_prod_pos' s (Real.sin (y 0)) (Real.sin (y 1)) 1
    (Real.sin_sq_le_one (y 0)) (Real.sin_sq_le_one (y 1)) (by norm_num)
  linarith

private theorem hasDerivAt_sin_sq' (α : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.sin s ^ 2) (2 * Real.sin α * Real.cos α) α := by
  convert (Real.hasDerivAt_sin α).mul (Real.hasDerivAt_sin α) using 1
  · ext s; simp [sq]
  · ring

private theorem hasDerivAt_tanh_sq' (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.tanh s ^ 2) (2 * Real.tanh t * (1 - Real.tanh t ^ 2)) t := by
  have hth := Real.hasDerivAt_tanh t
  have h1 : 1 / Real.cosh t ^ 2 = 1 - Real.tanh t ^ 2 := by
    rw [Real.one_sub_tanh_sq]
  rw [h1] at hth
  convert hth.mul hth using 1
  · ext s; simp [sq]
  · ring

/-! ### 1. Gauge Shift and Exactness Calculus for `o6ExactGaugeBField` -/

/-- Gauge-vector shift $\partial_t \Omega_{\mathrm{gauge}}$ compensating the time-dependent exact
gauge 2-form `o6ExactGaugeBField = d(o6ExactGaugeOneForm)` in the $\mathrm{O}(6)$ pullback:
only the $\phi_2$-component (`i = 3`) depends on $t$, equal to
$4i \frac{\tanh t (1 - \tanh^2 t) S}{1 - \tanh^2 t \cdot S}$ where
$S = \sin^2\theta_1 \sin^2\theta_2$. -/
def o6ExactGaugeOmegaShift (t : ℝ) (θ : Fin 5 → ℝ) : Fin 5 → ℂ :=
  let S := Real.sin (θ 0) ^ 2 * Real.sin (θ 1) ^ 2
  let th := Real.tanh t
  ![0, 0, 0,
    4 * Complex.I * Complex.ofReal (th * (1 - th ^ 2) * S / (1 - th ^ 2 * S)), 0]

theorem o6ExactGaugeOmegaShift_def (t : ℝ) (θ : Fin 5 → ℝ) :
    o6ExactGaugeOmegaShift t θ =
      let S := Real.sin (θ 0) ^ 2 * Real.sin (θ 1) ^ 2
      let th := Real.tanh t
      ![0, 0, 0,
        4 * Complex.I * Complex.ofReal (th * (1 - th ^ 2) * S / (1 - th ^ 2 * S)), 0] := by rfl

@[simp] theorem o6ExactGaugeOmegaShift_apply (t : ℝ) (θ : Fin 5 → ℝ) (i : Fin 5) :
    o6ExactGaugeOmegaShift t θ i =
      let S := Real.sin (θ 0) ^ 2 * Real.sin (θ 1) ^ 2
      let th := Real.tanh t
      (![0, 0, 0,
        4 * Complex.I * Complex.ofReal (th * (1 - th ^ 2) * S / (1 - th ^ 2 * S)), 0] :
          Fin 5 → ℂ) i := by rfl

private lemma fin5_cases_or : ∀ i : Fin 5, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by decide

private lemma fin5_vec_apply (a b c d f : ℂ) :
    (![a, b, c, d, f] : Fin 5 → ℂ) 0 = a ∧ (![a, b, c, d, f] : Fin 5 → ℂ) 1 = b ∧
      (![a, b, c, d, f] : Fin 5 → ℂ) 2 = c ∧ (![a, b, c, d, f] : Fin 5 → ℂ) 3 = d ∧
      (![a, b, c, d, f] : Fin 5 → ℂ) 4 = f := ⟨rfl, rfl, rfl, rfl, rfl⟩

private lemma mat5_row_apply (r0 r1 r2 r3 r4 : Fin 5 → ℂ) :
    (Matrix.of ![r0, r1, r2, r3, r4] : Matrix (Fin 5) (Fin 5) ℂ) 0 = r0 ∧
      (Matrix.of ![r0, r1, r2, r3, r4] : Matrix (Fin 5) (Fin 5) ℂ) 1 = r1 ∧
      (Matrix.of ![r0, r1, r2, r3, r4] : Matrix (Fin 5) (Fin 5) ℂ) 2 = r2 ∧
      (Matrix.of ![r0, r1, r2, r3, r4] : Matrix (Fin 5) (Fin 5) ℂ) 3 = r3 ∧
      (Matrix.of ![r0, r1, r2, r3, r4] : Matrix (Fin 5) (Fin 5) ℂ) 4 = r4 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem dualS5BFieldScaled_diff (t : ℝ) (y : Fin 5 → ℝ) (lam mu nu : Fin 5) :
    DifferentiableAt ℝ (fun s ↦ dualS5BFieldScaled (-Real.tanh t)
      (Function.update y lam s) mu nu) (y lam) := by
  have hc : ∀ idx : Fin 5, Differentiable ℝ (fun s : ℝ ↦ Function.update y lam s idx) :=
    fun idx ↦ by
      by_cases h : idx = lam
      · subst h; simp
      · simp [Function.update_of_ne h]
  have hd1_ne : ∀ s : ℝ, 1 - (-Real.tanh t) ^ 2 * (Real.sin (Function.update y lam s 0) ^ 2) ^ 2 *
      Real.sin (Function.update y lam s 1) ^ 2 ≠ 0 := fun s ↦ by
    have hs0sq : (Real.sin (Function.update y lam s 0) ^ 2) ^ 2 ≤ 1 := by
      simpa [sq] using mul_le_mul (Real.sin_sq_le_one _) (Real.sin_sq_le_one _)
        (sq_nonneg _) zero_le_one
    have hp := one_sub_tanh_sq_prod_pos' t (Real.sin (Function.update y lam s 0) ^ 2)
      (Real.sin (Function.update y lam s 1)) 1 hs0sq (Real.sin_sq_le_one _) (by norm_num)
    linarith
  have hd2_ne : ∀ s : ℝ, 1 - (-Real.tanh t) ^ 2 * (Real.sin (Function.update y lam s 0) ^ 2) ^ 2 *
      (Real.sin (Function.update y lam s 1) ^ 2) ^ 2 *
        Real.sin (Function.update y lam s 2) ^ 2 ≠ 0 := fun s ↦ by
    have hs0sq : (Real.sin (Function.update y lam s 0) ^ 2) ^ 2 ≤ 1 := by
      simpa [sq] using mul_le_mul (Real.sin_sq_le_one _) (Real.sin_sq_le_one _)
        (sq_nonneg _) zero_le_one
    have hs1sq : (Real.sin (Function.update y lam s 1) ^ 2) ^ 2 ≤ 1 := by
      simpa [sq] using mul_le_mul (Real.sin_sq_le_one _) (Real.sin_sq_le_one _)
        (sq_nonneg _) zero_le_one
    have hp := one_sub_tanh_sq_prod_pos' t (Real.sin (Function.update y lam s 0) ^ 2)
      (Real.sin (Function.update y lam s 1) ^ 2) (Real.sin (Function.update y lam s 2))
      hs0sq hs1sq (Real.sin_sq_le_one _)
    linarith
  have hq1 : DifferentiableAt ℝ (fun s : ℝ ↦
      Complex.ofReal ((Real.sin (Function.update y lam s 0) ^ 2) ^ 2 *
        Real.sin (2 * Function.update y lam s 1) /
        (1 - (-Real.tanh t) ^ 2 * (Real.sin (Function.update y lam s 0) ^ 2) ^ 2 *
          Real.sin (Function.update y lam s 1) ^ 2))) (y lam) := by
    refine Complex.ofRealCLM.differentiableAt.comp (y lam) (DifferentiableAt.div ?_ ?_ (hd1_ne _))
    · exact ((((Real.differentiable_sin.comp (hc 0)).pow 2).pow 2).mul
        (Real.differentiable_sin.comp ((differentiable_const 2).mul (hc 1)))) (y lam)
    · exact ((differentiable_const 1).sub
        (((differentiable_const ((-Real.tanh t) ^ 2)).mul
          (((Real.differentiable_sin.comp (hc 0)).pow 2).pow 2)).mul
            ((Real.differentiable_sin.comp (hc 1)).pow 2))) (y lam)
  have hq2 : DifferentiableAt ℝ (fun s : ℝ ↦
      Complex.ofReal ((Real.sin (Function.update y lam s 0) ^ 2) ^ 2 *
        (Real.sin (Function.update y lam s 1) ^ 2) ^ 2 *
        Real.sin (2 * Function.update y lam s 2) /
        (1 - (-Real.tanh t) ^ 2 * (Real.sin (Function.update y lam s 0) ^ 2) ^ 2 *
          (Real.sin (Function.update y lam s 1) ^ 2) ^ 2 *
            Real.sin (Function.update y lam s 2) ^ 2))) (y lam) := by
    refine Complex.ofRealCLM.differentiableAt.comp (y lam) (DifferentiableAt.div ?_ ?_ (hd2_ne _))
    · exact (((((Real.differentiable_sin.comp (hc 0)).pow 2).pow 2).mul
        (((Real.differentiable_sin.comp (hc 1)).pow 2).pow 2)).mul
          (Real.differentiable_sin.comp ((differentiable_const 2).mul (hc 2)))) (y lam)
    · exact ((differentiable_const 1).sub
        ((((differentiable_const ((-Real.tanh t) ^ 2)).mul
          (((Real.differentiable_sin.comp (hc 0)).pow 2).pow 2)).mul
            (((Real.differentiable_sin.comp (hc 1)).pow 2).pow 2)).mul
              ((Real.differentiable_sin.comp (hc 2)).pow 2))) (y lam)
  rcases fin5_cases_or mu with rfl | rfl | rfl | rfl | rfl <;>
    rcases fin5_cases_or nu with rfl | rfl | rfl | rfl | rfl <;>
    simp only [dualS5BFieldScaled_apply, dualS5BField_apply, mat5_row_apply, fin5_vec_apply]
  all_goals first
    | exact differentiableAt_const _
    | exact (hq1.const_mul _).const_mul _
    | exact ((hq1.const_mul _).neg).const_mul _
    | exact (hq2.const_mul _).const_mul _
    | exact ((hq2.const_mul _).neg).const_mul _

private theorem o6ExactGaugeBField_diff (t : ℝ) {y : Fin 5 → ℝ} (hy : y ∈ dualS5RegularSet)
    (lam mu nu : Fin 5) :
    DifferentiableAt ℝ (fun s ↦ o6ExactGaugeBField t (Function.update y lam s) mu nu) (y lam) := by
  have hc : ∀ idx : Fin 5, Differentiable ℝ (fun s : ℝ ↦ Function.update y lam s idx) :=
    fun idx ↦ by
      by_cases h : idx = lam
      · subst h; simp
      · simp [Function.update_of_ne h]
  have hy' := (mem_dualS5RegularSet_iff y).mp hy
  have hs0 : Real.sin (y 0) ≠ 0 := (hy' 0).1
  have hc1 : Real.cos (y 1) ≠ 0 := (hy' 1).2
  have hc2 : Real.cos (y 2) ≠ 0 := (hy' 2).2
  have h1S : 1 - Real.sin (y 0) ^ 2 * Real.sin (y 1) ^ 2 ≠ 0 := one_sub_sin12_ne_zero hy
  have h1κS : 1 - (-Real.tanh t) ^ 2 * (Real.sin (y 0) ^ 2 * Real.sin (y 1) ^ 2) ≠ 0 := by
    simpa [neg_sq] using (one_sub_tanh_sq_sin12_pos t y).ne'
  have hS_diff : Differentiable ℝ (fun s : ℝ ↦
      Real.sin (Function.update y lam s 0) ^ 2 * Real.sin (Function.update y lam s 1) ^ 2) :=
    ((Real.differentiable_sin.comp (hc 0)).pow 2).mul ((Real.differentiable_sin.comp (hc 1)).pow 2)
  have hg03 : DifferentiableAt ℝ (fun s : ℝ ↦
      Complex.ofReal (Real.cos (Function.update y lam s 0) /
        (Real.sin (Function.update y lam s 0) *
          (1 - Real.sin (Function.update y lam s 0) ^ 2 *
            Real.sin (Function.update y lam s 1) ^ 2) *
          (1 - (-Real.tanh t) ^ 2 * (Real.sin (Function.update y lam s 0) ^ 2 *
            Real.sin (Function.update y lam s 1) ^ 2))) *
        (1 - (-Real.tanh t) ^ 2 * (Real.sin (Function.update y lam s 0) ^ 2 *
          Real.sin (Function.update y lam s 1) ^ 2) ^ 2))) (y lam) := by
    refine Complex.ofRealCLM.differentiableAt.comp (y lam) (DifferentiableAt.mul ?_ ?_)
    · refine DifferentiableAt.div (Real.differentiable_cos.comp (hc 0) _) ?_ ?_
      · exact ((((Real.differentiable_sin.comp (hc 0)).mul
          ((differentiable_const 1).sub hS_diff)).mul
            ((differentiable_const 1).sub ((differentiable_const ((-Real.tanh t) ^ 2)).mul
              hS_diff)))) (y lam)
      · simpa [Function.update_eq_self] using mul_ne_zero (mul_ne_zero hs0 h1S) h1κS
    · exact ((differentiable_const 1).sub ((differentiable_const ((-Real.tanh t) ^ 2)).mul
        (hS_diff.pow 2))) (y lam)
  have hg13 : DifferentiableAt ℝ (fun s : ℝ ↦
      Complex.ofReal (Real.sin (Function.update y lam s 1) /
        (Real.cos (Function.update y lam s 1) *
          (1 - Real.sin (Function.update y lam s 0) ^ 2 *
            Real.sin (Function.update y lam s 1) ^ 2) *
          (1 - (-Real.tanh t) ^ 2 * (Real.sin (Function.update y lam s 0) ^ 2 *
            Real.sin (Function.update y lam s 1) ^ 2))) *
        (1 - Real.sin (Function.update y lam s 0) ^ 2 -
          (-Real.tanh t) ^ 2 * Real.sin (Function.update y lam s 0) ^ 2 +
          2 * (-Real.tanh t) ^ 2 * Real.sin (Function.update y lam s 0) ^ 2 *
            (Real.sin (Function.update y lam s 0) ^ 2 * Real.sin (Function.update y lam s 1) ^ 2) -
          (-Real.tanh t) ^ 2 * (Real.sin (Function.update y lam s 0) ^ 2 *
            Real.sin (Function.update y lam s 1) ^ 2) ^ 2))) (y lam) := by
    refine Complex.ofRealCLM.differentiableAt.comp (y lam) (DifferentiableAt.mul ?_ ?_)
    · refine DifferentiableAt.div (Real.differentiable_sin.comp (hc 1) _) ?_ ?_
      · exact ((((Real.differentiable_cos.comp (hc 1)).mul
          ((differentiable_const 1).sub hS_diff)).mul
            ((differentiable_const 1).sub ((differentiable_const ((-Real.tanh t) ^ 2)).mul
              hS_diff)))) (y lam)
      · simpa [Function.update_eq_self] using mul_ne_zero (mul_ne_zero hc1 h1S) h1κS
    · exact (((((differentiable_const 1).sub ((Real.differentiable_sin.comp (hc 0)).pow 2)).sub
        ((differentiable_const ((-Real.tanh t) ^ 2)).mul
          ((Real.differentiable_sin.comp (hc 0)).pow 2))).add
        (((differentiable_const (2 * (-Real.tanh t) ^ 2)).mul
          ((Real.differentiable_sin.comp (hc 0)).pow 2)).mul hS_diff)).sub
        ((differentiable_const ((-Real.tanh t) ^ 2)).mul (hS_diff.pow 2))) (y lam)
  have hg24 : DifferentiableAt ℝ (fun s : ℝ ↦
      Complex.ofReal (Real.tan (Function.update y lam s 2))) (y lam) := by
    refine Complex.ofRealCLM.differentiableAt.comp (y lam) ?_
    by_cases h : lam = 2
    · subst h
      convert Real.differentiableAt_sin.fun_div Real.differentiableAt_cos hc2 using 1
      ext s
      change Real.tan (Function.update y 2 s 2) = Real.sin s / Real.cos s
      rw [Function.update_self, Real.tan_eq_sin_div_cos]
    · simp only [Function.update_of_ne (Ne.symm h)]; exact differentiableAt_const _
  rcases fin5_cases_or mu with rfl | rfl | rfl | rfl | rfl <;>
    rcases fin5_cases_or nu with rfl | rfl | rfl | rfl | rfl <;>
    simp only [o6ExactGaugeBField_apply, mat5_row_apply, fin5_vec_apply]
  all_goals first
    | exact differentiableAt_const _
    | exact hg03.const_mul _
    | exact (hg03.const_mul _).neg
    | exact hg13.const_mul _
    | exact (hg13.const_mul _).neg
    | exact hg24.const_mul _
    | exact (hg24.const_mul _).neg

private theorem dualS5BFieldScaled_tdiff (t : ℝ) (θ : Fin 5 → ℝ) (mu nu : Fin 5) :
    DifferentiableAt ℝ (fun s ↦ dualS5BFieldScaled (-Real.tanh s) θ mu nu) t := by
  have hd1 : ∀ s : ℝ, 1 - (-Real.tanh s) ^ 2 * (Real.sin (θ 0) ^ 2) ^ 2 *
      Real.sin (θ 1) ^ 2 ≠ 0 :=
    fun s ↦ by
      have hs0sq : (Real.sin (θ 0) ^ 2) ^ 2 ≤ 1 := by
        simpa [sq] using mul_le_mul (Real.sin_sq_le_one _) (Real.sin_sq_le_one _)
          (sq_nonneg _) zero_le_one
      have hp := one_sub_tanh_sq_prod_pos' s (Real.sin (θ 0) ^ 2) (Real.sin (θ 1)) 1
        hs0sq (Real.sin_sq_le_one _) (by norm_num)
      linarith
  have hd2 : ∀ s : ℝ, 1 - (-Real.tanh s) ^ 2 * (Real.sin (θ 0) ^ 2) ^ 2 *
      (Real.sin (θ 1) ^ 2) ^ 2 * Real.sin (θ 2) ^ 2 ≠ 0 := fun s ↦ by
    have hs0sq : (Real.sin (θ 0) ^ 2) ^ 2 ≤ 1 := by
      simpa [sq] using mul_le_mul (Real.sin_sq_le_one _) (Real.sin_sq_le_one _)
        (sq_nonneg _) zero_le_one
    have hs1sq : (Real.sin (θ 1) ^ 2) ^ 2 ≤ 1 := by
      simpa [sq] using mul_le_mul (Real.sin_sq_le_one _) (Real.sin_sq_le_one _)
        (sq_nonneg _) zero_le_one
    have hp := one_sub_tanh_sq_prod_pos' s (Real.sin (θ 0) ^ 2) (Real.sin (θ 1) ^ 2)
      (Real.sin (θ 2)) hs0sq hs1sq (Real.sin_sq_le_one _)
    linarith
  have hth_diff : Differentiable ℝ Real.tanh := fun s ↦ (Real.hasDerivAt_tanh s).differentiableAt
  have hth_c : Differentiable ℝ (fun s : ℝ ↦ Complex.ofReal (-Real.tanh s)) :=
    Complex.ofRealCLM.differentiable.comp (Differentiable.neg hth_diff)
  have hq1 : DifferentiableAt ℝ (fun s : ℝ ↦
      Complex.ofReal ((Real.sin (θ 0) ^ 2) ^ 2 * Real.sin (2 * θ 1) /
        (1 - (-Real.tanh s) ^ 2 * (Real.sin (θ 0) ^ 2) ^ 2 * Real.sin (θ 1) ^ 2))) t :=
    Complex.ofRealCLM.differentiableAt.comp t ((differentiableAt_const _).div
      ((differentiableAt_const 1).sub
        ((((Differentiable.neg hth_diff).pow 2 t).mul_const _).mul_const _))
      (hd1 t))
  have hq2 : DifferentiableAt ℝ (fun s : ℝ ↦
      Complex.ofReal ((Real.sin (θ 0) ^ 2) ^ 2 * (Real.sin (θ 1) ^ 2) ^ 2 * Real.sin (2 * θ 2) /
        (1 - (-Real.tanh s) ^ 2 * (Real.sin (θ 0) ^ 2) ^ 2 * (Real.sin (θ 1) ^ 2) ^ 2 *
          Real.sin (θ 2) ^ 2))) t :=
    Complex.ofRealCLM.differentiableAt.comp t ((differentiableAt_const _).div
      ((differentiableAt_const 1).sub
        (((((Differentiable.neg hth_diff).pow 2 t).mul_const _).mul_const _).mul_const
          _))
      (hd2 t))
  rcases fin5_cases_or mu with rfl | rfl | rfl | rfl | rfl <;>
    rcases fin5_cases_or nu with rfl | rfl | rfl | rfl | rfl <;>
    simp only [dualS5BFieldScaled_apply, dualS5BField_apply, mat5_row_apply, fin5_vec_apply]
  all_goals first
    | exact differentiableAt_const _
    | exact (((((hth_c t).pow 2).const_mul Complex.I).div_const 2).neg.mul hq1).const_mul 4
    | exact ((((((hth_c t).pow 2).const_mul Complex.I).div_const 2).neg.mul hq1).neg).const_mul 4
    | exact (((((hth_c t).pow 2).const_mul Complex.I).div_const 2).neg.mul hq2).const_mul 4
    | exact ((((((hth_c t).pow 2).const_mul Complex.I).div_const 2).neg.mul hq2).neg).const_mul 4

private theorem sinProdSq_three_one' (θ : Fin 3 → ℝ) : sinProdSq 3 θ 1 = Real.sin (θ 0) ^ 2 := by
  rw [sinProdSq_apply]
  have hs : Finset.univ.filter (· < (1 : Fin 3)) = {0} := by
    ext j; fin_cases j <;> simp
  rw [hs, Finset.prod_singleton]

private theorem sinProdSq_three_two' (θ : Fin 3 → ℝ) :
    sinProdSq 3 θ 2 = Real.sin (θ 0) ^ 2 * Real.sin (θ 1) ^ 2 := by
  rw [sinProdSq_apply]
  have hs : Finset.univ.filter (· < (2 : Fin 3)) = {0, 1} := by
    ext j; fin_cases j <;> simp
  rw [hs, Finset.prod_pair (by decide)]

private theorem dualS5Omega_diff (t : ℝ) (θ : Fin 5 → ℝ) (mu nu : Fin 5) :
    DifferentiableAt ℝ (fun s ↦ dualS5Omega (-Real.tanh t)
      (Function.update θ mu s) nu) (θ mu) := by
  have hc : ∀ idx : Fin 5, Differentiable ℝ (fun s : ℝ ↦ Function.update θ mu s idx) :=
    fun idx ↦ by
      by_cases h : idx = mu
      · subst h; simp
      · simp [Function.update_of_ne h]
  have hd1 : ∀ s : ℝ, 1 - (-Real.tanh t) ^ 2 * (Real.sin (Function.update θ mu s 0) ^ 2) ^ 2 *
      Real.sin (Function.update θ mu s 1) ^ 2 ≠ 0 := fun s ↦ by
    have hs0sq : (Real.sin (Function.update θ mu s 0) ^ 2) ^ 2 ≤ 1 := by
      simpa [sq] using mul_le_mul (Real.sin_sq_le_one _) (Real.sin_sq_le_one _)
        (sq_nonneg _) zero_le_one
    have hp := one_sub_tanh_sq_prod_pos' t (Real.sin (Function.update θ mu s 0) ^ 2)
      (Real.sin (Function.update θ mu s 1)) 1 hs0sq (Real.sin_sq_le_one _) (by norm_num)
    linarith
  have hd2 : ∀ s : ℝ, 1 - (-Real.tanh t) ^ 2 * (Real.sin (Function.update θ mu s 0) ^ 2) ^ 2 *
      (Real.sin (Function.update θ mu s 1) ^ 2) ^ 2 *
        Real.sin (Function.update θ mu s 2) ^ 2 ≠ 0 := fun s ↦ by
    have hs0sq : (Real.sin (Function.update θ mu s 0) ^ 2) ^ 2 ≤ 1 := by
      simpa [sq] using mul_le_mul (Real.sin_sq_le_one _) (Real.sin_sq_le_one _)
        (sq_nonneg _) zero_le_one
    have hs1sq : (Real.sin (Function.update θ mu s 1) ^ 2) ^ 2 ≤ 1 := by
      simpa [sq] using mul_le_mul (Real.sin_sq_le_one _) (Real.sin_sq_le_one _)
        (sq_nonneg _) zero_le_one
    have hp := one_sub_tanh_sq_prod_pos' t (Real.sin (Function.update θ mu s 0) ^ 2)
      (Real.sin (Function.update θ mu s 1) ^ 2) (Real.sin (Function.update θ mu s 2))
      hs0sq hs1sq (Real.sin_sq_le_one _)
    linarith
  have hS1_diff : DifferentiableAt ℝ (fun s : ℝ ↦
      3 * (-Real.tanh t * Real.sin (Function.update θ mu s 0) ^ 2 *
        (1 - (-Real.tanh t) ^ 2 * (Real.sin (Function.update θ mu s 0) ^ 2) ^ 2 *
          Real.sin (Function.update θ mu s 1) ^ 2)⁻¹) *
        Real.cos (Function.update θ mu s 1) ^ 2) (θ mu) := by
    refine (((((differentiable_const (-Real.tanh t)).mul
      ((Real.differentiable_sin.comp (hc 0)).pow 2)) (θ mu)).mul
        (DifferentiableAt.inv (((differentiable_const 1).sub
          (((differentiable_const ((-Real.tanh t) ^ 2)).mul
            (((Real.differentiable_sin.comp (hc 0)).pow 2).pow 2)).mul
              ((Real.differentiable_sin.comp (hc 1)).pow 2))) (θ mu)) (hd1 _))).const_mul 3).mul
      (((Real.differentiable_cos.comp (hc 1)).pow 2) (θ mu))
  have hS2_diff : DifferentiableAt ℝ (fun s : ℝ ↦
      (-Real.tanh t * (Real.sin (Function.update θ mu s 0) ^ 2 *
          Real.sin (Function.update θ mu s 1) ^ 2) *
        (1 - (-Real.tanh t) ^ 2 * (Real.sin (Function.update θ mu s 0) ^ 2 *
          Real.sin (Function.update θ mu s 1) ^ 2) ^ 2 *
            Real.sin (Function.update θ mu s 2) ^ 2)⁻¹) *
        Real.cos (Function.update θ mu s 2) ^ 2) (θ mu) := by
    have hP2 := ((Real.differentiable_sin.comp (hc 0)).pow 2).mul
      ((Real.differentiable_sin.comp (hc 1)).pow 2)
    have hden2 : Differentiable ℝ (fun s : ℝ ↦ 1 - (-Real.tanh t) ^ 2 *
        (Real.sin (Function.update θ mu s 0) ^ 2 * Real.sin (Function.update θ mu s 1) ^ 2) ^ 2 *
          Real.sin (Function.update θ mu s 2) ^ 2) :=
      (differentiable_const 1).sub
        (((differentiable_const ((-Real.tanh t) ^ 2)).mul (hP2.pow 2)).mul
          ((Real.differentiable_sin.comp (hc 2)).pow 2))
    have hsqmul : ∀ a b : ℝ, (a * b) ^ 2 = a ^ 2 * b ^ 2 := fun a b ↦ by ring
    refine (((((differentiable_const (-Real.tanh t)).mul hP2) (θ mu)).mul
      ((hden2 (θ mu)).inv (by simpa [hsqmul, mul_assoc] using hd2 (θ mu)))).mul
        (((Real.differentiable_cos.comp (hc 2)).pow 2) (θ mu)))
  have hcons3 : ∀ (a b c : ℝ),
      (![a, b, c] : Fin 3 → ℝ) 0 = a ∧ (![a, b, c] : Fin 3 → ℝ) 1 = b ∧
      (![a, b, c] : Fin 3 → ℝ) 2 = c := fun _ _ _ ↦ ⟨rfl, rfl, rfl⟩
  fin_cases nu <;> dsimp only
  · simp [dualS5Omega_apply]
  · simp [dualS5Omega_apply]
  · simp [dualS5Omega_apply]
  · have hfun : (fun s ↦ dualS5Omega (-Real.tanh t) (Function.update θ mu s) 3) =
        fun s ↦ Complex.I * Complex.ofReal
          (3 * (-Real.tanh t * Real.sin (Function.update θ mu s 0) ^ 2 *
            (1 - (-Real.tanh t) ^ 2 * (Real.sin (Function.update θ mu s 0) ^ 2) ^ 2 *
              Real.sin (Function.update θ mu s 1) ^ 2)⁻¹) *
            Real.cos (Function.update θ mu s 1) ^ 2) := by
      ext s
      simp only [dualS5Omega_apply, ↓reduceIte, sphereS_apply, sphereF_apply,
        sinProdSq_three_one', hcons3]
    change DifferentiableAt ℝ (fun s ↦ dualS5Omega (-Real.tanh t) (Function.update θ mu s) 3) (θ mu)
    rw [hfun]
    exact (Complex.ofRealCLM.differentiableAt.comp (θ mu) hS1_diff).const_mul Complex.I
  · have hfun : (fun s ↦ dualS5Omega (-Real.tanh t) (Function.update θ mu s) 4) =
        fun s ↦ Complex.I * Complex.ofReal
          ((-Real.tanh t * (Real.sin (Function.update θ mu s 0) ^ 2 *
              Real.sin (Function.update θ mu s 1) ^ 2) *
            (1 - (-Real.tanh t) ^ 2 * (Real.sin (Function.update θ mu s 0) ^ 2 *
              Real.sin (Function.update θ mu s 1) ^ 2) ^ 2 *
                Real.sin (Function.update θ mu s 2) ^ 2)⁻¹) *
            Real.cos (Function.update θ mu s 2) ^ 2) := by
      ext s
      simp only [dualS5Omega_apply, Fin.reduceEq, ↓reduceIte, sphereS_apply, sphereF_apply,
        sinProdSq_three_two', hcons3]
    change DifferentiableAt ℝ (fun s ↦ dualS5Omega (-Real.tanh t) (Function.update θ mu s) 4) (θ mu)
    rw [hfun]
    exact (Complex.ofRealCLM.differentiableAt.comp (θ mu) hS2_diff).const_mul Complex.I

private theorem o6ExactGaugeOmegaShift_diff (t : ℝ) (θ : Fin 5 → ℝ) (mu nu : Fin 5) :
    DifferentiableAt ℝ (fun s ↦ o6ExactGaugeOmegaShift t (Function.update θ mu s) nu) (θ mu) := by
  have hc : ∀ idx : Fin 5, Differentiable ℝ (fun s : ℝ ↦ Function.update θ mu s idx) :=
    fun idx ↦ by
      by_cases h : idx = mu
      · subst h; simp
      · simp [Function.update_of_ne h]
  have hS := ((Real.differentiable_sin.comp (hc 0)).pow 2).mul
    ((Real.differentiable_sin.comp (hc 1)).pow 2)
  have hden_ne : ∀ s : ℝ,
      1 - Real.tanh t ^ 2 * (Real.sin (Function.update θ mu s 0) ^ 2 *
        Real.sin (Function.update θ mu s 1) ^ 2) ≠ 0 :=
    fun s ↦ (one_sub_tanh_sq_sin12_pos t (Function.update θ mu s)).ne'
  have hq : DifferentiableAt ℝ (fun s : ℝ ↦
      Real.tanh t * (1 - Real.tanh t ^ 2) *
        (Real.sin (Function.update θ mu s 0) ^ 2 * Real.sin (Function.update θ mu s 1) ^ 2) /
      (1 - Real.tanh t ^ 2 * (Real.sin (Function.update θ mu s 0) ^ 2 *
        Real.sin (Function.update θ mu s 1) ^ 2))) (θ mu) :=
    ((differentiable_const (Real.tanh t * (1 - Real.tanh t ^ 2))).mul hS _).div
      ((differentiable_const 1).sub ((differentiable_const (Real.tanh t ^ 2)).mul hS) _)
      (hden_ne _)
  rcases fin5_cases_or nu with rfl | rfl | rfl | rfl | rfl <;>
    simp only [o6ExactGaugeOmegaShift_apply, fin5_vec_apply]
  · exact differentiableAt_const _
  · exact differentiableAt_const _
  · exact differentiableAt_const _
  · exact (Complex.ofRealCLM.differentiableAt.comp (θ mu) hq).const_mul _
  · exact differentiableAt_const _

private theorem o6ExactGaugeBField_tdiff_and_dt {t : ℝ} {θ : Fin 5 → ℝ}
    (hθ : θ ∈ dualS5RegularSet) (mu nu : Fin 5) :
    DifferentiableAt ℝ (fun s ↦ o6ExactGaugeBField s θ mu nu) t ∧
      deriv (fun s ↦ o6ExactGaugeBField s θ mu nu) t =
        coordDeriv mu (fun y ↦ o6ExactGaugeOmegaShift t y nu) θ -
          coordDeriv nu (fun y ↦ o6ExactGaugeOmegaShift t y mu) θ := by
  set s1 := Real.sin (θ 0) ^ 2
  set s2 := Real.sin (θ 1) ^ 2
  set S := s1 * s2
  have hθ' := (mem_dualS5RegularSet_iff θ).mp hθ
  have hs0 : Real.sin (θ 0) ≠ 0 := (hθ' 0).1
  have hc1 : Real.cos (θ 1) ≠ 0 := (hθ' 1).2
  have h1S : 1 - S ≠ 0 := one_sub_sin12_ne_zero hθ
  have h1κS : ∀ s : ℝ, 1 - Real.tanh s ^ 2 * S ≠ 0 :=
    fun s ↦ (one_sub_tanh_sq_sin12_pos s θ).ne'
  have hth2 := hasDerivAt_tanh_sq' t
  have hden_d : HasDerivAt (fun s : ℝ ↦ 1 - Real.tanh s ^ 2 * S)
      (-(2 * Real.tanh t * (1 - Real.tanh t ^ 2) * S)) t := by
    simpa [mul_assoc] using (hth2.mul_const S).const_sub 1
  have h03_d : HasDerivAt (fun s : ℝ ↦
      Real.cos (θ 0) / (Real.sin (θ 0) * (1 - S) * (1 - Real.tanh s ^ 2 * S)) *
        (1 - Real.tanh s ^ 2 * S ^ 2))
      (2 * Real.tanh t * (1 - Real.tanh t ^ 2) * (Real.sin (θ 0) * Real.cos (θ 0) * s2) /
        (1 - Real.tanh t ^ 2 * S) ^ 2) t := by
    let g := fun s : ℝ ↦ (1 - Real.tanh s ^ 2 * S ^ 2) / (1 - Real.tanh s ^ 2 * S)
    have hnum_d : HasDerivAt (fun s : ℝ ↦ 1 - Real.tanh s ^ 2 * S ^ 2)
        (-(2 * Real.tanh t * (1 - Real.tanh t ^ 2) * S ^ 2)) t := by
      simpa [mul_assoc] using (hth2.mul_const (S ^ 2)).const_sub 1
    have hg_d := (hnum_d.fun_div hden_d (h1κS t)).congr_deriv (show
        (-(2 * Real.tanh t * (1 - Real.tanh t ^ 2) * S ^ 2) * (1 - Real.tanh t ^ 2 * S) -
          (1 - Real.tanh t ^ 2 * S ^ 2) * (-(2 * Real.tanh t * (1 - Real.tanh t ^ 2) * S))) /
          (1 - Real.tanh t ^ 2 * S) ^ 2 =
        2 * Real.tanh t * (1 - Real.tanh t ^ 2) * S * (1 - S) / (1 - Real.tanh t ^ 2 * S) ^ 2 by
      field_simp [h1κS t]; ring)
    have hfun : (fun s : ℝ ↦
        Real.cos (θ 0) / (Real.sin (θ 0) * (1 - S) * (1 - Real.tanh s ^ 2 * S)) *
          (1 - Real.tanh s ^ 2 * S ^ 2)) =
        fun s : ℝ ↦ (Real.cos (θ 0) / (Real.sin (θ 0) * (1 - S))) * g s := by
      ext s; dsimp only [g]; field_simp [hs0, h1S, h1κS s]
    rw [hfun]
    refine (hg_d.const_mul _).congr_deriv ?_
    field_simp [hs0, h1S, h1κS t]; dsimp only [S, s1]; ring
  have h13_d : HasDerivAt (fun s : ℝ ↦
      Real.sin (θ 1) / (Real.cos (θ 1) * (1 - S) * (1 - Real.tanh s ^ 2 * S)) *
        (1 - s1 - Real.tanh s ^ 2 * s1 + 2 * Real.tanh s ^ 2 * s1 * S -
          Real.tanh s ^ 2 * S ^ 2))
      (-(2 * Real.tanh t * (1 - Real.tanh t ^ 2) * (s1 * Real.sin (θ 1) * Real.cos (θ 1)) /
        (1 - Real.tanh t ^ 2 * S) ^ 2)) t := by
    let k1 : ℝ := s1 - 2 * s1 * S + S ^ 2
    let g := fun s : ℝ ↦ (1 - s1 - Real.tanh s ^ 2 * k1) / (1 - Real.tanh s ^ 2 * S)
    have hc1_sq : Real.cos (θ 1) ^ 2 = 1 - s2 := by
      dsimp only [s2]; linarith [Real.sin_sq_add_cos_sq (θ 1)]
    have hnum_d : HasDerivAt (fun s : ℝ ↦ 1 - s1 - Real.tanh s ^ 2 * k1)
        (-(2 * Real.tanh t * (1 - Real.tanh t ^ 2) * k1)) t := by
      simpa [mul_assoc] using (hth2.mul_const k1).const_sub (1 - s1)
    have hg_d := (hnum_d.fun_div hden_d (h1κS t)).congr_deriv (show
        (-(2 * Real.tanh t * (1 - Real.tanh t ^ 2) * k1) * (1 - Real.tanh t ^ 2 * S) -
          (1 - s1 - Real.tanh t ^ 2 * k1) * (-(2 * Real.tanh t * (1 - Real.tanh t ^ 2) * S))) /
          (1 - Real.tanh t ^ 2 * S) ^ 2 =
        -(2 * Real.tanh t * (1 - Real.tanh t ^ 2) * (1 - S) * (s1 * Real.cos (θ 1) ^ 2) /
          (1 - Real.tanh t ^ 2 * S) ^ 2) by
      dsimp only [k1, S]; rw [hc1_sq]; field_simp [h1κS t]; ring)
    have hfun : (fun s : ℝ ↦
        Real.sin (θ 1) / (Real.cos (θ 1) * (1 - S) * (1 - Real.tanh s ^ 2 * S)) *
          (1 - s1 - Real.tanh s ^ 2 * s1 + 2 * Real.tanh s ^ 2 * s1 * S -
            Real.tanh s ^ 2 * S ^ 2)) =
        fun s : ℝ ↦ (Real.sin (θ 1) / (Real.cos (θ 1) * (1 - S))) * g s := by
      ext s; dsimp only [g, k1]; field_simp [hc1, h1S, h1κS s]; ring
    rw [hfun]
    refine (hg_d.const_mul _).congr_deriv ?_
    field_simp [hc1, h1S, h1κS t]
  have hd_shift0 : coordDeriv 0 (fun y ↦ o6ExactGaugeOmegaShift t y 3) θ =
      4 * Complex.I * Complex.ofReal
        (Real.tanh t * (1 - Real.tanh t ^ 2) * (2 * Real.sin (θ 0) * Real.cos (θ 0) * s2) /
          (1 - Real.tanh t ^ 2 * S) ^ 2) := by
    rw [coordDeriv_apply]
    have hfun : (fun s : ℝ ↦ o6ExactGaugeOmegaShift t (Function.update θ 0 s) 3) =
        fun s ↦ 4 * Complex.I * Complex.ofReal
          (Real.tanh t * (1 - Real.tanh t ^ 2) * (Real.sin s ^ 2 * s2) /
            (1 - Real.tanh t ^ 2 * (Real.sin s ^ 2 * s2))) := by
      ext s; simp [o6ExactGaugeOmegaShift_apply, s2]
    have hs_d := (hasDerivAt_sin_sq' (θ 0)).mul_const s2
    have hnum := hs_d.const_mul (Real.tanh t * (1 - Real.tanh t ^ 2))
    have hden := (hs_d.const_mul (Real.tanh t ^ 2)).const_sub 1
    have hq := (hnum.fun_div hden (h1κS t)).congr_deriv (show
        (Real.tanh t * (1 - Real.tanh t ^ 2) * (2 * Real.sin (θ 0) * Real.cos (θ 0) * s2) *
          (1 - Real.tanh t ^ 2 * (Real.sin (θ 0) ^ 2 * s2)) -
          Real.tanh t * (1 - Real.tanh t ^ 2) * (Real.sin (θ 0) ^ 2 * s2) *
            (-(Real.tanh t ^ 2 * (2 * Real.sin (θ 0) * Real.cos (θ 0) * s2)))) /
          (1 - Real.tanh t ^ 2 * (Real.sin (θ 0) ^ 2 * s2)) ^ 2 =
        Real.tanh t * (1 - Real.tanh t ^ 2) * (2 * Real.sin (θ 0) * Real.cos (θ 0) * s2) /
          (1 - Real.tanh t ^ 2 * S) ^ 2 by
      dsimp only [S, s1]; field_simp [h1κS t]; ring)
    rw [hfun, (hq.ofReal_comp.const_mul (4 * Complex.I)).deriv]
  have hd_shift1 : coordDeriv 1 (fun y ↦ o6ExactGaugeOmegaShift t y 3) θ =
      4 * Complex.I * Complex.ofReal
        (Real.tanh t * (1 - Real.tanh t ^ 2) * (s1 * (2 * Real.sin (θ 1) * Real.cos (θ 1))) /
          (1 - Real.tanh t ^ 2 * S) ^ 2) := by
    rw [coordDeriv_apply]
    have hfun : (fun s : ℝ ↦ o6ExactGaugeOmegaShift t (Function.update θ 1 s) 3) =
        fun s ↦ 4 * Complex.I * Complex.ofReal
          (Real.tanh t * (1 - Real.tanh t ^ 2) * (s1 * Real.sin s ^ 2) /
            (1 - Real.tanh t ^ 2 * (s1 * Real.sin s ^ 2))) := by
      ext s; simp [o6ExactGaugeOmegaShift_apply, s1]
    have hs_d := (hasDerivAt_sin_sq' (θ 1)).const_mul s1
    have hnum := hs_d.const_mul (Real.tanh t * (1 - Real.tanh t ^ 2))
    have hden := (hs_d.const_mul (Real.tanh t ^ 2)).const_sub 1
    have hq := (hnum.fun_div hden (h1κS t)).congr_deriv (show
        (Real.tanh t * (1 - Real.tanh t ^ 2) * (s1 * (2 * Real.sin (θ 1) * Real.cos (θ 1))) *
          (1 - Real.tanh t ^ 2 * (s1 * Real.sin (θ 1) ^ 2)) -
          Real.tanh t * (1 - Real.tanh t ^ 2) * (s1 * Real.sin (θ 1) ^ 2) *
            (-(Real.tanh t ^ 2 * (s1 * (2 * Real.sin (θ 1) * Real.cos (θ 1)))))) /
          (1 - Real.tanh t ^ 2 * (s1 * Real.sin (θ 1) ^ 2)) ^ 2 =
        Real.tanh t * (1 - Real.tanh t ^ 2) * (s1 * (2 * Real.sin (θ 1) * Real.cos (θ 1))) /
          (1 - Real.tanh t ^ 2 * S) ^ 2 by
      dsimp only [S, s2]; field_simp [h1κS t]; ring)
    rw [hfun, (hq.ofReal_comp.const_mul (4 * Complex.I)).deriv]
  have hd_indep : ∀ a : Fin 5, a ≠ 0 → a ≠ 1 →
      coordDeriv a (fun y ↦ o6ExactGaugeOmegaShift t y 3) θ = 0 := fun a ha0 ha1 ↦
    coordDeriv_of_indep a _ θ fun s ↦ by
      simp [o6ExactGaugeOmegaShift_apply, Function.update_of_ne ha0.symm,
        Function.update_of_ne ha1.symm]
  have hd03_c : HasDerivAt (fun s : ℝ ↦ o6ExactGaugeBField s θ 0 3)
      (coordDeriv 0 (fun y ↦ o6ExactGaugeOmegaShift t y 3) θ) t := by
    have hfun : (fun s : ℝ ↦ o6ExactGaugeBField s θ 0 3) = fun s ↦ 4 * Complex.I * Complex.ofReal
        (Real.cos (θ 0) / (Real.sin (θ 0) * (1 - S) * (1 - Real.tanh s ^ 2 * S)) *
          (1 - Real.tanh s ^ 2 * S ^ 2)) := by
      ext s; simp [o6ExactGaugeBField_apply, s1, s2, S]
    have hval : 4 * Complex.I * Complex.ofReal (2 * Real.tanh t * (1 - Real.tanh t ^ 2) *
          (Real.sin (θ 0) * Real.cos (θ 0) * s2) / (1 - Real.tanh t ^ 2 * S) ^ 2) =
        coordDeriv 0 (fun y ↦ o6ExactGaugeOmegaShift t y 3) θ := by
      rw [hd_shift0]; congr 2; ring
    rw [hfun, ← hval]
    exact h03_d.ofReal_comp.const_mul (4 * Complex.I)
  have hd13_c : HasDerivAt (fun s : ℝ ↦ o6ExactGaugeBField s θ 1 3)
      (coordDeriv 1 (fun y ↦ o6ExactGaugeOmegaShift t y 3) θ) t := by
    have hfun : (fun s : ℝ ↦ o6ExactGaugeBField s θ 1 3) = fun s ↦ -4 * Complex.I * Complex.ofReal
        (Real.sin (θ 1) / (Real.cos (θ 1) * (1 - S) * (1 - Real.tanh s ^ 2 * S)) *
          (1 - s1 - Real.tanh s ^ 2 * s1 + 2 * Real.tanh s ^ 2 * s1 * S -
            Real.tanh s ^ 2 * S ^ 2)) := by
      ext s; simp [o6ExactGaugeBField_apply, s1, s2, S]
    have hval : -4 * Complex.I * Complex.ofReal (-(2 * Real.tanh t * (1 - Real.tanh t ^ 2) *
          (s1 * Real.sin (θ 1) * Real.cos (θ 1)) / (1 - Real.tanh t ^ 2 * S) ^ 2)) =
        coordDeriv 1 (fun y ↦ o6ExactGaugeOmegaShift t y 3) θ := by
      have hr : 2 * Real.tanh t * (1 - Real.tanh t ^ 2) *
            (s1 * Real.sin (θ 1) * Real.cos (θ 1)) / (1 - Real.tanh t ^ 2 * S) ^ 2 =
          Real.tanh t * (1 - Real.tanh t ^ 2) * (s1 * (2 * Real.sin (θ 1) * Real.cos (θ 1))) /
            (1 - Real.tanh t ^ 2 * S) ^ 2 := by ring
      rw [hd_shift1, Complex.ofReal_neg, hr]; ring
    rw [hfun, ← hval]
    exact h13_d.ofReal_comp.const_mul (-4 * Complex.I)
  rcases fin5_cases_or mu with rfl | rfl | rfl | rfl | rfl <;>
    rcases fin5_cases_or nu with rfl | rfl | rfl | rfl | rfl
  · simp only [o6ExactGaugeBField_apply, o6ExactGaugeOmegaShift_apply, mat5_row_apply,
      fin5_vec_apply, differentiableAt_const, deriv_const, coordDeriv_const, sub_self, and_self]
  · simp only [o6ExactGaugeBField_apply, o6ExactGaugeOmegaShift_apply, mat5_row_apply,
      fin5_vec_apply, differentiableAt_const, deriv_const, coordDeriv_const, sub_self, and_self]
  · simp only [o6ExactGaugeBField_apply, o6ExactGaugeOmegaShift_apply, mat5_row_apply,
      fin5_vec_apply, differentiableAt_const, deriv_const, coordDeriv_const, sub_self, and_self]
  · refine ⟨hd03_c.differentiableAt, ?_⟩
    rw [hd03_c.deriv]
    have h0 : coordDeriv 3 (fun y ↦ o6ExactGaugeOmegaShift t y 0) θ = 0 := by
      simp only [o6ExactGaugeOmegaShift_apply, fin5_vec_apply, coordDeriv_const]
    rw [h0, sub_zero]
  · simp only [o6ExactGaugeBField_apply, o6ExactGaugeOmegaShift_apply, mat5_row_apply,
      fin5_vec_apply, differentiableAt_const, deriv_const, coordDeriv_const, sub_self, and_self]
  · simp only [o6ExactGaugeBField_apply, o6ExactGaugeOmegaShift_apply, mat5_row_apply,
      fin5_vec_apply, differentiableAt_const, deriv_const, coordDeriv_const, sub_self, and_self]
  · simp only [o6ExactGaugeBField_apply, o6ExactGaugeOmegaShift_apply, mat5_row_apply,
      fin5_vec_apply, differentiableAt_const, deriv_const, coordDeriv_const, sub_self, and_self]
  · simp only [o6ExactGaugeBField_apply, o6ExactGaugeOmegaShift_apply, mat5_row_apply,
      fin5_vec_apply, differentiableAt_const, deriv_const, coordDeriv_const, sub_self, and_self]
  · refine ⟨hd13_c.differentiableAt, ?_⟩
    rw [hd13_c.deriv]
    have h0 : coordDeriv 3 (fun y ↦ o6ExactGaugeOmegaShift t y 1) θ = 0 := by
      simp only [o6ExactGaugeOmegaShift_apply, fin5_vec_apply, coordDeriv_const]
    rw [h0, sub_zero]
  · simp only [o6ExactGaugeBField_apply, o6ExactGaugeOmegaShift_apply, mat5_row_apply,
      fin5_vec_apply, differentiableAt_const, deriv_const, coordDeriv_const, sub_self, and_self]
  · simp only [o6ExactGaugeBField_apply, o6ExactGaugeOmegaShift_apply, mat5_row_apply,
      fin5_vec_apply, differentiableAt_const, deriv_const, coordDeriv_const, sub_self, and_self]
  · simp only [o6ExactGaugeBField_apply, o6ExactGaugeOmegaShift_apply, mat5_row_apply,
      fin5_vec_apply, differentiableAt_const, deriv_const, coordDeriv_const, sub_self, and_self]
  · simp only [o6ExactGaugeBField_apply, o6ExactGaugeOmegaShift_apply, mat5_row_apply,
      fin5_vec_apply, differentiableAt_const, deriv_const, coordDeriv_const, sub_self, and_self]
  · simp only [o6ExactGaugeBField_apply, mat5_row_apply, fin5_vec_apply, differentiableAt_const,
      deriv_const, hd_indep 2 (by decide) (by decide), true_and]
    simp only [o6ExactGaugeOmegaShift_apply, fin5_vec_apply, coordDeriv_const, zero_sub, neg_zero]
  · have h24 : (fun s : ℝ ↦ o6ExactGaugeBField s θ 2 4) =
        fun _ ↦ 4 * Complex.I * Complex.ofReal (Real.tan (θ 2)) := by
      ext s; simp only [o6ExactGaugeBField_apply, mat5_row_apply, fin5_vec_apply]
    rw [h24]
    simp only [differentiableAt_const, deriv_const, o6ExactGaugeOmegaShift_apply, fin5_vec_apply,
      coordDeriv_const, sub_self, and_self]
  · have h30 : (fun s : ℝ ↦ o6ExactGaugeBField s θ 3 0) =
        fun s ↦ -o6ExactGaugeBField s θ 0 3 := by
      ext s; simp only [o6ExactGaugeBField_apply, mat5_row_apply, fin5_vec_apply]
    refine ⟨hd03_c.fun_neg.differentiableAt.congr_of_eventuallyEq
      (Eventually.of_forall (congr_fun h30)), ?_⟩
    rw [h30, hd03_c.fun_neg.deriv]
    have h0 : coordDeriv 3 (fun y ↦ o6ExactGaugeOmegaShift t y 0) θ = 0 := by
      simp only [o6ExactGaugeOmegaShift_apply, fin5_vec_apply, coordDeriv_const]
    rw [h0, zero_sub]
  · have h31 : (fun s : ℝ ↦ o6ExactGaugeBField s θ 3 1) =
        fun s ↦ -o6ExactGaugeBField s θ 1 3 := by
      ext s; simp only [o6ExactGaugeBField_apply, mat5_row_apply, fin5_vec_apply]
    refine ⟨hd13_c.fun_neg.differentiableAt.congr_of_eventuallyEq
      (Eventually.of_forall (congr_fun h31)), ?_⟩
    rw [h31, hd13_c.fun_neg.deriv]
    have h0 : coordDeriv 3 (fun y ↦ o6ExactGaugeOmegaShift t y 1) θ = 0 := by
      simp only [o6ExactGaugeOmegaShift_apply, fin5_vec_apply, coordDeriv_const]
    rw [h0, zero_sub]
  · simp only [o6ExactGaugeBField_apply, mat5_row_apply, fin5_vec_apply, differentiableAt_const,
      deriv_const, hd_indep 2 (by decide) (by decide), true_and]
    simp only [o6ExactGaugeOmegaShift_apply, fin5_vec_apply, coordDeriv_const, sub_zero]
  · simp only [o6ExactGaugeBField_apply, mat5_row_apply, fin5_vec_apply, differentiableAt_const,
      deriv_const, sub_self, and_self]
  · simp only [o6ExactGaugeBField_apply, mat5_row_apply, fin5_vec_apply, differentiableAt_const,
      deriv_const, hd_indep 4 (by decide) (by decide), true_and]
    simp only [o6ExactGaugeOmegaShift_apply, fin5_vec_apply, coordDeriv_const, sub_zero]
  · simp only [o6ExactGaugeBField_apply, o6ExactGaugeOmegaShift_apply, mat5_row_apply,
      fin5_vec_apply, differentiableAt_const, deriv_const, coordDeriv_const, sub_self, and_self]
  · simp only [o6ExactGaugeBField_apply, o6ExactGaugeOmegaShift_apply, mat5_row_apply,
      fin5_vec_apply, differentiableAt_const, deriv_const, coordDeriv_const, sub_self, and_self]
  · have h42 : (fun s : ℝ ↦ o6ExactGaugeBField s θ 4 2) =
        fun _ ↦ -(4 * Complex.I * Complex.ofReal (Real.tan (θ 2))) := by
      ext s; simp only [o6ExactGaugeBField_apply, mat5_row_apply, fin5_vec_apply]
    rw [h42]
    simp only [differentiableAt_const, deriv_const, o6ExactGaugeOmegaShift_apply, fin5_vec_apply,
      coordDeriv_const, sub_self, and_self]
  · simp only [o6ExactGaugeBField_apply, mat5_row_apply, fin5_vec_apply, differentiableAt_const,
      deriv_const, hd_indep 4 (by decide) (by decide), true_and]
    simp only [o6ExactGaugeOmegaShift_apply, fin5_vec_apply, coordDeriv_const, zero_sub, neg_zero]
  · simp only [o6ExactGaugeBField_apply, o6ExactGaugeOmegaShift_apply, mat5_row_apply,
      fin5_vec_apply, differentiableAt_const, deriv_const, coordDeriv_const, sub_self, and_self]

/-! ### 2. Exact-Gauge Pullback Flow Theorem -/

/-- Gauge-complete $4\times$-scaled $\mathrm{dual}\text{-}\mathbb{S}^5$ generalized Ricci flow
(matching the exact pullback target of `o6Dual_coord_pullback`, eqs. (3.39)–(3.40)): adding
`o6ExactGaugeBField t θ = d(o6ExactGaugeOneForm t θ)` preserves `SolvesGeneralizedRicciFlowOn`
with the compensated gauge 1-form `dualS5Omega (-tanh t) θ - o6ExactGaugeOmegaShift t θ`. -/
theorem dualS5Scaled_gauge_solvesGeneralizedRicciFlowOn :
    SolvesGeneralizedRicciFlowOn {t : ℝ | t < 0} dualS5RegularSet
      (fun t θ ↦ dualS5MetricScaled (-Real.tanh t) θ)
      (fun t θ ↦ dualS5BFieldScaled (-Real.tanh t) θ + o6ExactGaugeBField t θ)
      (fun t θ ↦ dualS5V (-Real.tanh t) θ)
      (fun t θ ↦ dualS5Omega (-Real.tanh t) θ - o6ExactGaugeOmegaShift t θ) := by
  rw [solvesGeneralizedRicciFlowOn_iff]; intro t ht θ hθ
  have hflow := (solvesGeneralizedRicciFlowOn_iff _ _ _ _ _ _).mp
    dualS5Scaled_solvesGeneralizedRicciFlowOn t ht θ hθ
  have hev : ∀ᶠ y in 𝓝 θ, y ∈ dualS5RegularSet := isOpen_dualS5RegularSet.mem_nhds hθ
  have hG_sym : ∀ᶠ y in 𝓝 θ, (dualS5MetricScaled (-Real.tanh t) y).IsSymm :=
    Eventually.of_forall fun y ↦ by
      rw [dualS5MetricScaled_def, dualS5Metric_def, ← Matrix.diagonal_smul]
      exact Matrix.isSymm_diagonal _
  have hC : ∀ᶠ y in 𝓝 θ, ∀ lam mu nu, hForm o6ExactGaugeBField t y lam mu nu = 0 :=
    hev.mono fun y hy lam mu nu ↦ by
      have hy' := (mem_dualS5RegularSet_iff y).mp hy
      have hs0 := (hy' 0).1
      have hc1 := (hy' 1).2
      have hc2 := (hy' 2).2
      have h1S := one_sub_sin12_ne_zero hy
      have h1κS : 1 - Real.tanh t ^ 2 * (Real.sin (y 0) ^ 2 * Real.sin (y 1) ^ 2) ≠ 0 :=
        (one_sub_tanh_sq_sin12_pos t y).ne'
      have hform := hForm_o6ExactGaugeBField hs0 hc1 hc2 h1S h1κS lam mu nu
      simpa only [hForm_apply] using hform
  exact solvesGeneralizedRicciFlowAt_add_exact hG_sym hC
    (Eventually.of_forall fun y lam mu nu ↦ dualS5BFieldScaled_diff t y lam mu nu)
    (hev.mono fun y hy lam mu nu ↦ o6ExactGaugeBField_diff t hy lam mu nu)
    (fun mu nu ↦ dualS5BFieldScaled_tdiff t θ mu nu)
    (fun mu nu ↦ (o6ExactGaugeBField_tdiff_and_dt hθ mu nu).1)
    (fun mu nu ↦ dualS5Omega_diff t θ mu nu)
    (fun mu nu ↦ o6ExactGaugeOmegaShift_diff t θ mu nu)
    (fun mu nu ↦ (o6ExactGaugeBField_tdiff_and_dt hθ mu nu).2)
    hflow

end Papers.arxiv_2505_22589
