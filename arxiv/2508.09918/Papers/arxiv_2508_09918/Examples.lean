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

public import Papers.arxiv_2508_09918.NonuniformObservability

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Examples of Uniform, Nonuniform, and Complete Observability

Explicit analytical examples separating complete observability (CO), nonuniform complete
observability (NUCO), and uniform complete observability (UCO), together with their adjoint and
dual controllability counterparts, for `arXiv:2508.09918v1`.

## Main declarations

- **Example 1 (NUBG and exponential output bounds)**: `example1Theta0`, `example1Theta1`,
  `example_1_obsGramian_bounds`, `example_1_hasNUCOGramianBoundsOn`,
  `example_1_nuco_of_nubg_output_bounds`.
- **Example 2 (UCO, NUCO, CO on `[1, ∞)` and backward NUCO on `(-∞, -1]`)**:
  `example2A`, `example2C`, `example2C_neg`, `isLocallyBoundedMeasurable_example2A`,
  `isLocallyBoundedMeasurable_example2C`, `isLocallyBoundedMeasurable_example2C_neg`,
  `transitionMatrix_example2A_pos`, `obsGramian_example2A_pos`, `obsBackwardGramian_example2A_pos`,
  `example_2_uco`, `example_2_nuco`, `example_2_co`, `example_2_backward_nuco_neg`.
- **Example 3 (CC / CO without uniform or nonuniform controllability / observability)**:
  `example3CtrlA`, `example3CtrlB`, `example3ObsA`, `example3ObsC`, `example3DualObsA`,
  `example3DualObsC`, `transitionMatrix_example3CtrlA`, `ctrlGramian_example3Ctrl`,
  `example_3_ctrl_cc`, `example_3_ctrl_not_nonuniformKalman`, `example_3_ctrl_not_ucc`,
  `example_3_ctrl_not_nucc`, `example_3_obs_co_not_uco_not_nuco`, `example_3_dual_neg`.
- **Example 4 (NUCO and CO without Kalman condition or UCO) and Section 4 hierarchy**:
  `example4A`, `example4C`, `transitionMatrix_example4A`, `example_4_nubg`,
  `example_4_nuco_and_co`, `example_4_not_kalman`, `example_4_not_uco`,
  `section_4_strict_hierarchy`.

## Source correspondence

Corresponds to Section 4 of Huerta & Monzón (`arXiv:2508.09918v1`):
- Subsection 4.1 (Example 1, Eq. (4.1) `\label{Cexample}`): `example1Theta0`, `example1Theta1`,
  `example_1_obsGramian_bounds`, `example_1_nuco_of_nubg_output_bounds`.
- Subsection 4.2 (Example 2, Eqs. (4.2a)–(4.2b) `\label{ex2a}`–`\label{ex2b}` and
  (4.3a)–(4.3b) `\label{ex2aotro}`–`\label{ex2botro}`): `example2A`, `example2C`, `example2C_neg`,
  `transitionMatrix_example2A_pos`, `obsGramian_example2A_pos`, `obsBackwardGramian_example2A_pos`,
  `example_2_uco`, `example_2_nuco`, `example_2_co`, `example_2_backward_nuco_neg`.
- Subsection 4.3 (Example 3, Eqs. (4.4) `\label{ex-BV}`, (4.5a)–(4.5b) `\label{ex3a}`–`\label{ex3b}`
  and (4.6a)–(4.6b) `\label{ex3aotro}`–`\label{ex3botro}`): `example3CtrlA`, `example3CtrlB`,
  `example3ObsA`, `example3ObsC`, `example3DualObsA`, `example3DualObsC`,
  `transitionMatrix_example3CtrlA`, `ctrlGramian_example3Ctrl`, `example_3_ctrl_cc`,
  `example_3_ctrl_not_ucc`, `example_3_ctrl_not_nucc`, `example_3_obs_co_not_uco_not_nuco`,
  `example_3_dual_neg`.
- Subsection 4.4 (Example 4, Eqs. (4.7a)–(4.7b) `\label{ex4a}`–`\label{ex4b}`) and Remark 7:
  `example4A`, `example4C`, `transitionMatrix_example4A`, `example_4_nubg`,
  `example_4_nuco_and_co`, `example_4_not_kalman`, `example_4_not_uco`,
  `section_4_strict_hierarchy`.

## Formalization Notes

- **Subsection 4.1 (Example 1)**: Starting from
  `c₀ e^{-2 γ₀ |t|} I ≤ C(t)ᵀ C(t) ≤ c₁ e^{2 γ₁ |t|} I`, the intermediate integral displays write
  `c₀²` and `c₁²` in `ϑ₀(σ)` and `ϑ₁(σ)`; the direct consequence of the assumed quadratic-form
  bounds uses `c₀` and `c₁`.
- **Subsection 4.3 (Example 3)**: Equations (4.6a)–(4.6b) write the time-reversed system on
  `(-∞, -1]` as `\dot{x} = -t x`, `y = -√(2(-t - 1)) e^{t + 1/2} x` (matching the dual entries
  `dualA` and `dualB` of (4.5a)–(4.5b)). Both the dual control system `(dualA, dualB)` and the
  observation system (4.6a)–(4.6b) on `(-∞, -1]` are formalized using backward windows `[t - σ, t]`.
- **Subsection 4.4 (Example 4)**: Equation (4.7a) prints `\dot{x} = -x \sin(x)` for the linear
  scalar plant `\dot{x} = -t \sin(t) x` whose transition matrix is explicitly given on the next
  line as `Φ(t, s) = exp(t cos t - s cos s + sin s - sin t)`, and the final contradiction display
  writes `=` for `≤` and inserts an extraneous factor `2` before `ln(α(π/2))`.
-/

public section

namespace Papers.arxiv_2508_09918

open Filter MeasureTheory Set intervalIntegral
open scoped InnerProductSpace Matrix MatrixOrder Matrix.Norms.L2Operator Real Topology

/-! ### 0. Scalar `1 × 1` Matrix Helpers -/

section FinOneHelpers

private lemma fin_one_eq_smul_one (M : Matrix (Fin 1) (Fin 1) ℝ) :
    M = M 0 0 • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  ext i j
  fin_cases i
  fin_cases j
  simp

private lemma norm_smul_one_fin_one (c : ℝ) :
    ‖c • (1 : Matrix (Fin 1) (Fin 1) ℝ)‖ = |c| := by
  have hle : ‖c • (1 : Matrix (Fin 1) (Fin 1) ℝ)‖ ≤ |c| := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg c) Matrix.l2_opNorm_one_le
  have hge : |c| ≤ ‖c • (1 : Matrix (Fin 1) (Fin 1) ℝ)‖ := by
    have h0 := Matrix.norm_apply_le_l2_opNorm (c • (1 : Matrix (Fin 1) (Fin 1) ℝ)) 0 0
    rwa [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, Real.norm_eq_abs] at h0
  exact le_antisymm hle hge

private lemma smul_one_le_smul_one_fin_one {a b : ℝ} (hab : a ≤ b) :
    a • (1 : Matrix (Fin 1) (Fin 1) ℝ) ≤ b • (1 : Matrix (Fin 1) (Fin 1) ℝ) :=
  smul_le_smul_of_nonneg_right hab Matrix.PosSemidef.one.nonneg

private lemma posDef_smul_one_fin_one {c : ℝ} (hc : 0 < c) :
    (c • (1 : Matrix (Fin 1) (Fin 1) ℝ)).PosDef :=
  Matrix.PosDef.one.smul hc

private lemma fin_one_intervalIntegral_smul_one (f : ℝ → ℝ) (a b : ℝ) :
    (∫ s in a..b, f s • (1 : Matrix (Fin 1) (Fin 1) ℝ)) =
      (∫ s in a..b, f s) • (1 : Matrix (Fin 1) (Fin 1) ℝ) :=
  intervalIntegral.integral_smul_const f (1 : Matrix (Fin 1) (Fin 1) ℝ)

private lemma smul_one_transpose_fin_one (c : ℝ) :
    (c • (1 : Matrix (Fin 1) (Fin 1) ℝ))ᵀ = c • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  rw [Matrix.transpose_smul, Matrix.transpose_one]

private lemma smul_one_mul_smul_one_fin_one (a b : ℝ) :
    (a • (1 : Matrix (Fin 1) (Fin 1) ℝ)) * (b • (1 : Matrix (Fin 1) (Fin 1) ℝ)) =
      (a * b) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]

end FinOneHelpers

/-! ### 1. Example 1: NUBG and Exponential Output Bounds Imply NUCO -/

section Example1

variable {ι μ : Type*} [Fintype ι] [Fintype μ] [DecidableEq ι]

/-- Lower window-gain function `ϑ₀(σ)` in Subsection 4.1 (Example 1), equal to
`(c₀ / (K₀² · 2 (a + η + γ₀))) · (1 - exp (-2 (a + η + γ₀) σ))` for `σ ≥ 1` and extended by its
value at `σ = 1` for `σ < 1` so that `ϑ₀` is strictly positive on `[0, ∞)`. -/
@[expose]
noncomputable def example1Theta0 (K₀ a η c₀ γ₀ σ : ℝ) : ℝ :=
  c₀ / (K₀ ^ 2 * (2 * (a + η + γ₀))) * (1 - Real.exp (-2 * (a + η + γ₀) * max σ 1))

/-- Upper window-gain function `ϑ₁(σ)` in Subsection 4.1 (Example 1), equal to
`(K₀² · c₁ / (2 (a + γ₁))) · (exp (2 (a + γ₁) σ) - 1)` for `σ ≥ 1` and extended by its value at
`σ = 1` for `σ < 1` so that `ϑ₁` is strictly positive on `[0, ∞)`. -/
@[expose]
noncomputable def example1Theta1 (K₀ a c₁ γ₁ σ : ℝ) : ℝ :=
  K₀ ^ 2 * c₁ / (2 * (a + γ₁)) * (Real.exp (2 * (a + γ₁) * max σ 1) - 1)

private lemma intervalIntegral_exp_pos_mul (r t σ : ℝ) (hr : r ≠ 0) :
    (∫ s in t..(t + σ), Real.exp (r * (s - t))) = (Real.exp (r * σ) - 1) / r := by
  let F : ℝ → ℝ := fun s ↦ Real.exp (r * (s - t)) / r
  have hderiv : ∀ s ∈ uIcc t (t + σ), HasDerivAt F (Real.exp (r * (s - t))) s := by
    intro s _
    have hlin : HasDerivAt (fun u ↦ r * (u - t)) (r * (1 - 0)) s :=
      ((hasDerivAt_id s).sub (hasDerivAt_const s t)).const_mul r
    refine (hlin.exp.div_const r).congr_deriv (by field_simp; ring)
  have hint : IntervalIntegrable (fun s ↦ Real.exp (r * (s - t))) volume t (t + σ) :=
    (Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const)))
      |>.intervalIntegrable t (t + σ)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [F, sub_self, mul_zero, Real.exp_zero, add_sub_cancel_left, sub_div]

private lemma intervalIntegral_exp_neg_mul (r t σ : ℝ) (hr : r ≠ 0) :
    (∫ s in t..(t + σ), Real.exp (-r * (s - t))) = (1 - Real.exp (-r * σ)) / r := by
  rw [intervalIntegral_exp_pos_mul (-r) t σ (neg_ne_zero.mpr hr)]
  ring

private lemma example1_output_quad {C : ℝ → Matrix μ ι ℝ} {c₀ c₁ γ₀ γ₁ : ℝ}
    (hC_bounds : ∀ t : ℝ,
      (c₀ * Real.exp (-2 * γ₀ * |t|)) • (1 : Matrix ι ι ℝ) ≤ (C t)ᵀ * C t ∧
      (C t)ᵀ * C t ≤ (c₁ * Real.exp (2 * γ₁ * |t|)) • 1)
    (s : ℝ) (y : EuclideanSpace ℝ ι) :
    c₀ * Real.exp (-2 * γ₀ * |s|) * ‖y‖ ^ 2 ≤
      ‖(EuclideanSpace.equiv μ ℝ).symm (C s *ᵥ y)‖ ^ 2 ∧
    ‖(EuclideanSpace.equiv μ ℝ).symm (C s *ᵥ y)‖ ^ 2 ≤
      c₁ * Real.exp (2 * γ₁ * |s|) * ‖y‖ ^ 2 := by
  classical
  have hsymm : ((C s)ᵀ * C s).IsHermitian := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.isHermitian_conjTranspose_mul_self (C s)
  have hsq : ‖(EuclideanSpace.equiv μ ℝ).symm (C s *ᵥ y)‖ ^ 2 =
      inner ℝ y (((C s)ᵀ * C s).toEuclideanLin y) := by
    have hm : (C s)ᵀ * C s = (C s)ᴴ * (1 : Matrix μ μ ℝ) * C s := by
      simp only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_one]
    rw [hm, ← real_inner_self_eq_norm_sq,
      ← (C s).inner_toEuclideanLin_toEuclideanLin (1 : Matrix μ μ ℝ) y]
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply]
    rfl
  rw [hsq]
  exact ⟨(smul_one_le_iff_inner hsymm _).mp (hC_bounds s).1 y,
    (le_smul_one_iff_inner hsymm _).mp (hC_bounds s).2 y⟩

private lemma example1_pointwise_lo {A : ℝ → Matrix ι ι ℝ} {C : ℝ → Matrix μ ι ℝ}
    (hA : IsLocallyBoundedMeasurable A)
    {K₀ a η c₀ γ₀ : ℝ} (hK₀ : 0 < K₀) (hη : 0 < η) (hc₀ : 0 < c₀) (hγ₀ : 0 < γ₀)
    (hΦ : ∀ t s : ℝ, ‖transitionMatrix A t s‖ ≤
      K₀ * Real.exp (η * |s|) * Real.exp (a * |t - s|))
    (hC_lo : ∀ s : ℝ, ∀ y : EuclideanSpace ℝ ι,
      c₀ * Real.exp (-2 * γ₀ * |s|) * ‖y‖ ^ 2 ≤
        ‖(EuclideanSpace.equiv μ ℝ).symm (C s *ᵥ y)‖ ^ 2)
    {t s : ℝ} (hts : t ≤ s) (x : EuclideanSpace ℝ ι) :
    c₀ / K₀ ^ 2 * Real.exp (-2 * (η + γ₀) * |t|) *
        Real.exp (-(2 * (a + η + γ₀)) * (s - t)) * ‖x‖ ^ 2 ≤
      ‖(EuclideanSpace.equiv μ ℝ).symm (C s *ᵥ transitionMatrix A s t *ᵥ x)‖ ^ 2 := by
  let y : EuclideanSpace ℝ ι := (EuclideanSpace.equiv ι ℝ).symm (transitionMatrix A s t *ᵥ x)
  have hx_eq : x = (EuclideanSpace.equiv ι ℝ).symm (transitionMatrix A t s *ᵥ y) := by
    ext i
    change x.ofLp i = (transitionMatrix A t s *ᵥ (transitionMatrix A s t *ᵥ x.ofLp)) i
    rw [Matrix.mulVec_mulVec, transitionMatrix_mul_symm hA t s, Matrix.one_mulVec]
  have hM_pos : 0 < K₀ * Real.exp (η * |s|) * Real.exp (a * |t - s|) := by positivity
  have hx_le : ‖x‖ ≤ (K₀ * Real.exp (η * |s|) * Real.exp (a * |t - s|)) * ‖y‖ := by
    calc ‖x‖ = ‖(transitionMatrix A t s).toEuclideanLin y‖ := by rw [hx_eq]; rfl
      _ ≤ ‖transitionMatrix A t s‖ * ‖y‖ := Matrix.l2_opNorm_mulVec (transitionMatrix A t s) y
      _ ≤ (K₀ * Real.exp (η * |s|) * Real.exp (a * |t - s|)) * ‖y‖ :=
            mul_le_mul_of_nonneg_right (hΦ t s) (norm_nonneg y)
  have hy_sq : ‖x‖ ^ 2 / (K₀ * Real.exp (η * |s|) * Real.exp (a * |t - s|)) ^ 2 ≤ ‖y‖ ^ 2 := by
    rw [div_le_iff₀ (sq_pos_of_pos hM_pos)]
    calc ‖x‖ ^ 2 ≤ ((K₀ * Real.exp (η * |s|) * Real.exp (a * |t - s|)) * ‖y‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg x) hx_le 2
      _ = ‖y‖ ^ 2 * (K₀ * Real.exp (η * |s|) * Real.exp (a * |t - s|)) ^ 2 := by ring
  have habs_st : |t - s| = s - t := by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hts)]
  have habs_s : |s| ≤ |t| + (s - t) := by
    calc |s| = |t + (s - t)| := by ring_nf
      _ ≤ |t| + |s - t| := abs_add_le t (s - t)
      _ = |t| + (s - t) := by rw [abs_of_nonneg (sub_nonneg.mpr hts)]
  have hexp_lo : Real.exp (-2 * (η + γ₀) * |t|) *
        Real.exp (-(2 * (a + η + γ₀)) * (s - t)) / K₀ ^ 2 ≤
      Real.exp (-2 * γ₀ * |s|) /
        (K₀ * Real.exp (η * |s|) * Real.exp (a * |t - s|)) ^ 2 := by
    rw [div_le_div_iff₀ (sq_pos_of_pos hK₀) (sq_pos_of_pos hM_pos)]
    have hrew : (Real.exp (-2 * (η + γ₀) * |t|) * Real.exp (-(2 * (a + η + γ₀)) * (s - t))) *
        (K₀ * Real.exp (η * |s|) * Real.exp (a * |t - s|)) ^ 2 =
        K₀ ^ 2 * Real.exp (-2 * (η + γ₀) * |t| - 2 * (a + η + γ₀) * (s - t) +
          2 * (η * |s|) + 2 * (a * (s - t))) := by
      rw [habs_st, mul_pow, mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul, Nat.cast_ofNat]
      calc
        (Real.exp (-2 * (η + γ₀) * |t|) * Real.exp (-(2 * (a + η + γ₀)) * (s - t))) *
            (K₀ ^ 2 * Real.exp (2 * (η * |s|)) * Real.exp (2 * (a * (s - t))))
            = K₀ ^ 2 * ((Real.exp (-2 * (η + γ₀) * |t|) *
                Real.exp (-(2 * (a + η + γ₀)) * (s - t))) *
                (Real.exp (2 * (η * |s|)) * Real.exp (2 * (a * (s - t))))) := by ring
        _ = K₀ ^ 2 * Real.exp (-2 * (η + γ₀) * |t| - 2 * (a + η + γ₀) * (s - t) +
              2 * (η * |s|) + 2 * (a * (s - t))) := by
            rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; ring_nf
    rw [hrew, mul_comm (Real.exp (-2 * γ₀ * |s|)) (K₀ ^ 2)]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (sq_nonneg K₀)
  calc c₀ / K₀ ^ 2 * Real.exp (-2 * (η + γ₀) * |t|) *
        Real.exp (-(2 * (a + η + γ₀)) * (s - t)) * ‖x‖ ^ 2
      = c₀ * (Real.exp (-2 * (η + γ₀) * |t|) *
          Real.exp (-(2 * (a + η + γ₀)) * (s - t)) / K₀ ^ 2) * ‖x‖ ^ 2 := by ring
    _ ≤ c₀ * (Real.exp (-2 * γ₀ * |s|) /
          (K₀ * Real.exp (η * |s|) * Real.exp (a * |t - s|)) ^ 2) * ‖x‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_lo hc₀.le) (sq_nonneg _)
    _ = c₀ * Real.exp (-2 * γ₀ * |s|) *
          (‖x‖ ^ 2 / (K₀ * Real.exp (η * |s|) * Real.exp (a * |t - s|)) ^ 2) := by ring
    _ ≤ c₀ * Real.exp (-2 * γ₀ * |s|) * ‖y‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hy_sq (by positivity)
    _ ≤ ‖(EuclideanSpace.equiv μ ℝ).symm (C s *ᵥ transitionMatrix A s t *ᵥ x)‖ ^ 2 := hC_lo s y

private lemma example1_pointwise_hi {A : ℝ → Matrix ι ι ℝ} {C : ℝ → Matrix μ ι ℝ}
    {K₀ a η c₁ γ₁ : ℝ} (hK₀ : 0 < K₀) (hc₁ : 0 < c₁) (hγ₁ : 0 < γ₁)
    (hΦ : ∀ t s : ℝ, ‖transitionMatrix A t s‖ ≤
      K₀ * Real.exp (η * |s|) * Real.exp (a * |t - s|))
    (hC_hi : ∀ s : ℝ, ∀ y : EuclideanSpace ℝ ι,
      ‖(EuclideanSpace.equiv μ ℝ).symm (C s *ᵥ y)‖ ^ 2 ≤
        c₁ * Real.exp (2 * γ₁ * |s|) * ‖y‖ ^ 2)
    {t s : ℝ} (hts : t ≤ s) (x : EuclideanSpace ℝ ι) :
    ‖(EuclideanSpace.equiv μ ℝ).symm (C s *ᵥ transitionMatrix A s t *ᵥ x)‖ ^ 2 ≤
      K₀ ^ 2 * c₁ * Real.exp (2 * (η + γ₁) * |t|) *
        Real.exp (2 * (a + γ₁) * (s - t)) * ‖x‖ ^ 2 := by
  let y : EuclideanSpace ℝ ι := (EuclideanSpace.equiv ι ℝ).symm (transitionMatrix A s t *ᵥ x)
  have hy_le : ‖y‖ ≤ (K₀ * Real.exp (η * |t|) * Real.exp (a * |s - t|)) * ‖x‖ := by
    calc ‖y‖ = ‖(transitionMatrix A s t).toEuclideanLin x‖ := rfl
      _ ≤ ‖transitionMatrix A s t‖ * ‖x‖ := Matrix.l2_opNorm_mulVec (transitionMatrix A s t) x
      _ ≤ (K₀ * Real.exp (η * |t|) * Real.exp (a * |s - t|)) * ‖x‖ :=
            mul_le_mul_of_nonneg_right (hΦ s t) (norm_nonneg x)
  have hy_sq : ‖y‖ ^ 2 ≤ (K₀ * Real.exp (η * |t|) * Real.exp (a * |s - t|)) ^ 2 * ‖x‖ ^ 2 := by
    calc ‖y‖ ^ 2 ≤ ((K₀ * Real.exp (η * |t|) * Real.exp (a * |s - t|)) * ‖x‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg y) hy_le 2
      _ = (K₀ * Real.exp (η * |t|) * Real.exp (a * |s - t|)) ^ 2 * ‖x‖ ^ 2 := by ring
  have habs_st : |s - t| = s - t := abs_of_nonneg (sub_nonneg.mpr hts)
  have habs_s : |s| ≤ |t| + (s - t) := by
    calc |s| = |t + (s - t)| := by ring_nf
      _ ≤ |t| + |s - t| := abs_add_le t (s - t)
      _ = |t| + (s - t) := by rw [habs_st]
  have hexp_hi : c₁ * Real.exp (2 * γ₁ * |s|) *
        (K₀ * Real.exp (η * |t|) * Real.exp (a * |s - t|)) ^ 2 ≤
      K₀ ^ 2 * c₁ * Real.exp (2 * (η + γ₁) * |t|) * Real.exp (2 * (a + γ₁) * (s - t)) := by
    have hrew : c₁ * Real.exp (2 * γ₁ * |s|) *
        (K₀ * Real.exp (η * |t|) * Real.exp (a * |s - t|)) ^ 2 =
        K₀ ^ 2 * c₁ * Real.exp (2 * γ₁ * |s| + 2 * (η * |t|) + 2 * (a * (s - t))) := by
      rw [habs_st, mul_pow, mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul, Nat.cast_ofNat]
      calc
        c₁ * Real.exp (2 * γ₁ * |s|) *
            (K₀ ^ 2 * Real.exp (2 * (η * |t|)) * Real.exp (2 * (a * (s - t))))
            = K₀ ^ 2 * c₁ * (Real.exp (2 * γ₁ * |s|) *
                (Real.exp (2 * (η * |t|)) * Real.exp (2 * (a * (s - t))))) := by ring
        _ = K₀ ^ 2 * c₁ * Real.exp (2 * γ₁ * |s| + 2 * (η * |t|) + 2 * (a * (s - t))) := by
            rw [← Real.exp_add, ← Real.exp_add]; ring_nf
    have hrew2 : K₀ ^ 2 * c₁ * Real.exp (2 * (η + γ₁) * |t|) *
          Real.exp (2 * (a + γ₁) * (s - t)) =
        K₀ ^ 2 * c₁ * Real.exp (2 * (η + γ₁) * |t| + 2 * (a + γ₁) * (s - t)) := by
      rw [mul_assoc (K₀ ^ 2 * c₁), ← Real.exp_add]
    rw [hrew, hrew2]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (by positivity)
  calc ‖(EuclideanSpace.equiv μ ℝ).symm (C s *ᵥ transitionMatrix A s t *ᵥ x)‖ ^ 2
      ≤ c₁ * Real.exp (2 * γ₁ * |s|) * ‖y‖ ^ 2 := hC_hi s y
    _ ≤ c₁ * Real.exp (2 * γ₁ * |s|) *
          ((K₀ * Real.exp (η * |t|) * Real.exp (a * |s - t|)) ^ 2 * ‖x‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hy_sq (by positivity)
    _ = (c₁ * Real.exp (2 * γ₁ * |s|) *
          (K₀ * Real.exp (η * |t|) * Real.exp (a * |s - t|)) ^ 2) * ‖x‖ ^ 2 := by ring
    _ ≤ (K₀ ^ 2 * c₁ * Real.exp (2 * (η + γ₁) * |t|) *
          Real.exp (2 * (a + γ₁) * (s - t))) * ‖x‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hexp_hi (sq_nonneg _)

/-- Explicit observability Gramian sandwich of Subsection 4.1 (Example 1): if `Φ_A` satisfies
nonuniform bounded growth with `(K₀, a, η)` and `C(t)ᵀ C(t)` satisfies the two-sided exponential
bound `(c₀ e^{-2 γ₀ |t|}) I ≤ C(t)ᵀ C(t) ≤ (c₁ e^{2 γ₁ |t|}) I` on `ℝ`, then for every `t ∈ ℝ` and
every `σ ≥ 0`, `M(t, t + σ)` satisfies the explicit two-sided Loewner bounds with rates
`ν₀ = η + γ₀` and `ν₁ = η + γ₁`. -/
theorem example_1_obsGramian_bounds {A : ℝ → Matrix ι ι ℝ} {C : ℝ → Matrix μ ι ℝ}
    (hA : IsLocallyBoundedMeasurable A) (hC : IsLocallyBoundedMeasurable C)
    {K₀ a η c₀ c₁ γ₀ γ₁ : ℝ}
    (hK₀ : 0 < K₀) (ha : 0 < a) (hη : 0 < η)
    (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) (hγ₀ : 0 < γ₀) (hγ₁ : 0 < γ₁)
    (hΦ : ∀ t s : ℝ, ‖transitionMatrix A t s‖ ≤
      K₀ * Real.exp (η * |s|) * Real.exp (a * |t - s|))
    (hC_bounds : ∀ t : ℝ,
      (c₀ * Real.exp (-2 * γ₀ * |t|)) • (1 : Matrix ι ι ℝ) ≤ (C t)ᵀ * C t ∧
      (C t)ᵀ * C t ≤ (c₁ * Real.exp (2 * γ₁ * |t|)) • 1)
    (t σ : ℝ) (hσ : 0 ≤ σ) :
    (Real.exp (-2 * (η + γ₀) * |t|) *
        (c₀ / (K₀ ^ 2 * (2 * (a + η + γ₀))) *
          (1 - Real.exp (-2 * (a + η + γ₀) * σ)))) • (1 : Matrix ι ι ℝ) ≤
      obsGramian A C t (t + σ) ∧
    obsGramian A C t (t + σ) ≤
      (Real.exp (2 * (η + γ₁) * |t|) *
        (K₀ ^ 2 * c₁ / (2 * (a + γ₁)) *
          (Real.exp (2 * (a + γ₁) * σ) - 1))) • 1 := by
  have hM_herm : (obsGramian A C t (t + σ)).IsHermitian :=
    (posSemidef_obsGramian hA hC (by linarith)).isHermitian
  rw [smul_one_le_iff_inner hM_herm, le_smul_one_iff_inner hM_herm]
  have hg_int : ∀ x : EuclideanSpace ℝ ι, IntervalIntegrable
      (fun s ↦ ‖(EuclideanSpace.equiv μ ℝ).symm (C s *ᵥ transitionMatrix A s t *ᵥ x)‖ ^ 2)
      volume t (t + σ) := fun x ↦ by
    have hv : IsLocallyBoundedMeasurable (fun s ↦
        (EuclideanSpace.equiv μ ℝ).symm (C s *ᵥ transitionMatrix A s t *ᵥ x)) :=
      isLocallyBoundedMeasurable_mulVec hC
        (isLocallyBoundedMeasurable_mulVec (isLocallyBoundedMeasurable_transitionMatrix_left hA t)
          (isLocallyBoundedMeasurable_const x))
    exact (isLocallyBoundedMeasurable_inner hv hv).congr_fun
      (fun s ↦ (real_inner_self_eq_norm_sq _).symm) |>.intervalIntegrable t (t + σ)
  constructor
  · intro x
    rw [inner_toEuclideanLin_obsGramian hA hC t (t + σ) x]
    let r₀ : ℝ := 2 * (a + η + γ₀)
    have hr₀ : 0 < r₀ := by positivity
    let f_lo : ℝ → ℝ := fun s ↦
      c₀ / K₀ ^ 2 * Real.exp (-2 * (η + γ₀) * |t|) * Real.exp (-r₀ * (s - t)) * ‖x‖ ^ 2
    have hf_lo_int : IntervalIntegrable f_lo volume t (t + σ) :=
      ((continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul (continuous_id.sub continuous_const)))).mul continuous_const)
        |>.intervalIntegrable t (t + σ)
    have hint_le := intervalIntegral.integral_mono_on (by linarith) hf_lo_int (hg_int x)
      fun s hs ↦ example1_pointwise_lo hA hK₀ hη hc₀ hγ₀ hΦ
        (fun u y ↦ (example1_output_quad hC_bounds u y).1) hs.1 x
    have hint_eval : ∫ s in t..(t + σ), f_lo s =
        Real.exp (-2 * (η + γ₀) * |t|) *
          (c₀ / (K₀ ^ 2 * (2 * (a + η + γ₀))) *
            (1 - Real.exp (-2 * (a + η + γ₀) * σ))) * ‖x‖ ^ 2 := by
      dsimp only [f_lo]
      rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul,
        intervalIntegral_exp_neg_mul r₀ t σ hr₀.ne']
      dsimp only [r₀]
      have hKne : K₀ ≠ 0 := hK₀.ne'
      have hrne : a + η + γ₀ ≠ 0 := by positivity
      field_simp
    linarith
  · intro x
    rw [inner_toEuclideanLin_obsGramian hA hC t (t + σ) x]
    let r₁ : ℝ := 2 * (a + γ₁)
    have hr₁ : 0 < r₁ := by positivity
    let f_hi : ℝ → ℝ := fun s ↦
      K₀ ^ 2 * c₁ * Real.exp (2 * (η + γ₁) * |t|) * Real.exp (r₁ * (s - t)) * ‖x‖ ^ 2
    have hf_hi_int : IntervalIntegrable f_hi volume t (t + σ) :=
      ((continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul (continuous_id.sub continuous_const)))).mul continuous_const)
        |>.intervalIntegrable t (t + σ)
    have hint_le := intervalIntegral.integral_mono_on (by linarith) (hg_int x) hf_hi_int
      fun s hs ↦ example1_pointwise_hi hK₀ hc₁ hγ₁ hΦ
        (fun u y ↦ (example1_output_quad hC_bounds u y).2) hs.1 x
    have hint_eval : ∫ s in t..(t + σ), f_hi s =
        Real.exp (2 * (η + γ₁) * |t|) *
          (K₀ ^ 2 * c₁ / (2 * (a + γ₁)) *
            (Real.exp (2 * (a + γ₁) * σ) - 1)) * ‖x‖ ^ 2 := by
      dsimp only [f_hi]
      rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul,
        intervalIntegral_exp_pos_mul r₁ t σ hr₁.ne']
      dsimp only [r₁]
      have hrne : a + γ₁ ≠ 0 := by positivity
      field_simp
    linarith

/-- Subsection 4.1 (Example 1, forward Gramian condition): nonuniform bounded growth on `ℝ` together
with two-sided exponential bounds on `C(t)ᵀ C(t)` implies `HasNUCOGramianBoundsOn A C univ` with
constant threshold `σ₀ = 1`. -/
theorem example_1_hasNUCOGramianBoundsOn {A : ℝ → Matrix ι ι ℝ} {C : ℝ → Matrix μ ι ℝ}
    (hA : IsLocallyBoundedMeasurable A) (hC : IsLocallyBoundedMeasurable C)
    (hnubg : HasNUBGOn A univ)
    {c₀ c₁ γ₀ γ₁ : ℝ} (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) (hγ₀ : 0 < γ₀) (hγ₁ : 0 < γ₁)
    (hC_bounds : ∀ t : ℝ,
      (c₀ * Real.exp (-2 * γ₀ * |t|)) • (1 : Matrix ι ι ℝ) ≤ (C t)ᵀ * C t ∧
      (C t)ᵀ * C t ≤ (c₁ * Real.exp (2 * γ₁ * |t|)) • 1) :
    HasNUCOGramianBoundsOn A C univ := by
  obtain ⟨K₀, a, η, hK₀, ha, hη, hΦ_univ⟩ := (hasNUBGOn_iff A univ).mp hnubg
  have hΦ : ∀ t s : ℝ, ‖transitionMatrix A t s‖ ≤
      K₀ * Real.exp (η * |s|) * Real.exp (a * |t - s|) :=
    fun t s ↦ hΦ_univ t trivial s trivial
  rw [hasNUCOGramianBoundsOn_iff]
  refine ⟨η + γ₀, η + γ₁, by positivity, by positivity,
    example1Theta0 K₀ a η c₀ γ₀, example1Theta1 K₀ a c₁ γ₁, ?_, ?_, 1, zero_lt_one, ?_⟩
  · intro σ _
    have hmax : 0 < max σ 1 := lt_of_lt_of_le zero_lt_one (le_max_right σ 1)
    have hexp : Real.exp (-2 * (a + η + γ₀) * max σ 1) < 1 :=
      Real.exp_lt_one_iff.mpr (by nlinarith)
    have hsub : 0 < 1 - Real.exp (-2 * (a + η + γ₀) * max σ 1) := sub_pos.mpr hexp
    exact mul_pos (by positivity) hsub
  · intro σ _
    have hmax : 0 < max σ 1 := lt_of_lt_of_le zero_lt_one (le_max_right σ 1)
    have hexp : 1 < Real.exp (2 * (a + γ₁) * max σ 1) :=
      Real.one_lt_exp_iff.mpr (by nlinarith)
    have hsub : 0 < Real.exp (2 * (a + γ₁) * max σ 1) - 1 := sub_pos.mpr hexp
    exact mul_pos (by positivity) hsub
  · intro t _ σ hσ
    have hbd := example_1_obsGramian_bounds hA hC hK₀ ha hη hc₀ hc₁ hγ₀ hγ₁ hΦ hC_bounds
      t σ (zero_le_one.trans hσ)
    simpa only [example1Theta0, example1Theta1, max_eq_left hσ] using hbd

/-- Subsection 4.1 (Example 1): if `A` has nonuniform bounded growth on `ℝ` and `C(t)ᵀ C(t)`
satisfies `(c₀ e^{-2 γ₀ |t|}) I ≤ C(t)ᵀ C(t) ≤ (c₁ e^{2 γ₁ |t|}) I` for all `t ∈ ℝ` with
`c₀, c₁, γ₀, γ₁ > 0`, then `(A, C)` is nonuniformly completely observable and completely observable
on `ℝ`. -/
theorem example_1_nuco_of_nubg_output_bounds {A : ℝ → Matrix ι ι ℝ} {C : ℝ → Matrix μ ι ℝ}
    (hA : IsLocallyBoundedMeasurable A) (hC : IsLocallyBoundedMeasurable C)
    (hnubg : HasNUBGOn A univ)
    {c₀ c₁ γ₀ γ₁ : ℝ} (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) (hγ₀ : 0 < γ₀) (hγ₁ : 0 < γ₁)
    (hC_bounds : ∀ t : ℝ,
      (c₀ * Real.exp (-2 * γ₀ * |t|)) • (1 : Matrix ι ι ℝ) ≤ (C t)ᵀ * C t ∧
      (C t)ᵀ * C t ≤ (c₁ * Real.exp (2 * γ₁ * |t|)) • 1) :
    IsNUCOOn A C univ ∧ IsCompletelyObservableOn A C univ := by
  have hM := example_1_hasNUCOGramianBoundsOn hA hC hnubg hc₀ hc₁ hγ₀ hγ₁ hC_bounds
  have hkal := hnubg.hasNonuniformKalmanOn
  have hN := (theorem_7_nuco_iff hA hC (Or.inl rfl)).2.1 ⟨hM, hkal⟩
  have hnuco : IsNUCOOn A C univ := (isNUCOOn_iff_bounds A C univ).mpr ⟨hM, hN⟩
  exact ⟨hnuco, hnuco.isCompletelyObservableOn⟩

end Example1

/-! ### 2. Example 2: UCO, NUCO, and CO on `[1, ∞)` and Backward NUCO on `(-∞, -1]` -/

section Example2

/-- Scalar `1 × 1` plant matrix `A(t) = -(1/t) I` on `{t | 1 ≤ |t|}` (extended by `0` on `(-1, 1)`)
modeling `\dot{x} = -x/t` on `[1, ∞)` and `(-∞, -1]` in Subsection 4.2 (Example 2). -/
@[expose]
noncomputable def example2A (t : ℝ) : Matrix (Fin 1) (Fin 1) ℝ :=
  if 1 ≤ |t| then (-(1 / t)) • 1 else 0

/-- Scalar `1 × 1` output matrix `C(t) = I` for `y = x` on `[1, ∞)` in Subsection 4.2 (Eq. (4.2b)).
-/
@[expose]
def example2C (_ : ℝ) : Matrix (Fin 1) (Fin 1) ℝ := 1

/-- Scalar `1 × 1` output matrix `C(t) = -I` for `y = -x` on `(-∞, -1]` in Subsection 4.2
(Eq. (4.3b)). -/
@[expose]
def example2C_neg (_ : ℝ) : Matrix (Fin 1) (Fin 1) ℝ := -1

private lemma example2A_of_abs_ge_one {t : ℝ} (ht : 1 ≤ |t|) :
    example2A t = (-(1 / t)) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  simp [example2A, ht]

/-- `example2A` is locally bounded measurable on `ℝ` (indeed measurable and bounded by `1`). -/
theorem isLocallyBoundedMeasurable_example2A : IsLocallyBoundedMeasurable example2A := by
  let a : ℝ → ℝ := fun t ↦ if 1 ≤ |t| then -(1 / t) else 0
  have ha_meas : Measurable a :=
    Measurable.ite (measurableSet_Ici.preimage continuous_abs.measurable)
      (measurable_const.div measurable_id).neg measurable_const
  have ha_lbm : IsLocallyBoundedMeasurable a := by
    refine isLocallyBoundedMeasurable_of_bounded ha_meas.aestronglyMeasurable ⟨1, fun t ↦ ?_⟩
    dsimp only [a]
    split_ifs with ht
    · rw [Real.norm_eq_abs, abs_neg, abs_one_div, div_le_iff₀ (by linarith)]
      linarith
    · rw [norm_zero]
      exact zero_le_one
  refine (ha_lbm.smul_fun (isLocallyBoundedMeasurable_const (1 : Matrix (Fin 1) (Fin 1) ℝ)))
    |>.congr_fun fun t ↦ ?_
  dsimp only [example2A, a]
  split_ifs <;> simp

/-- `example2C` is locally bounded measurable on `ℝ`. -/
theorem isLocallyBoundedMeasurable_example2C : IsLocallyBoundedMeasurable example2C :=
  isLocallyBoundedMeasurable_const 1

/-- `example2C_neg` is locally bounded measurable on `ℝ`. -/
theorem isLocallyBoundedMeasurable_example2C_neg : IsLocallyBoundedMeasurable example2C_neg :=
  isLocallyBoundedMeasurable_const (-1)

private lemma intervalIntegral_inv_sq_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∫ s in a..b, (s ^ 2)⁻¹) = 1 / a - 1 / b := by
  let F : ℝ → ℝ := fun s ↦ -(1 / s)
  have h0_not_mem : (0 : ℝ) ∉ uIcc a b := by
    intro h0
    have hpos : 0 < min a b := lt_min ha hb
    linarith [h0.1]
  have hderiv : ∀ s ∈ uIcc a b, HasDerivAt F ((s ^ 2)⁻¹) s := by
    intro s hs
    have hs_ne : s ≠ 0 := fun h ↦ h0_not_mem (h ▸ hs)
    have hd : HasDerivAt (fun u : ℝ ↦ u⁻¹) (-(s ^ 2)⁻¹) s := hasDerivAt_inv hs_ne
    exact (hd.neg.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ by simp [F, one_div]))
      |>.congr_deriv (neg_neg _)
  have hint : IntervalIntegrable (fun s : ℝ ↦ (s ^ 2)⁻¹) volume a b := by
    refine ContinuousOn.intervalIntegrable fun s hs ↦ ?_
    have hs_ne : s ≠ 0 := fun h ↦ h0_not_mem (h ▸ hs)
    exact (continuousOn_pow 2 s hs).inv₀ (pow_ne_zero 2 hs_ne)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [F]
  ring

/-- Transition matrix of Subsection 4.2 (Example 2) on `[1, ∞)`: for `t ≥ 1` and `τ ≥ 1`,
`Φ(t, τ) = (τ / t) I`. -/
theorem transitionMatrix_example2A_pos {t τ : ℝ} (ht : 1 ≤ t) (hτ : 1 ≤ τ) :
    transitionMatrix example2A t τ = (τ / t) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  let a := min t τ
  let b := max t τ
  have ha1 : 1 ≤ a := le_min ht hτ
  let Φ : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun s ↦ (τ / s) • 1
  have hcont : ContinuousOn Φ (Icc a b) := by
    refine (continuousOn_const.div continuousOn_id fun s hs ↦ ?_).smul continuousOn_const
    change s ≠ 0
    linarith [hs.1]
  have hsol : ∀ r ∈ Icc a b, Φ r = 1 + ∫ s in τ..r, example2A s * Φ s := by
    intro r hr
    have hr_pos : 0 < r := by linarith [hr.1]
    have hτ_pos : 0 < τ := by linarith
    have hcongr : ∫ s in τ..r, example2A s * Φ s =
        ∫ s in τ..r, (-τ * (s ^ 2)⁻¹) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      have hs_ge1 : 1 ≤ s := (le_min hτ (ha1.trans hr.1)).trans hs.1
      have hs_ne : s ≠ 0 := by linarith
      rw [example2A_of_abs_ge_one (hs_ge1.trans (le_abs_self s)),
        smul_one_mul_smul_one_fin_one]
      congr 1
      field_simp
    rw [hcongr, fin_one_intervalIntegral_smul_one, intervalIntegral.integral_const_mul,
      intervalIntegral_inv_sq_pos hτ_pos hr_pos]
    have hsum : (1 : Matrix (Fin 1) (Fin 1) ℝ) +
        (-τ * (1 / τ - 1 / r)) • (1 : Matrix (Fin 1) (Fin 1) ℝ) =
        (1 + -τ * (1 / τ - 1 / r)) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      rw [add_smul, one_smul]
    rw [hsum]
    dsimp only [Φ]
    congr 1
    have hr_ne : r ≠ 0 := hr_pos.ne'
    have hτ_ne : τ ≠ 0 := hτ_pos.ne'
    field_simp
    ring
  exact (eq_transitionMatrix_of_eq_one_add_integral isLocallyBoundedMeasurable_example2A
    ⟨min_le_right t τ, le_max_right t τ⟩ hcont hsol t ⟨min_le_left t τ, le_max_left t τ⟩).symm

/-- Observability Gramian of Subsection 4.2 (Example 2) on `[1, ∞)`: for `1 ≤ t₀ ≤ tf`,
`M(t₀, tf) = (t₀ (tf - t₀) / tf) I`. -/
theorem obsGramian_example2A_pos {t₀ tf : ℝ} (ht₀ : 1 ≤ t₀) (htf : t₀ ≤ tf) :
    obsGramian example2A example2C t₀ tf =
      (t₀ * (tf - t₀) / tf) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  have ht₀_pos : 0 < t₀ := by linarith
  have htf_pos : 0 < tf := by linarith
  rw [obsGramian_def]
  have hcongr : (∫ s in t₀..tf,
        (transitionMatrix example2A s t₀)ᵀ * (example2C s)ᵀ * example2C s *
          transitionMatrix example2A s t₀) =
      ∫ s in t₀..tf, (t₀ ^ 2 * (s ^ 2)⁻¹) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le htf] at hs
    have hs1 : 1 ≤ s := ht₀.trans hs.1
    have hs_ne : s ≠ 0 := by linarith
    rw [transitionMatrix_example2A_pos hs1 ht₀, example2C, Matrix.transpose_one,
      Matrix.mul_one, Matrix.mul_one, smul_one_transpose_fin_one,
      smul_one_mul_smul_one_fin_one]
    congr 1
    field_simp
  rw [hcongr, fin_one_intervalIntegral_smul_one, intervalIntegral.integral_const_mul,
    intervalIntegral_inv_sq_pos ht₀_pos htf_pos]
  congr 1
  have ht₀_ne : t₀ ≠ 0 := ht₀_pos.ne'
  have htf_ne : tf ≠ 0 := htf_pos.ne'
  field_simp

/-- Backward observability Gramian `N(t₀, tf)` of Subsection 4.2 (Example 2) on `[1, ∞)`: for
`1 ≤ t₀ ≤ tf`, `N(t₀, tf) = (tf (tf - t₀) / t₀) I`. -/
theorem obsBackwardGramian_example2A_pos {t₀ tf : ℝ} (ht₀ : 1 ≤ t₀) (htf : t₀ ≤ tf) :
    obsBackwardGramian example2A example2C t₀ tf =
      (tf * (tf - t₀) / t₀) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  have htf1 : 1 ≤ tf := ht₀.trans htf
  have ht₀_ne : t₀ ≠ 0 := by linarith
  have htf_ne : tf ≠ 0 := by linarith
  rw [obsBackwardGramian_def, transitionMatrix_example2A_pos ht₀ htf1,
    obsGramian_example2A_pos ht₀ htf, smul_one_transpose_fin_one,
    smul_one_mul_smul_one_fin_one, smul_one_mul_smul_one_fin_one]
  congr 1
  field_simp

/-- Subsection 4.2 (Example 2): `(example2A, example2C)` is uniformly completely observable on
`[1, ∞)` (witnessed at window `σ = 1` with `1/2 ≤ t/(t+1) ≤ 1` and `1 ≤ (t+1)/t ≤ 2`). -/
theorem example_2_uco : IsUCOOn example2A example2C (Ici 1) := by
  rw [isUCOOn_iff]
  refine ⟨1, zero_lt_one, 1 / 2, by norm_num, 1, zero_lt_one, 1, zero_lt_one, 2, by norm_num,
    fun t ht ↦ ?_⟩
  have ht1 : 1 ≤ t := ht
  have ht_pos : 0 < t := by linarith
  have ht1_pos : 0 < t + 1 := by linarith
  rw [obsGramian_example2A_pos ht1 (by linarith),
    obsBackwardGramian_example2A_pos ht1 (by linarith)]
  have hsub : t + 1 - t = 1 := by ring
  rw [hsub, mul_one, mul_one]
  refine ⟨smul_one_le_smul_one_fin_one ?_, smul_one_le_smul_one_fin_one ?_,
    smul_one_le_smul_one_fin_one ?_, smul_one_le_smul_one_fin_one ?_⟩
  · rw [div_le_div_iff₀ (by norm_num) ht1_pos]; linarith
  · rw [div_le_iff₀ ht1_pos]; linarith
  · rw [le_div_iff₀ ht_pos]; linarith
  · rw [div_le_iff₀ ht_pos]; linarith

/-- Subsection 4.2 (Example 2): `(example2A, example2C)` is nonuniformly completely observable on
`[1, ∞)`. -/
theorem example_2_nuco : IsNUCOOn example2A example2C (Ici 1) :=
  example_2_uco.isNUCOOn isLocallyBoundedMeasurable_example2A
    isLocallyBoundedMeasurable_example2C (Or.inr (Or.inl ⟨1, rfl⟩))

/-- Subsection 4.2 (Example 2): `(example2A, example2C)` is completely observable on `[1, ∞)`. -/
theorem example_2_co : IsCompletelyObservableOn example2A example2C (Ici 1) :=
  example_2_nuco.isCompletelyObservableOn

/-- Subsection 4.2 (Example 2, Eqs. (4.3a)–(4.3b)): by Figure 1 half-line duality, the system
`\dot{x} = -x/t`, `y = -x` is backward-window NUCO on `(-∞, -1]`. -/
theorem example_2_backward_nuco_neg : IsBackwardNUCOOn example2A example2C_neg (Iic (-1)) := by
  have hsq := (figure_1_halfline_square isLocallyBoundedMeasurable_example2A
    isLocallyBoundedMeasurable_example2C 1).mp example_2_nuco
  have hA_eq : (fun t : ℝ ↦ -example2A (-t)) = example2A := by
    funext t
    by_cases ht : 1 ≤ |t|
    · have ht_neg : 1 ≤ |-t| := by rwa [abs_neg]
      rw [example2A_of_abs_ge_one ht, example2A_of_abs_ge_one ht_neg, ← neg_smul]
      congr 1
      ring
    · simp [example2A, ht]
  have hC_eq : (fun t : ℝ ↦ -example2C (-t)) = example2C_neg :=
    funext fun _ ↦ rfl
  rwa [hA_eq, hC_eq] at hsq

end Example2

/-! ### 3. Example 3: CC / CO Systems Failing Both Uniform and Nonuniform Properties -/

section Example3

/-- Scalar `1 × 1` control plant matrix `A(t) = -t I` of Subsection 4.3 (Eq. (4.4) `\label{ex-BV}`).
-/
@[expose]
def example3CtrlA (t : ℝ) : Matrix (Fin 1) (Fin 1) ℝ := (-t) • 1

/-- Scalar `1 × 1` control input matrix `B(t) = √(2 max(t - 1, 0)) e^{-t + 1/2} I` of
Subsection 4.3 (Eq. (4.4) `\label{ex-BV}`, agreeing with `√(2(t - 1)) e^{-t + 1/2} I` on `[1, ∞)`).
-/
@[expose]
noncomputable def example3CtrlB (t : ℝ) : Matrix (Fin 1) (Fin 1) ℝ :=
  (Real.sqrt (2 * max (t - 1) 0) * Real.exp (-t + 1 / 2)) • 1

/-- Scalar `1 × 1` observation plant matrix `A(t) = t I` of the adjoint system (4.5a) `\label{ex3a}`
in Subsection 4.3. -/
@[expose]
def example3ObsA (t : ℝ) : Matrix (Fin 1) (Fin 1) ℝ := t • 1

/-- Scalar `1 × 1` output matrix `C(t) = -√(2 max(t - 1, 0)) e^{-t + 1/2} I` of the adjoint system
(4.5b) `\label{ex3b}` in Subsection 4.3. -/
@[expose]
noncomputable def example3ObsC (t : ℝ) : Matrix (Fin 1) (Fin 1) ℝ :=
  (-(Real.sqrt (2 * max (t - 1) 0) * Real.exp (-t + 1 / 2))) • 1

/-- Scalar `1 × 1` plant matrix `A(t) = -t I` of the time-reversed system (4.6a) `\label{ex3aotro}`
on `(-∞, -1]` in Subsection 4.3. -/
@[expose]
def example3DualObsA (t : ℝ) : Matrix (Fin 1) (Fin 1) ℝ := (-t) • 1

/-- Scalar `1 × 1` output matrix `C(t) = -√(2 max(-t - 1, 0)) e^{t + 1/2} I` of the time-reversed
system (4.6b) `\label{ex3botro}` on `(-∞, -1]` in Subsection 4.3. -/
@[expose]
noncomputable def example3DualObsC (t : ℝ) : Matrix (Fin 1) (Fin 1) ℝ :=
  (-(Real.sqrt (2 * max (-t - 1) 0) * Real.exp (t + 1 / 2))) • 1

/-- `example3CtrlA` is locally bounded measurable on `ℝ`. -/
theorem isLocallyBoundedMeasurable_example3CtrlA : IsLocallyBoundedMeasurable example3CtrlA :=
  isLocallyBoundedMeasurable_of_continuous (continuous_neg.smul continuous_const)

/-- `example3CtrlB` is locally bounded measurable on `ℝ`. -/
theorem isLocallyBoundedMeasurable_example3CtrlB : IsLocallyBoundedMeasurable example3CtrlB := by
  have hc : Continuous fun t : ℝ ↦ Real.sqrt (2 * max (t - 1) 0) * Real.exp (-t + 1 / 2) :=
    (Real.continuous_sqrt.comp (continuous_const.mul
      ((continuous_id.sub continuous_const).max continuous_const))).mul
      (Real.continuous_exp.comp (continuous_neg.add continuous_const))
  exact isLocallyBoundedMeasurable_of_continuous (hc.smul continuous_const)

/-- `example3ObsA` is locally bounded measurable on `ℝ`. -/
theorem isLocallyBoundedMeasurable_example3ObsA : IsLocallyBoundedMeasurable example3ObsA :=
  isLocallyBoundedMeasurable_of_continuous (continuous_id.smul continuous_const)

/-- `example3ObsC` is locally bounded measurable on `ℝ`. -/
theorem isLocallyBoundedMeasurable_example3ObsC : IsLocallyBoundedMeasurable example3ObsC := by
  have hc : Continuous fun t : ℝ ↦ -(Real.sqrt (2 * max (t - 1) 0) * Real.exp (-t + 1 / 2)) :=
    ((Real.continuous_sqrt.comp (continuous_const.mul
      ((continuous_id.sub continuous_const).max continuous_const))).mul
      (Real.continuous_exp.comp (continuous_neg.add continuous_const))).neg
  exact isLocallyBoundedMeasurable_of_continuous (hc.smul continuous_const)

/-- `example3DualObsA` is locally bounded measurable on `ℝ`. -/
theorem isLocallyBoundedMeasurable_example3DualObsA : IsLocallyBoundedMeasurable example3DualObsA :=
  isLocallyBoundedMeasurable_example3CtrlA

/-- `example3DualObsC` is locally bounded measurable on `ℝ`. -/
theorem isLocallyBoundedMeasurable_example3DualObsC :
    IsLocallyBoundedMeasurable example3DualObsC := by
  have hc : Continuous fun t : ℝ ↦ -(Real.sqrt (2 * max (-t - 1) 0) * Real.exp (t + 1 / 2)) :=
    ((Real.continuous_sqrt.comp (continuous_const.mul
      ((continuous_neg.sub continuous_const).max continuous_const))).mul
      (Real.continuous_exp.comp (continuous_id.add continuous_const))).neg
  exact isLocallyBoundedMeasurable_of_continuous (hc.smul continuous_const)

private lemma adjointA_example3ObsA : adjointA example3ObsA = example3CtrlA := by
  funext t
  rw [adjointA_apply, example3ObsA, example3CtrlA, smul_one_transpose_fin_one, ← neg_smul]

private lemma adjointB_example3ObsC : adjointB example3ObsC = example3CtrlB := by
  funext t
  rw [adjointB_apply, example3ObsC, example3CtrlB, smul_one_transpose_fin_one, ← neg_smul, neg_neg]

private lemma dualA_example3ObsA : dualA example3ObsA = example3DualObsA := by
  funext t
  rw [dualA_apply, example3ObsA, example3DualObsA, smul_one_transpose_fin_one]

private lemma dualB_example3ObsC : dualB example3ObsC = example3DualObsC := by
  funext t
  rw [dualB_apply, example3ObsC, example3DualObsC, smul_one_transpose_fin_one, neg_neg]

/-- Transition matrix of `example3CtrlA`: `Φ(t, τ) = exp ((τ² - t²) / 2) I` for all `t, τ ∈ ℝ`. -/
theorem transitionMatrix_example3CtrlA (t τ : ℝ) :
    transitionMatrix example3CtrlA t τ = Real.exp ((τ ^ 2 - t ^ 2) / 2) • 1 := by
  have hg : ∀ r : ℝ, HasDerivAt (fun u : ℝ ↦ -(u ^ 2 / 2)) (example3CtrlA r 0 0) r := by
    intro r
    have hd : HasDerivAt (fun u : ℝ ↦ -(u ^ 2 / 2)) (-((2 * r ^ (2 - 1)) / 2)) r :=
      ((hasDerivAt_pow 2 r).div_const 2).neg
    refine hd.congr_deriv ?_
    simp only [example3CtrlA, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    ring
  rw [fin_one_eq_smul_one (transitionMatrix example3CtrlA t τ),
    transitionMatrix_fin_one_of_hasDerivAt isLocallyBoundedMeasurable_example3CtrlA hg t τ]
  congr 2
  ring

/-- Controllability Gramian of Subsection 4.3 (Example 3): for `t ≥ 1` and `σ ≥ 0`,
`W(t, t + σ) = (exp (2 (σ - 1) t + (σ - 1)²) - exp (-2 t + 1)) I`. -/
theorem ctrlGramian_example3Ctrl {t σ : ℝ} (ht : 1 ≤ t) (hσ : 0 ≤ σ) :
    ctrlGramian example3CtrlA example3CtrlB t (t + σ) =
      (Real.exp (2 * (σ - 1) * t + (σ - 1) ^ 2) - Real.exp (-2 * t + 1)) • 1 := by
  rw [ctrlGramian_def]
  let F : ℝ → ℝ := fun s ↦ Real.exp (s ^ 2 - 2 * s + 1 - t ^ 2)
  have hcongr : (∫ s in t..(t + σ),
        transitionMatrix example3CtrlA t s * example3CtrlB s * (example3CtrlB s)ᵀ *
          (transitionMatrix example3CtrlA t s)ᵀ) =
      ∫ s in t..(t + σ),
        (2 * (s - 1) * Real.exp (s ^ 2 - 2 * s + 1 - t ^ 2)) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le (by linarith)] at hs
    have hs1 : 0 ≤ s - 1 := by linarith [hs.1]
    rw [transitionMatrix_example3CtrlA t s, example3CtrlB, max_eq_left hs1,
      smul_one_transpose_fin_one, smul_one_transpose_fin_one,
      smul_one_mul_smul_one_fin_one, smul_one_mul_smul_one_fin_one,
      smul_one_mul_smul_one_fin_one]
    congr 1
    have hsq : Real.sqrt (2 * (s - 1)) * Real.sqrt (2 * (s - 1)) = 2 * (s - 1) :=
      Real.mul_self_sqrt (by linarith)
    calc
      Real.exp ((s ^ 2 - t ^ 2) / 2) * (Real.sqrt (2 * (s - 1)) * Real.exp (-s + 1 / 2)) *
          (Real.sqrt (2 * (s - 1)) * Real.exp (-s + 1 / 2)) * Real.exp ((s ^ 2 - t ^ 2) / 2)
          = (Real.sqrt (2 * (s - 1)) * Real.sqrt (2 * (s - 1))) *
              (Real.exp ((s ^ 2 - t ^ 2) / 2) * Real.exp (-s + 1 / 2) *
                Real.exp (-s + 1 / 2) * Real.exp ((s ^ 2 - t ^ 2) / 2)) := by ring
      _ = 2 * (s - 1) * Real.exp (s ^ 2 - 2 * s + 1 - t ^ 2) := by
          rw [hsq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
          congr 2
          ring
  have hderiv : ∀ s ∈ uIcc t (t + σ),
      HasDerivAt F (2 * (s - 1) * Real.exp (s ^ 2 - 2 * s + 1 - t ^ 2)) s := by
    intro s _
    have hpoly : HasDerivAt (fun u : ℝ ↦ u ^ 2 - 2 * u + 1 - t ^ 2)
        (2 * s ^ (2 - 1) - 2 * 1 + 0 - 0) s :=
      ((((hasDerivAt_pow 2 s).sub ((hasDerivAt_id s).const_mul 2)).add
        (hasDerivAt_const s 1)).sub (hasDerivAt_const s (t ^ 2)))
    refine hpoly.exp.congr_deriv ?_
    ring
  have hint : IntervalIntegrable
      (fun s ↦ 2 * (s - 1) * Real.exp (s ^ 2 - 2 * s + 1 - t ^ 2)) volume t (t + σ) :=
    ((continuous_const.mul (continuous_id.sub continuous_const)).mul
      (Real.continuous_exp.comp
        ((((continuous_pow 2).sub (continuous_const.mul continuous_id)).add continuous_const).sub
          continuous_const))).intervalIntegrable t (t + σ)
  rw [hcongr, fin_one_intervalIntegral_smul_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  congr 1
  dsimp only [F]
  congr 1 <;> congr 1 <;> ring

/-- Subsection 4.3 (Example 3, Eq. (4.4)): `(example3CtrlA, example3CtrlB)` is completely
controllable on `[1, ∞)` (witnessed at `tf = t + 1`, where `W(t, t + 1) = (1 - e^{-2t + 1}) I > 0`).
-/
theorem example_3_ctrl_cc : IsCompletelyControllableOn example3CtrlA example3CtrlB (Ici 1) := by
  rw [isCompletelyControllableOn_iff]
  intro t ht
  rw [controllableAt_iff_exists_posDef_ctrlGramian isLocallyBoundedMeasurable_example3CtrlA
    isLocallyBoundedMeasurable_example3CtrlB t]
  refine ⟨t + 1, by linarith, ?_⟩
  rw [ctrlGramian_example3Ctrl ht zero_le_one]
  refine posDef_smul_one_fin_one ?_
  have h0 : 2 * ((1 : ℝ) - 1) * t + ((1 : ℝ) - 1) ^ 2 = 0 := by ring
  rw [h0, Real.exp_zero]
  have ht1 : 1 ≤ t := ht
  exact sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))

/-- Subsection 4.3 (Example 3): `example3CtrlA` fails the nonuniform Kalman property on `[1, ∞)`
because `‖Φ(τ - h, τ)‖ = exp (h τ - h² / 2)` grows at arbitrary exponential rate in `τ`. -/
theorem example_3_ctrl_not_nonuniformKalman : ¬ HasNonuniformKalmanOn example3CtrlA (Ici 1) := by
  intro hkal
  obtain ⟨ν, hν, α, hα_pos, _, hbd⟩ := (hasNonuniformKalmanOn_iff example3CtrlA (Ici 1)).mp hkal
  let h : ℝ := ν + 1
  have hh_pos : 0 < h := by positivity
  have hαh_pos : 0 < α h := hα_pos h hh_pos.le
  let τ : ℝ := max (1 + h) (h ^ 2 / 2 + max (Real.log (α h)) 0 + 1)
  have hτ_ge : 1 + h ≤ τ := le_max_left _ _
  have hτ_mem : τ ∈ Ici (1 : ℝ) := by change 1 ≤ τ; linarith
  have ht_mem : τ - h ∈ Ici (1 : ℝ) := by change 1 ≤ τ - h; linarith
  have hstep := hbd (τ - h) ht_mem τ hτ_mem
  have hnorm : ‖transitionMatrix example3CtrlA (τ - h) τ‖ = Real.exp (h * τ - h ^ 2 / 2) := by
    rw [transitionMatrix_example3CtrlA, norm_smul_one_fin_one, abs_of_pos (Real.exp_pos _)]
    congr 1
    ring
  have habs_τ : |τ| = τ := abs_of_pos (by linarith)
  have habs_diff : |τ - h - τ| = h := by
    rw [show τ - h - τ = -h by ring, abs_neg, abs_of_pos hh_pos]
  rw [hnorm, habs_τ, habs_diff, ← Real.exp_log hαh_pos, ← Real.exp_add] at hstep
  have hexp_le : h * τ - h ^ 2 / 2 ≤ ν * τ + Real.log (α h) := Real.exp_le_exp.mp hstep
  have hsub : τ = h * τ - ν * τ := by dsimp only [h]; ring
  have hτ_gt : h ^ 2 / 2 + max (Real.log (α h)) 0 + 1 ≤ τ := le_max_right _ _
  have hlog : Real.log (α h) ≤ max (Real.log (α h)) 0 := le_max_left _ _
  linarith

/-- Subsection 4.3 (Example 3, Eq. (4.4)): `(example3CtrlA, example3CtrlB)` is not uniformly
completely controllable on `[1, ∞)`. -/
theorem example_3_ctrl_not_ucc : ¬ IsUCCOn example3CtrlA example3CtrlB (Ici 1) := by
  intro hucc
  have hkal := (proposition_1_ucc_kalman isLocallyBoundedMeasurable_example3CtrlA
    isLocallyBoundedMeasurable_example3CtrlB (Or.inr (Or.inl ⟨1, rfl⟩)) hucc).1
  exact example_3_ctrl_not_nonuniformKalman hkal.hasNonuniformKalmanOn

/-- Subsection 4.3 (Example 3, Eq. (4.4)): `(example3CtrlA, example3CtrlB)` is not nonuniformly
completely controllable on `[1, ∞)`. -/
theorem example_3_ctrl_not_nucc : ¬ IsNUCCOn example3CtrlA example3CtrlB (Ici 1) := by
  intro hnucc
  exact example_3_ctrl_not_nonuniformKalman (lemma_1_nucc_kalman
    isLocallyBoundedMeasurable_example3CtrlA isLocallyBoundedMeasurable_example3CtrlB
    (Or.inr (Or.inl ⟨1, rfl⟩)) hnucc)

/-- Subsection 4.3 (Example 3, Eqs. (4.5a)–(4.5b)): the adjoint observation system
`(example3ObsA, example3ObsC)` is completely observable on `[1, ∞)` and is neither uniformly
completely observable nor nonuniformly completely observable on `[1, ∞)`. -/
theorem example_3_obs_co_not_uco_not_nuco :
    IsCompletelyObservableOn example3ObsA example3ObsC (Ici 1) ∧
    ¬ IsUCOOn example3ObsA example3ObsC (Ici 1) ∧
    ¬ IsNUCOOn example3ObsA example3ObsC (Ici 1) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [isCompletelyObservableOn_iff]
    intro t ht
    rw [observableAt_iff]
    refine ⟨t + 1, by linarith, ?_⟩
    have hdu := (theorem_3_gramian_duality isLocallyBoundedMeasurable_example3ObsA
      isLocallyBoundedMeasurable_example3ObsC t 1).1.1
    rw [hdu, adjointA_example3ObsA, adjointB_example3ObsC,
      ctrlGramian_example3Ctrl ht zero_le_one]
    refine posDef_smul_one_fin_one ?_
    have h0 : 2 * ((1 : ℝ) - 1) * t + ((1 : ℝ) - 1) ^ 2 = 0 := by ring
    rw [h0, Real.exp_zero]
    have ht1 : 1 ≤ t := ht
    exact sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  · rw [theorem_uco_adjoint_iff isLocallyBoundedMeasurable_example3ObsA
      isLocallyBoundedMeasurable_example3ObsC (Ici 1), adjointA_example3ObsA,
      adjointB_example3ObsC]
    exact example_3_ctrl_not_ucc
  · rw [theorem_5_adjoint_nuco_iff_nucc isLocallyBoundedMeasurable_example3ObsA
      isLocallyBoundedMeasurable_example3ObsC (Ici 1), adjointA_example3ObsA,
      adjointB_example3ObsC]
    exact example_3_ctrl_not_nucc

private lemma dualA_example3DualObsA : dualA example3DualObsA = example3ObsA := by
  rw [← dualA_example3ObsA]
  funext t
  exact dualA_dualA example3ObsA t

private lemma isBackwardNUCOOn_iff_dual_nucc {A : ℝ → Matrix (Fin 1) (Fin 1) ℝ}
    {C : ℝ → Matrix (Fin 1) (Fin 1) ℝ}
    (hA : IsLocallyBoundedMeasurable A) (hC : IsLocallyBoundedMeasurable C) (c : ℝ) :
    IsBackwardNUCOOn A C (Iic (-c)) ↔ IsNUCCOn (dualA A) (dualB C) (Ici c) := by
  have hfig := figure_1_halfline_square hA.comp_neg.neg hC.comp_neg.neg c
  have hAA : (fun t ↦ -(-A (-(-t)))) = A := funext fun t ↦ by simp
  have hCC : (fun t ↦ -(-C (-(-t)))) = C := funext fun t ↦ by simp
  rw [hAA, hCC] at hfig
  have hadj := theorem_5_adjoint_nuco_iff_nucc hA.comp_neg.neg hC.comp_neg.neg (Ici c)
  have hadjA : adjointA (fun t ↦ -A (-t)) = dualA A :=
    funext fun t ↦ by simp only [adjointA_apply, dualA_apply, Matrix.transpose_neg, neg_neg]
  have hadjB : adjointB (fun t ↦ -C (-t)) = dualB C :=
    funext fun t ↦ by simp only [adjointB_apply, dualB_apply, Matrix.transpose_neg, neg_neg]
  rw [hadjA, hadjB] at hadj
  exact hfig.symm.trans hadj

private lemma isBackwardUCOOn_iff_dual_ucc {A : ℝ → Matrix (Fin 1) (Fin 1) ℝ}
    {C : ℝ → Matrix (Fin 1) (Fin 1) ℝ}
    (hA : IsLocallyBoundedMeasurable A) (hC : IsLocallyBoundedMeasurable C) (c : ℝ) :
    IsBackwardUCOOn A C (Iic (-c)) ↔ IsUCCOn (dualA A) (dualB C) (Ici c) := by
  rw [isBackwardUCOOn_iff, isUCCOn_iff]
  constructor <;> rintro ⟨σ, hσ, α₀, hα₀, α₁, hα₁, β₀, hβ₀, β₁, hβ₁, h⟩ <;>
    refine ⟨σ, hσ, β₀, hβ₀, β₁, hβ₁, α₀, hα₀, α₁, hα₁, fun s hs ↦ ?_⟩
  · have hdu := theorem_3_gramian_duality hA hC (-s - σ) σ
    rw [show -(-s - σ) - σ = s by ring, show -(-s - σ) = s + σ by ring,
      show -s - σ + σ = -s by ring] at hdu
    have ht := h (-s) (show -s ≤ -c by linarith [show c ≤ s from hs])
    rw [hdu.1.2, hdu.2.2] at ht
    exact ⟨ht.2.2.1, ht.2.2.2, ht.1, ht.2.1⟩
  · have hdu := theorem_3_gramian_duality hA hC (s - σ) σ
    rw [show -(s - σ) - σ = -s by ring, show -(s - σ) = -s + σ by ring,
      sub_add_cancel] at hdu
    have ht := h (-s) (show c ≤ -s by linarith [show s ≤ -c from hs])
    rw [hdu.1.2, hdu.2.2]
    exact ⟨ht.2.2.1, ht.2.2.2, ht.1, ht.2.1⟩

/-- Subsection 4.3 (Example 3, Eqs. (4.6a)–(4.6b)): on `(-∞, -1]`, both the dual control system
`(dualA example3ObsA, dualB example3ObsC)` and the time-reversed observation system
`(example3DualObsA, example3DualObsC)` possess backward-window positive-definite Gramians for every
`t ≤ -1` while failing both uniform and nonuniform backward controllability / observability. -/
theorem example_3_dual_neg :
    ((∀ t ∈ Iic (-1 : ℝ), (ctrlGramian example3DualObsA example3DualObsC (t - 1) t).PosDef) ∧
      ¬ IsBackwardUCCOn example3DualObsA example3DualObsC (Iic (-1)) ∧
      ¬ IsBackwardNUCCOn example3DualObsA example3DualObsC (Iic (-1))) ∧
    ((∀ t ∈ Iic (-1 : ℝ), (obsGramian example3DualObsA example3DualObsC (t - 1) t).PosDef) ∧
      ¬ IsBackwardUCOOn example3DualObsA example3DualObsC (Iic (-1)) ∧
      ¬ IsBackwardNUCOOn example3DualObsA example3DualObsC (Iic (-1))) := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · intro t ht
    have ht_le : t ≤ -1 := ht
    have hdu := (theorem_3_gramian_duality isLocallyBoundedMeasurable_example3ObsA
      isLocallyBoundedMeasurable_example3ObsC (-t) 1).2.2
    rw [neg_neg, dualA_example3ObsA, dualB_example3ObsC] at hdu
    rw [← hdu, obsBackwardGramian_def]
    have hM := (theorem_3_gramian_duality isLocallyBoundedMeasurable_example3ObsA
      isLocallyBoundedMeasurable_example3ObsC (-t) 1).1.1
    rw [adjointA_example3ObsA, adjointB_example3ObsC,
      ctrlGramian_example3Ctrl (by linarith) zero_le_one] at hM
    have hΦ_ne : transitionMatrix example3ObsA (-t) (-t + 1) 0 0 ≠ 0 := by
      have hg : ∀ r : ℝ, HasDerivAt (fun u : ℝ ↦ u ^ 2 / 2) (example3ObsA r 0 0) r := by
        intro r
        refine ((hasDerivAt_pow 2 r).div_const 2).congr_deriv ?_
        simp only [example3ObsA, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
        ring
      rw [transitionMatrix_fin_one_of_hasDerivAt isLocallyBoundedMeasurable_example3ObsA hg]
      exact (Real.exp_pos _).ne'
    rw [fin_one_eq_smul_one (transitionMatrix example3ObsA (-t) (-t + 1)), hM,
      smul_one_transpose_fin_one, smul_one_mul_smul_one_fin_one, smul_one_mul_smul_one_fin_one]
    refine posDef_smul_one_fin_one ?_
    have h0 : 2 * ((1 : ℝ) - 1) * (-t) + ((1 : ℝ) - 1) ^ 2 = 0 := by ring
    rw [h0, Real.exp_zero]
    have hsub : 0 < 1 - Real.exp (-2 * (-t) + 1) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
    have hsq : 0 < transitionMatrix example3ObsA (-t) (-t + 1) 0 0 *
        transitionMatrix example3ObsA (-t) (-t + 1) 0 0 := mul_self_pos.mpr hΦ_ne
    nlinarith
  · rw [← dualA_example3ObsA, ← dualB_example3ObsC,
      ← theorem_uco_dual_halfline_iff_backward isLocallyBoundedMeasurable_example3ObsA
        isLocallyBoundedMeasurable_example3ObsC 1]
    exact example_3_obs_co_not_uco_not_nuco.2.1
  · rw [← dualA_example3ObsA, ← dualB_example3ObsC,
      ← theorem_6_dual_halfline_iff_backward isLocallyBoundedMeasurable_example3ObsA
        isLocallyBoundedMeasurable_example3ObsC 1]
    exact example_3_obs_co_not_uco_not_nuco.2.2
  · intro t ht
    have ht_le : t ≤ -1 := ht
    let g : ℝ → ℝ := fun s ↦ Real.exp ((t - 1) ^ 2 - s ^ 2) * (2 * (-s - 1)) * Real.exp (2 * s + 1)
    have hcongr : obsGramian example3DualObsA example3DualObsC (t - 1) t =
        (∫ s in (t - 1)..t, g s) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      rw [obsGramian_def, ← fin_one_intervalIntegral_smul_one]
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le (by linarith)] at hs
      have hs_nn : 0 ≤ -s - 1 := by linarith [hs.2]
      rw [show example3DualObsA = example3CtrlA from rfl,
        transitionMatrix_example3CtrlA s (t - 1), example3DualObsC, max_eq_left hs_nn,
        smul_one_transpose_fin_one, smul_one_transpose_fin_one,
        smul_one_mul_smul_one_fin_one, smul_one_mul_smul_one_fin_one,
        smul_one_mul_smul_one_fin_one]
      congr 1
      have hsq : Real.sqrt (2 * (-s - 1)) * Real.sqrt (2 * (-s - 1)) = 2 * (-s - 1) :=
        Real.mul_self_sqrt (by linarith)
      have he1 : Real.exp (((t - 1) ^ 2 - s ^ 2) / 2) * Real.exp (((t - 1) ^ 2 - s ^ 2) / 2) =
          Real.exp ((t - 1) ^ 2 - s ^ 2) := by
        rw [← Real.exp_add]; congr 1; ring
      have he2 : Real.exp (s + 1 / 2) * Real.exp (s + 1 / 2) = Real.exp (2 * s + 1) := by
        rw [← Real.exp_add]; congr 1; ring
      dsimp only [g]
      calc
        Real.exp (((t - 1) ^ 2 - s ^ 2) / 2) *
            (-(Real.sqrt (2 * (-s - 1)) * Real.exp (s + 1 / 2))) *
            (-(Real.sqrt (2 * (-s - 1)) * Real.exp (s + 1 / 2))) *
            Real.exp (((t - 1) ^ 2 - s ^ 2) / 2)
            = (Real.exp (((t - 1) ^ 2 - s ^ 2) / 2) * Real.exp (((t - 1) ^ 2 - s ^ 2) / 2)) *
                (Real.sqrt (2 * (-s - 1)) * Real.sqrt (2 * (-s - 1))) *
                (Real.exp (s + 1 / 2) * Real.exp (s + 1 / 2)) := by ring
        _ = Real.exp ((t - 1) ^ 2 - s ^ 2) * (2 * (-s - 1)) * Real.exp (2 * s + 1) := by
            rw [he1, hsq, he2]
    rw [hcongr]
    refine posDef_smul_one_fin_one ?_
    have hg_cont : Continuous g := by
      dsimp only [g]
      exact ((Real.continuous_exp.comp (continuous_const.sub (continuous_pow 2))).mul
        (continuous_const.mul (continuous_neg.sub continuous_const))).mul
        (Real.continuous_exp.comp ((continuous_const.mul continuous_id).add continuous_const))
    have hg_nn : ∀ s ∈ Ioc (t - 1) t, 0 ≤ g s := by
      intro s hs
      dsimp only [g]
      have hs1 : 0 ≤ 2 * (-s - 1) := by linarith [hs.2]
      exact mul_nonneg (mul_nonneg (Real.exp_pos _).le hs1) (Real.exp_pos _).le
    have hg_pos : 0 < g (t - 1 / 2) := by
      dsimp only [g]
      have hs1 : 0 < 2 * (-(t - 1 / 2) - 1) := by linarith
      exact mul_pos (mul_pos (Real.exp_pos _) hs1) (Real.exp_pos _)
    exact intervalIntegral.integral_pos (by linarith) hg_cont.continuousOn hg_nn
      ⟨t - 1 / 2, ⟨by linarith, by linarith⟩, hg_pos⟩
  · rw [show (-1 : ℝ) = -(1 : ℝ) from rfl,
      isBackwardUCOOn_iff_dual_ucc isLocallyBoundedMeasurable_example3DualObsA
        isLocallyBoundedMeasurable_example3DualObsC 1]
    intro hucc
    have hkal := (proposition_1_ucc_kalman
      (isLocallyBoundedMeasurable_dualA isLocallyBoundedMeasurable_example3DualObsA)
      (isLocallyBoundedMeasurable_dualB isLocallyBoundedMeasurable_example3DualObsC)
      (Or.inr (Or.inl ⟨1, rfl⟩)) hucc).1
    rw [dualA_example3DualObsA, ← hasKalmanConditionOn_adjoint_iff
      isLocallyBoundedMeasurable_example3ObsA (Ici 1), adjointA_example3ObsA] at hkal
    exact example_3_ctrl_not_nonuniformKalman hkal.hasNonuniformKalmanOn
  · rw [show (-1 : ℝ) = -(1 : ℝ) from rfl,
      isBackwardNUCOOn_iff_dual_nucc isLocallyBoundedMeasurable_example3DualObsA
        isLocallyBoundedMeasurable_example3DualObsC 1]
    intro hnucc
    have hkal := lemma_1_nucc_kalman
      (isLocallyBoundedMeasurable_dualA isLocallyBoundedMeasurable_example3DualObsA)
      (isLocallyBoundedMeasurable_dualB isLocallyBoundedMeasurable_example3DualObsC)
      (Or.inr (Or.inl ⟨1, rfl⟩)) hnucc
    rw [dualA_example3DualObsA, ← hasNonuniformKalmanOn_adjoint_iff
      isLocallyBoundedMeasurable_example3ObsA (Ici 1), adjointA_example3ObsA] at hkal
    exact example_3_ctrl_not_nonuniformKalman hkal

end Example3

/-! ### 4. Example 4: NUCO and CO Without UCO, and Strict Observability Hierarchy -/

section Example4

/-- Scalar `1 × 1` plant matrix `A(t) = -(t sin t) I` of Subsection 4.4 (Example 4, Eq. (4.7a)
`\label{ex4a}`). -/
@[expose]
noncomputable def example4A (t : ℝ) : Matrix (Fin 1) (Fin 1) ℝ :=
  (-(t * Real.sin t)) • 1

/-- Scalar `1 × 1` output matrix `C(t) = I` of Subsection 4.4 (Example 4, Eq. (4.7b)
`\label{ex4b}`). -/
@[expose]
def example4C (_ : ℝ) : Matrix (Fin 1) (Fin 1) ℝ := 1

/-- `example4A` is locally bounded measurable on `ℝ`. -/
theorem isLocallyBoundedMeasurable_example4A : IsLocallyBoundedMeasurable example4A :=
  isLocallyBoundedMeasurable_of_continuous
    (((continuous_id.mul Real.continuous_sin).neg).smul continuous_const)

/-- `example4C` is locally bounded measurable on `ℝ`. -/
theorem isLocallyBoundedMeasurable_example4C : IsLocallyBoundedMeasurable example4C :=
  isLocallyBoundedMeasurable_const 1

/-- Transition matrix of Subsection 4.4 (Example 4):
`Φ(t, s) = exp (t cos t - s cos s + sin s - sin t) I` for all `t, s ∈ ℝ`. -/
theorem transitionMatrix_example4A (t s : ℝ) :
    transitionMatrix example4A t s =
      Real.exp (t * Real.cos t - s * Real.cos s + Real.sin s - Real.sin t) • 1 := by
  have hg : ∀ r : ℝ, HasDerivAt (fun u : ℝ ↦ u * Real.cos u - Real.sin u) (example4A r 0 0) r := by
    intro r
    have hd : HasDerivAt (fun u : ℝ ↦ u * Real.cos u - Real.sin u)
        ((1 * Real.cos r + r * (-Real.sin r)) - Real.cos r) r :=
      ((hasDerivAt_id r).mul (Real.hasDerivAt_cos r)).sub (Real.hasDerivAt_sin r)
    refine hd.congr_deriv ?_
    simp only [example4A, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    ring
  rw [fin_one_eq_smul_one (transitionMatrix example4A t s),
    transitionMatrix_fin_one_of_hasDerivAt isLocallyBoundedMeasurable_example4A hg t s]
  congr 2
  ring

/-- Subsection 4.4 (Example 4): `example4A` has nonuniform bounded growth on `ℝ`, witnessed by
`‖Φ(t, s)‖ ≤ exp 2 · exp (2 |s|) · exp |t - s|`. -/
theorem example_4_nubg : HasNUBGOn example4A univ := by
  rw [hasNUBGOn_iff]
  refine ⟨Real.exp 2, 1, 2, Real.exp_pos 2, zero_lt_one, by norm_num, fun t _ s _ ↦ ?_⟩
  rw [transitionMatrix_example4A, norm_smul_one_fin_one, abs_of_pos (Real.exp_pos _),
    ← Real.exp_add, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have h1 : t * Real.cos t - s * Real.cos t = (t - s) * Real.cos t := by ring
  have h2 : (t - s) * Real.cos t ≤ |t - s| := by
    calc (t - s) * Real.cos t
        ≤ |(t - s) * Real.cos t| := le_abs_self _
      _ = |t - s| * |Real.cos t| := abs_mul (t - s) (Real.cos t)
      _ ≤ |t - s| * 1 := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one t) (abs_nonneg _)
      _ = |t - s| := mul_one _
  have h3 : s * Real.cos t - s * Real.cos s ≤ 2 * |s| := by
    calc s * Real.cos t - s * Real.cos s
        = s * (Real.cos t - Real.cos s) := by ring
      _ ≤ |s * (Real.cos t - Real.cos s)| := le_abs_self _
      _ = |s| * |Real.cos t - Real.cos s| := abs_mul s _
      _ ≤ |s| * (|Real.cos t| + |Real.cos s|) :=
            mul_le_mul_of_nonneg_left (abs_sub _ _) (abs_nonneg _)
      _ ≤ |s| * (1 + 1) :=
            mul_le_mul_of_nonneg_left (add_le_add (Real.abs_cos_le_one t) (Real.abs_cos_le_one s))
              (abs_nonneg _)
      _ = 2 * |s| := by ring
  have h4 : Real.sin s ≤ 1 := Real.sin_le_one s
  have h5 : -1 ≤ Real.sin t := Real.neg_one_le_sin t
  linarith

/-- Subsection 4.4 (Example 4): `(example4A, example4C)` is nonuniformly completely observable and
completely observable on `ℝ` (by Example 1 with `C(t)ᵀ C(t) = I`). -/
theorem example_4_nuco_and_co :
    IsNUCOOn example4A example4C univ ∧ IsCompletelyObservableOn example4A example4C univ := by
  refine example_1_nuco_of_nubg_output_bounds isLocallyBoundedMeasurable_example4A
    isLocallyBoundedMeasurable_example4C example_4_nubg
    (c₀ := 1) (c₁ := 1) (γ₀ := 1) (γ₁ := 1)
    zero_lt_one zero_lt_one zero_lt_one zero_lt_one fun t ↦ ?_
  rw [example4C, Matrix.transpose_one, Matrix.one_mul]
  have hlo : Real.exp (-2 * 1 * |t|) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith [abs_nonneg t])
  have hhi : 1 ≤ Real.exp (2 * 1 * |t|) := Real.one_le_exp (by positivity)
  have hid : (1 : Matrix (Fin 1) (Fin 1) ℝ) = (1 : ℝ) • 1 := (one_smul _ _).symm
  refine ⟨?_, ?_⟩
  · conv_rhs => rw [hid]
    exact smul_one_le_smul_one_fin_one (by linarith)
  · conv_lhs => rw [hid]
    exact smul_one_le_smul_one_fin_one (by linarith)

/-- Subsection 4.4 (Example 4): `example4A` fails Kalman's uniform bounded-growth condition on `ℝ`,
witnessed along `t = 2 n π` and `s = 3 π / 2 + 2 (n - 1) π` where `|t - s| = π / 2` and
`t cos t - s cos s + sin s - sin t = 2 n π - 1 → +∞`. -/
theorem example_4_not_kalman : ¬ HasKalmanConditionOn example4A univ := by
  intro hkal
  obtain ⟨α, hα_pos, _, hbd⟩ := (hasKalmanConditionOn_def example4A univ).mp hkal
  have hpi2_nn : (0 : ℝ) ≤ π / 2 := by positivity
  have hα_pi2 : 0 < α (π / 2) := hα_pos (π / 2) hpi2_nn
  obtain ⟨n, hn⟩ := exists_nat_gt ((Real.log (α (π / 2)) + 1) / (2 * π))
  let t : ℝ := 2 * (n : ℝ) * π
  let s : ℝ := 3 * π / 2 + 2 * ((n : ℝ) - 1) * π
  have hstep := hbd t trivial s trivial
  have hdiff : |t - s| = π / 2 := by
    have hts : t - s = π / 2 := by dsimp only [t, s]; ring
    rw [hts, abs_of_pos (by positivity)]
  have hcos_t : Real.cos t = 1 := by
    have ht_eq : t = (n : ℝ) * (2 * π) := by dsimp only [t]; ring
    rw [ht_eq]
    exact Real.cos_nat_mul_two_pi n
  have hsin_t : Real.sin t = 0 := by
    have ht_eq : t = (2 * n : ℕ) * π := by
      dsimp only [t]; push_cast; ring
    rw [ht_eq]
    exact Real.sin_nat_mul_pi (2 * n)
  have hs_shift : s = 3 * π / 2 + ((n : ℤ) - 1 : ℤ) * (2 * π) := by
    dsimp only [s]
    push_cast
    ring
  have hcos_s : Real.cos s = 0 := by
    rw [hs_shift, Real.cos_add_int_mul_two_pi,
      show (3 * π / 2 : ℝ) = π / 2 + π by ring, Real.cos_add_pi, Real.cos_pi_div_two, neg_zero]
  have hsin_s : Real.sin s = -1 := by
    rw [hs_shift, Real.sin_add_int_mul_two_pi,
      show (3 * π / 2 : ℝ) = π / 2 + π by ring, Real.sin_add_pi, Real.sin_pi_div_two]
  have hnorm : ‖transitionMatrix example4A t s‖ = Real.exp (2 * (n : ℝ) * π - 1) := by
    rw [transitionMatrix_example4A, norm_smul_one_fin_one, abs_of_pos (Real.exp_pos _),
      hcos_t, hsin_t, hcos_s, hsin_s]
    congr 1
    dsimp only [t]
    ring
  rw [hnorm, hdiff, ← Real.exp_log hα_pi2] at hstep
  have hexp_le : 2 * (n : ℝ) * π - 1 ≤ Real.log (α (π / 2)) := Real.exp_le_exp.mp hstep
  have hpi_pos : 0 < 2 * π := by positivity
  have hn_gt : Real.log (α (π / 2)) + 1 < 2 * (n : ℝ) * π := by
    have hmul := (div_lt_iff₀ hpi_pos).mp hn
    linarith
  linarith

/-- Subsection 4.4 (Example 4): `(example4A, example4C)` is not uniformly completely observable on
`ℝ` (by Theorem 4 and `example_4_not_kalman`). -/
theorem example_4_not_uco : ¬ IsUCOOn example4A example4C univ := by
  intro huco
  obtain ⟨σ, huco_at⟩ := (isUCOOn_iff_exists_isUCOOnAt example4A example4C univ).mp huco
  have hbounds := (isUCOOnAt_iff_bounds example4A example4C univ σ).mp huco_at
  have hkal := (theorem_4_uco_iff isLocallyBoundedMeasurable_example4A
    isLocallyBoundedMeasurable_example4C (Or.inl rfl) σ).1 hbounds
  exact example_4_not_kalman hkal

/-- Remark 7 (at the end of Section 4): nonuniform complete observability (NUCO) sits strictly
halfway between complete observability (CO) and uniform complete observability (UCO):
1. `IsUCOOn → IsNUCOOn → IsCompletelyObservableOn` on `ℝ` or any closed half-line;
2. `(example4A, example4C)` on `ℝ` is NUCO and CO, yet not UCO;
3. `(example3ObsA, example3ObsC)` on `[1, ∞)` is CO, yet neither UCO nor NUCO. -/
theorem section_4_strict_hierarchy :
    (∀ {ι μ : Type*} [Fintype ι] [Fintype μ] [DecidableEq ι]
        {A : ℝ → Matrix ι ι ℝ} {C : ℝ → Matrix μ ι ℝ},
        IsLocallyBoundedMeasurable A → IsLocallyBoundedMeasurable C →
        ∀ {J : Set ℝ}, (J = univ ∨ (∃ c, J = Ici c) ∨ (∃ c, J = Iic c)) →
        (IsUCOOn A C J → IsNUCOOn A C J) ∧
          (IsNUCOOn A C J → IsCompletelyObservableOn A C J)) ∧
    (∃ A C : ℝ → Matrix (Fin 1) (Fin 1) ℝ,
      IsLocallyBoundedMeasurable A ∧ IsLocallyBoundedMeasurable C ∧
      IsNUCOOn A C univ ∧ IsCompletelyObservableOn A C univ ∧ ¬ IsUCOOn A C univ) ∧
    (∃ A C : ℝ → Matrix (Fin 1) (Fin 1) ℝ,
      IsLocallyBoundedMeasurable A ∧ IsLocallyBoundedMeasurable C ∧
      IsCompletelyObservableOn A C (Ici 1) ∧
      ¬ IsUCOOn A C (Ici 1) ∧ ¬ IsNUCOOn A C (Ici 1)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro ι μ _ _ _ A C hA hC J hJ
    exact ⟨fun h ↦ h.isNUCOOn hA hC hJ, fun h ↦ h.isCompletelyObservableOn⟩
  · exact ⟨example4A, example4C, isLocallyBoundedMeasurable_example4A,
      isLocallyBoundedMeasurable_example4C, example_4_nuco_and_co.1, example_4_nuco_and_co.2,
      example_4_not_uco⟩
  · exact ⟨example3ObsA, example3ObsC, isLocallyBoundedMeasurable_example3ObsA,
      isLocallyBoundedMeasurable_example3ObsC, example_3_obs_co_not_uco_not_nuco.1,
      example_3_obs_co_not_uco_not_nuco.2.1, example_3_obs_co_not_uco_not_nuco.2.2⟩

end Example4

end Papers.arxiv_2508_09918
