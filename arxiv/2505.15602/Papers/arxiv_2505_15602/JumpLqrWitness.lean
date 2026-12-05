module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Cheridito, Jean-Loup Dupret,
   Donatien Hainaut, "Deep Learning for Continuous-Time Stochastic Control with Jumps",
   arXiv:2505.15602 (v3), https://arxiv.org/abs/2505.15602. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_15602.JumpLqrRiccati

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.SecondDerivative

/-!
# Unconditional `d = 2` Jump-LQR Joint-Hypothesis Witnesses

Unconditional (`0`-binder) non-degenerate `d = 2` realizations of the jump-diffusion LQR
verification theorems (`jumpLqr_closedForm_cost_verification` and
`jumpLqr_nonlinear_cost_verification`) with nonzero diffusion `Sigma = I₂`, nontrivial zero-mean
4-point jump measure `μZ` (`∫ z ∂μZ = 0`, `∫ ‖z‖² ∂μZ = 1 = ζ`), and 4-atom direction probability
space `Fin 4`, proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `jumpLqr_d2_verification_witness`: joint witness in the constant-intensity regime `Λ₁ = 2`,
  `Λ₂ = 0`, instantiating both `jumpLqr_closedForm_cost_verification` and
  `jumpLqr_nonlinear_cost_verification`.
* `jumpLqr_nonlinear_d2_verification_witness`: joint witness in the genuinely nonlinear
  state-control-dependent intensity regime `Λ₁ = 0`, `Λ₂ = 2 > 0`, instantiating
  `jumpLqr_nonlinear_cost_verification` with integrating-factor trajectory `(m, v)` solving
  `m' = -k m` and `v' = (-2 k + 2 k²) v + 1 + k² m²`.

## Source correspondence

* `GPI2.tex` (`arXiv:2505.15602v3`):
  * Section 5.1 (`\label{Sec:LQR}`, lines 587–606) and Appendix C (`\label{lqr2}`,
    lines 826–861): `jumpLqr_d2_verification_witness`, `jumpLqr_nonlinear_d2_verification_witness`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2505_15602

open Filter InnerProductSpace MeasureTheory ProbabilityTheory Topology
open scoped ENNReal Gradient Matrix RealInnerProductSpace

/-! ### Unconditional `d = 2` non-degenerate Jump-LQR joint-hypothesis witnesses -/

section D2VerificationWitness

private def d2E0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
private def d2E1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
private def d2Dir : Fin 4 → EuclideanSpace ℝ (Fin 2) := ![d2E0, -d2E0, d2E1, -d2E1]

private def d2Prob : Measure (Fin 4) :=
  (1 / 4 : ℝ≥0∞) • (Measure.dirac 0 + Measure.dirac 1 + Measure.dirac 2 + Measure.dirac 3)

private def d2JumpMeasure : Measure (EuclideanSpace ℝ (Fin 2)) :=
  (1 / 4 : ℝ≥0∞) • (Measure.dirac d2E0 + Measure.dirac (-d2E0) +
    Measure.dirac d2E1 + Measure.dirac (-d2E1))

private lemma isProb_d2Prob : IsProbabilityMeasure d2Prob := ⟨by
  rw [d2Prob, smul_apply, add_apply, add_apply, add_apply, Measure.dirac_apply' _ .univ,
    Measure.dirac_apply' _ .univ, Measure.dirac_apply' _ .univ, Measure.dirac_apply' _ .univ]
  simp only [Set.mem_univ, Set.indicator_of_mem, Pi.one_apply, smul_eq_mul]
  rw [show (1 + 1 + 1 + 1 : ℝ≥0∞) = 4 by norm_num, one_div]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)⟩

private lemma d2Dirac4_integrable {α E : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    [NormedAddCommGroup E] (a₀ a₁ a₂ a₃ : α) (g : α → E) :
    Integrable g ((1 / 4 : ℝ≥0∞) • (Measure.dirac a₀ + Measure.dirac a₁ +
      Measure.dirac a₂ + Measure.dirac a₃)) := by
  have hdir : ∀ a, Integrable g (Measure.dirac a) := fun a ↦ integrable_dirac (by simp)
  exact (((((hdir a₀).add_measure (hdir a₁)).add_measure (hdir a₂)).add_measure
    (hdir a₃)).smul_measure (by simp))

private lemma d2Prob_integrable {E : Type*} [NormedAddCommGroup E] (g : Fin 4 → E) :
    Integrable g d2Prob := d2Dirac4_integrable 0 1 2 3 g

private lemma d2JumpMeasure_integrable {E : Type*} [NormedAddCommGroup E]
    (g : EuclideanSpace ℝ (Fin 2) → E) : Integrable g d2JumpMeasure :=
  d2Dirac4_integrable d2E0 (-d2E0) d2E1 (-d2E1) g

private lemma d2Prob_integral (g : Fin 4 → ℝ) :
    ∫ k, g k ∂d2Prob = (1 / 4 : ℝ) * ∑ k : Fin 4, g k := by
  have hdir : ∀ k : Fin 4, Integrable g (Measure.dirac k) := fun k ↦ integrable_dirac (by simp)
  rw [d2Prob, integral_smul_measure,
    integral_add_measure (((hdir 0).add_measure (hdir 1)).add_measure (hdir 2)) (hdir 3),
    integral_add_measure ((hdir 0).add_measure (hdir 1)) (hdir 2),
    integral_add_measure (hdir 0) (hdir 1),
    integral_dirac, integral_dirac, integral_dirac, integral_dirac, Fin.sum_univ_four]
  simp only [smul_eq_mul, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]

private lemma d2JumpMeasure_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (g : EuclideanSpace ℝ (Fin 2) → E) (hg : Continuous g) :
    ∫ z, g z ∂d2JumpMeasure = (1 / 4 : ℝ) • (g d2E0 + g (-d2E0) + g d2E1 + g (-d2E1)) := by
  have hdir : ∀ z₀, Integrable g (Measure.dirac z₀) := fun z₀ ↦ integrable_dirac (by simp)
  have hsm := hg.stronglyMeasurable
  have h14 : ((1 / 4 : ℝ≥0∞).toReal) = (1 / 4 : ℝ) := by norm_num
  rw [d2JumpMeasure, integral_smul_measure,
    integral_add_measure (((hdir _).add_measure (hdir _)).add_measure (hdir _)) (hdir _),
    integral_add_measure ((hdir _).add_measure (hdir _)) (hdir _),
    integral_add_measure (hdir _) (hdir _), integral_dirac' _ _ hsm,
    integral_dirac' _ _ hsm, integral_dirac' _ _ hsm, integral_dirac' _ _ hsm, h14]

private lemma d2E0_norm : ‖d2E0‖ = 1 :=
  (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)).1 0

private lemma d2E1_norm : ‖d2E1‖ = 1 :=
  (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)).1 1

private lemma d2JumpMeasure_mean : ∫ z, z ∂d2JumpMeasure = 0 := by
  rw [d2JumpMeasure_integral (fun z : EuclideanSpace ℝ (Fin 2) ↦ z) continuous_id]
  simp only [add_neg_cancel, zero_add, smul_zero]

private lemma d2JumpMeasure_var : ∫ z, ‖z‖ ^ 2 ∂d2JumpMeasure = 1 := by
  rw [d2JumpMeasure_integral (fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖z‖ ^ 2)
    (continuous_norm.pow 2)]
  simp only [norm_neg, d2E0_norm, d2E1_norm, smul_eq_mul]; norm_num

private lemma d2_inner_e0_mulVec (M : Matrix (Fin 2) (Fin 2) ℝ) :
    ⟪d2E0, WithLp.toLp 2 (M *ᵥ d2E0.ofLp)⟫_ℝ = M 0 0 := by
  rw [d2E0, EuclideanSpace.inner_single_left]; simp [Matrix.mulVec, dotProduct]

private lemma d2_inner_e1_mulVec (M : Matrix (Fin 2) (Fin 2) ℝ) :
    ⟪d2E1, WithLp.toLp 2 (M *ᵥ d2E1.ofLp)⟫_ℝ = M 1 1 := by
  rw [d2E1, EuclideanSpace.inner_single_left]; simp [Matrix.mulVec, dotProduct]

private lemma d2_inner_mulVec_eq_sum (M : Matrix (Fin 2) (Fin 2) ℝ)
    (x y : EuclideanSpace ℝ (Fin 2)) :
    ⟪x, WithLp.toLp 2 (M *ᵥ y.ofLp)⟫_ℝ =
      M 0 0 * x 0 * y 0 + M 0 1 * x 0 * y 1 + M 1 0 * x 1 * y 0 + M 1 1 * x 1 * y 1 := by
  simp only [PiLp.inner_apply, Matrix.mulVec, dotProduct, RCLike.inner_apply, conj_trivial,
    Fin.sum_univ_two]
  ring

private lemma d2_inner_mulVec_transpose (M : Matrix (Fin 2) (Fin 2) ℝ)
    (x y : EuclideanSpace ℝ (Fin 2)) :
    ⟪x, WithLp.toLp 2 (M *ᵥ y.ofLp)⟫_ℝ = ⟪y, WithLp.toLp 2 (Mᵀ *ᵥ x.ofLp)⟫_ℝ := by
  rw [d2_inner_mulVec_eq_sum, d2_inner_mulVec_eq_sum]; simp [Matrix.transpose_apply]; ring

private lemma d2Dir_sum_inner (y : EuclideanSpace ℝ (Fin 2)) : ∑ k : Fin 4, ⟪y, d2Dir k⟫_ℝ = 0 := by
  rw [Fin.sum_univ_four]; simp [d2Dir, inner_neg_right]

private lemma d2Dir_sum_quad (M : Matrix (Fin 2) (Fin 2) ℝ) :
    ∑ k : Fin 4, ⟪d2Dir k, WithLp.toLp 2 (M *ᵥ (d2Dir k).ofLp)⟫_ℝ = 2 * M.trace := by
  rw [Fin.sum_univ_four]; dsimp only [Matrix.trace, Matrix.diag]; rw [Fin.sum_univ_two]
  simp [d2Dir, d2E0, d2E1, EuclideanSpace.inner_single_left, Matrix.mulVec, dotProduct]; ring

private def d2MatLM (M : Matrix (Fin 2) (Fin 2) ℝ) :
    EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun z := WithLp.toLp 2 (M *ᵥ z.ofLp)
  map_add' x y := by ext i; simp [Matrix.mulVec_add]
  map_smul' r x := by ext i; simp [Matrix.mulVec_smul]

private def d2MatCLM (M : Matrix (Fin 2) (Fin 2) ℝ) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := (d2MatLM M).toContinuousLinearMap

private lemma d2MatCLM_apply (M : Matrix (Fin 2) (Fin 2) ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    d2MatCLM M z = WithLp.toLp 2 (M *ᵥ z.ofLp) := rfl

private def d2XHat (m v : ℝ → ℝ) (s : ℝ) (k : Fin 4) : EuclideanSpace ℝ (Fin 2) :=
  m s • d2E0 + Real.sqrt (2 * v s) • d2Dir k

private lemma d2XHat_sum_lin (m v : ℝ → ℝ) {s : ℝ} (u : EuclideanSpace ℝ (Fin 2)) :
    ∑ k : Fin 4, ⟪u, d2XHat m v s k⟫_ℝ = 4 * m s * ⟪u, d2E0⟫_ℝ := by
  simp only [d2XHat, inner_add_right, real_inner_smul_right, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Finset.mul_sum, d2Dir_sum_inner, mul_zero, add_zero]
  ring

private lemma d2XHat_sum_quad (m v : ℝ → ℝ) {s : ℝ} (hv : 0 ≤ v s)
    (M : Matrix (Fin 2) (Fin 2) ℝ) :
    ∑ k : Fin 4, ⟪d2XHat m v s k, WithLp.toLp 2 (M *ᵥ (d2XHat m v s k).ofLp)⟫_ℝ =
      4 * m s ^ 2 * M 0 0 + 4 * v s * M.trace := by
  have h2v : 0 ≤ 2 * v s := by positivity
  have hd_l : ∀ u : EuclideanSpace ℝ (Fin 2), ∑ k : Fin 4, ⟪d2Dir k, u⟫_ℝ = 0 := fun u ↦ by
    rw [Fin.sum_univ_four]; simp [d2Dir, inner_neg_left]
  have hd_r : ∑ k : Fin 4, ⟪d2E0, WithLp.toLp 2 (M *ᵥ (d2Dir k).ofLp)⟫_ℝ = 0 := by
    rw [Finset.sum_congr rfl fun k _ ↦ d2_inner_mulVec_transpose M d2E0 (d2Dir k)]
    exact hd_l _
  have hsplit : ∀ k : Fin 4,
      ⟪d2XHat m v s k, WithLp.toLp 2 (M *ᵥ (d2XHat m v s k).ofLp)⟫_ℝ =
        m s ^ 2 * M 0 0 +
        m s * Real.sqrt (2 * v s) * ⟪d2E0, WithLp.toLp 2 (M *ᵥ (d2Dir k).ofLp)⟫_ℝ +
        Real.sqrt (2 * v s) * m s * ⟪d2Dir k, WithLp.toLp 2 (M *ᵥ d2E0.ofLp)⟫_ℝ +
        (Real.sqrt (2 * v s)) ^ 2 *
          ⟪d2Dir k, WithLp.toLp 2 (M *ᵥ (d2Dir k).ofLp)⟫_ℝ := fun k ↦ by
    simp only [d2XHat,
      show (m s • d2E0 + Real.sqrt (2 * v s) • d2Dir k).ofLp =
        m s • d2E0.ofLp + Real.sqrt (2 * v s) • (d2Dir k).ofLp from rfl,
      Matrix.mulVec_add, Matrix.mulVec_smul,
      show WithLp.toLp 2 (m s • (M *ᵥ d2E0.ofLp) +
          Real.sqrt (2 * v s) • (M *ᵥ (d2Dir k).ofLp)) =
        m s • WithLp.toLp 2 (M *ᵥ d2E0.ofLp) +
          Real.sqrt (2 * v s) • WithLp.toLp 2 (M *ᵥ (d2Dir k).ofLp) from rfl,
      inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      d2_inner_e0_mulVec]
    ring
  simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum, hd_r, hd_l, d2Dir_sum_quad, Real.sq_sqrt h2v]
  ring

private lemma d2XHat_sum_norm_sq (m v : ℝ → ℝ) {s : ℝ} (hv : 0 ≤ v s) :
    ∑ k : Fin 4, ‖d2XHat m v s k‖ ^ 2 = 4 * m s ^ 2 + 8 * v s := by
  have heq : ∀ k : Fin 4, ‖d2XHat m v s k‖ ^ 2 =
      ⟪d2XHat m v s k, WithLp.toLp 2 ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ
        (d2XHat m v s k).ofLp)⟫_ℝ := fun k ↦ by
    rw [Matrix.one_mulVec]; exact (real_inner_self_eq_norm_sq _).symm
  simp_rw [heq, d2XHat_sum_quad m v hv 1]
  simp only [Matrix.one_apply_eq, Matrix.trace_one, Fintype.card_fin, Nat.cast_ofNat]
  ring

private def d2Quad (c₀ : ℝ → ℝ) (b : ℝ → EuclideanSpace ℝ (Fin 2))
    (A : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (p : ℝ × EuclideanSpace ℝ (Fin 2)) : ℝ :=
  c₀ p.1 + ⟪b p.1, p.2⟫_ℝ + (1 / 2 : ℝ) * ⟪p.2, WithLp.toLp 2 (A p.1 *ᵥ p.2.ofLp)⟫_ℝ

private lemma d2Quad_grad (c₀ : ℝ → ℝ) (b : ℝ → EuclideanSpace ℝ (Fin 2))
    (A : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (s : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    jumpCtrlSpaceGrad (d2Quad c₀ b A) s z =
      b s + (1 / 2 : ℝ) • WithLp.toLp 2 ((A s + (A s)ᵀ) *ᵥ z.ofLp) := by
  rw [jumpCtrlSpaceGrad_apply]
  have hlin : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) ↦
      (1 / 2 : ℝ) * ⟪q, d2MatCLM (A s) q⟫_ℝ)
      (innerSL ℝ ((1 / 2 : ℝ) • d2MatCLM (A s + (A s)ᵀ) z)) z := by
    have hinner := HasFDerivAt.inner ℝ (hasFDerivAt_id z) (d2MatCLM (A s)).hasFDerivAt
    refine (hinner.const_mul (1 / 2 : ℝ)).congr_fderiv ?_
    ext dq
    simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      fderivInnerCLM_apply, ContinuousLinearMap.id_apply, id_eq, smul_eq_mul,
      innerSL_apply_apply, d2MatCLM_apply]
    rw [real_inner_smul_left]
    simp only [PiLp.inner_apply, Matrix.mulVec, dotProduct, Matrix.add_apply,
      Matrix.transpose_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two]
    ring
  have htot : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ d2Quad c₀ b A (s, q))
      (innerSL ℝ (b s + (1 / 2 : ℝ) • WithLp.toLp 2 ((A s + (A s)ᵀ) *ᵥ z.ofLp))) z := by
    have hb : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ c₀ s + ⟪b s, q⟫_ℝ)
        (innerSL ℝ (b s)) z := (innerSL ℝ (b s)).hasFDerivAt.const_add (c₀ s)
    refine ((hb.add hlin).congr_of_eventuallyEq (.of_forall fun _ ↦ rfl)).congr_fderiv ?_
    ext dq; simp [d2MatCLM_apply]
  exact (hasGradientAt_iff_hasFDerivAt.2 htot).gradient

private lemma d2Quad_hessian (c₀ : ℝ → ℝ) (b : ℝ → EuclideanSpace ℝ (Fin 2))
    (A : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (s : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    jumpCtrlSpaceHessian (d2Quad c₀ b A) s z = (1 / 2 : ℝ) • (A s + (A s)ᵀ) := by
  rw [jumpCtrlSpaceHessian_apply]
  have hgrad : gradient (fun q ↦ d2Quad c₀ b A (s, q)) =
      fun q ↦ b s + (1 / 2 : ℝ) • d2MatCLM (A s + (A s)ᵀ) q := by
    ext q i; have hg := d2Quad_grad c₀ b A s q; rw [jumpCtrlSpaceGrad_apply] at hg; rw [hg]; rfl
  have hfgrad : fderiv ℝ (gradient fun q ↦ d2Quad c₀ b A (s, q)) z =
      (1 / 2 : ℝ) • d2MatCLM (A s + (A s)ᵀ) := by
    rw [hgrad]
    exact (((d2MatCLM (A s + (A s)ᵀ)).hasFDerivAt.const_smul (1 / 2 : ℝ)).const_add
      (b s)).fderiv
  ext i j
  rw [hessianMatrix_eq_inner_hessianOperator, ← TauCeti.fderiv_gradient, hfgrad]
  simp only [smul_apply, d2MatCLM_apply, Matrix.smul_apply, Matrix.add_apply,
    Matrix.transpose_apply, smul_eq_mul, EuclideanSpace.inner_single_right]
  simp; ring

private lemma d2Quad_jumpIntegral (c₀ : ℝ → ℝ) (b : ℝ → EuclideanSpace ℝ (Fin 2))
    (A : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (s : ℝ) (x a : EuclideanSpace ℝ (Fin 2)) :
    jumpCtrlJumpIntegral d2JumpMeasure (fun _ _ z _ ↦ z) (d2Quad c₀ b A) s x a =
      (1 / 4 : ℝ) * (A s).trace := by
  rw [jumpCtrlJumpIntegral_apply]
  have hcont : Continuous (fun z : EuclideanSpace ℝ (Fin 2) ↦
      jumpCtrlJumpDiff (fun _ _ z _ ↦ z) (d2Quad c₀ b A) s x z a) := by
    simp only [jumpCtrlJumpDiff_apply, d2Quad]
    have hq : Continuous (fun z : EuclideanSpace ℝ (Fin 2) ↦
        WithLp.toLp 2 (A s *ᵥ (x + z).ofLp)) :=
      (d2MatCLM (A s)).continuous.comp (continuous_const.add continuous_id)
    exact (continuous_const.add ((innerSL ℝ (b s)).continuous.comp
      (continuous_const.add continuous_id)) |>.add
      (continuous_const.mul ((continuous_const.add continuous_id).inner hq))).sub
      continuous_const
  rw [d2JumpMeasure_integral _ hcont]
  simp only [jumpCtrlJumpDiff_apply, d2Quad, smul_eq_mul]
  have hquad_pair : ∀ y : EuclideanSpace ℝ (Fin 2),
      ⟪x + y, WithLp.toLp 2 (A s *ᵥ (x + y).ofLp)⟫_ℝ +
        ⟪x + (-y), WithLp.toLp 2 (A s *ᵥ (x + (-y)).ofLp)⟫_ℝ =
      2 * ⟪x, WithLp.toLp 2 (A s *ᵥ x.ofLp)⟫_ℝ +
        2 * ⟪y, WithLp.toLp 2 (A s *ᵥ y.ofLp)⟫_ℝ := fun y ↦ by
    simp only [show (x + y).ofLp = x.ofLp + y.ofLp from rfl,
      show (x + -y).ofLp = x.ofLp - y.ofLp from rfl, Matrix.mulVec_add, Matrix.mulVec_sub,
      show WithLp.toLp 2 (A s *ᵥ x.ofLp + A s *ᵥ y.ofLp) =
        WithLp.toLp 2 (A s *ᵥ x.ofLp) + WithLp.toLp 2 (A s *ᵥ y.ofLp) from rfl,
      show WithLp.toLp 2 (A s *ᵥ x.ofLp - A s *ᵥ y.ofLp) =
        WithLp.toLp 2 (A s *ᵥ x.ofLp) - WithLp.toLp 2 (A s *ᵥ y.ofLp) from rfl,
      inner_add_left, inner_add_right, inner_sub_right, inner_neg_left]
    ring
  have hp0 := hquad_pair d2E0; have hp1 := hquad_pair d2E1
  rw [d2_inner_e0_mulVec] at hp0; rw [d2_inner_e1_mulVec] at hp1
  simp only [inner_add_right, inner_neg_right]
  dsimp only [Matrix.trace, Matrix.diag]; rw [Fin.sum_univ_two]; linarith

private lemma hasDerivAt_inner_const_right {f : ℝ → EuclideanSpace ℝ (Fin 2)}
    {f' : EuclideanSpace ℝ (Fin 2)} {s : ℝ} (u : EuclideanSpace ℝ (Fin 2))
    (hf : HasDerivAt f f' s) : HasDerivAt (fun τ ↦ ⟪f τ, u⟫_ℝ) ⟪f', u⟫_ℝ s := by
  have h := (innerSL ℝ u : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt s hf
  refine (h.congr_of_eventuallyEq (.of_forall fun _ ↦ real_inner_comm _ _)).congr_deriv ?_
  rw [innerSL_apply_apply, real_inner_comm]

private lemma d2Quad_timeDeriv {c₀ : ℝ → ℝ} {b : ℝ → EuclideanSpace ℝ (Fin 2)}
    {A : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {s : ℝ} (hc₀ : DifferentiableAt ℝ c₀ s)
    (hb : DifferentiableAt ℝ b s) (hA : ∀ i j : Fin 2, DifferentiableAt ℝ (fun τ ↦ A τ i j) s)
    (z : EuclideanSpace ℝ (Fin 2)) :
    jumpCtrlTimeDeriv (d2Quad c₀ b A) s z = deriv c₀ s + ⟪deriv b s, z⟫_ℝ +
      (1 / 2 : ℝ) * ⟪z, WithLp.toLp 2 ((Matrix.of fun i j ↦
        deriv (fun τ ↦ A τ i j) s) *ᵥ z.ofLp)⟫_ℝ := by
  rw [jumpCtrlTimeDeriv_apply]
  have hA_d : HasDerivAt (fun τ ↦ ⟪z, WithLp.toLp 2 (A τ *ᵥ z.ofLp)⟫_ℝ)
      ⟪z, WithLp.toLp 2 ((Matrix.of fun i j ↦ deriv (fun τ ↦ A τ i j) s) *ᵥ z.ofLp)⟫_ℝ s := by
    simp_rw [d2_inner_mulVec_eq_sum, Matrix.of_apply]
    exact (((((hA 0 0).hasDerivAt.mul_const (z 0)).mul_const (z 0)).add
      (((hA 0 1).hasDerivAt.mul_const (z 0)).mul_const (z 1))).add
      (((hA 1 0).hasDerivAt.mul_const (z 1)).mul_const (z 0))).add
      (((hA 1 1).hasDerivAt.mul_const (z 1)).mul_const (z 1))
  exact ((hc₀.hasDerivAt.add (hasDerivAt_inner_const_right z hb.hasDerivAt)).add
    (hA_d.const_mul (1 / 2 : ℝ))).deriv

private def d2Gen (Λ₁ Λ₂ : ℝ) (w : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ) (s : ℝ)
    (x a : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  jumpCtrlGenerator d2JumpMeasure (fun _ _ a ↦ a)
    (fun _ _ _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ))
    (fun _ _ a ↦ jumpLqrIntensity Λ₁ Λ₂ a) (fun _ _ z _ ↦ z) w s x a

private lemma d2Gen_apply (Λ₁ Λ₂ : ℝ) (w : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ) (s : ℝ)
    (x a : EuclideanSpace ℝ (Fin 2)) :
    d2Gen Λ₁ Λ₂ w s x a = jumpCtrlGenerator d2JumpMeasure (fun _ _ a ↦ a)
      (fun _ _ _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ))
      (fun _ _ a ↦ jumpLqrIntensity Λ₁ Λ₂ a) (fun _ _ z _ ↦ z) w s x a := rfl

private lemma d2Gen_d2Quad (Λ₁ Λ₂ : ℝ) (k : ℝ → ℝ) {c₀ : ℝ → ℝ}
    {b : ℝ → EuclideanSpace ℝ (Fin 2)} {A : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {s : ℝ}
    (hc₀ : DifferentiableAt ℝ c₀ s) (hb : DifferentiableAt ℝ b s)
    (hA : ∀ i j : Fin 2, DifferentiableAt ℝ (fun τ ↦ A τ i j) s)
    (x : EuclideanSpace ℝ (Fin 2)) :
    d2Gen Λ₁ Λ₂ (d2Quad c₀ b A) s x ((-k s) • x) =
      deriv c₀ s + ⟪deriv b s, x⟫_ℝ +
        (1 / 2 : ℝ) * ⟪x, WithLp.toLp 2 ((Matrix.of fun i j ↦
          deriv (fun τ ↦ A τ i j) s) *ᵥ x.ofLp)⟫_ℝ -
        k s * ⟪x, b s⟫_ℝ -
        k s * ⟪x, WithLp.toLp 2 (A s *ᵥ x.ofLp)⟫_ℝ +
        ((1 / 2 : ℝ) + (1 / 4 : ℝ) * Λ₁) * (A s).trace +
        (1 / 4 : ℝ) * Λ₂ * k s ^ 2 * ‖x‖ ^ 2 * (A s).trace := by
  rw [d2Gen_apply, jumpCtrlGenerator_apply, jumpCtrlDiffusionOp_apply,
    d2Quad_timeDeriv hc₀ hb hA, d2Quad_grad, d2Quad_hessian, d2Quad_jumpIntegral,
    jumpLqrIntensity_apply]
  rw [Matrix.transpose_one, Matrix.one_mul, Matrix.one_mul,
    Matrix.trace_smul, Matrix.trace_add, Matrix.trace_transpose, smul_eq_mul]
  have hsym : ⟪x, WithLp.toLp 2 ((A s + (A s)ᵀ) *ᵥ x.ofLp)⟫_ℝ =
      2 * ⟪x, WithLp.toLp 2 (A s *ᵥ x.ofLp)⟫_ℝ := by
    rw [d2_inner_mulVec_eq_sum, d2_inner_mulVec_eq_sum]
    simp [Matrix.add_apply, Matrix.transpose_apply]; ring
  have hnorm : ‖(-k s) • x‖ ^ 2 = k s ^ 2 * ‖x‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring
  rw [inner_add_right, real_inner_smul_left, real_inner_smul_left, real_inner_smul_right,
    hsym, hnorm]
  ring

private lemma d2Quad_generator_expectation (Λ₁ Λ₂ : ℝ) (k m v : ℝ → ℝ) {c₀ : ℝ → ℝ}
    {b : ℝ → EuclideanSpace ℝ (Fin 2)} {A : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {s : ℝ}
    (hv : 0 ≤ v s) (hc₀ : DifferentiableAt ℝ c₀ s) (hb : DifferentiableAt ℝ b s)
    (hA : ∀ i j : Fin 2, DifferentiableAt ℝ (fun τ ↦ A τ i j) s) :
    (1 / 4 : ℝ) * ∑ j : Fin 4,
        d2Gen Λ₁ Λ₂ (d2Quad c₀ b A) s (d2XHat m v s j) ((-k s) • d2XHat m v s j) =
      deriv c₀ s + (-k s * m s * ⟪b s, d2E0⟫_ℝ + m s * ⟪deriv b s, d2E0⟫_ℝ) +
        (m s * (-k s * m s) * A s 0 0 +
          (1 / 2 : ℝ) * m s ^ 2 * deriv (fun τ ↦ A τ 0 0) s) +
        ((1 / 2 : ℝ) * ((-2 * k s + Λ₂ * k s ^ 2) * v s + 1 + (1 / 2 : ℝ) * Λ₁ +
          (1 / 2 : ℝ) * Λ₂ * k s ^ 2 * m s ^ 2) * (A s).trace +
          (1 / 2 : ℝ) * v s *
            (Matrix.of fun i j ↦ deriv (fun τ ↦ A τ i j) s).trace) := by
  have hsum_l : ∀ u : EuclideanSpace ℝ (Fin 2),
      ∑ j : Fin 4, ⟪d2XHat m v s j, u⟫_ℝ = 4 * m s * ⟪u, d2E0⟫_ℝ := fun u ↦ by
    rw [Finset.sum_congr rfl fun j _ ↦ real_inner_comm u (d2XHat m v s j)]
    exact d2XHat_sum_lin m v u
  simp_rw [d2Gen_d2Quad Λ₁ Λ₂ k hc₀ hb hA, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Finset.sum_mul, ← Finset.mul_sum, d2XHat_sum_lin, hsum_l]
  rw [d2XHat_sum_quad m v hv _, d2XHat_sum_quad m v hv (A s), d2XHat_sum_norm_sq m v hv]
  simp only [Matrix.of_apply]; ring

private lemma contDiffAt_deriv_real {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {s : ℝ} (hf : ContDiffAt ℝ 1 f s) : ContinuousAt (deriv f) s := by
  have hev : deriv f = fun τ ↦ fderiv ℝ f τ (1 : ℝ) := by
    ext τ; rw [fderiv_apply_one_eq_deriv]
  rw [hev]
  exact (ContinuousLinearMap.apply ℝ E (1 : ℝ)).continuous.continuousAt.comp
    (hf.continuousAt_fderiv one_ne_zero)

private lemma d2_contDiffAt_one_of_hasDerivAt {g g' : ℝ → ℝ} {u : Set ℝ} (hu_open : IsOpen u)
    {s : ℝ} (hs : s ∈ u) (hderiv : ∀ τ ∈ u, HasDerivAt g (g' τ) τ)
    (hcont : ContinuousOn g' u) : ContDiffAt ℝ 1 g s := by
  rw [contDiffAt_one_iff]
  refine ⟨fun τ ↦ g' τ • ContinuousLinearMap.id ℝ ℝ, u, hu_open.mem_nhds hs,
    hcont.smul continuousOn_const, fun τ hτ ↦ ?_⟩
  refine (hderiv τ hτ).hasFDerivAt.congr_fderiv ?_
  ext; simp [smul_eq_mul]

private lemma d2_solvesDynkin (Λ₁ Λ₂ : ℝ) (k m v : ℝ → ℝ)
    (hm0 : m 0 = 1) (hv0 : v 0 = 0) (hv_nonneg : ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 ≤ v s)
    (hk_cont : ContinuousOn k (Set.Icc 0 1)) (hm_cont : ContinuousOn m (Set.Icc 0 1))
    (hv_cont : ContinuousOn v (Set.Icc 0 1))
    (hm_deriv : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt m (-k s * m s) s)
    (hv_deriv : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt v ((-2 * k s + Λ₂ * k s ^ 2) * v s + 1 + (1 / 2 : ℝ) * Λ₁ +
        (1 / 2 : ℝ) * Λ₂ * k s ^ 2 * m s ^ 2) s) :
    let 𝒟 : Set (ℝ × EuclideanSpace ℝ (Fin 2) → ℝ) :=
      {w | ∃ (c₀ : ℝ → ℝ) (b : ℝ → EuclideanSpace ℝ (Fin 2))
          (A : ℝ → Matrix (Fin 2) (Fin 2) ℝ),
        (∀ s ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ 1 c₀ s ∧ ContDiffAt ℝ 1 b s ∧
          ∀ i j : Fin 2, ContDiffAt ℝ 1 (fun τ ↦ A τ i j) s) ∧
        ∀ s ≤ (1 : ℝ), ∀ z, w (s, z) = d2Quad c₀ b A (s, z)}
    SolvesJumpDiffusionDynkin d2Prob d2JumpMeasure 1 Set.univ Set.univ 𝒟
      (fun _ _ a ↦ a) (fun _ _ _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ))
      (fun _ _ a ↦ jumpLqrIntensity Λ₁ Λ₂ a) (fun _ _ z _ ↦ z)
      (d2XHat m v) (fun s j ↦ (-k s) • d2XHat m v s j) 0 d2E0 := by
  intro 𝒟
  have hx0 : d2XHat m v 0 = fun _ ↦ d2E0 := by ext j i; simp [d2XHat, hm0, hv0]
  refine (solvesJumpDiffusionDynkin_iff ..).2 ⟨.of_forall fun j ↦ by rw [hx0],
    .of_forall fun _ _ _ ↦ ⟨trivial, trivial⟩, .of_forall fun _ ↦ trivial, ?_⟩
  rintro w ⟨c₀, b, A, hreg, hw⟩
  simp_rw [← d2Gen_apply]
  let A' : ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
    fun s ↦ Matrix.of fun i j ↦ deriv (fun τ ↦ A τ i j) s
  have hb_cont : ContinuousOn b (Set.Icc 0 1) := fun s hs ↦
    (hreg s hs).2.1.continuousAt.continuousWithinAt
  have hA_cont : ∀ i j : Fin 2, ContinuousOn (fun τ ↦ A τ i j) (Set.Icc 0 1) := fun i j s hs ↦
    ((hreg s hs).2.2 i j).continuousAt.continuousWithinAt
  have hdc₀_cont : ContinuousOn (deriv c₀) (Set.Icc 0 1) := fun s hs ↦
    (contDiffAt_deriv_real (hreg s hs).1).continuousWithinAt
  have hdb_cont : ContinuousOn (deriv b) (Set.Icc 0 1) := fun s hs ↦
    (contDiffAt_deriv_real (hreg s hs).2.1).continuousWithinAt
  have hdA_cont : ∀ i j : Fin 2,
      ContinuousOn (fun τ ↦ deriv (fun t ↦ A t i j) τ) (Set.Icc 0 1) := fun i j s hs ↦
    (contDiffAt_deriv_real ((hreg s hs).2.2 i j)).continuousWithinAt
  have hc₀_diff : ∀ s ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ c₀ s := fun s hs ↦
    (hreg s hs).1.differentiableAt one_ne_zero
  have hb_diff : ∀ s ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ b s := fun s hs ↦
    (hreg s hs).2.1.differentiableAt one_ne_zero
  have hA_diff : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ i j : Fin 2,
      DifferentiableAt ℝ (fun τ ↦ A τ i j) s := fun s hs i j ↦
    ((hreg s hs).2.2 i j).differentiableAt one_ne_zero
  have hgen_eq : ∀ s < (1 : ℝ), ∀ z a,
      d2Gen Λ₁ Λ₂ w s z a = d2Gen Λ₁ Λ₂ (d2Quad c₀ b A) s z a := fun s hs z a ↦ by
    have hq : (fun q ↦ w (s, q)) = fun q ↦ d2Quad c₀ b A (s, q) := funext fun q ↦ hw s hs.le q
    have hdt : jumpCtrlTimeDeriv w s z = jumpCtrlTimeDeriv (d2Quad c₀ b A) s z := by
      rw [jumpCtrlTimeDeriv_apply, jumpCtrlTimeDeriv_apply]
      have hev : (fun τ ↦ w (τ, z)) =ᶠ[𝓝 s] fun τ ↦ d2Quad c₀ b A (τ, z) :=
        Filter.eventually_of_mem (Iio_mem_nhds hs) fun τ hτ ↦ hw τ hτ.le z
      exact hev.deriv_eq
    have hjmp : jumpCtrlJumpIntegral d2JumpMeasure (fun _ _ z _ ↦ z) w s z a =
        jumpCtrlJumpIntegral d2JumpMeasure (fun _ _ z _ ↦ z) (d2Quad c₀ b A) s z a := by
      rw [jumpCtrlJumpIntegral_apply, jumpCtrlJumpIntegral_apply]
      exact integral_congr_ae (.of_forall fun ζ ↦ by simp only [jumpCtrlJumpDiff_apply, hw s hs.le])
    simp only [d2Gen_apply, jumpCtrlGenerator_apply, jumpCtrlDiffusionOp_apply,
      jumpCtrlSpaceGrad_apply, jumpCtrlSpaceHessian_apply, hq, hdt, hjmp]
  have hgen_ae : ∀ j : Fin 4,
      (fun s ↦ d2Gen Λ₁ Λ₂ w s (d2XHat m v s j) ((-k s) • d2XHat m v s j)) =ᶠ[
        ae (volume.restrict (Set.uIoc 0 1))]
      fun s ↦ d2Gen Λ₁ Λ₂ (d2Quad c₀ b A) s (d2XHat m v s j) ((-k s) • d2XHat m v s j) :=
    fun j ↦ by
      refine (ae_restrict_iff' measurableSet_uIoc).2 ?_
      filter_upwards [(by rw [ae_iff]; simp : ∀ᵐ s : ℝ ∂volume, s ≠ 1)] with s hs1 hs
      rw [Set.uIoc_of_le zero_le_one] at hs
      exact hgen_eq s (lt_of_le_of_ne hs.2 hs1) _ _
  have hX_cont : ∀ j : Fin 4, ContinuousOn (fun s ↦ d2XHat m v s j) (Set.Icc 0 1) := fun j ↦
    (hm_cont.smul continuousOn_const).add
      (((continuousOn_const.mul hv_cont).sqrt).smul continuousOn_const)
  have hg_cont : ∀ j : Fin 4, ContinuousOn (fun s ↦
      d2Gen Λ₁ Λ₂ (d2Quad c₀ b A) s (d2XHat m v s j) ((-k s) • d2XHat m v s j))
      (Set.Icc 0 1) := fun j ↦ by
    have hcoord : ∀ i : Fin 2, ContinuousOn (fun s ↦ d2XHat m v s j i) (Set.Icc 0 1) := fun i ↦
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) i).continuous.comp_continuousOn (hX_cont j)
    have hquad_c : ∀ (M : ℝ → Matrix (Fin 2) (Fin 2) ℝ),
        (∀ i l : Fin 2, ContinuousOn (fun s ↦ M s i l) (Set.Icc 0 1)) →
        ContinuousOn (fun s ↦ ⟪d2XHat m v s j, WithLp.toLp 2 (M s *ᵥ (d2XHat m v s j).ofLp)⟫_ℝ)
          (Set.Icc 0 1) := fun M hM ↦ by
      simp_rw [d2_inner_mulVec_eq_sum]
      let t00 := ((hM 0 0).fun_mul (hcoord 0)).fun_mul (hcoord 0)
      let t01 := ((hM 0 1).fun_mul (hcoord 0)).fun_mul (hcoord 1)
      let t10 := ((hM 1 0).fun_mul (hcoord 1)).fun_mul (hcoord 0)
      let t11 := ((hM 1 1).fun_mul (hcoord 1)).fun_mul (hcoord 1)
      exact ((t00.fun_add t01).fun_add t10).fun_add t11
    have htr : ContinuousOn (fun s ↦ (A s).trace) (Set.Icc 0 1) := by
      simp_rw [Matrix.trace, Matrix.diag, Fin.sum_univ_two]
      exact (hA_cont 0 0).fun_add (hA_cont 1 1)
    have hjmp_c : ContinuousOn (fun s ↦
        ((1 / 2 : ℝ) + (1 / 4 : ℝ) * Λ₁) * (A s).trace +
        (1 / 4 : ℝ) * Λ₂ * k s ^ 2 * ‖d2XHat m v s j‖ ^ 2 * (A s).trace) (Set.Icc 0 1) :=
      (continuousOn_const.mul htr).fun_add
        ((((continuousOn_const.mul (hk_cont.pow 2)).fun_mul ((hX_cont j).norm.pow 2))).fun_mul htr)
    have hsum_c : ContinuousOn (fun s ↦ deriv c₀ s + ⟪deriv b s, d2XHat m v s j⟫_ℝ +
        (1 / 2 : ℝ) * ⟪d2XHat m v s j, WithLp.toLp 2 (A' s *ᵥ (d2XHat m v s j).ofLp)⟫_ℝ -
        k s * ⟪d2XHat m v s j, b s⟫_ℝ -
        k s * ⟪d2XHat m v s j, WithLp.toLp 2 (A s *ᵥ (d2XHat m v s j).ofLp)⟫_ℝ +
        (((1 / 2 : ℝ) + (1 / 4 : ℝ) * Λ₁) * (A s).trace +
          (1 / 4 : ℝ) * Λ₂ * k s ^ 2 * ‖d2XHat m v s j‖ ^ 2 * (A s).trace)) (Set.Icc 0 1) :=
      ((((hdc₀_cont.fun_add (hdb_cont.inner (hX_cont j))).fun_add
        (continuousOn_const.fun_mul (hquad_c A' hdA_cont))).fun_sub
        (hk_cont.fun_mul ((hX_cont j).inner hb_cont))).fun_sub
        (hk_cont.fun_mul (hquad_c A hA_cont))).fun_add hjmp_c
    exact hsum_c.congr fun s hs ↦ by
      rw [d2Gen_d2Quad Λ₁ Λ₂ k (hc₀_diff s hs) (hb_diff s hs) (hA_diff s hs)]
      ring
  have hg_int : ∀ j : Fin 4, IntervalIntegrable
      (fun s ↦ d2Gen Λ₁ Λ₂ w s (d2XHat m v s j) ((-k s) • d2XHat m v s j)) volume 0 1 :=
    fun j ↦ ((hg_cont j).intervalIntegrable_of_Icc zero_le_one).congr_ae (hgen_ae j).symm
  refine ⟨.of_forall hg_int, d2Prob_integrable _, d2Prob_integrable _, ?_⟩
  let φ : ℝ → ℝ := fun s ↦ c₀ s + m s * ⟪b s, d2E0⟫_ℝ +
    (1 / 2 : ℝ) * m s ^ 2 * A s 0 0 + (1 / 2 : ℝ) * v s * (A s).trace
  let φ' : ℝ → ℝ := fun s ↦ deriv c₀ s +
    (-k s * m s * ⟪b s, d2E0⟫_ℝ + m s * ⟪deriv b s, d2E0⟫_ℝ) +
    (m s * (-k s * m s) * A s 0 0 +
      (1 / 2 : ℝ) * m s ^ 2 * deriv (fun τ ↦ A τ 0 0) s) +
    ((1 / 2 : ℝ) * ((-2 * k s + Λ₂ * k s ^ 2) * v s + 1 + (1 / 2 : ℝ) * Λ₁ +
      (1 / 2 : ℝ) * Λ₂ * k s ^ 2 * m s ^ 2) * (A s).trace +
      (1 / 2 : ℝ) * v s * (A' s).trace)
  have hφ_deriv : ∀ s ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt φ (φ' s) s := fun s hs ↦ by
    rw [Set.uIcc_of_le zero_le_one] at hs
    have htr_d : HasDerivAt (fun τ ↦ (A τ).trace) (A' s).trace s := by
      have h1 : (fun τ ↦ (A τ).trace) = fun τ ↦ A τ 0 0 + A τ 1 1 := by
        ext τ; dsimp only [Matrix.trace, Matrix.diag]; rw [Fin.sum_univ_two]
      have h2 : (A' s).trace = deriv (fun τ ↦ A τ 0 0) s + deriv (fun τ ↦ A τ 1 1) s := by
        dsimp only [Matrix.trace, Matrix.diag]; rw [Fin.sum_univ_two]; rfl
      rw [h1, h2]; exact (hA_diff s hs 0 0).hasDerivAt.add (hA_diff s hs 1 1).hasDerivAt
    have hm_sq : HasDerivAt (fun τ ↦ m τ ^ 2) (2 * m s * (-k s * m s)) s := by
      simpa using (hm_deriv s hs).fun_pow 2
    exact (((hc₀_diff s hs).hasDerivAt.add
      ((hm_deriv s hs).mul (hasDerivAt_inner_const_right d2E0
        (hb_diff s hs).hasDerivAt))).add
      (((hm_sq.const_mul (1 / 2 : ℝ)).mul (hA_diff s hs 0 0).hasDerivAt).congr_deriv
        (by ring))).add
      ((((hv_deriv s hs).const_mul (1 / 2 : ℝ)).mul htr_d).congr_deriv (by ring))
  have hφ_int : IntervalIntegrable φ' volume 0 1 := by
    have hsum_c : ContinuousOn (fun s ↦ ∑ j : Fin 4,
        d2Gen Λ₁ Λ₂ (d2Quad c₀ b A) s (d2XHat m v s j) ((-k s) • d2XHat m v s j))
        (Set.Icc 0 1) := by
      simp_rw [Fin.sum_univ_four]
      exact (((hg_cont 0).add (hg_cont 1)).add (hg_cont 2)).add (hg_cont 3)
    exact ((continuousOn_const.mul hsum_c).congr fun s hs ↦
      (d2Quad_generator_expectation Λ₁ Λ₂ k m v (hv_nonneg s hs) (hc₀_diff s hs) (hb_diff s hs)
        (hA_diff s hs)).symm).intervalIntegrable_of_Icc zero_le_one
  have hL : (∫ j, w (1, d2XHat m v 1 j) ∂d2Prob) = φ 1 := by
    rw [d2Prob_integral]
    simp_rw [fun j ↦ hw 1 le_rfl (d2XHat m v 1 j), d2Quad, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum,
      d2XHat_sum_lin, d2XHat_sum_quad m v (hv_nonneg 1 ⟨zero_le_one, le_rfl⟩)]
    dsimp only [φ]; ring
  have h0 : w (0, d2E0) = φ 0 := by
    rw [hw 0 zero_le_one d2E0]; dsimp only [d2Quad, φ]
    rw [hm0, hv0, d2_inner_e0_mulVec]
    ring
  have hR : (∫ j, (∫ s in (0 : ℝ)..1,
      d2Gen Λ₁ Λ₂ w s (d2XHat m v s j) ((-k s) • d2XHat m v s j)) ∂d2Prob) =
      ∫ s in (0 : ℝ)..1, φ' s := by
    have hi : ∀ j : Fin 4, IntervalIntegrable (fun s ↦
        d2Gen Λ₁ Λ₂ (d2Quad c₀ b A) s (d2XHat m v s j) ((-k s) • d2XHat m v s j)) volume 0 1 :=
      fun j ↦ (hg_cont j).intervalIntegrable_of_Icc zero_le_one
    rw [d2Prob_integral]
    simp_rw [fun j ↦ intervalIntegral.integral_congr_ae
      ((ae_restrict_iff' measurableSet_uIoc).1 (hgen_ae j)), Fin.sum_univ_four]
    rw [← intervalIntegral.integral_add (hi 0) (hi 1),
      ← intervalIntegral.integral_add ((hi 0).add (hi 1)) (hi 2),
      ← intervalIntegral.integral_add (((hi 0).add (hi 1)).add (hi 2)) (hi 3),
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at hs
    rw [← Fin.sum_univ_four (fun j ↦ d2Gen Λ₁ Λ₂ (d2Quad c₀ b A) s (d2XHat m v s j)
      ((-k s) • d2XHat m v s j))]
    exact d2Quad_generator_expectation Λ₁ Λ₂ k m v (hv_nonneg s hs) (hc₀_diff s hs)
      (hb_diff s hs) (hA_diff s hs)
  rw [hL, h0, hR, intervalIntegral.integral_eq_sub_of_hasDerivAt hφ_deriv hφ_int]; ring

/-! ### Constant-intensity (`Λ₁ = 2`, `Λ₂ = 0`) `d = 2` witness -/

private def d2M (s : ℝ) : ℝ := (5 - s) / 5
private def d2V (s : ℝ) : ℝ := 2 * s * (5 - s) / 5
private def d2H (s : ℝ) : ℝ := jumpLqrClosedFormH 1 (1 / 4) 1 s
private def d2F (s : ℝ) : ℝ := jumpLqrClosedFormF 1 (1 / 4) 2 1 2 1 s

private lemma d2H_eq (s : ℝ) : d2H s = 2 / (5 - s) := by
  rw [d2H, jumpLqrClosedFormH_apply,
    show (2 * 1 * (1 / 4 : ℝ)) = 2 / 4 by norm_num,
    show (1 + (1 / 4 : ℝ) * (1 - s)) = (5 - s) / 4 by ring,
    div_div_div_cancel_right₀ (by norm_num : (4 : ℝ) ≠ 0)]

private lemma d2F_eq (s : ℝ) : d2F s = 4 * Real.log ((5 - s) / 4) := by
  rw [d2F, jumpLqrClosedFormF_apply,
    show (2 + 2 * 1 : ℝ) * 1 = 4 by norm_num,
    show (1 / 4 : ℝ) / 1 * (1 - s) + 1 = (5 - s) / 4 by ring]

private lemma d2H_contDiffAt {s : ℝ} (hs : s ≤ 1) : ContDiffAt ℝ 1 d2H s := by
  rw [show d2H = fun τ ↦ 2 / (5 - τ) from funext d2H_eq]
  exact contDiffAt_const.div (contDiffAt_const.sub contDiffAt_id) (by linarith)

private lemma d2F_contDiffAt {s : ℝ} (hs : s ≤ 1) : ContDiffAt ℝ 1 d2F s := by
  rw [show d2F = fun τ ↦ 4 * Real.log ((5 - τ) / 4) from funext d2F_eq]
  exact contDiffAt_const.mul
    (((contDiffAt_const.sub contDiffAt_id).div_const 4).log (by simp only [id_eq]; linarith))

private lemma hasDerivAt_d2M {s : ℝ} (hs : s ≤ 1) : HasDerivAt d2M (-(d2H s / 2) * d2M s) s := by
  have h1 : HasDerivAt d2M (-1 / 5 : ℝ) s :=
    (((hasDerivAt_id s).const_sub 5).div_const 5).congr_deriv (by norm_num)
  refine h1.congr_deriv ?_
  rw [d2H_eq, d2M]; field_simp [(by linarith : 5 - s ≠ 0)]

private lemma hasDerivAt_d2V {s : ℝ} (hs : s ≤ 1) : HasDerivAt d2V (-d2H s * d2V s + 2) s := by
  have h1 : HasDerivAt d2V (2 * (5 - 2 * s) / 5) s := by
    refine ((((hasDerivAt_id s).const_mul 2).mul
      ((hasDerivAt_id s).const_sub 5)).div_const 5).congr_deriv ?_
    dsimp only [id_eq]; ring
  refine h1.congr_deriv ?_
  rw [d2H_eq, d2V]; field_simp [(by linarith : 5 - s ≠ 0)]; ring

private lemma d2H_eq_nonlinear {s : ℝ} (hs : s ≤ 1) :
    d2H s = jumpLqrNonlinearH 1 (1 / 4) 0 1 1 s := by
  refine jumpLqrNonlinearH_unique (a := min s 0) (h₁ := d2H) (by norm_num) (by norm_num) le_rfl
    zero_le_one (fun τ hτ ↦ (d2H_contDiffAt hτ.2).continuousAt.continuousWithinAt)
    (fun τ hτ ↦ (hasDerivAt_jumpLqrClosedFormH (by linarith [hτ.2])).differentiableAt)
    (fun τ hτ ↦ ?_) ?_ ⟨min_le_left s 0, hs⟩
  · change deriv (jumpLqrClosedFormH 1 (1 / 4) 1) τ = _
    rw [deriv_jumpLqrClosedFormH (by linarith [hτ.2]), mul_zero, add_zero]; rfl
  · change jumpLqrClosedFormH 1 (1 / 4) 1 1 = 2 * (1 / 4)
    rw [jumpLqrClosedFormH_terminal one_ne_zero]

private lemma d2F_eq_nonlinear {s : ℝ} (hs : s ≤ 1) :
    d2F s = jumpLqrNonlinearF 1 (1 / 4) 2 0 1 2 1 s := by
  rw [d2F, ← jumpLqrIntegralF_closedFormH_eq (by norm_num) (by norm_num) hs,
    jumpLqrIntegralF_apply, jumpLqrNonlinearF_apply]
  congr 1
  exact intervalIntegral.integral_congr fun τ hτ ↦ d2H_eq_nonlinear (Set.uIcc_of_le hs ▸ hτ).2

/-- Unconditional (`0`-binder) non-degenerate `d = 2` Jump-LQR joint-hypothesis witness:
with `B = I₂ ≠ 0`, nontrivial zero-mean 4-point jump measure `μZ` (`∫ z ∂μZ = 0`,
`∫ ‖z‖² ∂μZ = 1 = ζ`), `T = 1`, `c₁ = 1`, `c₂ = 1 / 4`, `Λ₁ = 2`, `Λ₂ = 0`, `x = e₀ ≠ 0`, and
4-atom direction probability space `Fin 4`, `XHat s k = m(s) e₀ + √(2 v(s)) dir k` satisfies
`SolvesJumpDiffusionDynkin` and `IsAdmissibleJumpControl` on `𝒟 ∩ {w | IsInJumpCtrlSpace ...}`
and simultaneously instantiates both `jumpLqr_closedForm_cost_verification` and
`jumpLqr_nonlinear_cost_verification`. -/
theorem jumpLqr_d2_verification_witness :
    let e₀ := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
    let e₁ := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
    let Sigma : Matrix (Fin 2) (Fin 2) ℝ := 1
    let μZ : Measure (EuclideanSpace ℝ (Fin 2)) :=
      (1 / 4 : ℝ≥0∞) • (Measure.dirac e₀ + Measure.dirac (-e₀) +
        Measure.dirac e₁ + Measure.dirac (-e₁))
    let P : Measure (Fin 4) :=
      (1 / 4 : ℝ≥0∞) • (Measure.dirac 0 + Measure.dirac 1 +
        Measure.dirac 2 + Measure.dirac 3)
    let dir : Fin 4 → EuclideanSpace ℝ (Fin 2) := ![e₀, -e₀, e₁, -e₁]
    let m : ℝ → ℝ := fun s ↦ (5 - s) / 5
    let v : ℝ → ℝ := fun s ↦ 2 * s * (5 - s) / 5
    let XHat : ℝ → Fin 4 → EuclideanSpace ℝ (Fin 2) :=
      fun s k ↦ m s • e₀ + Real.sqrt (2 * v s) • dir k
    let h_cf := jumpLqrClosedFormH 1 (1 / 4) 1
    let f_cf := jumpLqrClosedFormF 1 (1 / 4) 2 1 2 1
    let h_nl := jumpLqrNonlinearH 1 (1 / 4) 0 1 1
    let f_nl := jumpLqrNonlinearF 1 (1 / 4) 2 0 1 2 1
    let 𝒟 : Set (ℝ × EuclideanSpace ℝ (Fin 2) → ℝ) :=
      {w | ∃ (c₀ : ℝ → ℝ) (b : ℝ → EuclideanSpace ℝ (Fin 2))
          (A : ℝ → Matrix (Fin 2) (Fin 2) ℝ),
        (∀ s ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ 1 c₀ s ∧ ContDiffAt ℝ 1 b s ∧
          ∀ i j : Fin 2, ContDiffAt ℝ 1 (fun τ ↦ A τ i j) s) ∧
        ∀ s ≤ (1 : ℝ), ∀ z,
          w (s, z) = c₀ s + ⟪b s, z⟫_ℝ +
            (1 / 2 : ℝ) * ⟪z, WithLp.toLp 2 (A s *ᵥ z.ofLp)⟫_ℝ}
    let 𝒟ₛ := 𝒟 ∩ {w | IsInJumpCtrlSpace μZ 1 Set.univ
      (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) (fun _ _ z _ ↦ z) w}
    Sigma ≠ 0 ∧ e₀ ≠ 0 ∧ IsProbabilityMeasure P ∧
    Integrable (fun z : EuclideanSpace ℝ (Fin 2) ↦ z) μZ ∧
    Integrable (fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖z‖ ^ 2) μZ ∧
    (∫ z, z ∂μZ = 0) ∧ (∫ z, ‖z‖ ^ 2 ∂μZ = 1) ∧
    (∀ s ≤ (1 : ℝ), h_nl s = h_cf s) ∧ (∀ s ≤ (1 : ℝ), f_nl s = f_cf s) ∧
    jumpLqrNegValueAnsatz h_cf f_cf ∈ 𝒟 ∧ jumpLqrNegValueAnsatz h_nl f_nl ∈ 𝒟 ∧
    SolvesJumpDiffusionDynkin P μZ 1 Set.univ Set.univ 𝒟ₛ (fun _ _ a ↦ a) (fun _ _ _ ↦ Sigma)
      (fun _ _ a ↦ jumpLqrIntensity 2 0 a) (fun _ _ z _ ↦ z) XHat
      (fun s k ↦ jumpLqrOptimalControl 1 0 1 h_cf s (XHat s k)) 0 e₀ ∧
    IsAdmissibleJumpControl P μZ 1 Set.univ Set.univ 𝒟ₛ (fun _ _ a ↦ -1 * ‖a‖ ^ 2)
      (fun y ↦ -jumpLqrTerminalCost (1 / 4) y) (fun _ _ a ↦ a) (fun _ _ _ ↦ Sigma)
      (fun _ _ a ↦ jumpLqrIntensity 2 0 a) (fun _ _ z _ ↦ z) XHat
      (fun s k ↦ jumpLqrOptimalControl 1 0 1 h_cf s (XHat s k)) 0 e₀ ∧
    ((∫ k, ((∫ s in (0 : ℝ)..1, 1 * ‖jumpLqrOptimalControl 1 0 1 h_cf s (XHat s k)‖ ^ 2) +
        jumpLqrTerminalCost (1 / 4) (XHat 1 k)) ∂P) = jumpLqrValueAnsatz h_cf f_cf 0 e₀ ∧
     (∀ (X : ℝ → Fin 4 → EuclideanSpace ℝ (Fin 2))
        (α : ℝ → Fin 4 → EuclideanSpace ℝ (Fin 2)),
       IsAdmissibleJumpControl P μZ 1 Set.univ Set.univ 𝒟ₛ (fun _ _ a ↦ -1 * ‖a‖ ^ 2)
         (fun y ↦ -jumpLqrTerminalCost (1 / 4) y) (fun _ _ a ↦ a) (fun _ _ _ ↦ Sigma)
         (fun _ _ a ↦ jumpLqrIntensity 2 0 a) (fun _ _ z _ ↦ z) X α 0 e₀ →
       jumpLqrValueAnsatz h_cf f_cf 0 e₀ ≤
         ∫ k, ((∫ s in (0 : ℝ)..1, 1 * ‖α s k‖ ^ 2) +
           jumpLqrTerminalCost (1 / 4) (X 1 k)) ∂P) ∧
     jumpLqrValueAnsatz h_cf f_cf 0 e₀ =
       -jumpCtrlValueFunction P μZ 1 Set.univ Set.univ 𝒟ₛ (fun _ _ a ↦ -1 * ‖a‖ ^ 2)
         (fun y ↦ -jumpLqrTerminalCost (1 / 4) y) (fun _ _ a ↦ a) (fun _ _ _ ↦ Sigma)
         (fun _ _ a ↦ jumpLqrIntensity 2 0 a) (fun _ _ z _ ↦ z) 0 e₀) ∧
    ((∫ k, ((∫ s in (0 : ℝ)..1, 1 * ‖jumpLqrOptimalControl 1 0 1 h_nl s (XHat s k)‖ ^ 2) +
        jumpLqrTerminalCost (1 / 4) (XHat 1 k)) ∂P) = jumpLqrValueAnsatz h_nl f_nl 0 e₀ ∧
     (∀ (X : ℝ → Fin 4 → EuclideanSpace ℝ (Fin 2))
        (α : ℝ → Fin 4 → EuclideanSpace ℝ (Fin 2)),
       IsAdmissibleJumpControl P μZ 1 Set.univ Set.univ 𝒟ₛ (fun _ _ a ↦ -1 * ‖a‖ ^ 2)
         (fun y ↦ -jumpLqrTerminalCost (1 / 4) y) (fun _ _ a ↦ a) (fun _ _ _ ↦ Sigma)
         (fun _ _ a ↦ jumpLqrIntensity 2 0 a) (fun _ _ z _ ↦ z) X α 0 e₀ →
       jumpLqrValueAnsatz h_nl f_nl 0 e₀ ≤
         ∫ k, ((∫ s in (0 : ℝ)..1, 1 * ‖α s k‖ ^ 2) +
           jumpLqrTerminalCost (1 / 4) (X 1 k)) ∂P) ∧
     jumpLqrValueAnsatz h_nl f_nl 0 e₀ =
       -jumpCtrlValueFunction P μZ 1 Set.univ Set.univ 𝒟ₛ (fun _ _ a ↦ -1 * ‖a‖ ^ 2)
         (fun y ↦ -jumpLqrTerminalCost (1 / 4) y) (fun _ _ a ↦ a) (fun _ _ _ ↦ Sigma)
         (fun _ _ a ↦ jumpLqrIntensity 2 0 a) (fun _ _ z _ ↦ z) 0 e₀) ∧
    jumpLqrValueAnsatz h_cf f_cf 0 e₀ = 1 / 5 + 4 * Real.log (5 / 4) := by
  intro e₀ e₁ Sigma μZ P dir m v XHat h_cf f_cf h_nl f_nl 𝒟 𝒟ₛ
  have he0_ne : e₀ ≠ 0 := fun h0 ↦ by
    have := d2E0_norm; rw [show d2E0 = e₀ from rfl, h0, norm_zero] at this; norm_num at this
  have htr : (Sigma * Sigmaᵀ).trace = 2 := by simp [Sigma, Matrix.trace, Matrix.diag]
  have hint_z : Integrable (fun z : EuclideanSpace ℝ (Fin 2) ↦ z) μZ := d2JumpMeasure_integrable _
  have hint_sq : Integrable (fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖z‖ ^ 2) μZ :=
    d2JumpMeasure_integrable _
  have hh_eq : ∀ s ≤ (1 : ℝ), h_nl s = h_cf s := fun s hs ↦ (d2H_eq_nonlinear hs).symm
  have hf_eq : ∀ s ≤ (1 : ℝ), f_nl s = f_cf s := fun s hs ↦ (d2F_eq_nonlinear hs).symm
  have hvD_cf : jumpLqrNegValueAnsatz h_cf f_cf ∈ 𝒟 := by
    refine ⟨fun s ↦ -d2F s, fun _ ↦ 0, fun s ↦ (-d2H s) • (1 : Matrix (Fin 2) (Fin 2) ℝ),
      fun s hs ↦ ⟨(d2F_contDiffAt hs.2).neg, contDiffAt_const, fun i j ↦ ?_⟩, fun s _ z ↦ ?_⟩
    · by_cases hij : i = j
      · subst hij; simpa using (d2H_contDiffAt hs.2).neg
      · simp [hij, contDiffAt_const]
    · rw [jumpLqrNegValueAnsatz_pair, jumpLqrValueAnsatz_apply, inner_zero_left]
      rw [show ⟪z, WithLp.toLp 2 (((-d2H s) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ z.ofLp)⟫_ℝ =
          (-d2H s) * ‖z‖ ^ 2 by
        rw [Matrix.smul_mulVec, Matrix.one_mulVec,
          show WithLp.toLp 2 ((-d2H s) • z.ofLp) = (-d2H s) • z from rfl,
          real_inner_smul_right, real_inner_self_eq_norm_sq]]
      change -((1 / 2 : ℝ) * d2H s * ‖z‖ ^ 2 + d2F s) =
        -d2F s + 0 + (1 / 2 : ℝ) * (-d2H s * ‖z‖ ^ 2)
      ring
  have hvD_nl : jumpLqrNegValueAnsatz h_nl f_nl ∈ 𝒟 := by
    rcases hvD_cf with ⟨c₀, b, A, hreg, hcf⟩
    refine ⟨c₀, b, A, hreg, fun s hs z ↦ ?_⟩
    rw [jumpLqrNegValueAnsatz_pair, jumpLqrValueAnsatz_apply, hh_eq s hs, hf_eq s hs,
      ← jumpLqrValueAnsatz_apply, ← jumpLqrNegValueAnsatz_pair, hcf s hs z]
  have hdyn_raw := d2_solvesDynkin 2 0 (fun s ↦ d2H s / 2) d2M d2V
    (by norm_num [d2M]) (by norm_num [d2V])
    (fun s hs ↦ by
      rw [d2V]
      have hs0 := hs.1
      have hs5 : 0 ≤ 5 - s := by linarith [hs.2]
      positivity)
    (fun s hs ↦ ((d2H_contDiffAt hs.2).continuousAt.div_const 2).continuousWithinAt)
    (by rw [show d2M = fun s ↦ (5 - s) / 5 from rfl]; fun_prop)
    (by rw [show d2V = fun s ↦ 2 * s * (5 - s) / 5 from rfl]; fun_prop)
    (fun s hs ↦ hasDerivAt_d2M hs.2)
    (fun s hs ↦ by
      have hv' := hasDerivAt_d2V hs.2
      refine hv'.congr_deriv ?_
      ring)
  obtain ⟨h1, h2, h3, h4⟩ := (solvesJumpDiffusionDynkin_iff ..).1 hdyn_raw
  have hctrl_cf : (fun s j ↦ jumpLqrOptimalControl 1 0 1 h_cf s (XHat s j)) =
      fun s j ↦ (-(d2H s / 2)) • XHat s j := by
    ext s j i
    rw [jumpLqrOptimalControl_apply, mul_zero, add_zero, mul_one]
    rfl
  have hdyn_cf : SolvesJumpDiffusionDynkin P μZ 1 Set.univ Set.univ 𝒟ₛ (fun _ _ a ↦ a)
      (fun _ _ _ ↦ Sigma) (fun _ _ a ↦ jumpLqrIntensity 2 0 a) (fun _ _ z _ ↦ z) XHat
      (fun s k ↦ jumpLqrOptimalControl 1 0 1 h_cf s (XHat s k)) 0 e₀ := by
    rw [hctrl_cf]
    exact (solvesJumpDiffusionDynkin_iff ..).2 ⟨h1, h2, h3, fun w hw ↦ h4 w hw.1⟩
  have hrun_int_cf : ∀ k : Fin 4, IntervalIntegrable
      (fun s ↦ (-1 : ℝ) * ‖jumpLqrOptimalControl 1 0 1 h_cf s (XHat s k)‖ ^ 2) volume 0 1 := by
    intro k
    have hX_cont : ContinuousOn (fun s ↦ XHat s k) (Set.Icc 0 1) := by
      have hm : Continuous m := by dsimp only [m]; fun_prop
      have hv : Continuous (fun s ↦ Real.sqrt (2 * v s)) := by dsimp only [v]; fun_prop
      exact (hm.continuousOn.smul continuousOn_const).add (hv.continuousOn.smul continuousOn_const)
    have hh : ContinuousOn h_cf (Set.Icc 0 1) := fun s hs ↦
      (d2H_contDiffAt hs.2).continuousAt.continuousWithinAt
    have heq : Set.EqOn
        (fun s ↦ (-1 : ℝ) * ‖jumpLqrOptimalControl 1 0 1 h_cf s (XHat s k)‖ ^ 2)
        (fun s ↦ (-1 : ℝ) * ‖(-(h_cf s / 2)) • XHat s k‖ ^ 2) (Set.Icc 0 1) := fun s _ ↦ by
      dsimp only; rw [jumpLqrOptimalControl_apply, mul_zero, add_zero, mul_one]
    exact ((continuousOn_const.mul ((((hh.div_const 2).neg).smul hX_cont).norm.pow 2)).congr
      heq).intervalIntegrable_of_Icc zero_le_one
  have hAdm_cf : IsAdmissibleJumpControl P μZ 1 Set.univ Set.univ 𝒟ₛ (fun _ _ a ↦ -1 * ‖a‖ ^ 2)
      (fun y ↦ -jumpLqrTerminalCost (1 / 4) y) (fun _ _ a ↦ a) (fun _ _ _ ↦ Sigma)
      (fun _ _ a ↦ jumpLqrIntensity 2 0 a) (fun _ _ z _ ↦ z) XHat
      (fun s k ↦ jumpLqrOptimalControl 1 0 1 h_cf s (XHat s k)) 0 e₀ :=
    (isAdmissibleJumpControl_iff ..).2 ⟨hdyn_cf, .of_forall hrun_int_cf,
      d2Prob_integrable _, d2Prob_integrable _⟩
  have hAdm_nl : IsAdmissibleJumpControl P μZ 1 Set.univ Set.univ 𝒟ₛ (fun _ _ a ↦ -1 * ‖a‖ ^ 2)
      (fun y ↦ -jumpLqrTerminalCost (1 / 4) y) (fun _ _ a ↦ a) (fun _ _ _ ↦ Sigma)
      (fun _ _ a ↦ jumpLqrIntensity 2 0 a) (fun _ _ z _ ↦ z) XHat
      (fun s k ↦ jumpLqrOptimalControl 1 0 1 h_nl s (XHat s k)) 0 e₀ := by
    have hcongr_u : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ k : Fin 4,
        jumpLqrOptimalControl 1 0 1 h_nl s (XHat s k) =
          jumpLqrOptimalControl 1 0 1 h_cf s (XHat s k) := fun s hs k ↦ by
      rw [jumpLqrOptimalControl_apply, jumpLqrOptimalControl_apply, hh_eq s hs.2]
    let gen := jumpCtrlGenerator μZ (fun _ _ a ↦ a) (fun _ _ _ ↦ Sigma)
      (fun _ _ a ↦ jumpLqrIntensity 2 0 a) (fun _ _ z _ ↦ z)
    have hae_g : ∀ w k,
        (fun s ↦ gen w s (XHat s k) (jumpLqrOptimalControl 1 0 1 h_nl s (XHat s k))) =ᶠ[
          ae (volume.restrict (Set.uIoc 0 1))]
        fun s ↦ gen w s (XHat s k) (jumpLqrOptimalControl 1 0 1 h_cf s (XHat s k)) := fun w k ↦
      (ae_restrict_iff' measurableSet_uIoc).2 (.of_forall fun s hs ↦ by
        rw [Set.uIoc_of_le zero_le_one] at hs; dsimp only; rw [hcongr_u s ⟨hs.1.le, hs.2⟩ k])
    refine (isAdmissibleJumpControl_iff ..).2 ⟨(solvesJumpDiffusionDynkin_iff ..).2 ⟨h1,
      .of_forall fun _ _ _ ↦ ⟨trivial, trivial⟩, h3, fun w hw ↦ ?_⟩,
      .of_forall fun k ↦ (hrun_int_cf k).congr_ae ((ae_restrict_iff' measurableSet_uIoc).2
        (.of_forall fun s hs ↦ by
          rw [Set.uIoc_of_le zero_le_one] at hs; dsimp only; rw [hcongr_u s ⟨hs.1.le, hs.2⟩ k])),
      d2Prob_integrable _, d2Prob_integrable _⟩
    obtain ⟨hg1, hg2, _, hg4⟩ := (solvesJumpDiffusionDynkin_iff ..).1 hdyn_cf |>.2.2.2 w hw
    have heq_int :
        (∫ k, (∫ s in (0 : ℝ)..1,
          gen w s (XHat s k) (jumpLqrOptimalControl 1 0 1 h_nl s (XHat s k))) ∂P) =
        ∫ k, (∫ s in (0 : ℝ)..1,
          gen w s (XHat s k) (jumpLqrOptimalControl 1 0 1 h_cf s (XHat s k))) ∂P :=
      integral_congr_ae (.of_forall fun k ↦ intervalIntegral.integral_congr fun s hs ↦ by
        rw [Set.uIcc_of_le zero_le_one] at hs
        dsimp only [gen]
        rw [hcongr_u s hs k])
    refine ⟨hg1.mono fun k hk ↦ hk.congr_ae (hae_g w k).symm, hg2, d2Prob_integrable _, ?_⟩
    rw [hg4, heq_int]
  have hver_cf := jumpLqr_closedForm_cost_verification (P := P) μZ (T := 1) (c₁ := 1)
    (c₂ := 1 / 4) (Λ₁ := 2) (ζ := 1) Sigma (by norm_num) (by norm_num) hint_z hint_sq
    d2JumpMeasure_mean d2JumpMeasure_var (by rw [htr]; exact hvD_cf) (t := 0) ⟨le_rfl, zero_le_one⟩
    (x := e₀) hAdm_cf
  rw [htr] at hver_cf
  have hver_nl := jumpLqr_nonlinear_cost_verification (P := P) μZ (T := 1) (c₁ := 1)
    (c₂ := 1 / 4) (Λ₁ := 2) (Λ₂ := 0) (ζ := 1) Sigma (by norm_num) (by norm_num) le_rfl
    zero_le_one hint_z hint_sq d2JumpMeasure_mean d2JumpMeasure_var (by rw [htr]; exact hvD_nl)
    (t := 0) ⟨le_rfl, zero_le_one⟩ (x := e₀) hAdm_nl
  rw [htr] at hver_nl
  have hval_exact : jumpLqrValueAnsatz h_cf f_cf 0 e₀ = 1 / 5 + 4 * Real.log (5 / 4) := by
    rw [jumpLqrValueAnsatz_apply, show h_cf 0 = d2H 0 from rfl, show f_cf 0 = d2F 0 from rfl,
      d2H_eq, d2F_eq, show e₀ = d2E0 from rfl, d2E0_norm]
    norm_num
  exact ⟨one_ne_zero, he0_ne, isProb_d2Prob, hint_z, hint_sq, d2JumpMeasure_mean,
    d2JumpMeasure_var, hh_eq, hf_eq, hvD_cf, hvD_nl, hdyn_cf, hAdm_cf, hver_cf, hver_nl,
    hval_exact⟩

/-! ### Nonlinear state-control intensity (`Λ₁ = 0`, `Λ₂ = 2 > 0`) `d = 2` witness -/

private def d2NlMargin : ℝ := jumpLqrRiccatiMargin 1 (1 / 4) 2 1
private def d2NlH (s : ℝ) : ℝ := jumpLqrNonlinearH 1 (1 / 4) 2 1 1 s
private def d2NlF (s : ℝ) : ℝ := jumpLqrNonlinearF 1 (1 / 4) 0 2 1 2 1 s
private def d2NlK (s : ℝ) : ℝ := d2NlH s / (2 + 2 * d2NlH s)
private def d2NlM (s : ℝ) : ℝ := Real.exp (-∫ τ in (0 : ℝ)..s, d2NlK τ)
private def d2NlE (s : ℝ) : ℝ := Real.exp (∫ τ in (0 : ℝ)..s, (2 * d2NlK τ - 2 * d2NlK τ ^ 2))
private def d2NlV (s : ℝ) : ℝ :=
  (d2NlE s)⁻¹ * ∫ τ in (0 : ℝ)..s, d2NlE τ * (1 + d2NlK τ ^ 2 * d2NlM τ ^ 2)

private lemma d2NlMargin_pos : 0 < d2NlMargin :=
  jumpLqrRiccatiMargin_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma d2NlH_pos {s : ℝ} (hs : s < 1 + d2NlMargin) : 0 < d2NlH s :=
  jumpLqrNonlinearH_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num) hs

private lemma d2NlH_denom_pos {s : ℝ} (hs : s < 1 + d2NlMargin) : 0 < 2 + 2 * d2NlH s := by
  linarith [d2NlH_pos hs]

private lemma d2NlH_continuousOn : ContinuousOn d2NlH (Set.Iio (1 + d2NlMargin)) := fun s hs ↦
  (continuousAt_jumpLqrNonlinearH (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hs).continuousWithinAt

private lemma d2NlH_hasDerivAt {s : ℝ} (hs : s < 1 + d2NlMargin) :
    HasDerivAt d2NlH (d2NlH s ^ 2 / (2 + 2 * d2NlH s)) s := by
  have hd := hasDerivAt_jumpLqrNonlinearH (c₁ := 1) (c₂ := 1 / 4) (Λ₂ := 2) (ζ := 1) (T := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hs
  refine hd.congr_deriv ?_
  dsimp only [d2NlH]
  ring

private lemma d2NlH_contDiffAt {s : ℝ} (hs : s ≤ 1) : ContDiffAt ℝ 1 d2NlH s := by
  have hm := d2NlMargin_pos
  have hcont : ContinuousOn (fun τ ↦ d2NlH τ ^ 2 / (2 + 2 * d2NlH τ))
      (Set.Iio (1 + d2NlMargin)) :=
    (d2NlH_continuousOn.pow 2).div
      (continuousOn_const.add (continuousOn_const.mul d2NlH_continuousOn))
      (fun _ hτ ↦ (d2NlH_denom_pos hτ).ne')
  exact d2_contDiffAt_one_of_hasDerivAt isOpen_Iio (Set.mem_Iio.2 (by linarith))
    (fun _ hτ ↦ d2NlH_hasDerivAt hτ) hcont

private lemma d2NlF_hasDerivAt {s : ℝ} (hs : s < 1 + d2NlMargin) :
    HasDerivAt d2NlF (-d2NlH s) s := by
  have hd := hasDerivAt_jumpLqrNonlinearF (c₁ := 1) (c₂ := 1 / 4) (Λ₁ := 0) (Λ₂ := 2) (ζ := 1)
    (tr := 2) (T := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hs
  refine hd.congr_deriv ?_
  dsimp only [d2NlH]
  ring

private lemma d2NlF_contDiffAt {s : ℝ} (hs : s ≤ 1) : ContDiffAt ℝ 1 d2NlF s := by
  have hm := d2NlMargin_pos
  exact d2_contDiffAt_one_of_hasDerivAt isOpen_Iio (Set.mem_Iio.2 (by linarith))
    (fun _ hτ ↦ d2NlF_hasDerivAt hτ) d2NlH_continuousOn.neg

private lemma d2NlK_continuousOn : ContinuousOn d2NlK (Set.Iio (1 + d2NlMargin)) :=
  d2NlH_continuousOn.div (continuousOn_const.add (continuousOn_const.mul d2NlH_continuousOn))
    (fun _ hτ ↦ (d2NlH_denom_pos hτ).ne')

private lemma d2Nl_uIcc_subset {s : ℝ} (hs : s < 1 + d2NlMargin) :
    Set.uIcc (0 : ℝ) s ⊆ Set.Iio (1 + d2NlMargin) := by
  have hm := d2NlMargin_pos
  intro τ hτ
  rcases Set.mem_uIcc.mp hτ with ⟨_, h2⟩ | ⟨_, h2⟩ <;> exact Set.mem_Iio.2 (by linarith)

private lemma d2NlM_hasDerivAt {s : ℝ} (hs : s < 1 + d2NlMargin) :
    HasDerivAt d2NlM (-d2NlK s * d2NlM s) s := by
  have hint : IntervalIntegrable d2NlK volume 0 s :=
    (d2NlK_continuousOn.mono (d2Nl_uIcc_subset hs)).intervalIntegrable
  have hftc : HasDerivAt (fun τ ↦ ∫ u in (0 : ℝ)..τ, d2NlK u) (d2NlK s) s :=
    intervalIntegral.integral_hasDerivAt_right hint
      (d2NlK_continuousOn.stronglyMeasurableAtFilter isOpen_Iio s hs)
      ((d2NlK_continuousOn s hs).continuousAt (isOpen_Iio.mem_nhds hs))
  refine hftc.neg.exp.congr_deriv ?_
  dsimp only [Pi.neg_apply, d2NlM]
  ring

private lemma d2NlM_continuousOn : ContinuousOn d2NlM (Set.Iio (1 + d2NlMargin)) := fun _ hs ↦
  (d2NlM_hasDerivAt hs).continuousAt.continuousWithinAt

private lemma d2NlE_pos (s : ℝ) : 0 < d2NlE s := Real.exp_pos _

private lemma d2NlE_hasDerivAt {s : ℝ} (hs : s < 1 + d2NlMargin) :
    HasDerivAt d2NlE ((2 * d2NlK s - 2 * d2NlK s ^ 2) * d2NlE s) s := by
  have hcont : ContinuousOn (fun τ ↦ 2 * d2NlK τ - 2 * d2NlK τ ^ 2)
      (Set.Iio (1 + d2NlMargin)) :=
    (continuousOn_const.mul d2NlK_continuousOn).sub
      (continuousOn_const.mul (d2NlK_continuousOn.pow 2))
  have hint : IntervalIntegrable (fun τ ↦ 2 * d2NlK τ - 2 * d2NlK τ ^ 2) volume 0 s :=
    (hcont.mono (d2Nl_uIcc_subset hs)).intervalIntegrable
  have hftc : HasDerivAt (fun τ ↦ ∫ u in (0 : ℝ)..τ, (2 * d2NlK u - 2 * d2NlK u ^ 2))
      (2 * d2NlK s - 2 * d2NlK s ^ 2) s :=
    intervalIntegral.integral_hasDerivAt_right hint
      (hcont.stronglyMeasurableAtFilter isOpen_Iio s hs)
      ((hcont s hs).continuousAt (isOpen_Iio.mem_nhds hs))
  refine hftc.exp.congr_deriv ?_
  dsimp only [d2NlE]; ring

private lemma d2NlE_continuousOn : ContinuousOn d2NlE (Set.Iio (1 + d2NlMargin)) := fun _ hs ↦
  (d2NlE_hasDerivAt hs).continuousAt.continuousWithinAt

private lemma d2NlV_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ d2NlV s := by
  rw [d2NlV]
  refine mul_nonneg (inv_nonneg.2 (d2NlE_pos s).le) ?_
  exact intervalIntegral.integral_nonneg hs fun τ _ ↦
    mul_nonneg (d2NlE_pos τ).le (by positivity)

private lemma d2NlV_hasDerivAt {s : ℝ} (hs : s < 1 + d2NlMargin) :
    HasDerivAt d2NlV
      ((-2 * d2NlK s + 2 * d2NlK s ^ 2) * d2NlV s + 1 + (1 / 2 : ℝ) * 0 +
        (1 / 2 : ℝ) * 2 * d2NlK s ^ 2 * d2NlM s ^ 2) s := by
  let g : ℝ → ℝ := fun τ ↦ d2NlE τ * (1 + d2NlK τ ^ 2 * d2NlM τ ^ 2)
  have hg_cont : ContinuousOn g (Set.Iio (1 + d2NlMargin)) :=
    d2NlE_continuousOn.mul
      (continuousOn_const.add ((d2NlK_continuousOn.pow 2).mul (d2NlM_continuousOn.pow 2)))
  have hg_int : IntervalIntegrable g volume 0 s :=
    (hg_cont.mono (d2Nl_uIcc_subset hs)).intervalIntegrable
  have hI_deriv : HasDerivAt (fun τ ↦ ∫ u in (0 : ℝ)..τ, g u) (g s) s :=
    intervalIntegral.integral_hasDerivAt_right hg_int
      (hg_cont.stronglyMeasurableAtFilter isOpen_Iio s hs)
      ((hg_cont s hs).continuousAt (isOpen_Iio.mem_nhds hs))
  have hEinv_deriv : HasDerivAt (fun τ ↦ (d2NlE τ)⁻¹)
      (-((2 * d2NlK s - 2 * d2NlK s ^ 2) * d2NlE s) / d2NlE s ^ 2) s :=
    HasDerivAt.inv (d2NlE_hasDerivAt hs) (d2NlE_pos s).ne'
  refine (hEinv_deriv.mul hI_deriv).congr_deriv ?_
  have hEs_ne : d2NlE s ≠ 0 := (d2NlE_pos s).ne'
  change _ = (-2 * d2NlK s + 2 * d2NlK s ^ 2) * d2NlV s + 1 + (1 / 2 : ℝ) * 0 +
    (1 / 2 : ℝ) * 2 * d2NlK s ^ 2 * d2NlM s ^ 2
  rw [d2NlV]
  dsimp only [g]
  field_simp [hEs_ne]
  ring

private lemma d2NlV_continuousOn : ContinuousOn d2NlV (Set.Iio (1 + d2NlMargin)) := fun _ hs ↦
  (d2NlV_hasDerivAt hs).continuousAt.continuousWithinAt

/-- Unconditional (`0`-binder) non-degenerate `d = 2` nonlinear (`Λ₁ = 0`, `Λ₂ = 2 > 0`) Jump-LQR
joint-hypothesis witness: with `B = I₂ ≠ 0`, nontrivial zero-mean 4-point jump measure `μZ`
(`∫ z ∂μZ = 0`, `∫ ‖z‖² ∂μZ = 1 = ζ`), `T = 1`, `c₁ = 1`, `c₂ = 1 / 4`, `Λ₁ = 0`, `Λ₂ = 2 > 0`,
`x = e₀ ≠ 0`, and 4-atom direction probability space `Fin 4`,
`XHat s j = m(s) e₀ + √(2 v(s)) dir j` (for the integrating-factor moment solutions `(m, v)`
driven by `k(s) = h_nl(s) / (2 + 2 h_nl(s))`) satisfies `SolvesJumpDiffusionDynkin` and
`IsAdmissibleJumpControl` on `𝒟 ∩ {w | IsInJumpCtrlSpace ...}` and instantiates
`jumpLqr_nonlinear_cost_verification`. -/
theorem jumpLqr_nonlinear_d2_verification_witness :
    let e₀ := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
    let e₁ := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
    let Sigma : Matrix (Fin 2) (Fin 2) ℝ := 1
    let μZ : Measure (EuclideanSpace ℝ (Fin 2)) :=
      (1 / 4 : ℝ≥0∞) • (Measure.dirac e₀ + Measure.dirac (-e₀) +
        Measure.dirac e₁ + Measure.dirac (-e₁))
    let P : Measure (Fin 4) :=
      (1 / 4 : ℝ≥0∞) • (Measure.dirac 0 + Measure.dirac 1 +
        Measure.dirac 2 + Measure.dirac 3)
    let dir : Fin 4 → EuclideanSpace ℝ (Fin 2) := ![e₀, -e₀, e₁, -e₁]
    let h_nl := jumpLqrNonlinearH 1 (1 / 4) 2 1 1
    let f_nl := jumpLqrNonlinearF 1 (1 / 4) 0 2 1 2 1
    let k : ℝ → ℝ := fun s ↦ h_nl s / (2 + 2 * h_nl s)
    let m : ℝ → ℝ := fun s ↦ Real.exp (-∫ τ in (0 : ℝ)..s, k τ)
    let E : ℝ → ℝ := fun s ↦ Real.exp (∫ τ in (0 : ℝ)..s, (2 * k τ - 2 * k τ ^ 2))
    let v : ℝ → ℝ := fun s ↦ (E s)⁻¹ * ∫ τ in (0 : ℝ)..s, E τ * (1 + k τ ^ 2 * m τ ^ 2)
    let XHat : ℝ → Fin 4 → EuclideanSpace ℝ (Fin 2) :=
      fun s j ↦ m s • e₀ + Real.sqrt (2 * v s) • dir j
    let 𝒟 : Set (ℝ × EuclideanSpace ℝ (Fin 2) → ℝ) :=
      {w | ∃ (c₀ : ℝ → ℝ) (b : ℝ → EuclideanSpace ℝ (Fin 2))
          (A : ℝ → Matrix (Fin 2) (Fin 2) ℝ),
        (∀ s ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ 1 c₀ s ∧ ContDiffAt ℝ 1 b s ∧
          ∀ i j : Fin 2, ContDiffAt ℝ 1 (fun τ ↦ A τ i j) s) ∧
        ∀ s ≤ (1 : ℝ), ∀ z,
          w (s, z) = c₀ s + ⟪b s, z⟫_ℝ +
            (1 / 2 : ℝ) * ⟪z, WithLp.toLp 2 (A s *ᵥ z.ofLp)⟫_ℝ}
    let 𝒟ₛ := 𝒟 ∩ {w | IsInJumpCtrlSpace μZ 1 Set.univ
      (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) (fun _ _ z _ ↦ z) w}
    Sigma ≠ 0 ∧ e₀ ≠ 0 ∧ (0 : ℝ) < 2 ∧ IsProbabilityMeasure P ∧
    Integrable (fun z : EuclideanSpace ℝ (Fin 2) ↦ z) μZ ∧
    Integrable (fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖z‖ ^ 2) μZ ∧
    (∫ z, z ∂μZ = 0) ∧ (∫ z, ‖z‖ ^ 2 ∂μZ = 1) ∧
    jumpLqrNegValueAnsatz h_nl f_nl ∈ 𝒟 ∧
    SolvesJumpDiffusionDynkin P μZ 1 Set.univ Set.univ 𝒟ₛ (fun _ _ a ↦ a) (fun _ _ _ ↦ Sigma)
      (fun _ _ a ↦ jumpLqrIntensity 0 2 a) (fun _ _ z _ ↦ z) XHat
      (fun s j ↦ jumpLqrOptimalControl 1 2 1 h_nl s (XHat s j)) 0 e₀ ∧
    IsAdmissibleJumpControl P μZ 1 Set.univ Set.univ 𝒟ₛ (fun _ _ a ↦ -1 * ‖a‖ ^ 2)
      (fun y ↦ -jumpLqrTerminalCost (1 / 4) y) (fun _ _ a ↦ a) (fun _ _ _ ↦ Sigma)
      (fun _ _ a ↦ jumpLqrIntensity 0 2 a) (fun _ _ z _ ↦ z) XHat
      (fun s j ↦ jumpLqrOptimalControl 1 2 1 h_nl s (XHat s j)) 0 e₀ ∧
    ((∫ j, ((∫ s in (0 : ℝ)..1, 1 * ‖jumpLqrOptimalControl 1 2 1 h_nl s (XHat s j)‖ ^ 2) +
        jumpLqrTerminalCost (1 / 4) (XHat 1 j)) ∂P) = jumpLqrValueAnsatz h_nl f_nl 0 e₀ ∧
     (∀ (X : ℝ → Fin 4 → EuclideanSpace ℝ (Fin 2))
        (α : ℝ → Fin 4 → EuclideanSpace ℝ (Fin 2)),
       IsAdmissibleJumpControl P μZ 1 Set.univ Set.univ 𝒟ₛ (fun _ _ a ↦ -1 * ‖a‖ ^ 2)
         (fun y ↦ -jumpLqrTerminalCost (1 / 4) y) (fun _ _ a ↦ a) (fun _ _ _ ↦ Sigma)
         (fun _ _ a ↦ jumpLqrIntensity 0 2 a) (fun _ _ z _ ↦ z) X α 0 e₀ →
       jumpLqrValueAnsatz h_nl f_nl 0 e₀ ≤
         ∫ j, ((∫ s in (0 : ℝ)..1, 1 * ‖α s j‖ ^ 2) +
           jumpLqrTerminalCost (1 / 4) (X 1 j)) ∂P) ∧
     jumpLqrValueAnsatz h_nl f_nl 0 e₀ =
       -jumpCtrlValueFunction P μZ 1 Set.univ Set.univ 𝒟ₛ (fun _ _ a ↦ -1 * ‖a‖ ^ 2)
         (fun y ↦ -jumpLqrTerminalCost (1 / 4) y) (fun _ _ a ↦ a) (fun _ _ _ ↦ Sigma)
         (fun _ _ a ↦ jumpLqrIntensity 0 2 a) (fun _ _ z _ ↦ z) 0 e₀) ∧
    0 < h_nl 0 ∧ 0 < jumpLqrValueAnsatz h_nl f_nl 0 e₀ := by
  intro e₀ e₁ Sigma μZ P dir h_nl f_nl k m E v XHat 𝒟 𝒟ₛ
  have hm := d2NlMargin_pos
  have hIcc_sub : Set.Icc (0 : ℝ) 1 ⊆ Set.Iio (1 + d2NlMargin) :=
    fun _ hs ↦ Set.mem_Iio.2 (by linarith [hs.2])
  have he0_ne : e₀ ≠ 0 := fun h0 ↦ by
    have := d2E0_norm; rw [show d2E0 = e₀ from rfl, h0, norm_zero] at this; norm_num at this
  have htr : (Sigma * Sigmaᵀ).trace = 2 := by simp [Sigma, Matrix.trace, Matrix.diag]
  have hint_z : Integrable (fun z : EuclideanSpace ℝ (Fin 2) ↦ z) μZ := d2JumpMeasure_integrable _
  have hint_sq : Integrable (fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖z‖ ^ 2) μZ :=
    d2JumpMeasure_integrable _
  have hvD_nl : jumpLqrNegValueAnsatz h_nl f_nl ∈ 𝒟 := by
    refine ⟨fun s ↦ -d2NlF s, fun _ ↦ 0, fun s ↦ (-d2NlH s) • (1 : Matrix (Fin 2) (Fin 2) ℝ),
      fun s hs ↦ ⟨(d2NlF_contDiffAt hs.2).neg, contDiffAt_const, fun i j ↦ ?_⟩, fun s _ z ↦ ?_⟩
    · by_cases hij : i = j
      · subst hij; simpa using (d2NlH_contDiffAt hs.2).neg
      · simp [hij, contDiffAt_const]
    · rw [jumpLqrNegValueAnsatz_pair, jumpLqrValueAnsatz_apply, inner_zero_left]
      rw [show ⟪z, WithLp.toLp 2 (((-d2NlH s) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ z.ofLp)⟫_ℝ =
          (-d2NlH s) * ‖z‖ ^ 2 by
        rw [Matrix.smul_mulVec, Matrix.one_mulVec,
          show WithLp.toLp 2 ((-d2NlH s) • z.ofLp) = (-d2NlH s) • z from rfl,
          real_inner_smul_right, real_inner_self_eq_norm_sq]]
      change -((1 / 2 : ℝ) * d2NlH s * ‖z‖ ^ 2 + d2NlF s) =
        -d2NlF s + 0 + (1 / 2 : ℝ) * (-d2NlH s * ‖z‖ ^ 2)
      ring
  have hm0 : d2NlM 0 = 1 := by simp [d2NlM]
  have hv0 : d2NlV 0 = 0 := by simp [d2NlV]
  have hdyn_raw := d2_solvesDynkin 0 2 d2NlK d2NlM d2NlV hm0 hv0
    (fun s hs ↦ d2NlV_nonneg hs.1)
    (d2NlK_continuousOn.mono hIcc_sub)
    (d2NlM_continuousOn.mono hIcc_sub)
    (d2NlV_continuousOn.mono hIcc_sub)
    (fun s hs ↦ d2NlM_hasDerivAt (hIcc_sub hs))
    (fun s hs ↦ d2NlV_hasDerivAt (hIcc_sub hs))
  obtain ⟨h1, h2, h3, h4⟩ := (solvesJumpDiffusionDynkin_iff ..).1 hdyn_raw
  have hctrl_nl : (fun s j ↦ jumpLqrOptimalControl 1 2 1 h_nl s (XHat s j)) =
      fun s j ↦ (-d2NlK s) • d2XHat d2NlM d2NlV s j := by
    ext s j i
    rw [jumpLqrOptimalControl_apply]
    change (-((d2NlH s) / (2 * 1 + d2NlH s * 1 * 2))) * XHat s j i =
      (-(d2NlH s / (2 + 2 * d2NlH s))) * d2XHat d2NlM d2NlV s j i
    have hX_eq : XHat s j = d2XHat d2NlM d2NlV s j := rfl
    rw [hX_eq]
    congr 2
    ring
  have hdyn_nl : SolvesJumpDiffusionDynkin P μZ 1 Set.univ Set.univ 𝒟ₛ (fun _ _ a ↦ a)
      (fun _ _ _ ↦ Sigma) (fun _ _ a ↦ jumpLqrIntensity 0 2 a) (fun _ _ z _ ↦ z) XHat
      (fun s j ↦ jumpLqrOptimalControl 1 2 1 h_nl s (XHat s j)) 0 e₀ := by
    rw [hctrl_nl]
    exact (solvesJumpDiffusionDynkin_iff ..).2 ⟨h1, h2, h3, fun w hw ↦ h4 w hw.1⟩
  have hrun_int_nl : ∀ j : Fin 4, IntervalIntegrable
      (fun s ↦ (-1 : ℝ) * ‖jumpLqrOptimalControl 1 2 1 h_nl s (XHat s j)‖ ^ 2) volume 0 1 := by
    intro j
    have hX_cont : ContinuousOn (fun s ↦ d2XHat d2NlM d2NlV s j) (Set.Icc 0 1) :=
      ((d2NlM_continuousOn.mono hIcc_sub).smul continuousOn_const).add
        (((continuousOn_const.mul (d2NlV_continuousOn.mono hIcc_sub)).sqrt).smul
          continuousOn_const)
    have hrun_cont : ContinuousOn
        (fun s ↦ (-1 : ℝ) * ‖(-d2NlK s) • d2XHat d2NlM d2NlV s j‖ ^ 2) (Set.Icc 0 1) :=
      continuousOn_const.mul
        ((((d2NlK_continuousOn.mono hIcc_sub).neg).smul hX_cont).norm.pow 2)
    refine (hrun_cont.intervalIntegrable_of_Icc zero_le_one).congr_ae ?_
    refine .of_forall fun s ↦ ?_
    dsimp only
    rw [show jumpLqrOptimalControl 1 2 1 h_nl s (XHat s j) =
      (-d2NlK s) • d2XHat d2NlM d2NlV s j from congrFun (congrFun hctrl_nl s) j]
  have hAdm_nl : IsAdmissibleJumpControl P μZ 1 Set.univ Set.univ 𝒟ₛ (fun _ _ a ↦ -1 * ‖a‖ ^ 2)
      (fun y ↦ -jumpLqrTerminalCost (1 / 4) y) (fun _ _ a ↦ a) (fun _ _ _ ↦ Sigma)
      (fun _ _ a ↦ jumpLqrIntensity 0 2 a) (fun _ _ z _ ↦ z) XHat
      (fun s j ↦ jumpLqrOptimalControl 1 2 1 h_nl s (XHat s j)) 0 e₀ :=
    (isAdmissibleJumpControl_iff ..).2 ⟨hdyn_nl, .of_forall hrun_int_nl,
      d2Prob_integrable _, d2Prob_integrable _⟩
  have hver_nl := jumpLqr_nonlinear_cost_verification (P := P) μZ (T := 1) (c₁ := 1)
    (c₂ := 1 / 4) (Λ₁ := 0) (Λ₂ := 2) (ζ := 1) Sigma (by norm_num) (by norm_num) (by norm_num)
    zero_le_one hint_z hint_sq d2JumpMeasure_mean d2JumpMeasure_var (by rw [htr]; exact hvD_nl)
    (t := 0) ⟨le_rfl, zero_le_one⟩ (x := e₀) hAdm_nl
  rw [htr] at hver_nl
  have hh0_pos : 0 < h_nl 0 := d2NlH_pos (by linarith)
  have hval_pos : 0 < jumpLqrValueAnsatz h_nl f_nl 0 e₀ := by
    rw [jumpLqrValueAnsatz_apply, show e₀ = d2E0 from rfl, d2E0_norm, one_pow, mul_one]
    have hf0_nonneg : 0 ≤ f_nl 0 := by
      dsimp only [f_nl]
      rw [jumpLqrNonlinearF_apply, zero_mul, add_zero, show (1 / 2 : ℝ) * 2 = 1 by norm_num,
        one_mul]
      exact intervalIntegral.integral_nonneg zero_le_one fun τ hτ ↦
        (d2NlH_pos (hIcc_sub hτ)).le
    linarith
  exact ⟨one_ne_zero, he0_ne, by norm_num, isProb_d2Prob, hint_z, hint_sq, d2JumpMeasure_mean,
    d2JumpMeasure_var, hvD_nl, hdyn_nl, hAdm_nl, hver_nl, hh0_pos, hval_pos⟩

end D2VerificationWitness

end Papers.arxiv_2505_15602

end
