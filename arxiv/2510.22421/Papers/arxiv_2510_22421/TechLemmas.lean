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

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.Analysis.Matrix.Spectrum

import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.EckartYoung

/-!
# Appendix B Technical Lemmas (`arXiv:2510.22421`)

Formalizes Appendix B and supporting power-gradient regularity
lemmas from Sayantan Choudhury and Nicolas Loizou, *Extragradient Method for
$(L_0, L_1)$-Lipschitz Root-finding Problems* (`arXiv:2510.22421`).

## Main declarations

- `Papers.arxiv_2510_22421.two_mul_inner_eq`: `\eqref{eq:inner_prod}`.
- `Papers.arxiv_2510_22421.neg_norm_sq_le_neg_half_add_sq`: `\eqref{eq:inequality1}`.
- `Papers.arxiv_2510_22421.add_le_sqrt_two_mul_sqrt_sq_add_sq`: `\eqref{eq:AMGM_corollary}`.
- `Papers.arxiv_2510_22421.symm2x2_maxEigenvalue_eq`: `\eqref{eq:eigen_2dmatrix}`.
- `Papers.arxiv_2510_22421.quadSaddleJacobian_opNorm`: `\label{lemma:jacobian_norm_quad}`.
- `Papers.arxiv_2510_22421.norm_fderiv_grad_rpow_le`: `\label{lemma:L0L1_power}`.
- `Papers.arxiv_2510_22421.contDiff_rpow_smul_self`: `C¹` regularity of `w ↦ ‖w‖^(p-1) • w`.
- `Papers.arxiv_2510_22421.lpNorm_le_of_lt`, `Papers.arxiv_2510_22421.lpNorm_le_card_mul_of_lt`,
  `Papers.arxiv_2510_22421.rpow_add_rpow_le_of_lt`,
  `Papers.arxiv_2510_22421.rpow_add_rpow_le_two_mul_of_lt`: `\eqref{eq:holder_1}`–
  `\eqref{eq:holder_3}`.

## Source correspondence

- Appendix B: all algebraic, matrix-eigenvalue, power-potential,
  and `L_q` norm equivalence lemmas (`\eqref{eq:inner_prod}` through `\eqref{eq:holder_3}`).

## Formalization Notes

None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2510_22421

open Filter Set
open scoped InnerProductSpace Matrix.Norms.L2Operator Topology

section TechnicalLemmas

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Appendix B, Eq. `\eqref{eq:inner_prod}`: `2 ⟪a, b⟫_ℝ = ‖a‖² + ‖b‖² - ‖a - b‖²`. -/
theorem two_mul_inner_eq (a b : E) :
    2 * ⟪a, b⟫_ℝ = ‖a‖ ^ 2 + ‖b‖ ^ 2 - ‖a - b‖ ^ 2 := by
  rw [norm_sub_sq_real]
  ring

/-- Appendix B, Eq. `\eqref{eq:inequality1}`: `-‖a‖² ≤ -(1 / 2) ‖a + b‖² + ‖b‖²`. -/
theorem neg_norm_sq_le_neg_half_add_sq (a b : E) :
    -(‖a‖ ^ 2) ≤ -(1 / 2 : ℝ) * ‖a + b‖ ^ 2 + ‖b‖ ^ 2 := by
  have h : ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
    have hadd := norm_add_sq_real a b
    have hsub : 0 ≤ ‖a - b‖ ^ 2 := sq_nonneg _
    have hsub_sq := norm_sub_sq_real a b
    linarith
  linarith

/-- Appendix B, Eq. `\eqref{eq:AMGM_corollary}`: for real `a, b`, `a + b ≤ √2 * √(a² + b²)`. -/
theorem add_le_sqrt_two_mul_sqrt_sq_add_sq (a b : ℝ) :
    a + b ≤ Real.sqrt 2 * Real.sqrt (a ^ 2 + b ^ 2) := by
  have hsq : (a + b) ^ 2 ≤ (Real.sqrt 2 * Real.sqrt (a ^ 2 + b ^ 2)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by positivity)]
    nlinarith [sq_nonneg (a - b)]
  have h_nn : 0 ≤ Real.sqrt 2 * Real.sqrt (a ^ 2 + b ^ 2) := by positivity
  nlinarith [sq_nonneg ((Real.sqrt 2 * Real.sqrt (a ^ 2 + b ^ 2)) - (a + b))]

/-- Appendix B, Eq. `\eqref{eq:eigen_2dmatrix}`: for a symmetric `2 × 2` real matrix
`A = Matrix.of ![![a, b], ![b, d]]`, the maximum eigenvalue equals
`((a + d) + √((a - d)² + 4 b²)) / 2`. -/
theorem symm2x2_maxEigenvalue_eq (a b d : ℝ) :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![a, b], ![b, d]]
    (hA : A.IsHermitian) →
      max (hA.eigenvalues 0) (hA.eigenvalues 1) =
        ((a + d) + Real.sqrt ((a - d) ^ 2 + 4 * b ^ 2)) / 2 := by
  intro A hA
  have htr : hA.eigenvalues 0 + hA.eigenvalues 1 = a + d := by
    have hsum := hA.trace_eq_sum_eigenvalues
    simp only [A, Matrix.trace, Matrix.diag, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one] at hsum
    exact hsum.symm
  have hdet : hA.eigenvalues 0 * hA.eigenvalues 1 = a * d - b ^ 2 := by
    have hprod := hA.det_eq_prod_eigenvalues
    rw [Matrix.det_fin_two] at hprod
    simp only [A, Fin.prod_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, RCLike.ofReal_real_eq_id, id_eq] at hprod
    linarith [hprod, show a * d - b * b = a * d - b ^ 2 by ring]
  set ev0 := hA.eigenvalues 0
  set ev1 := hA.eigenvalues 1
  have hdiff_sq : (ev0 - ev1) ^ 2 = (a - d) ^ 2 + 4 * b ^ 2 := by
    calc (ev0 - ev1) ^ 2 = (ev0 + ev1) ^ 2 - 4 * (ev0 * ev1) := by ring
      _ = (a + d) ^ 2 - 4 * (a * d - b ^ 2) := by rw [htr, hdet]
      _ = (a - d) ^ 2 + 4 * b ^ 2 := by ring
  have hsqrt : |ev0 - ev1| = Real.sqrt ((a - d) ^ 2 + 4 * b ^ 2) := by
    rw [← hdiff_sq, Real.sqrt_sq_eq_abs]
  rw [← hsqrt, ← htr]
  rcases le_total ev0 ev1 with hle | hle
  · rw [max_eq_right hle, abs_of_nonpos (sub_nonpos.mpr hle)]
    ring
  · rw [max_eq_left hle, abs_of_nonneg (sub_nonneg.mpr hle)]
    ring

/-- Appendix B, Lemma B.7: the Jacobian matrix
`J = Matrix.of ![![1, 1], ![-1, 1]]` of the quadratic min-max problem
`w₁² / 2 + w₁ w₂ - w₂² / 2` satisfies `Jᵀ * J = 2 • 1` and operator norm `‖J‖ = √2`
(equivalently `(Matrix.toEuclideanLin J).singularValues 0 = √2`). -/
theorem quadSaddleJacobian_opNorm :
    let J : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![-1, 1]]
    J.transpose * J = (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
      ‖J‖ = Real.sqrt 2 ∧
      (Matrix.toEuclideanLin J).singularValues 0 = Real.sqrt 2 := by
  intro J
  have hgram : J.transpose * J = (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [J, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hnorm_op : ‖J‖ = Real.sqrt 2 := by
    rw [Matrix.l2_opNorm_def]
    set T := (Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) J
    have hT_norm : ∀ x : EuclideanSpace ℝ (Fin 2), ‖T x‖ = Real.sqrt 2 * ‖x‖ := by
      intro x
      have hsq : ‖T x‖ ^ 2 = 2 * ‖x‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        simp only [T, LinearEquiv.trans_apply, LinearMap.coe_toContinuousLinearMap',
          Matrix.toEuclideanLin, Matrix.toLpLin_apply, Fin.sum_univ_two,
          Real.norm_eq_abs, sq_abs]
        simp only [J, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        ring
      have hsq2 : ‖T x‖ ^ 2 = (Real.sqrt 2 * ‖x‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num), hsq]
      exact (sq_eq_sq₀ (norm_nonneg (T x)) (by positivity)).mp hsq2
    refine le_antisymm ?_ ?_
    · exact ContinuousLinearMap.opNorm_le_bound T (Real.sqrt_nonneg 2) fun x ↦ (hT_norm x).le
    · let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (𝕜 := ℝ) 0 (1 : ℝ)
      have he₀ : ‖e₀‖ = 1 := by simp [e₀]
      have hle := T.le_opNorm e₀
      rw [hT_norm, he₀, mul_one, mul_one] at hle
      exact hle
  have hsing : (Matrix.toEuclideanLin J).singularValues 0 = Real.sqrt 2 := by
    have h1 := LinearMap.norm_toContinuousLinearMap_eq_singularValues_zero (Matrix.toEuclideanLin J)
    rw [Matrix.l2_opNorm_def] at hnorm_op
    exact h1.symm.trans hnorm_op
  exact ⟨hgram, hnorm_op, hsing⟩

/-- Appendix B, Lemma B.8: on any real Hilbert space `E`, the power
potential `f(x) = (p + 1)⁻¹ * ‖x‖ ^ (p + 1)` with `p > 1` has gradient `g(x) = ‖x‖ ^ (p - 1) • x`
that is everywhere Fréchet differentiable with Hessian operator norm bound
`‖fderiv ℝ g x‖ ≤ ((p - 1) / τ₁) ^ (p - 1) + τ₁ * ‖g x‖` for every `τ₁ > 0` and `x : E`. -/
theorem norm_fderiv_grad_rpow_le {p τ₁ : ℝ} (hp : 1 < p) (hτ₁ : 0 < τ₁) (x : E) :
    let f : E → ℝ := fun y ↦ (p + 1)⁻¹ * ‖y‖ ^ (p + 1)
    let g : E → E := fun y ↦ ‖y‖ ^ (p - 1) • y
    HasFDerivAt f (innerSL ℝ (g x)) x ∧
      DifferentiableAt ℝ g x ∧
      ‖fderiv ℝ g x‖ ≤ ((p - 1) / τ₁) ^ (p - 1) + τ₁ * ‖g x‖ := by
  intro f g
  have hgrad_f : HasFDerivAt f (innerSL ℝ (g x)) x := by
    rcases eq_or_ne x 0 with rfl | hx
    · have hf0 : HasFDerivAt f (0 : E →L[ℝ] ℝ) (0 : E) := by
        rw [hasFDerivAt_iff_isLittleO_nhds_zero]
        have hlim : Tendsto (fun h : E ↦ ‖(p + 1)⁻¹ * ‖h‖ ^ (p + 1)‖ / ‖h‖) (𝓝 0) (𝓝 0) := by
          have hrew : (fun h : E ↦ ‖(p + 1)⁻¹ * ‖h‖ ^ (p + 1)‖ / ‖h‖) =
              fun h : E ↦ (p + 1)⁻¹ * ‖h‖ ^ p := by
            ext h
            rcases eq_or_ne h 0 with rfl | hh
            · simp [show p + 1 ≠ 0 by linarith, show p ≠ 0 by linarith]
            · have hp1 : 0 < p + 1 := by linarith
              have hn : 0 < ‖h‖ := norm_pos_iff.mpr hh
              rw [Real.norm_of_nonneg
                  (mul_nonneg (inv_nonneg.mpr hp1.le) (Real.rpow_nonneg hn.le _)),
                mul_div_assoc, Real.rpow_add hn, Real.rpow_one, mul_div_cancel_right₀ _ hn.ne']
          rw [hrew]
          have ht : Tendsto (fun t : ℝ ↦ (p + 1)⁻¹ * t ^ p) (𝓝 0)
              (𝓝 ((p + 1)⁻¹ * (0 : ℝ) ^ p)) :=
            tendsto_const_nhds.mul ((Real.continuous_rpow_const (by linarith)).tendsto 0)
          rw [Real.zero_rpow (by linarith : p ≠ 0), mul_zero] at ht
          have hnorm_t : Tendsto (fun h : E ↦ ‖h‖) (𝓝 (0 : E)) (𝓝 (0 : ℝ)) := by
            simpa using (continuous_norm.tendsto (0 : E))
          exact ht.comp hnorm_t
        rw [Asymptotics.isLittleO_iff]
        intro c hc
        filter_upwards [hlim.eventually (gt_mem_nhds hc)] with h hh
        rcases eq_or_ne h 0 with rfl | hh_ne
        · simp [f]
        · have hn : 0 < ‖h‖ := norm_pos_iff.mpr hh_ne
          have hlt := (div_lt_iff₀ hn).mp hh
          have hnn : 0 ≤ (p + 1)⁻¹ * ‖h‖ ^ (p + 1) := by positivity
          simpa [f, Real.zero_rpow (by linarith : p + 1 ≠ 0), Real.norm_of_nonneg hnn] using hlt.le
      simpa [g] using hf0
    · have hf_ne := (TauCeti.hasFDerivAt_norm_rpow_of_ne (p + 1) hx).const_mul (p + 1)⁻¹
      convert hf_ne using 1
      ext v
      have hp1 : p + 1 ≠ 0 := by linarith
      simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, coe_innerSL_apply, g]
      have hpow : ‖x‖ ^ (p + 1 - 2) = ‖x‖ ^ (p - 1) := by congr 1; ring
      rw [real_inner_smul_left, hpow]
      calc ‖x‖ ^ (p - 1) * ⟪x, v⟫_ℝ
          = ((p + 1)⁻¹ * (p + 1)) * (‖x‖ ^ (p - 1) * ⟪x, v⟫_ℝ) := by
            rw [inv_mul_cancel₀ hp1, one_mul]
        _ = (p + 1)⁻¹ * ((p + 1) * ‖x‖ ^ (p - 1) * ⟪x, v⟫_ℝ) := by ring
  have hdiff_g_and_bound : DifferentiableAt ℝ g x ∧
      ‖fderiv ℝ g x‖ ≤ ((p - 1) / τ₁) ^ (p - 1) + τ₁ * ‖g x‖ := by
    rcases eq_or_ne x 0 with rfl | hx
    · have hg0 : HasFDerivAt g (0 : E →L[ℝ] E) (0 : E) := by
        rw [hasFDerivAt_iff_isLittleO_nhds_zero]
        rw [Asymptotics.isLittleO_iff]
        intro c hc
        have hlim : Tendsto (fun h : E ↦ ‖h‖ ^ (p - 1)) (𝓝 0) (𝓝 0) := by
          have ht : Tendsto (fun t : ℝ ↦ t ^ (p - 1)) (𝓝 0) (𝓝 ((0 : ℝ) ^ (p - 1))) :=
            (Real.continuous_rpow_const (by linarith)).tendsto 0
          rw [Real.zero_rpow (by linarith : p - 1 ≠ 0)] at ht
          have hnorm_t : Tendsto (fun h : E ↦ ‖h‖) (𝓝 (0 : E)) (𝓝 (0 : ℝ)) := by
            simpa using (continuous_norm.tendsto (0 : E))
          exact ht.comp hnorm_t
        filter_upwards [hlim.eventually (gt_mem_nhds hc)] with h hh
        have hle : ‖g h - g 0 - (0 : E →L[ℝ] E) h‖ = ‖h‖ ^ (p - 1) * ‖h‖ := by
          simp only [g, zero_apply, sub_zero, norm_zero, Real.zero_rpow (by linarith : p - 1 ≠ 0),
            zero_smul, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg h) _)]
        rw [zero_add, hle]
        exact mul_le_mul_of_nonneg_right hh.le (norm_nonneg h)
      refine ⟨hg0.differentiableAt, ?_⟩
      rw [hg0.fderiv, norm_zero]
      have h1 : 0 ≤ ((p - 1) / τ₁) ^ (p - 1) :=
        Real.rpow_nonneg (div_nonneg (by linarith) hτ₁.le) _
      simpa [g] using h1
    · have hrpow : HasFDerivAt (fun y : E ↦ ‖y‖ ^ (p - 1))
          (((p - 1) * ‖x‖ ^ (p - 3)) • innerSL ℝ x) x := by
        convert TauCeti.hasFDerivAt_norm_rpow_of_ne (p - 1) hx using 2
        ring_nf
      have hid : HasFDerivAt (fun y : E ↦ y) (ContinuousLinearMap.id ℝ E) x := hasFDerivAt_id x
      have hg_deriv : HasFDerivAt g
          (‖x‖ ^ (p - 1) • ContinuousLinearMap.id ℝ E +
            (((p - 1) * ‖x‖ ^ (p - 3)) • innerSL ℝ x).smulRight x) x :=
        hrpow.smul hid
      refine ⟨hg_deriv.differentiableAt, ?_⟩
      rw [hg_deriv.fderiv]
      have hop : ‖‖x‖ ^ (p - 1) • ContinuousLinearMap.id ℝ E +
          (((p - 1) * ‖x‖ ^ (p - 3)) • innerSL ℝ x).smulRight x‖ ≤ p * ‖x‖ ^ (p - 1) := by
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
        simp only [add_apply, smul_apply, ContinuousLinearMap.coe_id', id_eq,
          ContinuousLinearMap.smulRight_apply, coe_innerSL_apply, smul_eq_mul]
        have htri := norm_add_le (‖x‖ ^ (p - 1) • v) ((((p - 1) * ‖x‖ ^ (p - 3)) * ⟪x, v⟫_ℝ) • x)
        have h1 : ‖‖x‖ ^ (p - 1) • v‖ = ‖x‖ ^ (p - 1) * ‖v‖ := by
          rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg x) _)]
        have h2 : ‖(((p - 1) * ‖x‖ ^ (p - 3)) * ⟪x, v⟫_ℝ) • x‖ ≤
            (p - 1) * ‖x‖ ^ (p - 1) * ‖v‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul,
            abs_of_nonneg (by linarith), abs_of_nonneg (Real.rpow_nonneg (norm_nonneg x) _)]
          have hcs := abs_real_inner_le_norm x v
          have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
          have hpow_eq : ‖x‖ ^ (p - 3) * ‖x‖ * ‖x‖ = ‖x‖ ^ (p - 1) := by
            calc ‖x‖ ^ (p - 3) * ‖x‖ * ‖x‖
                = ‖x‖ ^ (p - 3) * ‖x‖ ^ (1 : ℝ) * ‖x‖ ^ (1 : ℝ) := by simp [Real.rpow_one]
              _ = ‖x‖ ^ (p - 3 + 1 + 1) := by
                  rw [← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos]
              _ = ‖x‖ ^ (p - 1) := by congr 1; ring
          calc (p - 1) * ‖x‖ ^ (p - 3) * |⟪x, v⟫_ℝ| * ‖x‖
              ≤ (p - 1) * ‖x‖ ^ (p - 3) * (‖x‖ * ‖v‖) * ‖x‖ := by gcongr
            _ = (p - 1) * (‖x‖ ^ (p - 3) * ‖x‖ * ‖x‖) * ‖v‖ := by ring
            _ = (p - 1) * ‖x‖ ^ (p - 1) * ‖v‖ := by rw [hpow_eq]
        linarith
      have hgx_norm : ‖g x‖ = ‖x‖ ^ p := by
        have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
        dsimp only [g]
        rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hx_pos.le _)]
        calc ‖x‖ ^ (p - 1) * ‖x‖
            = ‖x‖ ^ (p - 1) * ‖x‖ ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = ‖x‖ ^ ((p - 1) + 1) := (Real.rpow_add hx_pos _ _).symm
          _ = ‖x‖ ^ p := by simp [sub_add_cancel]
      rw [hgx_norm]
      have hyoung : p * ‖x‖ ^ (p - 1) ≤ ((p - 1) / τ₁) ^ (p - 1) + τ₁ * ‖x‖ ^ p := by
        have hp0 : p ≠ 0 := by linarith
        have hp1 : p - 1 ≠ 0 := by linarith
        set q := p / (p - 1)
        have hconj : q.HolderConjugate p := by
          rw [Real.holderConjugate_iff]
          refine ⟨by dsimp only [q]; rw [one_lt_div (by linarith)]; linarith, ?_⟩
          dsimp only [q]
          field_simp [hp0, hp1]
          ring
        have hconj' : p.HolderConjugate q := hconj.symm
        set u := (p * ((p - 1) / τ₁) ^ (p - 1)) ^ (1 / p)
        set v := (q * τ₁ * ‖x‖ ^ p) ^ (1 / q)
        have hu : 0 ≤ u := by positivity
        have hv : 0 ≤ v := by positivity
        have hy := Real.young_inequality u v hconj'
        rw [abs_of_nonneg hu, abs_of_nonneg hv] at hy
        have hu_pow : u ^ p / p = ((p - 1) / τ₁) ^ (p - 1) := by
          dsimp only [u]
          rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hp0, Real.rpow_one,
            mul_div_cancel_left₀ _ hp0]
        have hv_pow : v ^ q / q = τ₁ * ‖x‖ ^ p := by
          dsimp only [v]
          have hq0 : q ≠ 0 := by dsimp only [q]; positivity
          rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hq0, Real.rpow_one,
            mul_assoc, mul_div_cancel_left₀ _ hq0]
        have huv : u * v = p * ‖x‖ ^ (p - 1) := by
          have h1q : 1 / q = (p - 1) / p := by
            dsimp only [q]; field_simp [hp0, hp1]
          have hu_eq : u = p ^ (1 / p) * ((p - 1) / τ₁) ^ ((p - 1) / p) := by
            dsimp only [u]
            rw [Real.mul_rpow (by linarith) (by positivity), ← Real.rpow_mul (by positivity)]
            congr 2; ring
          have hv_eq : v = (q * τ₁) ^ ((p - 1) / p) * ‖x‖ ^ (p - 1) := by
            dsimp only [v]
            rw [Real.mul_rpow (by positivity) (by positivity), h1q,
              ← Real.rpow_mul (norm_nonneg x)]
            congr 2
            field_simp [hp0]
          have hmid : ((p - 1) / τ₁) ^ ((p - 1) / p) * (q * τ₁) ^ ((p - 1) / p) =
              p ^ ((p - 1) / p) := by
            rw [← Real.mul_rpow (by positivity) (by positivity)]
            congr 1
            dsimp only [q]
            field_simp [hp1, hτ₁.ne']
          have hp_split : p ^ (1 / p) * p ^ ((p - 1) / p) = p := by
            rw [← Real.rpow_add (by linarith)]
            have hexp : 1 / p + (p - 1) / p = 1 := by field_simp [hp0]; ring
            rw [hexp, Real.rpow_one]
          calc u * v = p ^ (1 / p) *
                (((p - 1) / τ₁) ^ ((p - 1) / p) * (q * τ₁) ^ ((p - 1) / p)) * ‖x‖ ^ (p - 1) := by
                rw [hu_eq, hv_eq]; ring
            _ = p ^ (1 / p) * p ^ ((p - 1) / p) * ‖x‖ ^ (p - 1) := by rw [hmid]
            _ = p * ‖x‖ ^ (p - 1) := by rw [hp_split]
        linarith
      exact hop.trans hyoung
  exact ⟨hgrad_f, hdiff_g_and_bound.1, hdiff_g_and_bound.2⟩

/-- Continuous differentiability (`ContDiff ℝ 1`) of `w ↦ ‖w‖ ^ (p - 1) • w` for `p > 1` on any
real inner product space. -/
theorem contDiff_rpow_smul_self {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] {p : ℝ} (hp : 1 < p) :
    ContDiff ℝ 1 (fun w : W ↦ ‖w‖ ^ (p - 1) • w) := by
  refine contDiff_one_iff_fderiv.mpr ⟨fun w ↦ (norm_fderiv_grad_rpow_le hp one_pos w).2.1, ?_⟩
  rw [continuous_iff_continuousAt]
  intro w₀
  rcases eq_or_ne w₀ 0 with rfl | hw₀
  · rw [Metric.continuousAt_iff]
    intro ε hε
    have hlim : Tendsto (fun w : W ↦ p * ‖w‖ ^ (p - 1)) (𝓝 0) (𝓝 0) := by
      have ht : Tendsto (fun t : ℝ ↦ p * t ^ (p - 1)) (𝓝 0) (𝓝 (p * (0 : ℝ) ^ (p - 1))) :=
        tendsto_const_nhds.mul ((Real.continuous_rpow_const (by linarith)).tendsto 0)
      rw [Real.zero_rpow (by linarith : p - 1 ≠ 0), mul_zero] at ht
      exact ht.comp (by simpa using continuous_norm.tendsto (0 : W))
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.tendsto_nhds_nhds.mp hlim ε hε
    refine ⟨δ, hδ_pos, fun w hw ↦ ?_⟩
    have hg0 : HasFDerivAt (fun y : W ↦ ‖y‖ ^ (p - 1) • y) (0 : W →L[ℝ] W) (0 : W) := by
      rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
      intro c hc
      have hlim0 : Tendsto (fun h : W ↦ ‖h‖ ^ (p - 1)) (𝓝 0) (𝓝 0) := by
        have ht : Tendsto (fun t : ℝ ↦ t ^ (p - 1)) (𝓝 0) (𝓝 ((0 : ℝ) ^ (p - 1))) :=
          (Real.continuous_rpow_const (by linarith)).tendsto 0
        rw [Real.zero_rpow (by linarith : p - 1 ≠ 0)] at ht
        exact ht.comp (by simpa using continuous_norm.tendsto (0 : W))
      filter_upwards [hlim0.eventually (gt_mem_nhds hc)] with h hh
      rw [zero_add, zero_apply, sub_zero, norm_zero,
        Real.zero_rpow (by linarith : p - 1 ≠ 0), zero_smul, sub_zero, norm_smul,
        Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      exact mul_le_mul_of_nonneg_right hh.le (norm_nonneg h)
    rw [dist_eq_norm, hg0.fderiv, sub_zero]
    rcases eq_or_ne w 0 with rfl | hw_ne
    · simpa [hg0.fderiv] using hε
    · have hnorm_le : ‖fderiv ℝ (fun y : W ↦ ‖y‖ ^ (p - 1) • y) w‖ ≤ p * ‖w‖ ^ (p - 1) := by
        have hrpow : HasFDerivAt (fun y : W ↦ ‖y‖ ^ (p - 1))
            (((p - 1) * ‖w‖ ^ (p - 3)) • innerSL ℝ w) w := by
          convert TauCeti.hasFDerivAt_norm_rpow_of_ne (p - 1) hw_ne using 2; ring_nf
        have hg_d := hrpow.smul (hasFDerivAt_id w)
        change HasFDerivAt (fun y : W ↦ ‖y‖ ^ (p - 1) • y) _ w at hg_d
        rw [hg_d.fderiv]
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
        simp only [add_apply, smul_apply, ContinuousLinearMap.coe_id', id_eq,
          ContinuousLinearMap.smulRight_apply, coe_innerSL_apply, smul_eq_mul]
        have htri := norm_add_le (‖w‖ ^ (p - 1) • v)
          ((((p - 1) * ‖w‖ ^ (p - 3)) * ⟪w, v⟫_ℝ) • w)
        have h1 : ‖‖w‖ ^ (p - 1) • v‖ = ‖w‖ ^ (p - 1) * ‖v‖ := by
          rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg w) _)]
        have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
        have hpow_eq : ‖w‖ ^ (p - 3) * ‖w‖ * ‖w‖ = ‖w‖ ^ (p - 1) := by
          calc ‖w‖ ^ (p - 3) * ‖w‖ * ‖w‖
              = ‖w‖ ^ (p - 3) * ‖w‖ ^ (1 : ℝ) * ‖w‖ ^ (1 : ℝ) := by simp [Real.rpow_one]
            _ = ‖w‖ ^ ((p - 3) + 1 + 1) := by
                rw [← Real.rpow_add hw_pos, ← Real.rpow_add hw_pos]
            _ = ‖w‖ ^ (p - 1) := by congr 1; ring
        have h2 : ‖(((p - 1) * ‖w‖ ^ (p - 3)) * ⟪w, v⟫_ℝ) • w‖ ≤
            (p - 1) * ‖w‖ ^ (p - 1) * ‖v‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by linarith),
            abs_of_nonneg (Real.rpow_nonneg hw_pos.le _)]
          calc (p - 1) * ‖w‖ ^ (p - 3) * |⟪w, v⟫_ℝ| * ‖w‖
              ≤ (p - 1) * ‖w‖ ^ (p - 3) * (‖w‖ * ‖v‖) * ‖w‖ := by
                gcongr; exact abs_real_inner_le_norm w v
            _ = (p - 1) * (‖w‖ ^ (p - 3) * ‖w‖ * ‖w‖) * ‖v‖ := by ring
            _ = (p - 1) * ‖w‖ ^ (p - 1) * ‖v‖ := by rw [hpow_eq]
        linarith
      have hd := hδ hw
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hd
      exact hnorm_le.trans_lt hd
  · have hfd_eq : (fderiv ℝ (fun y : W ↦ ‖y‖ ^ (p - 1) • y)) =ᶠ[𝓝 w₀]
        (fun w ↦ ‖w‖ ^ (p - 1) • ContinuousLinearMap.id ℝ W +
          (((p - 1) * ‖w‖ ^ (p - 3)) • innerSL ℝ w).smulRight w) := by
      filter_upwards [eventually_ne_nhds hw₀] with w hw
      have hrpow : HasFDerivAt (fun y : W ↦ ‖y‖ ^ (p - 1))
          (((p - 1) * ‖w‖ ^ (p - 3)) • innerSL ℝ w) w := by
        convert TauCeti.hasFDerivAt_norm_rpow_of_ne (p - 1) hw using 2; ring_nf
      exact (hrpow.smul (hasFDerivAt_id w)).fderiv
    refine ContinuousAt.congr ?_ hfd_eq.symm
    have hnorm_c : ContinuousAt (norm : W → ℝ) w₀ := continuous_norm.continuousAt
    have hnorm_ne : ‖w₀‖ ≠ 0 := norm_ne_zero_iff.mpr hw₀
    have hc1 : ContinuousAt (fun w : W ↦ ‖w‖ ^ (p - 1)) w₀ :=
      (Real.continuousAt_rpow_const ‖w₀‖ (p - 1) (Or.inl hnorm_ne)).comp hnorm_c
    have hc2 : ContinuousAt (fun w : W ↦ (p - 1) * ‖w‖ ^ (p - 3)) w₀ :=
      continuousAt_const.mul
        ((Real.continuousAt_rpow_const ‖w₀‖ (p - 3) (Or.inl hnorm_ne)).comp hnorm_c)
    have hc3 : ContinuousAt (fun w : W ↦ ((p - 1) * ‖w‖ ^ (p - 3)) • innerSL ℝ w) w₀ :=
      hc2.smul ((innerSL ℝ : W →L[ℝ] StrongDual ℝ W).continuous.continuousAt)
    have hc_prod : ContinuousAt (fun w : W ↦
        (((p - 1) * ‖w‖ ^ (p - 3)) • innerSL ℝ w, w)) w₀ :=
      hc3.prodMk continuousAt_id
    have hc4 : ContinuousAt (fun w : W ↦
        (((p - 1) * ‖w‖ ^ (p - 3)) • innerSL ℝ w).smulRight w) w₀ :=
      (ContinuousLinearMap.smulRightL ℝ W W).continuous₂.continuousAt.comp hc_prod
    exact (hc1.smul continuousAt_const).add hc4

/-- Appendix B, Lemma B.9 (`\eqref{eq:holder_1}` left inequality): for `x : ι → ℝ`
and `0 < r ≤ q`, `‖x‖_q ≤ ‖x‖_r`. -/
theorem lpNorm_le_of_lt {ι : Type*} [Fintype ι] (x : ι → ℝ) {r q : ℝ} (hr : 0 < r) (hq : r ≤ q) :
    (∑ i : ι, |x i| ^ q) ^ (1 / q) ≤ (∑ i : ι, |x i| ^ r) ^ (1 / r) := by
  have hq_pos : 0 < q := lt_of_lt_of_le hr hq
  by_cases hzero : ∀ i : ι, x i = 0
  · simp only [hzero, abs_zero, Real.zero_rpow hq_pos.ne', Real.zero_rpow hr.ne',
      Finset.sum_const_zero, Real.zero_rpow (one_div_pos.mpr hq_pos).ne',
      Real.zero_rpow (one_div_pos.mpr hr).ne', le_refl]
  · push Not at hzero
    obtain ⟨i₀, hi₀⟩ := hzero
    set S : ℝ := (∑ i : ι, |x i| ^ r) ^ (1 / r)
    have hS_pos : 0 < S := by
      have hterm : 0 < |x i₀| ^ r := Real.rpow_pos_of_pos (abs_pos.mpr hi₀) r
      have hsum_pos : 0 < ∑ i : ι, |x i| ^ r :=
        Finset.sum_pos' (fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) r) ⟨i₀, Finset.mem_univ _, hterm⟩
      exact Real.rpow_pos_of_pos hsum_pos _
    have hterm_le : ∀ i : ι, (|x i| / S) ^ q ≤ (|x i| / S) ^ r := fun i ↦ by
      have hxi_le_S : |x i| ≤ S := by
        have hpow : |x i| ^ r ≤ ∑ j : ι, |x j| ^ r :=
          Finset.single_le_sum (fun j _ ↦ Real.rpow_nonneg (abs_nonneg _) r) (Finset.mem_univ i)
        calc |x i| = (|x i| ^ r) ^ (1 / r) := by
              rw [← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel hr.ne', Real.rpow_one]
          _ ≤ S := Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg _) r) hpow (by positivity)
      have hdiv_le : |x i| / S ≤ 1 := div_le_one_of_le₀ hxi_le_S hS_pos.le
      exact Real.rpow_le_rpow_of_exponent_ge' (div_nonneg (abs_nonneg _) hS_pos.le) hdiv_le hr.le hq
    have hsum_le : ∑ i : ι, (|x i| / S) ^ q ≤ 1 := by
      have h1 : ∑ i : ι, (|x i| / S) ^ q ≤ ∑ i : ι, (|x i| / S) ^ r :=
        Finset.sum_le_sum fun i _ ↦ hterm_le i
      have h2 : ∑ i : ι, (|x i| / S) ^ r = 1 := by
        have hrew : ∀ i : ι, (|x i| / S) ^ r = |x i| ^ r / S ^ r := fun i ↦
          Real.div_rpow (abs_nonneg _) hS_pos.le r
        simp_rw [hrew, ← Finset.sum_div]
        have hSr : S ^ r = ∑ i : ι, |x i| ^ r := by
          dsimp only [S]
          rw [← Real.rpow_mul (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) r),
            one_div_mul_cancel hr.ne', Real.rpow_one]
        rw [hSr, div_self]
        exact (Finset.sum_pos' (fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) r)
          ⟨i₀, Finset.mem_univ _, Real.rpow_pos_of_pos (abs_pos.mpr hi₀) r⟩).ne'
      linarith
    have hsum_rew : ∑ i : ι, |x i| ^ q / S ^ q ≤ 1 := by
      simpa only [Real.div_rpow (abs_nonneg _) hS_pos.le q] using hsum_le
    rw [← Finset.sum_div, div_le_one (Real.rpow_pos_of_pos hS_pos q)] at hsum_rew
    calc (∑ i : ι, |x i| ^ q) ^ (1 / q) ≤ (S ^ q) ^ (1 / q) :=
          Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) q)
            hsum_rew (by positivity)
      _ = S := by rw [← Real.rpow_mul hS_pos.le, mul_one_div_cancel hq_pos.ne', Real.rpow_one]

/-- Appendix B, Lemma B.9 (`\eqref{eq:holder_1}` right inequality): for `x : ι → ℝ` and
`0 < r ≤ q`, `‖x‖_r ≤ (Fintype.card ι) ^ (1 / r - 1 / q) * ‖x‖_q`. -/
theorem lpNorm_le_card_mul_of_lt {ι : Type*} [Fintype ι] (x : ι → ℝ) {r q : ℝ} (hr : 0 < r)
    (hq : r ≤ q) :
    (∑ i : ι, |x i| ^ r) ^ (1 / r) ≤
      (Fintype.card ι : ℝ) ^ (1 / r - 1 / q) * (∑ i : ι, |x i| ^ q) ^ (1 / q) := by
  rcases eq_or_lt_of_le hq with rfl | hlt
  · simp [sub_self]
  · set p₁ := q / r
    set p₂ := q / (q - r)
    have hp₁_gt : 1 < p₁ := (one_lt_div hr).mpr hlt
    have hq_pos : 0 < q := hr.trans hlt
    have hconj : p₁.HolderConjugate p₂ := by
      rw [Real.holderConjugate_iff]
      refine ⟨hp₁_gt, ?_⟩
      dsimp only [p₁, p₂]
      field_simp [hr.ne', hq_pos.ne', (sub_pos.mpr hlt).ne']
      ring
    have hholder := Real.inner_le_Lp_mul_Lq Finset.univ (f := fun i ↦ |x i| ^ r)
      (g := fun _ : ι ↦ (1 : ℝ)) hconj
    have hlhs : ∑ i : ι, |x i| ^ r * (1 : ℝ) = ∑ i : ι, |x i| ^ r := by simp
    have hf_eq : (∑ i : ι, |(|x i| ^ r)| ^ p₁) ^ (1 / p₁) =
        (∑ i : ι, |x i| ^ q) ^ (r / q) := by
      have h1 : ∀ i : ι, |(|x i| ^ r)| ^ p₁ = |x i| ^ q := fun i ↦ by
        rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
          ← Real.rpow_mul (abs_nonneg _)]
        congr 1
        dsimp only [p₁]
        field_simp [hr.ne']
      simp_rw [h1, show (1 : ℝ) / p₁ = r / q by dsimp only [p₁]; rw [one_div_div]]
    have hg_eq : (∑ _i : ι, |(1 : ℝ)| ^ p₂) ^ (1 / p₂) =
        (Fintype.card ι : ℝ) ^ ((q - r) / q) := by
      simp [p₂]
    rw [hlhs, hf_eq, hg_eq] at hholder
    have hpow := Real.rpow_le_rpow (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) r)
      hholder (one_div_pos.mpr hr).le
    have hbase_nn : 0 ≤ (∑ i : ι, |x i| ^ q) ^ (r / q) :=
      Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _
    have hcard_nn : 0 ≤ (Fintype.card ι : ℝ) ^ ((q - r) / q) :=
      Real.rpow_nonneg (Nat.cast_nonneg _) _
    rw [Real.mul_rpow hbase_nn hcard_nn,
      ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
      ← Real.rpow_mul (Nat.cast_nonneg _)] at hpow
    have hexp1 : r / q * (1 / r) = 1 / q := by field_simp [hr.ne', hq_pos.ne']
    have hexp2 : (q - r) / q * (1 / r) = 1 / r - 1 / q := by
      field_simp [hr.ne', hq_pos.ne']
    rw [hexp1, hexp2] at hpow
    linarith [mul_comm ((∑ i : ι, |x i| ^ q) ^ (1 / q)) ((Fintype.card ι : ℝ) ^ (1 / r - 1 / q))]

/-- Appendix B, Lemma B.9 (`\eqref{eq:holder_2}`): for `a, b ≥ 0` and `0 < r < q`,
`(a ^ q + b ^ q) ^ (1 / q) ≤ (a ^ r + b ^ r) ^ (1 / r)`. -/
theorem rpow_add_rpow_le_of_lt {a b r q : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 0 < r)
    (hq : r ≤ q) :
    (a ^ q + b ^ q) ^ (1 / q) ≤ (a ^ r + b ^ r) ^ (1 / r) := by
  have h := lpNorm_le_of_lt ![a, b] hr hq
  simpa [Fin.sum_univ_two, abs_of_nonneg ha, abs_of_nonneg hb] using h

/-- Appendix B, Lemma B.9 (`\eqref{eq:holder_3}`): for `a, b ≥ 0` and `0 < r < q`,
`(a ^ r + b ^ r) ^ (1 / r) ≤ 2 ^ (1 / r - 1 / q) * (a ^ q + b ^ q) ^ (1 / q)`. -/
theorem rpow_add_rpow_le_two_mul_of_lt {a b r q : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 0 < r)
    (hq : r ≤ q) :
    (a ^ r + b ^ r) ^ (1 / r) ≤ 2 ^ (1 / r - 1 / q) * (a ^ q + b ^ q) ^ (1 / q) := by
  have h := lpNorm_le_card_mul_of_lt ![a, b] hr hq
  simpa [Fin.sum_univ_two, Fintype.card_fin, abs_of_nonneg ha, abs_of_nonneg hb] using h

end TechnicalLemmas

end Papers.arxiv_2510_22421
