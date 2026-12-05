module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xavier Gonzalez, Leo Kozachkov, David M. Zoltowski, Kenneth L. Clarkson, and Scott W. Linderman,
"Predictability Enables Parallelization of Nonlinear State Space Models", arXiv:2508.16817
(2026-02-07 source snapshot), https://arxiv.org/abs/2508.16817. Original paper copyright (c)
2025-2026 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Semiseparable
public import PaperLib.NumericalAnalysis.LinearAlgebra.SemiseparableExt
public import PaperLib.Optimization.FirstOrder.PolyakLojasiewiczSGD
public import Mathlib.Logic.Equiv.Fin.Basic
public import Papers.arxiv_2508_16817.Conditioning

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Pi
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# SSM Regularity, Polyak--Łojasiewicz Bridges, and Conditioning Corollaries

Formalization of canonical `Optimization.IsPolyakLojasiewiczOn` bridges (Proposition 1),
elementwise bounded-derivative activation regularity (Appendix B), time-varying metric
conditioning, asymptotic PL flatness, burn-in overshoot corollaries (Section 3 and Appendix C,
Remark 3), and the Mamba2 / $D$-semiseparable structure of `(jacMatrix J)⁻¹` (Appendix C) of
`arXiv:2508.16817` (`arXiv:2508.16817`, 2026-02-07 source snapshot).

## Main declarations

- **`Optimization.IsPolyakLojasiewiczOn` bridges**:
  `generalSumOfSquares_isPolyakLojasiewiczOn`, `merit_isPolyakLojasiewiczOn`,
  `meritPLConst_pos_of_bounded_spectral_norm`.
- **Elementwise bounded-derivative activations**: `elementwiseActStep`,
  `elementwiseActStep_def`, `elementwiseActStep_apply`, `hasFDerivAt_elementwiseActStep`,
  `norm_fderiv_elementwiseActStep_le`, `meritPLConst_pos_of_elementwiseActStep`.
- **Conditioning, flatness, and burn-in corollaries**:
  `l2_opNorm_jacMatrix_inv_le_timeVaryingMetric_cond`,
  `sqrt_meritPLConst_ge_of_lleRegularity_neg`, `tendsto_lle_lower_bound_of_neg`,
  `norm_residual_sq_eq_of_zero_tail_residual`, `norm_chainProd_lt_one_of_burnIn`,
  `tendsto_burnIn_exp_decay`.
- **Mamba2 / $D$-semiseparable inverse Jacobian structure (Appendix C)**:
  `exists_submatrix_jacMatrix_inv_eq_mul`, `rank_submatrix_jacMatrix_inv_le`,
  `reindex_jacMatrix_inv_diag`, `isStrictlyUpperSemiseparable_jacMatrix_inv`,
  `isStrictlyLowerSemiseparable_jacMatrix_inv`, `isOffDiagSemiseparable_jacMatrix_inv`,
  `isDiagPlusSemiseparable_jacMatrix_inv`, `rank_submatrix_strictLower_jacMatrix_inv_le`,
  `isDiagPlusSemiseparable_residualJacobian_inv`, `mamba2_semiseparable_witness`.

## Formalization notes

None.
-/

public section

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator InnerProductSpace

namespace Papers.arxiv_2508_16817

/-! ### Section 1: Canonical `Optimization.IsPolyakLojasiewiczOn` Bridges -/

section PLBridges

/-- **Nonlinear sum-of-squares bridge to `Optimization.IsPolyakLojasiewiczOn`**: when
`r sStar = 0`, `r` is differentiable on nonempty `S`, and the infimum `μ` of squared minimum
singular values of `(jac s)ᵀ` on `S` is strictly positive, `(1 / 2) * ‖r s‖ ^ 2` satisfies
`Optimization.IsPolyakLojasiewiczOn μ 0 S`. -/
theorem generalSumOfSquares_isPolyakLojasiewiczOn {N M : ℕ}
    (r : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M))
    (S : Set (EuclideanSpace ℝ (Fin N))) (hS : S.Nonempty)
    (sStar : EuclideanSpace ℝ (Fin N)) (hsStar : r sStar = 0)
    (hr : ∀ s ∈ S, DifferentiableAt ℝ r s)
    (hμ : 0 < sInf
      { (Matrix.toEuclideanLin.symm (fderiv ℝ r s).toLinearMap)ᵀ.minSingularValue ^ 2 |
        s ∈ S }) :
    let jac : EuclideanSpace ℝ (Fin N) → Matrix (Fin M) (Fin N) ℝ :=
      fun s ↦ Matrix.toEuclideanLin.symm (fderiv ℝ r s : _ →ₗ[ℝ] _)
    let μ : ℝ := sInf { (jac s)ᵀ.minSingularValue ^ 2 | s ∈ S }
    Optimization.IsPolyakLojasiewiczOn μ 0 S
      (fun s ↦ (1 / 2 : ℝ) * ‖r s‖ ^ 2)
      (fun s ↦ (jac s)ᵀ.toEuclideanLin (r s)) := by
  intro jac μ
  have hpl := (isPLOn_iff).mp (generalSumOfSquares_isPLOn r S hS sStar hsStar hr)
  refine (Optimization.isPolyakLojasiewiczOn_iff).mpr ⟨hμ, fun s hs ↦ ⟨by positivity, ?_⟩⟩
  have hle := (hpl.2 s hs).2
  rw [hsStar, norm_zero, zero_pow two_ne_zero, mul_zero, sub_zero] at hle
  linarith

variable {T D : ℕ}

/-- **Bridge to canonical `Optimization.IsPolyakLojasiewiczOn`**: under `S.Nonempty`,
`0 < meritPLConst f S`, and differentiability of each `f t` at `prevState s₀ s t` on `S`,
`merit f s₀` satisfies `Optimization.IsPolyakLojasiewiczOn (meritPLConst f S) 0 S`. -/
theorem merit_isPolyakLojasiewiczOn
    (f : Fin T → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (s₀ : EuclideanSpace ℝ (Fin D)) (S : Set (EuclideanSpace ℝ (Fin T × Fin D)))
    (hS : S.Nonempty) (hμ : 0 < meritPLConst f S)
    (hf : ∀ s ∈ S, ∀ t : Fin T, DifferentiableAt ℝ (f t) (prevState s₀ s t)) :
    Optimization.IsPolyakLojasiewiczOn (meritPLConst f S) 0 S (merit f s₀)
      (fun s ↦ (residualJacobian f s)ᵀ.toEuclideanLin (residual f s₀ s)) := by
  have hpl := (isPLOn_iff).mp (merit_isPLOn f s₀ S hS hf)
  refine (Optimization.isPolyakLojasiewiczOn_iff).mpr ⟨hμ, fun s hs ↦ ⟨merit_nonneg f s₀ s, ?_⟩⟩
  have hle := (hpl.2 s hs).2
  rw [merit_trueTrajectory, sub_zero] at hle
  linarith

/-- **Strict positivity of `meritPLConst` under uniform step-Jacobian norm bounds**:
when `0 < T`, `0 < D`, `S.Nonempty`, and `‖stepJacobian f t (prevState 0 s t)‖ ≤ ρ` for all
`0 < t.val` and `s ∈ S`, we have `0 < meritPLConst f S`. -/
theorem meritPLConst_pos_of_bounded_spectral_norm
    (f : Fin T → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (S : Set (EuclideanSpace ℝ (Fin T × Fin D)))
    (hT : 0 < T) (hD : 0 < D) (hS : S.Nonempty) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hstep : ∀ (t : Fin T) (s : EuclideanSpace ℝ (Fin T × Fin D)),
      0 < t.val → s ∈ S → ‖stepJacobian f t (prevState 0 s t)‖ ≤ ρ) :
    0 < meritPLConst f S := by
  obtain ⟨hne_bnd, heq_bnd⟩ :=
    sqrt_meritPLConst_lower_of_bounded_spectral_norm f S hT hD hS hρ hstep
  have hsqrt_pos : 0 < Real.sqrt (meritPLConst f S) := by
    by_cases hρ1 : ρ = 1
    · have hpos : 0 < 1 / (T : ℝ) := by positivity
      exact hpos.trans_le (heq_bnd hρ1)
    · have hsum_ge : 1 ≤ (ρ ^ T - 1) / (ρ - 1) := by
        rw [← geom_sum_eq hρ1 T]
        simpa only [pow_zero] using Finset.single_le_sum (f := fun j ↦ ρ ^ j)
          (fun j _ ↦ pow_nonneg hρ j) (Finset.mem_range.mpr hT)
      have hpos : 0 < (ρ - 1) / (ρ ^ T - 1) := by
        rw [← inv_div]
        exact inv_pos.mpr (zero_lt_one.trans_le hsum_ge)
      exact hpos.trans_le (hne_bnd hρ1)
  exact Real.sqrt_pos.mp hsqrt_pos

end PLBridges

/-! ### Section 2: Elementwise Bounded-Derivative Activations -/

section ElementwiseActivation

/-- One-step nonlinear transition `s ↦ φ(W s + u)` with elementwise scalar activation `φ`. -/
@[expose] noncomputable def elementwiseActStep {D : ℕ} (φ : ℝ → ℝ) (W : Matrix (Fin D) (Fin D) ℝ)
    (u s : EuclideanSpace ℝ (Fin D)) : EuclideanSpace ℝ (Fin D) :=
  WithLp.toLp 2 fun i ↦ φ ((Matrix.toEuclideanCLM (𝕜 := ℝ) W s + u) i)

/-- Definitional expansion of `Papers.arxiv_2508_16817.elementwiseActStep`. -/
theorem elementwiseActStep_def {D : ℕ} (φ : ℝ → ℝ) (W : Matrix (Fin D) (Fin D) ℝ)
    (u s : EuclideanSpace ℝ (Fin D)) :
    elementwiseActStep φ W u s =
      WithLp.toLp 2 fun i ↦ φ ((Matrix.toEuclideanCLM (𝕜 := ℝ) W s + u) i) := rfl

@[simp, grind =]
theorem elementwiseActStep_apply {D : ℕ} (φ : ℝ → ℝ) (W : Matrix (Fin D) (Fin D) ℝ)
    (u s : EuclideanSpace ℝ (Fin D)) (i : Fin D) :
    elementwiseActStep φ W u s i = φ ((Matrix.toEuclideanCLM (𝕜 := ℝ) W s + u) i) := rfl

private lemma hasFDerivAt_elementwiseMap {D : ℕ} (φ : ℝ → ℝ) (z : EuclideanSpace ℝ (Fin D))
    (hφ : ∀ i : Fin D, DifferentiableAt ℝ φ (z i)) :
    HasFDerivAt (fun x : EuclideanSpace ℝ (Fin D) ↦ WithLp.toLp 2 fun i ↦ φ (x i))
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal (fun i ↦ deriv φ (z i)))) z := by
  let e : EuclideanSpace ℝ (Fin D) ≃L[ℝ] (Fin D → ℝ) :=
    PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin D ↦ ℝ)
  let eCLM : EuclideanSpace ℝ (Fin D) →L[ℝ] (Fin D → ℝ) := e.toContinuousLinearMap
  have hcoord : ∀ i : Fin D, HasFDerivAt (fun x : EuclideanSpace ℝ (Fin D) ↦ φ (x i))
      (deriv φ (z i) •
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin D ↦ ℝ) i).comp eCLM)) z := by
    intro i
    exact (hφ i).hasDerivAt.comp_hasFDerivAt z
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin D ↦ ℝ) i).comp eCLM).hasFDerivAt
  have hcomp := e.symm.toContinuousLinearMap.hasFDerivAt.comp z (hasFDerivAt_pi.mpr hcoord)
  have hderiv_eq :
      e.symm.toContinuousLinearMap.comp
          (ContinuousLinearMap.pi fun i ↦
            deriv φ (z i) •
              ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin D ↦ ℝ) i).comp eCLM)) =
        Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal (fun i ↦ deriv φ (z i))) := by
    ext x i
    simp [e, eCLM, Matrix.mulVec_diagonal]
  rwa [hderiv_eq] at hcomp

/-- Fréchet derivative of `elementwiseActStep φ W u` at `s` when `φ` is differentiable at every
coordinate of `W s + u`. -/
theorem hasFDerivAt_elementwiseActStep {D : ℕ} (φ : ℝ → ℝ) (W : Matrix (Fin D) (Fin D) ℝ)
    (u s : EuclideanSpace ℝ (Fin D))
    (hφ : ∀ i : Fin D, DifferentiableAt ℝ φ ((Matrix.toEuclideanCLM (𝕜 := ℝ) W s + u) i)) :
    HasFDerivAt (elementwiseActStep φ W u)
      (Matrix.toEuclideanCLM (𝕜 := ℝ)
        (Matrix.diagonal (fun i ↦ deriv φ ((Matrix.toEuclideanCLM (𝕜 := ℝ) W s + u) i)) * W))
      s := by
  have haff := ((Matrix.toEuclideanCLM (𝕜 := ℝ) W).hasFDerivAt (x := s)).add_const u
  have hcomp := (hasFDerivAt_elementwiseMap φ (Matrix.toEuclideanCLM (𝕜 := ℝ) W s + u) hφ).comp
    s haff
  rw [← ContinuousLinearMap.mul_def, ← map_mul] at hcomp
  exact hcomp

/-- Spectral operator-norm bound `‖fderiv ℝ (elementwiseActStep φ W u) s‖ ≤ B * ‖W‖` for any
globally differentiable scalar activation `φ` with `|deriv φ z| ≤ B`. -/
theorem norm_fderiv_elementwiseActStep_le {D : ℕ} (φ : ℝ → ℝ) (W : Matrix (Fin D) (Fin D) ℝ)
    (u s : EuclideanSpace ℝ (Fin D)) {B : ℝ} (hB : 0 ≤ B)
    (hφ : ∀ z : ℝ, DifferentiableAt ℝ φ z ∧ |deriv φ z| ≤ B) :
    ‖fderiv ℝ (elementwiseActStep φ W u) s‖ ≤ B * ‖W‖ := by
  let z : EuclideanSpace ℝ (Fin D) := Matrix.toEuclideanCLM (𝕜 := ℝ) W s + u
  have hfderiv := (hasFDerivAt_elementwiseActStep φ W u s fun i ↦ (hφ (z i)).1).fderiv
  rw [hfderiv, Matrix.l2_opNorm_toEuclideanCLM]
  have hdiag : ‖Matrix.diagonal (fun i ↦ deriv φ (z i))‖ ≤ B := by
    rw [Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg hB]
    exact fun i ↦ by simpa only [Real.norm_eq_abs] using (hφ (z i)).2
  exact (Matrix.l2_opNorm_mul _ W).trans (mul_le_mul_of_nonneg_right hdiag (norm_nonneg W))

/-- **Positive PL constant for elementwise bounded-derivative SSMs**: if `0 < T`, `0 < D`,
each `φ t` is globally differentiable with `|deriv (φ t) z| ≤ B`, and `‖W t‖ ≤ M`, then
`0 < meritPLConst (fun t ↦ elementwiseActStep (φ t) (W t) (u t)) Set.univ`. -/
theorem meritPLConst_pos_of_elementwiseActStep {T D : ℕ} (hT : 0 < T) (hD : 0 < D)
    {B M : ℝ} (hB : 0 ≤ B) (hM : 0 ≤ M)
    (φ : Fin T → ℝ → ℝ) (W : Fin T → Matrix (Fin D) (Fin D) ℝ)
    (u : Fin T → EuclideanSpace ℝ (Fin D))
    (hφ : ∀ t z, DifferentiableAt ℝ (φ t) z ∧ |deriv (φ t) z| ≤ B)
    (hW : ∀ t, ‖W t‖ ≤ M) :
    let f : Fin T → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) :=
      fun t ↦ elementwiseActStep (φ t) (W t) (u t)
    0 < meritPLConst f Set.univ := by
  intro f
  refine meritPLConst_pos_of_bounded_spectral_norm f Set.univ hT hD Set.univ_nonempty
    (mul_nonneg hB hM) fun t s _ _ ↦ ?_
  rw [← Matrix.l2_opNorm_toEuclideanCLM, toEuclideanCLM_stepJacobian]
  exact (norm_fderiv_elementwiseActStep_le (φ t) (W t) (u t) (prevState 0 s t) hB (hφ t)).trans
    (mul_le_mul_of_nonneg_left (hW t) hB)

end ElementwiseActivation

/-! ### Section 3: Conditioning, Flatness, and Burn-In Corollaries -/

section ConditioningCorollaries

variable {T D : ℕ}

/-- **Condition-number form of the time-varying metric inverse Jacobian bound**: under
positive-definite metrics `M : Fin T → Matrix (Fin D) (Fin D) ℝ`,
`‖(jacMatrix J)⁻¹‖ ≤ Real.sqrt (blockDiagMatrix M).l2CondNumber * ∑ j ∈ Finset.range T, g_M j`. -/
theorem l2_opNorm_jacMatrix_inv_le_timeVaryingMetric_cond
    (J : Fin T → Matrix (Fin D) (Fin D) ℝ) (M : Fin T → Matrix (Fin D) (Fin D) ℝ)
    (hM : ∀ t : Fin T, (M t).PosDef) (g_M : ℕ → ℝ)
    (hchain : ∀ (t k : ℕ) (ht : t < T), k ≤ t →
      ‖CFC.sqrt (M ⟨t, ht⟩) * chainProd J t k * (CFC.sqrt (M ⟨t - k, by omega⟩))⁻¹‖ ≤ g_M k) :
    ‖(jacMatrix J)⁻¹‖ ≤
      Real.sqrt (blockDiagMatrix M).l2CondNumber * ∑ j ∈ Finset.range T, g_M j := by
  simpa only [l2_opNorm_sqrt_inv_mul_sqrt_eq_sqrt_l2CondNumber M hM] using
    l2_opNorm_jacMatrix_inv_le_timeVaryingMetric J M hM g_M hchain

/-- **Horizon-independent PL lower bound for negative LLE (`lam < 0`)**: under `0 < T`, `0 < D`,
nonempty `S`, `lam < 0`, and `HasLLERegularityOn f S a b lam`, we have
`0 < (1 - Real.exp lam) / a ≤ Real.sqrt (meritPLConst f S)`. -/
theorem sqrt_meritPLConst_ge_of_lleRegularity_neg
    (f : Fin T → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (S : Set (EuclideanSpace ℝ (Fin T × Fin D)))
    (hT : 0 < T) (hD : 0 < D) (hS : S.Nonempty)
    {a b lam : ℝ} (hlam : lam < 0) (hlle : HasLLERegularityOn f S a b lam) :
    0 < (1 - Real.exp lam) / a ∧ (1 - Real.exp lam) / a ≤ Real.sqrt (meritPLConst f S) := by
  obtain ⟨ha, -, -, -⟩ := (hasLLERegularityOn_iff).mp hlle
  have ha_pos : 0 < a := zero_lt_one.trans_le ha
  have hnum_pos : 0 < 1 - Real.exp lam := sub_pos.mpr (Real.exp_lt_one_iff.mpr hlam)
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hden_pos : 0 < 1 - Real.exp (lam * T) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos hlam hT_pos))
  have hden_le : 1 - Real.exp (lam * T) ≤ 1 := by linarith [Real.exp_pos (lam * T)]
  have hfrac_le : 1 - Real.exp lam ≤ (Real.exp lam - 1) / (Real.exp (lam * T) - 1) := by
    have h1 : (1 - Real.exp lam) * (1 - Real.exp (lam * T)) ≤ 1 - Real.exp lam :=
      mul_le_of_le_one_right hnum_pos.le hden_le
    have h2 : 1 - Real.exp lam ≤ (1 - Real.exp lam) / (1 - Real.exp (lam * T)) :=
      (le_div_iff₀ hden_pos).mpr h1
    refine h2.trans_eq ?_
    have hne : Real.exp (lam * T) - 1 ≠ 0 := by linarith
    field_simp
    ring
  have hbd := (sqrt_meritPLConst_bounds_of_lleRegularity f S hT hD hS hlam.ne hlle).2.1
  refine ⟨div_pos hnum_pos ha_pos, ?_⟩
  calc (1 - Real.exp lam) / a
      = (1 / a) * (1 - Real.exp lam) := by ring
    _ ≤ (1 / a) * ((Real.exp lam - 1) / (Real.exp (lam * T) - 1)) :=
        mul_le_mul_of_nonneg_left hfrac_le (one_div_nonneg.mpr ha_pos.le)
    _ ≤ Real.sqrt (meritPLConst f S) := hbd

/-- **Large-horizon limit of the negative-LLE lower bound**: for `0 < a` and `lam < 0`,
`(1 / a) * ((Real.exp lam - 1) / (Real.exp (lam * T) - 1))` converges to `(1 - Real.exp lam) / a`
as `T → ∞`. -/
theorem tendsto_lle_lower_bound_of_neg {a lam : ℝ} (ha : 0 < a) (hlam : lam < 0) :
    Filter.Tendsto
      (fun T : ℕ ↦ (1 / a) * ((Real.exp lam - 1) / (Real.exp (lam * T) - 1)))
      Filter.atTop (nhds ((1 - Real.exp lam) / a)) := by
  have hexp : Filter.Tendsto (fun T : ℕ ↦ Real.exp (lam * (T : ℝ))) Filter.atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp
      (Filter.Tendsto.const_mul_atTop_of_neg hlam tendsto_natCast_atTop_atTop)
  have hden : Filter.Tendsto (fun T : ℕ ↦ Real.exp (lam * (T : ℝ)) - 1)
      Filter.atTop (nhds (0 - 1)) := hexp.sub tendsto_const_nhds
  have hlim : Filter.Tendsto
      (fun T : ℕ ↦ (1 / a) * ((Real.exp lam - 1) / (Real.exp (lam * (T : ℝ)) - 1)))
      Filter.atTop (nhds ((1 / a) * ((Real.exp lam - 1) / (0 - 1)))) :=
    tendsto_const_nhds.mul (tendsto_const_nhds.div hden (by norm_num))
  rw [show (1 - Real.exp lam) / a = (1 / a) * ((Real.exp lam - 1) / (0 - 1)) by
    have ha_ne : a ≠ 0 := ha.ne'
    field_simp
    ring]
  exact hlim

/-- **First-step residual concentration under zero tail residuals**: if `0 < T` and every residual
block `t > 0` vanishes, then `‖residual f s₀ s‖ ^ 2 = ‖s_0 - s^*_0‖ ^ 2` where `s^* =
trueTrajectory f s₀`. -/
theorem norm_residual_sq_eq_of_zero_tail_residual
    (f : Fin T → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (s₀ : EuclideanSpace ℝ (Fin D)) (s : EuclideanSpace ℝ (Fin T × Fin D))
    (hT : 0 < T)
    (htail : ∀ t : Fin T, 0 < t.val → blockVec (residual f s₀ s) t = 0) :
    ‖residual f s₀ s‖ ^ 2 =
      ‖blockVec s ⟨0, hT⟩ - blockVec (trueTrajectory f s₀) ⟨0, hT⟩‖ ^ 2 := by
  let t₀ : Fin T := ⟨0, hT⟩
  rw [norm_sq_eq_sum_norm_sq_blockVec, Finset.sum_eq_single t₀]
  · have hprev : prevState s₀ s t₀ = s₀ := prevState_of_val_eq_zero s₀ s rfl
    have htrue : blockVec (trueTrajectory f s₀) t₀ = f t₀ s₀ := by
      rw [blockVec_trueTrajectory, trueState_succ]
      rfl
    rw [blockVec_residual, hprev, htrue]
  · intro t _ ht
    have ht_pos : 0 < t.val := Nat.pos_of_ne_zero fun h0 ↦ ht (Fin.ext h0)
    rw [htail t ht_pos, norm_zero, zero_pow two_ne_zero]
  · exact fun ht₀ ↦ absurd (Finset.mem_univ t₀) ht₀

/-- **Burn-in contraction of chain products**: if `1 ≤ a`, `0 < lam`,
`‖chainProd J t k‖ ≤ a * Real.exp (-lam * k)`, and `(1 / lam) * Real.log a < k`, then
`‖chainProd J t k‖ < 1`. -/
theorem norm_chainProd_lt_one_of_burnIn (J : Fin T → Matrix (Fin D) (Fin D) ℝ)
    {a lam : ℝ} (ha : 1 ≤ a) (hlam : 0 < lam) {t k : ℕ}
    (hbound : ‖chainProd J t k‖ ≤ a * Real.exp (-lam * (k : ℝ)))
    (hk : (1 / lam) * Real.log a < (k : ℝ)) :
    ‖chainProd J t k‖ < 1 :=
  hbound.trans_lt (overshoot_decay_lt_one ha hlam hk)

/-- **Asymptotic vanishing of the burn-in exponential envelope**: for any `a : ℝ` and `0 < lam`,
`a * Real.exp (-lam * k)` converges to `0` as `k → ∞`. -/
theorem tendsto_burnIn_exp_decay (a : ℝ) {lam : ℝ} (hlam : 0 < lam) :
    Filter.Tendsto (fun k : ℕ ↦ a * Real.exp (-lam * (k : ℝ))) Filter.atTop (nhds 0) := by
  have hexp : Filter.Tendsto (fun k : ℕ ↦ Real.exp (-lam * (k : ℝ))) Filter.atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp
      (Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hlam) tendsto_natCast_atTop_atTop)
  simpa only [mul_zero] using hexp.const_mul a

end ConditioningCorollaries

/-! ### Section 4: Mamba2 / $D$-Semiseparable Structure of `(jacMatrix J)⁻¹` (Appendix C) -/

section Mamba2Semiseparable

private lemma jacMatrix_inv_entry_eq_sum_split {T D : ℕ}
    (J : Fin T → Matrix (Fin D) (Fin D) ℝ) {k : ℕ} (p q : Fin T × Fin D)
    (hq : q.1.val ≤ k) (hp : k ≤ p.1.val) :
    (jacMatrix J)⁻¹ p q =
      ∑ d : Fin D, chainProd J p.1.val (p.1.val - k) p.2 d *
        chainProd J k (k - q.1.val) d q.2 := by
  change Matrix.prodBlock (jacMatrix J)⁻¹ p.1 q.1 p.2 q.2 = _
  rw [prodBlock_jacMatrix_inv, ite_eq_left (hq.trans hp),
    show p.1.val - q.1.val = (p.1.val - k) + (k - q.1.val) by omega,
    chainProd_add, Nat.sub_sub_self hp, Matrix.mul_apply]

private lemma chainProd_fin_val_lt {T D : ℕ} (J : Fin T → Matrix (Fin D) (Fin D) ℝ)
    (hJ : ∀ t : Fin T, 0 < t.val → IsUnit (J t)) {i : Fin T} :
    IsUnit (chainProd J i.val i.val) := by
  have haux : ∀ k : ℕ, k ≤ i.val → IsUnit (chainProd J k k) := by
    intro k; induction k with
    | zero => intro _; rw [chainProd_zero]; exact isUnit_one
    | succ k ih =>
      intro hk
      have hkT : k + 1 < T := lt_of_le_of_lt hk i.isLt
      rw [chainProd_succ, dite_eq_left_of_eq_true (eq_true hkT), Nat.add_sub_cancel]
      exact (hJ ⟨k + 1, hkT⟩ (Nat.succ_pos k)).mul (ih (Nat.le_of_succ_le hk))
  exact haux i.val le_rfl

private lemma chainProd_eq_prefix_mul_inv {T D : ℕ} (J : Fin T → Matrix (Fin D) (Fin D) ℝ)
    (hJ : ∀ t : Fin T, 0 < t.val → IsUnit (J t)) {i j : Fin T} (hji : j.val ≤ i.val) :
    chainProd J i.val (i.val - j.val) =
      chainProd J i.val i.val * (chainProd J j.val j.val)⁻¹ := by
  have hdet : IsUnit (chainProd J j.val j.val).det :=
    (chainProd J j.val j.val).isUnit_iff_isUnit_det.mp (chainProd_fin_val_lt J hJ)
  have hpf : chainProd J i.val i.val =
      chainProd J i.val (i.val - j.val) * chainProd J j.val j.val := by
    conv_lhs => rhs; rw [← Nat.sub_add_cancel hji]
    rw [chainProd_add, Nat.sub_sub_self hji]
  calc chainProd J i.val (i.val - j.val)
      = chainProd J i.val (i.val - j.val) *
          (chainProd J j.val j.val * (chainProd J j.val j.val)⁻¹) := by
        rw [Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one]
    _ = chainProd J i.val i.val * (chainProd J j.val j.val)⁻¹ := by
        rw [← Matrix.mul_assoc, ← hpf]

private lemma finProdFinEquiv_symm_fst_le_of_lt {T D : ℕ} {a b : Fin (T * D)} (hab : a < b) :
    (finProdFinEquiv.symm a).1 ≤ (finProdFinEquiv.symm b).1 :=
  Nat.div_le_div_right hab.le

private lemma finProdFinEquiv_symm_lt_of_fst_eq {T D : ℕ} {a b : Fin (T * D)} (hab : a < b)
    (hfst : (finProdFinEquiv.symm a).1 = (finProdFinEquiv.symm b).1) :
    (finProdFinEquiv.symm a).2 < (finProdFinEquiv.symm b).2 := by
  have ha : (finProdFinEquiv.symm a).2.val + D * (finProdFinEquiv.symm a).1.val = a.val :=
    congrArg Fin.val (finProdFinEquiv.apply_symm_apply a)
  have hb : (finProdFinEquiv.symm b).2.val + D * (finProdFinEquiv.symm b).1.val = b.val :=
    congrArg Fin.val (finProdFinEquiv.apply_symm_apply b)
  have hfst_val : (finProdFinEquiv.symm a).1.val = (finProdFinEquiv.symm b).1.val :=
    congrArg Fin.val hfst
  rw [hfst_val] at ha
  have hab_val : a.val < b.val := hab
  change (finProdFinEquiv.symm a).2.val < (finProdFinEquiv.symm b).2.val
  omega

/-- **Unconditional off-diagonal block low-rank factorization of `(jacMatrix J)⁻¹`**: for any
sequence `J : Fin T → Matrix (Fin D) (Fin D) ℝ` (without invertibility of `J`), split index
`k : ℕ`, and block-separated row/column maps `r : I → Fin T × Fin D`, `c : JIdx → Fin T × Fin D`
with `(c j).1.val ≤ k ≤ (r i).1.val` (in particular `(c j).1.val < k ≤ (r i).1.val`),
`(jacMatrix J)⁻¹.submatrix r c = U * V` factoring through `Fin D`. -/
theorem exists_submatrix_jacMatrix_inv_eq_mul {T D : ℕ} {I JIdx : Type*}
    (J : Fin T → Matrix (Fin D) (Fin D) ℝ) (k : ℕ)
    (r : I → Fin T × Fin D) (c : JIdx → Fin T × Fin D)
    (hsplit : ∀ i j, (c j).1.val ≤ k ∧ k ≤ (r i).1.val) :
    ∃ (U : Matrix I (Fin D) ℝ) (V : Matrix (Fin D) JIdx ℝ),
      (jacMatrix J)⁻¹.submatrix r c = U * V := by
  refine ⟨Matrix.of fun i d ↦ chainProd J (r i).1.val ((r i).1.val - k) (r i).2 d,
    Matrix.of fun d j ↦ chainProd J k (k - (c j).1.val) d (c j).2, ?_⟩
  ext i j; rw [Matrix.submatrix_apply, Matrix.mul_apply]
  exact jacMatrix_inv_entry_eq_sum_split J (r i) (c j) (hsplit i j).1 (hsplit i j).2

/-- **Unconditional off-diagonal block rank bound for `(jacMatrix J)⁻¹`**: under any time split
`(c j).1.val ≤ k ≤ (r i).1.val` (in particular `(c j).1.val < k ≤ (r i).1.val`), the lower
off-diagonal submatrix `(jacMatrix J)⁻¹.submatrix r c` has rank at most `D`, requiring no
invertibility of `J`. -/
theorem rank_submatrix_jacMatrix_inv_le {T D : ℕ} {I JIdx : Type*} [Fintype JIdx]
    (J : Fin T → Matrix (Fin D) (Fin D) ℝ) (k : ℕ)
    (r : I → Fin T × Fin D) (c : JIdx → Fin T × Fin D)
    (hsplit : ∀ i j, (c j).1.val ≤ k ∧ k ≤ (r i).1.val) :
    ((jacMatrix J)⁻¹.submatrix r c).rank ≤ D := by
  rcases exists_submatrix_jacMatrix_inv_eq_mul J k r c hsplit with ⟨U, V, hUV⟩
  rw [hUV]
  exact (Matrix.rank_mul_le_left U V).trans
    ((Matrix.rank_le_card_width U).trans_eq (Fintype.card_fin D))

/-- **Unit diagonal of reindexed `(jacMatrix J)⁻¹`**: every diagonal entry of
`Matrix.reindex finProdFinEquiv finProdFinEquiv (jacMatrix J)⁻¹` equals `1`. -/
theorem reindex_jacMatrix_inv_diag {T D : ℕ} (J : Fin T → Matrix (Fin D) (Fin D) ℝ)
    (a : Fin (T * D)) :
    Matrix.reindex finProdFinEquiv finProdFinEquiv (jacMatrix J)⁻¹ a a = 1 := by
  rw [Matrix.reindex_apply, Matrix.submatrix_apply]
  change Matrix.prodBlock (jacMatrix J)⁻¹ (finProdFinEquiv.symm a).1
    (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm a).2 (finProdFinEquiv.symm a).2 = 1
  rw [prodBlock_jacMatrix_inv, ite_eq_left le_rfl, Nat.sub_self, chainProd_zero,
    Matrix.one_apply_eq]

/-- **Unconditional strict upper rank-`0` semiseparability of `(jacMatrix J)⁻¹`**: along
`finProdFinEquiv : Fin T × Fin D ≃ Fin (T * D)`, `(jacMatrix J)⁻¹` is strictly upper
semiseparable of rank `0` for every sequence `J`. -/
theorem isStrictlyUpperSemiseparable_jacMatrix_inv {T D : ℕ}
    (J : Fin T → Matrix (Fin D) (Fin D) ℝ) :
    (Matrix.reindex finProdFinEquiv finProdFinEquiv (jacMatrix J)⁻¹).IsStrictlyUpperSemiseparable
      0 := by
  rw [Matrix.isStrictlyUpperSemiseparable_zero_iff]
  intro a b hab
  rw [Matrix.reindex_apply, Matrix.submatrix_apply]
  change Matrix.prodBlock (jacMatrix J)⁻¹ (finProdFinEquiv.symm a).1
    (finProdFinEquiv.symm b).1 (finProdFinEquiv.symm a).2 (finProdFinEquiv.symm b).2 = 0
  rw [prodBlock_jacMatrix_inv]
  have hfst := finProdFinEquiv_symm_fst_le_of_lt hab
  by_cases hlt : (finProdFinEquiv.symm a).1 < (finProdFinEquiv.symm b).1
  · rw [ite_eq_right (not_le.mpr (Fin.lt_def.mp hlt))]; rfl
  · have heq := le_antisymm hfst (not_lt.mp hlt)
    have hsnd := finProdFinEquiv_symm_lt_of_fst_eq hab heq
    rw [heq, ite_eq_left le_rfl, Nat.sub_self, chainProd_zero]
    exact Matrix.one_apply_ne hsnd.ne

/-- **Global strict lower `D`-semiseparability under invertible step Jacobians** (Appendix C):
when `∀ t : Fin T, 0 < t.val → IsUnit (J t)`,
`Matrix.reindex finProdFinEquiv finProdFinEquiv (jacMatrix J)⁻¹` is strictly lower semiseparable
of rank `D`, realized by prefix products `P t = chainProd J t t` and their inverses. -/
theorem isStrictlyLowerSemiseparable_jacMatrix_inv {T D : ℕ}
    (J : Fin T → Matrix (Fin D) (Fin D) ℝ) (hJ : ∀ t : Fin T, 0 < t.val → IsUnit (J t)) :
    (Matrix.reindex finProdFinEquiv finProdFinEquiv (jacMatrix J)⁻¹).IsStrictlyLowerSemiseparable
      D := by
  let u : Fin (T * D) → Fin D → ℝ := fun a d ↦
    chainProd J (finProdFinEquiv.symm a).1.val (finProdFinEquiv.symm a).1.val
      (finProdFinEquiv.symm a).2 d
  let v : Fin (T * D) → Fin D → ℝ := fun b d ↦
    (chainProd J (finProdFinEquiv.symm b).1.val (finProdFinEquiv.symm b).1.val)⁻¹
      d (finProdFinEquiv.symm b).2
  refine ⟨u, v, fun a b hba ↦ ?_⟩
  rw [Matrix.reindex_apply, Matrix.submatrix_apply]
  change Matrix.prodBlock (jacMatrix J)⁻¹ (finProdFinEquiv.symm a).1
    (finProdFinEquiv.symm b).1 (finProdFinEquiv.symm a).2 (finProdFinEquiv.symm b).2 =
    ∑ d : Fin D, u a d * v b d
  have hfst : (finProdFinEquiv.symm b).1.val ≤ (finProdFinEquiv.symm a).1.val :=
    finProdFinEquiv_symm_fst_le_of_lt hba
  rw [prodBlock_jacMatrix_inv, ite_eq_left hfst, chainProd_eq_prefix_mul_inv J hJ hfst,
    Matrix.mul_apply]

/-- **Global two-sided `D`-semiseparability under invertible step Jacobians** (Appendix C):
when `∀ t : Fin T, 0 < t.val → IsUnit (J t)`, the reindexed inverse Jacobian
`Matrix.reindex finProdFinEquiv finProdFinEquiv (jacMatrix J)⁻¹` is `IsOffDiagSemiseparable D`.
-/
theorem isOffDiagSemiseparable_jacMatrix_inv {T D : ℕ}
    (J : Fin T → Matrix (Fin D) (Fin D) ℝ) (hJ : ∀ t : Fin T, 0 < t.val → IsUnit (J t)) :
    (Matrix.reindex finProdFinEquiv finProdFinEquiv (jacMatrix J)⁻¹).IsOffDiagSemiseparable D :=
  ⟨(isStrictlyUpperSemiseparable_jacMatrix_inv J).mono (Nat.zero_le D),
    isStrictlyLowerSemiseparable_jacMatrix_inv J hJ⟩

/-- **Mamba2 `(0, D)` diagonal-plus-semiseparable representation of `(jacMatrix J)⁻¹`**
(Appendix C, Mamba2 connection): under `∀ t : Fin T, 0 < t.val → IsUnit (J t)`, the reindexed
inverse Jacobian satisfies `Matrix.IsDiagPlusSemiseparable 0 D` with diagonal `1`. -/
theorem isDiagPlusSemiseparable_jacMatrix_inv {T D : ℕ}
    (J : Fin T → Matrix (Fin D) (Fin D) ℝ) (hJ : ∀ t : Fin T, 0 < t.val → IsUnit (J t)) :
    (Matrix.reindex finProdFinEquiv finProdFinEquiv (jacMatrix J)⁻¹).IsDiagPlusSemiseparable
      0 D := by
  obtain ⟨u, v, huv⟩ := isStrictlyLowerSemiseparable_jacMatrix_inv J hJ
  rw [Matrix.isDiagPlusSemiseparable_iff]
  refine ⟨fun _ ↦ 1, 0, 0, Matrix.of u, Matrix.of v, ?_⟩
  ext a b
  simp only [Matrix.add_apply, Matrix.diagonal_apply, Matrix.zero_mul,
    Matrix.upperTriPart_zero, add_zero, Matrix.lowerTriPart_apply, Matrix.mul_apply,
    Matrix.transpose_apply, Matrix.of_apply]
  rcases lt_trichotomy a b with hab | rfl | hba
  · have hnot : ¬ (1 : ℤ) ≤ (a.1 : ℤ) - (b.1 : ℤ) := by omega
    rw [ite_eq_right hab.ne, ite_eq_right hnot, add_zero]
    exact (Matrix.isStrictlyUpperSemiseparable_zero_iff _).mp
      (isStrictlyUpperSemiseparable_jacMatrix_inv J) hab
  · have hnot : ¬ (1 : ℤ) ≤ (a.1 : ℤ) - (a.1 : ℤ) := by omega
    rw [ite_eq_left rfl, ite_eq_right hnot, add_zero]
    exact reindex_jacMatrix_inv_diag J a
  · have hle : (1 : ℤ) ≤ (a.1 : ℤ) - (b.1 : ℤ) := by omega
    rw [ite_eq_right hba.ne', ite_eq_left hle, zero_add]
    exact huv hba

/-- **Strictly lower submatrix rank bound for `(jacMatrix J)⁻¹`**: under invertible step
Jacobians `∀ t : Fin T, 0 < t.val → IsUnit (J t)`, every strictly lower submatrix `c j < r i` of
`Matrix.reindex finProdFinEquiv finProdFinEquiv (jacMatrix J)⁻¹` has rank at most `D`. -/
theorem rank_submatrix_strictLower_jacMatrix_inv_le {T D : ℕ} {I JIdx : Type*} [Fintype JIdx]
    (J : Fin T → Matrix (Fin D) (Fin D) ℝ) (hJ : ∀ t : Fin T, 0 < t.val → IsUnit (J t))
    (r : I → Fin (T * D)) (c : JIdx → Fin (T * D)) (hcr : ∀ i j, c j < r i) :
    ((Matrix.reindex finProdFinEquiv finProdFinEquiv (jacMatrix J)⁻¹).submatrix r c).rank ≤
      D :=
  (isStrictlyLowerSemiseparable_jacMatrix_inv J hJ).rank_submatrix_le r c hcr

/-- **Residual-Jacobian specialization of Mamba2 `(0, D)` semiseparability**: along any state
trajectory `s` whose step Jacobians `stepJacobian f t (prevState 0 s t)` (`0 < t.val`) are
invertible, the reindexed inverse residual Jacobian `(residualJacobian f s)⁻¹` satisfies
`IsDiagPlusSemiseparable 0 D` and `IsOffDiagSemiseparable D`. -/
theorem isDiagPlusSemiseparable_residualJacobian_inv {T D : ℕ}
    (f : Fin T → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (s : EuclideanSpace ℝ (Fin T × Fin D))
    (hJ : ∀ t : Fin T, 0 < t.val → IsUnit (stepJacobian f t (prevState 0 s t))) :
    let A := Matrix.reindex finProdFinEquiv finProdFinEquiv (residualJacobian f s)⁻¹
    A.IsDiagPlusSemiseparable 0 D ∧ A.IsOffDiagSemiseparable D := by
  dsimp only; rw [residualJacobian_def]
  exact ⟨isDiagPlusSemiseparable_jacMatrix_inv _ hJ, isOffDiagSemiseparable_jacMatrix_inv _ hJ⟩

/-- **Concrete `T = 3, D = 2` Mamba2 / `2`-semiseparable non-vacuity and sharpness witness**:
for `J _ = 2 • 1` on `Fin 3 → Matrix (Fin 2) (Fin 2) ℝ`, the reindexed `6 × 6` inverse Jacobian
`A := Matrix.reindex finProdFinEquiv finProdFinEquiv (jacMatrix J)⁻¹` has unit diagonal,
`IsStrictlyUpperSemiseparable 0`, `IsStrictlyLowerSemiseparable 2`, `IsOffDiagSemiseparable 2`,
`IsDiagPlusSemiseparable 0 2`, and is not `IsStrictlyLowerSemiseparable 1`. -/
theorem mamba2_semiseparable_witness :
    let J : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ (2 : ℝ) • 1
    let A : Matrix (Fin (3 * 2)) (Fin (3 * 2)) ℝ :=
      Matrix.reindex finProdFinEquiv finProdFinEquiv (jacMatrix J)⁻¹
    (∀ a : Fin (3 * 2), A a a = 1) ∧ A.IsStrictlyUpperSemiseparable 0 ∧
      A.IsStrictlyLowerSemiseparable 2 ∧ A.IsOffDiagSemiseparable 2 ∧
      A.IsDiagPlusSemiseparable 0 2 ∧ ¬ A.IsStrictlyLowerSemiseparable 1 := by
  intro J A
  have hJ : ∀ t : Fin 3, 0 < t.val → IsUnit (J t) := fun _ _ ↦ by
    refine ⟨⟨(2 : ℝ) • 1, (1 / 2 : ℝ) • 1, ?_, ?_⟩, rfl⟩ <;>
    · rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]; norm_num
  have hnot : ¬ A.IsStrictlyLowerSemiseparable 1 := by
    let r : Fin 2 → Fin (3 * 2) := fun i ↦ finProdFinEquiv (⟨1, by decide⟩, i)
    let c : Fin 2 → Fin (3 * 2) := fun j ↦ finProdFinEquiv (⟨0, by decide⟩, j)
    have hcr : ∀ i j : Fin 2, c j < r i := fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
    have hsub : A.submatrix r c = (2 : ℝ) • 1 := by
      ext i j; rw [Matrix.submatrix_apply]; dsimp only [A, r, c]
      rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
        Equiv.symm_apply_apply]
      change Matrix.prodBlock (jacMatrix J)⁻¹ ⟨1, by decide⟩ ⟨0, by decide⟩ i j =
        ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) i j
      rw [prodBlock_jacMatrix_inv, ite_eq_left (by decide : (0 : ℕ) ≤ 1), Nat.sub_zero,
        chainProd_one, dite_eq_left_of_eq_true (eq_true (by decide : 1 < 3))]
    have hdet : (A.submatrix r c).det ≠ 0 := by
      rw [hsub, Matrix.det_smul, Fintype.card_fin, Matrix.det_one]; norm_num
    exact Matrix.not_isStrictlyLowerSemiseparable_of_det_submatrix_ne_zero r c hcr hdet 1
      (by decide)
  exact ⟨reindex_jacMatrix_inv_diag J, isStrictlyUpperSemiseparable_jacMatrix_inv J,
    isStrictlyLowerSemiseparable_jacMatrix_inv J hJ, isOffDiagSemiseparable_jacMatrix_inv J hJ,
    isDiagPlusSemiseparable_jacMatrix_inv J hJ, hnot⟩

end Mamba2Semiseparable

end Papers.arxiv_2508_16817
