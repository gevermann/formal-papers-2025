module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Enzo Ferreira Tomaz Silva, Pedro Henrique
   Silva Coutinho, Tiago Roux Oliveira, Miroslav Krstić, "Multivariable Extremum Seeking
   Unit-Vector Control Design", arXiv:2504.07251 (v1), https://arxiv.org/abs/2504.07251. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_07251.LMIControllerDesign
public import Papers.arxiv_2504_07251.ProblemFormulation
public import Mathlib.Analysis.Normed.Module.FiniteDimension

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Errata Counterexamples for Multivariable Extremum Seeking Unit-Vector Control

Formalizes compiling counterexamples on genuine canonical carriers for the mathematical errata
identified in `root.tex` (`arXiv:2504.07251v1`), under standard Lean
axioms:

1. **Printed vertex LMI unsatisfiability**: `printedVertexLMI` has bottom-right block $\mu I$ with
   $\mu > 0$ rather than $-\mu I$, so `-(printedVertexLMI H_i L M μ)` is never positive definite for
   any positive dimension $n \ge 1$, any $\mu > 0$, and any matrices $H_i, L, M$
   (`printedVertexLMI_not_neg_posDef`), including on the Section 4 numerical matrices where the
   repaired `UVCLMICondition` holds (`printedVertexLMI_sec4_not_neg_posDef`).
2. **Unfiltered gradient-estimate counterexample**: on the Section 4 quadratic map with
   $Q^* = 10 > 0$ and positive-definite $H_0$, $Q(\theta) \ge 10 > 0$ everywhere
   (`sec4_quadMap_pos`), collapsing `unitVectorPhi (gradEst ...)` identically to
   `unitVectorPhi (demodM ...)` (`sec4_unitVectorPhi_gradEst_eq`). Because the latter is odd and
   $(2\pi/\omega)$-periodic, every coordinate has zero period average
   (`sec4_periodAverage_unitVectorPhi_gradEst_eq_zero`), and every Carathéodory trajectory of the
   unfiltered system stays within $O(1/\omega)$ of its initial point
   `sec4ThetaHat0 = (2.5, 6)`, remaining at distance at least $1$ from `sec4ThetaStar = (2, 4)`
   for large $\omega$ (`sec4_unfiltered_trajectory_fails_to_converge`).
3. **Diagonal oscillation matrix discrepancy**: at $a_1 = 1$, $\omega_1 = 1$, $t = 0$, the outer
   product $M(t)S(t)^\top$ vanishes at $(0, 0)$ whereas $1 + (1 - \cos(2\omega_1 t)) = 1 \neq 0$,
   and $t \mapsto 1 - \cos(2t)$ has period average $1 \neq 0$ (`printedDeltaDiag_ne_demod_dither`).

4. **Remainder derivative omission**: `printedGradEstRemainder` replaces the time derivative
   of $\frac{1}{2}M(t)\tilde{\theta}^\top H\tilde{\theta}$ with the undifferentiated term
   $\frac{1}{2}(\tilde{\theta}^\top H\tilde{\theta})M(t)$ as printed in
   `\label{eq:resto_grad_derivado}`; on the Section 4 plant at $t = 0$, $\omega = 10$, and
   constant $\hat{\theta}(t) = \hat{\theta}(0)$ ($u = 0$), the printed formula fails `HasDerivAt`
   (`printedGradEstRemainder_ne_deriv`, differing by $16500$ in the first coordinate).

## Main declarations

- `printedVertexLMI`, `printedVertexLMI_def`, `printedVertexLMI_not_neg_posDef`,
  `printedVertexLMI_sec4_not_neg_posDef`.
- `sec4H0`, `sec4QStar`, `sec4ThetaStar`, `sec4ThetaHat0`, `sec4A`, `sec4KFreq`,
  `sec4H0_posDef`, `sec4_quadMap_pos`, `sec4_unitVectorPhi_gradEst_eq`,
  `sec4_periodAverage_unitVectorPhi_gradEst_eq_zero`, `sec4UnfilteredTraj`,
  `continuous_sec4UnfilteredTraj`, `sec4UnfilteredTraj_integral_eq`,
  `sec4UnfilteredTraj_hasDerivAt`, `sec4_unfiltered_trajectory_fails_to_converge`,
  `sec4_unfiltered_explicit_traj_fails_to_converge`.
- `printedDeltaDiag_ne_demod_dither`.
- `printedGradEstRemainder`, `printedGradEstRemainder_def`, `printedGradEstRemainder_apply`,
  `printedGradEstRemainder_ne_deriv`.

## Source correspondence

- `\label{thm:2}` (`\label{eq:second_condition_UVC}`, `\label{eq:proof_1_condition_UVC}`):
  `printedVertexLMI`, `printedVertexLMI_not_neg_posDef`, `printedVertexLMI_sec4_not_neg_posDef`.
- `\label{thm:1}` (`\label{eq:theta_desigualdades}`–`\label{eq:y_desigualdades}`) and Section 4:
  `sec4_quadMap_pos`, `sec4_unitVectorPhi_gradEst_eq`,
  `sec4_periodAverage_unitVectorPhi_gradEst_eq_zero`,
  `sec4_unfiltered_trajectory_fails_to_converge`.
- `\label{eq:delta_final}`: `printedDeltaDiag_ne_demod_dither`.
- `\label{eq:resto_grad_derivado}`: `printedGradEstRemainder`,
  `printedGradEstRemainder_ne_deriv`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace Matrix Topology

namespace Papers.arxiv_2504_07251

/-! ### 1. Printed Vertex LMI Unsatisfiability -/

section PrintedVertexLMI

/-- As-printed vertex LMI block matrix with bottom-right block `μ • 1` instead of `-(μ • 1)`. -/
def printedVertexLMI {n : ℕ} (H_i L M : Matrix (Fin n) (Fin n) ℝ) (μ : ℝ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.fromBlocks (H_i * L + Lᵀ * H_iᵀ + (μ / 4) • 1 + M) (Lᵀ * H_iᵀ) (H_i * L) (μ • 1)

/-- Definitional expansion of `printedVertexLMI`. -/
lemma printedVertexLMI_def {n : ℕ} (H_i L M : Matrix (Fin n) (Fin n) ℝ) (μ : ℝ) :
    printedVertexLMI H_i L M μ =
      Matrix.fromBlocks (H_i * L + Lᵀ * H_iᵀ + (μ / 4) • 1 + M) (Lᵀ * H_iᵀ) (H_i * L)
        (μ • 1) := rfl

/-- For every nonzero dimension `n`, every `μ > 0`, and any matrices `H_i, L, M`, the negation
`-(printedVertexLMI H_i L M μ)` is never positive definite: evaluating its quadratic form at the
block unit vector `0 ⊕ᵥ Pi.single 0 1` yields `-μ < 0`. -/
theorem printedVertexLMI_not_neg_posDef {n : ℕ} [NeZero n] {μ : ℝ} (hμ : 0 < μ)
    (H_i L M : Matrix (Fin n) (Fin n) ℝ) :
    ¬ (-(printedVertexLMI H_i L M μ)).PosDef := by
  intro hpos
  let w : Fin n → ℝ := Pi.single 0 1
  let v : Fin n ⊕ Fin n → ℝ := Sum.elim (0 : Fin n → ℝ) w
  have hv_ne : v ≠ 0 := by
    intro h0
    have hval := congrFun h0 (Sum.inr 0)
    simp [v, w] at hval
  have hquad := hpos.dotProduct_mulVec_pos hv_ne
  have hcalc : star v ⬝ᵥ (-(printedVertexLMI H_i L M μ)) *ᵥ v = -μ := by
    rw [printedVertexLMI_def]
    simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.neg_apply, Fintype.sum_sum_type,
      v, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add,
      Matrix.fromBlocks_apply₂₂, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, mul_ite, mul_one,
      mul_zero, Finset.mem_univ, ↓reduceIte, w, Pi.single_apply,
      ite_mul, one_mul, Finset.sum_ite_eq', neg_mul]
    simp
  linarith

private lemma sec4_schur_posDef {c : ℝ} (hc : c = 9 / 10 ∨ c = 11 / 10) :
    let H0 : Matrix (Fin 2) (Fin 2) ℝ := !![(100 : ℝ), 30; 30, 20]
    let Hi := c • H0
    let mu : ℝ := 329034 / 10000
    let X : Matrix (Fin 2) (Fin 2) ℝ := (5 / 2 : ℝ) • 1
    let K : Matrix (Fin 2) (Fin 2) ℝ :=
      !![(-2393 / 10000 : ℝ), 3589 / 10000; 3589 / 10000, -11965 / 10000]
    let L : Matrix (Fin 2) (Fin 2) ℝ := K * X
    (-(Hi * L + Lᵀ * Hiᵀ + (mu / 4) • 1 + 1 + Lᵀ * Hiᵀ * ((1 / mu) • 1) * (Hi * L))).PosDef := by
  dsimp only
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨Matrix.isHermitian_iff_isSymm.mpr ?_,
    fun x hx ↦ ?_⟩
  · ext a b
    fin_cases a <;> fin_cases b <;>
      simp only [Matrix.transpose_apply, Matrix.neg_apply, Matrix.add_apply, Matrix.mul_apply,
        Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Fin.sum_univ_two, smul_eq_mul, Fin.isValue] <;>
      norm_num <;> ring
  · have hne : 0 < x 0 ^ 2 + x 1 ^ 2 := by
      by_contra hle
      push Not at hle
      have hx0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
      have hx1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
      exact hx (funext fun j ↦ by fin_cases j <;> assumption)
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.neg_apply,
      Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply,
      Matrix.transpose_apply, smul_eq_mul]
    rcases hc with rfl | rfl <;> norm_num <;>
      nlinarith [sq_nonneg (x 0 - x 1), sq_nonneg (x 0 + x 1)]

/-- Explicit `Fin 2` numerical witness on the polytopic Hessian parameters: the repaired
`UVCLMICondition` holds with `numH0`, `numX = (5 / 2) • 1`, `numM = 1`, `numL = K * numX`, and
`numMu = 32.9034`, while every vertex fails `-(printedVertexLMI ...).PosDef`. -/
theorem printedVertexLMI_sec4_not_neg_posDef :
    let numH0 : Matrix (Fin 2) (Fin 2) ℝ := !![(100 : ℝ), 30; 30, 20]
    let numH : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
      ![(9 / 10 : ℝ) • numH0, (11 / 10 : ℝ) • numH0]
    let numMu : ℝ := 329034 / 10000
    let numX : Matrix (Fin 2) (Fin 2) ℝ := (5 / 2 : ℝ) • 1
    let numK : Matrix (Fin 2) (Fin 2) ℝ :=
      !![(-2393 / 10000 : ℝ), 3589 / 10000; 3589 / 10000, -11965 / 10000]
    let numL : Matrix (Fin 2) (Fin 2) ℝ := numK * numX
    let numM : Matrix (Fin 2) (Fin 2) ℝ := 1
    UVCLMICondition numH numMu numX numM numL ∧
      ∀ i, ¬ (-(printedVertexLMI (numH i) numL numM numMu)).PosDef := by
  dsimp only
  set numH0 : Matrix (Fin 2) (Fin 2) ℝ := !![(100 : ℝ), 30; 30, 20]
  set numH : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
    ![(9 / 10 : ℝ) • numH0, (11 / 10 : ℝ) • numH0]
  set numMu : ℝ := 329034 / 10000
  set numX : Matrix (Fin 2) (Fin 2) ℝ := (5 / 2 : ℝ) • 1
  set numK : Matrix (Fin 2) (Fin 2) ℝ :=
    !![(-2393 / 10000 : ℝ), 3589 / 10000; 3589 / 10000, -11965 / 10000]
  set numL : Matrix (Fin 2) (Fin 2) ℝ := numK * numX
  set numM : Matrix (Fin 2) (Fin 2) ℝ := 1
  have hmu_pos : 0 < numMu := by norm_num [numMu]
  refine ⟨?_, fun i ↦ printedVertexLMI_not_neg_posDef hmu_pos (numH i) numL numM⟩
  rw [uvcLMICondition_iff]
  refine ⟨hmu_pos, Matrix.PosDef.one.smul (by norm_num), Matrix.PosDef.one, fun i ↦ ?_⟩
  have hmu_mat : (numMu • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosDef :=
    Matrix.PosDef.one.smul hmu_pos
  have hmu_inv : (numMu • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ =
      (1 / numMu) • (1 : Matrix (Fin 2) (Fin 2) ℝ) :=
    Matrix.inv_eq_right_inv (by simp [hmu_pos.ne'])
  have htr : numH i * numL = (numLᵀ * (numH i)ᵀ)ᵀ := by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_transpose]
  rw [uvcVertexLMI_def, htr, Matrix.neg_fromBlocks_posDef_iff_of_posDef₂₂ _ _ hmu_mat,
    ← htr, hmu_inv]
  fin_cases i
  · exact sec4_schur_posDef (Or.inl rfl)
  · exact sec4_schur_posDef (Or.inr rfl)

end PrintedVertexLMI

/-! ### 2. Unfiltered System Counterexample for the Numerical Plant -/

section UnfilteredCounterexample

/-- Nominal positive-definite Hessian matrix $H_0$ for the 2-DOF numerical plant. -/
def sec4H0 : Matrix (Fin 2) (Fin 2) ℝ := !![(100 : ℝ), 30; 30, 20]
lemma sec4H0_def : sec4H0 = !![(100 : ℝ), 30; 30, 20] := rfl

/-- Optimal static-map value $Q^* = 10$ for the 2-DOF numerical plant. -/
def sec4QStar : ℝ := 10
lemma sec4QStar_def : sec4QStar = 10 := rfl

/-- Optimal parameter vector $\theta^* = (2, 4)^\top$ for the 2-DOF numerical plant. -/
def sec4ThetaStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(2 : ℝ), 4]
lemma sec4ThetaStar_def : sec4ThetaStar = WithLp.toLp 2 ![(2 : ℝ), 4] := rfl

/-- Initial parameter estimate $\hat{\theta}(0) = (2.5, 6)^\top$ for the 2-DOF numerical plant. -/
def sec4ThetaHat0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(2.5 : ℝ), 6]
lemma sec4ThetaHat0_def : sec4ThetaHat0 = WithLp.toLp 2 ![(2.5 : ℝ), 6] := rfl

/-- Dither amplitudes $a = (0.1, 0.1)$ for the 2-DOF numerical plant. -/
def sec4A : Fin 2 → ℝ := ![(0.1 : ℝ), 0.1]
lemma sec4A_def : sec4A = ![(0.1 : ℝ), 0.1] := rfl

/-- Integer frequency multipliers $k = (1, 7)$ for the 2-DOF numerical plant. -/
def sec4KFreq : Fin 2 → ℕ := ![1, 7]
lemma sec4KFreq_def : sec4KFreq = ![1, 7] := rfl

/-- The nominal Hessian `sec4H0` is positive definite. -/
theorem sec4H0_posDef : sec4H0.PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨Matrix.isHermitian_iff_isSymm.mpr ?_,
    fun x hx ↦ ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [sec4H0_def]
  · have hne : 0 < x 0 ^ 2 + x 1 ^ 2 := by
      by_contra hle
      push Not at hle
      have hx0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
      have hx1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
      exact hx (funext fun j ↦ by fin_cases j <;> assumption)
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, sec4H0_def,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith [sq_nonneg (10 * x 0 + 3 * x 1), sq_nonneg (x 1)]

/-- Because `sec4QStar = 10 > 0` and `sec4H0` is positive definite, the quadratic static map is
strictly positive everywhere on $\mathbb{R}^2$. -/
theorem sec4_quadMap_pos : ∀ theta, 0 < quadMap sec4QStar sec4ThetaStar sec4H0 theta := by
  intro theta
  have hge := quadMap_ge_of_posSemidef sec4H0_posDef.posSemidef sec4QStar sec4ThetaStar theta
  have hq : (0 : ℝ) < sec4QStar := by norm_num [sec4QStar_def]
  linarith

/-- Consequently, the unit-vector control direction evaluated on the unfiltered gradient estimate
`gradEst` collapses identically to `unitVectorPhi (demodM ...)` for all `ω`, `t`, and `thetaHat`.
-/
theorem sec4_unitVectorPhi_gradEst_eq (ω t : ℝ) (thetaHat : EuclideanSpace ℝ (Fin 2)) :
    unitVectorPhi (gradEst sec4QStar sec4ThetaStar sec4H0 thetaHat sec4A
        (fun i ↦ (sec4KFreq i : ℝ) * ω) t) =
      unitVectorPhi (demodM sec4A (fun i ↦ (sec4KFreq i : ℝ) * ω) t) :=
  unitVectorPhi_gradEst_of_quadMap_pos (sec4_quadMap_pos _)

private lemma sec4_demodM_neg (ω t : ℝ) :
    demodM sec4A (fun i ↦ (sec4KFreq i : ℝ) * ω) (-t) =
      -demodM sec4A (fun i ↦ (sec4KFreq i : ℝ) * ω) t := by
  ext j
  simp only [demodM_apply, PiLp.neg_apply, mul_neg, Real.sin_neg, mul_neg]

private lemma sec4_unitVectorPhi_demodM_odd (ω t : ℝ) :
    unitVectorPhi (demodM sec4A (fun i ↦ (sec4KFreq i : ℝ) * ω) (-t)) =
      -unitVectorPhi (demodM sec4A (fun i ↦ (sec4KFreq i : ℝ) * ω) t) := by
  rw [sec4_demodM_neg, unitVectorPhi_neg]

private lemma sec4_demodM_periodic {ω : ℝ} (hω : ω ≠ 0) :
    Function.Periodic (demodM sec4A (fun i ↦ (sec4KFreq i : ℝ) * ω)) (2 * Real.pi / ω) := by
  intro t
  ext j
  simp only [demodM_apply]
  have harg : (sec4KFreq j : ℝ) * ω * (t + 2 * Real.pi / ω) =
      (sec4KFreq j : ℝ) * ω * t + (sec4KFreq j : ℤ) * (2 * Real.pi) := by
    rw [Int.cast_natCast]
    field_simp [hω]
  rw [harg, Real.sin_add_int_mul_two_pi]

private lemma sec4_unitVectorPhi_demodM_periodic {ω : ℝ} (hω : ω ≠ 0) :
    Function.Periodic
      (fun t ↦ unitVectorPhi (demodM sec4A (fun i ↦ (sec4KFreq i : ℝ) * ω) t))
      (2 * Real.pi / ω) := by
  intro t
  dsimp only
  rw [sec4_demodM_periodic hω t]

private lemma stronglyMeasurable_unitVectorPhi_demodM (ω : ℝ) :
    StronglyMeasurable
      (fun t ↦ unitVectorPhi (demodM sec4A (fun i ↦ (sec4KFreq i : ℝ) * ω) t)) := by
  simp_rw [unitVectorPhi_def]
  exact ((continuous_demodM _ _).norm.stronglyMeasurable.inv₀).smul
    (continuous_demodM _ _).stronglyMeasurable

private lemma intervalIntegrable_unitVectorPhi_demodM (ω a b : ℝ) :
    IntervalIntegrable
      (fun t ↦ unitVectorPhi (demodM sec4A (fun i ↦ (sec4KFreq i : ℝ) * ω) t)) volume a b :=
  (intervalIntegrable_const (c := (1 : ℝ))).mono_fun'
    (stronglyMeasurable_unitVectorPhi_demodM ω).aestronglyMeasurable.restrict
    (Eventually.of_forall fun _ ↦ norm_unitVectorPhi_le_one _)

private lemma intervalIntegral_period_eq_zero_of_periodic_odd
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E} {T : ℝ}
    (hper : Function.Periodic f T) (hodd : ∀ t, f (-t) = -f t)
    (hint : ∀ a b, IntervalIntegrable f volume a b) :
    ∫ t in (0 : ℝ)..T, f t = 0 := by
  have h1 : ∫ t in (0 : ℝ)..T, f t = ∫ t in (-T / 2)..(T / 2), f t := by
    simpa only [zero_add, show -T / 2 + T = T / 2 by ring] using
      hper.intervalIntegral_add_eq 0 (-T / 2)
  have h2 : ∫ t in (-T / 2)..(T / 2), f t =
      (∫ t in (-T / 2)..0, f t) + ∫ t in (0 : ℝ)..(T / 2), f t :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hint (-T / 2) 0) (hint 0 (T / 2))).symm
  have hneg : ∫ t in (-T / 2)..0, f t = -∫ t in (0 : ℝ)..(T / 2), f t := by
    have hcomp := intervalIntegral.integral_comp_neg f (a := (0 : ℝ)) (b := T / 2)
    simp only [neg_zero, hodd, intervalIntegral.integral_neg] at hcomp
    rw [neg_div, ← hcomp]
  rw [h1, h2, hneg, neg_add_cancel]

/-- Each coordinate of the unfiltered unit-vector control direction `unitVectorPhi (gradEst ...)`
has zero period average over `[0, 2π / ω]` for every `ω > 0` and every `thetaHat`. -/
theorem sec4_periodAverage_unitVectorPhi_gradEst_eq_zero {ω : ℝ} (hω : 0 < ω)
    (thetaHat : EuclideanSpace ℝ (Fin 2)) (j : Fin 2) :
    Dynamics.periodAverage (2 * Real.pi / ω)
        (fun t ↦ unitVectorPhi (gradEst sec4QStar sec4ThetaStar sec4H0 thetaHat sec4A
          (fun i ↦ (sec4KFreq i : ℝ) * ω) t) j) = 0 := by
  simp_rw [sec4_unitVectorPhi_gradEst_eq]
  rw [Dynamics.periodAverage_def]
  have hper : Function.Periodic
      (fun t ↦ unitVectorPhi (demodM sec4A (fun i ↦ (sec4KFreq i : ℝ) * ω) t) j)
      (2 * Real.pi / ω) :=
    fun t ↦ congrArg (· j) (sec4_unitVectorPhi_demodM_periodic hω.ne' t)
  have hodd : ∀ t,
      unitVectorPhi (demodM sec4A (fun i ↦ (sec4KFreq i : ℝ) * ω) (-t)) j =
        -(unitVectorPhi (demodM sec4A (fun i ↦ (sec4KFreq i : ℝ) * ω) t) j) :=
    fun t ↦ by rw [sec4_unitVectorPhi_demodM_odd, PiLp.neg_apply]
  have hint : ∀ a b, IntervalIntegrable
      (fun t ↦ unitVectorPhi (demodM sec4A (fun i ↦ (sec4KFreq i : ℝ) * ω) t) j) volume a b := by
    intro a b
    have hsm := (EuclideanSpace.proj j (𝕜 := ℝ)).continuous.comp_stronglyMeasurable
      (stronglyMeasurable_unitVectorPhi_demodM ω)
    exact (intervalIntegrable_const (c := (1 : ℝ))).mono_fun'
      hsm.aestronglyMeasurable.restrict
      (Eventually.of_forall fun t ↦
        (PiLp.norm_apply_le _ j).trans (norm_unitVectorPhi_le_one _))
  rw [intervalIntegral_period_eq_zero_of_periodic_odd hper hodd hint, mul_zero]

private lemma norm_integral_unitVectorPhi_demodM_le {ω : ℝ} (hω : 0 < ω) (t : ℝ) :
    ‖∫ s in (0 : ℝ)..t,
        unitVectorPhi (demodM sec4A (fun i ↦ (sec4KFreq i : ℝ) * ω) s)‖ ≤
      2 * Real.pi / ω := by
  set T : ℝ := 2 * Real.pi / ω
  set f : ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun s ↦ unitVectorPhi (demodM sec4A (fun i ↦ (sec4KFreq i : ℝ) * ω) s)
  have hT : 0 < T := div_pos Real.two_pi_pos hω
  have hper : Function.Periodic f T := sec4_unitVectorPhi_demodM_periodic hω.ne'
  have hint : ∀ a b, IntervalIntegrable f volume a b := intervalIntegrable_unitVectorPhi_demodM ω
  have hzero : ∫ s in (0 : ℝ)..T, f s = 0 :=
    intervalIntegral_period_eq_zero_of_periodic_odd hper (sec4_unitVectorPhi_demodM_odd ω) hint
  set ε : ℝ := Int.fract (t / T) * T
  set m : ℤ := ⌊t / T⌋
  have hdecomp : ε + m • T = t := by
    simpa only [zsmul_eq_mul] using Int.fract_div_mul_self_add_zsmul_eq T t hT.ne'
  have hε_mem := Int.fract_div_mul_self_mem_Ico T t hT
  have hint_eq : ∫ s in (0 : ℝ)..t, f s = ∫ s in (0 : ℝ)..ε, f s := by
    conv_lhs => rw [← hdecomp]
    rw [← intervalIntegral.integral_add_adjacent_intervals (hint 0 ε) (hint ε (ε + m • T)),
      hper.intervalIntegral_add_zsmul_eq m ε hint, hper.intervalIntegral_add_eq ε 0, zero_add,
      hzero, smul_zero, add_zero]
  rw [hint_eq]
  calc ‖∫ s in (0 : ℝ)..ε, f s‖
      ≤ 1 * |ε - 0| := intervalIntegral.norm_integral_le_of_norm_le_const
        fun s _ ↦ norm_unitVectorPhi_le_one _
    _ = ε := by rw [one_mul, sub_zero, abs_of_nonneg hε_mem.1]
    _ ≤ T := hε_mem.2.le

/-- Explicit continuous Carathéodory trajectory of the unfiltered gradient-based unit-vector
control law starting at `sec4ThetaHat0`. -/
noncomputable def sec4UnfilteredTraj (K : Matrix (Fin 2) (Fin 2) ℝ) (ω t : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  sec4ThetaHat0 + K.toEuclideanLin
    (∫ s in (0 : ℝ)..t, unitVectorPhi (demodM sec4A (fun i ↦ (sec4KFreq i : ℝ) * ω) s))

lemma sec4UnfilteredTraj_def (K : Matrix (Fin 2) (Fin 2) ℝ) (ω : ℝ) :
    sec4UnfilteredTraj K ω = fun t ↦ sec4ThetaHat0 + K.toEuclideanLin
      (∫ s in (0 : ℝ)..t, unitVectorPhi (demodM sec4A (fun i ↦ (sec4KFreq i : ℝ) * ω) s)) := rfl

@[simp, grind =]
lemma sec4UnfilteredTraj_apply (K : Matrix (Fin 2) (Fin 2) ℝ) (ω t : ℝ) :
    sec4UnfilteredTraj K ω t = sec4ThetaHat0 + K.toEuclideanLin
      (∫ s in (0 : ℝ)..t, unitVectorPhi (demodM sec4A (fun i ↦ (sec4KFreq i : ℝ) * ω) s)) := rfl

/-- The explicit unfiltered trajectory `sec4UnfilteredTraj K ω` starts at `sec4ThetaHat0`. -/
theorem sec4UnfilteredTraj_zero (K : Matrix (Fin 2) (Fin 2) ℝ) (ω : ℝ) :
    sec4UnfilteredTraj K ω 0 = sec4ThetaHat0 := by
  simp [sec4UnfilteredTraj_apply]

/-- The explicit unfiltered trajectory `sec4UnfilteredTraj K ω` is globally continuous. -/
theorem continuous_sec4UnfilteredTraj (K : Matrix (Fin 2) (Fin 2) ℝ) (ω : ℝ) :
    Continuous (sec4UnfilteredTraj K ω) := by
  rw [sec4UnfilteredTraj_def]
  exact continuous_const.add (K.toEuclideanLin.toContinuousLinearMap.continuous.comp
    (intervalIntegral.continuous_primitive (intervalIntegrable_unitVectorPhi_demodM ω) 0))

/-- The explicit trajectory `sec4UnfilteredTraj K ω` solves the exact Carathéodory integral
equation of the unfiltered unit-vector system on all of `ℝ`. -/
theorem sec4UnfilteredTraj_integral_eq (K : Matrix (Fin 2) (Fin 2) ℝ) (ω t : ℝ) :
    sec4UnfilteredTraj K ω t - sec4ThetaHat0 =
      ∫ s in (0 : ℝ)..t, K.toEuclideanLin (unitVectorPhi (gradEst sec4QStar sec4ThetaStar sec4H0
        (sec4UnfilteredTraj K ω s) sec4A (fun i ↦ (sec4KFreq i : ℝ) * ω) s)) := by
  rw [sec4UnfilteredTraj_apply, add_sub_cancel_left]
  have hint := intervalIntegrable_unitVectorPhi_demodM ω 0 t
  have hcomm := K.toEuclideanLin.toContinuousLinearMap.intervalIntegral_comp_comm hint
  change K.toEuclideanLin.toContinuousLinearMap _ = _
  rw [← hcomm]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [sec4_unitVectorPhi_gradEst_eq]
  rfl

/-- At every time `t` where `demodM sec4A omegaVec t ≠ 0` (that is, away from the discrete common
zeros of `sin (ω t)` and `sin (7 ω t)`), `sec4UnfilteredTraj K ω` is classically differentiable
with exact ODE derivative `K.toEuclideanLin (unitVectorPhi (gradEst ...))`. -/
theorem sec4UnfilteredTraj_hasDerivAt (K : Matrix (Fin 2) (Fin 2) ℝ) {ω t : ℝ}
    (hdemod : demodM sec4A (fun i ↦ (sec4KFreq i : ℝ) * ω) t ≠ 0) :
    HasDerivAt (sec4UnfilteredTraj K ω) (K.toEuclideanLin (unitVectorPhi
      (gradEst sec4QStar sec4ThetaStar sec4H0 (sec4UnfilteredTraj K ω t) sec4A
        (fun i ↦ (sec4KFreq i : ℝ) * ω) t))) t := by
  set f : ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun s ↦ unitVectorPhi (demodM sec4A (fun i ↦ (sec4KFreq i : ℝ) * ω) s)
  have hcont_phi : ContinuousAt (unitVectorPhi (n := 2))
      (demodM sec4A (fun i ↦ (sec4KFreq i : ℝ) * ω) t) := by
    rw [unitVectorPhi_def]
    exact (continuousAt_id.norm.inv₀ (norm_ne_zero_iff.mpr hdemod)).smul continuousAt_id
  have hcont_f : ContinuousAt f t :=
    hcont_phi.comp (continuous_demodM sec4A _).continuousAt
  have hmeas_f : StronglyMeasurableAtFilter f (𝓝 t) :=
    (stronglyMeasurable_unitVectorPhi_demodM ω).stronglyMeasurableAtFilter
  have hprim : HasDerivAt (fun u ↦ ∫ s in (0 : ℝ)..u, f s) (f t) t :=
    intervalIntegral.integral_hasDerivAt_right (intervalIntegrable_unitVectorPhi_demodM ω 0 t)
      hmeas_f hcont_f
  have hderiv := (K.toEuclideanLin.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
    hprim).const_add sec4ThetaHat0
  refine hderiv.congr_deriv ?_
  rw [sec4_unitVectorPhi_gradEst_eq]
  rfl

/-- For **every** trajectory `thetaHat` solving the Carathéodory integral equation of the
unfiltered gradient-based unit-vector control law on `[0, ∞)` from `sec4ThetaHat0`, `thetaHat t`
remains within `‖K‖ * (2π / ω)` of `sec4ThetaHat0` for all `t ≥ 0`. In particular, whenever
`ω > 4π ‖K‖`, the plant input `θ(t) = thetaHat t + S(t)` stays at distance at least `1` from
`sec4ThetaStar` for all `t ≥ 0`, refuting convergence to an `O(a + 1/ω)` neighborhood. -/
theorem sec4_unfiltered_trajectory_fails_to_converge
    {K : Matrix (Fin 2) (Fin 2) ℝ} {ω : ℝ} (hω : 0 < ω)
    {thetaHat : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hsol : ∀ t ≥ 0, thetaHat t - sec4ThetaHat0 =
      ∫ s in (0 : ℝ)..t, K.toEuclideanLin (unitVectorPhi (gradEst sec4QStar sec4ThetaStar sec4H0
        (thetaHat s) sec4A (fun i ↦ (sec4KFreq i : ℝ) * ω) s))) :
    (∀ t ≥ 0, ‖thetaHat t - sec4ThetaHat0‖ ≤
      ‖K.toEuclideanLin.toContinuousLinearMap‖ * (2 * Real.pi / ω)) ∧
    (4 * Real.pi * ‖K.toEuclideanLin.toContinuousLinearMap‖ < ω →
      ∀ t ≥ 0, 1 ≤ ‖thetaHat t + ditherS sec4A (fun i ↦ (sec4KFreq i : ℝ) * ω) t -
        sec4ThetaStar‖) := by
  have hbound : ∀ t ≥ 0, ‖thetaHat t - sec4ThetaHat0‖ ≤
      ‖K.toEuclideanLin.toContinuousLinearMap‖ * (2 * Real.pi / ω) := by
    intro t ht
    have hcongr :
        (∫ s in (0 : ℝ)..t, K.toEuclideanLin (unitVectorPhi (gradEst sec4QStar sec4ThetaStar
          sec4H0 (thetaHat s) sec4A (fun i ↦ (sec4KFreq i : ℝ) * ω) s))) =
        ∫ s in (0 : ℝ)..t, K.toEuclideanLin.toContinuousLinearMap
          (unitVectorPhi (demodM sec4A (fun i ↦ (sec4KFreq i : ℝ) * ω) s)) :=
      intervalIntegral.integral_congr fun s _ ↦ by rw [sec4_unitVectorPhi_gradEst_eq]; rfl
    have hint_eq : thetaHat t - sec4ThetaHat0 = K.toEuclideanLin.toContinuousLinearMap
        (∫ s in (0 : ℝ)..t, unitVectorPhi (demodM sec4A (fun i ↦ (sec4KFreq i : ℝ) * ω) s)) := by
      rw [hsol t ht, hcongr, K.toEuclideanLin.toContinuousLinearMap.intervalIntegral_comp_comm
        (intervalIntegrable_unitVectorPhi_demodM ω 0 t)]
    rw [hint_eq]
    exact (K.toEuclideanLin.toContinuousLinearMap.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (norm_integral_unitVectorPhi_demodM_le hω t) (norm_nonneg _))
  refine ⟨hbound, fun hω_large t ht ↦ ?_⟩
  have hinit_sq : (2 : ℝ) ^ 2 ≤ ‖sec4ThetaHat0 - sec4ThetaStar‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, sec4ThetaHat0_def, sec4ThetaStar_def,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num
  have hinit : 2 ≤ ‖sec4ThetaHat0 - sec4ThetaStar‖ :=
    le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) hinit_sq
  have hdither_sq :
      ‖ditherS sec4A (fun i ↦ (sec4KFreq i : ℝ) * ω) t‖ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [ditherS_apply, Real.norm_eq_abs, sq_abs, sec4A_def, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_pow]
    have h0 := Real.sin_sq_le_one ((sec4KFreq 0 : ℝ) * ω * t)
    have h1 := Real.sin_sq_le_one ((sec4KFreq 1 : ℝ) * ω * t)
    nlinarith
  have hdither : ‖ditherS sec4A (fun i ↦ (sec4KFreq i : ℝ) * ω) t‖ ≤ 1 / 2 :=
    le_of_pow_le_pow_left₀ two_ne_zero (by norm_num) hdither_sq
  have hdrift : ‖thetaHat t - sec4ThetaHat0‖ ≤ 1 / 2 := by
    refine (hbound t ht).trans ?_
    rw [mul_div_assoc', div_le_div_iff₀ hω (by norm_num : (0 : ℝ) < 2)]
    linarith
  have htri : ‖sec4ThetaHat0 - sec4ThetaStar‖ ≤
      ‖thetaHat t + ditherS sec4A (fun i ↦ (sec4KFreq i : ℝ) * ω) t - sec4ThetaStar‖ +
        ‖thetaHat t - sec4ThetaHat0‖ +
        ‖ditherS sec4A (fun i ↦ (sec4KFreq i : ℝ) * ω) t‖ := by
    have hsum : sec4ThetaHat0 - sec4ThetaStar =
        (thetaHat t + ditherS sec4A (fun i ↦ (sec4KFreq i : ℝ) * ω) t - sec4ThetaStar) +
          (-(thetaHat t - sec4ThetaHat0) +
            (-ditherS sec4A (fun i ↦ (sec4KFreq i : ℝ) * ω) t)) := by abel
    calc ‖sec4ThetaHat0 - sec4ThetaStar‖
        ≤ ‖thetaHat t + ditherS sec4A (fun i ↦ (sec4KFreq i : ℝ) * ω) t - sec4ThetaStar‖ +
            ‖-(thetaHat t - sec4ThetaHat0) +
              (-ditherS sec4A (fun i ↦ (sec4KFreq i : ℝ) * ω) t)‖ := by
          conv_lhs => rw [hsum]
          exact norm_add_le _ _
      _ ≤ ‖thetaHat t + ditherS sec4A (fun i ↦ (sec4KFreq i : ℝ) * ω) t - sec4ThetaStar‖ +
            (‖-(thetaHat t - sec4ThetaHat0)‖ +
              ‖-ditherS sec4A (fun i ↦ (sec4KFreq i : ℝ) * ω) t‖) := by
          gcongr
          exact norm_add_le _ _
      _ = _ := by rw [norm_neg, norm_neg]; ring
  linarith

/-- Concrete non-vacuous instantiation on the explicit Carathéodory trajectory
`sec4UnfilteredTraj K ω`. -/
theorem sec4_unfiltered_explicit_traj_fails_to_converge
    (K : Matrix (Fin 2) (Fin 2) ℝ) {ω : ℝ} (hω : 0 < ω) :
    Continuous (sec4UnfilteredTraj K ω) ∧
      sec4UnfilteredTraj K ω 0 = sec4ThetaHat0 ∧
      (∀ t ≥ 0, ‖sec4UnfilteredTraj K ω t - sec4ThetaHat0‖ ≤
        ‖K.toEuclideanLin.toContinuousLinearMap‖ * (2 * Real.pi / ω)) ∧
      (4 * Real.pi * ‖K.toEuclideanLin.toContinuousLinearMap‖ < ω →
        ∀ t ≥ 0, 1 ≤ ‖sec4UnfilteredTraj K ω t + ditherS sec4A (fun i ↦ (sec4KFreq i : ℝ) * ω) t -
          sec4ThetaStar‖) :=
  have hfail := sec4_unfiltered_trajectory_fails_to_converge hω
    (fun t _ ↦ sec4UnfilteredTraj_integral_eq K ω t)
  ⟨continuous_sec4UnfilteredTraj K ω, sec4UnfilteredTraj_zero K ω, hfail.1, hfail.2⟩

end UnfilteredCounterexample

/-! ### 3. Diagonal Oscillation Matrix Typo -/

section DeltaDiagonalTypo

/-- Counterexample refuting the printed diagonal formula $\Delta_{ii} = 1 - \cos(2\omega_i t)$:
at $a_1 = 1$, $\omega_1 = 1$, $t = 0$, the outer product $M(0)S(0)^\top$ has $(0,0)$-entry $0$
whereas $1 + (1 - \cos(2\cdot 1\cdot 0)) = 1 \neq 0$, and the $(2\pi)$-period average of
$t \mapsto 1 - \cos(2t)$ equals $1 \neq 0$ (whereas `periodAverage_deltaMat` vanishes). -/
theorem printedDeltaDiag_ne_demod_dither :
    (Matrix.vecMulVec (demodM ![1] ![1] 0).ofLp (ditherS ![1] ![1] 0).ofLp) 0 0 = 0 ∧
      1 + (1 - Real.cos (2 * 1 * 0)) = (1 : ℝ) ∧
      (Matrix.vecMulVec (demodM ![1] ![1] 0).ofLp (ditherS ![1] ![1] 0).ofLp) 0 0 ≠
        1 + (1 - Real.cos (2 * 1 * 0)) ∧
      Dynamics.periodAverage (2 * Real.pi) (fun t ↦ 1 - Real.cos (2 * t)) = 1 ∧
      Dynamics.periodAverage (2 * Real.pi) (fun t ↦ deltaMat ![1] ![1] t 0 0) = 0 := by
  have hval0 : (Matrix.vecMulVec (demodM ![1] ![1] 0).ofLp (ditherS ![1] ![1] 0).ofLp) 0 0 = 0 := by
    simp [Matrix.vecMulVec_apply, demodM_apply, ditherS_apply]
  have hval1 : 1 + (1 - Real.cos (2 * 1 * 0)) = (1 : ℝ) := by norm_num
  have havg_printed :
      Dynamics.periodAverage (2 * Real.pi) (fun t ↦ 1 - Real.cos (2 * t)) = 1 := by
    have hcos : Dynamics.periodAverage (2 * Real.pi) (fun t ↦ Real.cos (2 * t)) = 0 := by
      simpa only [← Dynamics.phaseAverage_eq_periodAverage, Int.cast_ofNat] using
        ODE.phaseAverage_cos_int_mul (k := 2) (by decide)
    rw [Dynamics.periodAverage_sub (continuous_const.intervalIntegrable _ _)
        ((by fun_prop : Continuous _).intervalIntegrable _ _),
      Dynamics.periodAverage_const Real.two_pi_pos.ne', hcos, sub_zero]
  have havg_true : Dynamics.periodAverage (2 * Real.pi) (fun t ↦ deltaMat ![1] ![1] t 0 0) = 0 := by
    have hk : IsNonResonantFreqs (![1] : Fin 1 → ℕ) := by
      rw [isNonResonantFreqs_iff]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> decide
    have hpa := periodAverage_deltaMat (n := 1) (omega := 1) (T := 2 * Real.pi) zero_lt_one
      (by ring) hk ![1] 0 0
    have hfun : (fun r : Fin 1 ↦ ((![1] r : ℕ) : ℝ) * 1) = ![1] :=
      funext fun r ↦ by fin_cases r; simp
    simpa only [hfun] using hpa
  refine ⟨hval0, hval1, ?_, havg_printed, havg_true⟩
  rw [hval0, hval1]
  exact zero_ne_one

end DeltaDiagonalTypo

/-! ### 4. Remainder Derivative Omission -/

section RemainderDerivativeOmission

/-- As-printed remainder expression from `eq:resto_grad_derivado` with the undifferentiated
term `((1 / 2) * ⟪thetaTilde, H thetaTilde⟫) • demodM a omega t` instead of differentiating
`((1 / 2) * ⟪thetaTilde, H thetaTilde⟫) • demodM a omega t` with respect to `t`. -/
noncomputable def printedGradEstRemainder {n : ℕ} (qStar : ℝ)
    (thetaStar : EuclideanSpace ℝ (Fin n)) (H : Matrix (Fin n) (Fin n) ℝ)
    (thetaHat : EuclideanSpace ℝ (Fin n)) (a omega : Fin n → ℝ) (t : ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  qStar • demodMDeriv a omega t +
    (deltaMatDeriv a omega t * H).toEuclideanLin (thetaTilde thetaHat thetaStar) +
    (1 / 2 : ℝ) • H.toEuclideanLin (ditherSDeriv a omega t) +
    (1 / 2 : ℝ) • (deltaMatDeriv a omega t * H).toEuclideanLin (ditherS a omega t) +
    (1 / 2 : ℝ) • (deltaMat a omega t * H).toEuclideanLin (ditherSDeriv a omega t) +
    ((1 / 2 : ℝ) * ⟪thetaTilde thetaHat thetaStar,
      H.toEuclideanLin (thetaTilde thetaHat thetaStar)⟫_ℝ) • demodM a omega t

/-- Definitional expansion of `printedGradEstRemainder`. -/
lemma printedGradEstRemainder_def {n : ℕ} (qStar : ℝ) (thetaStar : EuclideanSpace ℝ (Fin n))
    (H : Matrix (Fin n) (Fin n) ℝ) (thetaHat : EuclideanSpace ℝ (Fin n))
    (a omega : Fin n → ℝ) :
    printedGradEstRemainder qStar thetaStar H thetaHat a omega = fun t ↦
      qStar • demodMDeriv a omega t +
        (deltaMatDeriv a omega t * H).toEuclideanLin (thetaTilde thetaHat thetaStar) +
        (1 / 2 : ℝ) • H.toEuclideanLin (ditherSDeriv a omega t) +
        (1 / 2 : ℝ) • (deltaMatDeriv a omega t * H).toEuclideanLin (ditherS a omega t) +
        (1 / 2 : ℝ) • (deltaMat a omega t * H).toEuclideanLin (ditherSDeriv a omega t) +
        ((1 / 2 : ℝ) * ⟪thetaTilde thetaHat thetaStar,
          H.toEuclideanLin (thetaTilde thetaHat thetaStar)⟫_ℝ) • demodM a omega t := rfl

/-- Evaluation of `printedGradEstRemainder` at time `t`. -/
@[simp, grind =]
lemma printedGradEstRemainder_apply {n : ℕ} (qStar : ℝ) (thetaStar : EuclideanSpace ℝ (Fin n))
    (H : Matrix (Fin n) (Fin n) ℝ) (thetaHat : EuclideanSpace ℝ (Fin n))
    (a omega : Fin n → ℝ) (t : ℝ) :
    printedGradEstRemainder qStar thetaStar H thetaHat a omega t =
      qStar • demodMDeriv a omega t +
        (deltaMatDeriv a omega t * H).toEuclideanLin (thetaTilde thetaHat thetaStar) +
        (1 / 2 : ℝ) • H.toEuclideanLin (ditherSDeriv a omega t) +
        (1 / 2 : ℝ) • (deltaMatDeriv a omega t * H).toEuclideanLin (ditherS a omega t) +
        (1 / 2 : ℝ) • (deltaMat a omega t * H).toEuclideanLin (ditherSDeriv a omega t) +
        ((1 / 2 : ℝ) * ⟪thetaTilde thetaHat thetaStar,
          H.toEuclideanLin (thetaTilde thetaHat thetaStar)⟫_ℝ) • demodM a omega t := rfl

/-- Counterexample refuting the undifferentiated bracketed term in `eq:resto_grad_derivado` on
the Section 4 numerical plant (`sec4QStar`, `sec4ThetaStar`, `sec4H0`, `sec4A`, `sec4KFreq`,
$\omega = 10$, constant $\hat{\theta}(t) = \hat{\theta}(0)$ with $u = 0$, at $t = 0$): the
difference between `gradEstRemainder` and `printedGradEstRemainder` in coordinate `0` equals
`16500 ≠ 0`, so `eq:grad_derivado` with `printedGradEstRemainder` fails `HasDerivAt` at `t = 0`
(whereas `hasDerivAt_gradEst` with `gradEstRemainder` holds). -/
theorem printedGradEstRemainder_ne_deriv :
    let omegaVec : Fin 2 → ℝ := fun i ↦ (sec4KFreq i : ℝ) * 10
    (gradEstRemainder sec4QStar sec4ThetaStar sec4H0 sec4ThetaHat0 0 sec4A omegaVec 0 -
      printedGradEstRemainder sec4QStar sec4ThetaStar sec4H0 sec4ThetaHat0 sec4A omegaVec 0) 0 =
      (16500 : ℝ) ∧
    ¬ HasDerivAt
      (fun s ↦ gradEst sec4QStar sec4ThetaStar sec4H0 sec4ThetaHat0 sec4A omegaVec s)
      (sec4H0.toEuclideanLin 0 +
        (deltaMat sec4A omegaVec 0 * sec4H0).toEuclideanLin 0 +
        printedGradEstRemainder sec4QStar sec4ThetaStar sec4H0 sec4ThetaHat0 sec4A omegaVec 0)
      0 := by
  dsimp only
  set omegaVec : Fin 2 → ℝ := fun i ↦ (sec4KFreq i : ℝ) * 10
  have hdiff0 : (gradEstRemainder sec4QStar sec4ThetaStar sec4H0 sec4ThetaHat0 0
      sec4A omegaVec 0 - printedGradEstRemainder sec4QStar sec4ThetaStar sec4H0
      sec4ThetaHat0 sec4A omegaVec 0) 0 = (16500 : ℝ) := by
    have hdemod0 : demodM sec4A omegaVec 0 = 0 := by
      ext i; simp [demodM_apply]
    have hdm0 : demodMDeriv sec4A omegaVec 0 0 = 200 := by
      simp [demodMDeriv_apply, omegaVec, sec4A_def, sec4KFreq_def]
      norm_num
    have hinner : ⟪thetaTilde sec4ThetaHat0 sec4ThetaStar,
        sec4H0.toEuclideanLin (thetaTilde sec4ThetaHat0 sec4ThetaStar)⟫_ℝ = 165 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toLpLin_apply, WithLp.ofLp_toLp,
        star_trivial, dotProduct_comm]
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, thetaTilde_apply, PiLp.sub_apply,
        sec4ThetaHat0_def, sec4ThetaStar_def, sec4H0_def, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      norm_num
    simp only [PiLp.sub_apply, gradEstRemainder_apply, printedGradEstRemainder_apply,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hdemod0, PiLp.zero_apply, mul_zero,
      add_zero, map_zero, hinner, hdm0]
    ring
  refine ⟨hdiff0, fun hprinted ↦ ?_⟩
  have hH_symm : sec4H0.IsSymm := Matrix.isHermitian_iff_isSymm.mp sec4H0_posDef.isHermitian
  have ha_ne : ∀ i, sec4A i ≠ 0 := fun i ↦ by fin_cases i <;> norm_num [sec4A_def]
  have htrue := hasDerivAt_gradEst hH_symm ha_ne sec4QStar sec4ThetaStar
    (thetaHat := fun _ ↦ sec4ThetaHat0) (u := 0) omegaVec (t := 0) (hasDerivAt_const 0 _)
  have heq := htrue.unique hprinted
  have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
  have hdiff0_coord : (gradEstRemainder sec4QStar sec4ThetaStar sec4H0 sec4ThetaHat0 0 sec4A
      omegaVec 0) 0 - (printedGradEstRemainder sec4QStar sec4ThetaStar sec4H0 sec4ThetaHat0
      sec4A omegaVec 0) 0 = 16500 := by
    simpa only [PiLp.sub_apply] using hdiff0
  simp only [PiLp.add_apply] at hcoord
  linarith [hdiff0_coord]

end RemainderDerivativeOmission

end Papers.arxiv_2504_07251
