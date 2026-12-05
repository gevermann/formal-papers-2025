module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hardy Pinto, Tiago Roux Oliveira, Liu Hsu,
   "Sliding Mode Control for Uncertain Systems with Time-Varying Delays via Predictor Feedback
   and Super-Twisting Observer", arXiv:2507.21281, https://arxiv.org/abs/2507.21281. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_21281.PlantAndPredictor
public import Papers.arxiv_2507_21281.StabilityAnalysis
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Numerical Example and Joint Parameter Verification

Formalization of Section 5 (`Numerical Example`, Eqs. (48)–(49)) of Pinto, Oliveira, and Hsu
(`arXiv:2507.21281`) under standard Lean axioms, establishing intended-domain non-vacuity and
joint parameter consistency on the benchmark two-state system with `n₁ = Fin 1`, `n₂ = Fin 1`,
`m = Fin 1`, and `h = Fin 2`:

1. **Benchmark system matrices and Lyapunov certificate**: plant matrices `exA₁₁`, `exA₁₂`,
   `exA₂₁`, `exA₂₂`, input matrix `exB₁`, sliding surface gain `exS₂`, uncertainty distribution
   matrices `exD₁`, `exD₂`, and Lyapunov certificate `exP₂ = [1 / 28]` with
   `exP₂_posDef.isHermitian.maxEigenvalue = 1 / 28`.
2. **Time-varying fault, delay, and matched uncertainty**: actuator fault
   `exFault t = 0.1 sin(2t) + 0.2 cos(3t)`, output delay `exDelay t = 0.4 + 0.1 sin(t)`, and
   state-proportional parametric uncertainty `exUncertainty x t = x` (`Eq. (49)`).
3. **Joint verification of standing assumptions and repaired small-gain design**: uniform fault
   bound `IsBoundedFault exFault (3 / 10)`, admissibility `IsAdmissibleDelay exDelay (1 / 10)`,
   full column rank of `exB₁` and `fullB exB₁` with `exB₁.pinv = 1`, explicit two-step
   controllability `Matrix.IsControllable (fullA exA₁₁ exA₁₂ exA₂₁ exA₂₂) (fullB exB₁)`,
   matched uncertainty bound `IsMatchedParamUncertainty exUncertainty 1`, positive definiteness
   of `exP₂`, the reduced-order Lyapunov equation `exP₂ * Ā₂₂ + Ā₂₂ᵀ * exP₂ = -1`, kernel bound
   `‖exp(s • exA₂₂) * exD₂‖ ≤ 1` on `[0, 1 / 2]`, and the repaired Eq. (46) small-gain
   condition with `τMax = 1 / 2`, `φ = 11 / 10`, `M = 1`, `deltaBar = 1`.
4. **Non-vacuity witnesses**: genuine non-degenerate witnesses `exTheorem1_nonvacuous_witness`
   (piecewise-smooth corner trajectory reaching `s(t) = 0` in finite time from `s(0) ≠ 0`) and
   `exCorollary1_nonvacuous_witness` (non-zero exponentially decaying closed-loop trajectory on the
   Section 5 plant matrices with non-zero matched uncertainty).

## Main declarations

- `exA₁₁`, `exA₁₂`, `exA₂₁`, `exA₂₂`, `exB₁`, `exS₂`, `exD₁`, `exD₂`, `exP₂`.
- `exFault`, `exDelay`, `exUncertainty`.
- `exFault_isBoundedFault`, `exDelay_isAdmissibleDelay`, `exB₁_hasFullColumnRank`,
  `exFullB_hasFullColumnRank`, `exMoorePenrose_eq`, `exSystem_isControllable`,
  `exUncertainty_isMatched`, `exP₂_posDef`, `exP₂_lyapunov_eq`, `exP₂_maxEigenvalue`.
- `exBenchmark_standing_assumptions`, `exPredErrorX2_norm_le`, `exFault_reconstruction`,
  `exCorollary1_kernel_norm_le`, `exCorollary1_smallGain_holds`,
  `exTheorem1_nonvacuous_witness`, `exCorollary1_nonvacuous_witness`.

## Source correspondence

In `main.tex` (`arXiv:2507.21281`, Section 5, lines 626–670):
- Eq. (48) (lines 628–647): `exA₁₁`, `exA₁₂`, `exA₂₁`, `exA₂₂`, `exB₁`, `exA_entries`.
- Line 649: `exFault`, `exDelay`, `exS₁`, `exS₂`, `exK₁`, `exK₂`, `exK₃`, `exK₄`, `exRhoNominal`.
- Eq. (49) and line 667: `exD₁`, `exD₂`, `exUncertainty`, `exRhoUncertain`.

## Formalization notes

None for Section 5; the general Eq. (11) supremum repair from `PlantAndPredictor` and the
repaired Eq. (46) small-gain condition from `StabilityAnalysis` are instantiated here in
`exPredErrorX2_norm_le` and `exCorollary1_smallGain_holds`.
-/

@[expose] public section

open Filter MeasureTheory WithLp
open scoped Matrix Matrix.Norms.L2Operator RealInnerProductSpace Topology

namespace Papers.arxiv_2507_21281

/-! ### Section 5.1: Benchmark Plant Matrices and Design Constants (Eqs. 48–49) -/

section BenchmarkMatrices

/-- Upper-left plant block `A₁₁ = [-1]` in Eq. (48). -/
def exA₁₁ : Matrix (Fin 1) (Fin 1) ℝ := fun _ _ ↦ -1

/-- Upper-right plant block `A₁₂ = [1]` in Eq. (48). -/
def exA₁₂ : Matrix (Fin 1) (Fin 1) ℝ := fun _ _ ↦ 1

/-- Lower-left plant block `A₂₁ = [-3]` in Eq. (48). -/
def exA₂₁ : Matrix (Fin 1) (Fin 1) ℝ := fun _ _ ↦ -3

/-- Lower-right plant block `A₂₂ = [1]` in Eq. (48). -/
def exA₂₂ : Matrix (Fin 1) (Fin 1) ℝ := fun _ _ ↦ 1

/-- Actuated input block `B₁ = [1]` in Eq. (48). -/
def exB₁ : Matrix (Fin 1) (Fin 1) ℝ := fun _ _ ↦ 1

/-- First sliding-surface gain block `S₁ = [1]` from `S = [1  -5]` (line 649). -/
def exS₁ : Matrix (Fin 1) (Fin 1) ℝ := fun _ _ ↦ 1

/-- Second sliding-surface gain block `S₂ = [-5]` from `S = [1  -5]` (line 649). -/
def exS₂ : Matrix (Fin 1) (Fin 1) ℝ := fun _ _ ↦ -5

/-- Upper uncertainty distribution block `D₁ = [0.4  0.4]` in Eq. (49). -/
noncomputable def exD₁ : Matrix (Fin 1) (Fin 2) ℝ := fun _ _ ↦ (2 / 5 : ℝ)

/-- Lower uncertainty distribution block `D₂ = [0.4  0.4]` in Eq. (49). -/
noncomputable def exD₂ : Matrix (Fin 1) (Fin 2) ℝ := fun _ _ ↦ (2 / 5 : ℝ)

/-- Symmetric positive-definite Lyapunov matrix `P₂ = [1 / 28]` solving
`P₂ Ā₂₂ + Ā₂₂ᵀ P₂ = -I` for `Ā₂₂ = A₂₂ - A₂₁ S₂ = [-14]`. -/
noncomputable def exP₂ : Matrix (Fin 1) (Fin 1) ℝ := fun _ _ ↦ (1 / 28 : ℝ)

/-- STA observer gain `k₁ = 5` (line 649). -/
def exK₁ : ℝ := 5

/-- STA observer gain `k₂ = 2` (line 649). -/
def exK₂ : ℝ := 2

/-- STA observer gain `k₃ = 5` (line 649). -/
def exK₃ : ℝ := 5

/-- STA observer gain `k₄ = 2` (line 649). -/
def exK₄ : ℝ := 2

/-- Nominal sliding-mode relay gain `ρ = 2` for `δ ≡ 0` (line 649). -/
def exRhoNominal : ℝ := 2

/-- Robust sliding-mode relay gain `ρ = 5` for `δ(x, t) = x` (line 667). -/
def exRhoUncertain : ℝ := 5

/-- Reduced-order sliding-mode system matrix `Ā₂₂ = A₂₂ - A₂₁ S₂ = [-14]`. -/
def exClosedLoopA₂₂ : Matrix (Fin 1) (Fin 1) ℝ :=
  exA₂₂ - exA₂₁ * exS₂

@[simp]
lemma exB₁_eq_one : exB₁ = 1 := by
  ext i j
  fin_cases i
  fin_cases j
  simp [exB₁]

lemma exA₂₂_eq_one : exA₂₂ = 1 := by
  ext i j
  fin_cases i
  fin_cases j
  simp [exA₂₂]

lemma exA_entries :
    fullA exA₁₁ exA₁₂ exA₂₁ exA₂₂ (Sum.inl 0) (Sum.inl 0) = -1 ∧
    fullA exA₁₁ exA₁₂ exA₂₁ exA₂₂ (Sum.inl 0) (Sum.inr 0) = 1 ∧
    fullA exA₁₁ exA₁₂ exA₂₁ exA₂₂ (Sum.inr 0) (Sum.inl 0) = -3 ∧
    fullA exA₁₁ exA₁₂ exA₂₁ exA₂₂ (Sum.inr 0) (Sum.inr 0) = 1 :=
  ⟨rfl, rfl, rfl, rfl⟩

lemma exClosedLoopA₂₂_entry : exClosedLoopA₂₂ 0 0 = -14 := by
  simp [exClosedLoopA₂₂, exA₂₂, exA₂₁, exS₂, Matrix.mul_apply]
  norm_num

/-- `exP₂ = [1 / 28]` is symmetric positive definite (`P₂ > 0`). -/
theorem exP₂_posDef : exP₂.PosDef := by
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i
    fin_cases j
    simp [exP₂]
  · intro x hx
    have hx₀ : x 0 ≠ 0 := by
      intro h0
      apply hx
      refine Finsupp.ext fun i ↦ ?_
      fin_cases i
      exact h0
    have hsum : (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * exP₂ i j * xj) =
        (1 / 28 : ℝ) * x 0 ^ 2 := by
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
      simp [exP₂]
      ring
    rw [hsum]
    positivity

/-- `exP₂ = [1 / 28]` satisfies the continuous-time Lyapunov equation
`P₂ (A₂₂ - A₂₁ S₂) + (A₂₂ - A₂₁ S₂)ᵀ P₂ = -I`. -/
theorem exP₂_lyapunov_eq :
    exP₂ * (exA₂₂ - exA₂₁ * exS₂) + (exA₂₂ - exA₂₁ * exS₂)ᵀ * exP₂ = -1 := by
  ext i j
  fin_cases i
  fin_cases j
  simp [exP₂, exA₂₂, exA₂₁, exS₂, Matrix.mul_apply]
  norm_num

/-- Exact largest eigenvalue `λ_max(exP₂) = 1 / 28` via `PosSemidef.l2_opNorm_eq_maxEigenvalue`
and the upper Rayleigh bound. -/
theorem exP₂_maxEigenvalue : exP₂_posDef.isHermitian.maxEigenvalue = 1 / 28 := by
  have hP₂_mulVec : ∀ x : EuclideanSpace ℝ (Fin 1), mulVecE exP₂ x = (1 / 28 : ℝ) • x := by
    intro x
    ext i
    fin_cases i
    simp [mulVecE_def, exP₂, Matrix.mulVec, dotProduct]
  have hle : exP₂_posDef.isHermitian.maxEigenvalue ≤ 1 / 28 := by
    rw [← exP₂_posDef.posSemidef.l2_opNorm_eq_maxEigenvalue, ← Matrix.l2_opNorm_toEuclideanCLM]
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x ↦ ?_
    change ‖mulVecE exP₂ x‖ ≤ (1 / 28 : ℝ) * ‖x‖
    rw [hP₂_mulVec x, norm_smul, Real.norm_of_nonneg (by norm_num)]
  have hge : (1 / 28 : ℝ) ≤ exP₂_posDef.isHermitian.maxEigenvalue := by
    let e : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ 1)
    have hnorm : ‖e‖ ^ 2 = 1 := by simp [e, EuclideanSpace.norm_sq_eq]
    have hlyap_e : lyapunovQuad exP₂ e = 1 / 28 := by
      rw [lyapunovQuad_def, hP₂_mulVec e, inner_smul_right, real_inner_self_eq_norm_sq,
        hnorm, mul_one]
    have hray := lyapunovQuad_le_lambdaMax_mul_norm_sq exP₂_posDef.isHermitian e
    rw [hlyap_e, hnorm, mul_one] at hray
    exact hray
  exact le_antisymm hle hge

end BenchmarkMatrices

/-! ### Section 5.2: Time-Varying Fault, Delay, and Matched Uncertainty -/

section SignalsAndUncertainty

/-- Benchmark actuator fault `d(t) = 0.1 sin(2t) + 0.2 cos(3t)` (line 649). -/
noncomputable def exFault (t : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (fun _ ↦ (1 / 10 : ℝ) * Real.sin (2 * t) + (1 / 5 : ℝ) * Real.cos (3 * t))

/-- Benchmark time-varying measurement delay `τ(t) = 0.4 + 0.1 sin(t)` (line 649). -/
noncomputable def exDelay (t : ℝ) : ℝ :=
  (2 / 5 : ℝ) + (1 / 10 : ℝ) * Real.sin t

/-- Benchmark matched parametric uncertainty `δ(x, t) = x` in Eq. (49), packing `(x₁, x₂)`
into `ℝ²`. -/
def exUncertainty (x : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) (_ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun j : Fin 2 ↦ if j = 0 then x (Sum.inl 0) else x (Sum.inr 0))

/-- Assumption `(A.2)` on the benchmark fault: `‖exFault t‖ ≤ 3 / 10` for all `t : ℝ`. -/
theorem exFault_isBoundedFault : IsBoundedFault exFault (3 / 10) := by
  intro t
  have hnorm : ‖exFault t‖ =
      |(1 / 10 : ℝ) * Real.sin (2 * t) + (1 / 5 : ℝ) * Real.cos (3 * t)| := by
    simp [exFault, EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs]
  rw [hnorm]
  have hsin : |Real.sin (2 * t)| ≤ 1 := Real.abs_sin_le_one (2 * t)
  have hcos : |Real.cos (3 * t)| ≤ 1 := Real.abs_cos_le_one (3 * t)
  calc
    |(1 / 10 : ℝ) * Real.sin (2 * t) + (1 / 5 : ℝ) * Real.cos (3 * t)|
      ≤ |(1 / 10 : ℝ) * Real.sin (2 * t)| + |(1 / 5 : ℝ) * Real.cos (3 * t)| :=
        abs_add_le _ _
    _ = (1 / 10 : ℝ) * |Real.sin (2 * t)| + (1 / 5 : ℝ) * |Real.cos (3 * t)| := by
        rw [abs_mul, abs_mul, abs_of_pos (show (0 : ℝ) < 1 / 10 by norm_num),
          abs_of_pos (show (0 : ℝ) < 1 / 5 by norm_num)]
    _ ≤ (1 / 10 : ℝ) * 1 + (1 / 5 : ℝ) * 1 := by
        linarith
    _ = (3 / 10 : ℝ) := by norm_num

/-- Lower envelope `0.3 ≤ τ(t)` of the benchmark delay. -/
theorem exDelay_lower (t : ℝ) : (3 / 10 : ℝ) ≤ exDelay t := by
  have hsin : -1 ≤ Real.sin t := Real.neg_one_le_sin t
  dsimp [exDelay]
  linarith

/-- Upper envelope `τ(t) ≤ 0.5` of the benchmark delay. -/
theorem exDelay_upper (t : ℝ) : exDelay t ≤ (1 / 2 : ℝ) := by
  have hsin : Real.sin t ≤ 1 := Real.sin_le_one t
  dsimp [exDelay]
  linarith

/-- Pointwise derivative `τ'(t) = 0.1 cos(t)` of the benchmark delay. -/
theorem hasDerivAt_exDelay (t : ℝ) : HasDerivAt exDelay ((1 / 10 : ℝ) * Real.cos t) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ (2 / 5 : ℝ) + (1 / 10 : ℝ) * Real.sin s)
      ((1 / 10 : ℝ) * Real.cos t) t :=
    ((Real.hasDerivAt_sin t).const_mul (1 / 10 : ℝ)).const_add (2 / 5 : ℝ)
  exact h1

/-- Global differentiability of the benchmark delay `exDelay`. -/
theorem exDelay_differentiable : Differentiable ℝ exDelay :=
  fun t ↦ (hasDerivAt_exDelay t).differentiableAt

/-- Explicit formula `deriv exDelay t = 0.1 cos(t)`. -/
theorem deriv_exDelay (t : ℝ) : deriv exDelay t = (1 / 10 : ℝ) * Real.cos t :=
  (hasDerivAt_exDelay t).deriv

/-- Rate-of-variation bound `‖deriv exDelay t‖ ≤ 0.1` for all `t : ℝ`. -/
theorem norm_deriv_exDelay_le (t : ℝ) : ‖deriv exDelay t‖ ≤ (1 / 10 : ℝ) := by
  rw [deriv_exDelay, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num)]
  have hcos : |Real.cos t| ≤ 1 := Real.abs_cos_le_one t
  linarith

/-- Assumption `(A.3)` on the benchmark delay: `IsAdmissibleDelay exDelay (1 / 10)`. -/
theorem exDelay_isAdmissibleDelay : IsAdmissibleDelay exDelay (1 / 10) := by
  refine ⟨by norm_num, by norm_num, ?_, exDelay_differentiable, norm_deriv_exDelay_le⟩
  intro t
  linarith [exDelay_lower t]

/-- Norm identity `‖exUncertainty x t‖ = ‖x‖` for `δ(x, t) = x`. -/
theorem norm_exUncertainty_eq (x : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) (t : ℝ) :
    ‖exUncertainty x t‖ = ‖x‖ := by
  have hsq : ‖exUncertainty x t‖ ^ 2 = ‖x‖ ^ 2 := by
    simp [exUncertainty, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fintype.sum_sum_type]
  nlinarith [norm_nonneg (exUncertainty x t), norm_nonneg x]

/-- Assumption `(A.6)` on the benchmark uncertainty: `IsMatchedParamUncertainty exUncertainty 1`. -/
theorem exUncertainty_isMatched : IsMatchedParamUncertainty exUncertainty 1 := by
  refine ⟨by norm_num, fun x t ↦ ?_⟩
  rw [norm_exUncertainty_eq, one_mul]

end SignalsAndUncertainty

/-! ### Section 5.3: Rank, Pseudoinverse, and Two-Step Controllability -/

section RankAndControllability

/-- Assumption `(A.5)` on `exB₁`: `exB₁ = [1]` has full column rank. -/
theorem exB₁_hasFullColumnRank : HasFullColumnRank exB₁ := by
  intro u v huv
  ext i
  fin_cases i
  have h0 := congr_fun huv 0
  simpa [exB₁, Matrix.mulVec, dotProduct] using h0

/-- Full input matrix `fullB exB₁ = [1; 0]` has full column rank. -/
theorem exFullB_hasFullColumnRank : HasFullColumnRank (fullB (n₂ := Fin 1) exB₁) :=
  (hasFullColumnRank_fullB_iff exB₁).mpr exB₁_hasFullColumnRank

/-- Left Moore–Penrose pseudoinverse `exB₁.pinv = [1]` via `Matrix.pinv_one`. -/
theorem exMoorePenrose_eq : exB₁.pinv = 1 := by
  rw [exB₁_eq_one, Matrix.pinv_one]

/-- Assumption `(A.4)` on `(exA, exB)`: the benchmark LTI pair `(fullA ..., fullB exB₁)` is
controllable, witnessed by explicit two-step state-to-state steering (`N = 2`). -/
theorem exSystem_isControllable :
    Matrix.IsControllable (fullA exA₁₁ exA₁₂ exA₂₁ exA₂₂) (fullB exB₁) := by
  rw [Matrix.isControllable_iff_forall_exists_control]
  intro x₀ x_f
  let u₀ : ℝ := -(2 * x₀ (Sum.inr 0) + x_f (Sum.inr 0)) / 3
  let u₁ : ℝ := x_f (Sum.inl 0) + 2 * x₀ (Sum.inl 0) + u₀
  refine ⟨2, fun k _ ↦ if k = 0 then u₀ else u₁, ?_⟩
  rw [Matrix.controlTrajectory_succ, Matrix.controlTrajectory_succ,
    Matrix.controlTrajectory_zero]
  ext k
  rcases k with i | j
  · fin_cases i
    simp [fullA_def, fullB_def, exA₁₁, exA₁₂, exA₂₁, exA₂₂, Matrix.mulVec, dotProduct,
      Fintype.sum_sum_type, u₀, u₁]
    ring
  · fin_cases j
    simp [fullA_def, fullB_def, exA₁₁, exA₁₂, exA₂₁, exA₂₂, Matrix.mulVec, dotProduct,
      Fintype.sum_sum_type, u₀]
    ring

end RankAndControllability

/-! ### Section 5.4: Joint Standing-Assumption Certificate and Repaired Small-Gain Check -/

section JointVerification

/-- Joint satisfaction of all standing assumptions `(A.2)`–`(A.6)` and Lyapunov design
conditions on the concrete non-degenerate benchmark plant of Eqs. (48)–(49). -/
theorem exBenchmark_standing_assumptions :
    IsBoundedFault exFault (3 / 10) ∧
    IsAdmissibleDelay exDelay (1 / 10) ∧
    Matrix.IsControllable (fullA exA₁₁ exA₁₂ exA₂₁ exA₂₂) (fullB exB₁) ∧
    HasFullColumnRank exB₁ ∧
    HasFullColumnRank (fullB (n₂ := Fin 1) exB₁) ∧
    IsMatchedParamUncertainty exUncertainty 1 ∧
    exP₂.PosDef ∧
    exP₂ * (exA₂₂ - exA₂₁ * exS₂) + (exA₂₂ - exA₂₁ * exS₂)ᵀ * exP₂ = -1 :=
  ⟨exFault_isBoundedFault, exDelay_isAdmissibleDelay, exSystem_isControllable,
    exB₁_hasFullColumnRank, exFullB_hasFullColumnRank, exUncertainty_isMatched,
    exP₂_posDef, exP₂_lyapunov_eq⟩

/-- Specialization of the residual predictor error bound `norm_predErrorX2_le` to the
benchmark parameters (`deltaBar = 1`, `exA₂₂ = [1]`, `exD₂ = [0.4  0.4]`). -/
theorem exPredErrorX2_norm_le
    {x₁ : ℝ → EuclideanSpace ℝ (Fin 1)} {x₂ : ℝ → EuclideanSpace ℝ (Fin 1)}
    {t M X : ℝ} (hM : 0 ≤ M)
    (hkernel : ∀ s ∈ Set.Icc (0 : ℝ) (exDelay t),
      ‖NormedSpace.exp (s • exA₂₂) * exD₂‖ ≤ M)
    (hx_bound : ∀ θ ∈ Set.Icc (t - exDelay t) t, ‖packState (x₁ θ) (x₂ θ)‖ ≤ X)
    (hint_norm : IntervalIntegrable
      (fun θ ↦ ‖mulVecE (NormedSpace.exp ((t - θ) • exA₂₂) * exD₂)
        (exUncertainty (packState (x₁ θ) (x₂ θ)) θ)‖)
      volume (t - exDelay t) t) :
    ‖∫ θ in (t - exDelay t)..t,
      mulVecE (NormedSpace.exp ((t - θ) • exA₂₂) * exD₂)
        (exUncertainty (packState (x₁ θ) (x₂ θ)) θ)‖ ≤
      exDelay t * M * X := by
  have hd : 0 ≤ exDelay t := by linarith [exDelay_lower t]
  have hbound := norm_predErrorX2_le exA₂₂ exD₂ hd hM exUncertainty_isMatched hkernel hx_bound
    hint_norm
  simpa [mul_one] using hbound

/-- Specialization of fault reconstruction `fault_reconstruction_of_zero_uncertainty` to the
nominal benchmark system (`δ ≡ 0`): on the STA sliding manifold (`x₁ - xHat₁ = 0` and
`x̃̇₁ = 0`), the observer integral state `xiHat` directly equals `exFault t`. -/
theorem exFault_reconstruction {x₁ xHat₁ xiHat : EuclideanSpace ℝ (Fin 1)} {t : ℝ}
    (hslide_pos : x₁ - xHat₁ = 0)
    (hslide_vel :
      mulVecE exA₁₁ (x₁ - xHat₁) + mulVecE exA₁₂ 0 + mulVecE exB₁ (exFault t) +
        mulVecE exD₁ 0 - staCorrection exK₁ exK₂ (x₁ - xHat₁) xiHat = 0) :
    xiHat = exFault t := by
  have hrec := fault_reconstruction_of_zero_uncertainty exA₁₁ exA₁₂ exD₁ exK₁ exK₂
    exB₁_hasFullColumnRank hslide_pos hslide_vel
  rw [exMoorePenrose_eq, one_mulVecE] at hrec
  exact hrec

private lemma exp_smul_exA₂₂ (s : ℝ) :
    NormedSpace.exp (s • exA₂₂) = Real.exp s • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  rw [exA₂₂_eq_one, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum (𝕂 := ℝ),
    NormedSpace.exp_eq_tsum (𝕂 := ℝ)]
  dsimp only
  have hsmul : ∀ n : ℕ, (n.factorial : ℝ)⁻¹ • (s • (1 : Matrix (Fin 1) (Fin 1) ℝ)) ^ n =
      ((n.factorial : ℝ)⁻¹ * s ^ n) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    intro n
    rw [smul_pow, one_pow, smul_smul]
  simp_rw [hsmul]
  let L : ℝ →L[ℝ] Matrix (Fin 1) (Fin 1) ℝ :=
    ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) 1
  have hsumm : Summable (fun n : ℕ ↦ (n.factorial : ℝ)⁻¹ * s ^ n) := by
    simpa only [smul_eq_mul] using NormedSpace.expSeries_summable' (𝕂 := ℝ) s
  simpa [L] using (L.map_tsum hsumm).symm

/-- Kernel operator-norm bound `‖exp(s • exA₂₂) * exD₂‖ ≤ 1` for all `s ∈ [0, 1 / 2]`
(`e^{1/2} √0.32 < 1`), supplying `M = 1` for Corollary 1 on the Section 5 benchmark. -/
theorem exCorollary1_kernel_norm_le :
    ∀ s ∈ Set.Icc (0 : ℝ) (1 / 2), ‖NormedSpace.exp (s • exA₂₂) * exD₂‖ ≤ (1 : ℝ) := by
  intro s hs
  rw [exp_smul_exA₂₂ s, Matrix.smul_mul, Matrix.one_mul, Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul]
  change ‖mulVecE (Real.exp s • exD₂) x‖ ≤ ‖x‖
  have hnorm_sq : ‖mulVecE (Real.exp s • exD₂) x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    have h0 : (mulVecE (Real.exp s • exD₂) x).ofLp 0 =
        Real.exp s * ((2 / 5 : ℝ) * (x.ofLp 0 + x.ofLp 1)) := by
      simp [mulVecE_def, exD₂, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      ring
    have hexp_sq : Real.exp s ^ 2 < 25 / 8 := by
      have hsq : Real.exp s ^ 2 = Real.exp (2 * s) := by
        rw [sq, ← Real.exp_add, two_mul]
      have hle : Real.exp (2 * s) ≤ Real.exp 1 :=
        Real.exp_le_exp.mpr (by linarith [hs.2])
      linarith [Real.exp_one_lt_d9]
    have hxy : (x.ofLp 0 + x.ofLp 1) ^ 2 ≤ 2 * (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2) := by
      nlinarith [sq_nonneg (x.ofLp 0 - x.ofLp 1)]
    have hlhs : ‖mulVecE (Real.exp s • exD₂) x‖ ^ 2 =
        Real.exp s ^ 2 * (4 / 25 : ℝ) * (x.ofLp 0 + x.ofLp 1) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton]
      change ‖(mulVecE (Real.exp s • exD₂) x).ofLp 0‖ ^ 2 = _
      rw [h0, Real.norm_eq_abs, sq_abs]
      ring
    have hrhs : ‖x‖ ^ 2 = x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 := by
      simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    rw [hlhs, hrhs]
    nlinarith [sq_nonneg (x.ofLp 0 + x.ofLp 1)]
  nlinarith [norm_nonneg (mulVecE (Real.exp s • exD₂) x), norm_nonneg x]

/-- Explicit verification of the repaired Corollary 1 small-gain conditions (`eqn:Bound_incerteza`,
Eq. (46)) on the Section 5 benchmark system (`exP₂ = [1 / 28]`, `exS₂ = [-5]`, `rBar = 1 / 10`,
`τMax = 1 / 2`, `deltaBar = 1`, `φ = 11 / 10`, `M = 1`): `q = 11 / 20 < 1` and
`deltaBar < (1 - q) / (2 φ λ_max(exP₂) (1 + rBar) √(1 + ‖exS₂‖²) M)`. -/
theorem exCorollary1_smallGain_holds :
    (1 / 2 : ℝ) * 1 * 1 * (11 / 10) < 1 ∧
    (1 : ℝ) < (1 - (1 / 2 : ℝ) * 1 * 1 * (11 / 10)) /
      (2 * (11 / 10 : ℝ) * exP₂_posDef.isHermitian.maxEigenvalue *
        (1 + (1 / 10 : ℝ)) * Real.sqrt (1 + ‖exS₂‖ ^ 2) * (1 : ℝ)) := by
  refine ⟨by norm_num, ?_⟩
  have hS₂_norm : ‖exS₂‖ ≤ 5 := by
    rw [← Matrix.l2_opNorm_toEuclideanCLM]
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x ↦ ?_
    change ‖mulVecE exS₂ x‖ ≤ 5 * ‖x‖
    simp [mulVecE_def, exS₂, EuclideanSpace.norm_eq, Matrix.mulVec, dotProduct,
      Real.sqrt_sq_eq_abs]
  have hsqrt : Real.sqrt (1 + ‖exS₂‖ ^ 2) ≤ 51 / 10 := by
    have h1 : 1 + ‖exS₂‖ ^ 2 ≤ (51 / 10 : ℝ) ^ 2 := by nlinarith [norm_nonneg exS₂]
    calc
      Real.sqrt (1 + ‖exS₂‖ ^ 2) ≤ Real.sqrt ((51 / 10 : ℝ) ^ 2) := Real.sqrt_le_sqrt h1
      _ = 51 / 10 := Real.sqrt_sq (by norm_num)
  have hdenom_pos : 0 < 2 * (11 / 10 : ℝ) * exP₂_posDef.isHermitian.maxEigenvalue *
      (1 + (1 / 10 : ℝ)) * Real.sqrt (1 + ‖exS₂‖ ^ 2) * (1 : ℝ) := by
    have hmax_pos : 0 < exP₂_posDef.isHermitian.maxEigenvalue := by
      rw [exP₂_maxEigenvalue]; norm_num
    have hsqrt_pos : 0 < Real.sqrt (1 + ‖exS₂‖ ^ 2) := by positivity
    positivity
  have hdenom_lt : 2 * (11 / 10 : ℝ) * exP₂_posDef.isHermitian.maxEigenvalue *
      (1 + (1 / 10 : ℝ)) * Real.sqrt (1 + ‖exS₂‖ ^ 2) * (1 : ℝ) <
      1 - (1 / 2 : ℝ) * 1 * 1 * (11 / 10) := by
    rw [exP₂_maxEigenvalue]
    nlinarith
  rwa [lt_div_iff₀ hdenom_pos, one_mul]

end JointVerification

/-! ### Section 5.5: Non-Vacuity Witnesses for Theorem 1 and Corollary 1 -/

section NonVacuityWitnesses

private lemma hasDerivAt_const_toLp {f : ℝ → ℝ} {f' t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun r ↦ (WithLp.toLp 2 (fun _ : Fin 1 ↦ f r) : EuclideanSpace ℝ (Fin 1)))
      (WithLp.toLp 2 (fun _ : Fin 1 ↦ f')) t := by
  let eL := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 ↦ ℝ)).symm
  have hpi : HasDerivAt (fun r (_ : Fin 1) ↦ f r) (fun _ : Fin 1 ↦ f') t :=
    hasDerivAt_pi.mpr fun _ ↦ hf
  exact eL.hasFDerivAt.comp_hasDerivAt t hpi

private noncomputable def witS (t : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (fun _ ↦ max (1 - t) 0)

private noncomputable def witYL (t : ℝ) : ℝ :=
  -(3 / 14 : ℝ) * (1 - t) - 3 / 196 + (3 / 196 : ℝ) * Real.exp (-14 * (t - 1))

private noncomputable def witY (t : ℝ) : ℝ :=
  if t ≤ 1 then witYL t else 0

private lemma witY_of_le {t : ℝ} (ht : t ≤ 1) : witY t = witYL t :=
  ite_eq_left_iff.mpr fun h ↦ absurd ht h

private lemma witY_of_gt {t : ℝ} (ht : 1 < t) : witY t = 0 :=
  ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr ht)

private lemma witYL_one : witYL 1 = 0 := by
  dsimp only [witYL]
  norm_num

private lemma hasDerivAt_witYL (t : ℝ) :
    HasDerivAt witYL (3 / 14 - 3 / 14 * Real.exp (-14 * (t - 1))) t := by
  have ha : HasDerivAt (fun r : ℝ ↦ 1 - r) (-1) t :=
    HasDerivAtFilter.const_sub (1 : ℝ) (hasDerivAt_id t)
  have h1 : HasDerivAt (fun r : ℝ ↦ -(3 / 14 : ℝ) * (1 - r) - 3 / 196) (3 / 14) t :=
    ((ha.const_mul (-(3 / 14 : ℝ))).sub_const (3 / 196 : ℝ)).congr_deriv (by ring)
  have he : HasDerivAt (fun r : ℝ ↦ -14 * (r - 1)) (-14) t :=
    (((hasDerivAt_id t).sub_const (1 : ℝ)).const_mul (-14 : ℝ)).congr_deriv (by ring)
  have h2 : HasDerivAt (fun r : ℝ ↦ (3 / 196 : ℝ) * Real.exp (-14 * (r - 1)))
      (-(3 / 14 : ℝ) * Real.exp (-14 * (t - 1))) t :=
    (he.exp.const_mul (3 / 196 : ℝ)).congr_deriv (by ring)
  exact (h1.add h2).congr_deriv (by ring)

private lemma hasDerivAt_witY (t : ℝ) :
    HasDerivAt witY (-3 * max (1 - t) 0 - 14 * witY t) t := by
  rcases lt_trichotomy t 1 with ht | rfl | ht
  · have hEq : witY =ᶠ[nhds t] witYL := by
      filter_upwards [Iio_mem_nhds ht] with r hr
      exact witY_of_le (le_of_lt hr)
    refine (hasDerivAt_witYL t).congr_of_eventuallyEq hEq |>.congr_deriv ?_
    rw [witY_of_le (le_of_lt ht), max_eq_left (by linarith)]
    dsimp only [witYL]
    ring
  · have hL : HasDerivWithinAt witY 0 (Set.Iic 1) 1 := by
      have h0 : HasDerivAt witYL 0 1 := by
        simpa using hasDerivAt_witYL 1
      exact h0.hasDerivWithinAt.congr (fun r hr ↦ witY_of_le hr) (witY_of_le le_rfl)
    have hR : HasDerivWithinAt witY 0 (Set.Ici 1) 1 := by
      refine (hasDerivAt_const (1 : ℝ) (0 : ℝ)).hasDerivWithinAt.congr (fun r hr ↦ ?_) ?_
      · rcases eq_or_lt_of_le hr with rfl | hr'
        · rw [witY_of_le le_rfl, witYL_one]
        · exact witY_of_gt hr'
      · rw [witY_of_le le_rfl, witYL_one]
    have hU := hL.union hR
    rw [Set.Iic_union_Ici, hasDerivWithinAt_univ] at hU
    refine hU.congr_deriv ?_
    rw [witY_of_le le_rfl, witYL_one]
    simp
  · have hEq : witY =ᶠ[nhds t] (fun _ ↦ (0 : ℝ)) := by
      filter_upwards [Ioi_mem_nhds ht] with r hr
      exact witY_of_gt hr
    refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hEq |>.congr_deriv ?_
    rw [witY_of_gt ht, max_eq_right (by linarith)]
    ring

private lemma witS_lipschitz : LipschitzWith 1 witS := by
  refine LipschitzWith.of_dist_le_mul fun a b ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, Real.norm_eq_abs]
  have hnorm : ‖witS a - witS b‖ = |max (1 - a) 0 - max (1 - b) 0| := by
    simp [witS, EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs]
  rw [hnorm]
  rcases le_total a 1 with ha | ha <;> rcases le_total b 1 with hb | hb
  · rw [max_eq_left (by linarith), max_eq_left (by linarith)]
    rw [show 1 - a - (1 - b) = -(a - b) by ring, abs_neg]
  · rw [max_eq_left (by linarith), max_eq_right (by linarith), sub_zero,
      abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]
    linarith
  · rw [max_eq_right (by linarith), max_eq_left (by linarith), zero_sub, abs_neg,
      abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    linarith
  · rw [max_eq_right (by linarith), max_eq_right (by linarith), sub_self, abs_zero]
    exact abs_nonneg _

/-- Non-vacuity witness for Theorem 1 (`sliding_mode_finite_time_reaching`): on the Section 5
matrices `exA₁₁, exA₁₂, exA₂₁, exA₂₂, exB₁, exS₂` and observer gains `exK₁, exK₂` with
non-zero matched uncertainty `exUncertainty` (`D₁ = 0`, `D₂ = 0`), a concrete continuous,
locally absolutely continuous piecewise-smooth trajectory starts off the sliding manifold
(`s(0) ≠ 0`), satisfies all hypotheses of Theorem 1, and reaches `s(t) = 0` in finite time. -/
theorem exTheorem1_nonvacuous_witness :
    ∃ (τ : ℝ → ℝ) (rBar : ℝ) (d : ℝ → EuclideanSpace ℝ (Fin 1))
      (δ : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) → ℝ → EuclideanSpace ℝ (Fin 2))
      (x₁ xHat₁ xiHat v : ℝ → EuclideanSpace ℝ (Fin 1))
      (x₂ : ℝ → EuclideanSpace ℝ (Fin 1)) (ρ : ℝ → ℝ)
      (t₀ deltaBar φ η : ℝ),
      IsUnit exB₁ ∧
      IsAdmissibleDelay τ rBar ∧
      IsMatchedParamUncertainty δ deltaBar ∧
      1 < φ ∧ 0 < η ∧
      Continuous x₁ ∧
      (∀ a b, t₀ ≤ a → a ≤ b → ODE.IsAbsolutelyContinuousOn x₁ a b) ∧
      (∀ t ≥ t₀, v t ∈ ODE.euclideanSetValuedSgn
        (slidingVar exS₂ (x₁ t)
          (predictorX2 exA₂₁ exA₂₂ τ x₁ (fun r ↦ x₂ (r - τ r)) t))) ∧
      (∀ᵐ t ∂volume.restrict (Set.Ici t₀),
        HasDerivAt x₁
          (mulVecE exA₁₁ (x₁ t) + mulVecE exA₁₂ (x₂ t) +
            mulVecE exB₁ (disturbanceRejectionControl exB₁ (xiHat t) +
              nominalControl exA₁₁ exA₁₂ exA₂₁ exA₂₂ exB₁ exS₂ (x₁ t)
                (predictorX2 exA₂₁ exA₂₂ τ x₁ (fun r ↦ x₂ (r - τ r)) t) -
              ρ t • mulVecE (slidingMatrix exS₂ * fullB (n₂ := Fin 1) exB₁)⁻¹ (v t) + d t) +
            mulVecE (0 : Matrix (Fin 1) (Fin 2) ℝ) (δ (packState (x₁ t) (x₂ t)) t)) t) ∧
      (∀ t ≥ t₀,
        HasDerivAt x₂
          (mulVecE exA₂₁ (x₁ (t - τ t)) + mulVecE exA₂₂ (x₂ (t - τ t)) +
            mulVecE (0 : Matrix (Fin 1) (Fin 2) ℝ)
              (δ (packState (x₁ (t - τ t)) (x₂ (t - τ t))) (t - τ t)))
          (t - τ t)) ∧
      (∀ t ≥ t₀, x₁ t - xHat₁ t = 0) ∧
      (∀ᵐ t ∂volume.restrict (Set.Ici t₀),
        mulVecE exA₁₁ (x₁ t - xHat₁ t) +
          mulVecE exA₁₂
            (predErrorX2 x₂ (predictorX2 exA₂₁ exA₂₂ τ x₁ (fun r ↦ x₂ (r - τ r))) t) +
          mulVecE exB₁ (d t) +
          mulVecE (0 : Matrix (Fin 1) (Fin 2) ℝ) (δ (packState (x₁ t) (x₂ t)) t) -
          staCorrection exK₁ exK₂ (x₁ t - xHat₁ t) (xiHat t) = 0) ∧
      (∀ t ≥ t₀,
        ‖packState (x₁ (t - τ t)) (x₂ (t - τ t))‖ ≤ φ * ‖packState (x₁ t) (x₂ t)‖) ∧
      (∀ t ≥ t₀,
        φ * deltaBar * (1 + rBar) * ‖exS₂‖ *
          ‖NormedSpace.exp (τ t • exA₂₂) * (0 : Matrix (Fin 1) (Fin 2) ℝ)‖ *
            ‖packState (x₁ t) (x₂ t)‖ + η ≤ ρ t) ∧
      slidingVar exS₂ (x₁ t₀)
        (predictorX2 exA₂₁ exA₂₂ τ x₁ (fun r ↦ x₂ (r - τ r)) t₀) ≠ 0 ∧
      ∃ T ≥ t₀, ∀ t ≥ T,
        slidingVar exS₂ (x₁ t)
          (predictorX2 exA₂₁ exA₂₂ τ x₁ (fun r ↦ x₂ (r - τ r)) t) = 0 := by
  let τ : ℝ → ℝ := fun _ ↦ 0
  let rBar : ℝ := 1 / 2
  let d : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
  let x₂ : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ WithLp.toLp 2 (fun _ ↦ witY t)
  let x₁ : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ witS t - mulVecE exS₂ (x₂ t)
  let xHat₁ : ℝ → EuclideanSpace ℝ (Fin 1) := x₁
  let xiHat : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
  let v : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ vecSign (witS t)
  let ρ : ℝ → ℝ := fun _ ↦ 1
  have hx₂_deriv_all : ∀ t : ℝ,
      HasDerivAt x₂ (mulVecE exA₂₁ (x₁ t) + mulVecE exA₂₂ (x₂ t)) t := by
    intro t
    refine (hasDerivAt_const_toLp (hasDerivAt_witY t)).congr_deriv ?_
    ext i
    fin_cases i
    simp [x₁, x₂, witS, mulVecE_def, exA₂₁, exA₂₂, exS₂, Matrix.mulVec, dotProduct]
    ring
  have hx₂_cont : Continuous x₂ :=
    continuous_iff_continuousAt.mpr fun t ↦ (hx₂_deriv_all t).continuousAt
  have hx₁_cont : Continuous x₁ :=
    witS_lipschitz.continuous.sub ((mulVecECLM exS₂).continuous.comp hx₂_cont)
  have hpred_eq : ∀ t : ℝ,
      predictorX2 exA₂₁ exA₂₂ τ x₁ (fun r ↦ x₂ (r - τ r)) t = x₂ t := by
    intro t
    simp [predictorX2_def, τ, NormedSpace.exp_zero, one_mulVecE]
  have hsliding_eq : ∀ t : ℝ,
      slidingVar exS₂ (x₁ t) (predictorX2 exA₂₁ exA₂₂ τ x₁ (fun r ↦ x₂ (r - τ r)) t) =
        witS t := by
    intro t
    rw [hpred_eq t, slidingVar_def]
    dsimp only [x₁]
    abel
  have hB₁_unit : IsUnit exB₁ := by rw [exB₁_eq_one]; exact isUnit_one
  have hτ_adm : IsAdmissibleDelay τ rBar :=
    ⟨by dsimp only [rBar]; norm_num, by dsimp only [rBar]; norm_num,
      fun _ ↦ by dsimp only [τ]; exact le_rfl,
      differentiable_const 0, fun _ ↦ by simp [τ]; dsimp only [rBar]; norm_num⟩
  have hx₁_ac : ∀ a b, (0 : ℝ) ≤ a → a ≤ b → ODE.IsAbsolutelyContinuousOn x₁ a b := by
    intro a b _ hab
    have hs_ac : ODE.IsAbsolutelyContinuousOn witS a b := by
      obtain ⟨w, hw, hrep, _⟩ :=
        ODE.lipschitzOnWith_isAbsolutelyContinuousOn hab witS_lipschitz.lipschitzOnWith
      exact ⟨w, hw, hrep⟩
    have hx₂'_cont : Continuous (fun t ↦ mulVecE exA₂₁ (x₁ t) + mulVecE exA₂₂ (x₂ t)) :=
      ((mulVecECLM exA₂₁).continuous.comp hx₁_cont).add
        ((mulVecECLM exA₂₂).continuous.comp hx₂_cont)
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hx₂'_cont.continuousOn
    have hx₂_lip : LipschitzOnWith M.toNNReal x₂ (Set.Icc a b) := by
      refine Convex.lipschitzOnWith_of_nnNorm_hasDerivWithin_le (convex_Icc a b)
        (fun t _ ↦ (hx₂_deriv_all t).hasDerivWithinAt) fun t ht ↦ ?_
      rw [← NNReal.coe_le_coe, coe_nnNorm,
        Real.coe_toNNReal M ((norm_nonneg _).trans (hM t ht))]
      exact hM t ht
    have hx₂_ac : ODE.IsAbsolutelyContinuousOn x₂ a b := by
      obtain ⟨w, hw, hrep, _⟩ := ODE.lipschitzOnWith_isAbsolutelyContinuousOn hab hx₂_lip
      exact ⟨w, hw, hrep⟩
    have hS₂_ac : ODE.IsAbsolutelyContinuousOn (fun t ↦ mulVecE exS₂ (x₂ t)) a b :=
      ODE.isAbsolutelyContinuousOn_comp_lipschitz (f := mulVecECLM exS₂) hab
        (mulVecECLM exS₂).lipschitzWith.lipschitzOnWith (Set.mapsTo_univ x₂ _) hx₂_ac
    exact ODE.isAbsolutelyContinuousOn_sub hs_ac hS₂_ac
  have hv_fil : ∀ t ≥ (0 : ℝ), v t ∈ ODE.euclideanSetValuedSgn
      (slidingVar exS₂ (x₁ t) (predictorX2 exA₂₁ exA₂₂ τ x₁ (fun r ↦ x₂ (r - τ r)) t)) := by
    intro t _
    rw [hsliding_eq t]
    exact vecSign_mem_euclideanSetValuedSgn (witS t)
  have hx₁_deriv : ∀ᵐ t ∂volume.restrict (Set.Ici (0 : ℝ)),
      HasDerivAt x₁
        (mulVecE exA₁₁ (x₁ t) + mulVecE exA₁₂ (x₂ t) +
          mulVecE exB₁ (disturbanceRejectionControl exB₁ (xiHat t) +
            nominalControl exA₁₁ exA₁₂ exA₂₁ exA₂₂ exB₁ exS₂ (x₁ t)
              (predictorX2 exA₂₁ exA₂₂ τ x₁ (fun r ↦ x₂ (r - τ r)) t) -
            ρ t • mulVecE (slidingMatrix exS₂ * fullB (n₂ := Fin 1) exB₁)⁻¹ (v t) + d t) +
          mulVecE (0 : Matrix (Fin 1) (Fin 2) ℝ) (exUncertainty (packState (x₁ t) (x₂ t)) t))
        t := by
    have hae_ne : ∀ᵐ t ∂volume.restrict (Set.Ici (0 : ℝ)), t ≠ (1 : ℝ) :=
      ae_restrict_of_ae (ae_iff.mpr (by simp [measure_singleton]))
    filter_upwards [hae_ne] with t ht
    have hs_deriv : HasDerivAt witS (-(ρ t • v t)) t := by
      rcases lt_or_gt_of_ne ht with hlt | hgt
      · have hscalar : HasDerivAt (fun r : ℝ ↦ max (1 - r) 0) (-1) t := by
          have hEq : (fun r : ℝ ↦ max (1 - r) 0) =ᶠ[nhds t] (fun r : ℝ ↦ 1 - r) := by
            filter_upwards [Iio_mem_nhds hlt] with r hr
            rw [Set.mem_Iio] at hr
            exact max_eq_left (by linarith)
          have hid : HasDerivAt (fun r : ℝ ↦ 1 - r) (-1) t :=
            HasDerivAtFilter.const_sub (1 : ℝ) (hasDerivAt_id t)
          exact hid.congr_of_eventuallyEq hEq
        refine (hasDerivAt_const_toLp hscalar).congr_deriv ?_
        ext i
        fin_cases i
        have hpos : 0 < 1 - t := by linarith
        have hsgn : ODE.scalarSgn (max (1 - t) 0) = 1 := by
          rw [max_eq_left hpos.le, ODE.scalarSgn_of_pos hpos]
        simp [ρ, v, witS, vecSign_apply, hsgn]
      · have hscalar : HasDerivAt (fun r : ℝ ↦ max (1 - r) 0) 0 t := by
          have hEq : (fun r : ℝ ↦ max (1 - r) 0) =ᶠ[nhds t] (fun _ : ℝ ↦ (0 : ℝ)) := by
            filter_upwards [Ioi_mem_nhds hgt] with r hr
            rw [Set.mem_Ioi] at hr
            exact max_eq_right (by linarith)
          exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hEq
        refine (hasDerivAt_const_toLp hscalar).congr_deriv ?_
        ext i
        fin_cases i
        have hneg : 1 - t < 0 := by linarith
        have hsgn : ODE.scalarSgn (max (1 - t) 0) = 0 := by
          rw [max_eq_right hneg.le, ODE.scalarSgn_zero]
        simp [ρ, v, witS, vecSign_apply, hsgn]
    have hS₂_deriv := hasDerivAt_mulVecE exS₂ (hx₂_deriv_all t)
    refine (hs_deriv.sub hS₂_deriv).congr_deriv ?_
    rw [hpred_eq t]
    have hSB1 :
        (slidingMatrix exS₂ * fullB (n₂ := Fin 1) (1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹ = 1 := by
      rw [slidingMatrix_mul_fullB, inv_one]
    have hnom : mulVecE (1 : Matrix (Fin 1) (Fin 1) ℝ)
        (nominalControl exA₁₁ exA₁₂ exA₂₁ exA₂₂ 1 exS₂ (x₁ t) (x₂ t)) =
        -(mulVecE exA₁₁ (x₁ t) + mulVecE exA₁₂ (x₂ t) +
          mulVecE exS₂ (mulVecE exA₂₁ (x₁ t) + mulVecE exA₂₂ (x₂ t))) := by
      rw [nominalControl_def, one_mulVecE, hSB1, Matrix.one_mul, ← mulVecE_mulVecE,
        ← packState_fstState_sndState (mulVecE (fullA exA₁₁ exA₁₂ exA₂₁ exA₂₂)
          (packState (x₁ t) (x₂ t))),
        fstState_mulVecE_fullA, sndState_mulVecE_fullA, mulVecE_slidingMatrix_packState,
        slidingVar_def]
    rw [one_mulVecE] at hnom
    simp only [mulVecECLM_apply, disturbanceRejectionControl_def, xiHat, d, mulVecE_zero,
      neg_zero, zero_add, add_zero, mulVecE_add, mulVecE_sub, mulVecE_smul, exB₁_eq_one,
      one_mulVecE, hSB1]
    rw [hnom]
    simp only [mulVecE_add, zero_mulVecE, add_zero]
    abel_nf
  have hx₂_del_deriv : ∀ t ≥ (0 : ℝ),
      HasDerivAt x₂
        (mulVecE exA₂₁ (x₁ (t - τ t)) + mulVecE exA₂₂ (x₂ (t - τ t)) +
          mulVecE (0 : Matrix (Fin 1) (Fin 2) ℝ)
            (exUncertainty (packState (x₁ (t - τ t)) (x₂ (t - τ t))) (t - τ t)))
        (t - τ t) := by
    intro t _
    simpa [τ, zero_mulVecE, add_zero] using hx₂_deriv_all t
  have hsta_pos : ∀ t ≥ (0 : ℝ), x₁ t - xHat₁ t = 0 := fun t _ ↦ sub_self (x₁ t)
  have hsta_vel : ∀ᵐ t ∂volume.restrict (Set.Ici (0 : ℝ)),
      mulVecE exA₁₁ (x₁ t - xHat₁ t) +
        mulVecE exA₁₂
          (predErrorX2 x₂ (predictorX2 exA₂₁ exA₂₂ τ x₁ (fun r ↦ x₂ (r - τ r))) t) +
        mulVecE exB₁ (d t) +
        mulVecE (0 : Matrix (Fin 1) (Fin 2) ℝ) (exUncertainty (packState (x₁ t) (x₂ t)) t) -
        staCorrection exK₁ exK₂ (x₁ t - xHat₁ t) (xiHat t) = 0 := by
    refine Eventually.of_forall fun t ↦ ?_
    rw [predErrorX2_apply, hpred_eq t]
    simp [xHat₁, d, xiHat]
  have hdelay : ∀ t ≥ (0 : ℝ),
      ‖packState (x₁ (t - τ t)) (x₂ (t - τ t))‖ ≤ (2 : ℝ) * ‖packState (x₁ t) (x₂ t)‖ := by
    intro t _
    simp only [τ, sub_zero]
    linarith [norm_nonneg (packState (x₁ t) (x₂ t))]
  have hrho : ∀ t ≥ (0 : ℝ),
      (2 : ℝ) * 1 * (1 + rBar) * ‖exS₂‖ *
        ‖NormedSpace.exp (τ t • exA₂₂) * (0 : Matrix (Fin 1) (Fin 2) ℝ)‖ *
          ‖packState (x₁ t) (x₂ t)‖ + 1 ≤ ρ t := by
    intro t _
    simp [ρ]
  have hs0_ne :
      slidingVar exS₂ (x₁ 0) (predictorX2 exA₂₁ exA₂₂ τ x₁ (fun r ↦ x₂ (r - τ r)) 0) ≠ 0 := by
    rw [hsliding_eq 0]
    intro h0
    have hval := congr_arg (fun z : EuclideanSpace ℝ (Fin 1) ↦ z.ofLp 0) h0
    simp [witS] at hval
  have hreach := sliding_mode_finite_time_reaching exA₁₁ exA₁₂ exA₂₁ exA₂₂
    (0 : Matrix (Fin 1) (Fin 2) ℝ) (0 : Matrix (Fin 1) (Fin 2) ℝ) exS₂ exK₁ exK₂
    hB₁_unit hτ_adm exUncertainty_isMatched (by norm_num : (1 : ℝ) < 2)
    (by norm_num : (0 : ℝ) < 1) hx₁_cont hx₁_ac hv_fil hx₁_deriv hx₂_del_deriv
    hsta_pos hsta_vel hdelay hrho
  exact ⟨τ, rBar, d, exUncertainty, x₁, xHat₁, xiHat, v, x₂, ρ, 0, 1, 2, 1,
    hB₁_unit, hτ_adm, exUncertainty_isMatched, by norm_num, by norm_num, hx₁_cont, hx₁_ac,
    hv_fil, hx₁_deriv, hx₂_del_deriv, hsta_pos, hsta_vel, hdelay, hrho, hs0_ne, hreach⟩

/-- Non-vacuity witness for Corollary 1 (`sliding_mode_asymptotic_stability`): on the exact
Section 5 benchmark matrices `exA₂₁, exA₂₂, exD₂, exS₂, exP₂` and small-gain parameters
`τMax = 1 / 2`, `rBar = 1 / 10`, `deltaBar = 1`, `φ = 11 / 10`, `M = 1`, a non-zero
proportional matched uncertainty `δ` and a non-zero exponentially decaying closed-loop
trajectory satisfy all hypotheses of `sliding_mode_asymptotic_stability` and decay to `0`. -/
theorem exCorollary1_nonvacuous_witness :
    ∃ (τ : ℝ → ℝ) (rBar τMax : ℝ)
      (δ : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) → ℝ → EuclideanSpace ℝ (Fin 2))
      (x₁ x₂ xHat₂ : ℝ → EuclideanSpace ℝ (Fin 1)) (t₀ deltaBar φ M : ℝ),
      exP₂.PosDef ∧
      exP₂ * aBar22 exA₂₂ exA₂₁ exS₂ + (aBar22 exA₂₂ exA₂₁ exS₂)ᵀ * exP₂ = -1 ∧
      IsAdmissibleDelay τ rBar ∧
      (∀ t ≥ t₀, τ t ≤ τMax) ∧
      IsMatchedParamUncertainty δ deltaBar ∧
      1 < φ ∧ 0 < M ∧
      (∀ s ∈ Set.Icc (0 : ℝ) τMax, ‖NormedSpace.exp (s • exA₂₂) * exD₂‖ ≤ M) ∧
      τMax * deltaBar * M * φ < 1 ∧
      deltaBar < (1 - τMax * deltaBar * M * φ) /
        (2 * φ * exP₂_posDef.isHermitian.maxEigenvalue *
          (1 + rBar) * Real.sqrt (1 + ‖exS₂‖ ^ 2) * M) ∧
      (∀ t ≥ t₀, slidingVar exS₂ (x₁ t) (xHat₂ t) = 0) ∧
      (∀ t ≥ t₀,
        HasDerivAt xHat₂
          (mulVecE exA₂₁ (x₁ t) + mulVecE exA₂₂ (xHat₂ t) +
            zetaTwo exA₂₂ exD₂ τ δ (fun r ↦ packState (x₁ r) (x₂ r)) t) t) ∧
      (∀ t ≥ t₀,
        predErrorX2 x₂ xHat₂ t =
          ∫ θ in (t - τ t)..t,
            mulVecE (NormedSpace.exp ((t - θ) • exA₂₂) * exD₂)
              (δ (packState (x₁ θ) (x₂ θ)) θ)) ∧
      (∀ t ≥ t₀,
        IntervalIntegrable
          (fun θ ↦ ‖mulVecE (NormedSpace.exp ((t - θ) • exA₂₂) * exD₂)
            (δ (packState (x₁ θ) (x₂ θ)) θ)‖)
          volume (t - τ t) t) ∧
      (∀ t ≥ t₀, ∀ θ ∈ Set.Icc (t - τ t) t,
        ‖packState (x₁ θ) (x₂ θ)‖ ≤ φ * ‖packState (x₁ t) (x₂ t)‖) ∧
      x₂ t₀ ≠ 0 ∧
      xHat₂ t₀ ≠ 0 ∧
      δ (packState (x₁ t₀) (x₂ t₀)) t₀ ≠ 0 ∧
      ∃ C > 0, ∃ γ > 0,
        (∀ t ≥ t₀, ‖xHat₂ t‖ ≤ C * Real.exp (-γ * (t - t₀))) ∧
        (∀ t ≥ t₀, ‖x₁ t‖ ≤ ‖exS₂‖ * C * Real.exp (-γ * (t - t₀))) ∧
        (∀ t ≥ t₀, ‖predErrorX2 x₂ xHat₂ t‖ ≤
          (τMax * deltaBar * M * φ * Real.sqrt (1 + ‖exS₂‖ ^ 2) /
            (1 - τMax * deltaBar * M * φ)) * C * Real.exp (-γ * (t - t₀))) ∧
        (∀ t ≥ t₀, ‖x₂ t‖ ≤
          (1 + τMax * deltaBar * M * φ * Real.sqrt (1 + ‖exS₂‖ ^ 2) /
            (1 - τMax * deltaBar * M * φ)) * C * Real.exp (-γ * (t - t₀))) ∧
        Tendsto xHat₂ atTop (𝓝 0) ∧
        Tendsto x₁ atTop (𝓝 0) ∧
        Tendsto (predErrorX2 x₂ xHat₂) atTop (𝓝 0) ∧
        Tendsto x₂ atTop (𝓝 0) := by
  let τ₀ : ℝ := 1 / 200
  let α : ℝ := 139 / 10
  let E : ℝ := Real.exp ((α + 1) * τ₀)
  let k : ℝ := (14 - α) / (E + (14 - α) * (E - 1) / (α + 1))
  let β : ℝ := (5 / 4 : ℝ) * k
  let c : ℝ := 1 - k * (E - 1) / (α + 1)
  have hE_gt : 1 < E := Real.one_lt_exp_iff.mpr (by dsimp only [α, τ₀]; norm_num)
  have hdenom_pos : 0 < E + (14 - α) * (E - 1) / (α + 1) := by
    have h14 : (0 : ℝ) < 14 - α := by dsimp only [α]; norm_num
    have ha1 : (0 : ℝ) < α + 1 := by dsimp only [α]; norm_num
    positivity
  have hdenom_gt : 1 < E + (14 - α) * (E - 1) / (α + 1) := by
    have h14 : (0 : ℝ) < 14 - α := by dsimp only [α]; norm_num
    have ha1 : (0 : ℝ) < α + 1 := by dsimp only [α]; norm_num
    have hextra : 0 < (14 - α) * (E - 1) / (α + 1) :=
      div_pos (mul_pos h14 (sub_pos.mpr hE_gt)) ha1
    linarith
  have hk_pos : 0 < k := div_pos (by dsimp only [α]; norm_num) hdenom_pos
  have hk_lt : k < 1 / 10 := by
    dsimp only [k]
    rw [div_lt_iff₀ hdenom_pos]
    have h14 : 14 - α = 1 / 10 := by dsimp only [α]; norm_num
    nlinarith
  have hβ_pos : 0 < β := mul_pos (by norm_num) hk_pos
  have hβ_lt : β < 1 / 8 := by dsimp only [β]; linarith
  have hk_eq : k * E = (14 - α) * c := by
    have hmul : k * (E + (14 - α) * (E - 1) / (α + 1)) = 14 - α :=
      div_mul_cancel₀ _ hdenom_pos.ne'
    dsimp only [c]
    linarith
      [show k * ((14 - α) * (E - 1) / (α + 1)) = (14 - α) * (k * (E - 1) / (α + 1)) by ring]
  have hc_pos : 0 < c := by
    have h14 : (0 : ℝ) < 14 - α := by dsimp only [α]; norm_num
    have hkE : 0 < k * E := mul_pos hk_pos (zero_lt_one.trans hE_gt)
    nlinarith
  have h1mc_eq : 1 - c = k * (E - 1) / (α + 1) := by dsimp only [c]; ring
  let τ : ℝ → ℝ := fun _ ↦ τ₀
  let δ : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) → ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun x _ ↦ WithLp.toLp 2 (fun _ : Fin 2 ↦ β * x (Sum.inr 0))
  let x₂ : ℝ → EuclideanSpace ℝ (Fin 1) :=
    fun t ↦ WithLp.toLp 2 (fun _ ↦ Real.exp (-(α * t)))
  let xHat₂ : ℝ → EuclideanSpace ℝ (Fin 1) :=
    fun t ↦ WithLp.toLp 2 (fun _ ↦ c * Real.exp (-(α * t)))
  let x₁ : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ -mulVecE exS₂ (xHat₂ t)
  have hτ_adm : IsAdmissibleDelay τ (1 / 10) :=
    ⟨by norm_num, by norm_num, fun _ ↦ by dsimp only [τ, τ₀]; norm_num,
      differentiable_const τ₀, fun _ ↦ by simp [τ]⟩
  have hτ_max : ∀ t ≥ (0 : ℝ), τ t ≤ 1 / 2 := fun _ _ ↦ by dsimp only [τ, τ₀]; norm_num
  have hδ_matched : IsMatchedParamUncertainty δ 1 := by
    refine ⟨one_pos, fun x t ↦ ?_⟩
    rw [one_mul]
    have hsq : ‖δ x t‖ ^ 2 ≤ ‖x‖ ^ 2 := by
      have h1 : ‖δ x t‖ ^ 2 = 2 * β ^ 2 * x.ofLp (Sum.inr 0) ^ 2 := by
        simp [δ, EuclideanSpace.norm_sq_eq, mul_pow]
        ring
      have h2 : x.ofLp (Sum.inr 0) ^ 2 ≤ ‖x‖ ^ 2 := by
        simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, Finset.univ_unique,
          Fin.default_eq_zero, Finset.sum_singleton, Real.norm_eq_abs, sq_abs]
        exact le_add_of_nonneg_left (sq_nonneg _)
      have hβ2 : 2 * β ^ 2 ≤ 1 := by nlinarith
      rw [h1]
      nlinarith [sq_nonneg (x.ofLp (Sum.inr 0))]
    nlinarith [norm_nonneg (δ x t), norm_nonneg x]
  have hslide : ∀ t ≥ (0 : ℝ), slidingVar exS₂ (x₁ t) (xHat₂ t) = 0 := by
    intro t _
    simp [slidingVar_def, x₁]
  have hxHat₂_deriv : ∀ t ≥ (0 : ℝ),
      HasDerivAt xHat₂
        (mulVecE exA₂₁ (x₁ t) + mulVecE exA₂₂ (xHat₂ t) +
          zetaTwo exA₂₂ exD₂ τ δ (fun r ↦ packState (x₁ r) (x₂ r)) t) t := by
    intro t _
    have hsc :
        HasDerivAt (fun r : ℝ ↦ c * Real.exp (-(α * r))) (-α * c * Real.exp (-(α * t))) t := by
      have h1 : HasDerivAt (fun r : ℝ ↦ -(α * r)) (-α) t :=
        ((hasDerivAt_id t).const_mul α).neg.congr_deriv (by ring)
      exact (h1.exp.const_mul c).congr_deriv (by ring)
    refine (hasDerivAt_const_toLp hsc).congr_deriv ?_
    ext i
    fin_cases i
    have hderiv_τ : deriv τ t = 0 := by simp [τ]
    have hmul_exp : Real.exp τ₀ * Real.exp (-(α * (t - τ₀))) = E * Real.exp (-(α * t)) := by
      dsimp only [E]
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    have hkβ : (2 / 5 : ℝ) * (β * Real.exp (-(α * (t - τ₀)))) +
        (2 / 5 : ℝ) * (β * Real.exp (-(α * (t - τ₀)))) = k * Real.exp (-(α * (t - τ₀))) := by
      dsimp only [β]
      ring
    have h1_val : (mulVecE exA₂₁ (x₁ t)) 0 = -(15 * c * Real.exp (-(α * t))) := by
      simp [x₁, xHat₂, mulVecE_def, exA₂₁, exS₂, Matrix.mulVec, dotProduct]
      ring
    have h2_val : (mulVecE exA₂₂ (xHat₂ t)) 0 = c * Real.exp (-(α * t)) := by
      simp [xHat₂, mulVecE_def, exA₂₂, Matrix.mulVec, dotProduct]
    have hz_val : (zetaTwo exA₂₂ exD₂ τ δ (fun r ↦ packState (x₁ r) (x₂ r)) t) 0 =
        k * (E * Real.exp (-(α * t))) := by
      rw [zetaTwo_def]
      dsimp only [τ]
      rw [hderiv_τ, sub_zero, one_smul, exp_smul_exA₂₂, Matrix.smul_mul,
        Matrix.one_mul, smul_mulVecE]
      simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, mulVecE_apply, δ, x₂,
        packState_def, Sum.elim_inr, exD₂, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      rw [hkβ, ← mul_assoc, mul_comm (Real.exp τ₀) k, mul_assoc, hmul_exp]
    change -α * c * Real.exp (-(α * t)) =
      (mulVecE exA₂₁ (x₁ t)) 0 + (mulVecE exA₂₂ (xHat₂ t)) 0 +
        (zetaTwo exA₂₂ exD₂ τ δ (fun r ↦ packState (x₁ r) (x₂ r)) t) 0
    rw [h1_val, h2_val, hz_val]
    have hlin : -α * c = -14 * c + k * E := by linarith [hk_eq]
    calc
      -α * c * Real.exp (-(α * t)) = (-14 * c + k * E) * Real.exp (-(α * t)) := by rw [hlin]
      _ = -(15 * c * Real.exp (-(α * t))) + c * Real.exp (-(α * t)) +
            k * (E * Real.exp (-(α * t))) := by ring
  have hint_fn : ∀ t : ℝ,
      Continuous (fun θ ↦ mulVecE (NormedSpace.exp ((t - θ) • exA₂₂) * exD₂)
        (δ (packState (x₁ θ) (x₂ θ)) θ)) := by
    intro t
    let eL := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 ↦ ℝ)).symm
    have hfn : (fun θ ↦ mulVecE (NormedSpace.exp ((t - θ) • exA₂₂) * exD₂)
        (δ (packState (x₁ θ) (x₂ θ)) θ)) =
        fun θ ↦ eL (fun _ : Fin 1 ↦ k * Real.exp t * Real.exp (-((α + 1) * θ))) := by
      ext θ i
      fin_cases i
      have hexp_eq : Real.exp (t - θ) * Real.exp (-(α * θ)) =
          Real.exp t * Real.exp (-((α + 1) * θ)) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
      simp only [exp_smul_exA₂₂, Matrix.smul_mul, Matrix.one_mul, smul_mulVecE, mulVecE_apply,
        δ, x₂, packState_def, Sum.elim_inr, exD₂, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        eL, PiLp.continuousLinearEquiv_symm_apply, Pi.smul_apply, WithLp.ofLp_smul, smul_eq_mul]
      calc
        Real.exp (t - θ) * ((2 / 5 : ℝ) * (β * Real.exp (-(α * θ))) +
            (2 / 5 : ℝ) * (β * Real.exp (-(α * θ))))
          = k * (Real.exp (t - θ) * Real.exp (-(α * θ))) := by dsimp only [β]; ring
        _ = k * Real.exp t * Real.exp (-((α + 1) * θ)) := by rw [hexp_eq]; ring
    rw [hfn]
    refine eL.continuous.comp (continuous_pi fun _ ↦ ?_)
    exact continuous_const.mul
      (Real.continuous_exp.comp (continuous_neg.comp (continuous_const.mul continuous_id)))
  have hpred_err : ∀ t ≥ (0 : ℝ),
      predErrorX2 x₂ xHat₂ t =
        ∫ θ in (t - τ t)..t,
          mulVecE (NormedSpace.exp ((t - θ) • exA₂₂) * exD₂)
            (δ (packState (x₁ θ) (x₂ θ)) θ) := by
    intro t _
    let g : ℝ → EuclideanSpace ℝ (Fin 1) :=
      fun θ ↦ mulVecE (NormedSpace.exp ((t - θ) • exA₂₂) * exD₂)
        (δ (packState (x₁ θ) (x₂ θ)) θ)
    let F : ℝ → EuclideanSpace ℝ (Fin 1) :=
      fun θ ↦ WithLp.toLp 2 (fun _ ↦ -(k * Real.exp t / (α + 1)) * Real.exp (-((α + 1) * θ)))
    have hF_deriv : ∀ θ ∈ Set.uIcc (t - τ t) t, HasDerivAt F (g θ) θ := by
      intro θ _
      have ha1 : (α + 1 : ℝ) ≠ 0 := by dsimp only [α]; norm_num
      have hsc : HasDerivAt
          (fun r : ℝ ↦ -(k * Real.exp t / (α + 1)) * Real.exp (-((α + 1) * r)))
          (k * Real.exp t * Real.exp (-((α + 1) * θ))) θ := by
        have h1 : HasDerivAt (fun r : ℝ ↦ -((α + 1) * r)) (-(α + 1)) θ :=
          ((hasDerivAt_id θ).const_mul (α + 1)).neg.congr_deriv (by ring)
        refine (h1.exp.const_mul (-(k * Real.exp t / (α + 1)))).congr_deriv ?_
        field_simp [ha1]
      refine (hasDerivAt_const_toLp hsc).congr_deriv ?_
      ext i
      fin_cases i
      have hexp_eq : Real.exp (t - θ) * Real.exp (-(α * θ)) =
          Real.exp t * Real.exp (-((α + 1) * θ)) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
      simp only [g, exp_smul_exA₂₂, Matrix.smul_mul, Matrix.one_mul, smul_mulVecE,
        mulVecE_apply, δ, x₂, packState_def, Sum.elim_inr, exD₂, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, Pi.smul_apply, WithLp.ofLp_smul, smul_eq_mul]
      calc
        k * Real.exp t * Real.exp (-((α + 1) * θ))
          = k * (Real.exp (t - θ) * Real.exp (-(α * θ))) := by rw [hexp_eq]; ring
        _ = Real.exp (t - θ) * ((2 / 5 : ℝ) * (β * Real.exp (-(α * θ))) +
              (2 / 5 : ℝ) * (β * Real.exp (-(α * θ)))) := by dsimp only [β]; ring
    have hint_g : IntervalIntegrable g volume (t - τ t) t :=
      (hint_fn t).intervalIntegrable (t - τ t) t
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hint_g
    rw [hftc]
    ext i
    fin_cases i
    have hexp1 : Real.exp t * Real.exp (-((α + 1) * t)) = Real.exp (-(α * t)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hexp2 : Real.exp t * Real.exp (-((α + 1) * (t - τ₀))) = E * Real.exp (-(α * t)) := by
      dsimp only [E]
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    simp only [predErrorX2_apply, x₂, xHat₂, F, τ, PiLp.sub_apply]
    have hlhs : Real.exp (-(α * t)) - c * Real.exp (-(α * t)) =
        (1 - c) * Real.exp (-(α * t)) := by ring
    rw [hlhs, h1mc_eq]
    calc
      k * (E - 1) / (α + 1) * Real.exp (-(α * t))
        = (k / (α + 1)) * (E * Real.exp (-(α * t)) - Real.exp (-(α * t))) := by ring
      _ = (k / (α + 1)) *
            (Real.exp t * Real.exp (-((α + 1) * (t - τ₀))) -
              Real.exp t * Real.exp (-((α + 1) * t))) := by rw [hexp1, hexp2]
      _ = -(k * Real.exp t / (α + 1)) * Real.exp (-((α + 1) * t)) -
            -(k * Real.exp t / (α + 1)) * Real.exp (-((α + 1) * (t - τ₀))) := by ring
  have hint_norm : ∀ t ≥ (0 : ℝ),
      IntervalIntegrable
        (fun θ ↦ ‖mulVecE (NormedSpace.exp ((t - θ) • exA₂₂) * exD₂)
          (δ (packState (x₁ θ) (x₂ θ)) θ)‖)
        volume (t - τ t) t :=
    fun t _ ↦ ((hint_fn t).norm).intervalIntegrable (t - τ t) t
  have hdelay_interval : ∀ t ≥ (0 : ℝ), ∀ θ ∈ Set.Icc (t - τ t) t,
      ‖packState (x₁ θ) (x₂ θ)‖ ≤ (11 / 10 : ℝ) * ‖packState (x₁ t) (x₂ t)‖ := by
    intro t _ θ hθ
    have hratio : Real.exp (α * τ₀) ≤ 11 / 10 := by
      have hadd := Real.add_one_le_exp (-(α * τ₀))
      have hpos : 0 < 1 - α * τ₀ := by dsimp only [α, τ₀]; norm_num
      have hinv : Real.exp (-(α * τ₀)) = (Real.exp (α * τ₀))⁻¹ := Real.exp_neg (α * τ₀)
      have hle : Real.exp (α * τ₀) ≤ (1 - α * τ₀)⁻¹ := by
        rw [← inv_inv (Real.exp (α * τ₀)), ← hinv]
        exact inv_anti₀ hpos (by linarith)
      have hnum : (1 - α * τ₀)⁻¹ ≤ 11 / 10 := by
        rw [inv_le_iff_one_le_mul₀' hpos]
        dsimp only [α, τ₀]
        norm_num
      exact hle.trans hnum
    have hexp_le : Real.exp (-(α * θ)) ≤ (11 / 10 : ℝ) * Real.exp (-(α * t)) := by
      have hle1 : -(α * θ) ≤ -(α * t) + α * τ₀ := by
        have h1 : t - τ₀ ≤ θ := hθ.1
        have ha : (0 : ℝ) ≤ α := by dsimp only [α]; norm_num
        nlinarith
      calc
        Real.exp (-(α * θ)) ≤ Real.exp (-(α * t) + α * τ₀) := Real.exp_le_exp.mpr hle1
        _ = Real.exp (α * τ₀) * Real.exp (-(α * t)) := by rw [Real.exp_add, mul_comm]
        _ ≤ (11 / 10 : ℝ) * Real.exp (-(α * t)) :=
          mul_le_mul_of_nonneg_right hratio (Real.exp_pos _).le
    have hnorm_formula : ∀ r : ℝ,
        ‖packState (x₁ r) (x₂ r)‖ ^ 2 = ((5 * c) ^ 2 + 1) * Real.exp (-(α * r)) ^ 2 := by
      intro r
      rw [norm_sq_packState]
      have hx1_sq : ‖x₁ r‖ ^ 2 = (5 * c) ^ 2 * Real.exp (-(α * r)) ^ 2 := by
        simp [x₁, xHat₂, mulVecE_def, exS₂, EuclideanSpace.norm_sq_eq, Matrix.mulVec, dotProduct,
          mul_pow]
        ring
      have hx2_sq : ‖x₂ r‖ ^ 2 = Real.exp (-(α * r)) ^ 2 := by
        simp [x₂, EuclideanSpace.norm_sq_eq]
      rw [hx1_sq, hx2_sq]
      ring
    have hsq : ‖packState (x₁ θ) (x₂ θ)‖ ^ 2 ≤
        ((11 / 10 : ℝ) * ‖packState (x₁ t) (x₂ t)‖) ^ 2 := by
      rw [mul_pow, hnorm_formula θ, hnorm_formula t]
      have h5c : 0 ≤ (5 * c) ^ 2 + 1 := by positivity
      have hexp_sq : Real.exp (-(α * θ)) ^ 2 ≤ ((11 / 10 : ℝ) * Real.exp (-(α * t))) ^ 2 :=
        pow_le_pow_left₀ (Real.exp_pos _).le hexp_le 2
      nlinarith
    nlinarith [norm_nonneg (packState (x₁ θ) (x₂ θ)), norm_nonneg (packState (x₁ t) (x₂ t))]
  have hx₂_ne : x₂ 0 ≠ 0 := by
    intro h0
    have hval := congr_arg (fun z : EuclideanSpace ℝ (Fin 1) ↦ z.ofLp 0) h0
    simp [x₂] at hval
  have hxHat₂_ne : xHat₂ 0 ≠ 0 := by
    intro h0
    have hval : c = 0 := by
      simpa [xHat₂] using congr_arg (fun z : EuclideanSpace ℝ (Fin 1) ↦ z.ofLp 0) h0
    exact hc_pos.ne' hval
  have hδ_ne : δ (packState (x₁ 0) (x₂ 0)) 0 ≠ 0 := by
    intro h0
    have hval : β = 0 := by
      simpa [δ, x₂, packState_def] using
        congr_arg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 0) h0
    exact hβ_pos.ne' hval
  have hstab := sliding_mode_asymptotic_stability exA₂₁ exA₂₂ exD₂ exS₂ exP₂
    exP₂_posDef exP₂_lyapunov_eq hτ_adm hτ_max hδ_matched (by norm_num : (1 : ℝ) < 11 / 10)
    one_pos exCorollary1_kernel_norm_le exCorollary1_smallGain_holds.1
    exCorollary1_smallGain_holds.2 hslide hxHat₂_deriv hpred_err hint_norm hdelay_interval
  exact ⟨τ, 1 / 10, 1 / 2, δ, x₁, x₂, xHat₂, 0, 1, 11 / 10, 1,
    exP₂_posDef, exP₂_lyapunov_eq, hτ_adm, hτ_max, hδ_matched, by norm_num, one_pos,
    exCorollary1_kernel_norm_le, exCorollary1_smallGain_holds.1,
    exCorollary1_smallGain_holds.2, hslide, hxHat₂_deriv, hpred_err, hint_norm,
    hdelay_interval, hx₂_ne, hxHat₂_ne, hδ_ne, hstab⟩

end NonVacuityWitnesses

end Papers.arxiv_2507_21281
