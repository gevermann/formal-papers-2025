module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haoyuan Cai, Sulaiman A. Alghunaim, Ali H.
   Sayed, "DAMA: A Unified Accelerated Approach for Decentralized Nonconvex Minimax
   Optimization-Part I: Algorithm Development and Results", arXiv:2512.13920,
   https://arxiv.org/abs/2512.13920. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_13920.MainTheorem

import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Probability.Independence.Basic

/-!
# Non-Vacuity Witnesses and Unscaled Theorem 1 Counterexample

Concrete 2-agent (`K = 2, d₁ = d₂ = 1`) Exact-Diffusion (`ED`) witness on the symmetric doubly
stochastic mixing matrix `twoAgentMixMat (3 / 4)` with heterogeneous local quadratic objectives
`J₀(x, y) = x₀² + x₀ - y₀² / 2` and `J₁(x, y) = -x₀ - y₀² / 2` (`J(x, y) = (x₀² - y₀²) / 2`,
`ν = 1, L_f = 2, σ = 0, p = 0, β = 1 / 2, b₀ = B = 1, T = 3`), establishing:

* `main_theorem_dama_unscaled_counterexample`: refutation of the literal unscaled Theorem 1
  (`\label{main:theorem:main}`, `Part_I_Arxiv.tex:1633-1660`) parameter scaling (`a', c', f'`
  without `(1 + b K \bar{\beta})`), showing every standing hypothesis holds for arbitrary batch
  size `b ≥ 1` while the unscaled RHS tends to `0` as `b → ∞` and the trajectory stationarity
  average remains bounded away from `0`.
* `dama_main_theorem_nonvacuity`: simultaneous joint non-vacuity of all hypotheses of
  `dama_convergence_explicit`, `main_theorem_dama`, `main_theorem_dama_of_exists_lt`, and
  `main_theorem_dama_paper_regime` at `b = 1` with strictly positive `ζ₀Sq` and strictly positive
  stationarity LHS.

## Main declarations

* `witnessW`, `witnessM`, `witnessJLoc`, `witnessJ`, `witnessGx`, `witnessGy`,
  `witnessGradXJ`, `witnessGradYJ`, `witnessGradXQ`, `witnessGradYQ`, `witnessNuData`,
  `witnessInp`, `witnessMuY`, `witnessMuX`: concrete 2-agent ED witness data.
* `main_theorem_dama_unscaled_counterexample`: Case-1 counterexample to unscaled `a', c', f'`.
* `dama_main_theorem_nonvacuity`: joint non-vacuity witness for repaired Theorem 1 and its variants.

## Source correspondence

* `arXiv:2512.13920v1` (`Part_I_Arxiv.tex`, Section 3.3, lines 1623–1663): Theorem 1 and
  auxiliary parameters `\eqref{1651}`–`\eqref{1660}`.

## Formalization Notes

* Section 3.3, lines 1633–1660 (`arXiv:2512.13920v1`): `main_theorem_dama_unscaled_counterexample`
  demonstrates that omitting `(1 + b * K * barBeta p β)` in `a', b', c', d', f'` makes the
  `ζ₀²` bound decay as `O(1/b) → 0` while the trajectory LHS stays strictly positive and
  independent of `b`.
-/

public section

namespace Papers.arxiv_2512_13920

open MeasureTheory ProbabilityTheory
open scoped Matrix RealInnerProductSpace Matrix.Norms.L2Operator

noncomputable section

/-! ### 1. Concrete 2-Agent ED Witness Setup -/

/-- Concrete `2 × 2` symmetric doubly stochastic mixing matrix `[[3/4, 1/4], [1/4, 3/4]]`. -/
def witnessW : Matrix (Fin 2) (Fin 2) ℝ := twoAgentMixMat (3 / 4)

/-- Concrete Exact Diffusion (`ED`) combination matrices for `K = 2, d₁ = 1, d₂ = 1`. -/
def witnessM : CombinationMatrices 2 1 1 := edMatrices witnessW 1 1

/-- Local heterogeneous objectives `J₀(x, y) = x₀² + x₀ - y₀²/2`, `J₁(x, y) = -x₀ - y₀²/2`. -/
def witnessJLoc : Fin 2 → LocalVec 1 → LocalVec 1 → ℝ
  | 0, x, y => (x 0) ^ 2 + x 0 - (y 0) ^ 2 / 2
  | 1, x, y => -x 0 - (y 0) ^ 2 / 2

/-- Global minimax objective `J(x, y) = (x₀² - y₀²) / 2 = globalCost witnessJLoc x y`. -/
def witnessJ (x y : LocalVec 1) : ℝ := ((x 0) ^ 2 - (y 0) ^ 2) / 2

/-- Global primal gradient `∇_x J(x, y) = x`. -/
def witnessGx (x _y : LocalVec 1) : LocalVec 1 := x

/-- Global dual gradient `∇_y J(x, y) = -y`. -/
def witnessGy (_x y : LocalVec 1) : LocalVec 1 := -y

/-- Exact local primal gradients `∇_x J₀(x, y) = [2 x₀ + 1]`, `∇_x J₁(x, y) = [-1]`. -/
def witnessGradXJ : Fin 2 → LocalVec 1 → LocalVec 1 → LocalVec 1
  | 0, x, _ => WithLp.toLp 2 (fun _ : Fin 1 ↦ 2 * x 0 + 1)
  | 1, _, _ => WithLp.toLp 2 (fun _ : Fin 1 ↦ (-1 : ℝ))

/-- Exact local dual gradients `∇_y J_k(x, y) = -y`. -/
def witnessGradYJ (_k : Fin 2) (_x y : LocalVec 1) : LocalVec 1 := -y

/-- Deterministic Dirac oracle gradient in `x`. -/
def witnessGradXQ (k : Fin 2) (x y : LocalVec 1) (_ξ : Unit) : LocalVec 1 :=
  witnessGradXJ k x y

/-- Deterministic Dirac oracle gradient in `y`. -/
def witnessGradYQ (k : Fin 2) (x y : LocalVec 1) (_ξ : Unit) : LocalVec 1 :=
  witnessGradYJ k x y

/-- Degenerate `Dirac ()` local sample distributions (`σ = 0`). -/
def witnessNuData : Fin 2 → Measure Unit := fun _ ↦ Measure.dirac ()

/-- Deterministic zero-initialized random-input bundle (`p = 0`, `b₀ = 1`, `B = 1`, batch `b`). -/
def witnessInp (b : ℕ) : DamaRandomInputs Unit Unit 2 1 1 1 1 b where
  init := fun _ ↦ ⟨0, 0, 0, 0⟩
  initBatch := fun _ _ _ ↦ ()
  coin := fun _ _ ↦ false
  largeBatch := fun _ _ _ _ ↦ ()
  miniBatch := fun _ _ _ _ ↦ ()

/-- Dual stepsize `μy` depending on `(Sx, Sy)` (independent of mini-batch size `b`). -/
def witnessMuY
    (Sx : TransitionSimilarity (modeLamAx witnessW witnessM)
      (modeLamCx witnessW witnessM) (modeLamBx witnessW witnessM) (d := 1))
    (Sy : TransitionSimilarity (modeLamAy witnessW witnessM)
      (modeLamCy witnessW witnessM) (modeLamBy witnessW witnessM) (d := 1)) : ℝ :=
  min (1 / 20) ((1 - max ‖Sx.T‖ ‖Sy.T‖) ^ 2 /
    (768 * qPiFactor witnessW witnessM Sx Sy * invLamMinBSq witnessW witnessM *
      lamMaxA witnessW witnessM ^ 2 * 4 + 1))

/-- Primal stepsize `μx = μy / 128` (`= μy / (32 * κ^2)` for `L_f = 2, ν = 1`). -/
def witnessMuX
    (Sx : TransitionSimilarity (modeLamAx witnessW witnessM)
      (modeLamCx witnessW witnessM) (modeLamBx witnessW witnessM) (d := 1))
    (Sy : TransitionSimilarity (modeLamAy witnessW witnessM)
      (modeLamCy witnessW witnessM) (modeLamBy witnessW witnessM) (d := 1)) : ℝ :=
  witnessMuY Sx Sy / 128

/-! ### 2. Spectral, Cost, Oracle, Sampling & Trajectory Helpers -/

private lemma localVec1_norm_sq (u : LocalVec 1) : ‖u‖ ^ 2 = (u 0) ^ 2 := by
  simp [EuclideanSpace.real_norm_sq_eq]

private lemma localVec1_inner (u v : LocalVec 1) : ⟪u, v⟫ = u 0 * v 0 := by
  simp [PiLp.inner_apply, mul_comm]

private lemma lamHat_witnessW (m : Fin (2 - 1)) : lamHat witnessW m = 1 / 2 := by
  have hW : IsValidMixingMatrix witnessW :=
    isValidMixingMatrix_twoAgentMixMat (by norm_num) (by norm_num)
  have hsum : uHat witnessW m 0 + uHat witnessW m 1 = 0 := by
    simpa [Fin.sum_univ_two] using sum_uHat_eq_zero hW m
  have hu1 : (uHat (twoAgentMixMat (3 / 4)) m).ofLp 1 =
      -(uHat (twoAgentMixMat (3 / 4)) m).ofLp 0 := by
    change uHat witnessW m 1 = -uHat witnessW m 0; linarith
  have hnorm : ‖uHat witnessW m‖ ^ 2 = 1 := by
    rw [(orthonormal_uHat hW).1 m, one_pow]
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] at hnorm
  have hnorm' : (uHat witnessW m 0) ^ 2 + (uHat witnessW m 1) ^ 2 = 1 := hnorm
  have hu1_w : uHat witnessW m 1 = -uHat witnessW m 0 := by linarith
  rw [hu1_w, neg_sq] at hnorm'
  have hu0_ne : uHat witnessW m 0 ≠ 0 := by
    intro h0; rw [h0] at hnorm'; norm_num at hnorm'
  have hmat := congrArg (fun v : LocalVec 2 ↦ v 0) (matAct_uHat hW m)
  simp only [ofLp_matAct, Matrix.mulVec, dotProduct, Fin.sum_univ_two, witnessW,
    twoAgentMixMat_apply, Fin.isValue, ↓reduceIte, zero_ne_one, PiLp.smul_apply, smul_eq_mul,
    hu1] at hmat
  have hlin : (1 / 2) * uHat witnessW m 0 = lamHat witnessW m * uHat witnessW m 0 := by
    change 3 / 4 * (uHat (twoAgentMixMat (3 / 4)) m).ofLp 0 +
        (1 - 3 / 4) * -(uHat (twoAgentMixMat (3 / 4)) m).ofLp 0 =
      lamHat (twoAgentMixMat (3 / 4)) m * (uHat (twoAgentMixMat (3 / 4)) m).ofLp 0 at hmat
    change (1 / 2) * (uHat (twoAgentMixMat (3 / 4)) m).ofLp 0 =
      lamHat (twoAgentMixMat (3 / 4)) m * (uHat (twoAgentMixMat (3 / 4)) m).ofLp 0
    linarith
  exact (mul_right_cancel₀ hu0_ne hlin).symm

private lemma exists_witness_transitionSimilarity :
    ∃ (Sx : TransitionSimilarity (modeLamAx witnessW witnessM)
        (modeLamCx witnessW witnessM) (modeLamBx witnessW witnessM) (d := 1))
      (Sy : TransitionSimilarity (modeLamAy witnessW witnessM)
        (modeLamCy witnessW witnessM) (modeLamBy witnessW witnessM) (d := 1)),
      max ‖Sx.T‖ ‖Sy.T‖ < 1 := by
  have hW : IsValidMixingMatrix witnessW :=
    isValidMixingMatrix_twoAgentMixMat (by norm_num) (by norm_num)
  obtain ⟨q, hq_eq, hq_eval⟩ := exists_aeval_eq_sqrt_one_sub_augMixMat hW 1
  have hAx : ∀ m : Fin (2 - 1), modeLamAx witnessW witnessM m = lamHat witnessW m := fun m ↦ by
    rw [modeLamAx_def]
    simp only [witnessM, edMatrices_matAx]
    rw [show augMixMat witnessW 1 =
        Polynomial.aeval (augMixMat witnessW 1) (Polynomial.X : Polynomial ℝ) by simp,
      extractModeEig_aeval hW]
    simp
  have hCx : ∀ m : Fin (2 - 1), modeLamCx witnessW witnessM m = 1 := fun m ↦ by
    rw [modeLamCx_def]
    simp only [witnessM, edMatrices_matCx]
    rw [show (1 : BlockMat 2 1) =
        Polynomial.aeval (augMixMat witnessW 1) (1 : Polynomial ℝ) by simp,
      extractModeEig_aeval hW]
    simp
  have hBx : ∀ m : Fin (2 - 1),
      modeLamBx witnessW witnessM m = Real.sqrt (1 - lamHat witnessW m) := fun m ↦ by
    rw [modeLamBx_def]
    simp only [witnessM, edMatrices_matBx, hq_eq]
    rw [extractModeEig_aeval hW, hq_eval m]
  have hAy : ∀ m : Fin (2 - 1), modeLamAy witnessW witnessM m = lamHat witnessW m := fun m ↦ by
    rw [modeLamAy_def]
    simp only [witnessM, edMatrices_matAy]
    rw [show augMixMat witnessW 1 =
        Polynomial.aeval (augMixMat witnessW 1) (Polynomial.X : Polynomial ℝ) by simp,
      extractModeEig_aeval hW]
    simp
  have hCy : ∀ m : Fin (2 - 1), modeLamCy witnessW witnessM m = 1 := fun m ↦ by
    rw [modeLamCy_def]
    simp only [witnessM, edMatrices_matCy]
    rw [show (1 : BlockMat 2 1) =
        Polynomial.aeval (augMixMat witnessW 1) (1 : Polynomial ℝ) by simp,
      extractModeEig_aeval hW]
    simp
  have hBy : ∀ m : Fin (2 - 1),
      modeLamBy witnessW witnessM m = Real.sqrt (1 - lamHat witnessW m) := fun m ↦ by
    rw [modeLamBy_def]
    simp only [witnessM, edMatrices_matBy, hq_eq]
    rw [extractModeEig_aeval hW, hq_eval m]
  obtain ⟨Sx, hSx⟩ := exists_transitionSimilarity_ed_extra_of_nonneg (d := 1)
    (la := modeLamAx witnessW witnessM) (lc := modeLamCx witnessW witnessM)
    (lb := modeLamBx witnessW witnessM) (lam := lamHat witnessW)
    (fun m ↦ by rw [lamHat_witnessW m]; norm_num)
    (fun m ↦ by rw [hAx m, hCx m, mul_one]) hBx
  obtain ⟨Sy, hSy⟩ := exists_transitionSimilarity_ed_extra_of_nonneg (d := 1)
    (la := modeLamAy witnessW witnessM) (lc := modeLamCy witnessW witnessM)
    (lb := modeLamBy witnessW witnessM) (lam := lamHat witnessW)
    (fun m ↦ by rw [lamHat_witnessW m]; norm_num)
    (fun m ↦ by rw [hAy m, hCy m, mul_one]) hBy
  exact ⟨Sx, Sy, max_lt hSx hSy⟩

private lemma witness_costFunctionAssumption :
    CostFunctionAssumption witnessJ witnessGx witnessGy 1 ∧
      (∃ x y, witnessJ x y < maxEnvelope witnessJ x) ∧
      (∀ x y, witnessGx x y = (2 : ℝ)⁻¹ • ∑ k, witnessGradXJ k x y) ∧
      (∀ x y, witnessGy x y = (2 : ℝ)⁻¹ • ∑ k, witnessGradYJ k x y) ∧
      (∀ x y, witnessJ x y = globalCost witnessJLoc x y) := by
  let ev0 : LocalVec 1 →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hdx : ∀ x y : LocalVec 1,
      HasFDerivAt (fun x' ↦ witnessJ x' y) (innerSL ℝ (witnessGx x y)) x := fun x y ↦ by
    have h1 := (((ev0.hasFDerivAt (x := x)).pow 2).sub_const ((y 0) ^ 2)).const_mul (1 / 2 : ℝ)
    have hfun : (fun x' : LocalVec 1 ↦ (1 / 2 : ℝ) * (ev0 x' ^ 2 - (y 0) ^ 2)) =
        (fun x' ↦ witnessJ x' y) := by ext x'; dsimp [witnessJ, ev0]; ring
    rw [hfun] at h1
    refine h1.congr_fderiv ?_
    ext v
    simp only [smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
      innerSL_apply_apply, localVec1_inner, witnessGx, ev0, EuclideanSpace.proj]
    dsimp; ring
  have hdy : ∀ x y : LocalVec 1,
      HasFDerivAt (fun y' ↦ witnessJ x y') (innerSL ℝ (witnessGy x y)) y := fun x y ↦ by
    have h1 := ((((ev0.hasFDerivAt (x := y)).pow 2).const_sub ((x 0) ^ 2))).const_mul (1 / 2 : ℝ)
    have hfun : (fun y' : LocalVec 1 ↦ (1 / 2 : ℝ) * ((x 0) ^ 2 - ev0 y' ^ 2)) =
        (fun y' ↦ witnessJ x y') := by ext y'; dsimp [witnessJ, ev0]; ring
    rw [hfun] at h1
    refine h1.congr_fderiv ?_
    ext v
    simp only [smul_apply, neg_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
      innerSL_apply_apply, localVec1_inner, witnessGy, PiLp.neg_apply, ev0, EuclideanSpace.proj]
    dsimp; ring
  have hmax : ∀ x : LocalVec 1, IsMaxOn (witnessJ x) Set.univ 0 := fun x y _ ↦ by
    change witnessJ x y ≤ witnessJ x 0
    dsimp [witnessJ]; simp; nlinarith [sq_nonneg (y 0)]
  have hbdd : ∀ x : LocalVec 1, BddAbove (Set.range (witnessJ x)) := fun x ↦
    ⟨(x 0) ^ 2 / 2, by rintro _ ⟨y, rfl⟩; dsimp [witnessJ]; nlinarith [sq_nonneg (y 0)]⟩
  have henv : ∀ x : LocalVec 1,
      Optimization.plMaxEnvelope witnessJ x = (x 0) ^ 2 / 2 := fun x ↦ by
    rw [Optimization.plMaxEnvelope_eq_of_isMaxOn (hmax x)]
    dsimp [witnessJ]; simp
  have hpl : ∀ x y : LocalVec 1,
      2 * (1 : ℝ) * (Optimization.plMaxEnvelope witnessJ x - witnessJ x y) ≤
        ‖witnessGy x y‖ ^ 2 := fun x y ↦ by
    rw [henv x, localVec1_norm_sq]
    dsimp [witnessJ, witnessGy]; simp only [neg_sq]; linarith
  have hbddBelow : BddBelow (Set.range (Optimization.plMaxEnvelope witnessJ)) :=
    ⟨0, by rintro _ ⟨x, rfl⟩; rw [henv x]; positivity⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [costFunctionAssumption_iff]
    exact ⟨zero_lt_one, hdx, hdy, hbdd, hpl, hbddBelow⟩
  · let e₁ : LocalVec 1 := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
    refine ⟨0, e₁, ?_⟩
    rw [maxEnvelope_def, henv 0]
    dsimp [witnessJ, e₁]; norm_num
  · intro x y; ext j; fin_cases j
    simp [Fin.sum_univ_two, witnessGx, witnessGradXJ]; ring
  · intro x y; ext j; fin_cases j
    simp [witnessGy, witnessGradYJ]
  · intro x y
    simp only [globalCost_def, Fin.sum_univ_two, witnessJLoc, witnessJ]
    norm_cast; ring

private lemma witness_localOracleAssumption :
    LocalOracleAssumption witnessNuData witnessGradXQ witnessGradYQ witnessGradXJ witnessGradYJ
      2 0 := by
  rw [localOracleAssumption_iff]
  refine ⟨fun _ ↦ inferInstanceAs (IsProbabilityMeasure (Measure.dirac ())),
    by norm_num, le_rfl,
    fun k x y ↦ by dsimp only [witnessNuData]; exact memLp_const (witnessGradXJ k x y),
    fun k x y ↦ by dsimp only [witnessNuData]; exact memLp_const (witnessGradYJ k x y),
    fun k x₁ x₂ y₁ y₂ ↦ ?_, fun k x₁ x₂ y₁ y₂ ↦ ?_,
    fun k ↦ ?_, fun k ↦ ?_, fun k x y ↦ ?_, fun k x y ↦ ?_,
    fun k x y ↦ ?_, fun k x y ↦ ?_⟩
  · simp only [witnessNuData, witnessGradXQ, integral_dirac, localVec1_norm_sq]
    fin_cases k
    · simp only [PiLp.sub_apply, witnessGradXJ]
      have hy : (0 : ℝ) ≤ (y₁ 0 - y₂ 0) ^ 2 := sq_nonneg _
      nlinarith [sq_nonneg (x₁ 0 - x₂ 0)]
    · simp only [PiLp.sub_apply, witnessGradXJ]
      have hx : (0 : ℝ) ≤ (x₁ 0 - x₂ 0) ^ 2 := sq_nonneg _
      have hy : (0 : ℝ) ≤ (y₁ 0 - y₂ 0) ^ 2 := sq_nonneg _
      nlinarith
  · simp only [witnessNuData, witnessGradYQ, integral_dirac, localVec1_norm_sq, PiLp.sub_apply,
      witnessGradYJ, PiLp.neg_apply]
    have hx : (0 : ℝ) ≤ (x₁ 0 - x₂ 0) ^ 2 := sq_nonneg _
    nlinarith [sq_nonneg (y₁ 0 - y₂ 0)]
  · have hcont : Continuous fun p : LocalVec 1 × LocalVec 1 × Unit ↦
        witnessGradXQ k p.1 p.2.1 p.2.2 := by
      fin_cases k
      · refine Continuous.comp (PiLp.continuous_toLp 2 _) (continuous_pi fun _ : Fin 1 ↦ ?_)
        exact (((continuous_apply 0).comp (PiLp.continuous_ofLp 2 _)).comp
          continuous_fst).const_mul 2 |>.add continuous_const
      · exact continuous_const
    exact hcont.measurable
  · exact ((continuous_fst.comp continuous_snd).neg).measurable
  · simp [witnessNuData, witnessGradXQ]
  · simp [witnessNuData, witnessGradYQ]
  · simp [witnessNuData, witnessGradXQ]
  · simp [witnessNuData, witnessGradYQ]

private lemma witness_sampling (b : ℕ) (μx μy : ℝ) :
    DamaStochasticSampling (Measure.dirac ()) witnessNuData witnessM
      witnessGradXQ witnessGradYQ witnessGradXJ witnessGradYJ μx μy (1 / 2) 0 false 3
      (witnessInp b) := by
  have hp : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hMap : ∀ (f : Unit → Unit), (Measure.dirac ()).map f = Measure.dirac () := fun f ↦ by
    have hf : f = fun _ ↦ () := funext fun u ↦ Subsingleton.elim (f u) ()
    rw [hf, Measure.map_const, measure_univ, one_smul]
  refine ⟨hp, memLp_const _, memLp_const _,
    fun _ ↦ ⟨isInConsensus_zero, isInConsensus_zero, rfl, rfl⟩,
    fun _ _ ↦ ⟨measurable_const, hMap _⟩,
    fun _ _ ↦ indepFun_const_right _ _,
    fun _ _ _ ↦ indepFun_const_right _ _,
    fun i _ ↦ ?_⟩
  refine ⟨⟨measurable_const, ?_, ?_, indepFun_const_left _ _⟩,
    ⟨fun _ _ ↦ ⟨measurable_const, hMap _⟩,
      fun _ _ ↦ indepFun_const_right _ _,
      fun _ _ _ ↦ indepFun_const_right _ _⟩,
    ?_⟩
  · have he : {ω : Unit | (witnessInp b).coin i ω = true} = ∅ := by ext ⟨⟩; simp [witnessInp]
    rw [he, measureReal_empty]
  · have hu : {ω : Unit | (witnessInp b).coin i ω = false} = Set.univ := by
      ext ⟨⟩; simp [witnessInp]
    rw [hu, probReal_univ, sub_zero]
  · simp only [Bool.false_eq_true, ↓reduceIte]
    intro _ k
    exact ⟨batchAvg_const (witnessGradXJ k _ _), batchAvg_const (witnessGradYJ k _ _)⟩

private lemma witness_stepSize_props (b : ℕ) [NeZero b]
    (Sx : TransitionSimilarity (modeLamAx witnessW witnessM)
      (modeLamCx witnessW witnessM) (modeLamBx witnessW witnessM) (d := 1))
    (Sy : TransitionSimilarity (modeLamAy witnessW witnessM)
      (modeLamCy witnessW witnessM) (modeLamBy witnessW witnessM) (d := 1))
    (hρ : max ‖Sx.T‖ ‖Sy.T‖ < 1) :
    0 < witnessMuY Sx Sy ∧ witnessMuY Sx Sy ≤ 1 / 20 ∧
      witnessMuY Sx Sy ≤ min (1 / (4 * 2)) (1 / (4 * 1)) ∧
      witnessMuY Sx Sy ≤ 1 ∧
      0 < witnessMuX Sx Sy ∧
      witnessMuX Sx Sy ≤ witnessMuY Sx Sy / (32 * conditionNumber 2 1 ^ 2) ∧
      768 * qPiFactor witnessW witnessM Sx Sy * invLamMinBSq witnessW witnessM *
        lamMaxA witnessW witnessM ^ 2 * 2 ^ 2 * witnessMuY Sx Sy ^ 2 ≤
          (1 - max ‖Sx.T‖ ‖Sy.T‖) ^ 2 ∧
      96 * 2 ^ 2 * witnessMuY Sx Sy ^ 2 ≤ (b : ℝ) * (2 : ℝ) * barBeta 0 (1 / 2) := by
  have hM : CombinationMatrixAssumption witnessW witnessM :=
    combinationMatrixAssumption_ed_twoAgentMixMat (by norm_num) (by norm_num) 1 1
  have hQPi_nn : 0 ≤ qPiFactor witnessW witnessM Sx Sy :=
    qPiFactor_nonneg witnessW witnessM Sx Sy
  have hInvB_nn : 0 ≤ invLamMinBSq witnessW witnessM := invLamMinBSq_nonneg hM
  have hLamA_nn : 0 ≤ lamMaxA witnessW witnessM := lamMaxA_nonneg witnessW witnessM
  set D : ℝ := 768 * qPiFactor witnessW witnessM Sx Sy * invLamMinBSq witnessW witnessM *
    lamMaxA witnessW witnessM ^ 2 * 4 + 1
  have hD_ge1 : 1 ≤ D := by
    have hnn : 0 ≤ 768 * qPiFactor witnessW witnessM Sx Sy * invLamMinBSq witnessW witnessM *
        lamMaxA witnessW witnessM ^ 2 * 4 := by positivity
    dsimp [D]; linarith
  have h1mρ : 0 < 1 - max ‖Sx.T‖ ‖Sy.T‖ := sub_pos.mpr hρ
  have hμy_pos : 0 < witnessMuY Sx Sy := by
    rw [witnessMuY]; exact lt_min (by norm_num) (div_pos (sq_pos_of_pos h1mρ) (by linarith))
  have hμy_20 : witnessMuY Sx Sy ≤ 1 / 20 := min_le_left _ _
  have hμy_le : witnessMuY Sx Sy ≤ min (1 / (4 * 2)) (1 / (4 * 1)) :=
    hμy_20.trans (le_min (by norm_num) (by norm_num))
  have hμy_one : witnessMuY Sx Sy ≤ 1 := hμy_20.trans (by norm_num)
  have hμx_pos : 0 < witnessMuX Sx Sy := by rw [witnessMuX]; positivity
  have hμx_le : witnessMuX Sx Sy ≤ witnessMuY Sx Sy / (32 * conditionNumber 2 1 ^ 2) := by
    rw [witnessMuX, conditionNumber_def]; norm_num
  have hCoup : 768 * qPiFactor witnessW witnessM Sx Sy * invLamMinBSq witnessW witnessM *
      lamMaxA witnessW witnessM ^ 2 * 2 ^ 2 * witnessMuY Sx Sy ^ 2 ≤
      (1 - max ‖Sx.T‖ ‖Sy.T‖) ^ 2 := by
    have hμy_D : witnessMuY Sx Sy ≤ (1 - max ‖Sx.T‖ ‖Sy.T‖) ^ 2 / D := min_le_right _ _
    have hsq : witnessMuY Sx Sy ^ 2 ≤ witnessMuY Sx Sy := by nlinarith only [hμy_pos, hμy_one]
    have hD_prod : D * witnessMuY Sx Sy ≤ (1 - max ‖Sx.T‖ ‖Sy.T‖) ^ 2 := by
      calc D * witnessMuY Sx Sy ≤ D * ((1 - max ‖Sx.T‖ ‖Sy.T‖) ^ 2 / D) :=
            mul_le_mul_of_nonneg_left hμy_D (by linarith)
        _ = (1 - max ‖Sx.T‖ ‖Sy.T‖) ^ 2 := mul_div_cancel₀ _ (by linarith)
    have hcoeff : 768 * qPiFactor witnessW witnessM Sx Sy * invLamMinBSq witnessW witnessM *
        lamMaxA witnessW witnessM ^ 2 * 2 ^ 2 ≤ D := by
      dsimp [D]; linarith
    calc 768 * qPiFactor witnessW witnessM Sx Sy * invLamMinBSq witnessW witnessM *
          lamMaxA witnessW witnessM ^ 2 * 2 ^ 2 * witnessMuY Sx Sy ^ 2
        ≤ D * witnessMuY Sx Sy ^ 2 := mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _)
      _ ≤ D * witnessMuY Sx Sy := mul_le_mul_of_nonneg_left hsq (by linarith)
      _ ≤ (1 - max ‖Sx.T‖ ‖Sy.T‖) ^ 2 := hD_prod
  have hBatch : 96 * 2 ^ 2 * witnessMuY Sx Sy ^ 2 ≤ (b : ℝ) * (2 : ℝ) * barBeta 0 (1 / 2) := by
    have hb1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (NeZero.pos b)
    have hbar : barBeta (0 : ℝ) (1 / 2) = 1 / 2 := by rw [barBeta_def]; norm_num
    have hsq : witnessMuY Sx Sy ^ 2 ≤ (1 / 20 : ℝ) ^ 2 := by nlinarith only [hμy_pos, hμy_20]
    rw [hbar]; nlinarith only [hb1, hsq]
  exact ⟨hμy_pos, hμy_20, hμy_le, hμy_one, hμx_pos, hμx_le, hCoup, hBatch⟩

private lemma witness_trajectory_metrics (b : ℕ) [NeZero b] (μx μy : ℝ) :
    let s := damaRunState witnessM witnessGradXQ witnessGradYQ μx μy (1 / 2) (witnessInp b)
    let Mx := damaRunMx witnessM witnessGradXQ witnessGradYQ μx μy (1 / 2) (witnessInp b)
    let My := damaRunMy witnessM witnessGradXQ witnessGradYQ μx μy (1 / 2) (witnessInp b)
    (∫ ω, envelopeGap witnessJ (centroid ((witnessInp b).init ω).x) ∂(Measure.dirac ())) = 0 ∧
      (∫ ω, dualSuboptGap witnessJ (centroid ((witnessInp b).init ω).x)
        (centroid ((witnessInp b).init ω).y) ∂(Measure.dirac ())) = 0 ∧
      (∫ ω, sampleInitDisagreement witnessM (Mx 0 ω) (My 0 ω) ∂(Measure.dirac ())) = 1 / 4 ∧
      μx ^ 4 / 12 ≤ (1 / (3 : ℝ)) * ∑ i ∈ Finset.range 3,
        ((∫ ω, ‖witnessGx (centroid (s i ω).x) (centroid (s i ω).y)‖ ^ 2 ∂(Measure.dirac ())) +
          (∫ ω, ‖witnessGy (centroid (s i ω).x) (centroid (s i ω).y)‖ ^ 2
            ∂(Measure.dirac ()))) := by
  have hM : CombinationMatrixAssumption witnessW witnessM :=
    combinationMatrixAssumption_ed_twoAgentMixMat (by norm_num) (by norm_num) 1 1
  dsimp only
  simp only [integral_dirac]
  set s := damaRunState witnessM witnessGradXQ witnessGradYQ μx μy (1 / 2) (witnessInp b)
  set Mx := damaRunMx witnessM witnessGradXQ witnessGradYQ μx μy (1 / 2) (witnessInp b)
  set My := damaRunMy witnessM witnessGradXQ witnessGradYQ μx μy (1 / 2) (witnessInp b)
  have henv : ∀ x : LocalVec 1,
      Optimization.plMaxEnvelope witnessJ x = (x 0) ^ 2 / 2 := fun x ↦ by
    rw [Optimization.plMaxEnvelope_eq_of_isMaxOn (yStar := 0) fun y _ ↦ ?_]
    · dsimp [witnessJ]; simp
    · change witnessJ x y ≤ witnessJ x 0
      dsimp [witnessJ]; simp; nlinarith [sq_nonneg (y 0)]
  have henv0 : maxEnvelope witnessJ 0 = 0 := by rw [maxEnvelope_def, henv 0]; simp
  have hopt0 : optEnvelopeVal witnessJ = 0 := by
    rw [optEnvelopeVal_def]
    refine le_antisymm (csInf_le ⟨0, by
        rintro _ ⟨x, rfl⟩; rw [henv x]; positivity⟩ ⟨0, by
      rw [← maxEnvelope_def, henv0]⟩) (le_csInf ⟨_, ⟨0, rfl⟩⟩ fun r ⟨x, hx⟩ ↦ by
        rw [← hx, henv x]; positivity)
  have hGp0 : envelopeGap witnessJ (centroid ((witnessInp b).init ()).x) = 0 := by
    have hinitx : centroid ((witnessInp b).init ()).x = 0 := by simp [witnessInp]
    rw [hinitx, envelopeGap_def, henv0, hopt0, sub_zero]
  have hΔc0 : dualSuboptGap witnessJ (centroid ((witnessInp b).init ()).x)
      (centroid ((witnessInp b).init ()).y) = 0 := by
    have hinitx : centroid ((witnessInp b).init ()).x = 0 := by simp [witnessInp]
    have hinity : centroid ((witnessInp b).init ()).y = 0 := by simp [witnessInp]
    rw [hinitx, hinity, dualSuboptGap_def, henv0]
    dsimp [witnessJ]; simp
  have hMx0_0 : blockSlice (Mx 0 ()) 0 = WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ)) := by
    simp [Mx, damaRunMx_zero, witnessInp, damaInitGrad_def, witnessGradXQ, witnessGradXJ]
  have hMx0_1 : blockSlice (Mx 0 ()) 1 = WithLp.toLp 2 (fun _ : Fin 1 ↦ (-1 : ℝ)) := by
    simp [Mx, damaRunMx_zero, witnessInp, damaInitGrad_def, witnessGradXQ, witnessGradXJ]
  have hMy0 : My 0 () = 0 := by
    apply blockVec_ext; intro k
    simp [My, damaRunMy_zero, witnessInp, damaInitGrad_def, witnessGradYQ, witnessGradYJ]
  have hcentMx0 : centroid (Mx 0 ()) = 0 := by
    rw [centroid_def, Fin.sum_univ_two, hMx0_0, hMx0_1]
    ext j; fin_cases j; simp
  have hAxMx0 : matAct witnessM.matAx (Mx 0 ()) = (1 / 2 : ℝ) • Mx 0 () := by
    apply blockVec_ext; intro k
    rw [show witnessM = edMatrices witnessW 1 1 from rfl, edMatrices_matAx, augMixMat_def,
      blockSlice_matAct_kronecker_one, Fin.sum_univ_two, blockSlice_smul]
    fin_cases k
    · change witnessW 0 0 • blockSlice (Mx 0 ()) 0 + witnessW 0 1 • blockSlice (Mx 0 ()) 1 =
        (1 / 2 : ℝ) • blockSlice (Mx 0 ()) 0
      rw [hMx0_0, hMx0_1]
      ext j; fin_cases j
      simp only [witnessW, twoAgentMixMat_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      change (if (0 : Fin 2) = 0 then (3 / 4 : ℝ) else 1 - 3 / 4) * 1 +
        (if (0 : Fin 2) = 1 then (3 / 4 : ℝ) else 1 - 3 / 4) * (-1) = 1 / 2 * 1
      norm_num
    · change witnessW 1 0 • blockSlice (Mx 0 ()) 0 + witnessW 1 1 • blockSlice (Mx 0 ()) 1 =
        (1 / 2 : ℝ) • blockSlice (Mx 0 ()) 1
      rw [hMx0_0, hMx0_1]
      ext j; fin_cases j
      simp only [witnessW, twoAgentMixMat_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      change (if (1 : Fin 2) = 0 then (3 / 4 : ℝ) else 1 - 3 / 4) * 1 +
        (if (1 : Fin 2) = 1 then (3 / 4 : ℝ) else 1 - 3 / 4) * (-1) = 1 / 2 * (-1)
      norm_num
  have hζ₀ : sampleInitDisagreement witnessM (Mx 0 ()) (My 0 ()) = 1 / 4 := by
    rw [sampleInitDisagreement_def, hMy0, matAct_zero_right, norm_zero, zero_pow two_ne_zero,
      add_zero, matAct_sub_left, matAct_consensusMat, hcentMx0, consensusVec_zero, sub_zero]
    have hnormMx0 : ‖Mx 0 ()‖ ^ 2 = 2 := by
      rw [norm_blockVec_sq_eq_sum, Fin.sum_univ_two, hMx0_0, hMx0_1, localVec1_norm_sq,
        localVec1_norm_sq]
      norm_num
    rw [hAxMx0, norm_smul, Real.norm_of_nonneg (by norm_num), mul_pow, hnormMx0]
    norm_num
  have hs0 : s 0 () = ⟨0, 0, 0, 0⟩ := by
    simp only [s, damaRunState_zero]; rfl
  have hs0x : (s 0 ()).x = 0 := by rw [hs0]
  have hs0y : (s 0 ()).y = 0 := by rw [hs0]
  have hs1x : (s 1 ()).x = -(μx / 2) • Mx 0 () := by
    rw [show s 1 () = damaPrimalDualStep witnessM μx μy (s 0 ()) (Mx 0 ()) (My 0 ()) from
        damaRunState_succ _ _ _ _ _ _ _ 0 (),
      damaPrimalDualStep_x, hs0]
    simp only [matAct_zero_right, zero_sub, sub_zero, matAct_neg, matAct_smul, hAxMx0, smul_smul,
      neg_smul]
    congr 2; ring
  have hs1y : (s 1 ()).y = 0 := by
    rw [show s 1 () = damaPrimalDualStep witnessM μx μy (s 0 ()) (Mx 0 ()) (My 0 ()) from
        damaRunState_succ _ _ _ _ _ _ _ 0 (),
      damaPrimalDualStep_y, hs0, hMy0]
    simp only [smul_zero, add_zero, matAct_zero_right, sub_self]
  have hcentS1x : centroid (s 1 ()).x = 0 := by rw [hs1x, centroid_smul, hcentMx0, smul_zero]
  have hs1x_0 : blockSlice (s 1 ()).x 0 0 = -(μx / 2) := by
    rw [hs1x, blockSlice_smul, hMx0_0]; simp
  have hMx1_0 : blockSlice (Mx 1 ()) 0 = WithLp.toLp 2 (fun _ : Fin 1 ↦ 1 - μx) := by
    rw [show Mx 1 () = damaBlockGraceStep witnessGradXQ (1 / 2) ((witnessInp b).coin 0 ())
        (Mx 0 ()) (s 0 ()).x (s 1 ()).x (s 0 ()).y (s 1 ()).y
        ((witnessInp b).largeBatch 0 ()) ((witnessInp b).miniBatch 0 ()) from
        damaRunMx_succ _ _ _ _ _ _ _ 0 (),
      blockSlice_damaBlockGraceStep, show (witnessInp b).coin 0 () = false from rfl,
      damaGraceStep_false, hMx0_0, hs0x, hs0y, hs1y, blockSlice_zero]
    simp only [batchAvg_const, witnessGradXQ, witnessGradXJ]
    ext j; fin_cases j
    change (1 - 1 / 2 : ℝ) * ((1 : ℝ) - (2 * (0 : LocalVec 1) 0 + 1)) +
      (2 * blockSlice (s 1 ()).x 0 0 + 1) = 1 - μx
    rw [hs1x_0]; simp; ring
  have hMx1_1 : blockSlice (Mx 1 ()) 1 = WithLp.toLp 2 (fun _ : Fin 1 ↦ (-1 : ℝ)) := by
    rw [show Mx 1 () = damaBlockGraceStep witnessGradXQ (1 / 2) ((witnessInp b).coin 0 ())
        (Mx 0 ()) (s 0 ()).x (s 1 ()).x (s 0 ()).y (s 1 ()).y
        ((witnessInp b).largeBatch 0 ()) ((witnessInp b).miniBatch 0 ()) from
        damaRunMx_succ _ _ _ _ _ _ _ 0 (),
      blockSlice_damaBlockGraceStep, show (witnessInp b).coin 0 () = false from rfl,
      damaGraceStep_false, hMx0_1, hs0x, hs0y, hs1y, blockSlice_zero]
    simp only [batchAvg_const, witnessGradXQ, witnessGradXJ]
    ext j; fin_cases j
    change (1 - 1 / 2 : ℝ) * ((-1 : ℝ) - (-1)) + (-1) = -1
    ring
  have hcentMx1 : centroid (Mx 1 ()) 0 = -(μx / 2) := by
    rw [centroid_def, Fin.sum_univ_two, hMx1_0, hMx1_1]
    change (2 : ℝ)⁻¹ * ((1 - μx) + (-1)) = -(μx / 2)
    ring
  have hcentS2x : centroid (s 2 ()).x 0 = μx ^ 2 / 2 := by
    have hstep := centroid_damaTrajectory_x_succ hM μx μy ((witnessInp b).init ())
      (fun t ↦ Mx t ()) (fun t ↦ My t ()) 1
    have hs_eq : ∀ t, s t () = damaTrajectory witnessM μx μy ((witnessInp b).init ())
        (fun r ↦ Mx r ()) (fun r ↦ My r ()) t :=
      fun t ↦ damaRunState_eq_damaTrajectory witnessM witnessGradXQ witnessGradYQ μx μy (1 / 2)
        (witnessInp b) t ()
    rw [← hs_eq 2, ← hs_eq 1] at hstep
    have h0 := congrArg (fun v : LocalVec 1 ↦ v 0) hstep
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hcentS1x, PiLp.zero_apply,
      hcentMx1] at h0
    linarith [h0]
  have hLHS : μx ^ 4 / 12 ≤ (1 / (3 : ℝ)) * ∑ i ∈ Finset.range 3,
      (‖witnessGx (centroid (s i ()).x) (centroid (s i ()).y)‖ ^ 2 +
        ‖witnessGy (centroid (s i ()).x) (centroid (s i ()).y)‖ ^ 2) := by
    have hterm2 : μx ^ 4 / 4 ≤
        ‖witnessGx (centroid (s 2 ()).x) (centroid (s 2 ()).y)‖ ^ 2 +
          ‖witnessGy (centroid (s 2 ()).x) (centroid (s 2 ()).y)‖ ^ 2 := by
      have hgx2 : ‖witnessGx (centroid (s 2 ()).x) (centroid (s 2 ()).y)‖ ^ 2 = μx ^ 4 / 4 := by
        rw [witnessGx, localVec1_norm_sq, hcentS2x]; ring
      have hgy2 : 0 ≤ ‖witnessGy (centroid (s 2 ()).x) (centroid (s 2 ()).y)‖ ^ 2 := sq_nonneg _
      linarith
    have hmem2 : (2 : ℕ) ∈ Finset.range 3 := Finset.mem_range.mpr (by norm_num)
    have hsum_ge := Finset.single_le_sum (f := fun i ↦
      ‖witnessGx (centroid (s i ()).x) (centroid (s i ()).y)‖ ^ 2 +
        ‖witnessGy (centroid (s i ()).x) (centroid (s i ()).y)‖ ^ 2)
      (fun _ _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)) hmem2
    nlinarith only [hterm2, hsum_ge, sq_nonneg μx]
  exact ⟨hGp0, hΔc0, hζ₀, hLHS⟩

/-! ### 3. Unscaled Theorem 1 Counterexample & Joint Non-Vacuity Witness -/

/-- **Counterexample refuting the unscaled literal Theorem 1 bound**
(`\label{main:theorem:main}`, `Part_I_Arxiv.tex:1633-1660`): under every standing hypothesis of
Theorem 1 on `K = 2, d₁ = d₂ = 1` with `ED` matrices on `twoAgentMixMat (3 / 4)`, `L_f = 2, ν = 1,
σ = 0, p = 0, β = 1 / 2, b₀ = B = 1, T = 3`, and heterogeneous local quadratics summing to
`(x₀² - y₀²) / 2`, the unscaled literal RHS `C * paperRHS b` decays as `O(1 / b) → 0` as `b → ∞`
while the trajectory stationarity average remains strictly positive and independent of `b`. -/
theorem main_theorem_dama_unscaled_counterexample :
    ∃ (Sx : TransitionSimilarity (modeLamAx witnessW witnessM)
        (modeLamCx witnessW witnessM) (modeLamBx witnessW witnessM) (d := 1))
      (Sy : TransitionSimilarity (modeLamAy witnessW witnessM)
        (modeLamCy witnessW witnessM) (modeLamBy witnessW witnessM) (d := 1)),
      CombinationMatrixAssumption witnessW witnessM ∧
      max ‖Sx.T‖ ‖Sy.T‖ < 1 ∧
      LocalOracleAssumption witnessNuData witnessGradXQ witnessGradYQ witnessGradXJ witnessGradYJ
        2 0 ∧
      CostFunctionAssumption witnessJ witnessGx witnessGy 1 ∧
      (1 : ℝ) ≤ 2 ∧
      (∃ x y, witnessJ x y < maxEnvelope witnessJ x) ∧
      (∀ x y, witnessGx x y = (2 : ℝ)⁻¹ • ∑ k, witnessGradXJ k x y) ∧
      (∀ x y, witnessGy x y = (2 : ℝ)⁻¹ • ∑ k, witnessGradYJ k x y) ∧
      0 < witnessMuY Sx Sy ∧ witnessMuY Sx Sy ≤ min (1 / (4 * 2)) (1 / (4 * 1)) ∧
      0 < witnessMuX Sx Sy ∧
      witnessMuX Sx Sy ≤ witnessMuY Sx Sy / (32 * conditionNumber 2 1 ^ 2) ∧
      768 * qPiFactor witnessW witnessM Sx Sy * invLamMinBSq witnessW witnessM *
        lamMaxA witnessW witnessM ^ 2 * 2 ^ 2 * witnessMuY Sx Sy ^ 2 ≤
          (1 - max ‖Sx.T‖ ‖Sy.T‖) ^ 2 ∧
      ∀ C : ℝ, ∃ (b : ℕ) (_ : NeZero b),
        DamaStochasticSampling (Measure.dirac ()) witnessNuData witnessM
          witnessGradXQ witnessGradYQ witnessGradXJ witnessGradYJ
          (witnessMuX Sx Sy) (witnessMuY Sx Sy) (1 / 2) 0 false 3 (witnessInp b) ∧
        96 * 2 ^ 2 * witnessMuY Sx Sy ^ 2 ≤ (b : ℝ) * (2 : ℝ) * barBeta 0 (1 / 2) ∧
        let s := damaRunState witnessM witnessGradXQ witnessGradYQ
          (witnessMuX Sx Sy) (witnessMuY Sx Sy) (1 / 2) (witnessInp b)
        let Mx := damaRunMx witnessM witnessGradXQ witnessGradYQ
          (witnessMuX Sx Sy) (witnessMuY Sx Sy) (1 / 2) (witnessInp b)
        let My := damaRunMy witnessM witnessGradXQ witnessGradYQ
          (witnessMuX Sx Sy) (witnessMuY Sx Sy) (1 / 2) (witnessInp b)
        let ρ := max ‖Sx.T‖ ‖Sy.T‖
        let κ := conditionNumber 2 1
        let Gp0 := ∫ ω, envelopeGap witnessJ (centroid ((witnessInp b).init ω).x)
          ∂(Measure.dirac ())
        let Δc0 := ∫ ω, dualSuboptGap witnessJ (centroid ((witnessInp b).init ω).x)
          (centroid ((witnessInp b).init ω).y) ∂(Measure.dirac ())
        let ζ₀Sq := ∫ ω, sampleInitDisagreement witnessM (Mx 0 ω) (My 0 ω)
          ∂(Measure.dirac ())
        C * (Gp0 / ((3 : ℝ) * witnessMuX Sx Sy) + κ ^ 2 * Δc0 / ((3 : ℝ) * witnessMuY Sx Sy) +
          κ ^ 2 * (paperA' 2 b witnessW witnessM 2 0 (1 / 2) ρ +
            paperC' 2 b witnessW witnessM 2 0 (1 / 2) ρ * witnessMuY Sx Sy ^ 2 +
            paperF' 2 b witnessW witnessM 2 0 (1 / 2)) * witnessMuY Sx Sy ^ 2 * ζ₀Sq /
            (3 : ℝ) +
          κ ^ 2 * paperB' 2 1 b witnessW witnessM 2 0 (1 / 2) ρ * witnessMuY Sx Sy ^ 2 * 0 ^ 2 /
            (3 : ℝ) +
          κ ^ 2 * (paperD' 2 1 b witnessW witnessM 2 0 (1 / 2) ρ false +
            paperE' 2 1 1 b 3 0 (1 / 2) false) * 0 ^ 2) <
        (1 / (3 : ℝ)) * ∑ i ∈ Finset.range 3,
          ((∫ ω, ‖witnessGx (centroid (s i ω).x) (centroid (s i ω).y)‖ ^ 2 ∂(Measure.dirac ())) +
            (∫ ω, ‖witnessGy (centroid (s i ω).x) (centroid (s i ω).y)‖ ^ 2
              ∂(Measure.dirac ()))) := by
  obtain ⟨Sx, Sy, hρ⟩ := exists_witness_transitionSimilarity
  have hM : CombinationMatrixAssumption witnessW witnessM :=
    combinationMatrixAssumption_ed_twoAgentMixMat (by norm_num) (by norm_num) 1 1
  obtain ⟨hCost, hExists, hgx, hgy, _⟩ := witness_costFunctionAssumption
  have hStep1 := witness_stepSize_props 1 Sx Sy hρ
  refine ⟨Sx, Sy, hM, hρ, witness_localOracleAssumption, hCost, by norm_num, hExists, hgx, hgy,
    hStep1.1, hStep1.2.2.1, hStep1.2.2.2.2.1, hStep1.2.2.2.2.2.1, hStep1.2.2.2.2.2.2.1, ?_⟩
  intro C
  set ρ := max ‖Sx.T‖ ‖Sy.T‖
  set κ := conditionNumber 2 1
  set μy := witnessMuY Sx Sy
  set μx := witnessMuX Sx Sy
  have hμx_pos : 0 < μx := hStep1.2.2.2.2.1
  have hμy_pos : 0 < μy := hStep1.1
  have h1mρ : 0 < 1 - ρ := sub_pos.mpr hρ
  have hBar : 0 < barBeta (0 : ℝ) (1 / 2) := by rw [barBeta_def]; norm_num
  set C₀ : ℝ := κ ^ 2 * (paperA' 2 1 witnessW witnessM 2 0 (1 / 2) ρ +
    paperC' 2 1 witnessW witnessM 2 0 (1 / 2) ρ * μy ^ 2 +
    paperF' 2 1 witnessW witnessM 2 0 (1 / 2)) * μy ^ 2 * (1 / 4) / 3
  have hC₀_nn : 0 ≤ C₀ := by
    have hc := paper_coeffs_nonneg hM (le_refl (0 : ℝ)) hBar hρ false
      (b₀ := 1) (B := 1) (b := 1) (T := 3) 2 μy
    have hA := hc.1; have hC := hc.2.2.1; have hF := hc.2.2.2.2.2.1
    dsimp [C₀]; positivity
  set eps : ℝ := μx ^ 4 / 12
  have heps_pos : 0 < eps := by dsimp [eps]; positivity
  obtain ⟨N, hN⟩ := exists_nat_gt (max (0 : ℝ) (C * C₀ / eps))
  refine ⟨N + 1, ⟨Nat.succ_ne_zero N⟩, witness_sampling (N + 1) μx μy,
    (witness_stepSize_props (N + 1) Sx Sy hρ).2.2.2.2.2.2.2, ?_⟩
  dsimp only
  obtain ⟨hGp0, hΔc0, hζ₀, hLHS⟩ := witness_trajectory_metrics (N + 1) μx μy
  rw [hGp0, hΔc0, hζ₀]
  have hb_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
  have hb_ge1 : (1 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le N)
  have hb_sq_ge : ((N + 1 : ℕ) : ℝ) ≤ ((N + 1 : ℕ) : ℝ) ^ 2 := by nlinarith only [hb_ge1]
  have hInvB_nn : 0 ≤ invLamMinBSq witnessW witnessM := invLamMinBSq_nonneg hM
  have hA_b : paperA' 2 (N + 1) witnessW witnessM 2 0 (1 / 2) ρ =
      paperA' 2 1 witnessW witnessM 2 0 (1 / 2) ρ / ((N + 1 : ℕ) : ℝ) := by
    rw [paperA'_def, paperA'_def]; simp only [Nat.cast_one]
    field_simp [hb_pos.ne', h1mρ.ne', hBar.ne']
  have hF_b : paperF' 2 (N + 1) witnessW witnessM 2 0 (1 / 2) =
      paperF' 2 1 witnessW witnessM 2 0 (1 / 2) / ((N + 1 : ℕ) : ℝ) := by
    rw [paperF'_def, paperF'_def]; simp only [Nat.cast_one]
    field_simp [hb_pos.ne', hBar.ne']
  have hC_b : paperC' 2 (N + 1) witnessW witnessM 2 0 (1 / 2) ρ ≤
      paperC' 2 1 witnessW witnessM 2 0 (1 / 2) ρ / ((N + 1 : ℕ) : ℝ) := by
    have hC1_nn : 0 ≤ paperC' 2 1 witnessW witnessM 2 0 (1 / 2) ρ :=
      (paper_coeffs_nonneg hM (le_refl (0 : ℝ)) hBar hρ false
        (b₀ := 1) (B := 1) (b := 1) (T := 3) 2 μy).2.2.1
    have heq : paperC' 2 (N + 1) witnessW witnessM 2 0 (1 / 2) ρ =
        paperC' 2 1 witnessW witnessM 2 0 (1 / 2) ρ / ((N + 1 : ℕ) : ℝ) ^ 2 := by
      rw [paperC'_def, paperC'_def]; simp only [Nat.cast_one]
      field_simp [hb_pos.ne', h1mρ.ne', hBar.ne']
    rw [heq]
    exact div_le_div_of_nonneg_left hC1_nn hb_pos hb_sq_ge
  have hzero : 0 / ((3 : ℝ) * μx) + κ ^ 2 * 0 / ((3 : ℝ) * μy) +
      κ ^ 2 * (paperA' 2 (N + 1) witnessW witnessM 2 0 (1 / 2) ρ +
        paperC' 2 (N + 1) witnessW witnessM 2 0 (1 / 2) ρ * μy ^ 2 +
        paperF' 2 (N + 1) witnessW witnessM 2 0 (1 / 2)) * μy ^ 2 * (1 / 4) / (3 : ℝ) +
      κ ^ 2 * paperB' 2 1 (N + 1) witnessW witnessM 2 0 (1 / 2) ρ * μy ^ 2 * 0 ^ 2 / (3 : ℝ) +
      κ ^ 2 * (paperD' 2 1 (N + 1) witnessW witnessM 2 0 (1 / 2) ρ false +
        paperE' 2 1 1 (N + 1) 3 0 (1 / 2) false) * 0 ^ 2 =
      κ ^ 2 * (paperA' 2 (N + 1) witnessW witnessM 2 0 (1 / 2) ρ +
        paperC' 2 (N + 1) witnessW witnessM 2 0 (1 / 2) ρ * μy ^ 2 +
        paperF' 2 (N + 1) witnessW witnessM 2 0 (1 / 2)) * μy ^ 2 * (1 / 4) / 3 := by ring
  have hRHS_bd :
      0 / ((3 : ℝ) * μx) + κ ^ 2 * 0 / ((3 : ℝ) * μy) +
        κ ^ 2 * (paperA' 2 (N + 1) witnessW witnessM 2 0 (1 / 2) ρ +
          paperC' 2 (N + 1) witnessW witnessM 2 0 (1 / 2) ρ * μy ^ 2 +
          paperF' 2 (N + 1) witnessW witnessM 2 0 (1 / 2)) * μy ^ 2 * (1 / 4) / (3 : ℝ) +
        κ ^ 2 * paperB' 2 1 (N + 1) witnessW witnessM 2 0 (1 / 2) ρ * μy ^ 2 * 0 ^ 2 / (3 : ℝ) +
        κ ^ 2 * (paperD' 2 1 (N + 1) witnessW witnessM 2 0 (1 / 2) ρ false +
          paperE' 2 1 1 (N + 1) 3 0 (1 / 2) false) * 0 ^ 2 ≤ C₀ / ((N + 1 : ℕ) : ℝ) := by
    rw [hzero, hA_b, hF_b]
    have hsum_le : paperA' 2 1 witnessW witnessM 2 0 (1 / 2) ρ / ((N + 1 : ℕ) : ℝ) +
        paperC' 2 (N + 1) witnessW witnessM 2 0 (1 / 2) ρ * μy ^ 2 +
        paperF' 2 1 witnessW witnessM 2 0 (1 / 2) / ((N + 1 : ℕ) : ℝ) ≤
        (paperA' 2 1 witnessW witnessM 2 0 (1 / 2) ρ +
          paperC' 2 1 witnessW witnessM 2 0 (1 / 2) ρ * μy ^ 2 +
          paperF' 2 1 witnessW witnessM 2 0 (1 / 2)) / ((N + 1 : ℕ) : ℝ) := by
      have hm := mul_le_mul_of_nonneg_right hC_b (sq_nonneg μy)
      linarith only [hm,
        show (paperA' 2 1 witnessW witnessM 2 0 (1 / 2) ρ +
          paperC' 2 1 witnessW witnessM 2 0 (1 / 2) ρ * μy ^ 2 +
          paperF' 2 1 witnessW witnessM 2 0 (1 / 2)) / ((N + 1 : ℕ) : ℝ) =
          paperA' 2 1 witnessW witnessM 2 0 (1 / 2) ρ / ((N + 1 : ℕ) : ℝ) +
            (paperC' 2 1 witnessW witnessM 2 0 (1 / 2) ρ / ((N + 1 : ℕ) : ℝ)) * μy ^ 2 +
            paperF' 2 1 witnessW witnessM 2 0 (1 / 2) / ((N + 1 : ℕ) : ℝ) by ring]
    have hm := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum_le (sq_nonneg κ)) (sq_nonneg μy))
      (by norm_num : (0 : ℝ) ≤ 1 / 4)) (by norm_num : (0 : ℝ) ≤ 3)
    exact hm.trans_eq (by dsimp [C₀]; ring)
  have hRHS_nn : 0 ≤
      0 / ((3 : ℝ) * μx) + κ ^ 2 * 0 / ((3 : ℝ) * μy) +
        κ ^ 2 * (paperA' 2 (N + 1) witnessW witnessM 2 0 (1 / 2) ρ +
          paperC' 2 (N + 1) witnessW witnessM 2 0 (1 / 2) ρ * μy ^ 2 +
          paperF' 2 (N + 1) witnessW witnessM 2 0 (1 / 2)) * μy ^ 2 * (1 / 4) / (3 : ℝ) +
        κ ^ 2 * paperB' 2 1 (N + 1) witnessW witnessM 2 0 (1 / 2) ρ * μy ^ 2 * 0 ^ 2 / (3 : ℝ) +
        κ ^ 2 * (paperD' 2 1 (N + 1) witnessW witnessM 2 0 (1 / 2) ρ false +
          paperE' 2 1 1 (N + 1) 3 0 (1 / 2) false) * 0 ^ 2 := by
    have hc := paper_coeffs_nonneg hM (le_refl (0 : ℝ)) hBar hρ false
      (b₀ := 1) (B := 1) (b := N + 1) (T := 3) 2 μy
    have hA := hc.1; have hC := hc.2.2.1; have hF := hc.2.2.2.2.2.1
    rw [hzero]; positivity
  have hLHS_eps : eps ≤ (1 / (3 : ℝ)) * ∑ i ∈ Finset.range 3,
      ((∫ ω, ‖witnessGx (centroid (damaRunState witnessM witnessGradXQ witnessGradYQ
        μx μy (1 / 2) (witnessInp (N + 1)) i ω).x)
        (centroid (damaRunState witnessM witnessGradXQ witnessGradYQ
          μx μy (1 / 2) (witnessInp (N + 1)) i ω).y)‖ ^ 2 ∂(Measure.dirac ())) +
        (∫ ω, ‖witnessGy (centroid (damaRunState witnessM witnessGradXQ witnessGradYQ
          μx μy (1 / 2) (witnessInp (N + 1)) i ω).x)
          (centroid (damaRunState witnessM witnessGradXQ witnessGradYQ
            μx μy (1 / 2) (witnessInp (N + 1)) i ω).y)‖ ^ 2 ∂(Measure.dirac ()))) := hLHS
  rcases le_or_gt C 0 with hC0 | hC0
  · have hmul_nonpos := mul_nonpos_of_nonpos_of_nonneg hC0 hRHS_nn
    linarith only [hmul_nonpos, heps_pos, hLHS_eps]
  · have hC_bd : C * (C₀ / ((N + 1 : ℕ) : ℝ)) < eps := by
      have hlt : C * C₀ / eps < ((N + 1 : ℕ) : ℝ) := by
        have h1 : (N : ℝ) < ((N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self N
        exact lt_of_le_of_lt (le_max_right _ _) (hN.trans h1)
      have hmul : C * C₀ < ((N + 1 : ℕ) : ℝ) * eps := (div_lt_iff₀ heps_pos).mp hlt
      rw [show C * (C₀ / ((N + 1 : ℕ) : ℝ)) = (C * C₀) / ((N + 1 : ℕ) : ℝ) by ring,
        div_lt_iff₀ hb_pos]
      linarith only [hmul]
    have hle := mul_le_mul_of_nonneg_left hRHS_bd hC0.le
    linarith only [hle, hC_bd, hLHS_eps]

/-- **Joint non-vacuity witness** for `dama_convergence_explicit`, `main_theorem_dama`,
`main_theorem_dama_of_exists_lt`, and `main_theorem_dama_paper_regime` at `K = 2, d₁ = d₂ = 1,
b₀ = B = b = 1, T = 3, L_f = 2, ν = 1, σ = 0, p = 0, β = 1 / 2, isOnline = false` with
strictly positive initial gradient disagreement `ζ₀² = 1 / 4 > 0` and strictly positive
finite-horizon stationarity LHS. -/
theorem dama_main_theorem_nonvacuity :
    ∃ (Sx : TransitionSimilarity (modeLamAx witnessW witnessM)
        (modeLamCx witnessW witnessM) (modeLamBx witnessW witnessM) (d := 1))
      (Sy : TransitionSimilarity (modeLamAy witnessW witnessM)
        (modeLamCy witnessW witnessM) (modeLamBy witnessW witnessM) (d := 1)),
      CombinationMatrixAssumption witnessW witnessM ∧
      max ‖Sx.T‖ ‖Sy.T‖ < 1 ∧
      LocalOracleAssumption witnessNuData witnessGradXQ witnessGradYQ witnessGradXJ witnessGradYJ
        2 0 ∧
      DamaStochasticSampling (Measure.dirac ()) witnessNuData witnessM
        witnessGradXQ witnessGradYQ witnessGradXJ witnessGradYJ
        (witnessMuX Sx Sy) (witnessMuY Sx Sy) (1 / 2) 0 false 3 (witnessInp 1) ∧
      ((1 / 2 : ℝ) ∈ Set.Icc 0 1 ∧ 0 < barBeta 0 (1 / 2)) ∧
      (∀ x y, witnessGx x y = (2 : ℝ)⁻¹ • ∑ k, witnessGradXJ k x y) ∧
      (∀ x y, witnessGy x y = (2 : ℝ)⁻¹ • ∑ k, witnessGradYJ k x y) ∧
      CostFunctionAssumption witnessJ witnessGx witnessGy 1 ∧
      ((1 : ℝ) ≤ 2 ∧ ∃ x y, witnessJ x y < maxEnvelope witnessJ x) ∧
      0 < witnessMuX Sx Sy ∧ 0 < witnessMuY Sx Sy ∧
      witnessMuY Sx Sy ≤ min (1 / (4 * 2)) (1 / (4 * 1)) ∧
      witnessMuX Sx Sy ≤ witnessMuY Sx Sy / (32 * conditionNumber 2 1 ^ 2) ∧
      768 * qPiFactor witnessW witnessM Sx Sy * invLamMinBSq witnessW witnessM *
        lamMaxA witnessW witnessM ^ 2 * 2 ^ 2 * witnessMuY Sx Sy ^ 2 ≤
          (1 - max ‖Sx.T‖ ‖Sy.T‖) ^ 2 ∧
      (96 * 2 ^ 2 * witnessMuY Sx Sy ^ 2 ≤ (1 : ℝ) * (2 : ℝ) * barBeta 0 (1 / 2) ∧
        (1 : ℝ) * (2 : ℝ) * barBeta 0 (1 / 2) ≤ 1 ∧ witnessMuY Sx Sy ≤ 1) ∧
      0 < ∫ ω, sampleInitDisagreement witnessM
        (damaRunMx witnessM witnessGradXQ witnessGradYQ
          (witnessMuX Sx Sy) (witnessMuY Sx Sy) (1 / 2) (witnessInp 1) 0 ω)
        (damaRunMy witnessM witnessGradXQ witnessGradYQ
          (witnessMuX Sx Sy) (witnessMuY Sx Sy) (1 / 2) (witnessInp 1) 0 ω) ∂(Measure.dirac ()) ∧
      0 < (1 / (3 : ℝ)) * ∑ i ∈ Finset.range 3,
        ((∫ ω, ‖witnessGx (centroid (damaRunState witnessM witnessGradXQ witnessGradYQ
          (witnessMuX Sx Sy) (witnessMuY Sx Sy) (1 / 2) (witnessInp 1) i ω).x)
          (centroid (damaRunState witnessM witnessGradXQ witnessGradYQ
            (witnessMuX Sx Sy) (witnessMuY Sx Sy) (1 / 2) (witnessInp 1) i ω).y)‖ ^ 2
            ∂(Measure.dirac ())) +
          (∫ ω, ‖witnessGy (centroid (damaRunState witnessM witnessGradXQ witnessGradYQ
            (witnessMuX Sx Sy) (witnessMuY Sx Sy) (1 / 2) (witnessInp 1) i ω).x)
            (centroid (damaRunState witnessM witnessGradXQ witnessGradYQ
              (witnessMuX Sx Sy) (witnessMuY Sx Sy) (1 / 2) (witnessInp 1) i ω).y)‖ ^ 2
              ∂(Measure.dirac ()))) := by
  obtain ⟨Sx, Sy, hρ⟩ := exists_witness_transitionSimilarity
  have hM : CombinationMatrixAssumption witnessW witnessM :=
    combinationMatrixAssumption_ed_twoAgentMixMat (by norm_num) (by norm_num) 1 1
  obtain ⟨hCost, hExists, hgx, hgy, _⟩ := witness_costFunctionAssumption
  obtain ⟨hμy_pos, _, hμy_le, hμy_one, hμx_pos, hμx_le, hCoup, hBatch⟩ :=
    witness_stepSize_props 1 Sx Sy hρ
  obtain ⟨_, _, hζ₀, hLHS⟩ := witness_trajectory_metrics 1 (witnessMuX Sx Sy) (witnessMuY Sx Sy)
  have hbar : barBeta (0 : ℝ) (1 / 2) = 1 / 2 := by rw [barBeta_def]; norm_num
  have hreg : (1 : ℝ) * (2 : ℝ) * barBeta 0 (1 / 2) ≤ 1 := by rw [hbar]; norm_num
  have hLHS_pos : 0 < witnessMuX Sx Sy ^ 4 / 12 := by positivity
  exact ⟨Sx, Sy, hM, hρ, witness_localOracleAssumption,
    witness_sampling 1 (witnessMuX Sx Sy) (witnessMuY Sx Sy),
    ⟨⟨by norm_num, by norm_num⟩, by rw [hbar]; norm_num⟩,
    hgx, hgy, hCost, ⟨by norm_num, hExists⟩,
    hμx_pos, hμy_pos, hμy_le, hμx_le, hCoup, ⟨by simpa using hBatch, hreg, hμy_one⟩,
    by rw [hζ₀]; norm_num, hLHS_pos.trans_le hLHS⟩

end

end Papers.arxiv_2512_13920
