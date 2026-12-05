module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Barsha Shaw and Md Abu Talhamainuddin Ansary,
"An Adaptive Order Caputo Fractional Gradient Descent Method for Multi-objective Optimization
Problems", arXiv:2507.07674 (v1), https://arxiv.org/abs/2507.07674. Original paper copyright (c)
2025 Barsha Shaw and Md Abu Talhamainuddin Ansary, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
public import Papers.arxiv_2507_07674.MultiStageConvergence
public import TauCeti.Geometry.Neuromanifold.Activation

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Section 5 Numerical Formulations and Benchmarks (`arxiv-2507.07674`)

This module formalizes the mathematical models and deterministic benchmarks from Section 5 of
Barsha Shaw and Md Abu Talhamainuddin Ansary, *An Adaptive Order Caputo Fractional Gradient Descent
Method for Multi-objective Optimization Problems* (`arXiv:2507.07674v1`):

- **Section 5, Example 4 (`\label{eq:quadratic_mop}`, Table 1, lines 488–531)**:
  `quadraticMopTwo`, concrete two-objective quadratic least-squares MOP instantiation of
  `tikhonovSol`, `thm5_tendsto_tikhonovSol`, and `thm6_tendsto_stages_zero`
  (`exampleFour_benchmark`), plus condition-number reduction under Tikhonov regularization
  (`tikhonov_cond_reduction_benchmark`).
- **Section 5, Example 5 (Neural-network operators and losses, lines 587–612)**:
  `TauCeti.Neuromanifold.reluActivation` (nonnegativity and non-differentiability at `0`,
  `relu_not_differentiableAt_zero`), `Finset.softmax`, `categoricalCrossEntropy` (exact
  `Finset.logSumExp` identity, Gibbs nonnegativity, and global convexity), and a concrete
  two-objective neural-network accuracy vs parameter-norm trade-off benchmark (`nnMultiObjLoss`,
  `exampleFive_nn_pareto_benchmark`).

## Main declarations

- `Papers.arxiv_2507_07674.quadraticMopTwo`,
  `Papers.arxiv_2507_07674.quadraticMopTwo_def`,
  `Papers.arxiv_2507_07674.exampleFour_benchmark`,
  `Papers.arxiv_2507_07674.tikhonov_cond_reduction_benchmark`.
- `Papers.arxiv_2507_07674.relu_not_differentiableAt_zero`,
  `Papers.arxiv_2507_07674.categoricalCrossEntropy`,
  `Papers.arxiv_2507_07674.categoricalCrossEntropy_def`,
  `Papers.arxiv_2507_07674.categoricalCrossEntropy_eq_logSumExp_sub`,
  `Papers.arxiv_2507_07674.categoricalCrossEntropy_nonneg`,
  `Papers.arxiv_2507_07674.convexOn_categoricalCrossEntropy`,
  `Papers.arxiv_2507_07674.nnMultiObjLoss`,
  `Papers.arxiv_2507_07674.nnMultiObjLoss_def`,
  `Papers.arxiv_2507_07674.exampleFive_nn_pareto_benchmark`.

## Source correspondence

Anchored to `AOCFGD.tex` (`arXiv:2507.07674v1`):

- Section 5, Example 4 (`\label{eq:quadratic_mop}`, `\label{tab:gd_vs_moaocfgd}`, lines 488–531):
  `quadraticMopTwo`, `exampleFour_benchmark`, `tikhonov_cond_reduction_benchmark`.
- Section 5, Example 5 (lines 587–612): `relu_not_differentiableAt_zero`, `Finset.softmax`,
  `categoricalCrossEntropy`, `categoricalCrossEntropy_eq_logSumExp_sub`,
  `categoricalCrossEntropy_nonneg`, `convexOn_categoricalCrossEntropy`, `nnMultiObjLoss`,
  `exampleFive_nn_pareto_benchmark`.

-/

@[expose] public section

namespace Papers.arxiv_2507_07674

open Multiobjective Filter Matrix Topology
open scoped Matrix RealInnerProductSpace

section Helpers

private lemma inner_fin2 (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp only [star_trivial, mul_comm]

private lemma diag_two_eigenvalues {a b : ℝ} (hab : a ≤ b) :
    let D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![a, b]
    ∃ hD : D.IsHermitian, hD.minEigenvalue = a ∧ hD.maxEigenvalue = b := by
  intro D
  have hD : D.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr (Matrix.diagonal_transpose _)
  have htr : D.trace = a + b := by simp [D, Matrix.trace_diagonal, Fin.sum_univ_two]
  have hdet : D.det = a * b := by simp [D, Matrix.det_diagonal, Fin.prod_univ_two]
  have hdisc : (a + b) ^ 2 - 4 * (a * b) = (b - a) ^ 2 := by ring
  have hsqrt : Real.sqrt ((b - a) ^ 2) = b - a := Real.sqrt_sq (sub_nonneg.mpr hab)
  refine ⟨hD, ?_, ?_⟩
  · rw [Matrix.minEigenvalue_fin_two_of_isSymm (Matrix.isHermitian_iff_isSymm.mp hD),
      htr, hdet, hdisc, hsqrt]
    ring
  · rw [Matrix.maxEigenvalue_fin_two_of_isSymm (Matrix.isHermitian_iff_isSymm.mp hD),
      htr, hdet, hdisc, hsqrt]
    ring

end Helpers

/-! ### Section 5, Example 4: Quadratic MOP and Conditioning (`AOCFGD.tex` lines 488–531) -/

section ExampleFour

/-- Two-objective quadratic least-squares problem:
`f_j(x) = (1 / 2) xᵀ (W_j W_jᵀ) x - (W_j W_jᵀ y_j)ᵀ x`. -/
noncomputable def quadraticMopTwo {n k : ℕ} (W₁ W₂ : Matrix (Fin n) (Fin k) ℝ)
    (y₁ y₂ : EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n)) (j : Fin 2) : ℝ :=
  quadMopObj (fun l ↦ Fin.cases (W₁ * W₁ᵀ) (fun _ ↦ W₂ * W₂ᵀ) l)
    (fun l ↦ Fin.cases (-((W₁ * W₁ᵀ).toEuclideanLin y₁))
      (fun _ ↦ -((W₂ * W₂ᵀ).toEuclideanLin y₂)) l)
    (fun _ ↦ 0) x j

/-- Definitional equality for `quadraticMopTwo`. -/
theorem quadraticMopTwo_def {n k : ℕ} (W₁ W₂ : Matrix (Fin n) (Fin k) ℝ)
    (y₁ y₂ : EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n)) (j : Fin 2) :
    quadraticMopTwo W₁ W₂ y₁ y₂ x j =
      quadMopObj (fun l ↦ Fin.cases (W₁ * W₁ᵀ) (fun _ ↦ W₂ * W₂ᵀ) l)
        (fun l ↦ Fin.cases (-((W₁ * W₁ᵀ).toEuclideanLin y₁))
          (fun _ ↦ -((W₂ * W₂ᵀ).toEuclideanLin y₂)) l)
        (fun _ ↦ 0) x j := rfl

/-- Concrete two-objective anisotropic least-squares MOP on `ℝ²` (`W₁ = diag(1, 3)`,
`W₂ = diag(3, 1)`, `y₁ = (1, 0)`, `y₂ = (0, 1)`) with `lam = (1 / 2, 1 / 2)`, `c = 0`,
establishing:
1. Positive definiteness of `weightedGramMatrix A lam = 5 • 1` and `weightedTikhonovMatrix A lam 1`;
2. Exact unregularized Tikhonov limit `x* = (1 / 10, 1 / 10)` and Pareto criticality for
   `quadraticMopTwo`;
3. Convergence of `fixedWeightStep` (for `γ = 1`) and `multiStageSeq` (for `γ s = 1 / (s + 1)`).
-/
theorem exampleFour_benchmark :
    let W₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 3]
    let W₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![3, 1]
    let A : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
      fun l ↦ Fin.cases (W₁ * W₁ᵀ) (fun _ ↦ W₂ * W₂ᵀ) l
    let b : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
      fun l ↦ Fin.cases (-((W₁ * W₁ᵀ).toEuclideanLin (WithLp.toLp 2 ![1, 0])))
        (fun _ ↦ -((W₂ * W₂ᵀ).toEuclideanLin (WithLp.toLp 2 ![0, 1]))) l
    let lam : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let xStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 10, 1 / 10]
    let γ : ℕ → ℝ := fun s ↦ 1 / ((s : ℝ) + 1)
    let η : ℕ → ℝ := fun _ ↦ 1
    ∃ (hT1 : (weightedTikhonovMatrix A lam 1).PosDef),
      (weightedGramMatrix A lam).PosDef ∧
      tikhonovSol A b lam 0 0 = xStar ∧
      IsParetoCritical (quadraticMopTwo W₁ W₂ (WithLp.toLp 2 ![1, 0]) (WithLp.toLp 2 ![0, 1]))
        xStar ∧
      Tendsto (fun k ↦ (fixedWeightStep A b lam 1 0 1 hT1.isHermitian.maxEigenvalue)^[k] 0)
        atTop (𝓝 (tikhonovSol A b lam 1 0)) ∧
      Tendsto (fun s ↦ multiStageSeq A b lam γ η (fun _ ↦ 1) 0 0 (s + 1))
        atTop (𝓝 xStar) := by
  intro W₁ W₂ A b lam xStar γ η
  have hA0 : A 0 = Matrix.diagonal ![1, 9] := by
    simp only [A, Fin.cases_zero, W₁, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
    ext i j; fin_cases i <;> fin_cases j <;> simp; norm_num
  have hA1 : A 1 = Matrix.diagonal ![9, 1] := by
    dsimp only [A]
    rw [show (1 : Fin 2) = Fin.succ 0 from rfl, Fin.cases_succ]
    simp only [W₂, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
    ext i j; fin_cases i <;> fin_cases j <;> simp; norm_num
  have hb0 : b 0 = WithLp.toLp 2 ![-1, 0] := by
    dsimp only [b]
    rw [Fin.cases_zero]
    ext i; fin_cases i
    · simp [W₁, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_diagonal]
    · simp [W₁, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_diagonal]
  have hb1 : b 1 = WithLp.toLp 2 ![0, -1] := by
    dsimp only [b]
    rw [show (1 : Fin 2) = Fin.succ 0 from rfl, Fin.cases_succ]
    ext i; fin_cases i
    · simp [W₂, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_diagonal]
    · simp [W₂, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_diagonal]
  have hgram : weightedGramMatrix A lam = (5 : ℝ) • 1 := by
    rw [weightedGramMatrix_def, Fin.sum_univ_two]
    ext i j; fin_cases i <;> fin_cases j <;> simp [lam, hA0, hA1] <;> norm_num
  have hdiagM : weightedDiagMatrix A lam = (5 : ℝ) • 1 := by
    rw [weightedDiagMatrix_def, Fin.sum_univ_two]
    ext i j; fin_cases i <;> fin_cases j <;> simp [lam, hA0, hA1] <;> norm_num
  have hM : (weightedGramMatrix A lam).PosDef := by
    rw [hgram]
    exact Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 5)
  have hlam_nn : ∀ j, 0 ≤ lam j := fun j ↦ by fin_cases j <;> norm_num [lam]
  have hdiag_nn : ∀ j i, 0 ≤ A j i i := fun j i ↦ by
    fin_cases j <;> fin_cases i <;> simp [hA0, hA1]
  have hT_all : ∀ g ≥ 0, (weightedTikhonovMatrix A lam g).PosDef :=
    fun g hg ↦ posDef_weightedTikhonovMatrix hM hg hlam_nn hdiag_nn
  have hT1 := hT_all 1 zero_le_one
  have hsol0 : tikhonovSol A b lam 0 0 = xStar := by
    have hinv : (weightedTikhonovMatrix A lam 0)⁻¹ = (1 / 5 : ℝ) • 1 := by
      rw [weightedTikhonovMatrix_eq_add, hgram, zero_smul, add_zero]
      refine Matrix.inv_eq_right_inv ?_
      ext i j; fin_cases i <;> fin_cases j <;> simp
    rw [tikhonovSol_def, hinv]
    ext i; fin_cases i
    · simp only [Fin.sum_univ_two, Matrix.toEuclideanLin, Matrix.toLpLin_apply, map_zero,
        add_zero, zero_sub, Matrix.smul_mulVec, Matrix.one_mulVec]
      simp [hb0, hb1, lam, xStar]
      norm_num
    · simp only [Fin.sum_univ_two, Matrix.toEuclideanLin, Matrix.toLpLin_apply, map_zero,
        add_zero, zero_sub, Matrix.smul_mulVec, Matrix.one_mulVec]
      simp [hb0, hb1, lam, xStar]
      norm_num
  have hSymm : ∀ j, (A j).IsSymm := fun j ↦ by
    rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl
    · rw [hA0]; exact Matrix.diagonal_transpose _
    · rw [hA1]; exact Matrix.diagonal_transpose _
  have hcrit : IsParetoCritical
      (quadraticMopTwo W₁ W₂ (WithLp.toLp 2 ![1, 0]) (WithLp.toLp 2 ![0, 1])) xStar := by
    refine isParetoCritical_iff.mpr ⟨lam, hlam_nn, by rw [Fin.sum_univ_two]; norm_num [lam], ?_⟩
    have hgrad : ∀ j, fderiv ℝ
        (fun y ↦ quadraticMopTwo W₁ W₂ (WithLp.toLp 2 ![1, 0]) (WithLp.toLp 2 ![0, 1]) y j)
        xStar = innerSL ℝ ((A j).toEuclideanLin xStar + b j) := fun j ↦
      (hasFDerivAt_quadMopObj hSymm b (fun _ ↦ 0) xStar j).fderiv
    ext v
    simp only [Fin.sum_univ_two, add_apply, smul_apply, zero_apply, hgrad, smul_eq_mul,
      innerSL_apply_apply]
    rw [← real_inner_smul_left, ← real_inner_smul_left, ← inner_add_left]
    have hzero : lam 0 • ((A 0).toEuclideanLin xStar + b 0) +
        lam 1 • ((A 1).toEuclideanLin xStar + b 1) = 0 := by
      ext i; fin_cases i
      · simp [lam, hA0, hA1, hb0, hb1, xStar, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
          Matrix.mulVec_diagonal]
        norm_num
      · simp [lam, hA0, hA1, hb0, hb1, xStar, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
          Matrix.mulVec_diagonal]
        norm_num
    rw [hzero, inner_zero_left]
  have hlim1 := thm5_tendsto_tikhonovSol b hT1 0 zero_lt_one one_lt_two 0
  have hγ_nn : ∀ s, 0 ≤ γ s := fun s ↦ by dsimp [γ]; positivity
  have hγ_lim : Tendsto γ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hcond_one : ∀ g ≥ 0, (hT_g : (weightedTikhonovMatrix A lam g).PosDef) →
      matrixCond (weightedTikhonovMatrix A lam g) hT_g = 1 := by
    intro g hg hT_g
    have hmat : weightedTikhonovMatrix A lam g = (5 * (1 + g)) • 1 := by
      rw [weightedTikhonovMatrix_eq_add, hgram, hdiagM]
      ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
    have hH : ((5 * (1 + g)) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).IsHermitian :=
      Matrix.isHermitian_one.smul (isSelfAdjoint_iff.mpr rfl)
    have hmin_eq : hT_g.isHermitian.minEigenvalue = 5 * (1 + g) := by
      rw [hT_g.isHermitian.minEigenvalue_congr hmat hH]
      have hsub : ((5 * (1 + g)) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) =
          Matrix.diagonal ![5 * (1 + g), 5 * (1 + g)] := by
        ext i j; fin_cases i <;> fin_cases j <;> simp
      obtain ⟨hD, hDmin, _⟩ := diag_two_eigenvalues (le_rfl : 5 * (1 + g) ≤ 5 * (1 + g))
      rw [hH.minEigenvalue_congr hsub hD, hDmin]
    have hmax_eq : hT_g.isHermitian.maxEigenvalue = 5 * (1 + g) := by
      have hcongr : ∀ {X Y : Matrix (Fin 2) (Fin 2) ℝ} (hXY : X = Y)
          (hX : X.IsHermitian) (hY : Y.IsHermitian), hX.maxEigenvalue = hY.maxEigenvalue := by
        intro X Y hXY hX hY; subst hXY; rfl
      rw [hcongr hmat hT_g.isHermitian hH]
      have hsub : ((5 * (1 + g)) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) =
          Matrix.diagonal ![5 * (1 + g), 5 * (1 + g)] := by
        ext i j; fin_cases i <;> fin_cases j <;> simp
      obtain ⟨hD, _, hDmax⟩ := diag_two_eigenvalues (le_rfl : 5 * (1 + g) ≤ 5 * (1 + g))
      rw [hcongr hsub hH hD, hDmax]
    rw [matrixCond_def, hmax_eq, hmin_eq, div_self (by positivity)]
  have hRate : ∀ l m, stageRate (weightedTikhonovMatrix A lam (γ l))
      (posDef_weightedTikhonovMatrix hM (hγ_nn l) hlam_nn hdiag_nn) (η l) m ≤ (0 : ℝ) ^ m := by
    intro l m
    rw [stageRate_def, hcond_one (γ l) (hγ_nn l) _]
    dsimp [η]
    norm_num
  have hlim2 := thm6_tendsto_stages_zero b hM hlam_nn hdiag_nn hγ_nn hγ_lim
    (fun _ ↦ zero_lt_one) (fun _ ↦ one_lt_two) 0 0 zero_le_rho_zero
    (by norm_num : (0 : ℝ) < 1) hRate (le_rfl : 1 ≤ 1)
  rw [hsol0] at hlim2
  exact ⟨hT1, hM, hsol0, hcrit, hlim1, hlim2⟩
where
  zero_le_rho_zero : (0 : ℝ) ≤ 0 := le_rfl

/-- Isotropic Tikhonov conditioning improvement: adding `γ • 1` (`0 < γ`) to
`M = diag(1, 10)` (`κ(M) = 10`) strictly reduces the condition number to `(10 + γ) / (1 + γ) < 10`.
-/
theorem tikhonov_cond_reduction_benchmark {γ : ℝ} (hγ : 0 < γ) :
    let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 10]
    let Mreg : Matrix (Fin 2) (Fin 2) ℝ := M + γ • 1
    ∃ (hM : M.PosDef) (hMreg : Mreg.PosDef),
      matrixCond M hM = 10 ∧
      matrixCond Mreg hMreg = (10 + γ) / (1 + γ) ∧
      matrixCond Mreg hMreg < matrixCond M hM := by
  intro M Mreg
  have hM : M.PosDef := by
    rw [Matrix.posDef_diagonal_iff]
    intro i; fin_cases i <;> norm_num
  have hMreg_eq : Mreg = Matrix.diagonal ![1 + γ, 10 + γ] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Mreg, M]
  have hMreg : Mreg.PosDef := by
    rw [hMreg_eq, Matrix.posDef_diagonal_iff]
    intro i; fin_cases i <;> dsimp <;> linarith
  obtain ⟨hD0, hmin0, hmax0⟩ := diag_two_eigenvalues (by norm_num : (1 : ℝ) ≤ 10)
  obtain ⟨hD1, hmin1, hmax1⟩ := diag_two_eigenvalues (by linarith : 1 + γ ≤ 10 + γ)
  have hcongr_min : ∀ {X Y : Matrix (Fin 2) (Fin 2) ℝ} (hXY : X = Y)
      (hX : X.IsHermitian) (hY : Y.IsHermitian), hX.minEigenvalue = hY.minEigenvalue :=
    fun hXY hX hY ↦ Matrix.IsHermitian.minEigenvalue_congr hXY hX hY
  have hcongr_max : ∀ {X Y : Matrix (Fin 2) (Fin 2) ℝ} (hXY : X = Y)
      (hX : X.IsHermitian) (hY : Y.IsHermitian), hX.maxEigenvalue = hY.maxEigenvalue := by
    intro X Y hXY hX hY; subst hXY; rfl
  have hcond0 : matrixCond M hM = 10 := by
    rw [matrixCond_def, hcongr_max rfl hM.isHermitian hD0,
      hcongr_min rfl hM.isHermitian hD0, hmax0, hmin0, div_one]
  have hcond1 : matrixCond Mreg hMreg = (10 + γ) / (1 + γ) := by
    rw [matrixCond_def, hcongr_max hMreg_eq hMreg.isHermitian hD1,
      hcongr_min hMreg_eq hMreg.isHermitian hD1, hmax1, hmin1]
  have hlt : (10 + γ) / (1 + γ) < 10 := by
    rw [div_lt_iff₀ (by linarith)]
    linarith
  exact ⟨hM, hMreg, hcond0, hcond1, by rw [hcond0, hcond1]; exact hlt⟩

end ExampleFour

/-! ### Section 5, Example 5: Neural-Network Operators and Losses (`AOCFGD.tex` lines 587–612) -/

section ExampleFive

/-- Nonsmoothness of the scalar ReLU activation `t ↦ reluActivation () (fun _ ↦ t) ()`
at `t = 0`: its left derivative is `0` while its right derivative is `1`, so it is not
differentiable at `0`. -/
theorem relu_not_differentiableAt_zero :
    ¬ DifferentiableAt ℝ
      (fun t : ℝ ↦ TauCeti.Neuromanifold.reluActivation () (fun _ : Unit ↦ t) ())
      0 := by
  intro hdiff
  have hfun : (fun t : ℝ ↦ TauCeti.Neuromanifold.reluActivation ()
      (fun _ : Unit ↦ t) ()) = fun t : ℝ ↦ max 0 t := by
    funext t
    simp [TauCeti.Neuromanifold.reluActivation_apply]
  rw [hfun] at hdiff
  have hleft_eq : (fun t : ℝ ↦ max (0 : ℝ) t) =ᶠ[𝓝[≤] 0] (fun _ : ℝ ↦ (0 : ℝ)) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact max_eq_left ht
  have hright_eq : (fun t : ℝ ↦ max (0 : ℝ) t) =ᶠ[𝓝[≥] 0] id := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact max_eq_right ht
  have h0_left : derivWithin (fun t : ℝ ↦ max (0 : ℝ) t) (Set.Iic 0) 0 =
      deriv (fun t : ℝ ↦ max (0 : ℝ) t) 0 :=
    (hdiff.hasDerivAt.hasDerivWithinAt.mono (Set.subset_univ _)).derivWithin
      (uniqueDiffWithinAt_Iic 0)
  have h0_right : derivWithin (fun t : ℝ ↦ max (0 : ℝ) t) (Set.Iic 0) 0 = 0 := by
    rw [hleft_eq.derivWithin_eq (by simp)]
    exact (hasDerivWithinAt_const 0 _ 0).derivWithin (uniqueDiffWithinAt_Iic 0)
  have h1_left : derivWithin (fun t : ℝ ↦ max (0 : ℝ) t) (Set.Ici 0) 0 =
      deriv (fun t : ℝ ↦ max (0 : ℝ) t) 0 :=
    (hdiff.hasDerivAt.hasDerivWithinAt.mono (Set.subset_univ _)).derivWithin
      (uniqueDiffWithinAt_Ici 0)
  have h1_right : derivWithin (fun t : ℝ ↦ max (0 : ℝ) t) (Set.Ici 0) 0 = 1 := by
    rw [hright_eq.derivWithin_eq (by simp)]
    exact (hasDerivWithinAt_id 0 _).derivWithin (uniqueDiffWithinAt_Ici 0)
  linarith

/-- Categorical cross-entropy loss paired with `Finset.softmax`:
`-∑ i, target i * Real.log (Finset.softmax Finset.univ logits i)`. -/
noncomputable def categoricalCrossEntropy {K : Type*} [Fintype K]
    (target logits : K → ℝ) : ℝ :=
  -∑ i : K, target i * Real.log (Finset.softmax Finset.univ logits i)

/-- Definitional equality for `categoricalCrossEntropy`. -/
theorem categoricalCrossEntropy_def {K : Type*} [Fintype K] (target logits : K → ℝ) :
    categoricalCrossEntropy target logits =
      -∑ i : K, target i * Real.log (Finset.softmax Finset.univ logits i) := rfl

/-- Exact `Finset.logSumExp` decomposition of `categoricalCrossEntropy` for simplex targets:
`categoricalCrossEntropy target logits = logSumExp univ logits - ∑ i, target i * logits i`. -/
theorem categoricalCrossEntropy_eq_logSumExp_sub {K : Type*} [Fintype K] [Nonempty K]
    {target : K → ℝ} (hsum : ∑ i : K, target i = 1) (logits : K → ℝ) :
    categoricalCrossEntropy target logits =
      Finset.logSumExp Finset.univ logits - ∑ i : K, target i * logits i := by
  rw [categoricalCrossEntropy_def]
  have hne : (Finset.univ : Finset K).Nonempty := Finset.univ_nonempty
  have hterm : ∀ i : K, target i * Real.log (Finset.softmax Finset.univ logits i) =
      target i * logits i - target i * Finset.logSumExp Finset.univ logits := fun i ↦ by
    rw [Finset.log_softmax hne logits i]
    ring
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, one_mul]
  ring

/-- Nonnegativity of `categoricalCrossEntropy` for any probability distribution `target`
(`0 ≤ target i`, `∑ i, target i = 1`). -/
theorem categoricalCrossEntropy_nonneg {K : Type*} [Fintype K]
    {target : K → ℝ} (hnn : ∀ i : K, 0 ≤ target i) (hsum : ∑ i : K, target i = 1)
    (logits : K → ℝ) :
    0 ≤ categoricalCrossEntropy target logits := by
  by_cases hne : Nonempty K
  · rw [categoricalCrossEntropy_eq_logSumExp_sub hsum]
    have hle : ∑ i : K, target i * logits i ≤
        ∑ i : K, target i * Finset.logSumExp Finset.univ logits :=
      Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_left (Finset.le_logSumExp logits (Finset.mem_univ i)) (hnn i)
    rw [← Finset.sum_mul, hsum, one_mul] at hle
    linarith
  · rw [not_nonempty_iff] at hne
    simp [categoricalCrossEntropy_def]

/-- Global convexity of `categoricalCrossEntropy target` on `Set.univ`
whenever `∑ i, target i = 1`. -/
theorem convexOn_categoricalCrossEntropy {K : Type*} [Fintype K] [Nonempty K]
    {target : K → ℝ} (hsum : ∑ i : K, target i = 1) :
    ConvexOn ℝ Set.univ (categoricalCrossEntropy target) := by
  have heq : categoricalCrossEntropy target =
      fun z ↦ Finset.logSumExp Finset.univ z - ∑ i : K, target i * z i :=
    funext (categoricalCrossEntropy_eq_logSumExp_sub hsum)
  rw [heq]
  have hlse :=
    Finset.convexOn_univ_logSumExp (Finset.univ_nonempty : (Finset.univ : Finset K).Nonempty)
  refine ⟨convex_univ, fun z₁ _ z₂ _ a b ha hb hab ↦ ?_⟩
  have hconv := hlse.2 (Set.mem_univ z₁) (Set.mem_univ z₂) ha hb hab
  have hlin : ∑ i : K, target i * (a • z₁ + b • z₂) i =
      a * (∑ i : K, target i * z₁ i) + b * (∑ i : K, target i * z₂ i) := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib,
      Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ by ring
  change Finset.logSumExp Finset.univ (a • z₁ + b • z₂) - ∑ i : K, target i * (a • z₁ + b • z₂) i ≤
      a * (Finset.logSumExp Finset.univ z₁ - ∑ i : K, target i * z₁ i) +
      b * (Finset.logSumExp Finset.univ z₂ - ∑ i : K, target i * z₂ i)
  rw [hlin]
  simp only [smul_eq_mul] at hconv
  linarith

/-- Two-objective neural-network loss trading off categorical cross-entropy (through ReLU features
and softmax output) against `(1 / 2) * ‖w‖ ^ 2`. -/
noncomputable def nnMultiObjLoss {d K : ℕ} (target : Fin K → ℝ)
    (W : Matrix (Fin K) (Fin d) ℝ) (feat : EuclideanSpace ℝ (Fin d))
    (w : EuclideanSpace ℝ (Fin d)) (j : Fin 2) : ℝ :=
  Fin.cases
    (categoricalCrossEntropy target
      (fun c ↦ ∑ i, W c i * (TauCeti.Neuromanifold.reluActivation () feat i * w i)))
    (fun _ ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2) j

/-- Definitional equality for `nnMultiObjLoss`. -/
theorem nnMultiObjLoss_def {d K : ℕ} (target : Fin K → ℝ)
    (W : Matrix (Fin K) (Fin d) ℝ) (feat : EuclideanSpace ℝ (Fin d))
    (w : EuclideanSpace ℝ (Fin d)) (j : Fin 2) :
    nnMultiObjLoss target W feat w j =
      Fin.cases
        (categoricalCrossEntropy target
          (fun c ↦ ∑ i, W c i * (TauCeti.Neuromanifold.reluActivation () feat i * w i)))
        (fun _ ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2) j := rfl

/-- Concrete non-degenerate Pareto trade-off benchmark for `nnMultiObjLoss`: on `2` classes and
`2` ReLU-activated features (`feat = (1, 1)`, `target = (1, 0)`), the zero weight `w = 0` achieves
minimal parameter cost `0` and cross-entropy `log 2`, whereas `w = (1, 0)` strictly decreases
cross-entropy to `log (1 + exp (-1)) < log 2` at higher complexity cost `1 / 2`, making `0` and
`(1, 0)` mutually Pareto non-comparable. -/
theorem exampleFive_nn_pareto_benchmark :
    let target : Fin 2 → ℝ := ![1, 0]
    let W : Matrix (Fin 2) (Fin 2) ℝ := 1
    let feat : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    let w₀ : EuclideanSpace ℝ (Fin 2) := 0
    let w₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    nnMultiObjLoss target W feat w₀ 0 = Real.log 2 ∧
      nnMultiObjLoss target W feat w₀ 1 = 0 ∧
      nnMultiObjLoss target W feat w₁ 0 < nnMultiObjLoss target W feat w₀ 0 ∧
      nnMultiObjLoss target W feat w₀ 1 < nnMultiObjLoss target W feat w₁ 1 := by
  intro target W feat w₀ w₁
  have hsum : ∑ i : Fin 2, target i = 1 := by simp [target, Fin.sum_univ_two]
  have hval0 : nnMultiObjLoss target W feat w₀ 0 = Real.log 2 := by
    rw [nnMultiObjLoss_def, Fin.cases_zero, categoricalCrossEntropy_eq_logSumExp_sub hsum]
    have hlog : Finset.logSumExp Finset.univ
        (fun c : Fin 2 ↦ ∑ i, W c i *
          (TauCeti.Neuromanifold.reluActivation () feat i * w₀ i)) = Real.log 2 := by
      simp [Finset.logSumExp_def, w₀]
    have hlin : (∑ c : Fin 2, target c * ∑ i, W c i *
        (TauCeti.Neuromanifold.reluActivation () feat i * w₀ i)) = 0 := by
      simp [w₀]
    rw [hlog, hlin, sub_zero]
  have hc01 : nnMultiObjLoss target W feat w₀ 1 = 0 := by
    rw [nnMultiObjLoss_def, show (1 : Fin 2) = Fin.succ 0 from rfl, Fin.cases_succ]
    simp [w₀]
  have hc11 : nnMultiObjLoss target W feat w₁ 1 = 1 / 2 := by
    rw [nnMultiObjLoss_def, show (1 : Fin 2) = Fin.succ 0 from rfl, Fin.cases_succ]
    have hsq : ‖w₁‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, inner_fin2]
      simp [w₁]
    rw [hsq, mul_one]
  have hval1 : nnMultiObjLoss target W feat w₁ 0 < Real.log 2 := by
    rw [nnMultiObjLoss_def, Fin.cases_zero, categoricalCrossEntropy_eq_logSumExp_sub hsum]
    have hlogits : ∀ c : Fin 2, (∑ i, W c i *
        (TauCeti.Neuromanifold.reluActivation () feat i * w₁ i)) =
        (![1, 0] : Fin 2 → ℝ) c := by
      intro c; fin_cases c <;>
        simp [W, feat, w₁, Fin.sum_univ_two, TauCeti.Neuromanifold.reluActivation_apply]
    simp_rw [hlogits]
    have hlin : (∑ i : Fin 2, target i * (![1, 0] : Fin 2 → ℝ) i) = 1 := by
      simp [target, Fin.sum_univ_two]
    rw [hlin, Finset.logSumExp_def, Fin.sum_univ_two]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Real.exp_zero]
    have hexp1 : (1 : ℝ) < Real.exp 1 := by
      linarith [Real.add_one_lt_exp (one_ne_zero)]
    calc Real.log (Real.exp 1 + 1) - 1
        < Real.log (2 * Real.exp 1) - 1 := by
          gcongr
          linarith
      _ = Real.log 2 := by
          rw [Real.log_mul (by norm_num) (Real.exp_pos 1).ne', Real.log_exp]
          ring
  refine ⟨hval0, hc01, hval1.trans_eq hval0.symm, by linarith⟩

end ExampleFive

end Papers.arxiv_2507_07674
