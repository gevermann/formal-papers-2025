module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dhiraj Patel, Anton Savostianov, Michael T.
   Schaub, "Convergence of gradient based training for linear Graph Neural Networks",
   arXiv:2501.14440 (v1), https://arxiv.org/abs/2501.14440. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_14440.MatrixPreliminaries

import PaperLib.Analysis.ODE.AutonomousFlow
import PaperLib.Optimization.FirstOrder.LocalPLBall
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Gradient Flow Convergence for Linear Graph Neural Networks

Formalization of Section 3 of Patel–Savostianov–Schaub
(`arXiv:2501.14440v1`):

1. **Chatterjee's local Polyak–Łojasiewicz convergence (`chatterjee_localPL_gradientFlow`)**:
   Theorem 3.2, proving global existence, unconditional uniqueness on
   `[0, ∞)`, closed-ball trapping, exponential objective decay, and exponential trajectory
   convergence to a global zero of `F`.
2. **Matrix & gradient-flow bridges**: transpose invariance of `IsFullRank` and
   `minSingularValue`, positivity criterion `smallestPosSingularValue_pos_iff`, ODE equivalence
   `isGradientFlow_iff_hasDerivAt_weightsVecEquiv`, suffix-product singular value lower bound
   `minSingularValue_suffixWeightProduct_sq_ge` (Eq. 3.6), and local PŁ bound
   `localPL_relativeLoss_on_closedBall` (Eq. 3.7).
3. **Linear GNN gradient flow convergence (`gradientFlow_convergence`)**: Theorem 3.1,
establishing global existence, uniqueness on `[0, ∞)`, ball
   confinement, exponential convergence of `relativeLoss` at rate
   `(initBeta W₀ / m) * smallestPosSingularValue ((X * S ^ H).submatrix id ι) ^ 2`, and
   exponential trajectory convergence to a global minimizer `WStar`.
4. **Diagonal initialization (`diagonalInitWeights`, `diagonal_init_convergence`)**: Remark 3.3,
computing `initBeta`, `initRadius`, and sufficient scale on
   `a ^ 2` guaranteeing convergence.
5. **Rank-deficient graph-shift witness (`gradientFlow_rankDeficient_shift_witness`)**: Remark 3.4
   and an explicit non-trivial 3-node path graph witness with rank-deficient feature-shift matrix
   `R = (X * S ^ 2).submatrix id ι` (`rank = 1 < 2`), positive optimal training loss, and
   exponentially converging gradient flow.

## Main declarations

- `Papers.arxiv_2501_14440.chatterjee_localPL_gradientFlow`
- `Papers.arxiv_2501_14440.chatterjee_localPL_gradientFlow_on_weights`
- `Papers.arxiv_2501_14440.isFullRank_transpose`
- `Papers.arxiv_2501_14440.minSingularValue_transpose`
- `Papers.arxiv_2501_14440.smallestPosSingularValue_pos_iff`
- `Papers.arxiv_2501_14440.isGradientFlow_iff_hasDerivAt_weightsVecEquiv`
- `Papers.arxiv_2501_14440.minSingularValue_suffixWeightProduct_sq_ge`
- `Papers.arxiv_2501_14440.localPL_relativeLoss_on_closedBall`
- `Papers.arxiv_2501_14440.gradientFlow_convergence`
- `Papers.arxiv_2501_14440.rectDiagMatrix`
- `Papers.arxiv_2501_14440.diagonalInitWeights`
- `Papers.arxiv_2501_14440.diagonal_init_convergence`
- `Papers.arxiv_2501_14440.gradientFlow_rankDeficient_shift_witness`

## Source correspondence

Corresponds to `A07_paper1.tex` (`arXiv:2501.14440v1`), Section 3:
- Theorem 3.2 (`\label{thm:sourav}`, lines 383–392): `chatterjee_localPL_gradientFlow`,
  `chatterjee_localPL_gradientFlow_on_weights` (strictly generalizes `p ≥ 1` to `p : ℕ` without
  redundant `0 < p`, since `4 * F x₀ < r ^ 2 * α` is vacuous when `p = 0`).
- Theorem 3.1 (`\label{thm:gradient_flow}`, lines 372–380, proof lines 396–507):
  `minSingularValue_suffixWeightProduct_sq_ge` (Eq. 3.6 `\label{eqn:sgmin_weights}`),
  `localPL_relativeLoss_on_closedBall` (Eq. 3.7 `\label{eqn:gnn_alpha_bnd}`), and
  `gradientFlow_convergence` (strictly generalizes to arbitrary `S : Matrix V V ℝ` and arbitrary
  `W₀ 0` satisfying the initial excess-loss bound `hsuff`).
- Remark 3.3 (`\label{rem:initialisation}`, lines 509–516): `rectDiagMatrix`,
  `diagonalInitWeights`, `diagonal_init_convergence`.
- Remark 3.4 (lines 527–529): `smallestPosSingularValue_pos_iff`,
  `gradientFlow_rankDeficient_shift_witness`.
-/

public section

namespace Papers.arxiv_2501_14440

open Filter Matrix Metric SimpleGraph
open scoped ContDiff Gradient InnerProductSpace Topology

/-! ### 1. Chatterjee's Local Polyak–Łojasiewicz Convergence (Theorem 3.2) -/

section ChatterjeeLocalPL

private theorem localPL_global_gradientFlow_sInf {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [ProperSpace E] {F : E → ℝ} {x₀ : E} {r : ℝ}
    (hr : 0 < r) (hF_smooth : ContDiff ℝ 2 F) (hF_nn : ∀ x : E, 0 ≤ F x)
    (hrad : 4 * F x₀ < r ^ 2 *
      sInf ((fun x ↦ ‖∇ F x‖ ^ 2 / F x) '' {x ∈ closedBall x₀ r | F x ≠ 0})) :
    let α : ℝ :=
      sInf ((fun x ↦ ‖∇ F x‖ ^ 2 / F x) '' {x ∈ closedBall x₀ r | F x ≠ 0})
    0 < α ∧
    ∃ φ : ℝ → E,
      φ 0 = x₀ ∧
      (∀ t ∈ Set.Ici (0 : ℝ),
        φ t ∈ closedBall x₀ r ∧
        HasDerivWithinAt φ (-∇ F (φ t)) (Set.Ici 0) t ∧
        HasDerivAt φ (-∇ F (φ t)) t ∧
        F (φ t) ≤ F x₀ * Real.exp (-α * t)) ∧
      (∃ xStar ∈ closedBall x₀ r,
        F xStar = 0 ∧ Tendsto φ atTop (𝓝 xStar) ∧
        ∀ t ≥ (0 : ℝ), ‖φ t - xStar‖ ≤ r * Real.exp (-α * t / 2)) ∧
      (∀ ψ : ℝ → E, ψ 0 = x₀ →
        (∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt ψ (-∇ F (ψ t)) (Set.Ici 0) t) →
        Set.EqOn ψ φ (Set.Ici 0)) := by
  intro α
  obtain ⟨hα, φ, hφ0, hφ_sol, hconv, _⟩ :=
    Optimization.localPolyakLojasiewicz_gradientFlow_sInf hr hF_smooth.contDiffOn
      (fun x _ ↦ hF_nn x) hrad
  have hv : ContDiffOn ℝ 1 (fun x ↦ -∇ F x) Set.univ :=
    (Optimization.contDiffOn_gradient isOpen_univ hF_smooth.contDiffOn (by decide)).neg
  refine ⟨hα, φ, hφ0, ?_, hconv, ?_⟩
  · intro t ht
    rcases hφ_sol t ht with ⟨hmem, hderiv, hdec⟩
    exact ⟨hmem, hderiv.hasDerivWithinAt, hderiv, hdec⟩
  · intro ψ hψ0 hψ_sol
    exact ODE.eqOn_Ici_of_contDiffOn_open isOpen_univ hv
      (fun t ht ↦ ⟨Set.mem_univ _, hψ_sol t ht⟩)
      (fun t ht ↦ ⟨Set.mem_univ _, (hφ_sol t ht).2.1.hasDerivWithinAt⟩)
      (hψ0.trans hφ0.symm)

/-- Theorem 3.2 (`\label{thm:sourav}`, Chatterjee 2022): local Polyak–Łojasiewicz convergence of
gradient flow for a non-negative `C²` objective `F : EuclideanSpace ℝ (Fin p) → ℝ`.
(Stated for all `p : ℕ` without redundant `0 < p`; the strict inequality `4 * F x₀ < r ^ 2 * α`
is only satisfiable when `p > 0`.) -/
theorem chatterjee_localPL_gradientFlow (p : ℕ) {F : EuclideanSpace ℝ (Fin p) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin p)} {r : ℝ} (hr : 0 < r) (hF_smooth : ContDiff ℝ 2 F)
    (hF_nn : ∀ x, 0 ≤ F x)
    (hrad : 4 * F x₀ < r ^ 2 *
      sInf ((fun x ↦ ‖∇ F x‖ ^ 2 / F x) '' {x ∈ closedBall x₀ r | F x ≠ 0})) :
    let α : ℝ :=
      sInf ((fun x ↦ ‖∇ F x‖ ^ 2 / F x) '' {x ∈ closedBall x₀ r | F x ≠ 0})
    0 < α ∧
    ∃ φ : ℝ → EuclideanSpace ℝ (Fin p),
      φ 0 = x₀ ∧
      (∀ t ∈ Set.Ici (0 : ℝ),
        φ t ∈ closedBall x₀ r ∧
        HasDerivWithinAt φ (-∇ F (φ t)) (Set.Ici 0) t ∧
        HasDerivAt φ (-∇ F (φ t)) t ∧
        F (φ t) ≤ F x₀ * Real.exp (-α * t)) ∧
      (∃ xStar ∈ closedBall x₀ r,
        F xStar = 0 ∧ Tendsto φ atTop (𝓝 xStar) ∧
        ∀ t ≥ (0 : ℝ), ‖φ t - xStar‖ ≤ r * Real.exp (-α * t / 2)) ∧
      (∀ ψ : ℝ → EuclideanSpace ℝ (Fin p), ψ 0 = x₀ →
        (∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt ψ (-∇ F (ψ t)) (Set.Ici 0) t) →
        Set.EqOn ψ φ (Set.Ici 0)) :=
  localPL_global_gradientFlow_sInf hr hF_smooth hF_nn hrad

/-- Version of `chatterjee_localPL_gradientFlow` directly on the product Euclidean space
`WeightVec H d`. -/
theorem chatterjee_localPL_gradientFlow_on_weights {H : ℕ} {d : Fin (H + 2) → ℕ}
    {F : WeightVec H d → ℝ} {w₀ : WeightVec H d} {r : ℝ} (hr : 0 < r)
    (hF_smooth : ContDiff ℝ 2 F) (hF_nn : ∀ w, 0 ≤ F w)
    (hrad : 4 * F w₀ < r ^ 2 *
      sInf ((fun w ↦ ‖∇ F w‖ ^ 2 / F w) '' {w ∈ closedBall w₀ r | F w ≠ 0})) :
    let α : ℝ :=
      sInf ((fun w ↦ ‖∇ F w‖ ^ 2 / F w) '' {w ∈ closedBall w₀ r | F w ≠ 0})
    0 < α ∧
    ∃ φ : ℝ → WeightVec H d,
      φ 0 = w₀ ∧
      (∀ t ∈ Set.Ici (0 : ℝ),
        φ t ∈ closedBall w₀ r ∧
        HasDerivWithinAt φ (-∇ F (φ t)) (Set.Ici 0) t ∧
        HasDerivAt φ (-∇ F (φ t)) t ∧
        F (φ t) ≤ F w₀ * Real.exp (-α * t)) ∧
      (∃ wStar ∈ closedBall w₀ r,
        F wStar = 0 ∧ Tendsto φ atTop (𝓝 wStar) ∧
        ∀ t ≥ (0 : ℝ), ‖φ t - wStar‖ ≤ r * Real.exp (-α * t / 2)) ∧
      (∀ ψ : ℝ → WeightVec H d, ψ 0 = w₀ →
        (∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt ψ (-∇ F (ψ t)) (Set.Ici 0) t) →
        Set.EqOn ψ φ (Set.Ici 0)) :=
  localPL_global_gradientFlow_sInf hr hF_smooth hF_nn hrad

end ChatterjeeLocalPL

/-! ### 2. Matrix Singular-Value, Rank, and Gradient-Flow Bridges -/

section Bridges

/-- Transposition preserves `IsFullRank`. -/
theorem isFullRank_transpose {m n : Type*} [Fintype m] [Fintype n] (P : Matrix m n ℝ) :
    IsFullRank Pᵀ ↔ IsFullRank P := by
  rw [isFullRank_iff, isFullRank_iff, Matrix.rank_transpose, min_comm]

/-- Transposition preserves `minSingularValue`. -/
theorem minSingularValue_transpose {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (P : Matrix m n ℝ) :
    minSingularValue Pᵀ = minSingularValue P := by
  rw [minSingularValue_def, minSingularValue_def, min_comm, Matrix.singularValue_transpose]

/-- `minSingularValue` is always non-negative. -/
theorem minSingularValue_nonneg {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (P : Matrix m n ℝ) : 0 ≤ minSingularValue P := by
  rw [minSingularValue_def]
  exact P.singularValue_nonneg _

/-- `smallestPosSingularValue` is always non-negative. -/
theorem smallestPosSingularValue_nonneg {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (R : Matrix m n ℝ) : 0 ≤ smallestPosSingularValue R := by
  rw [smallestPosSingularValue_def]
  split_ifs
  · exact le_rfl
  · exact R.singularValue_nonneg _

/-- A real matrix has strictly positive smallest nonzero singular value if and only if it is
nonzero (Remark 3.4: theorem 3.1 requires only `R ≠ 0`, not full rank). -/
theorem smallestPosSingularValue_pos_iff {m n : Type*} [Fintype m]
    [Fintype n] [DecidableEq n] (R : Matrix m n ℝ) :
    0 < smallestPosSingularValue R ↔ R ≠ 0 := by
  classical
  have hrank0 : R.rank = 0 ↔ R = 0 := by
    rw [Matrix.rank_eq_finrank_range_toEuclideanLin, Submodule.finrank_eq_zero,
      LinearMap.range_eq_bot]
    exact ⟨fun h ↦ Matrix.toEuclideanLin.injective (by simpa [LinearMap.ext_iff] using h),
      fun h ↦ by subst h; ext x; simp⟩
  rw [smallestPosSingularValue_def]
  split_ifs with hr
  · simp [hrank0.mp hr]
  · rw [Matrix.singularValue_pos_iff, ne_eq, ← hrank0]
    exact ⟨fun _ ↦ hr, fun _ ↦ Nat.sub_lt (Nat.pos_of_ne_zero hr) Nat.one_pos⟩

private lemma minSingularValue_pos_of_isFullRank {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] {P : Matrix m n ℝ} (hP : IsFullRank P)
    (hpos : 0 < min (Fintype.card m) (Fintype.card n)) :
    0 < minSingularValue P := by
  rw [minSingularValue_def, Matrix.singularValue_pos_iff]
  rw [isFullRank_iff] at hP
  omega

private lemma minSingularValue_pos_layer_of_isFullRank {H : ℕ} {d : Fin (H + 2) → ℕ}
    (hd : IsNonIncreasingHidden d) (hdy : 0 < d (Fin.last (H + 1))) {W₀ : Weights H d}
    (hW₀ : ∀ j : Fin H, IsFullRank (W₀ j.succ)) (j : Fin H) :
    0 < minSingularValue (W₀ j.succ) := by
  have hdec : d j.succ.succ ≤ d j.succ.castSucc :=
    (isNonIncreasingHidden_iff_forall_le.mp hd) j.succ.castSucc j.succ.succ
      (by simp) (by simp [Fin.le_iff_val_le_val])
  have hlast : d (Fin.last (H + 1)) ≤ d j.succ.succ :=
    (isNonIncreasingHidden_iff_forall_le.mp hd) j.succ.succ (Fin.last (H + 1))
      (by simp) (Fin.le_last _)
  refine minSingularValue_pos_of_isFullRank (hW₀ j) ?_
  simp only [Fintype.card_fin]
  rw [min_eq_left hdec]
  omega

private lemma initRadius_pos {H : ℕ} {d : Fin (H + 2) → ℕ} (hH : 0 < H)
    (hd : IsNonIncreasingHidden d) (hdy : 0 < d (Fin.last (H + 1))) {W₀ : Weights H d}
    (hW₀ : ∀ j : Fin H, IsFullRank (W₀ j.succ)) :
    0 < initRadius W₀ := by
  rw [initRadius_def]
  split_ifs
  exact (Finset.lt_inf'_iff _).mpr fun j _ ↦
    half_pos (minSingularValue_pos_layer_of_isFullRank hd hdy hW₀ j)

private lemma initRadius_le_half_minSingularValue {H : ℕ} {d : Fin (H + 2) → ℕ} (hH : 0 < H)
    (W₀ : Weights H d) (j : Fin H) :
    initRadius W₀ ≤ minSingularValue (W₀ j.succ) / 2 := by
  rw [initRadius_def]
  split_ifs
  exact Finset.inf'_le _ (Finset.mem_univ j)

private lemma initBeta_pos {H : ℕ} {d : Fin (H + 2) → ℕ} (hd : IsNonIncreasingHidden d)
    (hdy : 0 < d (Fin.last (H + 1))) {W₀ : Weights H d}
    (hW₀ : ∀ j : Fin H, IsFullRank (W₀ j.succ)) :
    0 < initBeta W₀ := by
  rw [initBeta_def]
  refine mul_pos (by positivity) (Finset.prod_pos fun j _ ↦ ?_)
  exact sq_pos_of_pos (minSingularValue_pos_layer_of_isFullRank hd hdy hW₀ j)

private lemma gradient_relativeLoss_eq {V L : Type*} [Fintype V] [Fintype L]
    {H : ℕ} {d : Fin (H + 2) → ℕ} (X : Matrix (Fin (d 0)) V ℝ) (S : Matrix V V ℝ)
    (ι : L → V) (Y : Matrix (Fin (d (Fin.last (H + 1)))) L ℝ) (w : WeightVec H d) :
    gradient (fun v ↦ relativeLoss X S ι Y ((weightsVecEquiv H d).symm v)) w =
      gradient (lossOnWeightVec X S ι Y) w := by
  have hfun : (fun v ↦ relativeLoss X S ι Y ((weightsVecEquiv H d).symm v)) =
      fun v ↦ lossOnWeightVec X S ι Y v - optimalTrainingLoss X S ι Y := by
    ext v
    rw [relativeLoss_def, lossOnWeightVec_def]
  have hdiff : DifferentiableAt ℝ (lossOnWeightVec X S ι Y) w :=
    (contDiff_lossOnWeightVec X S ι Y).differentiable (by decide) w
  have hsub : HasGradientAt (fun v ↦ lossOnWeightVec X S ι Y v - optimalTrainingLoss X S ι Y)
      (gradient (lossOnWeightVec X S ι Y) w) w := by
    rw [hasGradientAt_iff_hasFDerivAt]
    exact hdiff.hasGradientAt.hasFDerivAt.sub_const (optimalTrainingLoss X S ι Y)
  rw [hfun, hsub.gradient]

section ElementwiseFlowBridge

open scoped Matrix.Norms.Elementwise

private noncomputable def projWeightVecCLM (H : ℕ) (d : Fin (H + 2) → ℕ) (ℓ : Fin (H + 1)) :
    WeightVec H d →L[ℝ] Matrix (Fin (d ℓ.succ)) (Fin (d ℓ.castSucc)) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w ↦ (matrixVecEquiv _ _).symm (w.ofLp ℓ)
      map_add' := fun u v ↦ by simp
      map_smul' := fun c u ↦ by simp }

private noncomputable def insertWeightVecCLM (H : ℕ) (d : Fin (H + 2) → ℕ) (ℓ : Fin (H + 1)) :
    Matrix (Fin (d ℓ.succ)) (Fin (d ℓ.castSucc)) ℝ →L[ℝ] WeightVec H d :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ WithLp.toLp 2 (Pi.single ℓ (matrixVecEquiv _ _ M))
      map_add' := fun M N ↦ by
        ext k ij
        by_cases hk : k = ℓ
        · subst hk; simp
        · simp [hk]
      map_smul' := fun c M ↦ by
        ext k ij
        by_cases hk : k = ℓ
        · subst hk; simp
        · simp [hk] }

private lemma ofLp_finset_sum_weightVec {H : ℕ} {d : Fin (H + 2) → ℕ}
    (s : Finset (Fin (H + 1))) (f : Fin (H + 1) → WeightVec H d) (k : Fin (H + 1)) :
    (∑ ℓ ∈ s, f ℓ).ofLp k = ∑ ℓ ∈ s, (f ℓ).ofLp k := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma sum_insertWeightVecCLM_eq {H : ℕ} {d : Fin (H + 2) → ℕ} (W : Weights H d) :
    (∑ ℓ : Fin (H + 1), insertWeightVecCLM H d ℓ (W ℓ)) = weightsVecEquiv H d W := by
  ext k ij
  rw [ofLp_finset_sum_weightVec]
  have hsum : (∑ ℓ : Fin (H + 1), (insertWeightVecCLM H d ℓ (W ℓ)).ofLp k).ofLp ij =
      ∑ ℓ : Fin (H + 1), ((insertWeightVecCLM H d ℓ (W ℓ)).ofLp k).ofLp ij := by
    change ((WithLp.linearEquiv 2 ℝ (Fin (d k.castSucc) × Fin (d k.succ) → ℝ))
      (∑ ℓ : Fin (H + 1), (insertWeightVecCLM H d ℓ (W ℓ)).ofLp k)) ij = _
    rw [map_sum, Finset.sum_apply]
    rfl
  rw [hsum, Finset.sum_eq_single k]
  · have hk : (insertWeightVecCLM H d k (W k)).ofLp k = matrixVecEquiv _ _ (W k) := by
      simp [insertWeightVecCLM]
    rw [hk, weightsVecEquiv_apply]
  · intro ℓ _ hℓ
    have hl : (insertWeightVecCLM H d ℓ (W ℓ)).ofLp k = 0 := by
      change (Pi.single ℓ (matrixVecEquiv _ _ (W ℓ)) :
        (r : Fin (H + 1)) → EuclideanSpace ℝ (Fin (d r.castSucc) × Fin (d r.succ))) k = 0
      simp [Ne.symm hℓ]
    rw [hl]
    rfl
  · simp

private lemma hasDerivAt_finset_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} (s : Finset ι) (f : ι → ℝ → E) (f' : ι → E) (t : ℝ)
    (hf : ∀ i ∈ s, HasDerivAt (f i) (f' i) t) :
    HasDerivAt (fun x ↦ ∑ i ∈ s, f i x) (∑ i ∈ s, f' i) t := by
  classical
  induction s using Finset.induction with
  | empty => simpa using hasDerivAt_const t (0 : E)
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma hasDerivAt_weightsVecEquiv_iff {V L : Type*} [Fintype V] [Fintype L]
    {H : ℕ} {d : Fin (H + 2) → ℕ} (X : Matrix (Fin (d 0)) V ℝ) (S : Matrix V V ℝ)
    (ι : L → V) (Y : Matrix (Fin (d (Fin.last (H + 1)))) L ℝ) (W : ℝ → Weights H d) (t : ℝ) :
    (∀ ℓ : Fin (H + 1),
        HasDerivAt (fun s ↦ W s ℓ) (-partialGradLoss X S ι Y (W t) ℓ) t) ↔
      HasDerivAt (fun s ↦ weightsVecEquiv H d (W s))
        (-gradient (lossOnWeightVec X S ι Y) (weightsVecEquiv H d (W t))) t := by
  constructor
  · intro hderiv
    have hfun : (fun s ↦ weightsVecEquiv H d (W s)) =
        fun s ↦ ∑ ℓ : Fin (H + 1), insertWeightVecCLM H d ℓ (W s ℓ) :=
      funext fun s ↦ (sum_insertWeightVecCLM_eq (W s)).symm
    have hsum : HasDerivAt (fun s ↦ ∑ ℓ : Fin (H + 1), insertWeightVecCLM H d ℓ (W s ℓ))
        (∑ ℓ : Fin (H + 1), insertWeightVecCLM H d ℓ (-partialGradLoss X S ι Y (W t) ℓ)) t :=
      hasDerivAt_finset_sum Finset.univ (fun ℓ s ↦ insertWeightVecCLM H d ℓ (W s ℓ))
        (fun ℓ ↦ insertWeightVecCLM H d ℓ (-partialGradLoss X S ι Y (W t) ℓ)) t
        fun ℓ _ ↦ (insertWeightVecCLM H d ℓ).hasFDerivAt.comp_hasDerivAt t (hderiv ℓ)
    rw [← hfun] at hsum
    refine hsum.congr_deriv ?_
    have heq : (∑ ℓ : Fin (H + 1), insertWeightVecCLM H d ℓ (-partialGradLoss X S ι Y (W t) ℓ)) =
        weightsVecEquiv H d (fun ℓ ↦ -partialGradLoss X S ι Y (W t) ℓ) :=
      sum_insertWeightVecCLM_eq _
    rw [heq]
    ext k ij
    rw [weightsVecEquiv_apply, PiLp.neg_apply]
    change (matrixVecEquiv _ _ (-partialGradLoss X S ι Y (W t) k)).ofLp ij =
      -((gradient (lossOnWeightVec X S ι Y) (weightsVecEquiv H d (W t))).ofLp k).ofLp ij
    rw [map_neg, PiLp.neg_apply, gradient_lossOnWeightVec, LinearEquiv.symm_apply_apply]
  · intro hvec ℓ
    have hproj := (projWeightVecCLM H d ℓ).hasFDerivAt.comp_hasDerivAt t hvec
    have hfun : (fun s ↦ projWeightVecCLM H d ℓ (weightsVecEquiv H d (W s))) =
        fun s ↦ W s ℓ := by
      ext s i j
      change ((matrixVecEquiv _ _).symm ((weightsVecEquiv H d (W s)).ofLp ℓ)) i j = W s ℓ i j
      rw [weightsVecEquiv_apply, LinearEquiv.symm_apply_apply]
    dsimp only [Function.comp_def] at hproj
    rw [hfun] at hproj
    refine hproj.congr_deriv ?_
    have hg : (gradient (lossOnWeightVec X S ι Y) (weightsVecEquiv H d (W t))).ofLp ℓ =
        matrixVecEquiv _ _ (partialGradLoss X S ι Y (W t) ℓ) := by
      have h := congrFun (gradient_lossOnWeightVec X S ι Y (weightsVecEquiv H d (W t))) ℓ
      simpa only [LinearEquiv.symm_apply_apply] using h
    change (matrixVecEquiv _ _).symm
        ((-gradient (lossOnWeightVec X S ι Y) (weightsVecEquiv H d (W t))).ofLp ℓ) =
      -partialGradLoss X S ι Y (W t) ℓ
    rw [PiLp.neg_apply, hg, map_neg, LinearEquiv.symm_apply_apply]

end ElementwiseFlowBridge

/-- Equivalence between matrix-tuple gradient flow (`IsGradientFlow X S ι Y W₀ W`) and the
vectorized Euclidean ODE `d/dt (vec(W(t))) = -∇ lossOnWeightVec (vec(W(t)))` on `[0, ∞)`. -/
theorem isGradientFlow_iff_hasDerivAt_weightsVecEquiv {V L : Type*} [Fintype V] [Fintype L]
    {H : ℕ} {d : Fin (H + 2) → ℕ} (X : Matrix (Fin (d 0)) V ℝ) (S : Matrix V V ℝ)
    (ι : L → V) (Y : Matrix (Fin (d (Fin.last (H + 1)))) L ℝ) (W₀ : Weights H d)
    (W : ℝ → Weights H d) :
    IsGradientFlow X S ι Y W₀ W ↔
      W 0 = W₀ ∧ ∀ t : ℝ, 0 ≤ t →
        HasDerivAt (fun s ↦ weightsVecEquiv H d (W s))
          (-gradient (lossOnWeightVec X S ι Y) (weightsVecEquiv H d (W t))) t := by
  rw [isGradientFlow_iff]
  refine and_congr Iff.rfl (forall₂_congr fun t _ ↦ ?_)
  exact hasDerivAt_weightsVecEquiv_iff X S ι Y W t

private lemma norm_matrixFrobNorm_sub_le_weightsVec {H : ℕ} {d : Fin (H + 2) → ℕ}
    (W W₀ : Weights H d) (ℓ : Fin (H + 1)) :
    Matrix.matrixFrobNorm (W ℓ - W₀ ℓ) ≤
      ‖weightsVecEquiv H d W - weightsVecEquiv H d W₀‖ := by
  rw [← norm_matrixVecEquiv (W ℓ - W₀ ℓ), map_sub]
  have hsub : matrixVecEquiv _ _ (W ℓ) - matrixVecEquiv _ _ (W₀ ℓ) =
      (weightsVecEquiv H d W - weightsVecEquiv H d W₀).ofLp ℓ := by
    rw [PiLp.sub_apply, weightsVecEquiv_apply, weightsVecEquiv_apply]
  rw [hsub]
  have hsq : ‖(weightsVecEquiv H d W - weightsVecEquiv H d W₀).ofLp ℓ‖ ^ 2 ≤
      ‖weightsVecEquiv H d W - weightsVecEquiv H d W₀‖ ^ 2 := by
    conv_rhs => rw [PiLp.norm_sq_eq_of_L2]
    exact Finset.single_le_sum
      (f := fun i : Fin (H + 1) ↦ ‖(weightsVecEquiv H d W - weightsVecEquiv H d W₀).ofLp i‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ ℓ)
  exact le_of_sq_le_sq hsq (norm_nonneg _)

/-- Eq. (3.6): within `initRadius W₀` around a full-rank
initialization `W₀`, each layer `W j.succ` (`2 ≤ ℓ ≤ H + 1`) remains full rank with
`σ_min(W_ℓ) ≥ σ_min(W_ℓ(0)) / 2`, and the transposed suffix product `(W_{H+1} ⋯ W_2)ᵀ` is full
rank with `σ_min²((W_{H+1} ⋯ W_2)ᵀ) ≥ (1 / 4^H) ∏_{ℓ=2}^{H+1} σ_min²(W_ℓ(0))`. -/
theorem minSingularValue_suffixWeightProduct_sq_ge {H : ℕ} {d : Fin (H + 2) → ℕ} (hH : 0 < H)
    (hd : IsNonIncreasingHidden d) (hdy : 0 < d (Fin.last (H + 1))) {W₀ : Weights H d}
    (hW₀_full : ∀ j : Fin H, IsFullRank (W₀ j.succ)) {W : Weights H d}
    (hW_ball : ∀ j : Fin H, Matrix.matrixFrobNorm (W j.succ - W₀ j.succ) ≤ initRadius W₀) :
    IsFullRank (suffixWeightProduct W 1)ᵀ ∧
      (1 / (4 : ℝ) ^ H) * (∏ j : Fin H, minSingularValue (W₀ j.succ) ^ 2) ≤
        minSingularValue (suffixWeightProduct W 1)ᵀ ^ 2 := by
  have hlayer : ∀ j : Fin H,
      IsFullRank (W j.succ) ∧ minSingularValue (W₀ j.succ) / 2 ≤ minSingularValue (W j.succ) := by
    intro j
    have hpos : 0 < minSingularValue (W₀ j.succ) :=
      minSingularValue_pos_layer_of_isFullRank hd hdy hW₀_full j
    have hr_le : initRadius W₀ ≤ minSingularValue (W₀ j.succ) / 2 :=
      initRadius_le_half_minSingularValue hH W₀ j
    have hlt : Matrix.matrixFrobNorm (W j.succ - W₀ j.succ) < minSingularValue (W₀ j.succ) := by
      linarith [hW_ball j]
    have hadd := isFullRank_of_matrixFrobNorm_sub_lt hlt
    rw [add_sub_cancel] at hadd
    exact ⟨hadd.1, by linarith [hW_ball j, hr_le, hadd.2]⟩
  have hstep : ∀ k : Fin (H + 2), 1 ≤ (k : ℕ) →
      IsFullRank (suffixWeightProduct W k)ᵀ ∧
        (∏ j : Fin H, if (k : ℕ) ≤ j.succ.val then minSingularValue (W j.succ) else 1) ≤
          minSingularValue (suffixWeightProduct W k)ᵀ := by
    intro k
    induction k using Fin.reverseInduction with
    | last =>
      intro _
      rw [suffixWeightProduct_last, Matrix.transpose_one]
      have hprod1 :
          (∏ j : Fin H,
              if (Fin.last (H + 1) : ℕ) ≤ j.succ.val then minSingularValue (W j.succ) else 1) =
            1 := by
        refine Finset.prod_eq_one fun j _ ↦ ?_
        have hj : ¬ ((Fin.last (H + 1) : ℕ) ≤ j.succ.val) := by
          simp only [Fin.val_last, Fin.val_succ]
          omega
        simp only [hj, ↓reduceIte]
      rw [hprod1]
      refine ⟨?_, ?_⟩
      · rw [isFullRank_iff, Matrix.rank_one, Fintype.card_fin, min_self]
      · rw [minSingularValue_def, Fintype.card_fin, min_self]
        let idMap : EuclideanSpace ℝ (Fin (d (Fin.last (H + 1)))) →ₗ[ℝ]
            EuclideanSpace ℝ (Fin (d (Fin.last (H + 1)))) := LinearMap.id
        have heq1 : (1 : Matrix (Fin (d (Fin.last (H + 1))))
            (Fin (d (Fin.last (H + 1)))) ℝ).toEuclideanLin = idMap := by
          ext x i
          simp [idMap]
        let e := EuclideanSpace.basisFun (Fin (d (Fin.last (H + 1)))) ℝ
        have hdiag : (1 : Matrix (Fin (d (Fin.last (H + 1))))
            (Fin (d (Fin.last (H + 1)))) ℝ).singularValue (d (Fin.last (H + 1)) - 1) ^ 2 = 1 := by
          have hμ : ∀ i : Fin (d (Fin.last (H + 1))),
              (LinearMap.adjoint idMap ∘ₗ idMap) (e i) = (1 : ℝ) • e i := fun i ↦ by
            simp [idMap]
          have hanti : Antitone (fun _ : Fin (d (Fin.last (H + 1))) ↦ (1 : ℝ)) :=
            fun _ _ _ ↦ le_rfl
          have hsq := idMap.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis e
            hanti hμ ⟨d (Fin.last (H + 1)) - 1, Nat.sub_lt hdy Nat.one_pos⟩
          simpa [Matrix.singularValue_def, heq1] using hsq
        have hsv_nn : 0 ≤ (1 : Matrix (Fin (d (Fin.last (H + 1))))
            (Fin (d (Fin.last (H + 1)))) ℝ).singularValue (d (Fin.last (H + 1)) - 1) :=
          Matrix.singularValue_nonneg _ _
        have hsv1 : (1 : Matrix (Fin (d (Fin.last (H + 1))))
            (Fin (d (Fin.last (H + 1)))) ℝ).singularValue (d (Fin.last (H + 1)) - 1) = 1 := by
          nlinarith
        linarith
    | cast k' ih =>
      intro hk'1
      have hk'_val : 1 ≤ (k' : ℕ) := by simpa using hk'1
      have hk'_succ1 : 1 ≤ (k'.succ : ℕ) := by simp
      obtain ⟨ih_full, ih_sv⟩ := ih hk'_succ1
      let j₀ : Fin H := ⟨k'.1 - 1, by have := k'.isLt; omega⟩
      have hk'_j₀ : k' = j₀.succ := Fin.ext (by simp only [Fin.val_succ]; dsimp [j₀]; omega)
      have hcast_eq : suffixWeightProduct W k'.castSucc = suffixWeightProduct W k'.succ * W k' :=
        suffixWeightProduct_castSucc W k'
      have htrans_eq : (suffixWeightProduct W k'.castSucc)ᵀ =
          (W k')ᵀ * (suffixWeightProduct W k'.succ)ᵀ := by
        rw [hcast_eq, Matrix.transpose_mul]
      have hdim1 : d k'.succ ≤ d k'.castSucc :=
        (isNonIncreasingHidden_iff_forall_le.mp hd) k'.castSucc k'.succ
          (by simpa using hk'1) (by simp [Fin.le_iff_val_le_val])
      have hdim2 : d (Fin.last (H + 1)) ≤ d k'.succ :=
        (isNonIncreasingHidden_iff_forall_le.mp hd) k'.succ (Fin.last (H + 1))
          (by simp) (Fin.le_last _)
      have hWk'_full : IsFullRank (W k')ᵀ := by
        rw [isFullRank_transpose, hk'_j₀]
        exact (hlayer j₀).1
      have hmul := minSingularValue_mul_ge (P := (W k')ᵀ) (Q := (suffixWeightProduct W k'.succ)ᵀ)
        (by simpa [Fintype.card_fin] using hdim1)
        (by simpa [Fintype.card_fin] using hdim2)
        hWk'_full ih_full
      rw [← htrans_eq] at hmul
      refine ⟨hmul.1, ?_⟩
      have hsv_eq : minSingularValue (W k')ᵀ = minSingularValue (W j₀.succ) := by
        rw [minSingularValue_transpose, hk'_j₀]
      have hsplit :
          (∏ j : Fin H,
              if (k'.castSucc : ℕ) ≤ j.succ.val then minSingularValue (W j.succ) else 1) =
            minSingularValue (W j₀.succ) *
              (∏ j : Fin H,
                if (k'.succ : ℕ) ≤ j.succ.val then minSingularValue (W j.succ) else 1) := by
        have hk_ge_j₀ : (k'.castSucc : ℕ) ≤ j₀.succ.val := by
          simp only [Fin.val_castSucc, Fin.val_succ, j₀]; omega
        have hk'_gt_j₀ : ¬ ((k'.succ : ℕ) ≤ j₀.succ.val) := by
          simp only [Fin.val_succ, j₀]; omega
        have hfac : ∀ j : Fin H, j ≠ j₀ →
            (if (k'.castSucc : ℕ) ≤ j.succ.val then minSingularValue (W j.succ) else 1) =
              (if (k'.succ : ℕ) ≤ j.succ.val then minSingularValue (W j.succ) else 1) := by
          intro j hj
          have hjne : j.val ≠ j₀.val := fun h ↦ hj (Fin.ext h)
          have hiff : (k'.castSucc : ℕ) ≤ j.succ.val ↔ (k'.succ : ℕ) ≤ j.succ.val := by
            simp only [Fin.val_castSucc, Fin.val_succ]
            have hj₀_val : j₀.val = k'.1 - 1 := rfl
            omega
          simp only [hiff]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀)]
        rw [← Finset.mul_prod_erase Finset.univ (fun j : Fin H ↦
            if (k'.succ : ℕ) ≤ j.succ.val then minSingularValue (W j.succ) else 1)
          (Finset.mem_univ j₀)]
        simp only [hk_ge_j₀, ↓reduceIte, hk'_gt_j₀, one_mul]
        congr 1
        refine Finset.prod_congr rfl fun j hj ↦ hfac j (Finset.ne_of_mem_erase hj)
      rw [hsplit]
      have hprod_nn : 0 ≤ ∏ j : Fin H,
          if (k'.succ : ℕ) ≤ j.succ.val then minSingularValue (W j.succ) else 1 := by
        refine Finset.prod_nonneg fun j _ ↦ ?_
        split_ifs
        · exact minSingularValue_nonneg _
        · exact zero_le_one
      calc minSingularValue (W j₀.succ) *
            (∏ j : Fin H,
              if (k'.succ : ℕ) ≤ j.succ.val then minSingularValue (W j.succ) else 1)
          ≤ minSingularValue (W j₀.succ) *
              minSingularValue (suffixWeightProduct W k'.succ)ᵀ :=
            mul_le_mul_of_nonneg_left ih_sv (minSingularValue_nonneg _)
        _ = minSingularValue (W k')ᵀ * minSingularValue (suffixWeightProduct W k'.succ)ᵀ := by
            rw [hsv_eq]
        _ ≤ minSingularValue (suffixWeightProduct W k'.castSucc)ᵀ := hmul.2
  have h1_val : ((1 : Fin (H + 2)) : ℕ) = 1 := by
    change (1 : ℕ) % (H + 2) = 1
    exact Nat.mod_eq_of_lt (by omega)
  have hk1_le : 1 ≤ ((1 : Fin (H + 2)) : ℕ) := by rw [h1_val]
  obtain ⟨hfull1, hsv1⟩ := hstep (1 : Fin (H + 2)) hk1_le
  refine ⟨hfull1, ?_⟩
  have hprod_eq :
      (∏ j : Fin H,
          if ((1 : Fin (H + 2)) : ℕ) ≤ j.succ.val then minSingularValue (W j.succ) else 1) =
        ∏ j : Fin H, minSingularValue (W j.succ) := by
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hj1 : ((1 : Fin (H + 2)) : ℕ) ≤ j.succ.val := by
      rw [h1_val, Fin.val_succ]
      omega
    simp only [hj1, ↓reduceIte]
  rw [hprod_eq] at hsv1
  have hprod_nn : 0 ≤ ∏ j : Fin H, minSingularValue (W j.succ) :=
    Finset.prod_nonneg fun j _ ↦ minSingularValue_nonneg _
  have hsq1 : (∏ j : Fin H, minSingularValue (W j.succ)) ^ 2 ≤
      minSingularValue (suffixWeightProduct W 1)ᵀ ^ 2 :=
    pow_le_pow_left₀ hprod_nn hsv1 2
  have hsq2 : (1 / (4 : ℝ) ^ H) * (∏ j : Fin H, minSingularValue (W₀ j.succ) ^ 2) ≤
      (∏ j : Fin H, minSingularValue (W j.succ)) ^ 2 := by
    conv_rhs => rw [← Finset.prod_pow]
    have h4 : (1 / (4 : ℝ) ^ H) * (∏ j : Fin H, minSingularValue (W₀ j.succ) ^ 2) =
        ∏ j : Fin H, (minSingularValue (W₀ j.succ) / 2) ^ 2 := by
      have hhalf : ∀ j : Fin H,
          (minSingularValue (W₀ j.succ) / 2) ^ 2 =
            (1 / 4 : ℝ) * minSingularValue (W₀ j.succ) ^ 2 := fun j ↦ by ring
      simp_rw [hhalf, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin,
        _root_.one_div_pow]
    rw [h4]
    refine Finset.prod_le_prod₀ (fun j _ ↦ sq_nonneg _) fun j _ ↦ ?_
    have hpos : 0 ≤ minSingularValue (W₀ j.succ) / 2 :=
      div_nonneg (minSingularValue_nonneg _) (by norm_num)
    exact pow_le_pow_left₀ hpos (hlayer j).2 2
  exact hsq2.trans hsq1

/-- Eq. (3.7): on the closed Euclidean ball of radius
`initRadius W₀` around a full-rank initialization `W₀`, `lossOnWeightVec` satisfies the local
Polyak–Łojasiewicz inequality with constant
`α = (initBeta W₀ / m) * smallestPosSingularValue ((X * S ^ H).submatrix id ι) ^ 2`. -/
theorem localPL_relativeLoss_on_closedBall {V L : Type*} [Fintype V] [DecidableEq V] [Fintype L]
    [DecidableEq L] {H : ℕ} {d : Fin (H + 2) → ℕ} (hH : 0 < H)
    (hd : IsNonIncreasingHidden d) (hm_pos : 0 < Fintype.card L * d (Fin.last (H + 1)))
    (X : Matrix (Fin (d 0)) V ℝ) (S : Matrix V V ℝ) (ι : L → V)
    (Y : Matrix (Fin (d (Fin.last (H + 1)))) L ℝ) {W₀ : Weights H d}
    (hW₀_full : ∀ j : Fin H, IsFullRank (W₀ j.succ)) {w : WeightVec H d}
    (hw : w ∈ closedBall (weightsVecEquiv H d W₀) (initRadius W₀)) :
    let m : ℝ := ((Fintype.card L * d (Fin.last (H + 1)) : ℕ) : ℝ)
    let R : Matrix (Fin (d 0)) L ℝ := (X * S ^ H).submatrix id ι
    (initBeta W₀ / m * smallestPosSingularValue R ^ 2) *
        relativeLoss X S ι Y ((weightsVecEquiv H d).symm w) ≤
      ‖∇ (lossOnWeightVec X S ι Y) w‖ ^ 2 := by
  intro m R
  let W : Weights H d := (weightsVecEquiv H d).symm w
  have hdy : 0 < d (Fin.last (H + 1)) := Nat.pos_of_mul_pos_left hm_pos
  have hW_ball : ∀ j : Fin H, Matrix.matrixFrobNorm (W j.succ - W₀ j.succ) ≤ initRadius W₀ := by
    intro j
    calc Matrix.matrixFrobNorm (W j.succ - W₀ j.succ)
        ≤ ‖weightsVecEquiv H d W - weightsVecEquiv H d W₀‖ :=
          norm_matrixFrobNorm_sub_le_weightsVec W W₀ j.succ
      _ = dist w (weightsVecEquiv H d W₀) := by
          simp [W, dist_eq_norm]
      _ ≤ initRadius W₀ := mem_closedBall.mp hw
  have hsv := minSingularValue_suffixWeightProduct_sq_ge hH hd hdy hW₀_full hW_ball
  have hd1y : d (Fin.last (H + 1)) ≤ d 1 :=
    (isNonIncreasingHidden_iff_forall_le.mp hd) (1 : Fin (H + 2)) (Fin.last (H + 1))
      (by
        change (1 : ℕ) ≤ (1 : ℕ) % (H + 2)
        rw [Nat.mod_eq_of_lt (by omega)])
      (Fin.le_last _)
  have hd_hidden : ∀ ℓ : Fin H, min (d 0) (d (Fin.last (H + 1))) ≤ d ℓ.castSucc.succ := fun ℓ ↦
    le_trans (min_le_right _ _) ((isNonIncreasingHidden_iff_forall_le.mp hd) ℓ.castSucc.succ
      (Fin.last (H + 1)) (by simp) (Fin.le_last _))
  have h35 := norm_partialGradLoss_first_sq_ge X S ι Y hd1y hm_pos hd_hidden W
  have hm_pos' : 0 < m := Nat.cast_pos.mpr hm_pos
  have hrel_nn : 0 ≤ relativeLoss X S ι Y W := relativeLoss_nonneg X S ι Y W
  have hR_nn : 0 ≤ smallestPosSingularValue R ^ 2 := sq_nonneg _
  have hpow4 : (4 : ℝ) / (4 : ℝ) ^ H = 1 / (4 : ℝ) ^ (H - 1) := by
    have hH1 : 1 ≤ H := hH
    calc (4 : ℝ) / (4 : ℝ) ^ H
        = (4 : ℝ) / (4 ^ (H - 1) * 4) := by
          rw [← pow_succ, Nat.sub_add_cancel hH1]
      _ = 1 / (4 : ℝ) ^ (H - 1) := by field_simp
  have hcoef :
      initBeta W₀ / m * smallestPosSingularValue R ^ 2 ≤
        (4 / m) * minSingularValue (suffixWeightProduct W 1)ᵀ ^ 2 *
          smallestPosSingularValue R ^ 2 := by
    have h1 : initBeta W₀ ≤ 4 * minSingularValue (suffixWeightProduct W 1)ᵀ ^ 2 := by
      rw [initBeta_def, ← hpow4]
      have hmul4 := mul_le_mul_of_nonneg_left hsv.2 (by norm_num : (0 : ℝ) ≤ 4)
      calc (4 / (4 : ℝ) ^ H) * ∏ j : Fin H, minSingularValue (W₀ j.succ) ^ 2
          = 4 * ((1 / (4 : ℝ) ^ H) * ∏ j : Fin H, minSingularValue (W₀ j.succ) ^ 2) := by ring
        _ ≤ 4 * minSingularValue (suffixWeightProduct W 1)ᵀ ^ 2 := hmul4
    have h2 : initBeta W₀ / m ≤
        (4 / m) * minSingularValue (suffixWeightProduct W 1)ᵀ ^ 2 := by
      calc initBeta W₀ / m
          ≤ (4 * minSingularValue (suffixWeightProduct W 1)ᵀ ^ 2) / m :=
            div_le_div_of_nonneg_right h1 hm_pos'.le
        _ = (4 / m) * minSingularValue (suffixWeightProduct W 1)ᵀ ^ 2 := by ring
    exact mul_le_mul_of_nonneg_right h2 hR_nn
  have hpl_first :
      (initBeta W₀ / m * smallestPosSingularValue R ^ 2) * relativeLoss X S ι Y W ≤
        Matrix.matrixFrobNorm (partialGradLoss X S ι Y W 0) ^ 2 :=
    (mul_le_mul_of_nonneg_right hcoef hrel_nn).trans h35
  have hgrad_sum :
      Matrix.matrixFrobNorm (partialGradLoss X S ι Y W 0) ^ 2 ≤
        ‖∇ (lossOnWeightVec X S ι Y) w‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    have hg0 := congrFun (gradient_lossOnWeightVec X S ι Y w) 0
    refine le_trans ?_
      (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ (0 : Fin (H + 1))))
    rw [hg0, norm_matrixVecEquiv]
  exact hpl_first.trans hgrad_sum

end Bridges

/-! ### 3. Main Theorem: Exponential Convergence of Linear GNN Gradient Flow (Theorem 3.1) -/

section MainTheorem

/-- Exponential convergence and uniqueness predicate for linear GNN gradient flow on `[0, ∞)`
with decay rate `α`. -/
abbrev HasExpGradientFlowConv {V L : Type*} [Fintype V] [Fintype L]
    {H : ℕ} {d : Fin (H + 2) → ℕ}
    (X : Matrix (Fin (d 0)) V ℝ) (S : Matrix V V ℝ) (ι : L → V)
    (Y : Matrix (Fin (d (Fin.last (H + 1)))) L ℝ) (W₀ : Weights H d) (α : ℝ) : Prop :=
  ∃ W : ℝ → Weights H d,
    IsGradientFlow X S ι Y W₀ W ∧
    (∀ t ≥ (0 : ℝ),
      ‖weightsVecEquiv H d (W t) - weightsVecEquiv H d W₀‖ ≤ initRadius W₀ ∧
      relativeLoss X S ι Y (W t) ≤ Real.exp (-α * t) * relativeLoss X S ι Y W₀) ∧
    (∃ WStar : Weights H d,
      ‖weightsVecEquiv H d WStar - weightsVecEquiv H d W₀‖ ≤ initRadius W₀ ∧
      relativeLoss X S ι Y WStar = 0 ∧
      Tendsto (fun t ↦ weightsVecEquiv H d (W t)) atTop (𝓝 (weightsVecEquiv H d WStar)) ∧
      ∀ t ≥ (0 : ℝ),
        ‖weightsVecEquiv H d (W t) - weightsVecEquiv H d WStar‖ ≤
          initRadius W₀ * Real.exp (-α * t / 2)) ∧
    (∀ W' : ℝ → Weights H d, IsGradientFlow X S ι Y W₀ W' → ∀ t ≥ (0 : ℝ), W' t = W t)

/-- Theorem 3.1: let `H ≥ 1` have non-increasing hidden dimensions
`d_1 ≥ d_2 ≥ ⋯ ≥ d_{H+1}`, `m = |L| * d_y > 0`, and `0 < σ_small((X * S^H)_{*ℐ})` (equivalently
`(X * S^H)_{*ℐ} ≠ 0`, allowing rank deficiency). If `W₀ j.succ` is full rank for all
`2 ≤ j.succ + 1 ≤ H + 1` and the initialization satisfies
`4 * relativeLoss X S ι Y W₀ ≤ initRadius W₀ ^ 2 * (initBeta W₀ / m * σ_small²((X * S^H)_{*ℐ}))`,
then the gradient flow `IsGradientFlow X S ι Y W₀ W` exists globally and uniquely on `[0, ∞)`,
remains in `closedBall (vec(W₀)) (initRadius W₀)`, decays exponentially as
`relativeLoss (W t) ≤ exp(-α t) * relativeLoss W₀`, and converges exponentially to a global
minimizer `WStar` (`relativeLoss WStar = 0`).
(Generalizes the paper's `W₀ 0 = 0` and `IsGraphShiftOperator G S` hypotheses to arbitrary `W₀ 0`
and arbitrary `S : Matrix V V ℝ`.) -/
theorem gradientFlow_convergence {V L : Type*} [Fintype V] [DecidableEq V] [Fintype L]
    [DecidableEq L] {H : ℕ} (hH : 0 < H) {d : Fin (H + 2) → ℕ}
    (hd : IsNonIncreasingHidden d) (X : Matrix (Fin (d 0)) V ℝ) (S : Matrix V V ℝ)
    (ι : L → V) (Y : Matrix (Fin (d (Fin.last (H + 1)))) L ℝ)
    (hm_pos : 0 < Fintype.card L * d (Fin.last (H + 1)))
    (hR_nz : 0 < smallestPosSingularValue ((X * S ^ H).submatrix id ι))
    {W₀ : Weights H d} (hW₀_full : ∀ j : Fin H, IsFullRank (W₀ j.succ))
    (hsuff : 4 * relativeLoss X S ι Y W₀ ≤
      initRadius W₀ ^ 2 *
        (initBeta W₀ / ((Fintype.card L * d (Fin.last (H + 1)) : ℕ) : ℝ) *
          smallestPosSingularValue ((X * S ^ H).submatrix id ι) ^ 2)) :
    let m : ℝ := ((Fintype.card L * d (Fin.last (H + 1)) : ℕ) : ℝ)
    let R : Matrix (Fin (d 0)) L ℝ := (X * S ^ H).submatrix id ι
    let α : ℝ := initBeta W₀ / m * smallestPosSingularValue R ^ 2
    HasExpGradientFlowConv X S ι Y W₀ α := by
  intro m R α
  let w₀ : WeightVec H d := weightsVecEquiv H d W₀
  let r : ℝ := initRadius W₀
  let F : WeightVec H d → ℝ := fun w ↦ relativeLoss X S ι Y ((weightsVecEquiv H d).symm w)
  have hdy : 0 < d (Fin.last (H + 1)) := Nat.pos_of_mul_pos_left hm_pos
  have hr : 0 < r := initRadius_pos hH hd hdy hW₀_full
  have hm_pos' : 0 < m := Nat.cast_pos.mpr hm_pos
  have hβ_pos : 0 < initBeta W₀ := initBeta_pos hd hdy hW₀_full
  have hα : 0 < α := mul_pos (div_pos hβ_pos hm_pos') (sq_pos_of_pos hR_nz)
  have hF_fun : F = fun w ↦ lossOnWeightVec X S ι Y w - optimalTrainingLoss X S ι Y := by
    ext w
    dsimp [F]
    rw [relativeLoss_def, lossOnWeightVec_def]
  have hF_smooth : ContDiff ℝ 2 F := by
    rw [hF_fun]
    exact ((contDiff_lossOnWeightVec X S ι Y).of_le (le_top : (2 : ℕ∞ω) ≤ ⊤)).sub
      contDiff_const
  have hF_nn : ∀ w : WeightVec H d, 0 ≤ F w := fun w ↦ relativeLoss_nonneg X S ι Y _
  have hpl : ∀ w ∈ closedBall w₀ r, α * F w ≤ ‖∇ F w‖ ^ 2 := fun w hw ↦ by
    have hgrad_eq : ∇ F w = ∇ (lossOnWeightVec X S ι Y) w := gradient_relativeLoss_eq X S ι Y w
    rw [hgrad_eq]
    exact localPL_relativeLoss_on_closedBall hH hd hm_pos X S ι Y hW₀_full hw
  have hrad : 4 * F w₀ ≤ r ^ 2 * α := by
    simpa [F, w₀, r, α, m, R] using hsuff
  obtain ⟨φ, hφ0, hφ_sol, ⟨wStar, hwStar_mem, hwStar_zero, hwStar_tend, hwStar_dist⟩, _⟩ :=
    Optimization.localPolyakLojasiewicz_gradientFlow hr hα hF_smooth.contDiffOn
      (fun x _ ↦ hF_nn x) hpl hrad
  let W : ℝ → Weights H d := fun t ↦ (weightsVecEquiv H d).symm (φ t)
  let WStar : Weights H d := (weightsVecEquiv H d).symm wStar
  have hW_vec : ∀ t, weightsVecEquiv H d (W t) = φ t := fun t ↦
    LinearEquiv.apply_symm_apply _ (φ t)
  have hφ_eq : (fun t ↦ weightsVecEquiv H d (W t)) = φ := funext hW_vec
  have hgf : IsGradientFlow X S ι Y W₀ W := by
    rw [isGradientFlow_iff_hasDerivAt_weightsVecEquiv]
    refine ⟨by simp [W, hφ0, w₀], fun t ht ↦ ?_⟩
    have h1 := (hφ_sol t ht).2.1
    rw [gradient_relativeLoss_eq X S ι Y (φ t)] at h1
    simpa [hφ_eq, hW_vec t] using h1
  refine ⟨W, hgf, ?_, ⟨WStar, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro t ht
    refine ⟨?_, ?_⟩
    · have hmem := mem_closedBall.mp (hφ_sol t ht).1
      simpa [W, dist_eq_norm, w₀, r] using hmem
    · have hdec := (hφ_sol t ht).2.2
      simpa [F, W, w₀, mul_comm] using hdec
  · simpa [WStar, dist_eq_norm, w₀, r] using mem_closedBall.mp hwStar_mem
  · simpa [F, WStar] using hwStar_zero
  · simpa [hφ_eq, WStar] using hwStar_tend
  · intro t ht
    have hdist := hwStar_dist t ht
    have hstar : weightsVecEquiv H d WStar = wStar := LinearEquiv.apply_symm_apply _ wStar
    rw [hW_vec t, hstar]
    exact hdist
  · intro W' hW' t ht
    have hv : ContDiffOn ℝ 1 (fun w ↦ -∇ (lossOnWeightVec X S ι Y) w) Set.univ :=
      (Optimization.contDiffOn_gradient isOpen_univ
        ((contDiff_lossOnWeightVec X S ι Y).of_le (le_top : (1 + 1 : ℕ∞ω) ≤ ⊤)).contDiffOn
        (by decide)).neg
    have hW'_ode := (isGradientFlow_iff_hasDerivAt_weightsVecEquiv X S ι Y W₀ W').mp hW'
    have hW_ode := (isGradientFlow_iff_hasDerivAt_weightsVecEquiv X S ι Y W₀ W).mp hgf
    have heq_vec : Set.EqOn (fun s ↦ weightsVecEquiv H d (W' s))
        (fun s ↦ weightsVecEquiv H d (W s)) (Set.Ici 0) :=
      ODE.eqOn_Ici_of_contDiffOn_open isOpen_univ hv
        (fun s hs ↦ ⟨Set.mem_univ _, (hW'_ode.2 s hs).hasDerivWithinAt⟩)
        (fun s hs ↦ ⟨Set.mem_univ _, (hW_ode.2 s hs).hasDerivWithinAt⟩)
        (by rw [hW'_ode.1, hW_ode.1])
    exact (weightsVecEquiv H d).injective (heq_vec ht)

/-- Theorem 3.1 (`\label{thm:gradient_flow}`, literal `W₁(0) = 0` specialization): when the first
layer is initialized at `W₀ 0 = 0`, `relativeLoss X S ι Y W₀ = ‖Y‖_F² / m - optimalTrainingLoss`,
and full-rank upper layers `W₀ j.succ` with `minSingularValue (W₀ (Fin.last H))` sufficiently large
ensure global existence, uniqueness, ball trapping, and exponential convergence. -/
theorem gradientFlow_convergence_of_zero_first_layer {V L : Type*} [Fintype V] [DecidableEq V]
    [Fintype L] [DecidableEq L] {H : ℕ} (hH : 0 < H) {d : Fin (H + 2) → ℕ}
    (hd : IsNonIncreasingHidden d) (X : Matrix (Fin (d 0)) V ℝ) (S : Matrix V V ℝ)
    (ι : L → V) (Y : Matrix (Fin (d (Fin.last (H + 1)))) L ℝ)
    (hm_pos : 0 < Fintype.card L * d (Fin.last (H + 1)))
    (hR_nz : 0 < smallestPosSingularValue ((X * S ^ H).submatrix id ι))
    {W₀ : Weights H d} (hW₀_zero : W₀ 0 = 0)
    (hW₀_full : ∀ j : Fin H, IsFullRank (W₀ j.succ))
    (hsuff : 4 * (Matrix.matrixFrobNorm Y ^ 2 /
        ((Fintype.card L * d (Fin.last (H + 1)) : ℕ) : ℝ) - optimalTrainingLoss X S ι Y) ≤
      initRadius W₀ ^ 2 *
        (initBeta W₀ / ((Fintype.card L * d (Fin.last (H + 1)) : ℕ) : ℝ) *
          smallestPosSingularValue ((X * S ^ H).submatrix id ι) ^ 2)) :
    let m : ℝ := ((Fintype.card L * d (Fin.last (H + 1)) : ℕ) : ℝ)
    let R : Matrix (Fin (d 0)) L ℝ := (X * S ^ H).submatrix id ι
    let α : ℝ := initBeta W₀ / m * smallestPosSingularValue R ^ 2
    HasExpGradientFlowConv X S ι Y W₀ α := by
  have hprod0 : weightProduct W₀ = 0 := by
    rw [weightProduct_eq_suffix_mul_mul_prefix W₀ 0, hW₀_zero, Matrix.mul_zero, Matrix.zero_mul]
  have hrel0 : relativeLoss X S ι Y W₀ =
      Matrix.matrixFrobNorm Y ^ 2 / ((Fintype.card L * d (Fin.last (H + 1)) : ℕ) : ℝ) -
        optimalTrainingLoss X S ι Y := by
    rw [relativeLoss_def, trainingLoss_def, submatrix_linearGNN, hprod0, Matrix.zero_mul,
      zero_sub, Matrix.matrixFrobNorm_neg]
  exact gradientFlow_convergence hH hd X S ι Y hm_pos hR_nz hW₀_full (hrel0 ▸ hsuff)

end MainTheorem

/-! ### 4. Diagonal Initialization Convergence (Remark 3.3) -/

section DiagonalInit

/-- Rectangular `(p × q)` diagonal matrix with entry `c` on the main diagonal `i.1 = j.1`. -/
def rectDiagMatrix (p q : ℕ) (c : ℝ) : Matrix (Fin p) (Fin q) ℝ :=
  Matrix.of fun (i : Fin p) (j : Fin q) ↦ if (i : ℕ) = (j : ℕ) then c else 0

/-- Definitional expansion of `rectDiagMatrix`. -/
theorem rectDiagMatrix_def (p q : ℕ) (c : ℝ) :
    rectDiagMatrix p q c =
      Matrix.of fun (i : Fin p) (j : Fin q) ↦ if (i : ℕ) = (j : ℕ) then c else 0 := by rfl

@[simp, grind =]
theorem rectDiagMatrix_apply (p q : ℕ) (c : ℝ) (i : Fin p) (j : Fin q) :
    rectDiagMatrix p q c i j = if (i : ℕ) = (j : ℕ) then c else 0 := by rfl

/-- Singular values, minimum singular value, and full-rank property of `rectDiagMatrix p q c`
when `0 < p`, `p ≤ q`, and `c ≠ 0`. -/
theorem minSingularValue_rectDiagMatrix {p q : ℕ} (hp : 0 < p) (hpq : p ≤ q) {c : ℝ}
    (hc : c ≠ 0) :
    IsFullRank (rectDiagMatrix p q c) ∧ minSingularValue (rectDiagMatrix p q c) = |c| := by
  let P : Matrix (Fin p) (Fin q) ℝ := rectDiagMatrix p q c
  let e := EuclideanSpace.basisFun (Fin q) ℝ
  let μ : Fin q → ℝ := fun i ↦ if (i : ℕ) < p then c ^ 2 else 0
  have hanti : Antitone μ := fun i j hij ↦ by
    dsimp [μ]
    split_ifs <;> first | exact le_rfl | exact sq_nonneg c | omega
  have hgram : Pᵀ * P = Matrix.diagonal μ := by
    ext i j
    rw [Matrix.mul_apply, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, Matrix.transpose_apply, P, rectDiagMatrix_apply, μ]
      by_cases hip : (i : ℕ) < p
      · simp only [hip, ↓reduceIte]
        rw [Finset.sum_eq_single ⟨i.1, hip⟩]
        · simp [sq]
        · intro r _ hr
          have hrne : (r : ℕ) ≠ (i : ℕ) := fun h ↦ hr (Fin.ext h)
          simp [hrne]
        · simp
      · simp only [hip, ↓reduceIte]
        refine Finset.sum_eq_zero fun r _ ↦ ?_
        have hrne : (r : ℕ) ≠ (i : ℕ) := by omega
        simp [hrne]
    · simp only [hij, ↓reduceIte, Matrix.transpose_apply, P, rectDiagMatrix_apply]
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      by_cases hri : (r : ℕ) = (i : ℕ)
      · have hrj : (r : ℕ) ≠ (j : ℕ) := fun h ↦ hij (Fin.ext (hri.symm.trans h))
        simp [hrj]
      · simp [hri]
  have heig : ∀ i : Fin q,
      (LinearMap.adjoint P.toEuclideanLin ∘ₗ P.toEuclideanLin) (e i) = (μ i : ℝ) • e i := by
    intro i
    have hadj : LinearMap.adjoint P.toEuclideanLin = Pᵀ.toEuclideanLin := by
      have hconj : Pᵀ = Pᴴ := by ext a b; simp [Matrix.conjTranspose_apply]
      rw [hconj, Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    rw [hadj]
    have hcomp : Pᵀ.toEuclideanLin ∘ₗ P.toEuclideanLin = (Pᵀ * P).toEuclideanLin := by
      ext x a
      change (Pᵀ *ᵥ (P *ᵥ x.ofLp)) a = ((Pᵀ * P) *ᵥ x.ofLp) a
      rw [Matrix.mulVec_mulVec]
    rw [hcomp, hgram]
    ext a
    change (Matrix.diagonal μ *ᵥ (e i).ofLp) a = ((μ i) • (e i)).ofLp a
    rw [Matrix.mulVec_diagonal, PiLp.smul_apply, smul_eq_mul]
    by_cases ha : a = i
    · subst ha; simp
    · have h0 : (e i).ofLp a = 0 := by simp [e, ha]
      simp [h0]
  have hsq : P.singularValue (p - 1) ^ 2 = c ^ 2 := by
    let k : Fin q := ⟨p - 1, by omega⟩
    have hk := P.toEuclideanLin.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis e hanti
      heig k
    have hkp : (k : ℕ) < p := by simp [k]; omega
    simpa [Matrix.singularValue_def, k, μ, hkp] using hk
  have hsv_abs : minSingularValue P = |c| := by
    rw [minSingularValue_def, Fintype.card_fin, Fintype.card_fin, min_eq_left hpq]
    have hnn : 0 ≤ P.singularValue (p - 1) := Matrix.singularValue_nonneg P (p - 1)
    have heq := congrArg Real.sqrt hsq
    rwa [Real.sqrt_sq hnn, Real.sqrt_sq_eq_abs] at heq
  refine ⟨?_, hsv_abs⟩
  rw [isFullRank_iff, Fintype.card_fin, Fintype.card_fin, min_eq_left hpq]
  have hpos : 0 < P.singularValue (p - 1) := by
    have heq : minSingularValue P = P.singularValue (p - 1) := by
      rw [minSingularValue_def, Fintype.card_fin, Fintype.card_fin, min_eq_left hpq]
    rw [← heq, hsv_abs]
    exact abs_pos.mpr hc
  have hlt : p - 1 < (rectDiagMatrix p q c).rank :=
    (Matrix.singularValue_pos_iff P (p - 1)).mp hpos
  have hle : (rectDiagMatrix p q c).rank ≤ p := by
    simpa [P, Fintype.card_fin] using P.rank_le_card_height
  refine le_antisymm hle ?_
  have hsucc := Nat.succ_le_of_lt hlt
  omega

/-- The canonical diagonal initialization of Remark 3.3:
`W₁(0) = 0`, `W_ℓ(0) = diag(1)` for `2 ≤ ℓ ≤ H`, and `W_{H+1}(0) = diag(a)`. -/
def diagonalInitWeights (H : ℕ) (d : Fin (H + 2) → ℕ) (a : ℝ) : Weights H d :=
  fun (ℓ : Fin (H + 1)) ↦
    if (ℓ : ℕ) = 0 then 0
    else if (ℓ : ℕ) = H then rectDiagMatrix (d ℓ.succ) (d ℓ.castSucc) a
    else rectDiagMatrix (d ℓ.succ) (d ℓ.castSucc) 1

/-- Definitional expansion of `diagonalInitWeights`. -/
theorem diagonalInitWeights_def (H : ℕ) (d : Fin (H + 2) → ℕ) (a : ℝ) :
    diagonalInitWeights H d a = fun (ℓ : Fin (H + 1)) ↦
      if (ℓ : ℕ) = 0 then 0
      else if (ℓ : ℕ) = H then rectDiagMatrix (d ℓ.succ) (d ℓ.castSucc) a
      else rectDiagMatrix (d ℓ.succ) (d ℓ.castSucc) 1 := by rfl

@[simp, grind =]
theorem diagonalInitWeights_zero (H : ℕ) (d : Fin (H + 2) → ℕ) (a : ℝ) :
    diagonalInitWeights H d a 0 = 0 := by
  rw [diagonalInitWeights_def]
  simp only [Fin.val_zero, ↓reduceIte]

theorem diagonalInitWeights_last {H : ℕ} (hH : 0 < H) (d : Fin (H + 2) → ℕ) (a : ℝ) :
    diagonalInitWeights H d a (Fin.last H) =
      rectDiagMatrix (d (Fin.last H).succ) (d (Fin.last H).castSucc) a := by
  rw [diagonalInitWeights_def]
  dsimp
  simp [hH.ne']

theorem diagonalInitWeights_mid {H : ℕ} (d : Fin (H + 2) → ℕ) (a : ℝ) {ℓ : Fin (H + 1)}
    (h0 : (ℓ : ℕ) ≠ 0) (hH : (ℓ : ℕ) ≠ H) :
    diagonalInitWeights H d a ℓ = rectDiagMatrix (d ℓ.succ) (d ℓ.castSucc) 1 := by
  rw [diagonalInitWeights_def]
  simp [h0, hH]

/-- Remark 3.3: for `W₀ = diagonalInitWeights H d a`, we have
`initBeta W₀ = a ^ 2 / 4 ^ (H - 1)` (and `initRadius W₀ = 1 / 2` when `2 ≤ H`), and if
`a ^ 2 ≥ max 1 (4 ^ (H + 1) * m * (‖Y‖_F ^ 2 - ℒ̃_H) / σ_small²((X * S^H)_{*ℐ}))`, then the
unique gradient flow starting at `W₀` converges exponentially to a global minimizer. -/
theorem diagonal_init_convergence {V L : Type*} [Fintype V] [DecidableEq V] [Fintype L]
    [DecidableEq L] {H : ℕ} (hH : 0 < H) {d : Fin (H + 2) → ℕ}
    (hd : IsNonIncreasingHidden d) (X : Matrix (Fin (d 0)) V ℝ) (S : Matrix V V ℝ)
    (ι : L → V) (Y : Matrix (Fin (d (Fin.last (H + 1)))) L ℝ)
    (hm_pos : 0 < Fintype.card L * d (Fin.last (H + 1)))
    (hR_nz : 0 < smallestPosSingularValue ((X * S ^ H).submatrix id ι)) {a : ℝ}
    (ha : max 1 (4 ^ (H + 1) * ((Fintype.card L * d (Fin.last (H + 1)) : ℕ) : ℝ) *
        (Matrix.matrixFrobNorm Y ^ 2 - optimalTrainingLoss X S ι Y) /
        smallestPosSingularValue ((X * S ^ H).submatrix id ι) ^ 2) ≤ a ^ 2) :
    let W₀ : Weights H d := diagonalInitWeights H d a
    let m : ℝ := ((Fintype.card L * d (Fin.last (H + 1)) : ℕ) : ℝ)
    let R : Matrix (Fin (d 0)) L ℝ := (X * S ^ H).submatrix id ι
    let α : ℝ := (a ^ 2 / (4 : ℝ) ^ (H - 1)) / m * smallestPosSingularValue R ^ 2
    initBeta W₀ = a ^ 2 / (4 : ℝ) ^ (H - 1) ∧
    (2 ≤ H → initRadius W₀ = 1 / 2) ∧
    ∃ W : ℝ → Weights H d,
      IsGradientFlow X S ι Y W₀ W ∧
      (∀ t ≥ (0 : ℝ),
        ‖weightsVecEquiv H d (W t) - weightsVecEquiv H d W₀‖ ≤ initRadius W₀ ∧
        relativeLoss X S ι Y (W t) ≤
          Real.exp (-α * t) * relativeLoss X S ι Y W₀) ∧
      (∃ WStar : Weights H d,
        ‖weightsVecEquiv H d WStar - weightsVecEquiv H d W₀‖ ≤ initRadius W₀ ∧
        relativeLoss X S ι Y WStar = 0 ∧
        Tendsto (fun t ↦ weightsVecEquiv H d (W t)) atTop (𝓝 (weightsVecEquiv H d WStar)) ∧
        ∀ t ≥ (0 : ℝ),
          ‖weightsVecEquiv H d (W t) - weightsVecEquiv H d WStar‖ ≤
            initRadius W₀ * Real.exp (-α * t / 2)) ∧
      (∀ W' : ℝ → Weights H d, IsGradientFlow X S ι Y W₀ W' → ∀ t ≥ (0 : ℝ), W' t = W t) := by
  intro W₀ m R α
  have h1_le_a2 : 1 ≤ a ^ 2 := le_trans (le_max_left _ _) ha
  have ha_bnd : 4 ^ (H + 1) * m * (Matrix.matrixFrobNorm Y ^ 2 - optimalTrainingLoss X S ι Y) /
      smallestPosSingularValue R ^ 2 ≤ a ^ 2 := le_trans (le_max_right _ _) ha
  have ha_nz : a ≠ 0 := fun h ↦ by norm_num [h] at h1_le_a2
  have hdy : 0 < d (Fin.last (H + 1)) := Nat.pos_of_mul_pos_left hm_pos
  have hdim_layer : ∀ j : Fin H,
      0 < d j.succ.succ ∧ d j.succ.succ ≤ d j.succ.castSucc := by
    intro j
    have hdec : d j.succ.succ ≤ d j.succ.castSucc :=
      (isNonIncreasingHidden_iff_forall_le.mp hd) j.succ.castSucc j.succ.succ
        (by simp) (by simp [Fin.le_iff_val_le_val])
    have hlast : d (Fin.last (H + 1)) ≤ d j.succ.succ :=
      (isNonIncreasingHidden_iff_forall_le.mp hd) j.succ.succ (Fin.last (H + 1))
        (by simp) (Fin.le_last _)
    exact ⟨lt_of_lt_of_le hdy hlast, hdec⟩
  let j_last : Fin H := ⟨H - 1, Nat.sub_lt hH Nat.one_pos⟩
  have hj_last_eq : j_last.succ = Fin.last H := Fin.ext (by simp [j_last]; omega)
  have hlayer_sv : ∀ j : Fin H,
      IsFullRank (W₀ j.succ) ∧
        minSingularValue (W₀ j.succ) = if j = j_last then |a| else 1 := by
    intro j
    obtain ⟨hp_pos, hpq⟩ := hdim_layer j
    have hj0 : (j.succ : ℕ) ≠ 0 := by simp
    by_cases hjj : j = j_last
    · subst hjj
      have hw : W₀ j_last.succ =
          rectDiagMatrix (d j_last.succ.succ) (d j_last.succ.castSucc) a := by
        rw [hj_last_eq]
        exact diagonalInitWeights_last hH d a
      have hsv := minSingularValue_rectDiagMatrix hp_pos hpq ha_nz
      rw [← hw] at hsv
      simpa using hsv
    · have hjH : (j.succ : ℕ) ≠ H := by
        intro heq
        apply hjj
        apply Fin.ext
        change j.1 = H - 1
        have heq' : j.1 + 1 = H := by simpa using heq
        omega
      have hw : W₀ j.succ = rectDiagMatrix (d j.succ.succ) (d j.succ.castSucc) 1 :=
        diagonalInitWeights_mid d a hj0 hjH
      have hsv := minSingularValue_rectDiagMatrix hp_pos hpq one_ne_zero
      rw [← hw] at hsv
      simpa [hjj] using hsv
  have hβ : initBeta W₀ = a ^ 2 / (4 : ℝ) ^ (H - 1) := by
    rw [initBeta_def]
    have hprod : (∏ j : Fin H, minSingularValue (W₀ j.succ) ^ 2) = a ^ 2 := by
      rw [Finset.prod_eq_single j_last]
      · simp [(hlayer_sv j_last).2]
      · intro j _ hj
        simp [(hlayer_sv j).2, hj]
      · simp
    rw [hprod]
    ring
  have hr_ge : 1 / 2 ≤ initRadius W₀ := by
    rw [initRadius_def]
    split_ifs
    refine Finset.le_inf' _ _ fun j _ ↦ ?_
    rw [(hlayer_sv j).2]
    split_ifs
    · have h1_le_abs : (1 : ℝ) ≤ |a| := by
        have := Real.sqrt_le_sqrt h1_le_a2
        simpa [Real.sqrt_sq_eq_abs] using this
      linarith
    · norm_num
  have hr_two : 2 ≤ H → initRadius W₀ = 1 / 2 := by
    intro hH2
    refine le_antisymm ?_ hr_ge
    let j0 : Fin H := ⟨0, hH⟩
    have hj0_ne : j0 ≠ j_last := by
      intro h
      have h01 := congrArg Fin.val h
      change 0 = H - 1 at h01
      omega
    have hle := initRadius_le_half_minSingularValue hH W₀ j0
    simpa [(hlayer_sv j0).2, hj0_ne] using hle
  have hW₀_prod0 : weightProduct W₀ = 0 := by
    rw [weightProduct_eq_suffix_mul_mul_prefix W₀ 0]
    have h0 : W₀ 0 = 0 := diagonalInitWeights_zero H d a
    rw [h0, Matrix.mul_zero, Matrix.zero_mul]
  have hW₀_loss : trainingLoss X S ι Y W₀ = Matrix.matrixFrobNorm Y ^ 2 / m := by
    rw [trainingLoss_def, submatrix_linearGNN, hW₀_prod0, Matrix.zero_mul, zero_sub,
      Matrix.matrixFrobNorm_neg]
  have hm_ge1 : (1 : ℝ) ≤ m := by
    dsimp [m]
    exact_mod_cast hm_pos
  have hrel_le : relativeLoss X S ι Y W₀ ≤
      Matrix.matrixFrobNorm Y ^ 2 - optimalTrainingLoss X S ι Y := by
    rw [relativeLoss_def, hW₀_loss]
    have hdiv : Matrix.matrixFrobNorm Y ^ 2 / m ≤ Matrix.matrixFrobNorm Y ^ 2 :=
      div_le_self (sq_nonneg _) hm_ge1
    linarith
  have hm_pos' : 0 < m := Nat.cast_pos.mpr hm_pos
  have hR_ne : smallestPosSingularValue R ≠ 0 := hR_nz.ne'
  have hsuff : 4 * relativeLoss X S ι Y W₀ ≤
      initRadius W₀ ^ 2 * (initBeta W₀ / m * smallestPosSingularValue R ^ 2) := by
    have h1 : 4 * (Matrix.matrixFrobNorm Y ^ 2 - optimalTrainingLoss X S ι Y) ≤
        a ^ 2 * smallestPosSingularValue R ^ 2 / ((4 : ℝ) ^ H * m) := by
      have hmul := mul_le_mul_of_nonneg_right ha_bnd
        (by positivity : 0 ≤ smallestPosSingularValue R ^ 2 / ((4 : ℝ) ^ H * m))
      have hlhs : 4 ^ (H + 1) * m * (Matrix.matrixFrobNorm Y ^ 2 - optimalTrainingLoss X S ι Y) /
          smallestPosSingularValue R ^ 2 * (smallestPosSingularValue R ^ 2 / ((4 : ℝ) ^ H * m)) =
          4 * (Matrix.matrixFrobNorm Y ^ 2 - optimalTrainingLoss X S ι Y) := by
        rw [pow_succ]
        field_simp [hm_pos'.ne', hR_ne]
      rw [hlhs] at hmul
      calc 4 * (Matrix.matrixFrobNorm Y ^ 2 - optimalTrainingLoss X S ι Y)
          ≤ a ^ 2 * (smallestPosSingularValue R ^ 2 / ((4 : ℝ) ^ H * m)) := hmul
        _ = a ^ 2 * smallestPosSingularValue R ^ 2 / ((4 : ℝ) ^ H * m) := by ring
    have h2 : a ^ 2 * smallestPosSingularValue R ^ 2 / ((4 : ℝ) ^ H * m) =
        (1 / 4 : ℝ) * ((a ^ 2 / (4 : ℝ) ^ (H - 1)) / m * smallestPosSingularValue R ^ 2) := by
      have hpow4 : (4 : ℝ) ^ H = 4 ^ (H - 1) * 4 := by
        rw [← pow_succ, Nat.sub_add_cancel hH]
      rw [hpow4]
      ring
    have h3 : (1 / 4 : ℝ) ≤ initRadius W₀ ^ 2 := by nlinarith
    have h4 : (1 / 4 : ℝ) * (initBeta W₀ / m * smallestPosSingularValue R ^ 2) ≤
        initRadius W₀ ^ 2 * (initBeta W₀ / m * smallestPosSingularValue R ^ 2) :=
      mul_le_mul_of_nonneg_right h3 (by rw [hβ]; positivity)
    calc 4 * relativeLoss X S ι Y W₀
        ≤ 4 * (Matrix.matrixFrobNorm Y ^ 2 - optimalTrainingLoss X S ι Y) := by linarith
      _ ≤ a ^ 2 * smallestPosSingularValue R ^ 2 / ((4 : ℝ) ^ H * m) := h1
      _ = (1 / 4 : ℝ) * (initBeta W₀ / m * smallestPosSingularValue R ^ 2) := by
          rw [h2, hβ]
      _ ≤ initRadius W₀ ^ 2 * (initBeta W₀ / m * smallestPosSingularValue R ^ 2) := h4
  have hconv := gradientFlow_convergence hH hd X S ι Y hm_pos hR_nz
    (fun j ↦ (hlayer_sv j).1) hsuff
  rw [hβ] at hconv
  exact ⟨hβ, hr_two, hconv⟩

end DiagonalInit

/-! ### 5. Remark 3.4 & Rank-Deficient Graph-Shift Witness -/

section Witness

/-- Remark 3.4 and intended-domain joint-satisfiability witness: on a connected 3-node path graph
with adjacency shift operator `S = G.adjMatrix ℝ`, 2 layers (`d = ![3, 2, 2, 1]`), labeled node
subset `ι = ![1, 2]`, and non-realizable labels `Y = ![![1, 1]]`, the feature-shift submatrix
`R = (X * S ^ 2).submatrix id ι` is genuinely rank-deficient (`rank = 1 < 2`, `¬ IsFullRank R`)
with `smallestPosSingularValue R = 2 > 0`, `optimalTrainingLoss X S ι Y = 1 / 2 > 0`, and
`W₀ = diagonalInitWeights 2 d 8` yields a unique global gradient flow converging exponentially at
rate `α = 32` to a global minimizer. -/
theorem gradientFlow_rankDeficient_shift_witness :
    ∃ (G : SimpleGraph (Fin 3)) (_ : DecidableRel G.Adj)
      (S : Matrix (Fin 3) (Fin 3) ℝ) (d : Fin 4 → ℕ)
      (X : Matrix (Fin (d 0)) (Fin 3) ℝ) (ι : Fin 2 → Fin 3)
      (Y : Matrix (Fin (d (Fin.last 3))) (Fin 2) ℝ) (W₀ : Weights 2 d),
      G.Adj 0 1 ∧ G.Adj 1 2 ∧
      IsGraphShiftOperator G S ∧
      d = ![3, 2, 2, 1] ∧
      IsNonIncreasingHidden d ∧
      ¬ IsFullRank ((X * S ^ 2).submatrix id ι) ∧
      smallestPosSingularValue ((X * S ^ 2).submatrix id ι) = 2 ∧
      optimalTrainingLoss X S ι Y = 1 / 2 ∧
      relativeLoss X S ι Y W₀ = 1 / 2 ∧
      initBeta W₀ = 16 ∧ initRadius W₀ = 1 / 2 ∧
      ∃ W : ℝ → Weights 2 d,
        IsGradientFlow X S ι Y W₀ W ∧
        (∀ t ≥ (0 : ℝ),
          ‖weightsVecEquiv 2 d (W t) - weightsVecEquiv 2 d W₀‖ ≤ 1 / 2 ∧
          relativeLoss X S ι Y (W t) ≤
            Real.exp (-32 * t) * relativeLoss X S ι Y W₀) ∧
        (∃ WStar : Weights 2 d,
          ‖weightsVecEquiv 2 d WStar - weightsVecEquiv 2 d W₀‖ ≤ 1 / 2 ∧
          relativeLoss X S ι Y WStar = 0 ∧
          Tendsto (fun t ↦ weightsVecEquiv 2 d (W t)) atTop (𝓝 (weightsVecEquiv 2 d WStar)) ∧
          ∀ t ≥ (0 : ℝ),
            ‖weightsVecEquiv 2 d (W t) - weightsVecEquiv 2 d WStar‖ ≤
              (1 / 2) * Real.exp (-32 * t / 2)) ∧
        (∀ W' : ℝ → Weights 2 d, IsGradientFlow X S ι Y W₀ W' → ∀ t ≥ (0 : ℝ), W' t = W t) := by
  let G : SimpleGraph (Fin 3) :=
    { Adj := fun i j ↦ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1)
      symm := ⟨fun i j h ↦ by
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp⟩
      loopless := ⟨fun i h ↦ by
        rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> cases h⟩ }
  let instDec : DecidableRel G.Adj := fun _ _ ↦ inferInstance
  let S : Matrix (Fin 3) (Fin 3) ℝ := G.adjMatrix ℝ
  let d : Fin 4 → ℕ := ![3, 2, 2, 1]
  let X : Matrix (Fin (d 0)) (Fin 3) ℝ := ![![0, 1, 0], ![0, 0, 0], ![0, 0, 0]]
  let ι : Fin 2 → Fin 3 := ![1, 2]
  let Y : Matrix (Fin (d (Fin.last 3))) (Fin 2) ℝ := ![![1, 1]]
  let W₀ : Weights 2 d := diagonalInitWeights 2 d 8
  have hG01 : G.Adj 0 1 := Or.inl ⟨rfl, rfl⟩
  have hG12 : G.Adj 1 2 := Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
  have hS_shift : IsGraphShiftOperator G S := isGraphShiftOperator_adjMatrix G
  have hd : IsNonIncreasingHidden d := by
    rw [isNonIncreasingHidden_iff]
    intro ℓ
    fin_cases ℓ <;> decide
  have hd0 : d 0 = 3 := rfl
  have hd3 : d (Fin.last 3) = 1 := rfl
  let R : Matrix (Fin (d 0)) (Fin 2) ℝ := (X * S ^ 2).submatrix id ι
  have hR_entry : ∀ (i : Fin (d 0)) (j : Fin 2),
      R i j = if (i : ℕ) = 0 ∧ (j : ℕ) = 0 then 2 else 0 := by
    intro i j
    dsimp only [R]
    rw [Matrix.submatrix_apply, id_eq, sq, Matrix.mul_apply, Fin.sum_univ_three]
    simp only [Matrix.mul_apply, Fin.sum_univ_three]
    revert i; dsimp only [d]; intro i
    fin_cases i <;> fin_cases j <;>
      simp [X, S, G, ι, SimpleGraph.adjMatrix_apply]
    norm_num
  have hs3 : ∀ f : Fin (d 0) → ℝ, (∑ k : Fin (d 0), f k) =
      f ⟨0, by rw [hd0]; decide⟩ + f ⟨1, by rw [hd0]; decide⟩ +
        f ⟨2, by rw [hd0]; decide⟩ := by
    intro f
    have heq : (∑ k : Fin (d 0), f k) = ∑ k : Fin 3, f ⟨k.1, by rw [hd0]; exact k.2⟩ :=
      Fintype.sum_equiv (Fin.castOrderIso hd0).toEquiv _ _ fun _ ↦ rfl
    rw [heq, Fin.sum_univ_three]
    rfl
  have hR_sv : R.singularValue 0 = 2 ∧ R.singularValue 1 = 0 := by
    let e := EuclideanSpace.basisFun (Fin 2) ℝ
    let μ : Fin 2 → ℝ := ![4, 0]
    have hanti : Antitone μ := fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp_all [μ]
    have hgram : Rᵀ * R = Matrix.diagonal μ := by
      ext i j
      rw [Matrix.mul_apply, hs3]
      simp only [Matrix.transpose_apply, hR_entry]
      fin_cases i <;> fin_cases j <;> simp [μ]
      norm_num
    have heig : ∀ i : Fin 2,
        (LinearMap.adjoint R.toEuclideanLin ∘ₗ R.toEuclideanLin) (e i) = (μ i : ℝ) • e i := by
      intro i
      have hadj : LinearMap.adjoint R.toEuclideanLin = Rᵀ.toEuclideanLin := by
        have hconj : Rᵀ = Rᴴ := by ext a b; simp [Matrix.conjTranspose_apply]
        rw [hconj, Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
      have hcomp : Rᵀ.toEuclideanLin ∘ₗ R.toEuclideanLin = (Rᵀ * R).toEuclideanLin := by
        ext x a
        change (Rᵀ *ᵥ (R *ᵥ x.ofLp)) a = ((Rᵀ * R) *ᵥ x.ofLp) a
        rw [Matrix.mulVec_mulVec]
      rw [hadj, hcomp, hgram]
      ext a
      change (Matrix.diagonal μ *ᵥ (e i).ofLp) a = ((μ i) • (e i)).ofLp a
      rw [Matrix.mulVec_diagonal, PiLp.smul_apply, smul_eq_mul]
      by_cases ha : a = i
      · subst ha; simp
      · have h0 : (e i).ofLp a = 0 := by simp [e, ha]
        simp [h0]
    have h0 :=
      R.toEuclideanLin.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis e hanti heig 0
    have h1 :=
      R.toEuclideanLin.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis e hanti heig 1
    simp only [Fin.val_zero, Fin.val_one, μ, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    have h0' : R.singularValue 0 = 2 := by
      have hnn := R.singularValue_nonneg 0
      change R.singularValue 0 ^ 2 = 4 at h0
      nlinarith
    have h1' : R.singularValue 1 = 0 := by
      change R.singularValue 1 ^ 2 = 0 at h1
      nlinarith
    exact ⟨h0', h1'⟩
  have hR_rank : R.rank = 1 := by
    have hgt : 0 < R.rank := (R.singularValue_pos_iff 0).mp (by linarith [hR_sv.1])
    have hle : R.rank ≤ 1 := (R.singularValue_eq_zero_iff 1).mp hR_sv.2
    omega
  have hR_not_full : ¬ IsFullRank R := by
    rw [isFullRank_iff, hR_rank, Fintype.card_fin, Fintype.card_fin, hd0]
    decide
  have hR_sgs : smallestPosSingularValue R = 2 := by
    rw [smallestPosSingularValue_def, hR_rank]
    simp [hR_sv.1]
  have hm_pos : 0 < Fintype.card (Fin 2) * d (Fin.last 3) := by
    rw [Fintype.card_fin, hd3]
    decide
  have hR_nz : 0 < smallestPosSingularValue R := by rw [hR_sgs]; norm_num
  have hm2 : ((Fintype.card (Fin 2) * d (Fin.last 3) : ℕ) : ℝ) = 2 := by
    rw [Fintype.card_fin, hd3]
    norm_num
  have : NeZero (d 0) := ⟨by rw [hd0]; decide⟩
  have : NeZero (d (Fin.last 3)) := ⟨by rw [hd3]; decide⟩
  have : NeZero (d (Fin.last (2 + 1))) := ⟨by
    change d (Fin.last 3) ≠ 0
    rw [hd3]
    decide⟩
  have hsum1 : ∀ f : Fin (d (Fin.last 3)) → ℝ, (∑ i, f i) = f 0 := fun f ↦
    Finset.sum_eq_single (0 : Fin (d (Fin.last 3)))
      (fun i _ hi ↦ False.elim (hi (Fin.ext (by
        have hi1 : (i : ℕ) < 1 := i.isLt.trans_eq hd3
        have h0 : ((0 : Fin (d (Fin.last 3))) : ℕ) = 0 := Fin.val_zero _
        omega))))
      (fun h ↦ False.elim (h (Finset.mem_univ _)))
  have hloss_ge : ∀ W : Weights 2 d, 1 / 2 ≤ trainingLoss X S ι Y W := by
    intro W
    rw [trainingLoss_def, submatrix_linearGNN, hm2]
    change 1 / 2 ≤ Matrix.matrixFrobNorm (weightProduct W * R - Y) ^ 2 / 2
    have hcol1 : (weightProduct W * R - Y) 0 1 = -1 := by
      rw [Matrix.sub_apply, Matrix.mul_apply]
      have h0 : ∑ k : Fin (d 0), weightProduct W 0 k * R k 1 = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by rw [hR_entry k 1]; simp
      have hy01 : Y 0 1 = 1 := rfl
      rw [h0, hy01, zero_sub]
    have hsq_ge : 1 ≤ Matrix.matrixFrobNorm (weightProduct W * R - Y) ^ 2 := by
      rw [Matrix.matrixFrobNorm_sq]
      have hstep1 : ‖(weightProduct W * R - Y) 0 1‖ ^ 2 ≤
          ∑ j : Fin 2, ‖(weightProduct W * R - Y) 0 j‖ ^ 2 :=
        Finset.single_le_sum (f := fun j : Fin 2 ↦ ‖(weightProduct W * R - Y) 0 j‖ ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ (1 : Fin 2))
      have hstep2 : (∑ j : Fin 2, ‖(weightProduct W * R - Y) 0 j‖ ^ 2) ≤
          ∑ i : Fin (d (Fin.last (2 + 1))), ∑ j : Fin 2, ‖(weightProduct W * R - Y) i j‖ ^ 2 :=
        Finset.single_le_sum
          (f := fun i : Fin (d (Fin.last (2 + 1))) ↦
            ∑ j : Fin 2, ‖(weightProduct W * R - Y) i j‖ ^ 2)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          (Finset.mem_univ (0 : Fin (d (Fin.last (2 + 1)))))
      have hnorm1 : ‖(weightProduct W * R - Y) 0 1‖ ^ 2 = (1 : ℝ) := by simp [hcol1]
      exact hnorm1 ▸ hstep1.trans hstep2
    linarith
  have hW_test : ∃ W1 : Weights 2 d, trainingLoss X S ι Y W1 = 1 / 2 := by
    let W1 : Weights 2 d := fun ℓ ↦ Matrix.of fun i j ↦
      if (i : ℕ) = 0 ∧ (j : ℕ) = 0 then
        if (ℓ : ℕ) = 0 then (1 / 2 : ℝ) else 1
      else 0
    refine ⟨W1, ?_⟩
    rw [trainingLoss_def, submatrix_linearGNN, hm2]
    change Matrix.matrixFrobNorm (weightProduct W1 * R - Y) ^ 2 / 2 = 1 / 2
    have hprod_entry : ∀ (i : Fin (d (Fin.last 3))) (j : Fin (d 0)),
        weightProduct W1 i j = if (j : ℕ) = 0 then (1 / 2 : ℝ) else 0 := by
      have h0 : ∀ (a : Fin (d (0 : Fin 3).castSucc)) (b : Fin (d 0)),
          prefixWeightProduct W1 (0 : Fin 3).castSucc a b =
            if (b : ℕ) = (a : ℕ) then (1 : ℝ) else 0 := by
        intro a b
        have hpz : prefixWeightProduct W1 0 = 1 := prefixWeightProduct_zero W1
        have h1 : ∀ x y : Fin (d 0), (1 : Matrix (Fin (d 0)) (Fin (d 0)) ℝ) x y =
            if (y : ℕ) = (x : ℕ) then (1 : ℝ) else 0 := fun x y ↦ by
          simp [Matrix.one_apply, Fin.ext_iff, eq_comm]
        exact (congrFun (congrFun hpz a) b).trans (h1 a b)
      have hL1 : ∀ (a : Fin (d (0 : Fin 3).succ)) (b : Fin (d 0)),
          prefixWeightProduct W1 (0 : Fin 3).succ a b =
            if (a : ℕ) = 0 ∧ (b : ℕ) = 0 then (1 / 2 : ℝ) else 0 := by
        intro a b
        rw [prefixWeightProduct_succ, Matrix.mul_apply]
        have hs0 : ∀ f : Fin (d (0 : Fin 3).castSucc) → ℝ,
            (∑ k, f k) = f ⟨0, by change 0 < 3; decide⟩ +
              f ⟨1, by change 1 < 3; decide⟩ + f ⟨2, by change 2 < 3; decide⟩ := fun f ↦
          hs3 f
        rw [hs0]
        have hℓ0 : ((0 : Fin 3) : ℕ) = 0 := rfl
        simp only [W1, Matrix.of_apply, h0, hℓ0, ↓reduceIte]
        by_cases ha0 : (a : ℕ) = 0 <;> by_cases hb0 : (b : ℕ) = 0 <;>
          simp [ha0, hb0]
      have hs2 : ∀ (n : ℕ) (hn : n = 2) (f : Fin n → ℝ),
          (∑ k : Fin n, f k) = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ := by
        intro n hn f; subst hn; exact Fin.sum_univ_two f
      have hL2 : ∀ (a : Fin (d (1 : Fin 3).succ)) (b : Fin (d 0)),
          prefixWeightProduct W1 (1 : Fin 3).succ a b =
            if (a : ℕ) = 0 ∧ (b : ℕ) = 0 then (1 / 2 : ℝ) else 0 := by
        intro a b
        rw [prefixWeightProduct_succ, Matrix.mul_apply, hs2 (d (1 : Fin 3).castSucc) rfl]
        have hL1' : ∀ k b, prefixWeightProduct W1 (1 : Fin 3).castSucc k b =
            if (k : ℕ) = 0 ∧ (b : ℕ) = 0 then (1 / 2 : ℝ) else 0 := fun k b ↦ hL1 k b
        have hℓ1 : ((1 : Fin 3) : ℕ) = 1 := rfl
        simp only [W1, Matrix.of_apply, hL1', hℓ1]
        by_cases ha0 : (a : ℕ) = 0 <;> by_cases hb0 : (b : ℕ) = 0 <;>
          simp [ha0, hb0]
      have hL3 : ∀ (a : Fin (d (2 : Fin 3).succ)) (b : Fin (d 0)),
          prefixWeightProduct W1 (2 : Fin 3).succ a b =
            if (b : ℕ) = 0 then (1 / 2 : ℝ) else 0 := by
        intro a b
        rw [prefixWeightProduct_succ, Matrix.mul_apply, hs2 (d (2 : Fin 3).castSucc) rfl]
        have hL2' : ∀ k b, prefixWeightProduct W1 (2 : Fin 3).castSucc k b =
            if (k : ℕ) = 0 ∧ (b : ℕ) = 0 then (1 / 2 : ℝ) else 0 := fun k b ↦ hL2 k b
        have ha0 : (a : ℕ) = 0 := by
          have ha1 : (a : ℕ) < 1 := a.isLt.trans_eq hd3
          omega
        have hℓ2 : ((2 : Fin 3) : ℕ) = 2 := rfl
        simp only [W1, Matrix.of_apply, hL2', ha0, hℓ2]
        by_cases hb0 : (b : ℕ) = 0 <;> simp [hb0]
      intro i j
      rw [weightProduct_def]
      exact hL3 i j
    have hnorm : Matrix.matrixFrobNorm (weightProduct W1 * R - Y) ^ 2 = 1 := by
      rw [Matrix.matrixFrobNorm_sq, hsum1, Fin.sum_univ_two]
      have hm00 : (weightProduct W1 * R - Y) 0 0 = 0 := by
        rw [Matrix.sub_apply, Matrix.mul_apply, hs3]
        simp only [hprod_entry, hR_entry, Fin.val_zero]
        have hy00 : Y 0 0 = 1 := rfl
        rw [hy00]
        norm_num
      have hm01 : (weightProduct W1 * R - Y) 0 1 = -1 := by
        rw [Matrix.sub_apply, Matrix.mul_apply]
        have h0 : ∑ k : Fin (d 0), weightProduct W1 0 k * R k 1 = 0 :=
          Finset.sum_eq_zero fun k _ ↦ by rw [hR_entry k 1]; simp
        have hy01 : Y 0 1 = 1 := rfl
        rw [h0, hy01]
        norm_num
      rw [hm00, hm01]
      norm_num
    rw [hnorm]
  have hopt : optimalTrainingLoss X S ι Y = 1 / 2 := by
    apply le_antisymm
    · obtain ⟨W1, hW1⟩ := hW_test
      exact (optimalTrainingLoss_le X S ι Y W1).trans_eq hW1
    · rw [optimalTrainingLoss_def]
      exact le_ciInf hloss_ge
  have hY_norm : Matrix.matrixFrobNorm Y ^ 2 = 2 := by
    rw [Matrix.matrixFrobNorm_sq, hsum1, Fin.sum_univ_two]
    have hy00 : Y 0 0 = 1 := rfl
    have hy01 : Y 0 1 = 1 := rfl
    rw [hy00, hy01]
    norm_num
  have hW₀_loss : trainingLoss X S ι Y W₀ = 1 := by
    rw [trainingLoss_def, submatrix_linearGNN]
    have hprod0 : weightProduct W₀ = 0 := by
      rw [weightProduct_eq_suffix_mul_mul_prefix W₀ 0]
      have h0 : W₀ 0 = 0 := diagonalInitWeights_zero 2 d 8
      rw [h0, Matrix.mul_zero, Matrix.zero_mul]
    rw [hprod0, Matrix.zero_mul, zero_sub, Matrix.matrixFrobNorm_neg, hY_norm, hm2]
    norm_num
  have hrel₀ : relativeLoss X S ι Y W₀ = 1 / 2 := by
    rw [relativeLoss_def, hW₀_loss, hopt]
    norm_num
  have ha : max 1 (4 ^ (2 + 1) * ((Fintype.card (Fin 2) * d (Fin.last 3) : ℕ) : ℝ) *
      (Matrix.matrixFrobNorm Y ^ 2 - optimalTrainingLoss X S ι Y) /
      smallestPosSingularValue R ^ 2) ≤ (8 : ℝ) ^ 2 := by
    rw [hY_norm, hopt, hR_sgs, hm2]
    norm_num
  obtain ⟨hβ, hr_two, W, hgf, hbound, ⟨WStar, hWStar_mem, hWStar_opt, hWStar_tend, hWStar_dist⟩,
      huniq⟩ :=
    diagonal_init_convergence (H := 2) (by decide) hd X S ι Y hm_pos hR_nz ha
  have hβ16 : initBeta W₀ = 16 := by
    rw [hβ]
    norm_num
  have hr_half : initRadius W₀ = 1 / 2 := hr_two (by decide)
  have hα32 : (8 ^ 2 / (4 : ℝ) ^ (2 - 1)) /
      ((Fintype.card (Fin 2) * d (Fin.last (2 + 1)) : ℕ) : ℝ) *
      smallestPosSingularValue ((X * S ^ 2).submatrix id ι) ^ 2 = 32 := by
    change (8 ^ 2 / (4 : ℝ) ^ (2 - 1)) /
      ((Fintype.card (Fin 2) * d (Fin.last 3) : ℕ) : ℝ) *
      smallestPosSingularValue R ^ 2 = 32
    rw [hm2, hR_sgs]
    norm_num
  change IsGradientFlow X S ι Y W₀ W at hgf
  change ∀ t ≥ (0 : ℝ),
      ‖weightsVecEquiv 2 d (W t) - weightsVecEquiv 2 d W₀‖ ≤ initRadius W₀ ∧
      relativeLoss X S ι Y (W t) ≤
        Real.exp (-((8 ^ 2 / (4 : ℝ) ^ (2 - 1)) /
          ((Fintype.card (Fin 2) * d (Fin.last (2 + 1)) : ℕ) : ℝ) *
          smallestPosSingularValue ((X * S ^ 2).submatrix id ι) ^ 2) * t) *
        relativeLoss X S ι Y W₀ at hbound
  change ‖weightsVecEquiv 2 d WStar - weightsVecEquiv 2 d W₀‖ ≤ initRadius W₀ at hWStar_mem
  change ∀ t ≥ (0 : ℝ),
      ‖weightsVecEquiv 2 d (W t) - weightsVecEquiv 2 d WStar‖ ≤
        initRadius W₀ * Real.exp (-((8 ^ 2 / (4 : ℝ) ^ (2 - 1)) /
          ((Fintype.card (Fin 2) * d (Fin.last (2 + 1)) : ℕ) : ℝ) *
          smallestPosSingularValue ((X * S ^ 2).submatrix id ι) ^ 2) * t / 2) at hWStar_dist
  change ∀ W' : ℝ → Weights 2 d, IsGradientFlow X S ι Y W₀ W' → ∀ t ≥ (0 : ℝ), W' t = W t at huniq
  refine ⟨G, instDec, S, d, X, ι, Y, W₀, hG01, hG12, hS_shift, rfl, hd, hR_not_full, hR_sgs,
    hopt, hrel₀, hβ16, hr_half, W, hgf, ?_, ⟨WStar, ?_, hWStar_opt, hWStar_tend, ?_⟩, huniq⟩
  · intro t ht
    obtain ⟨hb1, hb2⟩ := hbound t ht
    rw [hr_half] at hb1
    rw [hα32] at hb2
    exact ⟨hb1, hb2⟩
  · rwa [hr_half] at hWStar_mem
  · intro t ht
    have hd1 := hWStar_dist t ht
    rwa [hr_half, hα32] at hd1

end Witness

end Papers.arxiv_2501_14440
