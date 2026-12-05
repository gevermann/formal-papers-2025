module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Panagiotis Rousseas, Dimitra Panagou,
   "Feasibility Evaluation of Quadratic Programs for Constrained Control", arXiv:2502.12005v2,
   https://arxiv.org/abs/2502.12005v2. Original paper copyright (c) 2025 Panagiotis Rousseas,
   Dimitra Panagou, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.NonlinearProgramming.QuadraticProgram
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Order

import PaperLib.Optimization.IntegerProgramming.Basic
import PaperLib.Optimization.NonlinearProgramming.QuadraticAttainment

/-!
# Primal-Dual Quadratic Programming and Nullspace LP Feasibility Characterization

This module formalizes the primal quadratic program formulation, hard-constraint subsets,
augmented Lagrangian min-max duality, matrix-square-root dual objective, KKT multiplier properties,
the nullspace linear program characterization of QP feasibility, and the classical slack-variable
Phase-1 linear program comparison from `arXiv:2502.12005v2` under standard Lean axioms.

## Main declarations

- **Primal QP and hard-constraint subsets**: `primalCost`, `primalCost_eq_qpObj`,
  `IsPrimalFeasible`, `primalFeasibleSet`, `IsPrimalMinimizer`, `existsUnique_isPrimalMinimizer`,
  `exists_isPrimalMinimizer_iff_nonempty`, `eq_of_isPrimalMinimizer`, `hardFeasibleSet`,
  `hardFeasibleSet_eq_primalFeasibleSet`, `hardFeasibleSet_eq_primalFeasibleSet_submatrix`,
  `primalFeasibleSet_subset_hardFeasibleSet`.
- **Augmented Lagrangian, KKT stationarity, and matrix-square-root dual cost**: `augmentedCost`,
  `isPrimalFeasible_iff_bddAbove_augmentedCost`, `isGreatest_augmentedCost_of_isPrimalFeasible`,
  `stationaryPrimal`, `stationary_kkt_iff`, `augmentedCost_eq_stationaryPrimal_add_quad`,
  `isMinOn_augmentedCost_univ_stationaryPrimal`,
  `isMinOn_augmentedCost_univ_iff_eq_stationaryPrimal`, `dualCost`, `reducedDualObj`,
  `norm_sq_sqrt_inv_mulVec`, `dualCost_eq_reducedDualObj_sub`, `dualCost_le_primalCost`,
  `exists_dualOpt_eq_primalCost_of_isPrimalMinimizer`.
- **Unconstrained minimizer and KKT multiplier sign properties**: `unconstrainedMin`,
  `exists_kkt_multipliers_of_isPrimalMinimizer`, `exists_lm_property_unconstrained_of_inv_ortho`,
  `exists_lm_property_unconstrained_of_le_one`, `exists_counterexample_lm_property_unconstrained`.
- **Nullspace dual LP feasibility criterion and Phase-1 slack LP**: `nullCone`, `dualLpObj`,
  `dualCost_eq_dualLpObj_on_nullCone`, `bddAbove_dualLpObj_nullCone_iff_forall_nonpos`,
  `bddAbove_dualLpObj_nullCone_iff_exists_isMaxOn`,
  `bddAbove_dualCost_nullCone_iff_bddAbove_dualLpObj`, `primalFeasible_iff_bddAbove_dualLp`,
  `exists_isPrimalMinimizer_iff_bddAbove_dualLp`,
  `exists_isPrimalMinimizer_iff_exists_isMaxOn_dualLp`, `IsPhaseOneFeasible`,
  `exists_isPhaseOneFeasible`, `primalFeasible_iff_phaseOne_opt_zero`.

## Source correspondence (`arXiv:2502.12005v2`)

- Section II, Equation `(1)`: `primalCost`, `IsPrimalFeasible`, `primalFeasibleSet`,
  `IsPrimalMinimizer`, `existsUnique_isPrimalMinimizer`, `exists_isPrimalMinimizer_iff_nonempty`.
- Section II, Assumption 1: `hardFeasibleSet`, `hardFeasibleSet_eq_primalFeasibleSet`,
  `hardFeasibleSet_eq_primalFeasibleSet_submatrix`, `primalFeasibleSet_subset_hardFeasibleSet`.
- Section III-A, Equations `(2)` and `(3)`: `augmentedCost`,
  `isPrimalFeasible_iff_bddAbove_augmentedCost`, `isGreatest_augmentedCost_of_isPrimalFeasible`,
  `dualCost`, `dualCost_le_primalCost`, `exists_dualOpt_eq_primalCost_of_isPrimalMinimizer`.
- Section III-A, Equations `(4)` and `(3*)`: `stationaryPrimal`, `stationary_kkt_iff`,
  `augmentedCost_eq_stationaryPrimal_add_quad`, `reducedDualObj`, `norm_sq_sqrt_inv_mulVec`,
  `dualCost_eq_reducedDualObj_sub`.
- Section III-A, Equation `(5)`: `unconstrainedMin`, `exists_kkt_multipliers_of_isPrimalMinimizer`,
  `exists_lm_property_unconstrained_of_inv_ortho`, `exists_lm_property_unconstrained_of_le_one`,
  `exists_counterexample_lm_property_unconstrained`.
- Section III-A, Theorem 1 and Equation `(6)`: `nullCone`, `dualLpObj`,
  `dualCost_eq_dualLpObj_on_nullCone`, `primalFeasible_iff_bddAbove_dualLp`,
  `exists_isPrimalMinimizer_iff_bddAbove_dualLp`,
  `exists_isPrimalMinimizer_iff_exists_isMaxOn_dualLp`.
- Section III-B, Remark 6 and Equation `(12)`: `IsPhaseOneFeasible`, `exists_isPhaseOneFeasible`,
  `primalFeasible_iff_exists_isPhaseOneFeasible_zero`, `primalFeasible_iff_phaseOne_opt_zero`,
  `phaseOne_opt_zero_iff_bddAbove_dualLp`.

## Formalization notes

In `arXiv:2502.12005v2` (Section III-A, Equation `(5)`), the Lagrange multiplier sign rule is
written at $u^\star_{\mathrm{unc}} = -\tfrac{1}{2}H^{-1}F$. KKT complementary slackness holds
unconditionally at $u^\star$ (`exists_kkt_multipliers_of_isPrimalMinimizer`), and the unconstrained
test holds when columns of $A$ are $H^{-1}$-orthogonal
(`exists_lm_property_unconstrained_of_inv_ortho`, `C ≤ 1`), whereas coupled constraints ($C \ge 2$)
admit counterexamples in both directions (`exists_counterexample_lm_property_unconstrained`);
Theorem 1 (Equation `(6)`) is unaffected.
-/

@[expose] public section

open Matrix Set
open scoped BigOperators InnerProductSpace MatrixOrder

namespace Papers.arxiv_2502_12005

/-! ### Section II: Primal Quadratic Program and Hard Constraints -/

section PrimalQP

private lemma isSymm_of_posSemidef {m : ℕ} {H : Matrix (Fin m) (Fin m) ℝ} (hH : H.PosSemidef) :
    H.IsSymm := by
  ext i j; simpa [Matrix.conjTranspose] using congr_fun (congr_fun hH.isHermitian.eq i) j

private lemma dotProduct_mulVec_comm_of_isSymm {m : ℕ} {H : Matrix (Fin m) (Fin m) ℝ}
    (hH : H.IsSymm) (x y : Fin m → ℝ) : x ⬝ᵥ (H *ᵥ y) = y ⬝ᵥ (H *ᵥ x) := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hH.eq, dotProduct_comm]

private lemma transpose_mulVec_dotProduct {m C : ℕ} (A : Matrix (Fin m) (Fin C) ℝ)
    (u : Fin m → ℝ) (lam : Fin C → ℝ) : (Aᵀ *ᵥ u) ⬝ᵥ lam = u ⬝ᵥ (A *ᵥ lam) := by
  rw [← vecMul_transpose, transpose_transpose, dotProduct_mulVec]

private lemma two_real_smul_eq_nsmul {m : ℕ} (H : Matrix (Fin m) (Fin m) ℝ) :
    (2 : ℝ) • H = (2 : ℕ) • H := by
  ext i j; rw [Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]

private lemma posDef_two_smul {m : ℕ} {H : Matrix (Fin m) (Fin m) ℝ} (hH : H.PosDef) :
    ((2 : ℝ) • H).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec] at hH ⊢
  refine ⟨by ext i j; simpa [Matrix.conjTranspose, mul_comm] using
      congrArg ((2 : ℝ) * ·) (congr_fun (congr_fun hH.1.eq i) j), fun x hx ↦ ?_⟩
  rw [smul_mulVec, dotProduct_smul, smul_eq_mul]; exact mul_pos zero_lt_two (hH.2 hx)

/-- Primal quadratic objective $\omega(u) = u^\top H u + F^\top u$. -/
noncomputable def primalCost {m : ℕ} (H : Matrix (Fin m) (Fin m) ℝ) (F u : Fin m → ℝ) : ℝ :=
  u ⬝ᵥ (H *ᵥ u) + F ⬝ᵥ u
lemma primalCost_def {m : ℕ} (H : Matrix (Fin m) (Fin m) ℝ) (F u : Fin m → ℝ) :
    primalCost H F u = u ⬝ᵥ (H *ᵥ u) + F ⬝ᵥ u := rfl
@[simp, grind =] lemma primalCost_zero {m : ℕ} (H : Matrix (Fin m) (Fin m) ℝ) (F : Fin m → ℝ) :
    primalCost H F 0 = 0 := by simp [primalCost_def]

/-- Bridge expressing `primalCost H F u` via `Optimization.qpObj ((2 : ℝ) • H) F u`. -/
theorem primalCost_eq_qpObj {m : ℕ} (H : Matrix (Fin m) (Fin m) ℝ) (F u : Fin m → ℝ) :
    primalCost H F u = Optimization.qpObj ((2 : ℝ) • H) F u := by
  rw [primalCost_def, two_real_smul_eq_nsmul,
    Optimization.dotProduct_mulVec_add_dotProduct_eq_qpObj]

/-- Exact second-order Taylor increment identity for `primalCost` when `H` is symmetric. -/
theorem primalCost_add {m : ℕ} {H : Matrix (Fin m) (Fin m) ℝ} (hH : H.IsSymm)
    (F u d : Fin m → ℝ) :
    primalCost H F (u + d) =
      primalCost H F u + ((2 : ℝ) • (H *ᵥ u) + F) ⬝ᵥ d + d ⬝ᵥ (H *ᵥ d) := by
  rw [primalCost_def, primalCost_def, mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add,
    dotProduct_add, add_dotProduct, smul_dotProduct, dotProduct_comm (H *ᵥ u) d,
    dotProduct_mulVec_comm_of_isSymm hH d u, smul_eq_mul]; ring

/-- Exact second-order difference identity for `primalCost` when `H` is symmetric. -/
theorem primalCost_sub_eq {m : ℕ} {H : Matrix (Fin m) (Fin m) ℝ} (hH : H.IsSymm)
    (F u v : Fin m → ℝ) :
    primalCost H F v - primalCost H F u =
      ((2 : ℝ) • (H *ᵥ u) + F) ⬝ᵥ (v - u) + (v - u) ⬝ᵥ (H *ᵥ (v - u)) := by
  have hv := primalCost_add hH F u (v - u); rw [add_sub_cancel] at hv; linarith

/-- Strict convexity of `primalCost H F` on `Set.univ` when `H` is positive definite. -/
theorem strictConvexOn_primalCost {m : ℕ} {H : Matrix (Fin m) (Fin m) ℝ} (hH : H.PosDef)
    (F : Fin m → ℝ) : StrictConvexOn ℝ Set.univ (primalCost H F) := by
  rw [funext (primalCost_eq_qpObj H F)]
  exact Optimization.strictConvexOn_qpObj_of_posDef (posDef_two_smul hH) F

/-- Primal feasibility predicate $A^\top u \le B$ for the inequality-constrained QP. -/
def IsPrimalFeasible {m C : ℕ} (A : Matrix (Fin m) (Fin C) ℝ) (B : Fin C → ℝ)
    (u : Fin m → ℝ) : Prop := ∀ j, (Aᵀ *ᵥ u) j ≤ B j
lemma isPrimalFeasible_def {m C : ℕ} (A : Matrix (Fin m) (Fin C) ℝ) (B : Fin C → ℝ)
    (u : Fin m → ℝ) : IsPrimalFeasible A B u = (∀ j, (Aᵀ *ᵥ u) j ≤ B j) := rfl
@[simp, grind =] lemma isPrimalFeasible_iff {m C : ℕ} {A : Matrix (Fin m) (Fin C) ℝ}
    {B : Fin C → ℝ} {u : Fin m → ℝ} : IsPrimalFeasible A B u ↔ ∀ j, (Aᵀ *ᵥ u) j ≤ B j := Iff.rfl

/-- Vector-order equivalence `IsPrimalFeasible A B u ↔ Aᵀ *ᵥ u ≤ B`. -/
theorem isPrimalFeasible_iff_le {m C : ℕ} {A : Matrix (Fin m) (Fin C) ℝ} {B : Fin C → ℝ}
    {u : Fin m → ℝ} : IsPrimalFeasible A B u ↔ Aᵀ *ᵥ u ≤ B := Iff.rfl

/-- Columnwise dot-product equivalence `IsPrimalFeasible A B u ↔ ∀ j, A.col j ⬝ᵥ u ≤ B j`. -/
theorem isPrimalFeasible_iff_col_dotProduct {m C : ℕ} {A : Matrix (Fin m) (Fin C) ℝ}
    {B : Fin C → ℝ} {u : Fin m → ℝ} :
    IsPrimalFeasible A B u ↔ ∀ j, A.col j ⬝ᵥ u ≤ B j := by
  rw [isPrimalFeasible_iff]; exact forall_congr' fun j ↦ by simp [mulVec, dotProduct]

/-- Bridge between `IsPrimalFeasible A B u` and `Optimization.IsQPFeasible Aᵀ B u`. -/
theorem isPrimalFeasible_iff_isQPFeasible {m C : ℕ} {A : Matrix (Fin m) (Fin C) ℝ}
    {B : Fin C → ℝ} {u : Fin m → ℝ} :
    IsPrimalFeasible A B u ↔ Optimization.IsQPFeasible Aᵀ B u := by
  rw [isPrimalFeasible_iff, Optimization.isQPFeasible_iff]

/-- The primal feasible polyhedron $\{u \in \mathbb{R}^m \mid A^\top u \le B\}$. -/
def primalFeasibleSet {m C : ℕ} (A : Matrix (Fin m) (Fin C) ℝ) (B : Fin C → ℝ) :
    Set (Fin m → ℝ) := {u | IsPrimalFeasible A B u}
lemma primalFeasibleSet_def {m C : ℕ} (A : Matrix (Fin m) (Fin C) ℝ) (B : Fin C → ℝ) :
    primalFeasibleSet A B = {u | IsPrimalFeasible A B u} := rfl
@[simp, grind =] lemma mem_primalFeasibleSet_iff {m C : ℕ} {A : Matrix (Fin m) (Fin C) ℝ}
    {B : Fin C → ℝ} {u : Fin m → ℝ} : u ∈ primalFeasibleSet A B ↔ IsPrimalFeasible A B u := Iff.rfl

/-- Identification of `primalFeasibleSet A B` with `Optimization.qpFeasibleSet Aᵀ B`. -/
theorem primalFeasibleSet_eq_qpFeasibleSet {m C : ℕ} (A : Matrix (Fin m) (Fin C) ℝ)
    (B : Fin C → ℝ) : primalFeasibleSet A B = Optimization.qpFeasibleSet Aᵀ B := by
  ext u; rw [mem_primalFeasibleSet_iff, Optimization.mem_qpFeasibleSet_iff,
    isPrimalFeasible_iff_isQPFeasible]

/-- Convexity of the primal feasible polyhedron `primalFeasibleSet A B`. -/
theorem convex_primalFeasibleSet {m C : ℕ} (A : Matrix (Fin m) (Fin C) ℝ) (B : Fin C → ℝ) :
    Convex ℝ (primalFeasibleSet A B) := by
  rw [primalFeasibleSet_eq_qpFeasibleSet]; exact Optimization.convex_qpFeasibleSet Aᵀ B

/-- Closedness of the primal feasible polyhedron `primalFeasibleSet A B`. -/
theorem isClosed_primalFeasibleSet {m C : ℕ} (A : Matrix (Fin m) (Fin C) ℝ) (B : Fin C → ℝ) :
    IsClosed (primalFeasibleSet A B) := by
  rw [primalFeasibleSet_eq_qpFeasibleSet]; exact Optimization.isClosed_qpFeasibleSet Aᵀ B

/-- Global primal minimizer predicate for $\min_{A^\top u \le B} (u^\top H u + F^\top u)$. -/
def IsPrimalMinimizer {m C : ℕ} (H : Matrix (Fin m) (Fin m) ℝ) (F : Fin m → ℝ)
    (A : Matrix (Fin m) (Fin C) ℝ) (B : Fin C → ℝ) (uStar : Fin m → ℝ) : Prop :=
  IsPrimalFeasible A B uStar ∧
    ∀ u, IsPrimalFeasible A B u → primalCost H F uStar ≤ primalCost H F u
lemma isPrimalMinimizer_def {m C : ℕ} (H : Matrix (Fin m) (Fin m) ℝ) (F : Fin m → ℝ)
    (A : Matrix (Fin m) (Fin C) ℝ) (B : Fin C → ℝ) (uStar : Fin m → ℝ) :
    IsPrimalMinimizer H F A B uStar =
      (IsPrimalFeasible A B uStar ∧
        ∀ u, IsPrimalFeasible A B u → primalCost H F uStar ≤ primalCost H F u) := rfl
@[simp, grind =] lemma isPrimalMinimizer_iff {m C : ℕ} {H : Matrix (Fin m) (Fin m) ℝ}
    {F : Fin m → ℝ} {A : Matrix (Fin m) (Fin C) ℝ} {B : Fin C → ℝ} {uStar : Fin m → ℝ} :
    IsPrimalMinimizer H F A B uStar ↔
      IsPrimalFeasible A B uStar ∧
        ∀ u, IsPrimalFeasible A B u → primalCost H F uStar ≤ primalCost H F u := Iff.rfl

/-- Bridge between `IsPrimalMinimizer` and `Optimization.IsQPPrimalOpt ((2 : ℝ) • H) F Aᵀ B`. -/
theorem isPrimalMinimizer_iff_isQPPrimalOpt {m C : ℕ} {H : Matrix (Fin m) (Fin m) ℝ}
    {F : Fin m → ℝ} {A : Matrix (Fin m) (Fin C) ℝ} {B : Fin C → ℝ} {uStar : Fin m → ℝ} :
    IsPrimalMinimizer H F A B uStar ↔
      Optimization.IsQPPrimalOpt ((2 : ℝ) • H) F Aᵀ B uStar := by
  rw [isPrimalMinimizer_iff, Optimization.isQPPrimalOpt_iff, isPrimalFeasible_iff_isQPFeasible]
  refine and_congr_right fun _ ↦ forall_congr' fun u ↦ ?_
  rw [isPrimalFeasible_iff_isQPFeasible, primalCost_eq_qpObj, primalCost_eq_qpObj]

/-- Uniqueness of the primal minimizer for positive definite `H`. -/
theorem eq_of_isPrimalMinimizer {m C : ℕ} {H : Matrix (Fin m) (Fin m) ℝ} {F : Fin m → ℝ}
    {A : Matrix (Fin m) (Fin C) ℝ} {B : Fin C → ℝ} {u₁ u₂ : Fin m → ℝ}
    (hH : H.PosDef) (h₁ : IsPrimalMinimizer H F A B u₁) (h₂ : IsPrimalMinimizer H F A B u₂) :
    u₁ = u₂ :=
  Optimization.eq_of_isQPPrimalOpt_of_posDef (posDef_two_smul hH)
    (isPrimalMinimizer_iff_isQPPrimalOpt.mp h₁) (isPrimalMinimizer_iff_isQPPrimalOpt.mp h₂)

/-- Existence and uniqueness of the global primal minimizer when `H` is positive definite and the
primal feasible set is nonempty. -/
theorem existsUnique_isPrimalMinimizer {m C : ℕ} {H : Matrix (Fin m) (Fin m) ℝ} (hH : H.PosDef)
    (F : Fin m → ℝ) (A : Matrix (Fin m) (Fin C) ℝ) (B : Fin C → ℝ)
    (hfeas : (primalFeasibleSet A B).Nonempty) : ∃! uStar, IsPrimalMinimizer H F A B uStar := by
  obtain ⟨u₀, hu₀⟩ := hfeas
  obtain ⟨uStar, huStar, hunique⟩ :=
    Optimization.existsUnique_isQPPrimalOpt_of_posDef (posDef_two_smul hH) F Aᵀ B
      ⟨u₀, isPrimalFeasible_iff_isQPFeasible.mp hu₀⟩
  exact ⟨uStar, isPrimalMinimizer_iff_isQPPrimalOpt.mpr huStar,
    fun u hu ↦ hunique u (isPrimalMinimizer_iff_isQPPrimalOpt.mp hu)⟩

/-- For positive definite `H`, a primal minimizer exists if and only if `primalFeasibleSet A B` is
nonempty. -/
theorem exists_isPrimalMinimizer_iff_nonempty {m C : ℕ} {H : Matrix (Fin m) (Fin m) ℝ}
    (hH : H.PosDef) (F : Fin m → ℝ) (A : Matrix (Fin m) (Fin C) ℝ) (B : Fin C → ℝ) :
    (∃ uStar, IsPrimalMinimizer H F A B uStar) ↔ (primalFeasibleSet A B).Nonempty :=
  ⟨fun ⟨uStar, huStar⟩ ↦ ⟨uStar, huStar.1⟩,
    fun hfeas ↦ (existsUnique_isPrimalMinimizer hH F A B hfeas).exists⟩

/-- Hard-constraint feasible set $\mathcal{U}_h = \{u \in \mathbb{R}^m \mid \forall j \in Ch,\;
(A^\top u)_j \le B_j\}$ associated with a subset `Ch : Finset (Fin C)` of hard constraints. -/
def hardFeasibleSet {m C : ℕ} (A : Matrix (Fin m) (Fin C) ℝ) (B : Fin C → ℝ)
    (Ch : Finset (Fin C)) : Set (Fin m → ℝ) := {u | ∀ j ∈ Ch, (Aᵀ *ᵥ u) j ≤ B j}
lemma hardFeasibleSet_def {m C : ℕ} (A : Matrix (Fin m) (Fin C) ℝ) (B : Fin C → ℝ)
    (Ch : Finset (Fin C)) : hardFeasibleSet A B Ch = {u | ∀ j ∈ Ch, (Aᵀ *ᵥ u) j ≤ B j} := rfl
@[simp, grind =] lemma mem_hardFeasibleSet_iff {m C : ℕ} {A : Matrix (Fin m) (Fin C) ℝ}
    {B : Fin C → ℝ} {Ch : Finset (Fin C)} {u : Fin m → ℝ} :
    u ∈ hardFeasibleSet A B Ch ↔ ∀ j ∈ Ch, (Aᵀ *ᵥ u) j ≤ B j := Iff.rfl

/-- Every point of the full primal feasible set satisfies all hard constraints. -/
theorem primalFeasibleSet_subset_hardFeasibleSet {m C : ℕ} (A : Matrix (Fin m) (Fin C) ℝ)
    (B : Fin C → ℝ) (Ch : Finset (Fin C)) :
    primalFeasibleSet A B ⊆ hardFeasibleSet A B Ch := fun _ hu j _ ↦ hu j

/-- Equivalence between `hardFeasibleSet A B Ch` and `Optimization.qpFeasibleSet` on the column
submatrix `(A.submatrix id Subtype.val)ᵀ` indexed by `Ch`. -/
theorem hardFeasibleSet_eq_qpFeasibleSet_submatrix {m C : ℕ} (A : Matrix (Fin m) (Fin C) ℝ)
    (B : Fin C → ℝ) (Ch : Finset (Fin C)) :
    hardFeasibleSet A B Ch =
      Optimization.qpFeasibleSet (A.submatrix id Subtype.val)ᵀ (fun j : Ch ↦ B j.1) := by
  ext u
  rw [mem_hardFeasibleSet_iff, Optimization.mem_qpFeasibleSet_iff, Optimization.isQPFeasible_iff]
  exact ⟨fun h j ↦ by simpa [mulVec, dotProduct] using h j.1 j.2,
    fun h j hj ↦ by simpa [mulVec, dotProduct] using h ⟨j, hj⟩⟩

/-- Equivalence between `hardFeasibleSet A B Ch` and `primalFeasibleSet` on the ordered hard
constraint submatrix `A.submatrix id (Ch.orderEmbOfFin rfl)` of width `Ch.card`. -/
theorem hardFeasibleSet_eq_primalFeasibleSet_submatrix {m C : ℕ} (A : Matrix (Fin m) (Fin C) ℝ)
    (B : Fin C → ℝ) (Ch : Finset (Fin C)) :
    hardFeasibleSet A B Ch =
      primalFeasibleSet (A.submatrix id (Ch.orderEmbOfFin rfl))
        (fun k : Fin Ch.card ↦ B (Ch.orderEmbOfFin rfl k)) := by
  ext u; rw [mem_hardFeasibleSet_iff, mem_primalFeasibleSet_iff, isPrimalFeasible_iff]
  refine ⟨fun h k ↦ by
      simpa [mulVec, dotProduct] using h (Ch.orderEmbOfFin rfl k) (Ch.orderEmbOfFin_mem rfl k),
    fun h j hj ↦ ?_⟩
  obtain ⟨k, rfl⟩ : j ∈ Set.range (Ch.orderEmbOfFin rfl) := by
    rw [Finset.range_orderEmbOfFin]; exact hj
  simpa [mulVec, dotProduct] using h k

/-- Equivalence between `hardFeasibleSet A B Ch` and `primalFeasibleSet` on `(A.submatrix id ↑)`
along any order isomorphism `e : Fin Ch.card ≃o Ch`. -/
theorem hardFeasibleSet_eq_primalFeasibleSet {m C : ℕ} (A : Matrix (Fin m) (Fin C) ℝ)
    (B : Fin C → ℝ) (Ch : Finset (Fin C)) :
    hardFeasibleSet A B Ch =
      primalFeasibleSet ((A.submatrix id Subtype.val).submatrix id (Ch.orderIsoOfFin rfl))
        ((fun j : Ch ↦ B j.1) ∘ Ch.orderIsoOfFin rfl) :=
  hardFeasibleSet_eq_primalFeasibleSet_submatrix A B Ch

/-- Augmented Lagrangian cost $\bar{d}(u, \lambda) = \omega(u) + (A^\top u - B)^\top \lambda$. -/
noncomputable def augmentedCost {m C : ℕ} (H : Matrix (Fin m) (Fin m) ℝ) (F : Fin m → ℝ)
    (A : Matrix (Fin m) (Fin C) ℝ) (B : Fin C → ℝ) (u : Fin m → ℝ) (lam : Fin C → ℝ) : ℝ :=
  primalCost H F u + (Aᵀ *ᵥ u - B) ⬝ᵥ lam
lemma augmentedCost_def {m C : ℕ} (H : Matrix (Fin m) (Fin m) ℝ) (F : Fin m → ℝ)
    (A : Matrix (Fin m) (Fin C) ℝ) (B : Fin C → ℝ) (u : Fin m → ℝ) (lam : Fin C → ℝ) :
    augmentedCost H F A B u lam = primalCost H F u + (Aᵀ *ᵥ u - B) ⬝ᵥ lam := rfl
@[simp, grind =] lemma augmentedCost_zero_right {m C : ℕ} (H : Matrix (Fin m) (Fin m) ℝ)
    (F : Fin m → ℝ) (A : Matrix (Fin m) (Fin C) ℝ) (B : Fin C → ℝ) (u : Fin m → ℝ) :
    augmentedCost H F A B u 0 = primalCost H F u := by simp [augmentedCost_def]

/-- Rewriting `augmentedCost` as a shifted primal quadratic cost minus $B^\top \lambda$. -/
theorem augmentedCost_eq_shifted_primalCost {m C : ℕ} (H : Matrix (Fin m) (Fin m) ℝ)
    (F : Fin m → ℝ) (A : Matrix (Fin m) (Fin C) ℝ) (B : Fin C → ℝ) (u : Fin m → ℝ)
    (lam : Fin C → ℝ) :
    augmentedCost H F A B u lam = primalCost H (F + A *ᵥ lam) u - B ⬝ᵥ lam := by
  rw [augmentedCost_def, primalCost_def, primalCost_def, sub_dotProduct,
    transpose_mulVec_dotProduct, add_dotProduct, dotProduct_comm u (A *ᵥ lam)]; ring

/-- If `u` is primal feasible, `primalCost H F u` is the greatest value of
`lam ↦ augmentedCost H F A B u lam` over `{lam | 0 ≤ lam}`, achieved at `lam = 0`. -/
theorem isGreatest_augmentedCost_of_isPrimalFeasible {m C : ℕ} (H : Matrix (Fin m) (Fin m) ℝ)
    (F : Fin m → ℝ) {A : Matrix (Fin m) (Fin C) ℝ} {B : Fin C → ℝ} {u : Fin m → ℝ}
    (hu : IsPrimalFeasible A B u) :
    IsGreatest (augmentedCost H F A B u '' {lam : Fin C → ℝ | 0 ≤ lam}) (primalCost H F u) := by
  refine ⟨⟨0, (le_rfl : (0 : Fin C → ℝ) ≤ 0), augmentedCost_zero_right H F A B u⟩, ?_⟩
  rintro _ ⟨lam, hlam, rfl⟩; rw [augmentedCost_def]
  have hnonpos : (Aᵀ *ᵥ u - B) ⬝ᵥ lam ≤ 0 :=
    Finset.sum_nonpos fun j _ ↦ mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hu j)) (hlam j)
  linarith

/-- Primal min-max feasibility criterion: `u` is primal feasible if and only if
`lam ↦ augmentedCost H F A B u lam` is bounded above on `{lam | 0 ≤ lam}`. -/
theorem isPrimalFeasible_iff_bddAbove_augmentedCost {m C : ℕ} (H : Matrix (Fin m) (Fin m) ℝ)
    (F : Fin m → ℝ) (A : Matrix (Fin m) (Fin C) ℝ) (B : Fin C → ℝ) (u : Fin m → ℝ) :
    IsPrimalFeasible A B u ↔
      BddAbove (augmentedCost H F A B u '' {lam : Fin C → ℝ | 0 ≤ lam}) := by
  refine ⟨fun hu ↦ (isGreatest_augmentedCost_of_isPrimalFeasible H F hu).bddAbove, ?_⟩
  rintro ⟨M, hM⟩ j; by_contra hgt; push Not at hgt
  let δ : ℝ := (Aᵀ *ᵥ u) j - B j
  have hδ : 0 < δ := sub_pos.mpr hgt
  let t : ℝ := max 0 ((M - primalCost H F u + 1) / δ)
  let lam : Fin C → ℝ := t • Pi.single j 1
  have hlam_nn : 0 ≤ lam := fun k ↦ by
    by_cases hk : k = j <;> [subst hk; skip] <;> simp [lam, t, *]
  have hle : augmentedCost H F A B u lam ≤ M := hM ⟨lam, hlam_nn, rfl⟩
  have hdot : (Aᵀ *ᵥ u - B) ⬝ᵥ lam = t * δ := by
    simp only [lam, dotProduct, Pi.smul_apply, smul_eq_mul, Pi.sub_apply]
    rw [Finset.sum_eq_single j]
    · simp [δ, mul_comm]
    · intro k _ hkj; simp [Pi.single_eq_of_ne hkj]
    · intro hj; exact False.elim (hj (Finset.mem_univ j))
  have htδ : M - primalCost H F u + 1 ≤ t * δ := by
    have hmul := mul_le_mul_of_nonneg_right (le_max_right 0 ((M - primalCost H F u + 1) / δ)) hδ.le
    rwa [div_mul_cancel₀ _ hδ.ne'] at hmul
  rw [augmentedCost_def, hdot] at hle; linarith

/-- Stationary primal map $u^\star(\lambda) = -\tfrac{1}{2} H^{-1}(F + A\lambda)$ solving the
unconstrained stationarity condition $\nabla_u \bar{d}(u, \lambda) = 0$. -/
noncomputable def stationaryPrimal {m C : ℕ} (H : Matrix (Fin m) (Fin m) ℝ) (F : Fin m → ℝ)
    (A : Matrix (Fin m) (Fin C) ℝ) (lam : Fin C → ℝ) : Fin m → ℝ :=
  -(1 / 2 : ℝ) • (H⁻¹ *ᵥ (F + A *ᵥ lam))
lemma stationaryPrimal_def {m C : ℕ} (H : Matrix (Fin m) (Fin m) ℝ) (F : Fin m → ℝ)
    (A : Matrix (Fin m) (Fin C) ℝ) (lam : Fin C → ℝ) :
    stationaryPrimal H F A lam = -(1 / 2 : ℝ) • (H⁻¹ *ᵥ (F + A *ᵥ lam)) := rfl
@[simp, grind =] lemma stationaryPrimal_apply {m C : ℕ} (H : Matrix (Fin m) (Fin m) ℝ)
    (F : Fin m → ℝ) (A : Matrix (Fin m) (Fin C) ℝ) (lam : Fin C → ℝ) (i : Fin m) :
    stationaryPrimal H F A lam i = -(1 / 2 : ℝ) * (H⁻¹ *ᵥ (F + A *ᵥ lam)) i := by
  simp [stationaryPrimal_def]

/-- For positive definite `H`, `H *ᵥ stationaryPrimal H F A lam = -(1 / 2 : ℝ) • (F + A *ᵥ lam)`. -/
theorem mulVec_stationaryPrimal {m C : ℕ} {H : Matrix (Fin m) (Fin m) ℝ} (hH : H.PosDef)
    (F : Fin m → ℝ) (A : Matrix (Fin m) (Fin C) ℝ) (lam : Fin C → ℝ) :
    H *ᵥ stationaryPrimal H F A lam = -(1 / 2 : ℝ) • (F + A *ᵥ lam) := by
  rw [stationaryPrimal_def, neg_smul, mulVec_neg, mulVec_smul, mulVec_mulVec,
    Matrix.mul_nonsing_inv H (H.isUnit_iff_isUnit_det.mp hH.isUnit), one_mulVec, neg_smul]

/-- Equivalence between the first-order KKT stationarity equation $2Hu + F + A\lambda = 0$ and
$u = u^\star(\lambda)$ for positive definite `H`. -/
theorem stationary_kkt_iff {m C : ℕ} {H : Matrix (Fin m) (Fin m) ℝ} (hH : H.PosDef)
    (F : Fin m → ℝ) (A : Matrix (Fin m) (Fin C) ℝ) (u : Fin m → ℝ) (lam : Fin C → ℝ) :
    (2 : ℝ) • (H *ᵥ u) + F + A *ᵥ lam = 0 ↔ u = stationaryPrimal H F A lam := by
  have hdet : IsUnit H.det := H.isUnit_iff_isUnit_det.mp hH.isUnit
  refine ⟨fun h ↦ ?_, fun hu ↦ ?_⟩
  · have h2 : (2 : ℝ) • (H *ᵥ u) = -(F + A *ᵥ lam) :=
      eq_neg_of_add_eq_zero_left (by rwa [add_assoc] at h)
    have hHu : H *ᵥ u = -(1 / 2 : ℝ) • (F + A *ᵥ lam) := by
      calc H *ᵥ u = (1 / 2 : ℝ) • ((2 : ℝ) • (H *ᵥ u)) := by rw [smul_smul]; norm_num
        _ = -(1 / 2 : ℝ) • (F + A *ᵥ lam) := by rw [h2, smul_neg, neg_smul]
    have hinv := congrArg (H⁻¹ *ᵥ ·) hHu
    rwa [mulVec_mulVec, Matrix.nonsing_inv_mul H hdet, one_mulVec, neg_smul, mulVec_neg,
      mulVec_smul, ← neg_smul] at hinv
  · rw [hu, mulVec_stationaryPrimal hH, smul_smul]
    have hc : (2 : ℝ) * -(1 / 2 : ℝ) = -1 := by norm_num
    rw [hc, neg_one_smul]; abel

/-- Exact completion-of-the-square identity for `augmentedCost` around `stationaryPrimal`. -/
theorem augmentedCost_eq_stationaryPrimal_add_quad {m C : ℕ} {H : Matrix (Fin m) (Fin m) ℝ}
    (hH : H.PosDef) (F : Fin m → ℝ) (A : Matrix (Fin m) (Fin C) ℝ) (B : Fin C → ℝ)
    (u : Fin m → ℝ) (lam : Fin C → ℝ) :
    augmentedCost H F A B u lam =
      augmentedCost H F A B (stationaryPrimal H F A lam) lam +
        (u - stationaryPrimal H F A lam) ⬝ᵥ (H *ᵥ (u - stationaryPrimal H F A lam)) := by
  let u₀ := stationaryPrimal H F A lam
  have hstat : (2 : ℝ) • (H *ᵥ u₀) + (F + A *ᵥ lam) = 0 := by
    rw [← add_assoc]; exact (stationary_kkt_iff hH F A u₀ lam).mpr rfl
  have hdiff := primalCost_sub_eq (isSymm_of_posSemidef hH.posSemidef) (F + A *ᵥ lam) u₀ u
  rw [hstat, zero_dotProduct, zero_add] at hdiff
  rw [augmentedCost_eq_shifted_primalCost, augmentedCost_eq_shifted_primalCost]; linarith

/-- For positive definite `H`, `stationaryPrimal H F A lam` globally minimizes
`u ↦ augmentedCost H F A B u lam` on `Set.univ`. -/
theorem isMinOn_augmentedCost_univ_stationaryPrimal {m C : ℕ} {H : Matrix (Fin m) (Fin m) ℝ}
    (hH : H.PosDef) (F : Fin m → ℝ) (A : Matrix (Fin m) (Fin C) ℝ) (B lam : Fin C → ℝ) :
    IsMinOn (fun u ↦ augmentedCost H F A B u lam) Set.univ (stationaryPrimal H F A lam) := by
  intro u _
  change augmentedCost H F A B (stationaryPrimal H F A lam) lam ≤ augmentedCost H F A B u lam
  have hnn : 0 ≤ (u - stationaryPrimal H F A lam) ⬝ᵥ (H *ᵥ (u - stationaryPrimal H F A lam)) := by
    simpa using hH.posSemidef.dotProduct_mulVec_nonneg (u - stationaryPrimal H F A lam)
  linarith [augmentedCost_eq_stationaryPrimal_add_quad hH F A B u lam]

/-- Uniqueness characterization: `u` minimizes `v ↦ augmentedCost H F A B v lam` on `Set.univ`
if and only if `u = stationaryPrimal H F A lam`. -/
theorem isMinOn_augmentedCost_univ_iff_eq_stationaryPrimal {m C : ℕ}
    {H : Matrix (Fin m) (Fin m) ℝ} (hH : H.PosDef) (F : Fin m → ℝ)
    (A : Matrix (Fin m) (Fin C) ℝ) (B : Fin C → ℝ) (u : Fin m → ℝ) (lam : Fin C → ℝ) :
    IsMinOn (fun v ↦ augmentedCost H F A B v lam) Set.univ u ↔ u = stationaryPrimal H F A lam := by
  refine ⟨fun hmin ↦ ?_, fun hu ↦ hu ▸ isMinOn_augmentedCost_univ_stationaryPrimal hH F A B lam⟩
  by_contra hne
  have hpos :
      0 < (u - stationaryPrimal H F A lam) ⬝ᵥ (H *ᵥ (u - stationaryPrimal H F A lam)) := by
    simpa using hH.dotProduct_mulVec_pos (sub_ne_zero.mpr hne)
  have hle : augmentedCost H F A B u lam ≤
      augmentedCost H F A B (stationaryPrimal H F A lam) lam := hmin (Set.mem_univ _)
  linarith [augmentedCost_eq_stationaryPrimal_add_quad hH F A B u lam]

/-- Dual objective function $d(\lambda) = \bar{d}(u^\star(\lambda), \lambda)$. -/
noncomputable def dualCost {m C : ℕ} (H : Matrix (Fin m) (Fin m) ℝ) (F : Fin m → ℝ)
    (A : Matrix (Fin m) (Fin C) ℝ) (B : Fin C → ℝ) (lam : Fin C → ℝ) : ℝ :=
  augmentedCost H F A B (stationaryPrimal H F A lam) lam
lemma dualCost_def {m C : ℕ} (H : Matrix (Fin m) (Fin m) ℝ) (F : Fin m → ℝ)
    (A : Matrix (Fin m) (Fin C) ℝ) (B : Fin C → ℝ) (lam : Fin C → ℝ) :
    dualCost H F A B lam = augmentedCost H F A B (stationaryPrimal H F A lam) lam := rfl

/-- Constant-omitted dual objective
$-\tfrac{1}{4}\|\sqrt{H^{-1}} A \lambda\|_2^2 - (\tfrac{1}{2} F^\top H^{-1} A + B^\top)\lambda$. -/
noncomputable def reducedDualObj {m C : ℕ} (H : Matrix (Fin m) (Fin m) ℝ) (F : Fin m → ℝ)
    (A : Matrix (Fin m) (Fin C) ℝ) (B : Fin C → ℝ) (lam : Fin C → ℝ) : ℝ :=
  -(1 / 4 : ℝ) * ‖WithLp.toLp 2 (CFC.sqrt H⁻¹ *ᵥ (A *ᵥ lam))‖ ^ 2 -
    ((1 / 2 : ℝ) • (Aᵀ *ᵥ (H⁻¹ *ᵥ F)) + B) ⬝ᵥ lam
lemma reducedDualObj_def {m C : ℕ} (H : Matrix (Fin m) (Fin m) ℝ) (F : Fin m → ℝ)
    (A : Matrix (Fin m) (Fin C) ℝ) (B : Fin C → ℝ) (lam : Fin C → ℝ) :
    reducedDualObj H F A B lam =
      -(1 / 4 : ℝ) * ‖WithLp.toLp 2 (CFC.sqrt H⁻¹ *ᵥ (A *ᵥ lam))‖ ^ 2 -
        ((1 / 2 : ℝ) • (Aᵀ *ᵥ (H⁻¹ *ᵥ F)) + B) ⬝ᵥ lam := rfl
@[simp, grind =] lemma reducedDualObj_zero_right {m C : ℕ} (H : Matrix (Fin m) (Fin m) ℝ)
    (F : Fin m → ℝ) (A : Matrix (Fin m) (Fin C) ℝ) (B : Fin C → ℝ) :
    reducedDualObj H F A B 0 = 0 := by simp [reducedDualObj_def]

/-- Squared Euclidean norm identity $\|\sqrt{H^{-1}} v\|_2^2 = v^\top H^{-1} v$ for positive
definite `H`, using the continuous functional calculus matrix square root `CFC.sqrt H⁻¹`. -/
theorem norm_sq_sqrt_inv_mulVec {m : ℕ} {H : Matrix (Fin m) (Fin m) ℝ} (hH : H.PosDef)
    (v : Fin m → ℝ) :
    ‖WithLp.toLp 2 (CFC.sqrt H⁻¹ *ᵥ v)‖ ^ 2 = v ⬝ᵥ (H⁻¹ *ᵥ v) := by
  let S : Matrix (Fin m) (Fin m) ℝ := CFC.sqrt H⁻¹
  have hS_symm : S.IsSymm := isSymm_of_posSemidef (CFC.sqrt_nonneg H⁻¹).posSemidef
  have hS_sq : S * S = H⁻¹ := CFC.sqrt_mul_sqrt_self H⁻¹ hH.inv.posSemidef.nonneg
  have hnorm : ‖WithLp.toLp 2 (S *ᵥ v)‖ ^ 2 = (S *ᵥ v) ⬝ᵥ (S *ᵥ v) := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct]
  rw [hnorm, dotProduct_mulVec (S *ᵥ v) S v, ← mulVec_transpose, hS_symm.eq, mulVec_mulVec,
    hS_sq, dotProduct_comm]

/-- Closed-form matrix-square-root decomposition
$d(\lambda) = -\tfrac{1}{4}\|\sqrt{H^{-1}}A\lambda\|_2^2
  - (\tfrac{1}{2}F^\top H^{-1}A + B^\top)\lambda - \tfrac{1}{4}F^\top H^{-1}F$. -/
theorem dualCost_eq_reducedDualObj_sub {m C : ℕ} {H : Matrix (Fin m) (Fin m) ℝ} (hH : H.PosDef)
    (F : Fin m → ℝ) (A : Matrix (Fin m) (Fin C) ℝ) (B lam : Fin C → ℝ) :
    dualCost H F A B lam = reducedDualObj H F A B lam - (1 / 4 : ℝ) * (F ⬝ᵥ (H⁻¹ *ᵥ F)) := by
  let g : Fin m → ℝ := F + A *ᵥ lam
  have hHinv_symm : H⁻¹.IsSymm := isSymm_of_posSemidef hH.inv.posSemidef
  have hval : dualCost H F A B lam = -(1 / 4 : ℝ) * (g ⬝ᵥ (H⁻¹ *ᵥ g)) - B ⬝ᵥ lam := by
    rw [dualCost_def, augmentedCost_eq_shifted_primalCost, primalCost_def,
      mulVec_stationaryPrimal hH, stationaryPrimal_def]
    simp only [g, neg_smul, neg_dotProduct, smul_dotProduct, dotProduct_neg, dotProduct_smul,
      smul_eq_mul, dotProduct_comm (H⁻¹ *ᵥ (F + A *ᵥ lam)) (F + A *ᵥ lam)]; ring
  have hexpand : g ⬝ᵥ (H⁻¹ *ᵥ g) =
      F ⬝ᵥ (H⁻¹ *ᵥ F) + 2 * ((Aᵀ *ᵥ (H⁻¹ *ᵥ F)) ⬝ᵥ lam) +
        (A *ᵥ lam) ⬝ᵥ (H⁻¹ *ᵥ (A *ᵥ lam)) := by
    have hsym := dotProduct_mulVec_comm_of_isSymm hHinv_symm F (A *ᵥ lam)
    have htr := transpose_mulVec_dotProduct A (H⁻¹ *ᵥ F) lam
    dsimp [g]; rw [mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, hsym,
      dotProduct_comm (A *ᵥ lam) (H⁻¹ *ᵥ F), ← htr]; ring
  rw [hval, hexpand, reducedDualObj_def, norm_sq_sqrt_inv_mulVec hH (A *ᵥ lam), add_dotProduct,
    smul_dotProduct, smul_eq_mul]; ring

/-- Weak QP duality: for any primal-feasible `u` and dual-feasible `lam ≥ 0`,
`dualCost H F A B lam ≤ primalCost H F u`. -/
theorem dualCost_le_primalCost {m C : ℕ} {H : Matrix (Fin m) (Fin m) ℝ} {F : Fin m → ℝ}
    {A : Matrix (Fin m) (Fin C) ℝ} {B : Fin C → ℝ} {u : Fin m → ℝ} {lam : Fin C → ℝ}
    (hH : H.PosDef) (hu : IsPrimalFeasible A B u) (hlam : 0 ≤ lam) :
    dualCost H F A B lam ≤ primalCost H F u :=
  (isMinOn_augmentedCost_univ_stationaryPrimal hH F A B lam (Set.mem_univ u)).trans
    ((isGreatest_augmentedCost_of_isPrimalFeasible H F hu).2 ⟨lam, hlam, rfl⟩)

/-- Strong QP duality: for any primal minimizer `uStar` with positive definite `H`, there exists
`lamStar ≥ 0` maximizing `dualCost H F A B` over `{lam | 0 ≤ lam}` with zero duality gap
`dualCost H F A B lamStar = primalCost H F uStar` and `uStar = stationaryPrimal H F A lamStar`. -/
theorem exists_dualOpt_eq_primalCost_of_isPrimalMinimizer {m C : ℕ}
    {H : Matrix (Fin m) (Fin m) ℝ} {F : Fin m → ℝ} {A : Matrix (Fin m) (Fin C) ℝ}
    {B : Fin C → ℝ} {uStar : Fin m → ℝ} (hH : H.PosDef)
    (huStar : IsPrimalMinimizer H F A B uStar) :
    ∃ lamStar : Fin C → ℝ, 0 ≤ lamStar ∧
      IsMaxOn (dualCost H F A B) {lam : Fin C → ℝ | 0 ≤ lam} lamStar ∧
      dualCost H F A B lamStar = primalCost H F uStar ∧
      uStar = stationaryPrimal H F A lamStar := by
  obtain ⟨lamStar, hkkt⟩ :=
    (Optimization.isQPPrimalOpt_iff_exists_isQPKKT (posDef_two_smul hH).posSemidef
      F Aᵀ B uStar).mp (isPrimalMinimizer_iff_isQPPrimalOpt.mp huStar)
  rw [Optimization.isQPKKT_iff] at hkkt; rcases hkkt with ⟨_, hnonneg, hcomp, hstat⟩
  have hstat' : (2 : ℝ) • (H *ᵥ uStar) + F + A *ᵥ lamStar = 0 := by
    rw [smul_mulVec, transpose_transpose] at hstat
    calc (2 : ℝ) • (H *ᵥ uStar) + F + A *ᵥ lamStar
        = F + (2 : ℝ) • (H *ᵥ uStar) + A *ᵥ lamStar := by abel
      _ = 0 := hstat
  have hu_eq : uStar = stationaryPrimal H F A lamStar :=
    (stationary_kkt_iff hH F A uStar lamStar).mp hstat'
  have hcomp_sum : (Aᵀ *ᵥ uStar - B) ⬝ᵥ lamStar = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by simpa [mul_comm] using hcomp j
  have hgap : dualCost H F A B lamStar = primalCost H F uStar := by
    rw [dualCost_def, ← hu_eq, augmentedCost_def, hcomp_sum, add_zero]
  refine ⟨lamStar, hnonneg, fun lam hlam ↦ ?_, hgap, hu_eq⟩
  change dualCost H F A B lam ≤ dualCost H F A B lamStar
  rw [hgap]; exact dualCost_le_primalCost hH huStar.1 hlam

end PrimalQP

/-! ### Section III-A: Unconstrained Minimizer and KKT Multiplier Sign Properties -/

section UnconstrainedAndKKT

/-- Unconstrained global minimizer $u^\star_{\mathrm{unc}} = -\tfrac{1}{2} H^{-1} F$ of the primal
quadratic objective $\omega(u) = u^\top H u + F^\top u$. -/
noncomputable def unconstrainedMin {m : ℕ} (H : Matrix (Fin m) (Fin m) ℝ) (F : Fin m → ℝ) :
    Fin m → ℝ := -(1 / 2 : ℝ) • (H⁻¹ *ᵥ F)
lemma unconstrainedMin_def {m : ℕ} (H : Matrix (Fin m) (Fin m) ℝ) (F : Fin m → ℝ) :
    unconstrainedMin H F = -(1 / 2 : ℝ) • (H⁻¹ *ᵥ F) := rfl
@[simp, grind =] lemma unconstrainedMin_zero {m : ℕ} (H : Matrix (Fin m) (Fin m) ℝ) :
    unconstrainedMin H 0 = 0 := by simp [unconstrainedMin_def]
@[simp, grind =] lemma unconstrainedMin_apply {m : ℕ} (H : Matrix (Fin m) (Fin m) ℝ)
    (F : Fin m → ℝ) (i : Fin m) :
    unconstrainedMin H F i = -(1 / 2 : ℝ) * (H⁻¹ *ᵥ F) i := by simp [unconstrainedMin_def]
@[simp, grind =] lemma stationaryPrimal_zero_right {m C : ℕ} (H : Matrix (Fin m) (Fin m) ℝ)
    (F : Fin m → ℝ) (A : Matrix (Fin m) (Fin C) ℝ) :
    stationaryPrimal H F A 0 = unconstrainedMin H F := by
  simp [stationaryPrimal_def, unconstrainedMin_def]

/-- Decomposition $u^\star(\lambda) = u^\star_{\mathrm{unc}} - \tfrac{1}{2} H^{-1} A \lambda$. -/
theorem stationaryPrimal_eq_unconstrainedMin_sub {m C : ℕ} (H : Matrix (Fin m) (Fin m) ℝ)
    (F : Fin m → ℝ) (A : Matrix (Fin m) (Fin C) ℝ) (lam : Fin C → ℝ) :
    stationaryPrimal H F A lam = unconstrainedMin H F - (1 / 2 : ℝ) • (H⁻¹ *ᵥ (A *ᵥ lam)) := by
  rw [stationaryPrimal_def, unconstrainedMin_def, mulVec_add, neg_smul, smul_add, neg_add_rev,
    sub_eq_add_neg, add_comm, ← neg_smul]

/-- Uniqueness characterization of `unconstrainedMin H F` as the global minimizer of
`primalCost H F` on `Set.univ`. -/
theorem isMinOn_primalCost_univ_iff_eq_unconstrainedMin {m : ℕ} {H : Matrix (Fin m) (Fin m) ℝ}
    (hH : H.PosDef) (F u : Fin m → ℝ) :
    IsMinOn (primalCost H F) Set.univ u ↔ u = unconstrainedMin H F := by
  have h := isMinOn_augmentedCost_univ_iff_eq_stationaryPrimal hH F
    (0 : Matrix (Fin m) (Fin 0) ℝ) 0 u 0
  have hfun : (fun v ↦ augmentedCost H F (0 : Matrix (Fin m) (Fin 0) ℝ) 0 v 0) = primalCost H F :=
    funext (augmentedCost_zero_right H F _ 0)
  rwa [hfun, stationaryPrimal_zero_right] at h

/-- Exact equivalence between dual optimality on `{lam | 0 ≤ lam}` and KKT complementary
slackness at the constrained minimizer `uStar`. -/
theorem isMaxOn_dualCost_nonneg_iff_kkt {m C : ℕ} {H : Matrix (Fin m) (Fin m) ℝ}
    {F : Fin m → ℝ} {A : Matrix (Fin m) (Fin C) ℝ} {B : Fin C → ℝ} {uStar : Fin m → ℝ}
    {lam : Fin C → ℝ} (hH : H.PosDef) (huStar : IsPrimalMinimizer H F A B uStar)
    (hlam : 0 ≤ lam) :
    IsMaxOn (dualCost H F A B) {μ : Fin C → ℝ | 0 ≤ μ} lam ↔
      uStar = stationaryPrimal H F A lam ∧ ∀ j, lam j * ((Aᵀ *ᵥ uStar) j - B j) = 0 := by
  refine ⟨fun hmax ↦ ?_, fun ⟨hu_eq, hcomp⟩ μ hμ ↦ ?_⟩
  · obtain ⟨lam₀, hlam₀, _, hgap₀, _⟩ := exists_dualOpt_eq_primalCost_of_isPrimalMinimizer hH huStar
    have hgap : dualCost H F A B lam = primalCost H F uStar :=
      le_antisymm (dualCost_le_primalCost hH huStar.1 hlam) (hgap₀ ▸ hmax hlam₀)
    have hquad_eq := augmentedCost_eq_stationaryPrimal_add_quad hH F A B uStar lam
    have haug_le := (isGreatest_augmentedCost_of_isPrimalFeasible H F huStar.1).2 ⟨lam, hlam, rfl⟩
    have hu_eq : uStar = stationaryPrimal H F A lam := by
      by_contra hne
      have hpos : 0 < (uStar - stationaryPrimal H F A lam) ⬝ᵥ
          (H *ᵥ (uStar - stationaryPrimal H F A lam)) := by
        simpa using hH.dotProduct_mulVec_pos (sub_ne_zero.mpr hne)
      rw [← dualCost_def, hgap] at hquad_eq; linarith
    have haug_eq : augmentedCost H F A B uStar lam = primalCost H F uStar := by
      rw [← hgap, dualCost_def, ← hu_eq]
    have hneg_sum : ∑ k : Fin C, -(lam k * ((Aᵀ *ᵥ uStar) k - B k)) = 0 := by
      rw [Finset.sum_neg_distrib, neg_eq_zero]
      have hd : (Aᵀ *ᵥ uStar - B) ⬝ᵥ lam = 0 := by rw [augmentedCost_def] at haug_eq; linarith
      simpa [dotProduct, mul_comm] using hd
    have hnn : ∀ k ∈ Finset.univ, 0 ≤ -(lam k * ((Aᵀ *ᵥ uStar) k - B k)) := fun k _ ↦
      neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (hlam k) (sub_nonpos.mpr (huStar.1 k)))
    exact ⟨hu_eq, fun j ↦
      neg_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg hnn).mp hneg_sum j (Finset.mem_univ j))⟩
  · have hcomp_sum : (Aᵀ *ᵥ uStar - B) ⬝ᵥ lam = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by simpa [mul_comm] using hcomp j
    have hgap : dualCost H F A B lam = primalCost H F uStar := by
      rw [dualCost_def, ← hu_eq, augmentedCost_def, hcomp_sum, add_zero]
    change dualCost H F A B μ ≤ dualCost H F A B lam
    rw [hgap]; exact dualCost_le_primalCost hH huStar.1 hμ

/-- Standard KKT optimality at the constrained minimizer `uStar`: there exists `lamStar ≥ 0`
satisfying stationarity `uStar = stationaryPrimal H F A lamStar` and complementary slackness
`∀ j, lamStar j * ((Aᵀ *ᵥ uStar) j - B j) = 0`. -/
theorem exists_kkt_multipliers_of_isPrimalMinimizer {m C : ℕ} {H : Matrix (Fin m) (Fin m) ℝ}
    {F : Fin m → ℝ} {A : Matrix (Fin m) (Fin C) ℝ} {B : Fin C → ℝ} {uStar : Fin m → ℝ}
    (hH : H.PosDef) (huStar : IsPrimalMinimizer H F A B uStar) :
    ∃ lamStar : Fin C → ℝ, 0 ≤ lamStar ∧ uStar = stationaryPrimal H F A lamStar ∧
      ∀ j, lamStar j * ((Aᵀ *ᵥ uStar) j - B j) = 0 := by
  obtain ⟨lamStar, hnonneg, hmax, _, _⟩ :=
    exists_dualOpt_eq_primalCost_of_isPrimalMinimizer hH huStar
  obtain ⟨hu_eq, hcomp⟩ := (isMaxOn_dualCost_nonneg_iff_kkt hH huStar hnonneg).mp hmax
  exact ⟨lamStar, hnonneg, hu_eq, hcomp⟩

private lemma stationaryPrimal_constraint_of_inv_ortho {m C : ℕ} {H : Matrix (Fin m) (Fin m) ℝ}
    {A : Matrix (Fin m) (Fin C) ℝ}
    (horth : ∀ i j : Fin C, i ≠ j → A.col i ⬝ᵥ (H⁻¹ *ᵥ A.col j) = 0)
    (F : Fin m → ℝ) (lam : Fin C → ℝ) (j : Fin C) :
    (Aᵀ *ᵥ stationaryPrimal H F A lam) j =
      (Aᵀ *ᵥ unconstrainedMin H F) j - (1 / 2 : ℝ) * lam j * (A.col j ⬝ᵥ (H⁻¹ *ᵥ A.col j)) := by
  have hdecomp : A *ᵥ lam = ∑ i : Fin C, lam i • A.col i := by
    ext r; simp [mulVec, dotProduct, mul_comm]
  have hquad : (Aᵀ *ᵥ (H⁻¹ *ᵥ (A *ᵥ lam))) j = lam j * (A.col j ⬝ᵥ (H⁻¹ *ᵥ A.col j)) := by
    have hcol : (Aᵀ *ᵥ (H⁻¹ *ᵥ (A *ᵥ lam))) j = A.col j ⬝ᵥ (H⁻¹ *ᵥ (A *ᵥ lam)) := by
      simp [mulVec, dotProduct]
    rw [hcol, hdecomp, mulVec_sum]; simp_rw [mulVec_smul]
    rw [dotProduct_sum, Finset.sum_eq_single j]
    · rw [dotProduct_smul, smul_eq_mul]
    · intro i _ hij; rw [dotProduct_smul, smul_eq_mul, horth j i hij.symm, mul_zero]
    · intro hj; exact False.elim (hj (Finset.mem_univ j))
  rw [stationaryPrimal_eq_unconstrainedMin_sub, mulVec_sub, mulVec_smul, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, hquad]; ring

/-- When the columns of `A` are $H^{-1}$-orthogonal, the unconstrained-minimizer multiplier sign
rule holds: every optimal KKT/dual multiplier satisfies `0 < lamStar j` whenever
`B j < (Aᵀ *ᵥ unconstrainedMin H F) j` (and `lamStar j = 0` whenever
`(Aᵀ *ᵥ unconstrainedMin H F) j ≤ B j` and `A.col j ≠ 0`), and there exists an optimal KKT/dual
multiplier satisfying `(Aᵀ *ᵥ unconstrainedMin H F) j ≤ B j → lamStar j = 0` and
`B j < (Aᵀ *ᵥ unconstrainedMin H F) j → 0 < lamStar j` for all `j`. -/
theorem exists_lm_property_unconstrained_of_inv_ortho {m C : ℕ} {H : Matrix (Fin m) (Fin m) ℝ}
    {F : Fin m → ℝ} {A : Matrix (Fin m) (Fin C) ℝ} {B : Fin C → ℝ} {uStar : Fin m → ℝ}
    (hH : H.PosDef) (horth : ∀ i j : Fin C, i ≠ j → A.col i ⬝ᵥ (H⁻¹ *ᵥ A.col j) = 0)
    (huStar : IsPrimalMinimizer H F A B uStar) :
    (∀ lam : Fin C → ℝ, 0 ≤ lam → uStar = stationaryPrimal H F A lam →
      (∀ j, lam j * ((Aᵀ *ᵥ uStar) j - B j) = 0) →
      (∀ j, B j < (Aᵀ *ᵥ unconstrainedMin H F) j → 0 < lam j) ∧
        (∀ j, (Aᵀ *ᵥ unconstrainedMin H F) j ≤ B j → A.col j ≠ 0 → lam j = 0)) ∧
    ∃ lamStar : Fin C → ℝ, 0 ≤ lamStar ∧
      IsMaxOn (dualCost H F A B) {lam : Fin C → ℝ | 0 ≤ lam} lamStar ∧
      uStar = stationaryPrimal H F A lamStar ∧
      (∀ j, lamStar j * ((Aᵀ *ᵥ uStar) j - B j) = 0) ∧
      (∀ j, (Aᵀ *ᵥ unconstrainedMin H F) j ≤ B j → lamStar j = 0) ∧
      (∀ j, B j < (Aᵀ *ᵥ unconstrainedMin H F) j → 0 < lamStar j) := by
  have hall : ∀ lam : Fin C → ℝ, 0 ≤ lam → uStar = stationaryPrimal H F A lam →
      (∀ j, lam j * ((Aᵀ *ᵥ uStar) j - B j) = 0) →
      (∀ j, B j < (Aᵀ *ᵥ unconstrainedMin H F) j → 0 < lam j) ∧
        (∀ j, (Aᵀ *ᵥ unconstrainedMin H F) j ≤ B j → A.col j ≠ 0 → lam j = 0) := by
    intro lam hlam hu_eq hcomp
    refine ⟨fun j hgt ↦ lt_of_le_of_ne (hlam j) fun h0 ↦ ?_, fun j hle hcol ↦ ?_⟩
    · have hj := stationaryPrimal_constraint_of_inv_ortho horth F lam j
      rw [← hu_eq, ← h0, mul_zero, zero_mul, sub_zero] at hj; linarith [huStar.1 j]
    · by_contra hne
      have hpos_lam : 0 < lam j := lt_of_le_of_ne (hlam j) (Ne.symm hne)
      have hpos_col : 0 < A.col j ⬝ᵥ (H⁻¹ *ᵥ A.col j) := by
        simpa using hH.inv.dotProduct_mulVec_pos hcol
      have hj := stationaryPrimal_constraint_of_inv_ortho horth F lam j; rw [← hu_eq] at hj
      rcases mul_eq_zero.mp (hcomp j) with hlam0 | hact <;> [exact hne hlam0; nlinarith]
  refine ⟨hall, ?_⟩
  obtain ⟨lam₀, hlam₀, hu₀, hcomp₀⟩ := exists_kkt_multipliers_of_isPrimalMinimizer hH huStar
  obtain ⟨hpos₀, hzero_nz⟩ := hall lam₀ hlam₀ hu₀ hcomp₀
  let lamStar : Fin C → ℝ := fun j ↦
    if (Aᵀ *ᵥ unconstrainedMin H F) j ≤ B j then 0 else lam₀ j
  have hlamStar_nn : 0 ≤ lamStar := fun j ↦ by
    dsimp [lamStar]; split_ifs <;> [exact le_rfl; exact hlam₀ j]
  have hAlam : A *ᵥ lamStar = A *ᵥ lam₀ := by
    ext r; simp only [mulVec, dotProduct]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp [lamStar]; split_ifs with hj
    · by_cases hcol : A.col j = 0
      · have hr : A r j = 0 := congr_fun hcol r; rw [hr]; ring
      · rw [hzero_nz j hj hcol]
    · rfl
  have huStar_eq : uStar = stationaryPrimal H F A lamStar := by
    rw [hu₀, stationaryPrimal_def, stationaryPrimal_def, hAlam]
  have hcompStar : ∀ j, lamStar j * ((Aᵀ *ᵥ uStar) j - B j) = 0 := fun j ↦ by
    dsimp [lamStar]; split_ifs <;> [ring; exact hcomp₀ j]
  refine ⟨lamStar, hlamStar_nn,
    (isMaxOn_dualCost_nonneg_iff_kkt hH huStar hlamStar_nn).mpr ⟨huStar_eq, hcompStar⟩,
    huStar_eq, hcompStar, fun j hj ↦ by simp [lamStar, hj], fun j hj ↦ ?_⟩
  have hnot : ¬ (Aᵀ *ᵥ unconstrainedMin H F) j ≤ B j := not_le.mpr hj
  simpa [lamStar, hnot] using hpos₀ j hj

/-- Single-constraint corollary (`C ≤ 1`): the unconstrained-minimizer multiplier sign property
holds automatically without extra orthogonality hypotheses. -/
theorem exists_lm_property_unconstrained_of_le_one {m C : ℕ} {H : Matrix (Fin m) (Fin m) ℝ}
    {F : Fin m → ℝ} {A : Matrix (Fin m) (Fin C) ℝ} {B : Fin C → ℝ} {uStar : Fin m → ℝ}
    (hC : C ≤ 1) (hH : H.PosDef) (huStar : IsPrimalMinimizer H F A B uStar) :
    ∃ lamStar : Fin C → ℝ, 0 ≤ lamStar ∧
      IsMaxOn (dualCost H F A B) {lam : Fin C → ℝ | 0 ≤ lam} lamStar ∧
      uStar = stationaryPrimal H F A lamStar ∧
      (∀ j, lamStar j * ((Aᵀ *ᵥ uStar) j - B j) = 0) ∧
      (∀ j, (Aᵀ *ᵥ unconstrainedMin H F) j ≤ B j → lamStar j = 0) ∧
      (∀ j, B j < (Aᵀ *ᵥ unconstrainedMin H F) j → 0 < lamStar j) :=
  (exists_lm_property_unconstrained_of_inv_ortho hH
    (fun _ _ hij ↦ False.elim (hij (Fin.ext (by omega)))) huStar).2

private def coupledMatA (s : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with | 0, 0 => -1 | 0, 1 => s | 1, 0 => 0 | 1, 1 => 1

private def coupledRhsB (s : ℝ) : Fin 2 → ℝ | 0 => -2 | 1 => s

private lemma coupled_kkt_package (s u₁ l₀ l₁ : ℝ)
    (hfeas : ∀ j : Fin 2, ((coupledMatA s)ᵀ *ᵥ (fun i : Fin 2 ↦ if i = 0 then 2 else u₁)) j ≤
      coupledRhsB s j)
    (hnn : 0 ≤ (fun i : Fin 2 ↦ if i = 0 then l₀ else l₁))
    (hu : (fun i : Fin 2 ↦ if i = 0 then (2 : ℝ) else u₁) =
      -(1 / 2 : ℝ) • (coupledMatA s *ᵥ fun i : Fin 2 ↦ if i = 0 then l₀ else l₁))
    (hcomp : ∀ j : Fin 2, (if j = 0 then l₀ else l₁) *
      (((coupledMatA s)ᵀ *ᵥ fun i : Fin 2 ↦ if i = 0 then 2 else u₁) j - coupledRhsB s j) = 0) :
    let H : Matrix (Fin 2) (Fin 2) ℝ := 1
    let uStar : Fin 2 → ℝ := fun i ↦ if i = 0 then 2 else u₁
    let lamStar : Fin 2 → ℝ := fun i ↦ if i = 0 then l₀ else l₁
    (primalFeasibleSet (coupledMatA s) (coupledRhsB s)).Nonempty ∧
    (∀ Ch : Finset (Fin 2), (hardFeasibleSet (coupledMatA s) (coupledRhsB s) Ch).Nonempty) ∧
    IsPrimalMinimizer H 0 (coupledMatA s) (coupledRhsB s) uStar ∧
    IsMaxOn (dualCost H 0 (coupledMatA s) (coupledRhsB s)) {lam | 0 ≤ lam} lamStar ∧
    (∀ lam : Fin 2 → ℝ, 0 ≤ lam →
      IsMaxOn (dualCost H 0 (coupledMatA s) (coupledRhsB s)) {μ | 0 ≤ μ} lam → lam = lamStar) := by
  let H : Matrix (Fin 2) (Fin 2) ℝ := 1
  let uStar : Fin 2 → ℝ := fun i ↦ if i = 0 then 2 else u₁
  let lamStar : Fin 2 → ℝ := fun i ↦ if i = 0 then l₀ else l₁
  have hH : H.PosDef := Matrix.PosDef.one
  have hstat_one (lam : Fin 2 → ℝ) :
      stationaryPrimal H 0 (coupledMatA s) lam = -(1 / 2 : ℝ) • (coupledMatA s *ᵥ lam) := by
    dsimp [H]; rw [stationaryPrimal_def, inv_one, zero_add, one_mulVec]
  have hu_eq : uStar = stationaryPrimal H 0 (coupledMatA s) lamStar := by
    rw [hstat_one]; exact hu
  have hkkt : Optimization.IsQPKKT ((2 : ℝ) • H) 0 (coupledMatA s)ᵀ (coupledRhsB s) uStar lamStar :=
    by
      rw [Optimization.isQPKKT_iff]
      refine ⟨isPrimalFeasible_iff_isQPFeasible.mp hfeas, hnn, hcomp, ?_⟩
      have hstat := (stationary_kkt_iff hH 0 (coupledMatA s) uStar lamStar).mpr hu_eq
      rw [smul_mulVec, transpose_transpose]
      calc (0 : Fin 2 → ℝ) + (2 : ℝ) • (H *ᵥ uStar) + coupledMatA s *ᵥ lamStar
          = (2 : ℝ) • (H *ᵥ uStar) + 0 + coupledMatA s *ᵥ lamStar := by abel
        _ = 0 := hstat
  have hmin : IsPrimalMinimizer H 0 (coupledMatA s) (coupledRhsB s) uStar :=
    isPrimalMinimizer_iff_isQPPrimalOpt.mpr
      (Optimization.isQPPrimalOpt_of_isQPKKT (posDef_two_smul hH).posSemidef hkkt)
  have hmax := (isMaxOn_dualCost_nonneg_iff_kkt hH hmin hnn).mpr ⟨hu_eq, hcomp⟩
  refine ⟨⟨uStar, hfeas⟩,
    fun Ch ↦ ⟨uStar, primalFeasibleSet_subset_hardFeasibleSet _ _ Ch hfeas⟩, hmin, hmax, ?_⟩
  intro lam hlam hmax'
  obtain ⟨hu_lam, _⟩ := (isMaxOn_dualCost_nonneg_iff_kkt hH hmin hlam).mp hmax'
  rw [hstat_one] at hu_lam; dsimp [uStar] at hu_lam; rw [hu] at hu_lam
  have h0 := congr_fun hu_lam 0; have h1 := congr_fun hu_lam 1
  simp only [coupledMatA, mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply, Pi.smul_apply,
    smul_eq_mul, Fin.isValue, one_ne_zero, ↓reduceIte] at h0 h1
  have hl1 : lam 1 = l₁ := by linarith
  rw [hl1] at h0; ext j; fin_cases j <;> [change lam 0 = l₀; exact hl1]; linarith

/-- Coupled-constraint counterexample on `m = 2, C = 2` (`H = 1`, `H.PosDef`, `F = 0`) exhibiting
both directions of failure when testing KKT multiplier positivity at `unconstrainedMin H F`
rather than at the constrained minimizer `uStar`:
1. On `(A₁, B₁)`, constraint `1` is satisfied at `unconstrainedMin H F`, yet the unique optimal
   dual/KKT multiplier satisfies `0 < lamStar₁ 1`.
2. On `(A₂, B₂)`, constraint `1` is strictly violated at `unconstrainedMin H F`, yet the unique
   optimal dual/KKT multiplier has `lamStar₂ 1 = 0`. -/
theorem exists_counterexample_lm_property_unconstrained :
    let H : Matrix (Fin 2) (Fin 2) ℝ := 1
    let F : Fin 2 → ℝ := 0
    H.PosDef ∧
    (∃ (A₁ : Matrix (Fin 2) (Fin 2) ℝ) (B₁ uStar₁ lamStar₁ : Fin 2 → ℝ),
      (primalFeasibleSet A₁ B₁).Nonempty ∧
      (∀ Ch : Finset (Fin 2), (hardFeasibleSet A₁ B₁ Ch).Nonempty) ∧
      IsPrimalMinimizer H F A₁ B₁ uStar₁ ∧ 0 ≤ lamStar₁ ∧
      IsMaxOn (dualCost H F A₁ B₁) {lam : Fin 2 → ℝ | 0 ≤ lam} lamStar₁ ∧
      (∀ lam : Fin 2 → ℝ, 0 ≤ lam →
        IsMaxOn (dualCost H F A₁ B₁) {μ : Fin 2 → ℝ | 0 ≤ μ} lam → lam = lamStar₁) ∧
      (A₁ᵀ *ᵥ unconstrainedMin H F) 1 ≤ B₁ 1 ∧ 0 < lamStar₁ 1) ∧
    (∃ (A₂ : Matrix (Fin 2) (Fin 2) ℝ) (B₂ uStar₂ lamStar₂ : Fin 2 → ℝ),
      (primalFeasibleSet A₂ B₂).Nonempty ∧
      (∀ Ch : Finset (Fin 2), (hardFeasibleSet A₂ B₂ Ch).Nonempty) ∧
      IsPrimalMinimizer H F A₂ B₂ uStar₂ ∧ 0 ≤ lamStar₂ ∧
      IsMaxOn (dualCost H F A₂ B₂) {lam : Fin 2 → ℝ | 0 ≤ lam} lamStar₂ ∧
      (∀ lam : Fin 2 → ℝ, 0 ≤ lam →
        IsMaxOn (dualCost H F A₂ B₂) {μ : Fin 2 → ℝ | 0 ≤ μ} lam → lam = lamStar₂) ∧
      B₂ 1 < (A₂ᵀ *ᵥ unconstrainedMin H F) 1 ∧ lamStar₂ 1 = 0) := by
  refine ⟨Matrix.PosDef.one, ?_, ?_⟩
  · have hnn₁ : 0 ≤ (fun i : Fin 2 ↦ if i = 0 then (6 : ℝ) else 2) :=
      fun j ↦ by fin_cases j <;> norm_num
    obtain ⟨hne₁, hhard₁, hmin₁, hmax₁, hunique₁⟩ := coupled_kkt_package 1 (-1) 6 2
      (fun j ↦ by fin_cases j <;> simp only [coupledMatA, coupledRhsB, mulVec, dotProduct,
        Fin.sum_univ_two, transpose_apply, Matrix.of_apply, Fin.isValue, one_ne_zero,
        ↓reduceIte] <;> norm_num) hnn₁
      (by ext i; fin_cases i <;> simp only [coupledMatA, mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.of_apply, Pi.smul_apply, smul_eq_mul, Fin.isValue, one_ne_zero, ↓reduceIte] <;>
        norm_num)
      (fun j ↦ by fin_cases j <;> simp only [coupledMatA, coupledRhsB, mulVec, dotProduct,
        Fin.sum_univ_two, transpose_apply, Matrix.of_apply, Fin.isValue, one_ne_zero,
        ↓reduceIte] <;> norm_num)
    refine ⟨coupledMatA 1, coupledRhsB 1, _, _, hne₁, hhard₁, hmin₁, hnn₁, hmax₁, hunique₁, ?_,
      by norm_num⟩
    rw [unconstrainedMin_zero, mulVec_zero]; norm_num [coupledRhsB]
  · have hnn₂ : 0 ≤ (fun i : Fin 2 ↦ if i = 0 then (4 : ℝ) else 0) :=
      fun j ↦ by fin_cases j <;> norm_num
    obtain ⟨hne₂, hhard₂, hmin₂, hmax₂, hunique₂⟩ := coupled_kkt_package (-1) 0 4 0
      (fun j ↦ by fin_cases j <;> simp only [coupledMatA, coupledRhsB, mulVec, dotProduct,
        Fin.sum_univ_two, transpose_apply, Matrix.of_apply, Fin.isValue, one_ne_zero,
        ↓reduceIte] <;> norm_num) hnn₂
      (by ext i; fin_cases i <;> simp only [coupledMatA, mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.of_apply, Pi.smul_apply, smul_eq_mul, Fin.isValue, one_ne_zero, ↓reduceIte] <;>
        norm_num)
      (fun j ↦ by fin_cases j <;> simp only [coupledMatA, coupledRhsB, mulVec, dotProduct,
        Fin.sum_univ_two, transpose_apply, Matrix.of_apply, Fin.isValue, one_ne_zero,
        ↓reduceIte] <;> norm_num)
    refine ⟨coupledMatA (-1), coupledRhsB (-1), _, _, hne₂, hhard₂, hmin₂, hnn₂, hmax₂, hunique₂,
      ?_, by norm_num⟩
    rw [unconstrainedMin_zero, mulVec_zero]; norm_num [coupledRhsB]

end UnconstrainedAndKKT

/-! ### Section III-A & Remark 6: Nullspace Dual LP Criterion and Phase-1 Slack LP -/

section NullConeLPAndPhaseOne

/-- Nonnegative nullspace cone $\Lambda = \{\lambda \in \mathbb{R}^C \mid A\lambda = 0 \;\land\;
\lambda \ge 0\}$. -/
def nullCone {m C : ℕ} (A : Matrix (Fin m) (Fin C) ℝ) : Set (Fin C → ℝ) :=
  {lam | A *ᵥ lam = 0 ∧ 0 ≤ lam}
lemma nullCone_def {m C : ℕ} (A : Matrix (Fin m) (Fin C) ℝ) :
    nullCone A = {lam | A *ᵥ lam = 0 ∧ 0 ≤ lam} := rfl
@[simp, grind =] lemma mem_nullCone_iff {m C : ℕ} {A : Matrix (Fin m) (Fin C) ℝ}
    {lam : Fin C → ℝ} : lam ∈ nullCone A ↔ A *ᵥ lam = 0 ∧ 0 ≤ lam := Iff.rfl
/-- The zero multiplier vector belongs to `nullCone A`. -/
lemma zero_mem_nullCone {m C : ℕ} (A : Matrix (Fin m) (Fin C) ℝ) :
    (0 : Fin C → ℝ) ∈ nullCone A := ⟨mulVec_zero A, le_rfl⟩

/-- `nullCone A` is closed under nonnegative scalar multiplication. -/
theorem smul_mem_nullCone {m C : ℕ} {A : Matrix (Fin m) (Fin C) ℝ} {t : ℝ} {lam : Fin C → ℝ}
    (ht : 0 ≤ t) (hlam : lam ∈ nullCone A) : t • lam ∈ nullCone A :=
  ⟨by rw [mulVec_smul, hlam.1, smul_zero], fun j ↦ mul_nonneg ht (hlam.2 j)⟩

/-- Dual linear program objective $\lambda \mapsto -B^\top \lambda$ for QP feasibility
evaluation. -/
noncomputable def dualLpObj {C : ℕ} (B lam : Fin C → ℝ) : ℝ := -(B ⬝ᵥ lam)
lemma dualLpObj_def {C : ℕ} (B lam : Fin C → ℝ) : dualLpObj B lam = -(B ⬝ᵥ lam) := rfl
@[simp, grind =] lemma dualLpObj_zero_right {C : ℕ} (B : Fin C → ℝ) : dualLpObj B 0 = 0 := by
  simp [dualLpObj_def]

/-- Scaling homogeneity of `dualLpObj`. -/
theorem dualLpObj_smul {C : ℕ} (B : Fin C → ℝ) (t : ℝ) (lam : Fin C → ℝ) :
    dualLpObj B (t • lam) = t * dualLpObj B lam := by
  rw [dualLpObj_def, dualLpObj_def, dotProduct_smul, smul_eq_mul]; ring

/-- On `nullCone A`, `reducedDualObj H F A B lam` reduces to `dualLpObj B lam`. -/
theorem reducedDualObj_eq_dualLpObj_on_nullCone {m C : ℕ} (H : Matrix (Fin m) (Fin m) ℝ)
    (F : Fin m → ℝ) {A : Matrix (Fin m) (Fin C) ℝ} (B : Fin C → ℝ) {lam : Fin C → ℝ}
    (hlam : lam ∈ nullCone A) : reducedDualObj H F A B lam = dualLpObj B lam := by
  rw [reducedDualObj_def, dualLpObj_def, add_dotProduct, smul_dotProduct,
    transpose_mulVec_dotProduct, hlam.1]; simp

/-- On `nullCone A`, the full QP dual cost `dualCost` equals `dualLpObj B lam` minus the constant
$\tfrac{1}{4} F^\top H^{-1} F$. -/
theorem dualCost_eq_dualLpObj_on_nullCone {m C : ℕ} {H : Matrix (Fin m) (Fin m) ℝ}
    (hH : H.PosDef) (F : Fin m → ℝ) {A : Matrix (Fin m) (Fin C) ℝ} (B : Fin C → ℝ)
    {lam : Fin C → ℝ} (hlam : lam ∈ nullCone A) :
    dualCost H F A B lam = dualLpObj B lam - (1 / 4 : ℝ) * (F ⬝ᵥ (H⁻¹ *ᵥ F)) := by
  rw [dualCost_eq_reducedDualObj_sub hH, reducedDualObj_eq_dualLpObj_on_nullCone H F B hlam]

/-- Homogeneous cone boundedness equivalence: `dualLpObj B` is bounded above on `nullCone A` if
and only if `dualLpObj B lam ≤ 0` for every `lam ∈ nullCone A`. -/
theorem bddAbove_dualLpObj_nullCone_iff_forall_nonpos {m C : ℕ} (A : Matrix (Fin m) (Fin C) ℝ)
    (B : Fin C → ℝ) :
    BddAbove (dualLpObj B '' nullCone A) ↔ ∀ lam ∈ nullCone A, dualLpObj B lam ≤ 0 := by
  refine ⟨fun ⟨M, hM⟩ lam hlam ↦ ?_, fun h ↦ ⟨0, ?_⟩⟩
  · by_contra hpos; push Not at hpos
    have hM_nn : 0 ≤ M := by simpa using hM ⟨0, zero_mem_nullCone A, rfl⟩
    let t : ℝ := (M + 1) / dualLpObj B lam
    have hle := hM ⟨t • lam, smul_mem_nullCone (div_nonneg (by linarith) hpos.le) hlam, rfl⟩
    rw [dualLpObj_smul, div_mul_cancel₀ _ hpos.ne'] at hle; linarith
  · rintro _ ⟨lam, hlam, rfl⟩; exact h lam hlam

/-- Attainment equivalence on `nullCone A`: `dualLpObj B` is bounded above on `nullCone A` if and
only if it attains a global maximum on `nullCone A`. -/
theorem bddAbove_dualLpObj_nullCone_iff_exists_isMaxOn {m C : ℕ} (A : Matrix (Fin m) (Fin C) ℝ)
    (B : Fin C → ℝ) :
    BddAbove (dualLpObj B '' nullCone A) ↔
      ∃ lamTilde ∈ nullCone A, IsMaxOn (dualLpObj B) (nullCone A) lamTilde := by
  refine ⟨fun hbdd ↦ ⟨0, zero_mem_nullCone A, fun lam hlam ↦ ?_⟩,
    fun ⟨lamTilde, _, hmax⟩ ↦ ⟨dualLpObj B lamTilde, ?_⟩⟩
  · change dualLpObj B lam ≤ dualLpObj B 0; rw [dualLpObj_zero_right]
    exact (bddAbove_dualLpObj_nullCone_iff_forall_nonpos A B).mp hbdd lam hlam
  · rintro _ ⟨lam, hlam, rfl⟩; exact hmax hlam

/-- Equivalence between boundedness above of `dualCost H F A B` on `nullCone A` and boundedness
above of `dualLpObj B` on `nullCone A`. -/
theorem bddAbove_dualCost_nullCone_iff_bddAbove_dualLpObj {m C : ℕ}
    {H : Matrix (Fin m) (Fin m) ℝ} (hH : H.PosDef) (F : Fin m → ℝ)
    (A : Matrix (Fin m) (Fin C) ℝ) (B : Fin C → ℝ) :
    BddAbove (dualCost H F A B '' nullCone A) ↔ BddAbove (dualLpObj B '' nullCone A) := by
  let c : ℝ := (1 / 4 : ℝ) * (F ⬝ᵥ (H⁻¹ *ᵥ F))
  refine ⟨fun ⟨M, hM⟩ ↦ ⟨M + c, ?_⟩, fun ⟨M, hM⟩ ↦ ⟨M - c, ?_⟩⟩
  · rintro _ ⟨lam, hlam, rfl⟩; have hle : dualCost H F A B lam ≤ M := hM ⟨lam, hlam, rfl⟩
    rw [dualCost_eq_dualLpObj_on_nullCone hH F B hlam] at hle; dsimp [c]; linarith
  · rintro _ ⟨lam, hlam, rfl⟩; have hle : dualLpObj B lam ≤ M := hM ⟨lam, hlam, rfl⟩
    rw [dualCost_eq_dualLpObj_on_nullCone hH F B hlam]; dsimp [c]; linarith

/-- **Nullspace dual LP feasibility theorem (geometric form)**: the primal polyhedron
`primalFeasibleSet A B` is nonempty if and only if `dualLpObj B` is bounded above on
`nullCone A`. -/
theorem primalFeasible_iff_bddAbove_dualLp {m C : ℕ} (A : Matrix (Fin m) (Fin C) ℝ)
    (B : Fin C → ℝ) :
    (primalFeasibleSet A B).Nonempty ↔ BddAbove (dualLpObj B '' nullCone A) := by
  have hfm := Aᵀ.exists_mulVec_le_iff_not_exists_dual B; rw [transpose_transpose] at hfm
  have hne : (primalFeasibleSet A B).Nonempty ↔ ∃ u : Fin m → ℝ, Aᵀ *ᵥ u ≤ B := Iff.rfl
  rw [hne, hfm, bddAbove_dualLpObj_nullCone_iff_forall_nonpos]; push Not
  refine ⟨fun h lam hlam ↦ ?_, fun h lam hnn hA ↦ ?_⟩
  · have hge := h lam hlam.2 hlam.1; rw [dualLpObj_def, dotProduct_comm]; linarith
  · have hle := h lam ⟨hA, hnn⟩; rw [dualLpObj_def, dotProduct_comm] at hle; linarith

/-- **Nullspace dual LP feasibility theorem (QP minimizer form)**: for positive definite `H`, the
primal QP admits a global minimizer if and only if `dualLpObj B` is bounded above on
`nullCone A`. -/
theorem exists_isPrimalMinimizer_iff_bddAbove_dualLp {m C : ℕ} {H : Matrix (Fin m) (Fin m) ℝ}
    (hH : H.PosDef) (F : Fin m → ℝ) (A : Matrix (Fin m) (Fin C) ℝ) (B : Fin C → ℝ) :
    (∃ uStar, IsPrimalMinimizer H F A B uStar) ↔ BddAbove (dualLpObj B '' nullCone A) := by
  rw [exists_isPrimalMinimizer_iff_nonempty hH F A B, primalFeasible_iff_bddAbove_dualLp]

/-- **Nullspace dual LP feasibility theorem (attained-maximum and dual-cost form)**: for positive
definite `H`, the primal QP admits a global minimizer if and only if there exists a maximizer
`lamTilde ∈ nullCone A` of `dualLpObj B` on `nullCone A` with `dualCost H F A B` bounded above on
`nullCone A`. -/
theorem exists_isPrimalMinimizer_iff_exists_isMaxOn_dualLp {m C : ℕ}
    {H : Matrix (Fin m) (Fin m) ℝ} (hH : H.PosDef) (F : Fin m → ℝ)
    (A : Matrix (Fin m) (Fin C) ℝ) (B : Fin C → ℝ) :
    (∃ uStar, IsPrimalMinimizer H F A B uStar) ↔
      ∃ lamTilde ∈ nullCone A, IsMaxOn (dualLpObj B) (nullCone A) lamTilde ∧
        BddAbove (dualCost H F A B '' nullCone A) := by
  rw [exists_isPrimalMinimizer_iff_bddAbove_dualLp hH F A B]
  refine ⟨fun hbdd ↦ ?_, fun ⟨lamTilde, hmem, hmax, _⟩ ↦
    (bddAbove_dualLpObj_nullCone_iff_exists_isMaxOn A B).mpr ⟨lamTilde, hmem, hmax⟩⟩
  obtain ⟨lamTilde, hmem, hmax⟩ := (bddAbove_dualLpObj_nullCone_iff_exists_isMaxOn A B).mp hbdd
  exact ⟨lamTilde, hmem, hmax,
    (bddAbove_dualCost_nullCone_iff_bddAbove_dualLpObj hH F A B).mpr hbdd⟩

/-- Feasibility predicate $A^\top u - z \le B,\; z \ge 0$ for the classical slack-variable Phase-1
linear program. -/
def IsPhaseOneFeasible {m C : ℕ} (A : Matrix (Fin m) (Fin C) ℝ) (B : Fin C → ℝ)
    (u : Fin m → ℝ) (z : Fin C → ℝ) : Prop :=
  (∀ j, (Aᵀ *ᵥ u) j - z j ≤ B j) ∧ 0 ≤ z
lemma isPhaseOneFeasible_def {m C : ℕ} (A : Matrix (Fin m) (Fin C) ℝ) (B : Fin C → ℝ)
    (u : Fin m → ℝ) (z : Fin C → ℝ) :
    IsPhaseOneFeasible A B u z = ((∀ j, (Aᵀ *ᵥ u) j - z j ≤ B j) ∧ 0 ≤ z) := rfl
@[simp, grind =] lemma isPhaseOneFeasible_iff {m C : ℕ} {A : Matrix (Fin m) (Fin C) ℝ}
    {B : Fin C → ℝ} {u : Fin m → ℝ} {z : Fin C → ℝ} :
    IsPhaseOneFeasible A B u z ↔ (∀ j, (Aᵀ *ᵥ u) j - z j ≤ B j) ∧ 0 ≤ z := Iff.rfl
/-- With zero slack `z = 0`, Phase-1 feasibility coincides with `IsPrimalFeasible`. -/
@[grind =] lemma isPhaseOneFeasible_zero_right_iff {m C : ℕ} {A : Matrix (Fin m) (Fin C) ℝ}
    {B : Fin C → ℝ} {u : Fin m → ℝ} :
    IsPhaseOneFeasible A B u 0 ↔ IsPrimalFeasible A B u := by
  simp [isPhaseOneFeasible_iff, isPrimalFeasible_iff]

/-- The Phase-1 linear program is always feasible (`u = 0`, `z j = max 0 (-B j)`). -/
theorem exists_isPhaseOneFeasible {m C : ℕ} (A : Matrix (Fin m) (Fin C) ℝ) (B : Fin C → ℝ) :
    ∃ (u : Fin m → ℝ) (z : Fin C → ℝ), IsPhaseOneFeasible A B u z := by
  refine ⟨0, fun j ↦ max 0 (-B j), fun j ↦ ?_, fun j ↦ le_max_left 0 (-B j)⟩
  have hle : -B j ≤ max 0 (-B j) := le_max_right 0 (-B j)
  simp only [mulVec_zero, Pi.zero_apply, zero_sub]; linarith

/-- For nonnegative weights `0 ≤ c`, every Phase-1 feasible pair `(u, z)` has nonnegative objective
`0 ≤ c ⬝ᵥ z`. -/
theorem dotProduct_nonneg_of_isPhaseOneFeasible {m C : ℕ} {A : Matrix (Fin m) (Fin C) ℝ}
    {B c : Fin C → ℝ} {u : Fin m → ℝ} {z : Fin C → ℝ} (hc : 0 ≤ c)
    (h : IsPhaseOneFeasible A B u z) : 0 ≤ c ⬝ᵥ z :=
  Finset.sum_nonneg fun j _ ↦ mul_nonneg (hc j) (h.2 j)

/-- For strictly positive slack weights `∀ j, 0 < c j`, a Phase-1 feasible pair achieves
`c ⬝ᵥ z = 0` if and only if `primalFeasibleSet A B` is nonempty. -/
theorem primalFeasible_iff_exists_isPhaseOneFeasible_zero {m C : ℕ}
    (A : Matrix (Fin m) (Fin C) ℝ) (B : Fin C → ℝ) {c : Fin C → ℝ} (hc : ∀ j, 0 < c j) :
    (∃ u z, IsPhaseOneFeasible A B u z ∧ c ⬝ᵥ z = 0) ↔ (primalFeasibleSet A B).Nonempty := by
  refine ⟨?_, fun ⟨u, hu⟩ ↦ ⟨u, 0, isPhaseOneFeasible_zero_right_iff.mpr hu, dotProduct_zero c⟩⟩
  rintro ⟨u, z, hfeas, hzero⟩
  have hnn : ∀ j ∈ Finset.univ, 0 ≤ c j * z j := fun j _ ↦ mul_nonneg (hc j).le (hfeas.2 j)
  have hz0 : z = 0 := funext fun j ↦
    (mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg hnn).mp hzero j
      (Finset.mem_univ j))).resolve_left (hc j).ne'
  subst hz0; exact ⟨u, isPhaseOneFeasible_zero_right_iff.mp hfeas⟩

/-- For strictly positive slack weights `∀ j, 0 < c j`, the optimal value (`sInf`) of the Phase-1
linear program equals `0` if and only if `primalFeasibleSet A B` is nonempty. -/
theorem primalFeasible_iff_phaseOne_opt_zero {m C : ℕ} (A : Matrix (Fin m) (Fin C) ℝ)
    (B : Fin C → ℝ) {c : Fin C → ℝ} (hc : ∀ j, 0 < c j) :
    sInf {t : ℝ | ∃ u z, IsPhaseOneFeasible A B u z ∧ c ⬝ᵥ z = t} = 0 ↔
      (primalFeasibleSet A B).Nonempty := by
  let S : Set ℝ := {t : ℝ | ∃ u z, IsPhaseOneFeasible A B u z ∧ c ⬝ᵥ z = t}
  have hS_bdd : BddBelow S := by
    refine ⟨0, ?_⟩; rintro _ ⟨_, _, hfeas, rfl⟩
    exact dotProduct_nonneg_of_isPhaseOneFeasible (fun j ↦ (hc j).le) hfeas
  obtain ⟨u₀, z₀, h₀⟩ := exists_isPhaseOneFeasible A B
  have hS_ne : S.Nonempty := ⟨c ⬝ᵥ z₀, u₀, z₀, h₀, rfl⟩
  refine ⟨fun hinf ↦ ?_, fun ⟨u, hu⟩ ↦ ?_⟩
  · by_contra hinfeas
    have hnot_bdd := mt (primalFeasible_iff_bddAbove_dualLp A B).mpr hinfeas
    rw [bddAbove_dualLpObj_nullCone_iff_forall_nonpos] at hnot_bdd; push Not at hnot_bdd
    obtain ⟨lam, hlam, hpos_lp⟩ := hnot_bdd
    have hne_lam : ∃ j₀ : Fin C, lam j₀ ≠ 0 := by
      by_contra hall0; push Not at hall0
      have hlam0 : lam = 0 := funext hall0; subst hlam0; simp at hpos_lp
    obtain ⟨j₀, _⟩ := hne_lam
    let cMin : ℝ := Finset.univ.inf' ⟨j₀, Finset.mem_univ j₀⟩ c
    have hcMin_pos : 0 < cMin :=
      (Finset.lt_inf'_iff ⟨j₀, Finset.mem_univ j₀⟩).mpr fun j _ ↦ hc j
    let M : ℝ := 1 + ∑ j : Fin C, lam j
    have hsum_nn : 0 ≤ ∑ j : Fin C, lam j := Finset.sum_nonneg fun j _ ↦ hlam.2 j
    have hM_pos : 0 < M := by dsimp [M]; linarith
    let α : ℝ := cMin / M
    have hα_pos : 0 < α := div_pos hcMin_pos hM_pos
    have hα_le : ∀ j : Fin C, α * lam j ≤ c j := fun j ↦ by
      have hlam_le : lam j ≤ M := by
        have hs := Finset.single_le_sum (fun k _ ↦ hlam.2 k) (Finset.mem_univ j)
        dsimp [M]; linarith
      calc α * lam j ≤ (cMin / M) * M := mul_le_mul_of_nonneg_left hlam_le hα_pos.le
        _ = cMin := div_mul_cancel₀ cMin hM_pos.ne'
        _ ≤ c j := Finset.inf'_le c (Finset.mem_univ j)
    have hlb : ∀ t ∈ S, α * dualLpObj B lam ≤ t := by
      rintro _ ⟨u, z, huz, rfl⟩
      have hsum_ineq : ∑ j : Fin C, lam j * ((Aᵀ *ᵥ u) j - z j) ≤ ∑ j : Fin C, lam j * B j :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (huz.1 j) (hlam.2 j)
      have hlhs : ∑ j : Fin C, lam j * ((Aᵀ *ᵥ u) j - z j) = -(lam ⬝ᵥ z) := by
        have hAu : (Aᵀ *ᵥ u) ⬝ᵥ lam = 0 := by
          rw [transpose_mulVec_dotProduct, hlam.1, dotProduct_zero]
        have hsplit : ∑ j : Fin C, lam j * ((Aᵀ *ᵥ u) j - z j) =
            (Aᵀ *ᵥ u) ⬝ᵥ lam - lam ⬝ᵥ z := by
          simp only [dotProduct, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
        rw [hsplit, hAu, zero_sub]
      have hrhs : ∑ j : Fin C, lam j * B j = -dualLpObj B lam := by
        simp only [dualLpObj_def, neg_neg, dotProduct]
        exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
      rw [hlhs, hrhs] at hsum_ineq
      calc α * dualLpObj B lam ≤ α * (lam ⬝ᵥ z) :=
            mul_le_mul_of_nonneg_left (by linarith) hα_pos.le
        _ = ∑ j : Fin C, (α * lam j) * z j := by
            simp only [dotProduct, Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ ↦ by ring
        _ ≤ ∑ j : Fin C, c j * z j :=
            Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hα_le j) (huz.2 j)
        _ = c ⬝ᵥ z := rfl
    linarith [mul_pos hα_pos hpos_lp, le_csInf hS_ne hlb]
  · have h0S : (0 : ℝ) ∈ S := ⟨u, 0, isPhaseOneFeasible_zero_right_iff.mpr hu, dotProduct_zero c⟩
    exact le_antisymm (csInf_le hS_bdd h0S)
      (le_csInf hS_ne fun _ ⟨_, _, hfeas, hcz⟩ ↦
        hcz ▸ dotProduct_nonneg_of_isPhaseOneFeasible (fun j ↦ (hc j).le) hfeas)

/-- Equivalence between a zero optimal value of the Phase-1 slack LP and boundedness above of the
nullspace dual LP `dualLpObj B` on `nullCone A`. -/
theorem phaseOne_opt_zero_iff_bddAbove_dualLp {m C : ℕ} (A : Matrix (Fin m) (Fin C) ℝ)
    (B : Fin C → ℝ) {c : Fin C → ℝ} (hc : ∀ j, 0 < c j) :
    sInf {t : ℝ | ∃ u z, IsPhaseOneFeasible A B u z ∧ c ⬝ᵥ z = t} = 0 ↔
      BddAbove (dualLpObj B '' nullCone A) := by
  rw [primalFeasible_iff_phaseOne_opt_zero A B hc, primalFeasible_iff_bddAbove_dualLp]

end NullConeLPAndPhaseOne

end Papers.arxiv_2502_12005
