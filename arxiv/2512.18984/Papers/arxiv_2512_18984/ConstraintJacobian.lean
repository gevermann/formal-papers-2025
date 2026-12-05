module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amlan Sinha, Ryne Beeson, "Bi-Level Optimal
   Control Framework For Missed-Thrust-Design With First-Order Bounds On Maximum
   Missed-Thrust-Duration", arXiv:2512.18984, https://arxiv.org/abs/2512.18984v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_18984.DiscreteNLPLQR
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Global Constraint Vector, Multiple-Shooting Continuity Jacobian, and Stencil Maps

Formalizes the global NLP decision-vector representation, multiple-shooting continuity Fréchet
derivative and banded sparsity, and global constraint maps across all eight transcribed constraint
classes from `arXiv:2512.18984v1` (Section 5.3, `fig:jacobian_sparsity`), under standard Lean
axioms (active-stencil Fréchet derivatives for the remaining global constraint maps and `O(ε²)`
central finite-difference verification are in `GlobalConstraintSparsity.lean` and
`FiniteDifferenceVerification.lean`):

* **Global NLP decision vector (`NLPDecisionVec`)**: product space
  `z = (T†, X†, U†, Tω, Xω, Uω, Λω)` over reference segments `Fin Nref` and realization segments
  `Fin Nω`, equipped with continuous linear coordinate projections (`projTref`, `projXref`,
  `projUref`, `projTω`, `projXω`, `projUω`, `projΛω`) and slice updates (`updateTref`–`updateΛω`).
* **Multiple-shooting continuity sparsity and global constraint maps (`fig:jacobian_sparsity`)**:
  `shootingContinuityResidual` (`continuity_fderiv_sparse`,
  `hasFDerivAt_shootingContinuityResidual`), plus full-vector constraint maps `zRefInitialCon`,
  `zRealInitialCon`, `zRefContinuityCon`, `zRealContinuityCon`, `zRefTerminalCon`,
  `zRealTerminalCon`, `zMTEOutageCon`, `zRefObstacleCon`, `zRealObstacleCon`, `zRefStateBoxCon`,
  `zRealStateBoxCon`, `zRefCtrlBoxCon`, `zRealCtrlBoxCon`, `zLLStationarityCon`,
  `zLLCostateRecursionCon`, and `zLLTransversalityCon`, with exact equivalence to
  `IsSingleLevelTranscribedNLPFeasible` (`isSingleLevelTranscribedNLPFeasible_iff_zCon`).

## Source correspondence & errata

* `sections/experimental_results.tex` (Section 5.3, `fig:jacobian_sparsity`).
* Source discrepancies: None.
-/

public section

open Filter MeasureTheory Set
open scoped BigOperators InnerProductSpace Matrix Topology intervalIntegral

namespace Papers.arxiv_2512_18984

/-! ### 1. Global NLP Decision Vector, Coordinate Projections, and Slice Updates -/

section DecisionVector

/-- Global transcribed single-level NLP decision vector `z = (T†, X†, U†, Tω, Xω, Uω, Λω)` over
reference grid `Fin Nref` and realization grid `Fin Nω`. -/
abbrev NLPDecisionVec (Nref Nω : ℕ) (E U Λ : Type*) : Type _ :=
  ℝ × (Fin (Nref + 1) → E) × (Fin Nref → U) ×
    ℝ × (Fin (Nω + 1) → E) × (Fin Nω → U) × (Fin (Nω + 1) → Λ)

section CoordinateProjections

variable {Nref Nω : ℕ} {E U Λ : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]

/-- Continuous linear projection extracting the nominal flight time `T† = z.1`. -/
def projTref : NLPDecisionVec Nref Nω E U Λ →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ _ _
theorem projTref_def :
    (projTref : NLPDecisionVec Nref Nω E U Λ →L[ℝ] ℝ) = ContinuousLinearMap.fst ℝ _ _ := by rfl
@[simp, grind =] theorem projTref_apply (z : NLPDecisionVec Nref Nω E U Λ) :
    projTref z = z.1 := by rfl

/-- Continuous linear projection extracting the `k`-th nominal boundary state `X†_k`. -/
def projXref (k : Fin (Nref + 1)) : NLPDecisionVec Nref Nω E U Λ →L[ℝ] E :=
  (ContinuousLinearMap.proj k).comp
    ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))
theorem projXref_def (k : Fin (Nref + 1)) :
    (projXref k : NLPDecisionVec Nref Nω E U Λ →L[ℝ] E) = (ContinuousLinearMap.proj k).comp
      ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)) := by rfl
@[simp, grind =] theorem projXref_apply (k : Fin (Nref + 1)) (z : NLPDecisionVec Nref Nω E U Λ) :
    projXref k z = z.2.1 k := by rfl

/-- Continuous linear projection extracting the full nominal control profile `U†`. -/
def projUrefBlock : NLPDecisionVec Nref Nω E U Λ →L[ℝ] (Fin Nref → U) :=
  (ContinuousLinearMap.fst ℝ _ _).comp
    ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))
@[simp, grind =] theorem projUrefBlock_apply (z : NLPDecisionVec Nref Nω E U Λ) :
    projUrefBlock z = z.2.2.1 := by rfl

/-- Continuous linear projection extracting the `k`-th nominal segment control `U†_k`. -/
def projUref (k : Fin Nref) : NLPDecisionVec Nref Nω E U Λ →L[ℝ] U :=
  (ContinuousLinearMap.proj k).comp projUrefBlock
theorem projUref_def (k : Fin Nref) : (projUref k : NLPDecisionVec Nref Nω E U Λ →L[ℝ] U) =
    (ContinuousLinearMap.proj k).comp projUrefBlock := by rfl
@[simp, grind =] theorem projUref_apply (k : Fin Nref) (z : NLPDecisionVec Nref Nω E U Λ) :
    projUref k z = z.2.2.1 k := by rfl

/-- Continuous linear projection extracting the realization flight time `Tω`. -/
def projTω : NLPDecisionVec Nref Nω E U Λ →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ _ _).comp ((ContinuousLinearMap.snd ℝ _ _).comp
    ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)))
theorem projTω_def : (projTω : NLPDecisionVec Nref Nω E U Λ →L[ℝ] ℝ) =
    (ContinuousLinearMap.fst ℝ _ _).comp ((ContinuousLinearMap.snd ℝ _ _).comp
      ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))) := by rfl
@[simp, grind =] theorem projTω_apply (z : NLPDecisionVec Nref Nω E U Λ) :
    projTω z = z.2.2.2.1 := by rfl

/-- Continuous linear projection extracting the `k`-th realization boundary state `Xω_k`. -/
def projXω (k : Fin (Nω + 1)) : NLPDecisionVec Nref Nω E U Λ →L[ℝ] E :=
  (ContinuousLinearMap.proj k).comp ((ContinuousLinearMap.fst ℝ _ _).comp
    ((ContinuousLinearMap.snd ℝ _ _).comp ((ContinuousLinearMap.snd ℝ _ _).comp
      ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)))))
theorem projXω_def (k : Fin (Nω + 1)) : (projXω k : NLPDecisionVec Nref Nω E U Λ →L[ℝ] E) =
    (ContinuousLinearMap.proj k).comp ((ContinuousLinearMap.fst ℝ _ _).comp
      ((ContinuousLinearMap.snd ℝ _ _).comp ((ContinuousLinearMap.snd ℝ _ _).comp
        ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))))) := by rfl
@[simp, grind =] theorem projXω_apply (k : Fin (Nω + 1)) (z : NLPDecisionVec Nref Nω E U Λ) :
    projXω k z = z.2.2.2.2.1 k := by rfl

/-- Continuous linear projection extracting the `k`-th realization segment control `Uω_k`. -/
def projUω (k : Fin Nω) : NLPDecisionVec Nref Nω E U Λ →L[ℝ] U :=
  (ContinuousLinearMap.proj k).comp ((ContinuousLinearMap.fst ℝ _ _).comp
    ((ContinuousLinearMap.snd ℝ _ _).comp ((ContinuousLinearMap.snd ℝ _ _).comp
      ((ContinuousLinearMap.snd ℝ _ _).comp
        ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))))))
theorem projUω_def (k : Fin Nω) : (projUω k : NLPDecisionVec Nref Nω E U Λ →L[ℝ] U) =
    (ContinuousLinearMap.proj k).comp ((ContinuousLinearMap.fst ℝ _ _).comp
      ((ContinuousLinearMap.snd ℝ _ _).comp ((ContinuousLinearMap.snd ℝ _ _).comp
        ((ContinuousLinearMap.snd ℝ _ _).comp
          ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)))))) := by rfl
@[simp, grind =] theorem projUω_apply (k : Fin Nω) (z : NLPDecisionVec Nref Nω E U Λ) :
    projUω k z = z.2.2.2.2.2.1 k := by rfl

/-- Continuous linear projection extracting the `k`-th realization discrete costate `Λω_k`. -/
def projΛω (k : Fin (Nω + 1)) : NLPDecisionVec Nref Nω E U Λ →L[ℝ] Λ :=
  (ContinuousLinearMap.proj k).comp ((ContinuousLinearMap.snd ℝ _ _).comp
    ((ContinuousLinearMap.snd ℝ _ _).comp ((ContinuousLinearMap.snd ℝ _ _).comp
      ((ContinuousLinearMap.snd ℝ _ _).comp
        ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))))))
theorem projΛω_def (k : Fin (Nω + 1)) : (projΛω k : NLPDecisionVec Nref Nω E U Λ →L[ℝ] Λ) =
    (ContinuousLinearMap.proj k).comp ((ContinuousLinearMap.snd ℝ _ _).comp
      ((ContinuousLinearMap.snd ℝ _ _).comp ((ContinuousLinearMap.snd ℝ _ _).comp
        ((ContinuousLinearMap.snd ℝ _ _).comp
          ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)))))) := by rfl
@[simp, grind =] theorem projΛω_apply (k : Fin (Nω + 1)) (z : NLPDecisionVec Nref Nω E U Λ) :
    projΛω k z = z.2.2.2.2.2.2 k := by rfl

end CoordinateProjections

section SliceUpdates

variable {Nref Nω : ℕ} {E U Λ : Type*}

/-- Coordinate update replacing nominal flight time `T†` in `z`. -/
def updateTref (z : NLPDecisionVec Nref Nω E U Λ) (t : ℝ) : NLPDecisionVec Nref Nω E U Λ :=
  (t, z.2)
theorem updateTref_def (z : NLPDecisionVec Nref Nω E U Λ) (t : ℝ) :
    updateTref z t = (t, z.2) := by rfl
@[simp, grind =] theorem updateTref_apply (z : NLPDecisionVec Nref Nω E U Λ) (t : ℝ) :
    updateTref z t = (t, z.2) := by rfl

/-- Coordinate update replacing nominal state node `X†_j` in `z`. -/
def updateXref (z : NLPDecisionVec Nref Nω E U Λ) (j : Fin (Nref + 1)) (x : E) :
    NLPDecisionVec Nref Nω E U Λ := (z.1, Function.update z.2.1 j x, z.2.2)
theorem updateXref_def (z : NLPDecisionVec Nref Nω E U Λ) (j : Fin (Nref + 1)) (x : E) :
    updateXref z j x = (z.1, Function.update z.2.1 j x, z.2.2) := by rfl
@[simp, grind =] theorem updateXref_apply (z : NLPDecisionVec Nref Nω E U Λ)
    (j : Fin (Nref + 1)) (x : E) :
    updateXref z j x = (z.1, Function.update z.2.1 j x, z.2.2) := by rfl

/-- Coordinate update replacing nominal segment control `U†_j` in `z`. -/
def updateUref (z : NLPDecisionVec Nref Nω E U Λ) (j : Fin Nref) (u : U) :
    NLPDecisionVec Nref Nω E U Λ := (z.1, z.2.1, Function.update z.2.2.1 j u, z.2.2.2)
theorem updateUref_def (z : NLPDecisionVec Nref Nω E U Λ) (j : Fin Nref) (u : U) :
    updateUref z j u = (z.1, z.2.1, Function.update z.2.2.1 j u, z.2.2.2) := by rfl
@[simp, grind =] theorem updateUref_apply (z : NLPDecisionVec Nref Nω E U Λ) (j : Fin Nref)
    (u : U) :
    updateUref z j u = (z.1, z.2.1, Function.update z.2.2.1 j u, z.2.2.2) := by rfl

/-- Coordinate update replacing realization flight time `Tω` in `z`. -/
def updateTω (z : NLPDecisionVec Nref Nω E U Λ) (t : ℝ) : NLPDecisionVec Nref Nω E U Λ :=
  (z.1, z.2.1, z.2.2.1, t, z.2.2.2.2)
theorem updateTω_def (z : NLPDecisionVec Nref Nω E U Λ) (t : ℝ) :
    updateTω z t = (z.1, z.2.1, z.2.2.1, t, z.2.2.2.2) := by rfl
@[simp, grind =] theorem updateTω_apply (z : NLPDecisionVec Nref Nω E U Λ) (t : ℝ) :
    updateTω z t = (z.1, z.2.1, z.2.2.1, t, z.2.2.2.2) := by rfl

/-- Coordinate update replacing realization state node `Xω_j` in `z`. -/
def updateXω (z : NLPDecisionVec Nref Nω E U Λ) (j : Fin (Nω + 1)) (x : E) :
    NLPDecisionVec Nref Nω E U Λ :=
  (z.1, z.2.1, z.2.2.1, z.2.2.2.1, Function.update z.2.2.2.2.1 j x, z.2.2.2.2.2)
theorem updateXω_def (z : NLPDecisionVec Nref Nω E U Λ) (j : Fin (Nω + 1)) (x : E) :
    updateXω z j x =
      (z.1, z.2.1, z.2.2.1, z.2.2.2.1, Function.update z.2.2.2.2.1 j x, z.2.2.2.2.2) := by rfl
@[simp, grind =] theorem updateXω_apply (z : NLPDecisionVec Nref Nω E U Λ) (j : Fin (Nω + 1))
    (x : E) :
    updateXω z j x =
      (z.1, z.2.1, z.2.2.1, z.2.2.2.1, Function.update z.2.2.2.2.1 j x, z.2.2.2.2.2) := by rfl

/-- Coordinate update replacing realization segment control `Uω_j` in `z`. -/
def updateUω (z : NLPDecisionVec Nref Nω E U Λ) (j : Fin Nω) (u : U) :
    NLPDecisionVec Nref Nω E U Λ :=
  (z.1, z.2.1, z.2.2.1, z.2.2.2.1, z.2.2.2.2.1, Function.update z.2.2.2.2.2.1 j u, z.2.2.2.2.2.2)
theorem updateUω_def (z : NLPDecisionVec Nref Nω E U Λ) (j : Fin Nω) (u : U) :
    updateUω z j u =
      (z.1, z.2.1, z.2.2.1, z.2.2.2.1, z.2.2.2.2.1, Function.update z.2.2.2.2.2.1 j u,
        z.2.2.2.2.2.2) := by rfl
@[simp, grind =] theorem updateUω_apply (z : NLPDecisionVec Nref Nω E U Λ) (j : Fin Nω)
    (u : U) :
    updateUω z j u =
      (z.1, z.2.1, z.2.2.1, z.2.2.2.1, z.2.2.2.2.1, Function.update z.2.2.2.2.2.1 j u,
        z.2.2.2.2.2.2) := by rfl

/-- Coordinate update replacing realization costate node `Λω_j` in `z`. -/
def updateΛω (z : NLPDecisionVec Nref Nω E U Λ) (j : Fin (Nω + 1)) (lam : Λ) :
    NLPDecisionVec Nref Nω E U Λ :=
  (z.1, z.2.1, z.2.2.1, z.2.2.2.1, z.2.2.2.2.1, z.2.2.2.2.2.1, Function.update z.2.2.2.2.2.2 j lam)
theorem updateΛω_def (z : NLPDecisionVec Nref Nω E U Λ) (j : Fin (Nω + 1)) (lam : Λ) :
    updateΛω z j lam =
      (z.1, z.2.1, z.2.2.1, z.2.2.2.1, z.2.2.2.2.1, z.2.2.2.2.2.1,
        Function.update z.2.2.2.2.2.2 j lam) := by rfl
@[simp, grind =] theorem updateΛω_apply (z : NLPDecisionVec Nref Nω E U Λ) (j : Fin (Nω + 1))
    (lam : Λ) :
    updateΛω z j lam =
      (z.1, z.2.1, z.2.2.1, z.2.2.2.1, z.2.2.2.2.1, z.2.2.2.2.2.1,
        Function.update z.2.2.2.2.2.2 j lam) := by rfl

end SliceUpdates

end DecisionVector

/-! ### 2. Local Continuity Sparsity and Global Constraint Maps Across All Eight Classes -/

section ConstraintMapsAndSparsity

/-- Multiple-shooting continuity constraint map `c_k(X, U) = X (k + 1) - Φ_k(X k, U k)` on the
product decision space `(Fin (N + 1) → E) × (Fin N → U)`. -/
def shootingContinuityResidual {E U : Type*} [Sub E] {N : ℕ} (Φ : Fin N → E → U → E) (k : Fin N)
    (z : (Fin (N + 1) → E) × (Fin N → U)) : E := z.1 k.succ - Φ k (z.1 k.castSucc) (z.2 k)
theorem shootingContinuityResidual_def {E U : Type*} [Sub E] {N : ℕ} (Φ : Fin N → E → U → E)
    (k : Fin N) :
    shootingContinuityResidual Φ k = fun z ↦ z.1 k.succ - Φ k (z.1 k.castSucc) (z.2 k) := by rfl
@[simp, grind =] theorem shootingContinuityResidual_apply {E U : Type*} [Sub E] {N : ℕ}
    (Φ : Fin N → E → U → E) (k : Fin N) (z : (Fin (N + 1) → E) × (Fin N → U)) :
    shootingContinuityResidual Φ k z = z.1 k.succ - Φ k (z.1 k.castSucc) (z.2 k) := by rfl

section TwoBlockContinuitySparsity

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- **Multiple-shooting Jacobian sparsity**: for `c_k(X, U) = X (k + 1) - Φ_k (X k) (U k)`, the
partial Fréchet derivative with respect to state `X j` vanishes whenever
`j ≠ k.castSucc ∧ j ≠ k.succ`, and with respect to control `U j` whenever `j ≠ k`. -/
theorem continuity_fderiv_sparse {N : ℕ} (Φ : Fin N → E → U → E) (k : Fin N)
    (X : Fin (N + 1) → E) (U_ctrl : Fin N → U) :
    (∀ j : Fin (N + 1), j ≠ k.castSucc → j ≠ k.succ →
      fderiv ℝ (fun xj : E ↦ shootingContinuityResidual Φ k (Function.update X j xj, U_ctrl))
        (X j) = 0) ∧
    (∀ j : Fin N, j ≠ k →
      fderiv ℝ (fun uj : U ↦ shootingContinuityResidual Φ k (X, Function.update U_ctrl j uj))
        (U_ctrl j) = 0) := by
  refine ⟨fun j hjk0 hjk1 ↦ ?_, fun j hjk ↦ ?_⟩
  · rw [show (fun xj : E ↦ shootingContinuityResidual Φ k (Function.update X j xj, U_ctrl)) =
        fun _ ↦ X k.succ - Φ k (X k.castSucc) (U_ctrl k) from funext fun _ ↦ by
      simp [shootingContinuityResidual_apply, Function.update_of_ne hjk1.symm,
        Function.update_of_ne hjk0.symm]]
    exact fderiv_const_apply _
  · rw [show (fun uj : U ↦ shootingContinuityResidual Φ k (X, Function.update U_ctrl j uj)) =
        fun _ ↦ X k.succ - Φ k (X k.castSucc) (U_ctrl k) from funext fun _ ↦ by
      simp [shootingContinuityResidual_apply, Function.update_of_ne hjk.symm]]
    exact fderiv_const_apply _

/-- Exact total Fréchet derivative and block sparsity of `shootingContinuityResidual Φ k`: when
`Φ k` has joint Fréchet derivative `DΦ` at `(X k.castSucc, U_ctrl k)`, the derivative along
`(δX, δU)` depends only on `(δX k.succ, δX k.castSucc, δU k)` and vanishes off those nodes. -/
theorem hasFDerivAt_shootingContinuityResidual {N : ℕ} (Φ : Fin N → E → U → E) (k : Fin N)
    (X : Fin (N + 1) → E) (U_ctrl : Fin N → U) {DΦ : E × U →L[ℝ] E}
    (hΦ : HasFDerivAt (fun p : E × U ↦ Φ k p.1 p.2) DΦ (X k.castSucc, U_ctrl k)) :
    let L_succ : ((Fin (N + 1) → E) × (Fin N → U)) →L[ℝ] E :=
      (ContinuousLinearMap.proj k.succ).comp (ContinuousLinearMap.fst ℝ _ _)
    let L_arg : ((Fin (N + 1) → E) × (Fin N → U)) →L[ℝ] E × U :=
      ((ContinuousLinearMap.proj k.castSucc).comp (ContinuousLinearMap.fst ℝ _ _)).prod
        ((ContinuousLinearMap.proj k).comp (ContinuousLinearMap.snd ℝ _ _))
    HasFDerivAt (shootingContinuityResidual Φ k) (L_succ - DΦ.comp L_arg) (X, U_ctrl) ∧
      (∀ δX δU, δX k.castSucc = 0 → δX k.succ = 0 → δU k = 0 →
        fderiv ℝ (shootingContinuityResidual Φ k) (X, U_ctrl) (δX, δU) = 0) := by
  intro L_succ L_arg
  have hderiv :
      HasFDerivAt (shootingContinuityResidual Φ k) (L_succ - DΦ.comp L_arg) (X, U_ctrl) := by
    have hfn : shootingContinuityResidual Φ k =
        ⇑L_succ - (fun p : E × U ↦ Φ k p.1 p.2) ∘ ⇑L_arg := rfl
    rw [hfn]; exact L_succ.hasFDerivAt.sub (hΦ.comp (X, U_ctrl) L_arg.hasFDerivAt)
  refine ⟨hderiv, fun δX δU h0 h1 hu ↦ ?_⟩
  rw [hderiv.fderiv]
  have hL_succ : L_succ (δX, δU) = 0 := h1
  have hL_arg : L_arg (δX, δU) = 0 := Prod.ext h0 hu
  simp [hL_succ, hL_arg]

end TwoBlockContinuitySparsity

section GlobalConstraintDefs

variable {Nref Nω : ℕ} {E U Λ : Type*}

/-- Global nominal initial-state constraint `X†_0 - x₀`. -/
def zRefInitialCon [Sub E] (x₀ : E) (z : NLPDecisionVec Nref Nω E U Λ) : E := z.2.1 0 - x₀
theorem zRefInitialCon_def [Sub E] (x₀ : E) :
    (zRefInitialCon x₀ : NLPDecisionVec Nref Nω E U Λ → E) = fun z ↦ z.2.1 0 - x₀ := by rfl
@[simp, grind =] theorem zRefInitialCon_apply [Sub E] (x₀ : E) (z : NLPDecisionVec Nref Nω E U Λ) :
    zRefInitialCon x₀ z = z.2.1 0 - x₀ := by rfl

/-- Global realization initial-state constraint `Xω_0 - Φinit T† x₀ U†` coupling realization
initial state to nominal flight time and nominal controls. -/
def zRealInitialCon [Sub E] (Φinit : ℝ → E → (Fin Nref → U) → E) (x₀ : E)
    (z : NLPDecisionVec Nref Nω E U Λ) : E := z.2.2.2.2.1 0 - Φinit z.1 x₀ z.2.2.1
theorem zRealInitialCon_def [Sub E] (Φinit : ℝ → E → (Fin Nref → U) → E) (x₀ : E) :
    (zRealInitialCon Φinit x₀ : NLPDecisionVec Nref Nω E U Λ → E) =
      fun z ↦ z.2.2.2.2.1 0 - Φinit z.1 x₀ z.2.2.1 := by rfl
@[simp, grind =] theorem zRealInitialCon_apply [Sub E] (Φinit : ℝ → E → (Fin Nref → U) → E)
    (x₀ : E) (z : NLPDecisionVec Nref Nω E U Λ) :
    zRealInitialCon Φinit x₀ z = z.2.2.2.2.1 0 - Φinit z.1 x₀ z.2.2.1 := by rfl

/-- Global nominal continuity constraint `X†_{k+1} - Φref_k(T†, X†_k, U†_k)`. -/
def zRefContinuityCon [Sub E] (Φref : Fin Nref → ℝ → E → U → E) (k : Fin Nref)
    (z : NLPDecisionVec Nref Nω E U Λ) : E :=
  z.2.1 k.succ - Φref k z.1 (z.2.1 k.castSucc) (z.2.2.1 k)
theorem zRefContinuityCon_def [Sub E] (Φref : Fin Nref → ℝ → E → U → E) (k : Fin Nref) :
    (zRefContinuityCon Φref k : NLPDecisionVec Nref Nω E U Λ → E) =
      fun z ↦ z.2.1 k.succ - Φref k z.1 (z.2.1 k.castSucc) (z.2.2.1 k) := by rfl
@[simp, grind =] theorem zRefContinuityCon_apply [Sub E] (Φref : Fin Nref → ℝ → E → U → E)
    (k : Fin Nref) (z : NLPDecisionVec Nref Nω E U Λ) :
    zRefContinuityCon Φref k z = z.2.1 k.succ - Φref k z.1 (z.2.1 k.castSucc) (z.2.2.1 k) := by
  rfl

/-- Global realization continuity constraint `Xω_{k+1} - Φω_k(Tω, Xω_k, Uω_k)`. -/
def zRealContinuityCon [Sub E] (Φω : Fin Nω → ℝ → E → U → E) (k : Fin Nω)
    (z : NLPDecisionVec Nref Nω E U Λ) : E :=
  z.2.2.2.2.1 k.succ - Φω k z.2.2.2.1 (z.2.2.2.2.1 k.castSucc) (z.2.2.2.2.2.1 k)
theorem zRealContinuityCon_def [Sub E] (Φω : Fin Nω → ℝ → E → U → E) (k : Fin Nω) :
    (zRealContinuityCon Φω k : NLPDecisionVec Nref Nω E U Λ → E) = fun z ↦
      z.2.2.2.2.1 k.succ - Φω k z.2.2.2.1 (z.2.2.2.2.1 k.castSucc) (z.2.2.2.2.2.1 k) := by rfl
@[simp, grind =] theorem zRealContinuityCon_apply [Sub E] (Φω : Fin Nω → ℝ → E → U → E)
    (k : Fin Nω) (z : NLPDecisionVec Nref Nω E U Λ) :
    zRealContinuityCon Φω k z =
      z.2.2.2.2.1 k.succ - Φω k z.2.2.2.1 (z.2.2.2.2.1 k.castSucc) (z.2.2.2.2.2.1 k) := by rfl

/-- Global nominal terminal-state constraint `X†_{Nref} - x₁`. -/
def zRefTerminalCon [Sub E] (x₁ : E) (z : NLPDecisionVec Nref Nω E U Λ) : E :=
  z.2.1 (Fin.last Nref) - x₁
theorem zRefTerminalCon_def [Sub E] (x₁ : E) :
    (zRefTerminalCon x₁ : NLPDecisionVec Nref Nω E U Λ → E) =
      fun z ↦ z.2.1 (Fin.last Nref) - x₁ := by rfl
@[simp, grind =] theorem zRefTerminalCon_apply [Sub E] (x₁ : E)
    (z : NLPDecisionVec Nref Nω E U Λ) : zRefTerminalCon x₁ z = z.2.1 (Fin.last Nref) - x₁ := by
  rfl

/-- Global realization terminal-state constraint `Xω_{Nω} - x₁`. -/
def zRealTerminalCon [Sub E] (x₁ : E) (z : NLPDecisionVec Nref Nω E U Λ) : E :=
  z.2.2.2.2.1 (Fin.last Nω) - x₁
theorem zRealTerminalCon_def [Sub E] (x₁ : E) :
    (zRealTerminalCon x₁ : NLPDecisionVec Nref Nω E U Λ → E) =
      fun z ↦ z.2.2.2.2.1 (Fin.last Nω) - x₁ := by rfl
@[simp, grind =] theorem zRealTerminalCon_apply [Sub E] (x₁ : E)
    (z : NLPDecisionVec Nref Nω E U Λ) :
    zRealTerminalCon x₁ z = z.2.2.2.2.1 (Fin.last Nω) - x₁ := by rfl

/-- Global missed-thrust outage constraint `Uω_k`. -/
def zMTEOutageCon (k : Fin Nω) (z : NLPDecisionVec Nref Nω E U Λ) : U := z.2.2.2.2.2.1 k
theorem zMTEOutageCon_def (k : Fin Nω) :
    (zMTEOutageCon k : NLPDecisionVec Nref Nω E U Λ → U) = fun z ↦ z.2.2.2.2.2.1 k := by rfl
@[simp, grind =] theorem zMTEOutageCon_apply (k : Fin Nω) (z : NLPDecisionVec Nref Nω E U Λ) :
    zMTEOutageCon k z = z.2.2.2.2.2.1 k := by rfl

/-- Global nominal spherical obstacle constraint `radObs - ‖posProj (X†_k) - rObs‖`. -/
noncomputable def zRefObstacleCon {np : ℕ} (posProj : E → EuclideanSpace ℝ (Fin np))
    (rObs : EuclideanSpace ℝ (Fin np)) (radObs : ℝ) (k : Fin (Nref + 1))
    (z : NLPDecisionVec Nref Nω E U Λ) : ℝ := nlpObstacleResidual posProj rObs radObs (z.2.1 k)
theorem zRefObstacleCon_def {np : ℕ} (posProj : E → EuclideanSpace ℝ (Fin np))
    (rObs : EuclideanSpace ℝ (Fin np)) (radObs : ℝ) (k : Fin (Nref + 1)) :
    (zRefObstacleCon posProj rObs radObs k : NLPDecisionVec Nref Nω E U Λ → ℝ) =
      fun z ↦ nlpObstacleResidual posProj rObs radObs (z.2.1 k) := by rfl
@[simp, grind =] theorem zRefObstacleCon_apply {np : ℕ} (posProj : E → EuclideanSpace ℝ (Fin np))
    (rObs : EuclideanSpace ℝ (Fin np)) (radObs : ℝ) (k : Fin (Nref + 1))
    (z : NLPDecisionVec Nref Nω E U Λ) :
    zRefObstacleCon posProj rObs radObs k z =
      nlpObstacleResidual posProj rObs radObs (z.2.1 k) := by rfl

/-- Global realization spherical obstacle constraint `radObs - ‖posProj (Xω_k) - rObs‖`. -/
noncomputable def zRealObstacleCon {np : ℕ} (posProj : E → EuclideanSpace ℝ (Fin np))
    (rObs : EuclideanSpace ℝ (Fin np)) (radObs : ℝ) (k : Fin (Nω + 1))
    (z : NLPDecisionVec Nref Nω E U Λ) : ℝ :=
  nlpObstacleResidual posProj rObs radObs (z.2.2.2.2.1 k)
theorem zRealObstacleCon_def {np : ℕ} (posProj : E → EuclideanSpace ℝ (Fin np))
    (rObs : EuclideanSpace ℝ (Fin np)) (radObs : ℝ) (k : Fin (Nω + 1)) :
    (zRealObstacleCon posProj rObs radObs k : NLPDecisionVec Nref Nω E U Λ → ℝ) =
      fun z ↦ nlpObstacleResidual posProj rObs radObs (z.2.2.2.2.1 k) := by rfl
@[simp, grind =] theorem zRealObstacleCon_apply {np : ℕ} (posProj : E → EuclideanSpace ℝ (Fin np))
    (rObs : EuclideanSpace ℝ (Fin np)) (radObs : ℝ) (k : Fin (Nω + 1))
    (z : NLPDecisionVec Nref Nω E U Λ) :
    zRealObstacleCon posProj rObs radObs k z =
      nlpObstacleResidual posProj rObs radObs (z.2.2.2.2.1 k) := by rfl

/-- Global nominal state domain lower/upper box residual `(lo k - X†_k, X†_k - hi k)`. -/
def zRefStateBoxCon [Sub E] (lo hi : Fin (Nref + 1) → E) (k : Fin (Nref + 1))
    (z : NLPDecisionVec Nref Nω E U Λ) : E × E := (lo k - z.2.1 k, z.2.1 k - hi k)
theorem zRefStateBoxCon_def [Sub E] (lo hi : Fin (Nref + 1) → E) (k : Fin (Nref + 1)) :
    (zRefStateBoxCon lo hi k : NLPDecisionVec Nref Nω E U Λ → E × E) =
      fun z ↦ (lo k - z.2.1 k, z.2.1 k - hi k) := by rfl
@[simp, grind =] theorem zRefStateBoxCon_apply [Sub E] (lo hi : Fin (Nref + 1) → E)
    (k : Fin (Nref + 1)) (z : NLPDecisionVec Nref Nω E U Λ) :
    zRefStateBoxCon lo hi k z = (lo k - z.2.1 k, z.2.1 k - hi k) := by rfl

/-- Global realization state domain lower/upper box residual `(lo k - Xω_k, Xω_k - hi k)`. -/
def zRealStateBoxCon [Sub E] (lo hi : Fin (Nω + 1) → E) (k : Fin (Nω + 1))
    (z : NLPDecisionVec Nref Nω E U Λ) : E × E := (lo k - z.2.2.2.2.1 k, z.2.2.2.2.1 k - hi k)
theorem zRealStateBoxCon_def [Sub E] (lo hi : Fin (Nω + 1) → E) (k : Fin (Nω + 1)) :
    (zRealStateBoxCon lo hi k : NLPDecisionVec Nref Nω E U Λ → E × E) =
      fun z ↦ (lo k - z.2.2.2.2.1 k, z.2.2.2.2.1 k - hi k) := by rfl
@[simp, grind =] theorem zRealStateBoxCon_apply [Sub E] (lo hi : Fin (Nω + 1) → E)
    (k : Fin (Nω + 1)) (z : NLPDecisionVec Nref Nω E U Λ) :
    zRealStateBoxCon lo hi k z = (lo k - z.2.2.2.2.1 k, z.2.2.2.2.1 k - hi k) := by rfl

/-- Global nominal control lower/upper box residual `(lo k - U†_k, U†_k - hi k)`. -/
def zRefCtrlBoxCon [Sub U] (lo hi : Fin Nref → U) (k : Fin Nref)
    (z : NLPDecisionVec Nref Nω E U Λ) : U × U := (lo k - z.2.2.1 k, z.2.2.1 k - hi k)
theorem zRefCtrlBoxCon_def [Sub U] (lo hi : Fin Nref → U) (k : Fin Nref) :
    (zRefCtrlBoxCon lo hi k : NLPDecisionVec Nref Nω E U Λ → U × U) =
      fun z ↦ (lo k - z.2.2.1 k, z.2.2.1 k - hi k) := by rfl
@[simp, grind =] theorem zRefCtrlBoxCon_apply [Sub U] (lo hi : Fin Nref → U) (k : Fin Nref)
    (z : NLPDecisionVec Nref Nω E U Λ) :
    zRefCtrlBoxCon lo hi k z = (lo k - z.2.2.1 k, z.2.2.1 k - hi k) := by rfl

/-- Global realization control lower/upper box residual `(lo k - Uω_k, Uω_k - hi k)`. -/
def zRealCtrlBoxCon [Sub U] (lo hi : Fin Nω → U) (k : Fin Nω)
    (z : NLPDecisionVec Nref Nω E U Λ) : U × U :=
  (lo k - z.2.2.2.2.2.1 k, z.2.2.2.2.2.1 k - hi k)
theorem zRealCtrlBoxCon_def [Sub U] (lo hi : Fin Nω → U) (k : Fin Nω) :
    (zRealCtrlBoxCon lo hi k : NLPDecisionVec Nref Nω E U Λ → U × U) =
      fun z ↦ (lo k - z.2.2.2.2.2.1 k, z.2.2.2.2.2.1 k - hi k) := by rfl
@[simp, grind =] theorem zRealCtrlBoxCon_apply [Sub U] (lo hi : Fin Nω → U) (k : Fin Nω)
    (z : NLPDecisionVec Nref Nω E U Λ) :
    zRealCtrlBoxCon lo hi k z = (lo k - z.2.2.2.2.2.1 k, z.2.2.2.2.2.1 k - hi k) := by rfl

/-- Global lower-level KKT stationarity constraint
`R *ᵥ (Uω_k - U†_{πCtrl k}) + (B_k(Tω))ᵀ *ᵥ Λω_k`. -/
def zLLStationarityCon {n m : Type*} [Fintype n] [Fintype m]
    (R : Matrix m m ℝ) (B : Fin Nω → ℝ → Matrix n m ℝ) (πCtrl : Fin Nω → Fin Nref)
    (k : Fin Nω) (z : NLPDecisionVec Nref Nω (n → ℝ) (m → ℝ) (n → ℝ)) : m → ℝ :=
  R *ᵥ (z.2.2.2.2.2.1 k - z.2.2.1 (πCtrl k)) + (B k z.2.2.2.1)ᵀ *ᵥ z.2.2.2.2.2.2 k.castSucc
theorem zLLStationarityCon_def {n m : Type*} [Fintype n] [Fintype m]
    (R : Matrix m m ℝ) (B : Fin Nω → ℝ → Matrix n m ℝ) (πCtrl : Fin Nω → Fin Nref) (k : Fin Nω) :
    (zLLStationarityCon R B πCtrl k : NLPDecisionVec Nref Nω (n → ℝ) (m → ℝ) (n → ℝ) → m → ℝ) =
      fun z ↦ R *ᵥ (z.2.2.2.2.2.1 k - z.2.2.1 (πCtrl k)) +
        (B k z.2.2.2.1)ᵀ *ᵥ z.2.2.2.2.2.2 k.castSucc := by rfl
@[simp, grind =] theorem zLLStationarityCon_apply {n m : Type*} [Fintype n] [Fintype m]
    (R : Matrix m m ℝ) (B : Fin Nω → ℝ → Matrix n m ℝ) (πCtrl : Fin Nω → Fin Nref)
    (k : Fin Nω) (z : NLPDecisionVec Nref Nω (n → ℝ) (m → ℝ) (n → ℝ)) :
    zLLStationarityCon R B πCtrl k z = R *ᵥ (z.2.2.2.2.2.1 k - z.2.2.1 (πCtrl k)) +
      (B k z.2.2.2.1)ᵀ *ᵥ z.2.2.2.2.2.2 k.castSucc := by rfl

/-- Global lower-level KKT costate recursion constraint
`-Λω_{k+1} + Ψ_k(Tω) *ᵥ Λω_k + Γ_k(Tω) *ᵥ (Xω_k - X†_{πState k.castSucc})`. -/
def zLLCostateRecursionCon {n m : Type*} [Fintype n]
    (Ψ Γ : Fin Nω → ℝ → Matrix n n ℝ) (πState : Fin (Nω + 1) → Fin (Nref + 1))
    (k : Fin Nω) (z : NLPDecisionVec Nref Nω (n → ℝ) (m → ℝ) (n → ℝ)) : n → ℝ :=
  -z.2.2.2.2.2.2 k.succ + Ψ k z.2.2.2.1 *ᵥ z.2.2.2.2.2.2 k.castSucc +
    Γ k z.2.2.2.1 *ᵥ (z.2.2.2.2.1 k.castSucc - z.2.1 (πState k.castSucc))
theorem zLLCostateRecursionCon_def {n m : Type*} [Fintype n]
    (Ψ Γ : Fin Nω → ℝ → Matrix n n ℝ) (πState : Fin (Nω + 1) → Fin (Nref + 1)) (k : Fin Nω) :
    (zLLCostateRecursionCon Ψ Γ πState k :
        NLPDecisionVec Nref Nω (n → ℝ) (m → ℝ) (n → ℝ) → n → ℝ) =
      fun z ↦ -z.2.2.2.2.2.2 k.succ + Ψ k z.2.2.2.1 *ᵥ z.2.2.2.2.2.2 k.castSucc +
        Γ k z.2.2.2.1 *ᵥ (z.2.2.2.2.1 k.castSucc - z.2.1 (πState k.castSucc)) := by rfl
@[simp, grind =] theorem zLLCostateRecursionCon_apply {n m : Type*} [Fintype n]
    (Ψ Γ : Fin Nω → ℝ → Matrix n n ℝ) (πState : Fin (Nω + 1) → Fin (Nref + 1))
    (k : Fin Nω) (z : NLPDecisionVec Nref Nω (n → ℝ) (m → ℝ) (n → ℝ)) :
    zLLCostateRecursionCon Ψ Γ πState k z =
      -z.2.2.2.2.2.2 k.succ + Ψ k z.2.2.2.1 *ᵥ z.2.2.2.2.2.2 k.castSucc +
        Γ k z.2.2.2.1 *ᵥ (z.2.2.2.2.1 k.castSucc - z.2.1 (πState k.castSucc)) := by rfl

/-- Global lower-level KKT transversality constraint
`Λω_{Nω} - 2 • (Qf *ᵥ (Xω_{Nω} - X†_{πState (Fin.last Nω)}))`. -/
def zLLTransversalityCon {n m : Type*} [Fintype n]
    (Qf : Matrix n n ℝ) (πState : Fin (Nω + 1) → Fin (Nref + 1))
    (z : NLPDecisionVec Nref Nω (n → ℝ) (m → ℝ) (n → ℝ)) : n → ℝ :=
  z.2.2.2.2.2.2 (Fin.last Nω) -
    (2 : ℝ) • (Qf *ᵥ (z.2.2.2.2.1 (Fin.last Nω) - z.2.1 (πState (Fin.last Nω))))
theorem zLLTransversalityCon_def {n m : Type*} [Fintype n]
    (Qf : Matrix n n ℝ) (πState : Fin (Nω + 1) → Fin (Nref + 1)) :
    (zLLTransversalityCon Qf πState :
        NLPDecisionVec Nref Nω (n → ℝ) (m → ℝ) (n → ℝ) → n → ℝ) =
      fun z ↦ z.2.2.2.2.2.2 (Fin.last Nω) -
        (2 : ℝ) • (Qf *ᵥ (z.2.2.2.2.1 (Fin.last Nω) - z.2.1 (πState (Fin.last Nω)))) := by rfl
@[simp, grind =] theorem zLLTransversalityCon_apply {n m : Type*} [Fintype n]
    (Qf : Matrix n n ℝ) (πState : Fin (Nω + 1) → Fin (Nref + 1))
    (z : NLPDecisionVec Nref Nω (n → ℝ) (m → ℝ) (n → ℝ)) :
    zLLTransversalityCon Qf πState z = z.2.2.2.2.2.2 (Fin.last Nω) -
      (2 : ℝ) • (Qf *ᵥ (z.2.2.2.2.1 (Fin.last Nω) - z.2.1 (πState (Fin.last Nω)))) := by rfl

/-- Exact equivalence between `IsSingleLevelTranscribedNLPFeasible` on `Fin`-extended sequences
and simultaneous satisfaction of all global `NLPDecisionVec` constraint maps. -/
theorem isSingleLevelTranscribedNLPFeasible_iff_zCon {Nref Nω nx nu np : ℕ} {ιObs : Type*}
    (outage : Set ℝ) (projIdx : ℕ → ℕ) (πState : Fin (Nω + 1) → Fin (Nref + 1))
    (πCtrl : Fin Nω → Fin Nref)
    (hπS : ∀ k : Fin (Nω + 1), projIdx k.1 = (πState k).1)
    (hπC : ∀ k : Fin Nω, projIdx k.1 = (πCtrl k).1)
    (x₀ x₁ : Fin nx → ℝ)
    (Φinit : ℝ → (Fin nx → ℝ) → (ℕ → Fin nu → ℝ) → (Fin nx → ℝ))
    (Φref Φω : ℝ → ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ))
    (posProj : (Fin nx → ℝ) → EuclideanSpace ℝ (Fin np))
    (rObs : ιObs → EuclideanSpace ℝ (Fin np)) (radObs : ιObs → ℝ)
    (xRefLo xRefHi xRealLo xRealHi : ℕ → Fin nx → ℝ)
    (uRefLo uRefHi uRealLo uRealHi : ℕ → Fin nu → ℝ)
    (R : Matrix (Fin nu) (Fin nu) ℝ) (Qf : Matrix (Fin nx) (Fin nx) ℝ)
    (B : ℕ → Matrix (Fin nx) (Fin nu) ℝ) (Ψ Γ : ℕ → Matrix (Fin nx) (Fin nx) ℝ)
    (z : NLPDecisionVec Nref Nω (Fin nx → ℝ) (Fin nu → ℝ) (Fin nx → ℝ)) :
    let Xref_nat : ℕ → Fin nx → ℝ := fun k ↦ if hk : k ≤ Nref then z.2.1 ⟨k, by omega⟩ else 0
    let Uref_nat : ℕ → Fin nu → ℝ := fun k ↦ if hk : k < Nref then z.2.2.1 ⟨k, hk⟩ else 0
    let Xω_nat : ℕ → Fin nx → ℝ := fun k ↦ if hk : k ≤ Nω then z.2.2.2.2.1 ⟨k, by omega⟩ else 0
    let Uω_nat : ℕ → Fin nu → ℝ := fun k ↦ if hk : k < Nω then z.2.2.2.2.2.1 ⟨k, hk⟩ else 0
    let Λω_nat : ℕ → Fin nx → ℝ := fun k ↦ if hk : k ≤ Nω then z.2.2.2.2.2.2 ⟨k, by omega⟩ else 0
    let Φinit_fin : ℝ → (Fin nx → ℝ) → (Fin Nref → Fin nu → ℝ) → (Fin nx → ℝ) :=
      fun t x u ↦ Φinit t x (fun k ↦ if hk : k < Nref then u ⟨k, hk⟩ else 0)
    IsSingleLevelTranscribedNLPFeasible Nref Nω outage projIdx x₀ x₁ Φinit Φref Φω posProj
        rObs radObs xRefLo xRefHi xRealLo xRealHi uRefLo uRefHi uRealLo uRealHi R Qf B Ψ Γ
        z.1 Xref_nat Uref_nat z.2.2.2.1 Xω_nat Uω_nat Λω_nat ↔
      0 < z.1 ∧ 0 < z.2.2.2.1 ∧
      (zRefInitialCon x₀ z = 0 ∧ zRealInitialCon Φinit_fin x₀ z = 0) ∧
      ((∀ k : Fin Nref, zRefContinuityCon (fun j t ↦ Φref t j.1) k z = 0) ∧
        (∀ k : Fin Nω, zRealContinuityCon (fun j t ↦ Φω t j.1) k z = 0)) ∧
      (∀ k : Fin Nω, k.1 ∈ missedSegmentSet 0 1 Nω outage → zMTEOutageCon k z = 0) ∧
      (zRefTerminalCon x₁ z = 0 ∧ zRealTerminalCon x₁ z = 0) ∧
      ((∀ k : Fin (Nref + 1), ∀ j : ιObs, zRefObstacleCon posProj (rObs j) (radObs j) k z ≤ 0) ∧
        (∀ k : Fin (Nω + 1), ∀ j : ιObs, zRealObstacleCon posProj (rObs j) (radObs j) k z ≤ 0)) ∧
      ((∀ k : Fin (Nref + 1),
          (zRefStateBoxCon (fun j ↦ xRefLo j.1) (fun j ↦ xRefHi j.1) k z).1 ≤ 0 ∧
            (zRefStateBoxCon (fun j ↦ xRefLo j.1) (fun j ↦ xRefHi j.1) k z).2 ≤ 0) ∧
        (∀ k : Fin (Nω + 1),
          (zRealStateBoxCon (fun j ↦ xRealLo j.1) (fun j ↦ xRealHi j.1) k z).1 ≤ 0 ∧
            (zRealStateBoxCon (fun j ↦ xRealLo j.1) (fun j ↦ xRealHi j.1) k z).2 ≤ 0)) ∧
      ((∀ k : Fin Nref,
          (zRefCtrlBoxCon (fun j ↦ uRefLo j.1) (fun j ↦ uRefHi j.1) k z).1 ≤ 0 ∧
            (zRefCtrlBoxCon (fun j ↦ uRefLo j.1) (fun j ↦ uRefHi j.1) k z).2 ≤ 0) ∧
        (∀ k : Fin Nω,
          (zRealCtrlBoxCon (fun j ↦ uRealLo j.1) (fun j ↦ uRealHi j.1) k z).1 ≤ 0 ∧
            (zRealCtrlBoxCon (fun j ↦ uRealLo j.1) (fun j ↦ uRealHi j.1) k z).2 ≤ 0)) ∧
      ((∀ k : Fin Nω, k.1 ∈ activeSegmentSet 0 1 Nω outage →
          zLLStationarityCon R (fun j _ ↦ B j.1) πCtrl k z = 0 ∧
            zLLCostateRecursionCon (fun j _ ↦ Ψ j.1) (fun j _ ↦ Γ j.1) πState k z = 0) ∧
        zLLTransversalityCon Qf πState z = 0) := by
  intro Xref_nat Uref_nat Xω_nat Uω_nat Λω_nat Φinit_fin
  have hXref : ∀ j : Fin (Nref + 1), Xref_nat j.1 = z.2.1 j := fun j ↦ by
    simp [Xref_nat, Nat.le_of_lt_succ j.2]
  have hUref : ∀ j : Fin Nref, Uref_nat j.1 = z.2.2.1 j := fun j ↦ by
    simp [Uref_nat, j.2]
  have hXω : ∀ j : Fin (Nω + 1), Xω_nat j.1 = z.2.2.2.2.1 j := fun j ↦ by
    simp [Xω_nat, Nat.le_of_lt_succ j.2]
  have hUω : ∀ j : Fin Nω, Uω_nat j.1 = z.2.2.2.2.2.1 j := fun j ↦ by
    simp [Uω_nat, j.2]
  have hΛω : ∀ j : Fin (Nω + 1), Λω_nat j.1 = z.2.2.2.2.2.2 j := fun j ↦ by
    simp [Λω_nat, Nat.le_of_lt_succ j.2]
  have hXref_cast : ∀ k : Fin Nref, Xref_nat k.1 = z.2.1 k.castSucc := fun k ↦ by
    simpa [Fin.val_castSucc] using hXref k.castSucc
  have hXref_succ : ∀ k : Fin Nref, Xref_nat (k.1 + 1) = z.2.1 k.succ := fun k ↦ by
    simpa [Fin.val_succ] using hXref k.succ
  have hXω_cast : ∀ k : Fin Nω, Xω_nat k.1 = z.2.2.2.2.1 k.castSucc := fun k ↦ by
    simpa [Fin.val_castSucc] using hXω k.castSucc
  have hXω_succ : ∀ k : Fin Nω, Xω_nat (k.1 + 1) = z.2.2.2.2.1 k.succ := fun k ↦ by
    simpa [Fin.val_succ] using hXω k.succ
  have hΛω_cast : ∀ k : Fin Nω, Λω_nat k.1 = z.2.2.2.2.2.2 k.castSucc := fun k ↦ by
    simpa [Fin.val_castSucc] using hΛω k.castSucc
  have hΛω_succ : ∀ k : Fin Nω, Λω_nat (k.1 + 1) = z.2.2.2.2.2.2 k.succ := fun k ↦ by
    simpa [Fin.val_succ] using hΛω k.succ
  have hXω_last : Xω_nat Nω = z.2.2.2.2.1 (Fin.last Nω) := by simp [Xω_nat, Fin.last]
  have hΛω_last : Λω_nat Nω = z.2.2.2.2.2.2 (Fin.last Nω) := by simp [Λω_nat, Fin.last]
  rw [isSingleLevelTranscribedNLPFeasible_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  refine and_congr ?_ (and_congr ?_ (and_congr ?_ (and_congr ?_
    (and_congr ?_ (and_congr ?_ (and_congr ?_ ?_))))))
  · simp [nlpRefInitialResidual_apply, nlpRealInitialResidual_apply, zRefInitialCon_apply,
      zRealInitialCon_apply, Xref_nat, Xω_nat, Uref_nat, Φinit_fin]
  · refine and_congr ⟨fun h k ↦ ?_, fun h k hk ↦ ?_⟩ ⟨fun h k ↦ ?_, fun h k hk ↦ ?_⟩
    · have hk' := h k.1 k.2
      simp only [nlpContinuityResidual_apply, zRefContinuityCon_apply] at hk' ⊢
      rwa [hXref_succ k, hXref_cast k, hUref k] at hk'
    · let kf : Fin Nref := ⟨k, hk⟩
      have hk' := h kf
      simp only [nlpContinuityResidual_apply, zRefContinuityCon_apply] at hk' ⊢
      change z.2.1 kf.succ - Φref z.1 kf.1 (z.2.1 kf.castSucc) (z.2.2.1 kf) = 0 at hk'
      rwa [hXref_succ kf, hXref_cast kf, hUref kf]
    · have hk' := h k.1 k.2
      simp only [nlpContinuityResidual_apply, zRealContinuityCon_apply] at hk' ⊢
      rwa [hXω_succ k, hXω_cast k, hUω k] at hk'
    · let kf : Fin Nω := ⟨k, hk⟩
      have hk' := h kf
      simp only [nlpContinuityResidual_apply, zRealContinuityCon_apply] at hk' ⊢
      change z.2.2.2.2.1 kf.succ - Φω z.2.2.2.1 kf.1 (z.2.2.2.2.1 kf.castSucc)
        (z.2.2.2.2.2.1 kf) = 0 at hk'
      rwa [hXω_succ kf, hXω_cast kf, hUω kf]
  · refine ⟨fun h k hk ↦ ?_, fun h k hk ↦ ?_⟩
    · simpa [nlpMTEResidual_apply, zMTEOutageCon_apply, Uω_nat, k.2] using h k.1 hk
    · have hkN : k < Nω := (missedSegmentSet_subset_lt 0 1 Nω outage hk)
      simpa [nlpMTEResidual_apply, zMTEOutageCon_apply, Uω_nat, hkN] using h ⟨k, hkN⟩ hk
  · simp [nlpTerminalResidual_apply, zRefTerminalCon_apply, zRealTerminalCon_apply,
      Xref_nat, Xω_nat, Fin.last]
  · refine and_congr ⟨fun h k j ↦ ?_, fun h k hk j ↦ ?_⟩ ⟨fun h k j ↦ ?_, fun h k hk j ↦ ?_⟩
    · have hkle : k.1 ≤ Nref := Nat.le_of_lt_succ k.2
      simpa [zRefObstacleCon_apply, Xref_nat, hkle] using h k.1 hkle j
    · simpa [zRefObstacleCon_apply, Xref_nat, hk] using h ⟨k, Nat.lt_succ_of_le hk⟩ j
    · have hkle : k.1 ≤ Nω := Nat.le_of_lt_succ k.2
      simpa [zRealObstacleCon_apply, Xω_nat, hkle] using h k.1 hkle j
    · simpa [zRealObstacleCon_apply, Xω_nat, hk] using h ⟨k, Nat.lt_succ_of_le hk⟩ j
  · refine and_congr ⟨fun h k ↦ ?_, fun h k hk ↦ ?_⟩ ⟨fun h k ↦ ?_, fun h k hk ↦ ?_⟩
    · have hkle : k.1 ≤ Nref := Nat.le_of_lt_succ k.2
      simpa [nlpLowerBoundResidual_apply, nlpUpperBoundResidual_apply, zRefStateBoxCon_apply,
        Xref_nat, hkle] using h k.1 hkle
    · simpa [nlpLowerBoundResidual_apply, nlpUpperBoundResidual_apply, zRefStateBoxCon_apply,
        Xref_nat, hk] using h ⟨k, Nat.lt_succ_of_le hk⟩
    · have hkle : k.1 ≤ Nω := Nat.le_of_lt_succ k.2
      simpa [nlpLowerBoundResidual_apply, nlpUpperBoundResidual_apply, zRealStateBoxCon_apply,
        Xω_nat, hkle] using h k.1 hkle
    · simpa [nlpLowerBoundResidual_apply, nlpUpperBoundResidual_apply, zRealStateBoxCon_apply,
        Xω_nat, hk] using h ⟨k, Nat.lt_succ_of_le hk⟩
  · refine and_congr ⟨fun h k ↦ ?_, fun h k hk ↦ ?_⟩ ⟨fun h k ↦ ?_, fun h k hk ↦ ?_⟩
    · simpa [nlpLowerBoundResidual_apply, nlpUpperBoundResidual_apply, zRefCtrlBoxCon_apply,
        Uref_nat, k.2] using h k.1 k.2
    · simpa [nlpLowerBoundResidual_apply, nlpUpperBoundResidual_apply, zRefCtrlBoxCon_apply,
        Uref_nat, hk] using h ⟨k, hk⟩
    · simpa [nlpLowerBoundResidual_apply, nlpUpperBoundResidual_apply, zRealCtrlBoxCon_apply,
        Uω_nat, k.2] using h k.1 k.2
    · simpa [nlpLowerBoundResidual_apply, nlpUpperBoundResidual_apply, zRealCtrlBoxCon_apply,
        Uω_nat, hk] using h ⟨k, hk⟩
  · refine and_congr ⟨fun h k hk ↦ ?_, fun h k hk ↦ ?_⟩ ?_
    · have hU_eq : Uref_nat (projIdx k.1) = z.2.2.1 (πCtrl k) := by rw [hπC k, hUref]
      have hX_eq : Xref_nat (projIdx k.1) = z.2.1 (πState k.castSucc) := by
        have hs := hπS k.castSucc; rw [Fin.val_castSucc] at hs; rw [hs, hXref]
      have hrec := h k.1 hk
      simp only [nlpLLStationarityResidual_apply, nlpLLCostateRecursionResidual_apply,
        zLLStationarityCon_apply, zLLCostateRecursionCon_apply, hU_eq, hX_eq] at hrec ⊢
      rwa [hUω k, hΛω_cast k, hΛω_succ k, hXω_cast k] at hrec
    · have hkN : k < Nω := activeSegmentSet_subset_lt 0 1 Nω outage hk
      let kf : Fin Nω := ⟨k, hkN⟩
      have hU_eq : Uref_nat (projIdx k) = z.2.2.1 (πCtrl kf) := by
        have hc := hπC kf; change projIdx k = (πCtrl kf).1 at hc; rw [hc, hUref]
      have hX_eq : Xref_nat (projIdx k) = z.2.1 (πState kf.castSucc) := by
        have hs := hπS kf.castSucc; change projIdx k = (πState kf.castSucc).1 at hs
        rw [hs, hXref]
      have hrec := h kf hk
      simp only [nlpLLStationarityResidual_apply, nlpLLCostateRecursionResidual_apply,
        zLLStationarityCon_apply, zLLCostateRecursionCon_apply, hU_eq, hX_eq] at hrec ⊢
      change R *ᵥ (z.2.2.2.2.2.1 kf - z.2.2.1 (πCtrl kf)) +
          (B kf.1)ᵀ *ᵥ z.2.2.2.2.2.2 kf.castSucc = 0 ∧
        -z.2.2.2.2.2.2 kf.succ + Ψ kf.1 *ᵥ z.2.2.2.2.2.2 kf.castSucc +
          Γ kf.1 *ᵥ (z.2.2.2.2.1 kf.castSucc - z.2.1 (πState kf.castSucc)) = 0 at hrec
      change R *ᵥ (Uω_nat kf.1 - z.2.2.1 (πCtrl kf)) + (B kf.1)ᵀ *ᵥ Λω_nat kf.1 = 0 ∧
        -Λω_nat (kf.1 + 1) + Ψ kf.1 *ᵥ Λω_nat kf.1 +
          Γ kf.1 *ᵥ (Xω_nat kf.1 - z.2.1 (πState kf.castSucc)) = 0
      rwa [hUω kf, hΛω_cast kf, hΛω_succ kf, hXω_cast kf]
    · have hX_eq : Xref_nat (projIdx Nω) = z.2.1 (πState (Fin.last Nω)) := by
        have hs := hπS (Fin.last Nω); rw [Fin.val_last] at hs; rw [hs, hXref]
      simp only [nlpLLTransversalityResidual_apply, zLLTransversalityCon_apply, hX_eq, hΛω_last,
        hXω_last]

end GlobalConstraintDefs

end ConstraintMapsAndSparsity

end Papers.arxiv_2512_18984
