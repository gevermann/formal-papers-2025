module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anupam Mondal, Sajal Mukherjee, Pritam
   Chandra Pramanik, "Cancellation of a critical pair in discrete Morse theory and its effect on
   (co)boundary operators", arXiv:2502.06520, https://arxiv.org/abs/2502.06520, DOI:
   https://doi.org/10.1016/j.aam.2026.103094. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_06520.MatchingComplexTable
public import Mathlib.Data.ZMod.Basic

/-!
# Appendix A: Sequential Cancellation on `M(K_7)` and First Morse Homology `ℤ / 3ℤ`

Formalization of the sequential critical-pair cancellations `W_1` (cancelling `(η_8, σ_3)` from
`V_K7`) and `W_2` (cancelling `(η_{18}, σ_4)` from `W_1`) on the matching complex `M(K_7)` in
Appendix A (`\label{A1}`, `boundary.tex:1357-1447`) of `arXiv:2502.06520`, together with:

1. Exact matrix computations of `(∂_2^{W_1})^T` (`23 × 3`) and `(∂_2^{W_2})^T` (`22 × 2`) via
   Proposition 3.1 (`proposition_3_1_coeff`), confirming agreement with `boundary.tex:1391-1443`
   on all entries except the `σ_2`-coordinate of row `η_{21}` (`+1` in both matrices rather than
   the printed `-1` at `boundary.tex:1413` and `boundary.tex:1439`).
2. A formal counterexample showing that the printed matrices at `boundary.tex:1413, 1439` have
   trivial `ℤ`-cokernel `0` (hence cannot have first homology `ℤ / 3ℤ`), whereas the true
   boundary operators yield `H_1(M(K_7); ℤ) ≃ₗ[ℤ] H_1^{V_K7} ≃ₗ[ℤ] H_1^{W_1} ≃ₗ[ℤ] H_1^{W_2}
   ≃ₗ[ℤ] ZMod 3` (`boundary.tex:1355, 1446`).

All proofs use standard Lean axioms only.
-/

public section

namespace Papers.arxiv_2502_06520

open TauCeti.SetLike (Face)
open AbstractSimplicialComplex Matrix Submodule
open scoped Papers.arxiv_2502_06520

private noncomputable def subtypeNeEquiv {n : ℕ} (k : Fin (n + 1)) :
    Fin n ≃ {i : Fin (n + 1) // i ≠ k} :=
  Equiv.ofBijective (fun i ↦ ⟨Fin.succAbove k i, Fin.succAbove_ne k i⟩)
    ⟨fun _ _ h ↦ Fin.succAbove_right_injective (congrArg Subtype.val h),
     fun ⟨_, hx⟩ ↦ let ⟨i, hi⟩ := Fin.exists_succAbove_eq hx; ⟨i, Subtype.ext hi⟩⟩

private theorem nonempty_stepTailOfLt {ι : Type*} {K : AbstractSimplicialComplex ι}
    {V : Set K.FacePair} {m : ℕ} {σ₀ : K.RealizationCell (m + 1)} {τ₀ : K.RealizationCell m}
    {a : K.RealizationCell (m + 1)} (T : K.Trajectory V a σ₀)
    (hs : τ₀.1.1 ⊆ σ₀.1.1) (hu : (τ₀.1, σ₀.1) ∉ V)
    (t : Fin T.length) :
    Nonempty (K.StepTrajectory V
      (({ lastUpper := σ₀, init := T, subset_last := hs, unpaired_last := hu } :
        K.StepTrajectory V a τ₀).upperGet t.succ) τ₀) :=
  ⟨({ lastUpper := σ₀, init := T, subset_last := hs, unpaired_last := hu } :
    K.StepTrajectory V a τ₀).suffixStepTrajectory t.succ⟩

private theorem lowerGet_last_eq {ι : Type*} {K : AbstractSimplicialComplex ι}
    {V : Set K.FacePair} {m : ℕ} {σ₀ : K.RealizationCell (m + 1)} {τ₀ : K.RealizationCell m}
    (P₀ : K.StepTrajectory V σ₀ τ₀) (t₀ : Fin (P₀.length + 1)) (heq : t₀.1 = P₀.length) :
    P₀.lowerGet t₀ = τ₀ := by
  have h : t₀ = Fin.last P₀.length := Fin.ext heq
  rw [h, P₀.lowerGet_last]

private theorem nonempty_appendToLowerGet {ι : Type*} {K : AbstractSimplicialComplex ι}
    {V : Set K.FacePair} {m : ℕ} {σ₀ : K.RealizationCell (m + 1)} {τ₀ : K.RealizationCell m}
    (P₀ : K.StepTrajectory V σ₀ τ₀) {a : K.RealizationCell (m + 1)}
    (t₀ : Fin (P₀.length + 1)) (T : K.StepTrajectory V a (P₀.lowerGet t₀)) :
    Nonempty (K.StepTrajectory V a τ₀) := by
  by_cases hlt : t₀.1 < P₀.length
  · let t : Fin P₀.length := ⟨t₀.1, hlt⟩
    obtain ⟨S⟩ := nonempty_stepTailOfLt P₀.init P₀.subset_last P₀.unpaired_last t
    exact ⟨T.init.appendStep (.consCell (P₀.lowerGet t₀) T.subset_last T.unpaired_last
      (mem_V_fwdEnter P₀ t) S)⟩
  · exact ⟨lowerGet_last_eq P₀ t₀ (by have := t₀.2; omega) ▸ T⟩

/-! ### 1. First cancellation `W_1` (pair `(η_8, σ_3)`) and its boundary matrix `(∂_2^{W_1})^T` -/

/-- The gradient vector field `W_1` obtained by cancelling `(η_8, σ_3)` from `V_K7`
(`boundary.tex:1357`). -/
noncomputable abbrev W_1 : Set K7MatchingComplex.FacePair :=
  K7MatchingComplex.cancelPair V_K7 isCancellablePair_V_K7_eta8_sigma3

/-- `W_1` is a Forman gradient discrete vector field on `M(K_7)`. -/
theorem isGradientVectorField_W_1 : K7MatchingComplex.IsGradientVectorField W_1 :=
  isCancellablePair_V_K7_eta8_sigma3.isGradientVectorField_cancelPair isGradientVectorField_V_K7

/-- Order-preserving enumeration of the `23` `W_1`-critical `2`-simplices
`(η_1, ..., η_7, η_9, ..., η_{24})`. -/
noncomputable def crit2_W_1 : Fin 23 ≃ K7MatchingComplex.FieldCriticalCell W_1 2 :=
  (subtypeNeEquiv 7).trans
    ((Equiv.subtypeEquiv crit2_V_K7 fun _ ↦
        (Subtype.ext_iff.symm.trans crit2_V_K7.injective.eq_iff).not.symm).trans
      isCancellablePair_V_K7_eta8_sigma3.criticalCellUpperEquiv.symm)

/-- Order-preserving enumeration of the `3` `W_1`-critical `1`-simplices `(σ_1, σ_2, σ_4)`. -/
noncomputable def crit1_W_1 : Fin 3 ≃ K7MatchingComplex.FieldCriticalCell W_1 1 :=
  (subtypeNeEquiv 2).trans
    ((Equiv.subtypeEquiv crit1_V_K7 fun _ ↦
        (Subtype.ext_iff.symm.trans crit1_V_K7.injective.eq_iff).not.symm).trans
      isCancellablePair_V_K7_eta8_sigma3.criticalCellLowerEquiv.symm)

/-- Unique `W_1`-critical `0`-simplex `τ_0`. -/
noncomputable def crit0_W_1 : Fin 1 ≃ K7MatchingComplex.FieldCriticalCell W_1 0 :=
  crit0_V_K7.trans
    (isCancellablePair_V_K7_eta8_sigma3.criticalCellEquivOfNe (by omega) (by omega)).symm

/-- Exact row `i` of `(∂_2^{W_1})^T` obtained by eliminating `(η_8, σ_3)` via Proposition 3.1. -/
@[expose] def w1Row (i : Fin 23) (j : Fin 3) : ℤ :=
  let i' := Fin.succAbove 7 i
  let j' := Fin.succAbove 2 j
  table1Row i' j' - table1Row 7 j' * table1Row i' 2

/-- The exact `23 × 3` integer matrix `(∂_2^{W_1})^T`. -/
@[expose] def w1Matrix : Matrix (Fin 23) (Fin 3) ℤ :=
  Matrix.of w1Row

/-- Printed `23 × 3` matrix `(\partial_2^{\W_1})^T` in `boundary.tex:1391-1417` (containing the
sign typo `-1` instead of `+1` at row `η_{21}`, column `σ_2`, `boundary.tex:1413`). -/
@[expose] def printedW1Matrix : Matrix (Fin 23) (Fin 3) ℤ :=
  Matrix.of fun i j ↦ if i = 19 ∧ j = 1 then -1 else w1Row i j

/-- `∂_1^{W_1} = 0` on `C_1^{W_1}(M(K_7); ℤ)`. -/
theorem morseBoundary_W_1_one_eq_zero :
    K7MatchingComplex.morseBoundary W_1 ℤ 0 = 0 := by
  refine LinearMap.ext fun c ↦ Finsupp.ext fun τ ↦ ?_
  have hx := congrArg (fun f ↦ f (crit0_V_K7 0))
    (LinearMap.congr_fun (theorem_1_1_part3 isCancellablePair_V_K7_eta8_sigma3 ℤ) c)
  rw [K7MatchingComplex.morseOutBoundary_succ, K7MatchingComplex.morseOutBoundary_succ,
    morseBoundary_V_K7_one_eq_zero, prevChainEquivOfNe_succ] at hx
  change (critChainEquivOfNe isCancellablePair_V_K7_eta8_sigma3 ℤ (by omega) (by omega)
    (K7MatchingComplex.morseBoundary W_1 ℤ 0 c)) (crit0_V_K7 0) = 0 at hx
  obtain ⟨k, rfl⟩ := crit0_W_1.surjective τ
  fin_cases k
  simpa [crit0_W_1] using hx

/-- Exact formula for `K7MatchingComplex.discreteMorseBoundaryCoeff W_1 ℤ (crit2_W_1 i)
(crit1_W_1 j)`. -/
theorem discreteMorseBoundaryCoeff_W_1_two (i : Fin 23) (j : Fin 3) :
    K7MatchingComplex.discreteMorseBoundaryCoeff W_1 ℤ (crit2_W_1 i) (crit1_W_1 j) =
      w1Matrix i j := by
  rw [proposition_3_1_coeff isGradientVectorField_V_K7 isCancellablePair_V_K7_eta8_sigma3 ℤ]
  have hi : critUpperIncl isCancellablePair_V_K7_eta8_sigma3 (crit2_W_1 i) =
      crit2_V_K7 (Fin.succAbove 7 i) := Subtype.ext (critUpperIncl_val _ _)
  have hj : critLowerIncl isCancellablePair_V_K7_eta8_sigma3 (crit1_W_1 j) =
      crit1_V_K7 (Fin.succAbove 2 j) := Subtype.ext (critLowerIncl_val _ _)
  have h7 : (⟨(crit2_V_K7 7).1, isCancellablePair_V_K7_eta8_sigma3.isCritical_upper⟩ :
      K7MatchingComplex.FieldCriticalCell V_K7 2) = crit2_V_K7 7 := Subtype.ext rfl
  have h2 : (⟨(crit1_V_K7 2).1, isCancellablePair_V_K7_eta8_sigma3.isCritical_lower⟩ :
      K7MatchingComplex.FieldCriticalCell V_K7 1) = crit1_V_K7 2 := Subtype.ext rfl
  rw [hi, hj, h7, h2, discreteMorseBoundaryCoeff_V_K7_table1,
    discreteMorseBoundaryCoeff_V_K7_table1,
    discreteMorseBoundaryCoeff_V_K7_table1, discreteMorseBoundaryCoeff_V_K7_table1]
  simp only [table1Matrix_apply, w1Matrix, Matrix.of_apply, w1Row]
  have h00 : table1Row 7 2 = 1 := by decide
  rw [h00, one_mul, mul_comm]

/-- The transpose matrix `(∂_2^{W_1})^T` in critical bases equals `w1Matrix`. -/
theorem morseBoundary_W_1_two_toMatrix_transpose :
    (basisToMatrix (critBasis ℤ crit2_W_1) (critBasis ℤ crit1_W_1)
      (K7MatchingComplex.morseBoundary W_1 ℤ 1))ᵀ = w1Matrix := by
  ext i j
  simp [discreteMorseBoundaryCoeff_W_1_two]

/-- Discrepancy 2 (`boundary.tex:1413`): in row `η_{21}` (`i = 19`) and column `σ_2` (`j = 1`),
the true entry of `(∂_2^{W_1})^T` is `+1`, whereas `boundary.tex:1413` prints `-1`. -/
theorem appendix_A_w1_eta21_discrepancy :
    K7MatchingComplex.discreteMorseBoundaryCoeff W_1 ℤ (crit2_W_1 19) (crit1_W_1 1) = 1 ∧
      printedW1Matrix 19 1 = -1 := by
  rw [discreteMorseBoundaryCoeff_W_1_two]
  decide

/-! ### 2. Cancellability of `(η_{18}, σ_4)` in `W_1` and second cancellation `W_2` -/

/-- `(η_{18}, σ_4)` remains a cancellable critical pair in `W_1` (`boundary.tex:1357`). -/
theorem isCancellablePair_W_1_eta18_sigma4 :
    K7MatchingComplex.IsCancellablePair W_1 (crit2_V_K7 17).1 (crit1_V_K7 3).1 := by
  have h17 : (crit2_W_1 16).1 = (crit2_V_K7 17).1 :=
    congrArg (fun j ↦ (crit2_V_K7 j).1) (by decide : Fin.succAbove 7 16 = 17)
  have h3 : (crit1_W_1 2).1 = (crit1_V_K7 3).1 :=
    congrArg (fun j ↦ (crit1_V_K7 j).1) (by decide : Fin.succAbove 2 2 = 3)
  have hc2 : K7MatchingComplex.IsFieldCritical W_1 (crit2_V_K7 17).1.1 := h17 ▸ (crit2_W_1 16).2
  have hc1 : K7MatchingComplex.IsFieldCritical W_1 (crit1_V_K7 3).1.1 := h3 ▸ (crit1_W_1 2).2
  let P₀ := isCancellablePair_V_K7_eta8_sigma3.uniqueTrajectory
  have hmeets_congr : ∀ {V' : Set K7MatchingComplex.FacePair}
      {a₁ a₂ : K7MatchingComplex.RealizationCell 2} {b₁ b₂ : K7MatchingComplex.RealizationCell 1}
      (ha : a₁ = a₂) (hb : b₁ = b₂) (S : K7MatchingComplex.StepTrajectory V' a₁ b₁),
      StepMeetsP0 P₀ S → StepMeetsP0 P₀ (ha ▸ hb ▸ S) := by
    intro _ _ _ _ _ rfl rfl _ h; exact h
  have hclean_congr : ∀ {V' : Set K7MatchingComplex.FacePair}
      {a₁ a₂ : K7MatchingComplex.RealizationCell 2} {b : K7MatchingComplex.RealizationCell 1}
      (ha : a₁ = a₂) (S : K7MatchingComplex.StepTrajectory V' a₁ b),
      EntersP0Cleanly P₀ S → EntersP0Cleanly P₀ (ha ▸ S) := by
    intro _ _ _ _ rfl _ h; exact h
  have hnoV : ∀ P : K7MatchingComplex.StepTrajectory V_K7 (crit2_V_K7 17).1 (crit1_V_K7 3).1,
      ¬ StepMeetsP0 P₀ P := by
    intro P hm
    obtain ⟨t₀, _, _, T, _, _, _, _⟩ := observation_3_2_part4 isGradientVectorField_V_K7
      isCancellablePair_V_K7_eta8_sigma3 (crit2_W_1 16) (crit1_W_1 2) (h17.symm ▸ h3.symm ▸ P)
      (hmeets_congr h17.symm h3.symm P hm)
    have T' : K7MatchingComplex.StepTrajectory V_K7 (crit2_V_K7 17).1 (P₀.lowerGet t₀) :=
      h17 ▸ T
    obtain ⟨Sall⟩ := nonempty_appendToLowerGet P₀ t₀ T'
    exact isEmpty_stepTrajectory_V_K7_eta18_sigma3.false Sall
  have hnoW : ∀ Q : K7MatchingComplex.StepTrajectory W_1 (crit2_V_K7 17).1 (crit1_V_K7 3).1,
      ¬ StepMeetsP0 P₀ Q := by
    intro Q hm
    obtain ⟨t₀, _, _, T, _, hT, _, _⟩ := observation_3_2_part5 isGradientVectorField_V_K7
      isCancellablePair_V_K7_eta8_sigma3 (crit2_W_1 16) (crit1_W_1 2) (h17.symm ▸ h3.symm ▸ Q)
      (hmeets_congr h17.symm h3.symm Q hm)
    let TV := (entersP0CleanlyEquiv P₀ (crit2_V_K7 17).1 (P₀.lowerGet t₀)
      ⟨h17 ▸ T, hclean_congr h17 T hT⟩).1
    obtain ⟨Sall⟩ := nonempty_appendToLowerGet P₀ t₀ TV
    exact isEmpty_stepTrajectory_V_K7_eta18_sigma3.false Sall
  have heq :
      K7MatchingComplex.StepTrajectory W_1 (crit2_V_K7 17).1 (crit1_V_K7 3).1 ≃
        K7MatchingComplex.StepTrajectory V_K7 (crit2_V_K7 17).1 (crit1_V_K7 3).1 :=
    (Equiv.subtypeUnivEquiv hnoW).symm.trans
      ((disjointStepTrajectoryEquiv P₀ (crit2_V_K7 17).1 (crit1_V_K7 3).1).trans
        (Equiv.subtypeUnivEquiv hnoV))
  have hcard1 : Nat.card (K7MatchingComplex.StepTrajectory W_1 (crit2_V_K7 17).1
      (crit1_V_K7 3).1) = 1 := by
    rw [Nat.card_congr heq, natCard_stepTrajectory_V_K7_eq_maskStepRec, faceMask_crit2,
      faceMask_crit1]
    decide +kernel
  have hfin := isGradientVectorField_W_1.finite_stepTrajectory (crit2_V_K7 17).1 (crit1_V_K7 3).1
  let _ := Fintype.ofFinite (K7MatchingComplex.StepTrajectory W_1 (crit2_V_K7 17).1
    (crit1_V_K7 3).1)
  rw [Nat.card_eq_fintype_card, Fintype.card_eq_one_iff] at hcard1
  exact ⟨hc2, hc1, hcard1⟩

/-- The gradient vector field `W_2` obtained by cancelling `(η_{18}, σ_4)` from `W_1`
(`boundary.tex:1357`). -/
noncomputable abbrev W_2 : Set K7MatchingComplex.FacePair :=
  K7MatchingComplex.cancelPair W_1 isCancellablePair_W_1_eta18_sigma4

/-- `W_2` is a Forman gradient discrete vector field on `M(K_7)`. -/
theorem isGradientVectorField_W_2 : K7MatchingComplex.IsGradientVectorField W_2 :=
  isCancellablePair_W_1_eta18_sigma4.isGradientVectorField_cancelPair isGradientVectorField_W_1

/-- Order-preserving enumeration of the `22` `W_2`-critical `2`-simplices
`(η_1, ..., η_7, η_9, ..., η_{17}, η_{19}, ..., η_{24})`. -/
noncomputable def crit2_W_2 : Fin 22 ≃ K7MatchingComplex.FieldCriticalCell W_2 2 :=
  (subtypeNeEquiv 16).trans
    ((Equiv.subtypeEquiv crit2_W_1 fun _ ↦
        (Subtype.ext_iff.symm.trans crit2_W_1.injective.eq_iff).not.symm).trans
      isCancellablePair_W_1_eta18_sigma4.criticalCellUpperEquiv.symm)

/-- Order-preserving enumeration of the `2` `W_2`-critical `1`-simplices `(σ_1, σ_2)`. -/
noncomputable def crit1_W_2 : Fin 2 ≃ K7MatchingComplex.FieldCriticalCell W_2 1 :=
  (subtypeNeEquiv 2).trans
    ((Equiv.subtypeEquiv crit1_W_1 fun _ ↦
        (Subtype.ext_iff.symm.trans crit1_W_1.injective.eq_iff).not.symm).trans
      isCancellablePair_W_1_eta18_sigma4.criticalCellLowerEquiv.symm)

/-- Unique `W_2`-critical `0`-simplex `τ_0`. -/
noncomputable def crit0_W_2 : Fin 1 ≃ K7MatchingComplex.FieldCriticalCell W_2 0 :=
  crit0_W_1.trans
    (isCancellablePair_W_1_eta18_sigma4.criticalCellEquivOfNe (by omega) (by omega)).symm

/-- Exact row `i` of `(∂_2^{W_2})^T` obtained by eliminating `(η_{18}, σ_4)` via Proposition 3.1. -/
@[expose] def w2Row (i : Fin 22) (j : Fin 2) : ℤ :=
  let i' := Fin.succAbove 16 i
  let j' := Fin.succAbove 2 j
  w1Row i' j' - w1Row 16 j' * w1Row i' 2

/-- The exact `22 × 2` integer matrix `(∂_2^{W_2})^T`. -/
@[expose] def w2Matrix : Matrix (Fin 22) (Fin 2) ℤ :=
  Matrix.of w2Row

/-- Printed `22 × 2` matrix `(\partial_2^{\W_2})^T` in `boundary.tex:1418-1443` (propagating the
sign typo `-1` instead of `+1` at row `η_{21}`, column `σ_2`, `boundary.tex:1439`). -/
@[expose] def printedW2Matrix : Matrix (Fin 22) (Fin 2) ℤ :=
  Matrix.of fun i j ↦ if i = 18 ∧ j = 1 then -1 else w2Row i j

/-- `∂_1^{W_2} = 0` on `C_1^{W_2}(M(K_7); ℤ)`. -/
theorem morseBoundary_W_2_one_eq_zero :
    K7MatchingComplex.morseBoundary W_2 ℤ 0 = 0 := by
  refine LinearMap.ext fun c ↦ Finsupp.ext fun τ ↦ ?_
  have hx := congrArg (fun f ↦ f (crit0_W_1 0))
    (LinearMap.congr_fun (theorem_1_1_part3 isCancellablePair_W_1_eta18_sigma4 ℤ) c)
  rw [K7MatchingComplex.morseOutBoundary_succ, K7MatchingComplex.morseOutBoundary_succ,
    morseBoundary_W_1_one_eq_zero, prevChainEquivOfNe_succ] at hx
  change (critChainEquivOfNe isCancellablePair_W_1_eta18_sigma4 ℤ (by omega) (by omega)
    (K7MatchingComplex.morseBoundary W_2 ℤ 0 c)) (crit0_W_1 0) = 0 at hx
  obtain ⟨k, rfl⟩ := crit0_W_2.surjective τ
  fin_cases k
  simpa [crit0_W_2] using hx

/-- Exact formula for `K7MatchingComplex.discreteMorseBoundaryCoeff W_2 ℤ (crit2_W_2 i)
(crit1_W_2 j)`. -/
theorem discreteMorseBoundaryCoeff_W_2_two (i : Fin 22) (j : Fin 2) :
    K7MatchingComplex.discreteMorseBoundaryCoeff W_2 ℤ (crit2_W_2 i) (crit1_W_2 j) =
      w2Matrix i j := by
  rw [proposition_3_1_coeff isGradientVectorField_W_1 isCancellablePair_W_1_eta18_sigma4 ℤ]
  have hi : critUpperIncl isCancellablePair_W_1_eta18_sigma4 (crit2_W_2 i) =
      crit2_W_1 (Fin.succAbove 16 i) := Subtype.ext (critUpperIncl_val _ _)
  have hj : critLowerIncl isCancellablePair_W_1_eta18_sigma4 (crit1_W_2 j) =
      crit1_W_1 (Fin.succAbove 2 j) := Subtype.ext (critLowerIncl_val _ _)
  have h16 : (⟨(crit2_V_K7 17).1, isCancellablePair_W_1_eta18_sigma4.isCritical_upper⟩ :
      K7MatchingComplex.FieldCriticalCell W_1 2) = crit2_W_1 16 :=
    Subtype.ext (congrArg (fun k ↦ (crit2_V_K7 k).1) (by decide : Fin.succAbove 7 16 = 17)).symm
  have h2 : (⟨(crit1_V_K7 3).1, isCancellablePair_W_1_eta18_sigma4.isCritical_lower⟩ :
      K7MatchingComplex.FieldCriticalCell W_1 1) = crit1_W_1 2 :=
    Subtype.ext (congrArg (fun k ↦ (crit1_V_K7 k).1) (by decide : Fin.succAbove 2 2 = 3)).symm
  rw [hi, hj, h16, h2, discreteMorseBoundaryCoeff_W_1_two, discreteMorseBoundaryCoeff_W_1_two,
    discreteMorseBoundaryCoeff_W_1_two, discreteMorseBoundaryCoeff_W_1_two]
  simp only [w1Matrix, w2Matrix, Matrix.of_apply, w2Row]
  have h00 : w1Row 16 2 = 1 := by decide
  rw [h00, one_mul, mul_comm]

/-- The transpose matrix `(∂_2^{W_2})^T` in critical bases equals `w2Matrix`. -/
theorem morseBoundary_W_2_two_toMatrix_transpose :
    (basisToMatrix (critBasis ℤ crit2_W_2) (critBasis ℤ crit1_W_2)
      (K7MatchingComplex.morseBoundary W_2 ℤ 1))ᵀ = w2Matrix := by
  ext i j
  simp [discreteMorseBoundaryCoeff_W_2_two]

/-- Discrepancy 2 (`boundary.tex:1439`): in row `η_{21}` (`i = 18`) and column `σ_2` (`j = 1`),
the true entry of `(∂_2^{W_2})^T` is `+1`, whereas `boundary.tex:1439` prints `-1`. -/
theorem appendix_A_w2_eta21_discrepancy :
    K7MatchingComplex.discreteMorseBoundaryCoeff W_2 ℤ (crit2_W_2 18) (crit1_W_2 1) = 1 ∧
      printedW2Matrix 18 1 = -1 := by
  rw [discreteMorseBoundaryCoeff_W_2_two]
  decide

/-- With the sign typo `-1` in `printedW2Matrix` (`boundary.tex:1439`), the `ℤ`-span of the rows
of `printedW2Matrix` is all of `Fin 2 → ℤ` (trivial cokernel `0`), contradicting `H_1 ≃ ℤ / 3ℤ`. -/
theorem printedW2Matrix_rowSpan_eq_top :
    Submodule.span ℤ (Set.range fun i : Fin 22 ↦ printedW2Matrix i) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  let S := Submodule.span ℤ (Set.range fun i : Fin 22 ↦ printedW2Matrix i)
  have hr1 : printedW2Matrix 1 ∈ S := Submodule.subset_span ⟨1, rfl⟩
  have hr2 : printedW2Matrix 2 ∈ S := Submodule.subset_span ⟨2, rfl⟩
  have hr18 : printedW2Matrix 18 ∈ S := Submodule.subset_span ⟨18, rfl⟩
  have hv1 : (![0, 1] : Fin 2 → ℤ) =
      (2 : ℤ) • (printedW2Matrix 2 - (2 : ℤ) • printedW2Matrix 1) +
        ((2 : ℤ) • printedW2Matrix 1 + printedW2Matrix 18) := by
    ext k; fin_cases k <;> decide
  have hv0 : (![1, 0] : Fin 2 → ℤ) =
      printedW2Matrix 1 + (2 : ℤ) • (![0, 1] : Fin 2 → ℤ) := by
    ext k; fin_cases k <;> decide
  have hv1_mem : (![0, 1] : Fin 2 → ℤ) ∈ S := by
    rw [hv1]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.sub_mem _ hr2 (Submodule.smul_mem _ _ hr1)))
      (Submodule.add_mem _ (Submodule.smul_mem _ _ hr1) hr18)
  have hv0_mem : (![1, 0] : Fin 2 → ℤ) ∈ S := by
    rw [hv0]
    exact Submodule.add_mem _ hr1 (Submodule.smul_mem _ _ hv1_mem)
  have hx_eq : x =
      x 0 • (![1, 0] : Fin 2 → ℤ) + x 1 • (![0, 1] : Fin 2 → ℤ) := by
    ext k; fin_cases k <;> simp
  rw [hx_eq]
  exact Submodule.add_mem _
    (Submodule.smul_mem _ _ hv0_mem) (Submodule.smul_mem _ _ hv1_mem)

/-! ### 3. Computation of `H_1(M(K_7); ℤ) ≃ₗ[ℤ] ZMod 3` across `V_K7`, `W_1`, `W_2` -/

private noncomputable def coordW2Equiv :
    K7MatchingComplex.DiscreteMorseChain W_2 ℤ 1 ≃ₗ[ℤ] (Fin 2 → ℤ) :=
  (Finsupp.linearEquivFunOnFinite ℤ ℤ (K7MatchingComplex.FieldCriticalCell W_2 1)).trans
    (LinearEquiv.funCongrLeft ℤ ℤ crit1_W_2)

private def mod3Map : (Fin 2 → ℤ) →ₗ[ℤ] ZMod 3 where
  toFun x := ((x 0 + 2 * x 1 : ℤ) : ZMod 3)
  map_add' x y := by
    simp only [Pi.add_apply, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
    ring
  map_smul' r x := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Int.cast_add, Int.cast_mul,
      Int.cast_ofNat]
    ring

private theorem mod3Map_surjective : Function.Surjective mod3Map := by
  intro z
  obtain ⟨n, rfl⟩ := ZMod.intCast_surjective z
  refine ⟨![n, 0], ?_⟩
  simp [mod3Map]

private theorem coordW2_range_eq_ker :
    (LinearMap.range (K7MatchingComplex.morseBoundary W_2 ℤ 1)).map coordW2Equiv.toLinearMap =
      LinearMap.ker mod3Map := by
  have hrow_div : ∀ i : Fin 22, (w2Matrix i 0 + 2 * w2Matrix i 1) % 3 = 0 := by decide
  have hrow_vec : ∀ i : Fin 22,
      coordW2Equiv (K7MatchingComplex.morseBoundary W_2 ℤ 1
        (Finsupp.single (crit2_W_2 i) 1)) = w2Matrix i := by
    intro i
    ext j
    simp [coordW2Equiv, K7MatchingComplex.morseBoundary_single_one,
      K7MatchingComplex.morseBoundaryCell_apply, discreteMorseBoundaryCoeff_W_2_two]
  apply le_antisymm
  · rintro _ ⟨_, ⟨c, rfl⟩, rfl⟩
    rw [LinearMap.mem_ker]
    have hc : c = ∑ i : Fin 22, c (crit2_W_2 i) • Finsupp.single (crit2_W_2 i) 1 := by
      ext σ
      obtain ⟨i, rfl⟩ := crit2_W_2.surjective σ
      simp [Finsupp.single_apply, crit2_W_2.injective.eq_iff]
    rw [hc, map_sum, map_sum, map_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [map_smul, map_smul, map_smul, LinearEquiv.coe_coe, hrow_vec i]
    have hd : (3 : ℤ) ∣ w2Matrix i 0 + 2 * w2Matrix i 1 := Int.dvd_of_emod_eq_zero (hrow_div i)
    obtain ⟨k, hk⟩ := hd
    have h3 : (3 : ZMod 3) = 0 := by decide
    have hz : mod3Map (w2Matrix i) = 0 := by
      dsimp only [mod3Map, LinearMap.coe_mk, AddHom.coe_mk]
      rw [hk, Int.cast_mul, Int.cast_ofNat, h3, zero_mul]
    rw [hz, smul_zero]
  · intro x hx
    rw [LinearMap.mem_ker] at hx
    change ((x 0 + 2 * x 1 : ℤ) : ZMod 3) = 0 at hx
    have hd : (3 : ℤ) ∣ x 0 + 2 * x 1 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp hx
    obtain ⟨k, hk⟩ := hd
    let b : ℤ := 2 * k - x 1
    let a : ℤ := x 0 - 2 * b
    let c : K7MatchingComplex.DiscreteMorseChain W_2 ℤ 2 :=
      a • Finsupp.single (crit2_W_2 1) 1 + b • Finsupp.single (crit2_W_2 2) 1
    refine ⟨K7MatchingComplex.morseBoundary W_2 ℤ 1 c, ⟨c, rfl⟩, ?_⟩
    simp only [c, map_add, map_smul, LinearEquiv.coe_coe, hrow_vec]
    ext j
    fin_cases j
    · change a * w2Matrix 1 0 + b * w2Matrix 2 0 = x 0
      have h10 : w2Matrix 1 0 = 1 := by decide
      have h20 : w2Matrix 2 0 = 2 := by decide
      rw [h10, h20]
      dsimp only [a]
      ring
    · change a * w2Matrix 1 1 + b * w2Matrix 2 1 = x 1
      have h11 : w2Matrix 1 1 = -2 := by decide
      have h21 : w2Matrix 2 1 = -1 := by decide
      rw [h11, h21]
      dsimp only [a, b]
      omega

/-- The first Morse homology group `H_1^{W_2}(M(K_7); ℤ)` is isomorphic to `ℤ / 3ℤ`
(`boundary.tex:1446`). -/
noncomputable def morseHomology_W_2_one_equiv_zmod3 :
    K7MatchingComplex.MorseHomology W_2 ℤ 1 ≃ₗ[ℤ] ZMod 3 := by
  have hker : LinearMap.ker (K7MatchingComplex.morseOutBoundary W_2 ℤ 1) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    rw [LinearMap.mem_ker, K7MatchingComplex.morseOutBoundary_succ]
    exact LinearMap.congr_fun morseBoundary_W_2_one_eq_zero x
  have eMid : K7MatchingComplex.MorseHomology W_2 ℤ 1 ≃ₗ[ℤ]
      K7MatchingComplex.DiscreteMorseChain W_2 ℤ 1 ⧸
        LinearMap.range (K7MatchingComplex.morseBoundary W_2 ℤ 1) := by
    refine Submodule.Quotient.equiv _ _ ((LinearEquiv.ofEq _ ⊤ hker).trans Submodule.topEquiv) ?_
    ext x
    refine ⟨?_, fun hmem ↦ ⟨⟨x, hker.symm ▸ Submodule.mem_top⟩, hmem, rfl⟩⟩
    rintro ⟨⟨y, _⟩, hmem, rfl⟩
    exact hmem
  exact eMid.trans ((Submodule.Quotient.equiv _ _ coordW2Equiv coordW2_range_eq_ker).trans
    (mod3Map.quotKerEquivOfSurjective mod3Map_surjective))

/-- The first Morse homology group `H_1^{W_1}(M(K_7); ℤ)` is isomorphic to `ℤ / 3ℤ`
(`boundary.tex:1446`). -/
noncomputable def morseHomology_W_1_one_equiv_zmod3 :
    K7MatchingComplex.MorseHomology W_1 ℤ 1 ≃ₗ[ℤ] ZMod 3 :=
  (K7MatchingComplex.simplicialHomologyMorseEquiv W_1 isGradientVectorField_W_1 ℤ 1).symm.trans
    ((K7MatchingComplex.simplicialHomologyMorseEquiv W_2 isGradientVectorField_W_2 ℤ 1).trans
      morseHomology_W_2_one_equiv_zmod3)

/-- The first Morse homology group `H_1^{V_K7}(M(K_7); ℤ)` is isomorphic to `ℤ / 3ℤ`
(`boundary.tex:1355`). -/
noncomputable def morseHomology_V_K7_one_equiv_zmod3 :
    K7MatchingComplex.MorseHomology V_K7 ℤ 1 ≃ₗ[ℤ] ZMod 3 :=
  (K7MatchingComplex.simplicialHomologyMorseEquiv V_K7 isGradientVectorField_V_K7 ℤ 1).symm.trans
    ((K7MatchingComplex.simplicialHomologyMorseEquiv W_2 isGradientVectorField_W_2 ℤ 1).trans
      morseHomology_W_2_one_equiv_zmod3)

/-- The first integral simplicial homology group `H_1(M(K_7); ℤ)` of the matching complex of `K_7`
is isomorphic to `ℤ / 3ℤ` (`boundary.tex:1355, 1446`). -/
noncomputable def simplicialHomology_K7_one_equiv_zmod3 :
    K7MatchingComplex.SimplicialHomology ℤ 1 ≃ₗ[ℤ] ZMod 3 :=
  (K7MatchingComplex.simplicialHomologyMorseEquiv W_2 isGradientVectorField_W_2 ℤ 1).trans
    morseHomology_W_2_one_equiv_zmod3

end Papers.arxiv_2502_06520
