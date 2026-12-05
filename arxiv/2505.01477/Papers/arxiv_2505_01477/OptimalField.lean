module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anupam Mondal, Sajal Mukherjee, Kuldeep
   Saha, "Corrigendum to "Topology of matching complexes of complete graphs via discrete Morse
   theory'' [arXiv:2305.02973, Discrete Math. Theor. Comput. Sci. 26:3#13 (2024)]",
   arXiv:2505.01477 (v1), https://arxiv.org/abs/2505.01477. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_01477.GradientPaths
public import Papers.arxiv_2505_01477.CriticalSimplices
public import PaperLib.AlgebraicTopology.SimplicialComplex.DiscreteMorseInequalities
public import Mathlib.Data.ZMod.Defs
public import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Optimal Gradient Vector Field $\mathcal{M}^\odot$ on $M_7$ and Disproof of Conjecture 5.1

This module constructs both the two-pair cancelled gradient vector field $\mathcal{M}^{**}$
(`mDoubleStar`) from `[mms]` (discussed in Section 1) and the three-pair cancelled gradient vector
field $\mathcal{M}^\odot$ (`mOdot`) from Section 2 of `arXiv:2505.01477v1`, proves exact critical
simplex counts for both fields under standard Lean axioms, computes the simplicial Betti numbers of
$M_7$ over $\mathbb{F}_3$ (`β_0 = 1`, `β_1 = 1`, `β_2 = 21`, `β_p = 0` for `p ≥ 3`) for every
linear order on `K7.edgeSet`, concludes that $\mathcal{M}^\odot$ is optimal on $M_7$ (Section 2
Theorem), and disproves Conjecture 5.1 of `[mms]` (`¬ mDoubleStar.IsOptimal`).

## Main declarations

- `mDoubleStar`, `mDoubleStar_def`, `mDoubleStar_isGradientVectorField`,
  `isCritical_mDoubleStar_iff`, `isCritical_mDoubleStar_sigma1`, `isCritical_mDoubleStar_sigma2`,
  `not_isCritical_mDoubleStar_sigma3`, `not_isCritical_mDoubleStar_sigma4`,
  `not_isCritical_mDoubleStar_eta1`, `not_isCritical_mDoubleStar_eta2`,
  `criticalSimplices_mDoubleStar_zero`, `criticalSimplices_mDoubleStar_one`,
  `criticalCount_mDoubleStar_zero`, `criticalCount_mDoubleStar_one`,
  `criticalCount_mDoubleStar_two`, `criticalCount_mDoubleStar_ge_three`: construction, acyclicity,
  and critical simplex counts `(1, 2, 22, 0)` of $\mathcal{M}^{**}$.
- `mOdot`, `mOdot_def`, `mOdot_isGradientVectorField`, `isCritical_mOdot_iff`,
  `isCritical_mOdot_sigma2`, `not_isCritical_mOdot_sigma1`, `not_isCritical_mOdot_sigma3`,
  `not_isCritical_mOdot_sigma4`, `not_isCritical_mOdot_eta1`, `not_isCritical_mOdot_eta2`,
  `not_isCritical_mOdot_eta3`, `criticalSimplices_mOdot_zero`, `criticalSimplices_mOdot_one`,
  `criticalCount_mOdot_zero`, `criticalCount_mOdot_one`, `criticalCount_mOdot_two`,
  `criticalCount_mOdot_ge_three`: construction, acyclicity, and critical simplex counts
  `(1, 1, 21, 0)` of $\mathcal{M}^\odot$.
- `bettiNumber_M7_zmod3_zero`, `bettiNumber_M7_zmod3_one`, `bettiNumber_M7_zmod3_two`,
  `bettiNumber_M7_zmod3_ge_three`: exact Betti numbers of $M_7$ over `ZMod 3` for any linear
  order on `K7.edgeSet`.
- `mOdot_isOptimal`, `morse_lower_bound_M7`, `exists_optimal_gradientVectorField_M7`,
  `not_mDoubleStar_isOptimal`: optimality of $\mathcal{M}^\odot$, Section 2 Theorem, theoretical
  lower bounds, and disproof of Conjecture 5.1 of `[mms]`.

## Source correspondence

- `matching-complex-corrigendum.tex` (`arXiv:2505.01477v1`):
  - Section 1 (L53–L58): `mDoubleStar`, `mDoubleStar_isGradientVectorField`,
    `criticalSimplices_mDoubleStar_one`, `criticalCount_mDoubleStar_zero`..`two`.
  - Section 2 (L589–L594, L1316–L1327): `mOdot`, `mOdot_isGradientVectorField`,
    `criticalSimplices_mOdot_one`, `criticalCount_mOdot_zero`..`ge_three`,
    `morse_lower_bound_M7`, `mOdot_isOptimal`, `exists_optimal_gradientVectorField_M7`,
    `not_mDoubleStar_isOptimal`.

## Formalization Notes

In `matching-complex-corrigendum.tex` (`arXiv:2505.01477v1`,
Section 2, L1326), the proof states there is `4 - 3 = 1` critical `1`-simplex `(viz., \sigma_4)`,
whereas `(\eta_1, \sigma_4)` was just cancelled and `not_isCritical_mOdot_sigma4` and
`criticalSimplices_mOdot_one` show the sole surviving critical `1`-simplex is `\sigma_2`.
-/

namespace Papers.arxiv_2505_01477

open Finset AbstractSimplicialComplex SimpleGraph

/-! ### 1. Simultaneous two-pair $\mathcal{M}^{**}$ and three-pair $\mathcal{M}^\odot$ -/

section CancelledFields

private lemma cancelEta2_isCritical (i : Fin 2) : mStar.IsCritical (cancelEta2 i) := by
  fin_cases i
  · exact mStar_isCritical_eta1
  · exact mStar_isCritical_eta2

private lemma cancelEta2_inj : Function.Injective cancelEta2 := by
  intro i j h; fin_cases i <;> fin_cases j
  · rfl
  · exact absurd h eta1_ne_eta2
  · exact absurd h.symm eta1_ne_eta2
  · rfl

private lemma cancelSigma2_isCritical (i : Fin 2) : mStar.IsCritical (cancelSigma2 i) := by
  fin_cases i
  · exact mStar_isCritical_sigma4
  · exact mStar_isCritical_sigma3

private lemma cancelSigma2_inj : Function.Injective cancelSigma2 := by
  intro i j h; fin_cases i <;> fin_cases j
  · rfl
  · exact absurd h.symm sigma3_ne_sigma4
  · exact absurd h sigma3_ne_sigma4
  · rfl

private lemma cancelGamma2_path (i : Fin 2) :
    mStar.IsFaceToCritPath (cancelEta2 i) (cancelSigma2 i) (cancelGamma2 i) := by
  fin_cases i
  · exact pathEta1Sigma4_isFaceToCritPath
  · exact pathEta2Sigma3_isFaceToCritPath

private lemma cancelGamma2_uniq (i : Fin 2) (δ : List (Finset K7.edgeSet))
    (hδ : mStar.IsFaceToCritPath (cancelEta2 i) (cancelSigma2 i) δ) : δ = cancelGamma2 i := by
  fin_cases i
  · exact unique_faceToCritPath_eta1_sigma4 δ hδ
  · exact unique_faceToCritPath_eta2_sigma3 δ hδ

private lemma cancelEta2_card (i : Fin 2) : (cancelEta2 i).card = 1 + 2 := by
  fin_cases i
  · exact eta1_card
  · exact eta2_card

private lemma cancelEta2_disj (i j : Fin 2) : cancelEta2 i ≠ cancelSigma2 j := fun h ↦ by
  have h1 := cancelEta2_card i
  have h2 : (cancelSigma2 j).card = 2 := by
    fin_cases j
    · exact sigma4_card
    · exact sigma3_card
  rw [h] at h1; omega

private lemma cancelEta3_isCritical (i : Fin 3) : mStar.IsCritical (cancelEta3 i) := by
  fin_cases i
  · exact mStar_isCritical_eta1
  · exact mStar_isCritical_eta2
  · exact mStar_isCritical_eta3

private lemma cancelEta3_inj : Function.Injective cancelEta3 := by
  intro i j h; fin_cases i <;> fin_cases j
  · rfl
  · exact absurd h eta1_ne_eta2
  · exact absurd h eta1_ne_eta3
  · exact absurd h.symm eta1_ne_eta2
  · rfl
  · exact absurd h eta2_ne_eta3
  · exact absurd h.symm eta1_ne_eta3
  · exact absurd h.symm eta2_ne_eta3
  · rfl

private lemma cancelSigma3_isCritical' (i : Fin 3) : mStar.IsCritical (cancelSigma3 i) := by
  fin_cases i
  · exact mStar_isCritical_sigma4
  · exact mStar_isCritical_sigma3
  · exact mStar_isCritical_sigma1

private lemma cancelSigma3_inj : Function.Injective cancelSigma3 := by
  intro i j h; fin_cases i <;> fin_cases j
  · rfl
  · exact absurd h.symm sigma3_ne_sigma4
  · exact absurd h.symm sigma1_ne_sigma4
  · exact absurd h sigma3_ne_sigma4
  · rfl
  · exact absurd h.symm sigma1_ne_sigma3
  · exact absurd h sigma1_ne_sigma4
  · exact absurd h sigma1_ne_sigma3
  · rfl

private lemma cancelGamma3_path (i : Fin 3) :
    mStar.IsFaceToCritPath (cancelEta3 i) (cancelSigma3 i) (cancelGamma3 i) := by
  fin_cases i
  · exact pathEta1Sigma4_isFaceToCritPath
  · exact pathEta2Sigma3_isFaceToCritPath
  · exact pathEta3Sigma1_isFaceToCritPath

private lemma cancelGamma3_uniq (i : Fin 3) (δ : List (Finset K7.edgeSet))
    (hδ : mStar.IsFaceToCritPath (cancelEta3 i) (cancelSigma3 i) δ) : δ = cancelGamma3 i := by
  fin_cases i
  · exact unique_faceToCritPath_eta1_sigma4 δ hδ
  · exact unique_faceToCritPath_eta2_sigma3 δ hδ
  · exact unique_faceToCritPath_eta3_sigma1 δ hδ

private lemma cancelEta3_card (i : Fin 3) : (cancelEta3 i).card = 1 + 2 := by
  fin_cases i
  · exact eta1_card
  · exact eta2_card
  · exact eta3_card

private lemma cancelEta3_disj (i j : Fin 3) : cancelEta3 i ≠ cancelSigma3 j := fun h ↦ by
  have h1 := cancelEta3_card i
  have h2 : (cancelSigma3 j).card = 2 := by
    fin_cases j
    · exact sigma4_card
    · exact sigma3_card
    · exact sigma1_card
  rw [h] at h1; omega

@[expose] public section

/-- The gradient vector field $\mathcal{M}^{**}$ on $M_7$ obtained by cancelling `(eta1, sigma4)`
and `(eta2, sigma3)` simultaneously from `mStar` (`[mms]`). -/
noncomputable def mDoubleStar : DiscreteVectorField M7 :=
  mStar.cancelPairs cancelEta2 cancelSigma2 cancelGamma2

/-- The optimal gradient vector field $\mathcal{M}^\odot$ on $M_7$ obtained in Section 2 of
`arXiv:2505.01477v1` by simultaneous cancellation of `(eta1, sigma4)`, `(eta2, sigma3)`, and
`(eta3, sigma1)` from `mStar`. -/
noncomputable def mOdot : DiscreteVectorField M7 :=
  mStar.cancelPairs cancelEta3 cancelSigma3 cancelGamma3

end

public section

/-- Definitional formula for `mDoubleStar`. -/
theorem mDoubleStar_def :
    mDoubleStar = mStar.cancelPairs cancelEta2 cancelSigma2 cancelGamma2 := rfl

/-- `mDoubleStar` is a gradient vector field on `M7`. -/
theorem mDoubleStar_isGradientVectorField : mDoubleStar.IsGradientVectorField :=
  mStar_isGradientVectorField.cancelPairs cancelEta2_isCritical cancelEta2_inj
    cancelSigma2_isCritical cancelSigma2_inj cancelEta2_disj cancelGamma2_path
    cancelGamma2_uniq hersh_unique_perm_two

/-- Criticality characterization for `mDoubleStar`. -/
theorem isCritical_mDoubleStar_iff (τ : Finset K7.edgeSet) :
    mDoubleStar.IsCritical τ ↔
      mStar.IsCritical τ ∧ τ ≠ eta1 ∧ τ ≠ eta2 ∧ τ ≠ sigma3 ∧ τ ≠ sigma4 := by
  have h := DiscreteVectorField.isCritical_cancelPairs_iff mStar_isGradientVectorField
    cancelEta2_isCritical cancelEta2_inj cancelSigma2_isCritical cancelSigma2_inj
    cancelEta2_disj cancelGamma2_path cancelGamma2_uniq hersh_unique_perm_two τ
  rw [mDoubleStar_def, h]
  simp only [Fin.forall_fin_two, cancelEta2_apply, cancelSigma2_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, ne_eq]
  tauto

/-- `sigma1` remains critical in `mDoubleStar`. -/
theorem isCritical_mDoubleStar_sigma1 : mDoubleStar.IsCritical sigma1 := by
  rw [isCritical_mDoubleStar_iff]
  refine ⟨mStar_isCritical_sigma1, fun h ↦ ?_, fun h ↦ ?_, sigma1_ne_sigma3, sigma1_ne_sigma4⟩
  · have h1 := eta1_card; have h2 := sigma1_card; rw [h] at h2; omega
  · have h1 := eta2_card; have h2 := sigma1_card; rw [h] at h2; omega

/-- `sigma2` remains critical in `mDoubleStar`. -/
theorem isCritical_mDoubleStar_sigma2 : mDoubleStar.IsCritical sigma2 := by
  rw [isCritical_mDoubleStar_iff]
  refine ⟨mStar_isCritical_sigma2, fun h ↦ ?_, fun h ↦ ?_, sigma2_ne_sigma3, sigma2_ne_sigma4⟩
  · have h1 := eta1_card; have h2 := sigma2_card; rw [h] at h2; omega
  · have h1 := eta2_card; have h2 := sigma2_card; rw [h] at h2; omega

/-- `sigma3` is no longer critical in `mDoubleStar`. -/
theorem not_isCritical_mDoubleStar_sigma3 : ¬ mDoubleStar.IsCritical sigma3 := by
  rw [isCritical_mDoubleStar_iff]; exact fun h ↦ h.2.2.2.1 rfl

/-- `sigma4` is no longer critical in `mDoubleStar`. -/
theorem not_isCritical_mDoubleStar_sigma4 : ¬ mDoubleStar.IsCritical sigma4 := by
  rw [isCritical_mDoubleStar_iff]; exact fun h ↦ h.2.2.2.2 rfl

/-- `eta1` is no longer critical in `mDoubleStar`. -/
theorem not_isCritical_mDoubleStar_eta1 : ¬ mDoubleStar.IsCritical eta1 := by
  rw [isCritical_mDoubleStar_iff]; exact fun h ↦ h.2.1 rfl

/-- `eta2` is no longer critical in `mDoubleStar`. -/
theorem not_isCritical_mDoubleStar_eta2 : ¬ mDoubleStar.IsCritical eta2 := by
  rw [isCritical_mDoubleStar_iff]; exact fun h ↦ h.2.2.1 rfl

/-- The set of critical `0`-simplices of `mDoubleStar` is `{{e12_13}}`. -/
theorem criticalSimplices_mDoubleStar_zero : mDoubleStar.criticalSimplices 0 = {{e12_13}} := by
  ext τ
  simp only [DiscreteVectorField.mem_criticalSimplices_iff, isCritical_mDoubleStar_iff,
    Finset.mem_singleton]
  constructor
  · rintro ⟨hcard, hm, _⟩
    exact (isCritical_mStar_iff_zero hcard).mp hm
  · rintro rfl
    refine ⟨Finset.card_singleton _, mStar_isCritical_e12_13, ?_, ?_, ?_, ?_⟩ <;>
      intro h <;> have h1 := Finset.card_singleton e12_13 <;> rw [h] at h1
    · have := eta1_card; omega
    · have := eta2_card; omega
    · have := sigma3_card; omega
    · have := sigma4_card; omega

/-- The set of critical `1`-simplices of `mDoubleStar` is `{sigma1, sigma2}`. -/
theorem criticalSimplices_mDoubleStar_one :
    mDoubleStar.criticalSimplices 1 = {sigma1, sigma2} := by
  ext τ
  simp only [DiscreteVectorField.mem_criticalSimplices_iff, isCritical_mDoubleStar_iff,
    Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hcard, hm, _, _, hs3, hs4⟩
    rcases (isCritical_mStar_iff_one hcard).mp hm with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact (hs3 rfl).elim
    · exact (hs4 rfl).elim
  · rintro (rfl | rfl)
    · have hc := (isCritical_mDoubleStar_iff sigma1).mp isCritical_mDoubleStar_sigma1
      exact ⟨sigma1_card, hc⟩
    · have hc := (isCritical_mDoubleStar_iff sigma2).mp isCritical_mDoubleStar_sigma2
      exact ⟨sigma2_card, hc⟩

/-- `mDoubleStar` has `1` critical `0`-simplex. -/
theorem criticalCount_mDoubleStar_zero : mDoubleStar.criticalCount 0 = 1 := by
  rw [DiscreteVectorField.criticalCount_def, criticalSimplices_mDoubleStar_zero,
    Finset.card_singleton]

/-- `mDoubleStar` has `2` critical `1`-simplices (`sigma1` and `sigma2`). -/
theorem criticalCount_mDoubleStar_one : mDoubleStar.criticalCount 1 = 2 := by
  rw [DiscreteVectorField.criticalCount_def, criticalSimplices_mDoubleStar_one,
    Finset.card_pair sigma1_ne_sigma2]

/-- `mDoubleStar` has `22` critical `2`-simplices. -/
theorem criticalCount_mDoubleStar_two : mDoubleStar.criticalCount 2 = 22 := by
  have h := DiscreteVectorField.criticalCount_cancelPairs_succ (p := 1)
    mStar_isGradientVectorField cancelEta2_isCritical cancelEta2_inj
    cancelSigma2_isCritical cancelSigma2_inj cancelGamma2_path cancelGamma2_uniq
    hersh_unique_perm_two cancelEta2_card
  change mDoubleStar.criticalCount 2 + 2 = mStar.criticalCount 2 at h
  rw [criticalCount_mStar_two] at h
  omega

/-- `mDoubleStar` has `0` critical `p`-simplices for all `p ≥ 3`. -/
theorem criticalCount_mDoubleStar_ge_three {p : ℕ} (hp : 3 ≤ p) :
    mDoubleStar.criticalCount p = 0 := by
  have h := DiscreteVectorField.criticalCount_cancelPairs_of_ne (p := 1) (q := p)
    mStar_isGradientVectorField cancelEta2_isCritical cancelEta2_inj
    cancelSigma2_isCritical cancelSigma2_inj cancelGamma2_path cancelGamma2_uniq
    hersh_unique_perm_two cancelEta2_card (by omega) (by omega)
  change mDoubleStar.criticalCount p = mStar.criticalCount p at h
  rw [criticalCount_mStar_ge_three hp] at h
  exact h

/-- Definitional formula for `mOdot`. -/
theorem mOdot_def :
    mOdot = mStar.cancelPairs cancelEta3 cancelSigma3 cancelGamma3 := rfl

/-- `mOdot` is a gradient vector field on `M7`. -/
theorem mOdot_isGradientVectorField : mOdot.IsGradientVectorField :=
  mStar_isGradientVectorField.cancelPairs cancelEta3_isCritical cancelEta3_inj
    cancelSigma3_isCritical' cancelSigma3_inj cancelEta3_disj cancelGamma3_path
    cancelGamma3_uniq hersh_unique_perm_three

/-- Criticality characterization for `mOdot`. -/
theorem isCritical_mOdot_iff (τ : Finset K7.edgeSet) :
    mOdot.IsCritical τ ↔
      mStar.IsCritical τ ∧ τ ≠ eta1 ∧ τ ≠ eta2 ∧ τ ≠ eta3 ∧
        τ ≠ sigma1 ∧ τ ≠ sigma3 ∧ τ ≠ sigma4 := by
  have h := DiscreteVectorField.isCritical_cancelPairs_iff mStar_isGradientVectorField
    cancelEta3_isCritical cancelEta3_inj cancelSigma3_isCritical' cancelSigma3_inj
    cancelEta3_disj cancelGamma3_path cancelGamma3_uniq hersh_unique_perm_three τ
  rw [mOdot_def, h]
  constructor
  · rintro ⟨hm, h1, h2⟩
    refine ⟨hm, h1 0, h1 1, h1 2, h2 2, h2 1, h2 0⟩
  · rintro ⟨hm, he1, he2, he3, hs1, hs3, hs4⟩
    refine ⟨hm, fun i ↦ ?_, fun j ↦ ?_⟩
    · fin_cases i
      · exact he1
      · exact he2
      · exact he3
    · fin_cases j
      · exact hs4
      · exact hs3
      · exact hs1

/-- `sigma2` is critical with respect to `mOdot`. -/
theorem isCritical_mOdot_sigma2 : mOdot.IsCritical sigma2 := by
  rw [isCritical_mOdot_iff]
  refine ⟨mStar_isCritical_sigma2, ?_, ?_, ?_, sigma1_ne_sigma2.symm, sigma2_ne_sigma3,
    sigma2_ne_sigma4⟩ <;> intro h <;> have hs := sigma2_card <;> rw [h] at hs
  · have := eta1_card; omega
  · have := eta2_card; omega
  · have := eta3_card; omega

/-- `sigma1` is not critical with respect to `mOdot`. -/
theorem not_isCritical_mOdot_sigma1 : ¬ mOdot.IsCritical sigma1 := by
  rw [isCritical_mOdot_iff]; exact fun h ↦ h.2.2.2.2.1 rfl

/-- `sigma3` is not critical with respect to `mOdot`. -/
theorem not_isCritical_mOdot_sigma3 : ¬ mOdot.IsCritical sigma3 := by
  rw [isCritical_mOdot_iff]; exact fun h ↦ h.2.2.2.2.2.1 rfl

/-- `sigma4` is not critical with respect to `mOdot` (correcting the proof-prose slip `\sigma_4`
at L1326 of `arXiv:2505.01477v1`). -/
theorem not_isCritical_mOdot_sigma4 : ¬ mOdot.IsCritical sigma4 := by
  rw [isCritical_mOdot_iff]; exact fun h ↦ h.2.2.2.2.2.2 rfl

/-- `eta1` is not critical with respect to `mOdot`. -/
theorem not_isCritical_mOdot_eta1 : ¬ mOdot.IsCritical eta1 := by
  rw [isCritical_mOdot_iff]; exact fun h ↦ h.2.1 rfl

/-- `eta2` is not critical with respect to `mOdot`. -/
theorem not_isCritical_mOdot_eta2 : ¬ mOdot.IsCritical eta2 := by
  rw [isCritical_mOdot_iff]; exact fun h ↦ h.2.2.1 rfl

/-- `eta3` is not critical with respect to `mOdot`. -/
theorem not_isCritical_mOdot_eta3 : ¬ mOdot.IsCritical eta3 := by
  rw [isCritical_mOdot_iff]; exact fun h ↦ h.2.2.2.1 rfl

/-- The set of critical `0`-simplices of `mOdot` is `{{e12_13}}`. -/
theorem criticalSimplices_mOdot_zero : mOdot.criticalSimplices 0 = {{e12_13}} := by
  ext τ
  simp only [DiscreteVectorField.mem_criticalSimplices_iff, isCritical_mOdot_iff,
    Finset.mem_singleton]
  constructor
  · rintro ⟨hcard, hm, _⟩
    exact (isCritical_mStar_iff_zero hcard).mp hm
  · rintro rfl
    refine ⟨Finset.card_singleton _, mStar_isCritical_e12_13, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      intro h <;> have h1 := Finset.card_singleton e12_13 <;> rw [h] at h1
    · have := eta1_card; omega
    · have := eta2_card; omega
    · have := eta3_card; omega
    · have := sigma1_card; omega
    · have := sigma3_card; omega
    · have := sigma4_card; omega

/-- The unique critical `1`-simplex of `mOdot` is `sigma2`. -/
theorem criticalSimplices_mOdot_one : mOdot.criticalSimplices 1 = {sigma2} := by
  ext τ
  simp only [DiscreteVectorField.mem_criticalSimplices_iff, isCritical_mOdot_iff,
    Finset.mem_singleton]
  constructor
  · rintro ⟨hcard, hm, _, _, _, hs1, hs3, hs4⟩
    rcases (isCritical_mStar_iff_one hcard).mp hm with rfl | rfl | rfl | rfl
    · exact (hs1 rfl).elim
    · rfl
    · exact (hs3 rfl).elim
    · exact (hs4 rfl).elim
  · rintro rfl
    exact ⟨sigma2_card, (isCritical_mOdot_iff sigma2).mp isCritical_mOdot_sigma2⟩

/-- `mOdot` has `1` critical `0`-simplex. -/
theorem criticalCount_mOdot_zero : mOdot.criticalCount 0 = 1 := by
  rw [DiscreteVectorField.criticalCount_def, criticalSimplices_mOdot_zero, Finset.card_singleton]

/-- `mOdot` has `1` critical `1`-simplex. -/
theorem criticalCount_mOdot_one : mOdot.criticalCount 1 = 1 := by
  rw [DiscreteVectorField.criticalCount_def, criticalSimplices_mOdot_one, Finset.card_singleton]

/-- `mOdot` has `21` critical `2`-simplices. -/
theorem criticalCount_mOdot_two : mOdot.criticalCount 2 = 21 := by
  have h := DiscreteVectorField.criticalCount_cancelPairs_succ (p := 1)
    mStar_isGradientVectorField cancelEta3_isCritical cancelEta3_inj
    cancelSigma3_isCritical' cancelSigma3_inj cancelGamma3_path cancelGamma3_uniq
    hersh_unique_perm_three cancelEta3_card
  change mOdot.criticalCount 2 + 3 = mStar.criticalCount 2 at h
  rw [criticalCount_mStar_two] at h
  omega

/-- `mOdot` has `0` critical `p`-simplices for all `p ≥ 3`. -/
theorem criticalCount_mOdot_ge_three {p : ℕ} (hp : 3 ≤ p) : mOdot.criticalCount p = 0 := by
  have h := DiscreteVectorField.criticalCount_cancelPairs_of_ne (p := 1) (q := p)
    mStar_isGradientVectorField cancelEta3_isCritical cancelEta3_inj
    cancelSigma3_isCritical' cancelSigma3_inj cancelGamma3_path cancelGamma3_uniq
    hersh_unique_perm_three cancelEta3_card (by omega) (by omega)
  change mOdot.criticalCount p = mStar.criticalCount p at h
  rw [criticalCount_mStar_ge_three hp] at h
  exact h

end

end CancelledFields

/-! ### 2. Homology of $M_7$ over $\mathbb{F}_3$ via explicit cycle and `1`-cocycle -/

section HomologyM7

private def vGroup (v : Fin 7) : Fin 4 := ⟨(v.1 + 1) / 2, by omega⟩

private def vSign (v : Fin 7) : ZMod 3 :=
  if v = 0 ∨ v.1 % 2 = 1 then 1 else 2

private lemma vSign_sq (v : Fin 7) : vSign v * vSign v = 1 := by
  fin_cases v <;> decide

private lemma vSign_add_eq_zero {u v : Fin 7} (hne : u ≠ v) (hg : vGroup u = vGroup v) :
    vSign u + vSign v = 0 := by
  revert u v hne hg
  decide

private lemma vGroup_eq_zero_iff (v : Fin 7) : vGroup v = 0 ↔ v = 0 := by
  fin_cases v <;> decide

private lemma vGroup_ne_of_triple {u v w : Fin 7} (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (hg : vGroup u = vGroup v) :
    vGroup w ≠ vGroup u ∧ vGroup u ∈ ({1, 2, 3} : Finset (Fin 4)) := by
  have hu1 : (u.1 + 1) / 2 = (v.1 + 1) / 2 := congrArg Fin.val hg
  have hne1 : u.1 ≠ v.1 := Fin.val_ne_of_ne huv
  have hne2 : u.1 ≠ w.1 := Fin.val_ne_of_ne huw
  have hne3 : v.1 ≠ w.1 := Fin.val_ne_of_ne hvw
  have h1 : (w.1 + 1) / 2 ≠ (u.1 + 1) / 2 := by omega
  have h2 : 1 ≤ (u.1 + 1) / 2 ∧ (u.1 + 1) / 2 ≤ 3 := by omega
  refine ⟨fun h ↦ h1 (congrArg Fin.val h), ?_⟩
  have hcases : vGroup u = 1 ∨ vGroup u = 2 ∨ vGroup u = 3 := by
    simp only [Fin.ext_iff, vGroup]
    omega
  rcases hcases with h | h | h <;> simp [h]

private def edgeGroups (e : K7.edgeSet) : Finset (Fin 4) := e.1.toFinset.image vGroup

private def edgeSign (e : K7.edgeSet) : ZMod 3 := ∏ v ∈ e.1.toFinset, vSign v

private lemma card_toFinset_edge (e : K7.edgeSet) : e.1.toFinset.card = 2 := by
  rcases e with ⟨ee, hee⟩
  induction ee using Sym2.ind with
  | _ u v =>
    have huv : u ≠ v := hee
    simp [Sym2.toFinset_mk_eq, huv]

private lemma exists_pair_toFinset (e : K7.edgeSet) :
    ∃ u v : Fin 7, u ≠ v ∧ e.1.toFinset = {u, v} := by
  rcases Finset.card_eq_two.mp (card_toFinset_edge e) with ⟨u, v, huv, heq⟩
  exact ⟨u, v, huv, heq⟩

private lemma edgeSign_pair {e : K7.edgeSet} {u v : Fin 7} (huv : u ≠ v)
    (heq : e.1.toFinset = {u, v}) : edgeSign e = vSign u * vSign v := by
  rw [edgeSign, heq, Finset.prod_pair huv]

private lemma edgeSign_sq (e : K7.edgeSet) : edgeSign e * edgeSign e = 1 := by
  obtain ⟨u, v, huv, heq⟩ := exists_pair_toFinset e
  rw [edgeSign_pair huv heq]
  calc (vSign u * vSign v) * (vSign u * vSign v)
      = (vSign u * vSign u) * (vSign v * vSign v) := by ring
    _ = 1 * 1 := by rw [vSign_sq u, vSign_sq v]
    _ = 1 := by ring

private lemma internal_edge_blocks {e : K7.edgeSet} (hcard : (edgeGroups e).card ≠ 2) :
    ∃ g ∈ ({1, 2, 3} : Finset (Fin 4)), edgeGroups e = {g} ∧
      ∀ e' : K7.edgeSet, Disjoint e.1.toFinset e'.1.toFinset → g ∉ edgeGroups e' := by
  obtain ⟨u, v, huv, heq⟩ := exists_pair_toFinset e
  have hg : vGroup u = vGroup v := by
    by_contra hne
    have h2 : (edgeGroups e).card = 2 := by
      rw [edgeGroups, heq, Finset.image_insert, Finset.image_singleton, Finset.card_pair hne]
    exact hcard h2
  obtain ⟨w, hw⟩ : ∃ w : Fin 7, w ≠ u ∧ w ≠ v := by
    have hlt : e.1.toFinset.card < (Finset.univ : Finset (Fin 7)).card := by
      rw [card_toFinset_edge e, Finset.card_fin]; omega
    obtain ⟨w, _, hwn⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    rw [heq, Finset.mem_insert, Finset.mem_singleton, not_or] at hwn
    exact ⟨w, hwn.1, hwn.2⟩
  have hgu := (vGroup_ne_of_triple huv hw.1.symm hw.2.symm hg).2
  refine ⟨vGroup u, hgu, ?_, fun e' hdisj hmem ↦ ?_⟩
  · rw [edgeGroups, heq, Finset.image_insert, Finset.image_singleton, hg, Finset.pair_eq_singleton]
  · rw [edgeGroups, Finset.mem_image] at hmem
    obtain ⟨x, hx_mem, hxg⟩ := hmem
    have hxu : x ≠ u := fun h ↦ Finset.disjoint_left.mp hdisj
      (heq ▸ Finset.mem_insert_self u {v}) (h ▸ hx_mem)
    have hxv : x ≠ v := fun h ↦ Finset.disjoint_left.mp hdisj
      (heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v)) (h ▸ hx_mem)
    exact (vGroup_ne_of_triple huv hxu.symm hxv.symm hg).1 hxg

private def phiAlt (e₁ e₂ : K7.edgeSet) : ZMod 3 :=
  if Disjoint e₁.1.toFinset e₂.1.toFinset ∧ (edgeGroups e₁).card = 2 ∧
      (edgeGroups e₂).card = 2 ∧ ({1, 2, 3} : Finset (Fin 4)) ⊆ edgeGroups e₁ ∪ edgeGroups e₂
  then
    (if (0 : Fin 7) ∈ e₁.1.toFinset then 2
     else if (0 : Fin 7) ∈ e₂.1.toFinset then 1
     else ∑ v ∈ e₁.1.toFinset, if vGroup v ∈ edgeGroups e₂ then vSign v else 0) *
      edgeSign e₁ * edgeSign e₂
  else 0

private lemma edgeGroups_subset_pos {e : K7.edgeSet} (h0 : (0 : Fin 7) ∉ e.1.toFinset) :
    edgeGroups e ⊆ ({1, 2, 3} : Finset (Fin 4)) := by
  intro g hg
  rw [edgeGroups, Finset.mem_image] at hg
  obtain ⟨v, hv, rfl⟩ := hg
  have hv0 : v ≠ 0 := fun h ↦ h0 (h ▸ hv)
  have hgv : vGroup v ≠ 0 := fun h ↦ hv0 ((vGroup_eq_zero_iff v).mp h)
  generalize h : vGroup v = g' at hgv ⊢
  fin_cases g'
  · exact (hgv rfl).elim
  · decide
  · decide
  · decide

private lemma two_subsets_inter_one {A B : Finset (Fin 4)}
    (hAsub : A ⊆ ({1, 2, 3} : Finset (Fin 4))) (hBsub : B ⊆ ({1, 2, 3} : Finset (Fin 4)))
    (hAc : A.card = 2) (hBc : B.card = 2) :
    (A ∩ B).card = 1 ∧ ({1, 2, 3} : Finset (Fin 4)) ⊆ A ∪ B ↔ A ≠ B := by
  have h1 : (A ∪ B).card ≤ 3 :=
    (Finset.card_le_card (Finset.union_subset hAsub hBsub)).trans (by decide)
  have h2 := Finset.card_union_add_card_inter A B
  constructor
  · rintro ⟨hi, _⟩ rfl; rw [Finset.inter_self, hAc] at hi; omega
  · intro hne
    have hlt : (A ∩ B).card < 2 := by
      by_contra hge
      have hsub1 : A ∩ B = A := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
      have hsub2 : A ∩ B = B := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
      exact hne (hsub1.symm.trans hsub2)
    have hci : (A ∩ B).card = 1 := by omega
    have hcu : (A ∪ B).card = 3 := by omega
    refine ⟨hci, ?_⟩
    rw [Finset.eq_of_subset_of_card_le (Finset.union_subset hAsub hBsub) (by
      rw [hcu]; decide)]

private lemma overlap_sum_unique {e₁ e₂ : K7.edgeSet} (u x : Fin 7) (hux : u ≠ x)
    (heq : e₁.1.toFinset = {u, x}) (hu : vGroup u ∈ edgeGroups e₂)
    (hx : vGroup x ∉ edgeGroups e₂) :
    (∑ v ∈ e₁.1.toFinset, if vGroup v ∈ edgeGroups e₂ then vSign v else 0) = vSign u := by
  rw [heq, Finset.sum_pair hux]
  simp only [hu, hx, ↓reduceIte, add_zero]

private lemma phiAlt_anti (e₁ e₂ : K7.edgeSet) : phiAlt e₂ e₁ = - phiAlt e₁ e₂ := by
  by_cases hguard : Disjoint e₁.1.toFinset e₂.1.toFinset ∧ (edgeGroups e₁).card = 2 ∧
      (edgeGroups e₂).card = 2 ∧ ({1, 2, 3} : Finset (Fin 4)) ⊆ edgeGroups e₁ ∪ edgeGroups e₂
  · have hguard' : Disjoint e₂.1.toFinset e₁.1.toFinset ∧ (edgeGroups e₂).card = 2 ∧
        (edgeGroups e₁).card = 2 ∧ ({1, 2, 3} : Finset (Fin 4)) ⊆ edgeGroups e₂ ∪ edgeGroups e₁ :=
      ⟨hguard.1.symm, hguard.2.2.1, hguard.2.1,
        Finset.union_comm (edgeGroups e₁) (edgeGroups e₂) ▸ hguard.2.2.2⟩
    rcases hguard with ⟨hdisj, hc1, hc2, hcov⟩
    simp only [phiAlt, hguard', ↓reduceIte, hdisj, hcov, and_self]
    by_cases h01 : (0 : Fin 7) ∈ e₁.1.toFinset
    · have h02 : (0 : Fin 7) ∉ e₂.1.toFinset := Finset.disjoint_left.mp hdisj h01
      simp only [h01, h02, ↓reduceIte]
      rw [show (1 : ZMod 3) = -2 by decide]; ring
    · by_cases h02 : (0 : Fin 7) ∈ e₂.1.toFinset
      · simp only [h01, h02, ↓reduceIte]
        rw [show (2 : ZMod 3) = -1 by decide]; ring
      · simp only [h01, h02, ↓reduceIte]
        have hs1 := edgeGroups_subset_pos h01
        have hs2 := edgeGroups_subset_pos h02
        have hne_grp : edgeGroups e₁ ≠ edgeGroups e₂ := fun heq ↦ by
          rw [heq, Finset.union_idempotent] at hcov
          have hcard := Finset.card_le_card hcov
          rw [hc2] at hcard; exact absurd hcard (by decide)
        obtain ⟨hi, _⟩ := (two_subsets_inter_one hs1 hs2 hc1 hc2).mpr hne_grp
        obtain ⟨g, hg⟩ := Finset.card_eq_one.mp hi
        have hg1 : g ∈ edgeGroups e₁ := (Finset.mem_inter.mp (hg ▸ Finset.mem_singleton_self g)).1
        have hg2 : g ∈ edgeGroups e₂ := (Finset.mem_inter.mp (hg ▸ Finset.mem_singleton_self g)).2
        obtain ⟨u, hu_mem, hug⟩ := Finset.mem_image.mp hg1
        obtain ⟨v, hv_mem, hvg⟩ := Finset.mem_image.mp hg2
        obtain ⟨x₁, x₂, hxne, heq1⟩ := exists_pair_toFinset e₁
        have hug_uniq : ∀ z ∈ e₁.1.toFinset, vGroup z ∈ edgeGroups e₂ ↔ z = u := fun z hz ↦ by
          constructor
          · intro hzg2
            have hzg : vGroup z ∈ edgeGroups e₁ ∩ edgeGroups e₂ :=
              Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem vGroup hz, hzg2⟩
            rw [hg, Finset.mem_singleton] at hzg
            by_contra hzu
            have hge1 : (edgeGroups e₁).card = 1 := by
              have hpair : e₁.1.toFinset = {u, z} := by
                rw [heq1, Finset.mem_insert, Finset.mem_singleton] at hz hu_mem
                rw [heq1]
                rcases hu_mem with rfl | hu' <;> rcases hz with rfl | hz'
                · exact (hzu rfl).elim
                · rw [hz']
                · rw [hu', Finset.pair_comm]
                · exact (hzu (hz'.trans hu'.symm)).elim
              rw [edgeGroups, hpair, Finset.image_insert, Finset.image_singleton,
                hzg.trans hug.symm, Finset.pair_eq_singleton, Finset.card_singleton]
            omega
          · rintro rfl; exact hug ▸ hg2
        obtain ⟨y₁, y₂, hyne, heq2⟩ := exists_pair_toFinset e₂
        have hvg_uniq : ∀ z ∈ e₂.1.toFinset, vGroup z ∈ edgeGroups e₁ ↔ z = v := fun z hz ↦ by
          constructor
          · intro hzg1
            have hzg : vGroup z ∈ edgeGroups e₁ ∩ edgeGroups e₂ :=
              Finset.mem_inter.mpr ⟨hzg1, Finset.mem_image_of_mem vGroup hz⟩
            rw [hg, Finset.mem_singleton] at hzg
            by_contra hzv
            have hge2 : (edgeGroups e₂).card = 1 := by
              have hpair : e₂.1.toFinset = {v, z} := by
                rw [heq2, Finset.mem_insert, Finset.mem_singleton] at hz hv_mem
                rw [heq2]
                rcases hv_mem with rfl | hv' <;> rcases hz with rfl | hz'
                · exact (hzv rfl).elim
                · rw [hz']
                · rw [hv', Finset.pair_comm]
                · exact (hzv (hz'.trans hv'.symm)).elim
              rw [edgeGroups, hpair, Finset.image_insert, Finset.image_singleton,
                hzg.trans hvg.symm, Finset.pair_eq_singleton, Finset.card_singleton]
            omega
          · rintro rfl; exact hvg ▸ hg1
        have h_ite1 : ∀ z ∈ e₁.1.toFinset,
            (if vGroup z ∈ edgeGroups e₂ then vSign z else 0) =
            (if z = u then vSign z else 0) := fun z hz ↦ by
          by_cases hzu : z = u
          · subst hzu; simp [(hug_uniq z hz).mpr rfl]
          · simp [hzu, (hug_uniq z hz).not.mpr hzu]
        have hsum1 : (∑ z ∈ e₁.1.toFinset, if vGroup z ∈ edgeGroups e₂ then vSign z else 0) =
            vSign u := by
          rw [Finset.sum_congr rfl h_ite1, Finset.sum_ite_eq' e₁.1.toFinset u]
          simp [hu_mem]
        have h_ite2 : ∀ z ∈ e₂.1.toFinset,
            (if vGroup z ∈ edgeGroups e₁ then vSign z else 0) =
            (if z = v then vSign z else 0) := fun z hz ↦ by
          by_cases hzv : z = v
          · subst hzv; simp [(hvg_uniq z hz).mpr rfl]
          · simp [hzv, (hvg_uniq z hz).not.mpr hzv]
        have hsum2 : (∑ z ∈ e₂.1.toFinset, if vGroup z ∈ edgeGroups e₁ then vSign z else 0) =
            vSign v := by
          rw [Finset.sum_congr rfl h_ite2, Finset.sum_ite_eq' e₂.1.toFinset v]
          simp [hv_mem]
        have huv_ne : u ≠ v := fun h ↦ Finset.disjoint_left.mp hdisj hu_mem (h ▸ hv_mem)
        have hsum0 := vSign_add_eq_zero huv_ne (hug.trans hvg.symm)
        have hvu : vSign v = - vSign u := eq_neg_of_add_eq_zero_right hsum0
        rw [hsum1, hsum2, hvu]
        ring
  · have hguard' : ¬ (Disjoint e₂.1.toFinset e₁.1.toFinset ∧ (edgeGroups e₂).card = 2 ∧
        (edgeGroups e₁).card = 2 ∧
        ({1, 2, 3} : Finset (Fin 4)) ⊆ edgeGroups e₂ ∪ edgeGroups e₁) := fun ⟨h1, h2, h3, h4⟩ ↦
      hguard ⟨h1.symm, h3, h2, Finset.union_comm (edgeGroups e₂) (edgeGroups e₁) ▸ h4⟩
    simp [phiAlt, hguard, hguard']

private def cobdry (e₀ e₁ e₂ : K7.edgeSet) : ZMod 3 :=
  phiAlt e₁ e₂ - phiAlt e₀ e₂ + phiAlt e₀ e₁

private lemma cobdry_swap12 (e₀ e₁ e₂ : K7.edgeSet) :
    cobdry e₀ e₂ e₁ = - cobdry e₀ e₁ e₂ := by
  simp only [cobdry, phiAlt_anti e₁ e₂]; ring

private lemma cobdry_swap01 (e₀ e₁ e₂ : K7.edgeSet) :
    cobdry e₁ e₀ e₂ = - cobdry e₀ e₁ e₂ := by
  simp only [cobdry, phiAlt_anti e₀ e₁]; ring

private lemma cobdry_rot (e₀ e₁ e₂ : K7.edgeSet) :
    cobdry e₁ e₂ e₀ = cobdry e₀ e₁ e₂ := by
  rw [cobdry_swap12, cobdry_swap01, neg_neg]

private lemma cobdry_zero_of_internal {e₀ e₁ e₂ : K7.edgeSet}
    (hd01 : Disjoint e₀.1.toFinset e₁.1.toFinset) (hd02 : Disjoint e₀.1.toFinset e₂.1.toFinset)
    (hcard : (edgeGroups e₀).card ≠ 2) : cobdry e₀ e₁ e₂ = 0 := by
  obtain ⟨g, hg, _, hblock⟩ := internal_edge_blocks hcard
  have hg1 : g ∉ edgeGroups e₁ := hblock e₁ hd01
  have hg2 : g ∉ edgeGroups e₂ := hblock e₂ hd02
  have h12 : phiAlt e₁ e₂ = 0 := by
    by_contra hne
    simp only [phiAlt, ite_eq_right_iff, not_forall] at hne
    obtain ⟨⟨_, _, _, hsub⟩, _⟩ := hne
    rcases Finset.mem_union.mp (hsub hg) with h | h
    · exact hg1 h
    · exact hg2 h
  have h02 : phiAlt e₀ e₂ = 0 := by simp [phiAlt, hcard]
  have h01 : phiAlt e₀ e₁ = 0 := by simp [phiAlt, hcard]
  simp [cobdry, h12, h02, h01]

private lemma edge_pair_of_mem {e : K7.edgeSet} {a : Fin 7} (ha : a ∈ e.1.toFinset) :
    ∃ b : Fin 7, b ≠ a ∧ e.1.toFinset = {a, b} := by
  obtain ⟨u, v, huv, heq⟩ := exists_pair_toFinset e
  rw [heq, Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with rfl | ha'
  · exact ⟨v, huv.symm, heq⟩
  · subst ha'; exact ⟨u, huv, heq.trans (Finset.pair_comm u a)⟩

private lemma cobdry_zero_of_zero_mem {e₀ e₁ e₂ : K7.edgeSet}
    (hd01 : Disjoint e₀.1.toFinset e₁.1.toFinset) (hd02 : Disjoint e₀.1.toFinset e₂.1.toFinset)
    (hd12 : Disjoint e₁.1.toFinset e₂.1.toFinset)
    (hc0 : (edgeGroups e₀).card = 2) (hc1 : (edgeGroups e₁).card = 2)
    (hc2 : (edgeGroups e₂).card = 2) (h0 : (0 : Fin 7) ∈ e₀.1.toFinset) :
    cobdry e₀ e₁ e₂ = 0 := by
  obtain ⟨u₀, hu₀_ne, heq0⟩ := edge_pair_of_mem h0
  set g₀ := vGroup u₀
  have hg₀_pos : g₀ ∈ ({1, 2, 3} : Finset (Fin 4)) := by
    have hgv : g₀ ≠ 0 := fun h ↦ hu₀_ne ((vGroup_eq_zero_iff u₀).mp h)
    generalize h : g₀ = g' at hgv ⊢
    fin_cases g'
    · exact (hgv rfl).elim
    · decide
    · decide
    · decide
  have hegr0 : edgeGroups e₀ = {0, g₀} := by
    rw [edgeGroups, heq0, Finset.image_insert, Finset.image_singleton]
    rfl
  have h0_not1 : (0 : Fin 7) ∉ e₁.1.toFinset := Finset.disjoint_left.mp hd01 h0
  have h0_not2 : (0 : Fin 7) ∉ e₂.1.toFinset := Finset.disjoint_left.mp hd02 h0
  have hsub1 : edgeGroups e₁ ⊆ ({1, 2, 3} : Finset (Fin 4)) := edgeGroups_subset_pos h0_not1
  have hsub2 : edgeGroups e₂ ⊆ ({1, 2, 3} : Finset (Fin 4)) := edgeGroups_subset_pos h0_not2
  have hnot_both : ¬ (g₀ ∈ edgeGroups e₁ ∧ g₀ ∈ edgeGroups e₂) := by
    rintro ⟨h1, h2⟩
    obtain ⟨w₁, hw₁_mem, hw₁g⟩ := Finset.mem_image.mp h1
    obtain ⟨w₂, hw₂_mem, hw₂g⟩ := Finset.mem_image.mp h2
    have h01 : w₁ ≠ u₀ := fun h ↦ Finset.disjoint_left.mp hd01
      (heq0 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self u₀)) (h ▸ hw₁_mem)
    have h02 : w₂ ≠ u₀ := fun h ↦ Finset.disjoint_left.mp hd02
      (heq0 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self u₀)) (h ▸ hw₂_mem)
    have h12 : w₁ ≠ w₂ := fun h ↦ Finset.disjoint_left.mp hd12 hw₁_mem (h ▸ hw₂_mem)
    exact (vGroup_ne_of_triple h12 h01 h02 (hw₁g.trans hw₂g.symm)).1 hw₁g.symm
  have aux_one : ∀ e₁' e₂' : K7.edgeSet,
      Disjoint e₀.1.toFinset e₁'.1.toFinset → Disjoint e₀.1.toFinset e₂'.1.toFinset →
      Disjoint e₁'.1.toFinset e₂'.1.toFinset →
      (edgeGroups e₁').card = 2 → (edgeGroups e₂').card = 2 →
      (0 : Fin 7) ∉ e₁'.1.toFinset → (0 : Fin 7) ∉ e₂'.1.toFinset →
      g₀ ∈ edgeGroups e₁' → g₀ ∉ edgeGroups e₂' →
      cobdry e₀ e₁' e₂' = 0 := by
    intro e₁' e₂' hd01' hd02' hd12' hc1' hc2' h01' h02' hg1' hg2'
    obtain ⟨u'₀, hu'₀_mem, hu'₀g⟩ := Finset.mem_image.mp hg1'
    obtain ⟨v₁, hv₁_ne, heq1'⟩ := edge_pair_of_mem hu'₀_mem
    have hu'₀_u₀ : u'₀ ≠ u₀ := fun h ↦ Finset.disjoint_left.mp hd01'
      (heq0 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self u₀)) (h ▸ hu'₀_mem)
    have hsg_u : vSign u'₀ = - vSign u₀ :=
      eq_neg_of_add_eq_zero_left (vSign_add_eq_zero hu'₀_u₀ hu'₀g)
    have hvg1 : vGroup v₁ ≠ g₀ := fun h ↦ by
      have h1 : (edgeGroups e₁').card = 1 := by
        rw [edgeGroups, heq1', Finset.image_insert, Finset.image_singleton, hu'₀g, h,
          Finset.pair_eq_singleton, Finset.card_singleton]
      omega
    have hv₁_pos : vGroup v₁ ∈ ({1, 2, 3} : Finset (Fin 4)) :=
      edgeGroups_subset_pos h01' (Finset.mem_image_of_mem vGroup
        (heq1' ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v₁)))
    have hegr2' : edgeGroups e₂' = ({1, 2, 3} : Finset (Fin 4)).erase g₀ := by
      refine Finset.eq_of_subset_of_card_le (fun x hx ↦
        Finset.mem_erase.mpr ⟨fun h ↦ hg2' (h ▸ hx), edgeGroups_subset_pos h02' hx⟩) ?_
      rw [Finset.card_erase_of_mem hg₀_pos, hc2']; decide
    have hv₁_in2 : vGroup v₁ ∈ edgeGroups e₂' := by
      rw [hegr2']; exact Finset.mem_erase.mpr ⟨hvg1, hv₁_pos⟩
    have hmiss01 : ¬ ({1, 2, 3} : Finset (Fin 4)) ⊆ edgeGroups e₀ ∪ edgeGroups e₁' := by
      intro hsub
      have hsub' : ({1, 2, 3} : Finset (Fin 4)) ⊆ {g₀, vGroup v₁} := by
        intro x hx
        rcases Finset.mem_union.mp (hsub hx) with hx0 | hx1
        · rw [hegr0, Finset.mem_insert, Finset.mem_singleton] at hx0
          rcases hx0 with rfl | rfl
          · exact absurd hx (by decide)
          · exact Finset.mem_insert_self _ _
        · rw [edgeGroups, heq1', Finset.image_insert, Finset.image_singleton,
            Finset.mem_insert, Finset.mem_singleton] at hx1
          rcases hx1 with h | h
          · exact (h.trans hu'₀g) ▸ Finset.mem_insert_self _ _
          · exact h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      have hc := Finset.card_le_card hsub'
      have hc' : ({g₀, vGroup v₁} : Finset (Fin 4)).card ≤ 2 := Finset.card_le_two
      have h3 : ({1, 2, 3} : Finset (Fin 4)).card = 3 := by decide
      omega
    have hcov02 : ({1, 2, 3} : Finset (Fin 4)) ⊆ edgeGroups e₀ ∪ edgeGroups e₂' := by
      intro x hx
      by_cases hxg : x = g₀
      · exact Finset.mem_union_left _ (hxg ▸ (hegr0 ▸ Finset.mem_insert_of_mem
          (Finset.mem_singleton_self g₀)))
      · exact Finset.mem_union_right _ (hegr2' ▸ Finset.mem_erase.mpr ⟨hxg, hx⟩)
    have hcov12 : ({1, 2, 3} : Finset (Fin 4)) ⊆ edgeGroups e₁' ∪ edgeGroups e₂' := by
      intro x hx
      by_cases hxg : x = g₀
      · exact Finset.mem_union_left _ (hxg ▸ hg1')
      · exact Finset.mem_union_right _ (hegr2' ▸ Finset.mem_erase.mpr ⟨hxg, hx⟩)
    have hphi01 : phiAlt e₀ e₁' = 0 := by simp [phiAlt, hmiss01]
    have hphi02 : phiAlt e₀ e₂' = 2 * edgeSign e₀ * edgeSign e₂' := by
      simp [phiAlt, hd02', hc0, hc2', hcov02, h0]
    have hphi12 : phiAlt e₁' e₂' = vSign v₁ * edgeSign e₁' * edgeSign e₂' := by
      simp only [phiAlt, hd12', hc1', hc2', hcov12, h01', h02', ↓reduceIte, and_self]
      rw [overlap_sum_unique v₁ u'₀ hv₁_ne (heq1'.trans (Finset.pair_comm u'₀ v₁))
        hv₁_in2 (hu'₀g ▸ hg2')]
    rw [cobdry, hphi01, hphi02, hphi12, add_zero, edgeSign_pair hu₀_ne.symm heq0,
      edgeSign_pair hv₁_ne.symm heq1', show vSign 0 = 1 by decide, hsg_u]
    calc vSign v₁ * (-(vSign u₀) * vSign v₁) * edgeSign e₂' - 2 * (1 * vSign u₀) * edgeSign e₂'
        = (-(vSign u₀) * (vSign v₁ * vSign v₁) - 2 * vSign u₀) * edgeSign e₂' := by ring
      _ = (-(vSign u₀) * 1 - 2 * vSign u₀) * edgeSign e₂' := by rw [vSign_sq v₁]
      _ = (-(3 : ZMod 3) * vSign u₀) * edgeSign e₂' := by ring
      _ = 0 := by rw [show (-(3 : ZMod 3)) = 0 by decide, zero_mul, zero_mul]
  by_cases hg1 : g₀ ∈ edgeGroups e₁
  · exact aux_one e₁ e₂ hd01 hd02 hd12 hc1 hc2 h0_not1 h0_not2 hg1 fun hg2 ↦
      hnot_both ⟨hg1, hg2⟩
  · by_cases hg2 : g₀ ∈ edgeGroups e₂
    · rw [← neg_eq_zero, ← cobdry_swap12]
      exact aux_one e₂ e₁ hd02 hd01 hd12.symm hc2 hc1 h0_not2 h0_not1 hg2 hg1
    · have hegr1 : edgeGroups e₁ = ({1, 2, 3} : Finset (Fin 4)).erase g₀ := by
        refine Finset.eq_of_subset_of_card_le (fun x hx ↦
          Finset.mem_erase.mpr ⟨fun h ↦ hg1 (h ▸ hx), hsub1 hx⟩) ?_
        rw [Finset.card_erase_of_mem hg₀_pos, hc1]; decide
      have hegr2 : edgeGroups e₂ = ({1, 2, 3} : Finset (Fin 4)).erase g₀ := by
        refine Finset.eq_of_subset_of_card_le (fun x hx ↦
          Finset.mem_erase.mpr ⟨fun h ↦ hg2 (h ▸ hx), hsub2 hx⟩) ?_
        rw [Finset.card_erase_of_mem hg₀_pos, hc2]; decide
      have hphi12 : phiAlt e₁ e₂ = 0 := by
        by_contra hne
        simp only [phiAlt, ite_eq_right_iff, not_forall] at hne
        obtain ⟨⟨_, _, _, hsub⟩, _⟩ := hne
        rcases Finset.mem_union.mp (hsub hg₀_pos) with h | h
        · exact hg1 h
        · exact hg2 h
      have hcov01 : ({1, 2, 3} : Finset (Fin 4)) ⊆ edgeGroups e₀ ∪ edgeGroups e₁ := by
        intro x hx; by_cases hxg : x = g₀
        · exact Finset.mem_union_left _ (hxg ▸ (hegr0 ▸ Finset.mem_insert_of_mem
            (Finset.mem_singleton_self g₀)))
        · exact Finset.mem_union_right _ (hegr1 ▸ Finset.mem_erase.mpr ⟨hxg, hx⟩)
      have hcov02 : ({1, 2, 3} : Finset (Fin 4)) ⊆ edgeGroups e₀ ∪ edgeGroups e₂ := by
        intro x hx; by_cases hxg : x = g₀
        · exact Finset.mem_union_left _ (hxg ▸ (hegr0 ▸ Finset.mem_insert_of_mem
            (Finset.mem_singleton_self g₀)))
        · exact Finset.mem_union_right _ (hegr2 ▸ Finset.mem_erase.mpr ⟨hxg, hx⟩)
      have hphi01 : phiAlt e₀ e₁ = 2 * edgeSign e₀ * edgeSign e₁ := by
        simp [phiAlt, hd01, hc0, hc1, hcov01, h0]
      have hphi02 : phiAlt e₀ e₂ = 2 * edgeSign e₀ * edgeSign e₂ := by
        simp [phiAlt, hd02, hc0, hc2, hcov02, h0]
      obtain ⟨v₁, w₁, hvw1, heq1⟩ := exists_pair_toFinset e₁
      have hv₁_grp : vGroup v₁ ∈ edgeGroups e₂ :=
        hegr2 ▸ (hegr1 ▸ Finset.mem_image_of_mem vGroup (heq1 ▸ Finset.mem_insert_self v₁ {w₁}))
      have hw₁_grp : vGroup w₁ ∈ edgeGroups e₂ :=
        hegr2 ▸ (hegr1 ▸ Finset.mem_image_of_mem vGroup
          (heq1 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w₁)))
      obtain ⟨v₂, hv₂_mem, hv₂g⟩ := Finset.mem_image.mp hv₁_grp
      obtain ⟨w₂, hw₂_mem, hw₂g⟩ := Finset.mem_image.mp hw₁_grp
      have hvw_grp : vGroup v₁ ≠ vGroup w₁ := fun h ↦ by
        have h1 : (edgeGroups e₁).card = 1 := by
          rw [edgeGroups, heq1, Finset.image_insert, Finset.image_singleton, h,
            Finset.pair_eq_singleton, Finset.card_singleton]
        omega
      have hvw2 : v₂ ≠ w₂ := fun h ↦ hvw_grp (hv₂g.symm.trans ((congrArg vGroup h).trans hw₂g))
      have heq2 : e₂.1.toFinset = {v₂, w₂} := by
        obtain ⟨a, b, hab, heq2'⟩ := exists_pair_toFinset e₂
        rw [heq2', Finset.mem_insert, Finset.mem_singleton] at hv₂_mem hw₂_mem
        rw [heq2']
        rcases hv₂_mem with rfl | hv' <;> rcases hw₂_mem with rfl | hw'
        · exact (hvw2 rfl).elim
        · rw [hw']
        · rw [hv', Finset.pair_comm]
        · exact (hvw2 (hv'.trans hw'.symm)).elim
      have hv12 : v₁ ≠ v₂ := fun h ↦ Finset.disjoint_left.mp hd12
        (heq1 ▸ Finset.mem_insert_self v₁ {w₁}) (h ▸ hv₂_mem)
      have hw12 : w₁ ≠ w₂ := fun h ↦ Finset.disjoint_left.mp hd12
        (heq1 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w₁)) (h ▸ hw₂_mem)
      have hsg1 := eq_neg_of_add_eq_zero_right (vSign_add_eq_zero hv12 hv₂g.symm)
      have hsg2 := eq_neg_of_add_eq_zero_right (vSign_add_eq_zero hw12 hw₂g.symm)
      have hsign_eq : edgeSign e₂ = edgeSign e₁ := by
        rw [edgeSign_pair hvw1 heq1, edgeSign_pair hvw2 heq2, hsg1, hsg2]; ring
      rw [cobdry, hphi12, hphi02, hphi01, hsign_eq]; ring

private lemma no_three_disjoint_same_group {e₀ e₁ e₂ : K7.edgeSet}
    (hd01 : Disjoint e₀.1.toFinset e₁.1.toFinset) (hd02 : Disjoint e₀.1.toFinset e₂.1.toFinset)
    (hd12 : Disjoint e₁.1.toFinset e₂.1.toFinset) {g : Fin 4} :
    ¬ (g ∈ edgeGroups e₀ ∧ g ∈ edgeGroups e₁ ∧ g ∈ edgeGroups e₂) := by
  rintro ⟨h0, h1, h2⟩
  obtain ⟨u₀, hu₀, rfl⟩ := Finset.mem_image.mp h0
  obtain ⟨u₁, hu₁, hg1⟩ := Finset.mem_image.mp h1
  obtain ⟨u₂, hu₂, hg2⟩ := Finset.mem_image.mp h2
  have h01 : u₀ ≠ u₁ := fun h ↦ Finset.disjoint_left.mp hd01 hu₀ (h ▸ hu₁)
  have h02 : u₀ ≠ u₂ := fun h ↦ Finset.disjoint_left.mp hd02 hu₀ (h ▸ hu₂)
  have h12 : u₁ ≠ u₂ := fun h ↦ Finset.disjoint_left.mp hd12 hu₁ (h ▸ hu₂)
  exact (vGroup_ne_of_triple h01 h02 h12 hg1.symm).1 hg2

private lemma cobdry_zero_of_zero_notMem {e₀ e₁ e₂ : K7.edgeSet}
    (hd01 : Disjoint e₀.1.toFinset e₁.1.toFinset) (hd02 : Disjoint e₀.1.toFinset e₂.1.toFinset)
    (hd12 : Disjoint e₁.1.toFinset e₂.1.toFinset)
    (hc0 : (edgeGroups e₀).card = 2) (hc1 : (edgeGroups e₁).card = 2)
    (hc2 : (edgeGroups e₂).card = 2)
    (h00 : (0 : Fin 7) ∉ e₀.1.toFinset) (h01 : (0 : Fin 7) ∉ e₁.1.toFinset)
    (h02 : (0 : Fin 7) ∉ e₂.1.toFinset) : cobdry e₀ e₁ e₂ = 0 := by
  have hs0 := edgeGroups_subset_pos h00
  have hs1 := edgeGroups_subset_pos h01
  have hs2 := edgeGroups_subset_pos h02
  have hdisj_grp : ∀ {a b c : K7.edgeSet},
      Disjoint a.1.toFinset b.1.toFinset → Disjoint a.1.toFinset c.1.toFinset →
      Disjoint b.1.toFinset c.1.toFinset →
      (edgeGroups a).card = 2 → (edgeGroups b).card = 2 → (edgeGroups c).card = 2 →
      (0 : Fin 7) ∉ a.1.toFinset → (0 : Fin 7) ∉ b.1.toFinset → (0 : Fin 7) ∉ c.1.toFinset →
      edgeGroups a ≠ edgeGroups b := by
    intro a b c hab hac hbc hca hcb hcc h0a h0b h0c heq
    have hc_sub : edgeGroups c ⊆ ({1, 2, 3} : Finset (Fin 4)) \ edgeGroups a := by
      intro g hg
      refine Finset.mem_sdiff.mpr ⟨edgeGroups_subset_pos h0c hg, fun hga ↦ ?_⟩
      exact no_three_disjoint_same_group hab hac hbc ⟨hga, heq ▸ hga, hg⟩
    have hcard_diff : (({1, 2, 3} : Finset (Fin 4)) \ edgeGroups a).card = 1 := by
      rw [Finset.card_sdiff_of_subset (edgeGroups_subset_pos h0a),
        show ({1, 2, 3} : Finset (Fin 4)).card = 3 by decide, hca]
    have hle := Finset.card_le_card hc_sub
    omega
  have hne01 := hdisj_grp hd01 hd02 hd12 hc0 hc1 hc2 h00 h01 h02
  have hne02 := hdisj_grp hd02 hd01 hd12.symm hc0 hc2 hc1 h00 h02 h01
  have hne12 := hdisj_grp hd12 hd01.symm hd02.symm hc1 hc2 hc0 h01 h02 h00
  obtain ⟨hi01, hcov01⟩ := (two_subsets_inter_one hs0 hs1 hc0 hc1).mpr hne01
  obtain ⟨hi02, hcov02⟩ := (two_subsets_inter_one hs0 hs2 hc0 hc2).mpr hne02
  obtain ⟨hi12, hcov12⟩ := (two_subsets_inter_one hs1 hs2 hc1 hc2).mpr hne12
  obtain ⟨g01, hg01⟩ := Finset.card_eq_one.mp hi01
  obtain ⟨g02, hg02⟩ := Finset.card_eq_one.mp hi02
  obtain ⟨g12, hg12⟩ := Finset.card_eq_one.mp hi12
  have m01 : g01 ∈ edgeGroups e₀ ∩ edgeGroups e₁ := hg01 ▸ Finset.mem_singleton_self g01
  have m02 : g02 ∈ edgeGroups e₀ ∩ edgeGroups e₂ := hg02 ▸ Finset.mem_singleton_self g02
  have m12 : g12 ∈ edgeGroups e₁ ∩ edgeGroups e₂ := hg12 ▸ Finset.mem_singleton_self g12
  have hg_ne0 : g01 ≠ g02 := fun h ↦
    no_three_disjoint_same_group hd01 hd02 hd12
      ⟨(Finset.mem_inter.mp m01).1, (Finset.mem_inter.mp m01).2, h ▸ (Finset.mem_inter.mp m02).2⟩
  have hg_ne1 : g01 ≠ g12 := fun h ↦
    no_three_disjoint_same_group hd01 hd02 hd12
      ⟨(Finset.mem_inter.mp m01).1, (Finset.mem_inter.mp m01).2, h ▸ (Finset.mem_inter.mp m12).2⟩
  have hg_ne2 : g02 ≠ g12 := fun h ↦
    no_three_disjoint_same_group hd01 hd02 hd12
      ⟨(Finset.mem_inter.mp m02).1, h ▸ (Finset.mem_inter.mp m12).1, (Finset.mem_inter.mp m02).2⟩
  obtain ⟨y₀, hy₀_mem, hy₀g⟩ := Finset.mem_image.mp (Finset.mem_inter.mp m01).1
  obtain ⟨u₁, hu₁_mem, hu₁g⟩ := Finset.mem_image.mp (Finset.mem_inter.mp m01).2
  obtain ⟨x₀, hx₀_mem, hx₀g⟩ := Finset.mem_image.mp (Finset.mem_inter.mp m02).1
  obtain ⟨x₂, hx₂_mem, hx₂g⟩ := Finset.mem_image.mp (Finset.mem_inter.mp m02).2
  obtain ⟨z₁, hz₁_mem, hz₁g⟩ := Finset.mem_image.mp (Finset.mem_inter.mp m12).1
  obtain ⟨z₂, hz₂_mem, hz₂g⟩ := Finset.mem_image.mp (Finset.mem_inter.mp m12).2
  have hxy0 : x₀ ≠ y₀ := fun h ↦ hg_ne0 (hy₀g.symm.trans ((congrArg vGroup h.symm).trans hx₀g))
  have huz1 : u₁ ≠ z₁ := fun h ↦ hg_ne1 (hu₁g.symm.trans ((congrArg vGroup h).trans hz₁g))
  have hxz2 : x₂ ≠ z₂ := fun h ↦ hg_ne2 (hx₂g.symm.trans ((congrArg vGroup h).trans hz₂g))
  have pair_of : ∀ {e : K7.edgeSet} {a b : Fin 7}, a ∈ e.1.toFinset → b ∈ e.1.toFinset →
      a ≠ b → e.1.toFinset = {a, b} := fun {e a b} ha hb hab ↦ by
    obtain ⟨p, q, hpq, heqp⟩ := exists_pair_toFinset e
    rw [heqp, Finset.mem_insert, Finset.mem_singleton] at ha hb
    rw [heqp]
    rcases ha with rfl | ha' <;> rcases hb with rfl | hb'
    · exact (hab rfl).elim
    · rw [hb']
    · rw [ha', Finset.pair_comm]
    · exact (hab (ha'.trans hb'.symm)).elim
  have heq0 : e₀.1.toFinset = {x₀, y₀} := pair_of hx₀_mem hy₀_mem hxy0
  have heq1 : e₁.1.toFinset = {u₁, z₁} := pair_of hu₁_mem hz₁_mem huz1
  have heq2 : e₂.1.toFinset = {x₂, z₂} := pair_of hx₂_mem hz₂_mem hxz2
  have hy₀_not2 : vGroup y₀ ∉ edgeGroups e₂ := fun h ↦
    no_three_disjoint_same_group hd01 hd02 hd12
      ⟨(Finset.mem_inter.mp m01).1, (Finset.mem_inter.mp m01).2, hy₀g ▸ h⟩
  have hx₀_not1 : vGroup x₀ ∉ edgeGroups e₁ := fun h ↦
    no_three_disjoint_same_group hd01 hd02 hd12
      ⟨(Finset.mem_inter.mp m02).1, hx₀g ▸ h, (Finset.mem_inter.mp m02).2⟩
  have hphi12 : phiAlt e₁ e₂ = vSign z₁ * edgeSign e₁ * edgeSign e₂ := by
    simp only [phiAlt, hd12, hc1, hc2, hcov12, h01, h02, ↓reduceIte, and_self]
    rw [overlap_sum_unique z₁ u₁ huz1.symm (heq1.trans (Finset.pair_comm u₁ z₁))
      (hz₁g ▸ (Finset.mem_inter.mp m12).2) fun h ↦
        no_three_disjoint_same_group hd01 hd02 hd12
          ⟨(Finset.mem_inter.mp m01).1, (Finset.mem_inter.mp m01).2, hu₁g ▸ h⟩]
  have hphi02 : phiAlt e₀ e₂ = vSign x₀ * edgeSign e₀ * edgeSign e₂ := by
    simp only [phiAlt, hd02, hc0, hc2, hcov02, h00, h02, ↓reduceIte, and_self]
    rw [overlap_sum_unique x₀ y₀ hxy0 heq0 (hx₀g ▸ (Finset.mem_inter.mp m02).2) hy₀_not2]
  have hphi01 : phiAlt e₀ e₁ = vSign y₀ * edgeSign e₀ * edgeSign e₁ := by
    simp only [phiAlt, hd01, hc0, hc1, hcov01, h00, h01, ↓reduceIte, and_self]
    rw [overlap_sum_unique y₀ x₀ hxy0.symm (heq0.trans (Finset.pair_comm x₀ y₀))
      (hy₀g ▸ (Finset.mem_inter.mp m01).2) hx₀_not1]
  have hu₁_ne : u₁ ≠ y₀ := fun h ↦ Finset.disjoint_left.mp hd01 hy₀_mem (h ▸ hu₁_mem)
  have hx₂_ne : x₂ ≠ x₀ := fun h ↦ Finset.disjoint_left.mp hd02 hx₀_mem (h ▸ hx₂_mem)
  have hz₂_ne : z₂ ≠ z₁ := fun h ↦ Finset.disjoint_left.mp hd12 hz₁_mem (h ▸ hz₂_mem)
  have hsu₁ := eq_neg_of_add_eq_zero_left (vSign_add_eq_zero hu₁_ne (hu₁g.trans hy₀g.symm))
  have hsx₂ := eq_neg_of_add_eq_zero_left (vSign_add_eq_zero hx₂_ne (hx₂g.trans hx₀g.symm))
  have hsz₂ := eq_neg_of_add_eq_zero_left (vSign_add_eq_zero hz₂_ne (hz₂g.trans hz₁g.symm))
  rw [cobdry, hphi12, hphi02, hphi01, edgeSign_pair hxy0 heq0, edgeSign_pair huz1 heq1,
    edgeSign_pair hxz2 heq2, hsu₁, hsx₂, hsz₂]
  calc vSign z₁ * (-vSign y₀ * vSign z₁) * (-vSign x₀ * -vSign z₁) -
        vSign x₀ * (vSign x₀ * vSign y₀) * (-vSign x₀ * -vSign z₁) +
        vSign y₀ * (vSign x₀ * vSign y₀) * (-vSign y₀ * vSign z₁)
      = -(vSign z₁ * vSign z₁) * (vSign x₀ * vSign y₀ * vSign z₁) -
          (vSign x₀ * vSign x₀) * (vSign x₀ * vSign y₀ * vSign z₁) -
          (vSign y₀ * vSign y₀) * (vSign x₀ * vSign y₀ * vSign z₁) := by ring
    _ = -1 * (vSign x₀ * vSign y₀ * vSign z₁) -
          1 * (vSign x₀ * vSign y₀ * vSign z₁) -
          1 * (vSign x₀ * vSign y₀ * vSign z₁) := by
        rw [vSign_sq z₁, vSign_sq x₀, vSign_sq y₀]
    _ = -(3 : ZMod 3) * (vSign x₀ * vSign y₀ * vSign z₁) := by ring
    _ = 0 := by rw [show (-(3 : ZMod 3)) = 0 by decide, zero_mul]

private lemma phiAlt_cocycle {e₀ e₁ e₂ : K7.edgeSet}
    (hM : ({e₀, e₁, e₂} : Finset K7.edgeSet) ∈ M7)
    (h01 : e₀ ≠ e₁) (h02 : e₀ ≠ e₂) (h12 : e₁ ≠ e₂) :
    phiAlt e₁ e₂ - phiAlt e₀ e₂ + phiAlt e₀ e₁ = 0 := by
  have hd := (SimpleGraph.mem_matchingComplex_iff_disjoint_toFinset.mp hM).2
  have hd01 : Disjoint e₀.1.toFinset e₁.1.toFinset :=
    hd (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) h01
  have hd02 : Disjoint e₀.1.toFinset e₂.1.toFinset :=
    hd (Finset.mem_insert_self _ _)
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))) h02
  have hd12 : Disjoint e₁.1.toFinset e₂.1.toFinset :=
    hd (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))) h12
  change cobdry e₀ e₁ e₂ = 0
  by_cases hc0 : (edgeGroups e₀).card = 2
  · by_cases hc1 : (edgeGroups e₁).card = 2
    · by_cases hc2 : (edgeGroups e₂).card = 2
      · by_cases h00 : (0 : Fin 7) ∈ e₀.1.toFinset
        · exact cobdry_zero_of_zero_mem hd01 hd02 hd12 hc0 hc1 hc2 h00
        · by_cases h01m : (0 : Fin 7) ∈ e₁.1.toFinset
          · rw [← neg_eq_zero, ← cobdry_swap01]
            exact cobdry_zero_of_zero_mem hd01.symm hd12 hd02 hc1 hc0 hc2 h01m
          · by_cases h02m : (0 : Fin 7) ∈ e₂.1.toFinset
            · rw [← cobdry_rot, ← cobdry_rot]
              exact cobdry_zero_of_zero_mem hd02.symm hd12.symm hd01 hc2 hc0 hc1 h02m
            · exact cobdry_zero_of_zero_notMem hd01 hd02 hd12 hc0 hc1 hc2 h00 h01m h02m
      · rw [← cobdry_rot, ← cobdry_rot]
        exact cobdry_zero_of_internal hd02.symm hd12.symm hc2
    · rw [← neg_eq_zero, ← cobdry_swap01]
      exact cobdry_zero_of_internal hd01.symm hd12 hc1
  · exact cobdry_zero_of_internal hd01 hd02 hc0

private lemma realizationCell1_endpoints {ι : Type*} [DecidableEq ι] (ord : LinearOrder ι)
    {K : AbstractSimplicialComplex ι} {x y : ι} (hxy : x ≠ y) (hmem : ({x, y} : Finset ι) ∈ K) :
    let c : K.RealizationCell 1 := ⟨⟨{x, y}, hmem⟩, Finset.card_pair hxy⟩
    (@RealizationCell.vertexEmbedding _ ord K 1 c 0 = x ∧
      @RealizationCell.vertexEmbedding _ ord K 1 c 1 = y) ∨
    (@RealizationCell.vertexEmbedding _ ord K 1 c 0 = y ∧
      @RealizationCell.vertexEmbedding _ ord K 1 c 1 = x) := by
  intro c
  have hne : @RealizationCell.vertexEmbedding _ ord K 1 c 0 ≠
      @RealizationCell.vertexEmbedding _ ord K 1 c 1 :=
    (@RealizationCell.vertexEmbedding _ ord K 1 c).injective.ne Fin.zero_ne_one
  have hm0 : @RealizationCell.vertexEmbedding _ ord K 1 c 0 ∈ ({x, y} : Finset ι) :=
    @RealizationCell.vertexEmbedding_mem _ ord K 1 c 0
  have hm1 : @RealizationCell.vertexEmbedding _ ord K 1 c 1 ∈ ({x, y} : Finset ι) :=
    @RealizationCell.vertexEmbedding_mem _ ord K 1 c 1
  rw [Finset.mem_insert, Finset.mem_singleton] at hm0 hm1
  rcases hm0 with h0 | h0 <;> rcases hm1 with h1 | h1
  · exact absurd (h0.trans h1.symm) hne
  · exact Or.inl ⟨h0, h1⟩
  · exact Or.inr ⟨h0, h1⟩
  · exact absurd (h0.trans h1.symm) hne

private lemma boundary_edgeChain {ι : Type*} [DecidableEq ι] (ord : LinearOrder ι)
    {K : AbstractSimplicialComplex ι} {R : Type*} [Ring R] {x y : ι}
    (hxy : x ≠ y) (hmem : ({x, y} : Finset ι) ∈ K) :
    let c : K.RealizationCell 1 := ⟨⟨{x, y}, hmem⟩, Finset.card_pair hxy⟩
    let s : R := if @RealizationCell.vertexEmbedding _ ord K 1 c 0 = x then 1 else -1
    @TauCeti.OrderedSimplicialChain.boundary _ ord K R _ 0 (Finsupp.single c s) =
      Finsupp.single (RealizationCell.vertex K y) 1 -
      Finsupp.single (RealizationCell.vertex K x) 1 := by
  intro c s
  rw [@TauCeti.OrderedSimplicialChain.boundary_single _ ord K R _ 0 c s, Fin.sum_univ_two]
  have hne01 : @RealizationCell.vertexEmbedding _ ord K 1 c 0 ≠
      @RealizationCell.vertexEmbedding _ ord K 1 c 1 :=
    (@RealizationCell.vertexEmbedding _ ord K 1 c).injective.ne Fin.zero_ne_one
  have hc_eq : ({@RealizationCell.vertexEmbedding _ ord K 1 c 0,
      @RealizationCell.vertexEmbedding _ ord K 1 c 1} : Finset ι) = c.1.1 := by
    refine Finset.eq_of_subset_of_card_le (fun z hz ↦ ?_) ?_
    · rw [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> exact @RealizationCell.vertexEmbedding_mem _ ord K 1 c _
    · rw [Finset.card_pair hne01, c.2]
  have hmem_iff : ∀ z : ι, z ∈ c.1.1 ↔
      z = @RealizationCell.vertexEmbedding _ ord K 1 c 0 ∨
      z = @RealizationCell.vertexEmbedding _ ord K 1 c 1 := fun z ↦ by
    rw [← hc_eq, Finset.mem_insert, Finset.mem_singleton]
  have hf0 : @RealizationCell.face _ ord K 0 c 0 =
      RealizationCell.vertex K (@RealizationCell.vertexEmbedding _ ord K 1 c 1) := by
    apply RealizationCell.ext
    rw [RealizationCell.vertex_val]
    have hfv := @RealizationCell.face_val _ ord K 0 c 0
    ext z
    rw [Finset.mem_singleton]
    have hzfv := Finset.ext_iff.mp hfv z
    rw [@Finset.mem_erase _ ord.toDecidableEq, hmem_iff] at hzfv
    rw [hzfv]
    constructor
    · rintro ⟨hnez, rfl | rfl⟩
      · exact (hnez rfl).elim
      · rfl
    · rintro rfl
      exact ⟨hne01.symm, Or.inr rfl⟩
  have hf1 : @RealizationCell.face _ ord K 0 c 1 =
      RealizationCell.vertex K (@RealizationCell.vertexEmbedding _ ord K 1 c 0) := by
    apply RealizationCell.ext
    rw [RealizationCell.vertex_val]
    have hfv := @RealizationCell.face_val _ ord K 0 c 1
    ext z
    rw [Finset.mem_singleton]
    have hzfv := Finset.ext_iff.mp hfv z
    rw [@Finset.mem_erase _ ord.toDecidableEq, hmem_iff] at hzfv
    rw [hzfv]
    constructor
    · rintro ⟨hnez, rfl | rfl⟩
      · rfl
      · exact (hnez rfl).elim
    · rintro rfl
      exact ⟨hne01, Or.inl rfl⟩
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul, hf0, hf1]
  dsimp only [s, c] at *
  rcases realizationCell1_endpoints ord hxy hmem with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · simp [h0, h1, sub_eq_add_neg]
  · simp [h0, h1, hxy.symm, sub_eq_add_neg, add_comm]

public section

/-- `β_0(M_7; 𝔽_3) = 1` for every linear order on the edges of `K_7`. -/
theorem bettiNumber_M7_zmod3_zero (ord : LinearOrder K7.edgeSet) :
    @AbstractSimplicialComplex.bettiNumber _ ord M7 (ZMod 3) _ 0 = 1 := by
  let _ : LinearOrder K7.edgeSet := ord
  have hle : M7.bettiNumber (ZMod 3) 0 ≤ 1 := by
    simpa [criticalCount_mOdot_zero] using mOdot_isGradientVectorField.bettiNumber_le_criticalCount
      (ZMod 3) 0
  have hpos : 1 ≤ M7.bettiNumber (ZMod 3) 0 := by
    let ε : TauCeti.OrderedSimplicialChain M7 (ZMod 3) 0 →ₗ[ZMod 3] ZMod 3 :=
      Finsupp.linearCombination (ZMod 3) fun _ ↦ 1
    let z₀ : TauCeti.OrderedSimplicialChain M7 (ZMod 3) 0 :=
      Finsupp.single (RealizationCell.vertex M7 e12_13) 1
    have hz₀_ker : z₀ ∈ LinearMap.ker (M7.orderedOutBoundary (ZMod 3) 0) := by
      rw [LinearMap.mem_ker, M7.orderedOutBoundary_zero]; rfl
    let cls : M7.SimplicialHomology (ZMod 3) 0 := Submodule.Quotient.mk ⟨z₀, hz₀_ker⟩
    have hne : cls ≠ 0 := by
      intro h0
      rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.coe_subtype,
        LinearMap.mem_range] at h0
      obtain ⟨w, hw⟩ := h0
      have haug := LinearMap.congr_fun
        (TauCeti.OrderedSimplicialChain.augmentation_comp_boundary (K := M7) (ZMod 3)) w
      change ε (TauCeti.OrderedSimplicialChain.boundary (K := M7) (ZMod 3) 0 w) = 0 at haug
      rw [hw] at haug
      simp only [ε, z₀, Finsupp.linearCombination_single, smul_eq_mul, mul_one] at haug
      exact absurd haug (by decide)
    have : Nontrivial (M7.SimplicialHomology (ZMod 3) 0) := ⟨⟨cls, 0, hne⟩⟩
    rw [M7.bettiNumber_def]
    exact Module.finrank_pos
  change M7.bettiNumber (ZMod 3) 0 = 1
  omega

/-- `β_1(M_7; 𝔽_3) = 1` for every linear order on the edges of `K_7`. -/
theorem bettiNumber_M7_zmod3_one (ord : LinearOrder K7.edgeSet) :
    @AbstractSimplicialComplex.bettiNumber _ ord M7 (ZMod 3) _ 1 = 1 := by
  let _ : LinearOrder K7.edgeSet := ord
  have hle : M7.bettiNumber (ZMod 3) 1 ≤ 1 := by
    simpa [criticalCount_mOdot_one] using mOdot_isGradientVectorField.bettiNumber_le_criticalCount
      (ZMod 3) 1
  have hpos : 1 ≤ M7.bettiNumber (ZMod 3) 1 := by
    let phiLinear : TauCeti.OrderedSimplicialChain M7 (ZMod 3) 1 →ₗ[ZMod 3] ZMod 3 :=
      Finsupp.linearCombination (ZMod 3) fun d ↦
        phiAlt (d.vertexEmbedding 0) (d.vertexEmbedding 1)
    have hcocyc : phiLinear.comp (TauCeti.OrderedSimplicialChain.boundary (K := M7) (ZMod 3) 1) =
        0 := by
      apply Finsupp.lhom_ext'
      intro c
      apply LinearMap.ext_ring
      change phiLinear (TauCeti.OrderedSimplicialChain.boundary (K := M7) (ZMod 3) 1
        (Finsupp.single c 1)) = 0
      rw [TauCeti.OrderedSimplicialChain.boundary_single, Fin.sum_univ_three]
      have hface_ep : ∀ (j : Fin 3) (i : Fin 2),
          (c.face j).vertexEmbedding i = c.vertexEmbedding (j.succAbove i) :=
        fun j i ↦ congrFun (RealizationCell.vertexEmbedding_face c j) i
      simp only [map_add, map_smul, smul_eq_mul, phiLinear, Finsupp.linearCombination_single,
        Fin.val_zero, pow_zero, one_mul, Fin.val_one, pow_one, Fin.val_two, hface_ep]
      have h01 : c.vertexEmbedding 0 ≠ c.vertexEmbedding 1 :=
        c.vertexEmbedding.injective.ne (by decide)
      have h02 : c.vertexEmbedding 0 ≠ c.vertexEmbedding 2 :=
        c.vertexEmbedding.injective.ne (by decide)
      have h12 : c.vertexEmbedding 1 ≠ c.vertexEmbedding 2 :=
        c.vertexEmbedding.injective.ne (by decide)
      have himg : ({c.vertexEmbedding 0, c.vertexEmbedding 1, c.vertexEmbedding 2} :
          Finset K7.edgeSet) ∈ M7 := by
        have himg_sub : ({c.vertexEmbedding 0, c.vertexEmbedding 1, c.vertexEmbedding 2} :
            Finset K7.edgeSet) ⊆ c.1.1 := by
          intro e he
          simp only [Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with rfl | rfl | rfl <;> exact c.vertexEmbedding_mem _
        have himg_card : ({c.vertexEmbedding 0, c.vertexEmbedding 1, c.vertexEmbedding 2} :
            Finset K7.edgeSet).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_pair h12]
          simp [h01, h02]
        have himg_eq : ({c.vertexEmbedding 0, c.vertexEmbedding 1, c.vertexEmbedding 2} :
            Finset K7.edgeSet) = c.1.1 :=
          Finset.eq_of_subset_of_card_le himg_sub (by rw [himg_card, c.2])
        exact himg_eq ▸ c.1.2
      have hcalc := phiAlt_cocycle himg h01 h02 h12
      rw [show (Fin.succAbove 0 0 : Fin 3) = 1 by decide,
        show (Fin.succAbove 0 1 : Fin 3) = 2 by decide,
        show (Fin.succAbove 1 0 : Fin 3) = 0 by decide,
        show (Fin.succAbove 1 1 : Fin 3) = 2 by decide,
        show (Fin.succAbove 2 0 : Fin 3) = 0 by decide,
        show (Fin.succAbove 2 1 : Fin 3) = 1 by decide]
      simpa [sub_eq_add_neg, neg_one_sq] using hcalc
    let a0 : K7.edgeSet := mkEdge 0 1
    let a1 : K7.edgeSet := mkEdge 2 3
    let a2 : K7.edgeSet := mkEdge 0 4
    let a3 : K7.edgeSet := mkEdge 2 5
    have h01 : a0 ≠ a1 := by decide
    have h12 : a1 ≠ a2 := by decide
    have h23 : a2 ≠ a3 := by decide
    have h30 : a3 ≠ a0 := by decide
    have hm01 : ({a0, a1} : Finset K7.edgeSet) ∈ M7 := isMatching7_eq_true_iff.mp (by decide)
    have hm12 : ({a1, a2} : Finset K7.edgeSet) ∈ M7 := isMatching7_eq_true_iff.mp (by decide)
    have hm23 : ({a2, a3} : Finset K7.edgeSet) ∈ M7 := isMatching7_eq_true_iff.mp (by decide)
    have hm30 : ({a3, a0} : Finset K7.edgeSet) ∈ M7 := isMatching7_eq_true_iff.mp (by decide)
    let ch (x y : K7.edgeSet) (hxy : x ≠ y) (hmem : {x, y} ∈ M7) :
        TauCeti.OrderedSimplicialChain M7 (ZMod 3) 1 :=
      let c : M7.RealizationCell 1 := ⟨⟨{x, y}, hmem⟩, Finset.card_pair hxy⟩
      Finsupp.single c (if @RealizationCell.vertexEmbedding _ ord M7 1 c 0 = x then 1 else -1)
    have hch_phi : ∀ x y (hxy : x ≠ y) (hmem : {x, y} ∈ M7),
        phiLinear (ch x y hxy hmem) = phiAlt x y := by
      intro x y hxy hmem
      simp only [ch, phiLinear, Finsupp.linearCombination_single, smul_eq_mul]
      rcases realizationCell1_endpoints ord hxy hmem with ⟨h0, h1⟩ | ⟨h0, h1⟩
      · simp [h0, h1]
      · simp [h0, h1, hxy.symm, phiAlt_anti x y]
    let cyc : TauCeti.OrderedSimplicialChain M7 (ZMod 3) 1 :=
      ch a0 a1 h01 hm01 + ch a1 a2 h12 hm12 + ch a2 a3 h23 hm23 + ch a3 a0 h30 hm30
    have hcyc_ker : cyc ∈ LinearMap.ker (M7.orderedOutBoundary (ZMod 3) 1) := by
      rw [LinearMap.mem_ker, M7.orderedOutBoundary_succ]
      change TauCeti.OrderedSimplicialChain.boundary (K := M7) (ZMod 3) 0
          (ch a0 a1 h01 hm01 + ch a1 a2 h12 hm12 + ch a2 a3 h23 hm23 + ch a3 a0 h30 hm30) = 0
      rw [map_add, map_add, map_add, boundary_edgeChain ord h01 hm01,
        boundary_edgeChain ord h12 hm12, boundary_edgeChain ord h23 hm23,
        boundary_edgeChain ord h30 hm30]
      abel
    let cls : M7.SimplicialHomology (ZMod 3) 1 := Submodule.Quotient.mk ⟨cyc, hcyc_ker⟩
    have hval : phiLinear cyc = 2 := by
      simp only [cyc, map_add, hch_phi]
      have p01 : phiAlt a0 a1 = 0 := by decide
      have p12 : phiAlt a1 a2 = 0 := by decide
      have p23 : phiAlt a2 a3 = 2 := by decide
      have p30 : phiAlt a3 a0 = 0 := by decide
      rw [p01, p12, p23, p30]; decide
    have hne : cls ≠ 0 := by
      intro h0
      rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.coe_subtype,
        LinearMap.mem_range] at h0
      obtain ⟨w, hw⟩ := h0
      have hc := LinearMap.congr_fun hcocyc w
      change phiLinear (TauCeti.OrderedSimplicialChain.boundary (K := M7) (ZMod 3) 1 w) = 0 at hc
      rw [hw, hval] at hc
      exact absurd hc (by decide)
    have : Nontrivial (M7.SimplicialHomology (ZMod 3) 1) := ⟨⟨cls, 0, hne⟩⟩
    rw [M7.bettiNumber_def]
    exact Module.finrank_pos
  change M7.bettiNumber (ZMod 3) 1 = 1
  omega

/-- `β_p(M_7; 𝔽_3) = 0` for all `p ≥ 3` and every linear order on the edges of `K_7`. -/
theorem bettiNumber_M7_zmod3_ge_three (ord : LinearOrder K7.edgeSet) {p : ℕ} (hp : 3 ≤ p) :
    @AbstractSimplicialComplex.bettiNumber _ ord M7 (ZMod 3) _ p = 0 :=
  @AbstractSimplicialComplex.bettiNumber_eq_zero_of_bound _ ord M7 (ZMod 3) _ 3 p
    (fun _ hσ ↦ card_le_three_of_mem_M7 hσ) hp

/-- `β_2(M_7; 𝔽_3) = 21` for every linear order on the edges of `K_7`. -/
theorem bettiNumber_M7_zmod3_two (ord : LinearOrder K7.edgeSet) :
    @AbstractSimplicialComplex.bettiNumber _ ord M7 (ZMod 3) _ 2 = 21 := by
  let _ : LinearOrder K7.edgeSet := ord
  have hep := M7.eulerChar_eq_sum_bettiNumber (ZMod 3) (d := 3)
    (fun _ hσ ↦ card_le_three_of_mem_M7 hσ)
  have h0 := bettiNumber_M7_zmod3_zero ord
  have h1 := bettiNumber_M7_zmod3_one ord
  change M7.bettiNumber (ZMod 3) 0 = 1 at h0
  change M7.bettiNumber (ZMod 3) 1 = 1 at h1
  rw [eulerChar_M7, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hep
  change (21 : ℤ) =
    (-1) ^ 0 * (M7.bettiNumber (ZMod 3) 0 : ℤ) +
    (-1) ^ 1 * (M7.bettiNumber (ZMod 3) 1 : ℤ) +
    (-1) ^ 2 * (M7.bettiNumber (ZMod 3) 2 : ℤ) at hep
  rw [h0, h1] at hep
  norm_num at hep
  change M7.bettiNumber (ZMod 3) 2 = 21
  omega

end

end HomologyM7

/-! ### 3. Optimality of $\mathcal{M}^\odot$, Section 2 Theorem, and Conjecture 5.1 disproof -/

section Optimality

private def edgeCode (e : K7.edgeSet) : ℕ :=
  Sym2.lift ⟨fun u v : Fin 7 ↦ min u.1 v.1 * 7 + max u.1 v.1,
    fun u v ↦ by simp [min_comm, max_comm]⟩ e.1

private lemma edgeCode_injective : Function.Injective edgeCode := by
  rintro ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ h
  induction e₁ using Sym2.ind with
  | _ u₁ v₁ =>
    induction e₂ using Sym2.ind with
    | _ u₂ v₂ =>
      simp only [edgeCode, Sym2.lift_mk] at h
      rcases lt_or_gt_of_ne he₁ with hu₁ | hu₁ <;>
        rcases lt_or_gt_of_ne he₂ with hu₂ | hu₂
      · have : u₁ = u₂ ∧ v₁ = v₂ := by
          have h1 : u₁.1 < v₁.1 := hu₁; have h2 : u₂.1 < v₂.1 := hu₂
          simp only [Fin.ext_iff]; omega
        exact Subtype.ext (by simp [this.1, this.2])
      · have : u₁ = v₂ ∧ v₁ = u₂ := by
          have h1 : u₁.1 < v₁.1 := hu₁; have h2 : v₂.1 < u₂.1 := hu₂
          simp only [Fin.ext_iff]; omega
        exact Subtype.ext (by simp [this.1, this.2, Sym2.eq_swap])
      · have : v₁ = u₂ ∧ u₁ = v₂ := by
          have h1 : v₁.1 < u₁.1 := hu₁; have h2 : u₂.1 < v₂.1 := hu₂
          simp only [Fin.ext_iff]; omega
        exact Subtype.ext (by simp [this.1, this.2, Sym2.eq_swap])
      · have : v₁ = v₂ ∧ u₁ = u₂ := by
          have h1 : v₁.1 < u₁.1 := hu₁; have h2 : v₂.1 < u₂.1 := hu₂
          simp only [Fin.ext_iff]; omega
        exact Subtype.ext (by simp [this.1, this.2])

public section

/-- $\mathcal{M}^\odot$ is an optimal gradient vector field on $M_7$. -/
theorem mOdot_isOptimal : mOdot.IsOptimal := by
  let ord : LinearOrder K7.edgeSet := LinearOrder.lift' edgeCode edgeCode_injective
  refine @DiscreteVectorField.IsGradientVectorField.isOptimal_of_eq_bettiNumber K7.edgeSet M7 _
    ord mOdot mOdot_isGradientVectorField (ZMod 3) _ fun p ↦ ?_
  match p with
  | 0 => rw [criticalCount_mOdot_zero, bettiNumber_M7_zmod3_zero ord]
  | 1 => rw [criticalCount_mOdot_one, bettiNumber_M7_zmod3_one ord]
  | 2 => rw [criticalCount_mOdot_two, bettiNumber_M7_zmod3_two ord]
  | n + 3 => rw [criticalCount_mOdot_ge_three (by omega),
      bettiNumber_M7_zmod3_ge_three ord (by omega)]

/-- Theoretical lower bounds for every gradient vector field on $M_7$. -/
theorem morse_lower_bound_M7 {W : DiscreteVectorField M7} (hW : W.IsGradientVectorField) :
    1 ≤ W.criticalCount 0 ∧ 1 ≤ W.criticalCount 1 ∧ 21 ≤ W.criticalCount 2 := by
  have hopt := (DiscreteVectorField.isOptimal_def mOdot).mp mOdot_isOptimal |>.2 W hW
  refine ⟨?_, ?_, ?_⟩
  · simpa [criticalCount_mOdot_zero] using hopt 0
  · simpa [criticalCount_mOdot_one] using hopt 1
  · simpa [criticalCount_mOdot_two] using hopt 2

/-- **Main Theorem (Section 2 of `arXiv:2505.01477v1`)**: There is an optimal gradient vector
field on $M_7$ having `21` critical `2`-simplices, `1` critical `1`-simplex, `1` critical
`0`-simplex, and `0` critical simplices in all higher dimensions. -/
theorem exists_optimal_gradientVectorField_M7 :
    ∃ V : DiscreteVectorField M7,
      V.IsGradientVectorField ∧
      V.criticalCount 2 = 21 ∧
      V.criticalCount 1 = 1 ∧
      V.criticalCount 0 = 1 ∧
      (∀ p, 3 ≤ p → V.criticalCount p = 0) ∧
      V.IsOptimal :=
  ⟨mOdot, mOdot_isGradientVectorField, criticalCount_mOdot_two, criticalCount_mOdot_one,
    criticalCount_mOdot_zero, fun _ hp ↦ criticalCount_mOdot_ge_three hp, mOdot_isOptimal⟩

/-- **Disproof of Conjecture 5.1 of `[mms]`**: the two-pair cancelled field $\mathcal{M}^{**}$ is
not an optimal gradient vector field on $M_7$ (`c_1(\mathcal{M}^{**}) = 2 > 1 =
c_1(\mathcal{M}^\odot)`). -/
theorem not_mDoubleStar_isOptimal : ¬ mDoubleStar.IsOptimal := by
  intro hopt
  have hle := (DiscreteVectorField.isOptimal_def mDoubleStar).mp hopt |>.2 mOdot
    mOdot_isGradientVectorField 1
  rw [criticalCount_mDoubleStar_one, criticalCount_mOdot_one] at hle
  omega

end

end Optimality

end Papers.arxiv_2505_01477
