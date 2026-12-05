module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hyukpyo Hong, Diego Rojas La Luz, Gheorghe
   Craciun, "Asymptotic Robustness in Biochemical Systems", arXiv:2505.21900,
   https://arxiv.org/abs/2505.21900. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2505_21900.MainTheorems

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

/-!
# Archetypal ACR and Asymptotic ACR Reaction Networks

This module formalizes the unmodified and modified archetypal two-species chemical reaction
networks from Sections 3, 4.1, and Appendix A.2 of Hong, Rojas La Luz, and Craciun,
*Asymptotic Robustness in Biochemical Systems* (`arXiv:2505.21900`), under standard Lean axioms.

## Main declarations

- `archetypalCRN`, `archetypalRates`, `archetypalSys`: the unmodified autocatalytic activation and
  deactivation network $X + Y \xrightarrow{\alpha} 2Y$, $Y \xrightarrow{\beta} X$.
- `α_total`, `archetypal_isPositiveConservationLaw`, `conservationSupport_α_total`: total enzyme
  conservation law $T = X + Y$ with support $\{0, 1\}$.
- `archetypal_nonneg_steadyState_iff`, `archetypal_piecewise_steadyState_iff`,
  `archetypal_positiveEquilibrium_iff`: steady-state classification on nonnegative and positive
  orthants, showing that positive equilibria exist iff $T > \beta / \alpha$ and satisfy
  $(X^{\mathrm{SS}}, Y^{\mathrm{SS}}) = (\beta / \alpha, T - \beta / \alpha)$.
- `archetypal_hasWellDefinedDoseResponse`, `archetypal_admitsACR`, `archetypal_admitsUniformAACR`:
  well-definedness of dose-response curves for both inputs $X$ and $Y$, exact ACR of species $X$
  with value $\beta / \alpha$, and uniform asymptotic ACR of species $X$.
- `modifiedArchetypalCRN`, `modifiedArchetypalRates`, `modifiedArchetypalSys`: the modified
  network obtained by adding the basal activation reaction $X \xrightarrow{\gamma} Y$.
- `modifiedArchetypalDelta`, `modifiedArchetypalX`, `modifiedArchetypalY`,
  `modifiedArchetypal_positiveEquilibrium_iff`: explicit radical steady-state formulas and
  existence/uniqueness of positive equilibria for all $T > 0$ with $0 < X^{\mathrm{SS}} < \beta /
  \alpha$.
- `modifiedArchetypal_hasWellDefinedDoseResponse`, `modifiedArchetypal_tendsto_div`,
  `modifiedArchetypal_admitsUniformAACR`, `modifiedArchetypal_not_admitsACR`: well-definedness of
  dose-response curves for both inputs, asymptotic convergence $X^{\mathrm{SS}}(T) \to \beta /
  \alpha$ as $T \to \infty$, uniform asymptotic ACR of $X$, and loss of exact ACR.
- `archetypalStableVec`, `archetypalUnstableVec`, `modifiedArchetypalUnstableX`,
  `modifiedArchetypalUnstableY`, `modifiedArchetypalStableVec`, `modifiedArchetypalUnstableVec`,
  `archetypal_steadyState_decomposition`, `modifiedArchetypal_steadyState_decomposition`,
  `modifiedArchetypalStableVec_tendstoUniformly`, `modifiedArchetypalUnstableVec_tendstoUniformly`,
  `archetypal_intended_domain_witness`: full $\mathbb{R}^2$ stable/unstable branch decompositions,
  uniform convergence as $\gamma \to 0^+$, and a concrete positive parameter and concentration
  witness.

## Source correspondence

From `main_arXiv_251031.tex`:
- Section 3: `archetypalCRN`,
  `archetypalRates`, `archetypalSys`, and `α_total`.
- Section 4.1:
  `archetypal_nonneg_steadyState_iff`, `archetypal_piecewise_steadyState_iff`,
  `archetypal_positiveEquilibrium_iff`, `archetypal_admitsACR`, `modifiedArchetypalCRN`,
  `modifiedArchetypalRates`, and `modifiedArchetypalSys`.
- Appendix A.2 (`\label{subsec:model-derivation}`, Remark A.1):
  `modifiedArchetypalDelta`, `modifiedArchetypalX`, `modifiedArchetypalY`,
  `modifiedArchetypal_positiveEquilibrium_iff`, `modifiedArchetypal_tendsto_div`,
  `modifiedArchetypal_admitsUniformAACR`, `modifiedArchetypal_not_admitsACR`,
  `archetypal_steadyState_decomposition`, `modifiedArchetypal_steadyState_decomposition`,
  `modifiedArchetypalStableVec_tendstoUniformly`, and
  `modifiedArchetypalUnstableVec_tendstoUniformly`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2505_21900

attribute [local simp] ChemicalReactionNetwork.mem_complexes_source
/-! ### 1. Unmodified archetypal ACR network -/

/-- The unmodified archetypal two-species chemical reaction network
`X + Y → 2Y`, `Y → X` (with species `0 = X` and `1 = Y`). -/
def archetypalCRN : ChemicalReactionNetwork 2 where
  complexes := {![1, 1], ![0, 2], ![0, 1], ![1, 0]}
  reactions := {(![1, 1], ![0, 2]), (![0, 1], ![1, 0])}
  mem_complexes_source := by decide
  mem_complexes_target := by decide
  loopless := by decide

theorem archetypalCRN_reactions :
    archetypalCRN.reactions = {(![1, 1], ![0, 2]), (![0, 1], ![1, 0])} := rfl

/-- Mass-action rate assignment for `archetypalCRN` with rate `α` for `X + Y → 2Y` and `β` for
`Y → X`. -/
def archetypalRates (α β : ℝ) (e : (Fin 2 → ℕ) × (Fin 2 → ℕ)) : ℝ :=
  if e = (![1, 1], ![0, 2]) then α
  else if e = (![0, 1], ![1, 0]) then β
  else 0

theorem archetypalRates_def (α β : ℝ) (e : (Fin 2 → ℕ) × (Fin 2 → ℕ)) :
    archetypalRates α β e =
      if e = (![1, 1], ![0, 2]) then α
      else if e = (![0, 1], ![1, 0]) then β
      else 0 := rfl

@[simp]
theorem archetypalRates_react (α β : ℝ) :
    archetypalRates α β (![1, 1], ![0, 2]) = α := by
  rw [archetypalRates_def]
  exact ite_eq_left_iff.mpr fun h ↦ absurd rfl h

@[simp]
theorem archetypalRates_inact (α β : ℝ) :
    archetypalRates α β (![0, 1], ![1, 0]) = β := by
  have hne : ((![0, 1], ![1, 0]) : (Fin 2 → ℕ) × (Fin 2 → ℕ)) ≠ (![1, 1], ![0, 2]) := by decide
  rw [archetypalRates_def, ite_eq_right_iff.mpr fun h ↦ absurd h hne]
  exact ite_eq_left_iff.mpr fun h ↦ absurd rfl h

theorem archetypalRates_other (α β : ℝ) {e : (Fin 2 → ℕ) × (Fin 2 → ℕ)}
    (h1 : e ≠ (![1, 1], ![0, 2])) (h2 : e ≠ (![0, 1], ![1, 0])) :
    archetypalRates α β e = 0 := by
  rw [archetypalRates_def]
  split_ifs <;> first | rfl | contradiction

/-- The rational reaction system associated with `archetypalCRN` and rate constants `(α, β)`. -/
noncomputable def archetypalSys (α β : ℝ) : RationalReactionSystem 2 :=
  archetypalCRN.toRationalReactionSystem (archetypalRates α β)

theorem archetypalSys_def (α β : ℝ) :
    archetypalSys α β = archetypalCRN.toRationalReactionSystem (archetypalRates α β) := rfl

/-- Total enzyme conservation-law vector `(1, 1)` corresponding to `X + Y`. -/
noncomputable def α_total : EuclideanSpace ℝ (Fin 2) :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1, 1]

private lemma α_total_def :
    α_total = (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1, 1] := rfl

@[simp]
theorem α_total_apply (k : Fin 2) :
    α_total k = (![1, 1] : Fin 2 → ℝ) k := rfl

@[simp]
theorem α_total_zero : α_total 0 = 1 := rfl

@[simp]
theorem α_total_one : α_total 1 = 1 := rfl

/-- Inner product with `α_total` equals the total concentration `x 0 + x 1`. -/
theorem inner_α_total (x : EuclideanSpace ℝ (Fin 2)) : ⟪α_total, x⟫_ℝ = x 0 + x 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial, α_total_zero, α_total_one]
  ring

/-- The support of the total conservation law `α_total` is `{0, 1}`. -/
@[simp]
theorem conservationSupport_α_total : conservationSupport α_total = {0, 1} := by
  ext k
  fin_cases k <;> simp [mem_conservationSupport_iff]

/-- `α_total = (1, 1)` is a positive conservation law of `archetypalSys α β` for all `α, β`. -/
theorem archetypal_isPositiveConservationLaw (α β : ℝ) :
    (archetypalSys α β).IsPositiveConservationLaw α_total := by
  rw [RationalReactionSystem.isPositiveConservationLaw_iff]
  refine ⟨?_, fun k ↦ by fin_cases k <;> simp, fun hzero ↦ ?_⟩
  · rw [archetypalSys_def,
      ChemicalReactionNetwork.isConservationLaw_toRationalReactionSystem_iff]
    intro e he
    rw [archetypalCRN_reactions, Finset.mem_insert, Finset.mem_singleton] at he
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    rcases he with rfl | rfl <;>
      simp [RCLike.inner_apply, conj_trivial, reactionVector_apply]
    norm_num
  · have h0 : α_total 0 = 0 := by rw [hzero]; simp
    norm_num at h0

/-- Stoichiometric compatibility classes of `archetypalSys α β` are level sets of `x 0 + x 1`. -/
theorem archetypal_mem_stoichiometricCompatibilityClass_iff (α β : ℝ)
    (x₀ x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ (archetypalSys α β).stoichiometricCompatibilityClass x₀ ↔
      x 0 + x 1 = x₀ 0 + x₀ 1 := by
  constructor
  · intro hx
    have hcons := inner_eq_of_mem_stoichiometricCompatibilityClass
      (archetypal_isPositiveConservationLaw α β).1 hx
    rwa [inner_α_total, inner_α_total] at hcons
  · intro hsum
    rw [archetypalSys_def,
      ChemicalReactionNetwork.toRationalReactionSystem_stoichiometricCompatibilityClass,
      ChemicalReactionNetwork.mem_stoichiometricCompatibilityClass_iff]
    have he1 : ((![1, 1], ![0, 2]) : (Fin 2 → ℕ) × (Fin 2 → ℕ)) ∈ archetypalCRN.reactions := by
      rw [archetypalCRN_reactions]; decide
    have hvec : x - x₀ = (x₀ 0 - x 0) • reactionVector (![1, 1], ![0, 2]) := by
      refine PiLp.ext fun k ↦ ?_
      fin_cases k <;> simp [reactionVector_apply]
      linarith
    have hmem := archetypalCRN.stoichiometricSubspace.smul_mem (x₀ 0 - x 0)
      (archetypalCRN.reactionVector_mem_stoichiometricSubspace he1)
    rwa [← hvec] at hmem

private lemma archetypalCRN_massActionRHS_apply (α β : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (k : Fin 2) :
    archetypalCRN.massActionRHS (archetypalRates α β) x k =
      α * (x 0 * x 1) * ((![0, 2] k : ℝ) - (![1, 1] k : ℝ)) +
        β * x 1 * ((![1, 0] k : ℝ) - (![0, 1] k : ℝ)) := by
  rw [ChemicalReactionNetwork.massActionRHS_apply, archetypalCRN_reactions]
  have hne : ((![1, 1], ![0, 2]) : (Fin 2 → ℕ) × (Fin 2 → ℕ)) ∉
      ({(![0, 1], ![1, 0])} : Finset ((Fin 2 → ℕ) × (Fin 2 → ℕ))) := by decide
  rw [Finset.sum_insert hne, Finset.sum_singleton, archetypalRates_react, archetypalRates_inact]
  simp only [monomialRate_def, Fin.prod_univ_two]
  fin_cases k <;> simp

theorem archetypalCRN_massActionRHS_zero (α β : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    archetypalCRN.massActionRHS (archetypalRates α β) x 0 =
      -α * x 0 * x 1 + β * x 1 := by
  rw [archetypalCRN_massActionRHS_apply]
  simp
  ring

theorem archetypalCRN_massActionRHS_one (α β : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    archetypalCRN.massActionRHS (archetypalRates α β) x 1 =
      α * x 0 * x 1 - β * x 1 := by
  rw [archetypalCRN_massActionRHS_apply]
  simp
  ring

private lemma archetypalCRN_massActionRHS_eq_zero_iff (α β : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    archetypalCRN.massActionRHS (archetypalRates α β) x = 0 ↔
      (β - α * x 0) * x 1 = 0 := by
  constructor
  · intro h
    have h0 : archetypalCRN.massActionRHS (archetypalRates α β) x 0 = 0 := by rw [h]; simp
    rw [archetypalCRN_massActionRHS_zero] at h0
    linarith
  · intro h
    refine PiLp.ext fun k ↦ ?_
    fin_cases k
    · change archetypalCRN.massActionRHS (archetypalRates α β) x 0 = 0
      rw [archetypalCRN_massActionRHS_zero]
      linarith
    · change archetypalCRN.massActionRHS (archetypalRates α β) x 1 = 0
      rw [archetypalCRN_massActionRHS_one]
      linarith

/-- The boundary state `(T, 0)` is a steady state of `archetypalCRN` for every `T : ℝ`. -/
theorem archetypal_boundary_steadyState (α β T : ℝ) :
    archetypalCRN.massActionRHS (archetypalRates α β)
      ((WithLp.equiv 2 (Fin 2 → ℝ)).symm ![T, 0]) = 0 := by
  rw [archetypalCRN_massActionRHS_eq_zero_iff]
  simp

/-- Exact steady-state classification for `archetypalCRN` on the conservation line `x 0 + x 1 = T`
with `0 ≤ x 1`: every steady state lies either on the vertical ACR branch `(β / α, T - β / α)`
(when `T ≥ β / α`) or on the boundary branch `(T, 0)`. -/
theorem archetypal_nonneg_steadyState_iff {α β T : ℝ} (hα : 0 < α)
    {x : EuclideanSpace ℝ (Fin 2)} (hx1 : 0 ≤ x 1) (hT : x 0 + x 1 = T) :
    archetypalCRN.massActionRHS (archetypalRates α β) x = 0 ↔
      (T ≥ β / α ∧ x 0 = β / α ∧ x 1 = T - β / α) ∨ (x 0 = T ∧ x 1 = 0) := by
  rw [archetypalCRN_massActionRHS_eq_zero_iff, mul_eq_zero]
  constructor
  · rintro (hlin | hx1_zero)
    · have hx0_eq : x 0 = β / α := by rw [eq_div_iff hα.ne']; linarith
      exact Or.inl ⟨by linarith, hx0_eq, by linarith⟩
    · exact Or.inr ⟨by linarith, hx1_zero⟩
  · rintro (⟨_, hx0_eq, _⟩ | ⟨_, hx1_zero⟩)
    · exact Or.inl (by rw [hx0_eq, mul_div_cancel₀ _ hα.ne', sub_self])
    · exact Or.inr hx1_zero

/-- Two-case piecewise steady-state equivalence on `0 ≤ x 1` when either `0 < x 1` (interior) or
`T < β / α` (subthreshold). -/
theorem archetypal_piecewise_steadyState_iff {α β T : ℝ} (hα : 0 < α)
    {x : EuclideanSpace ℝ (Fin 2)} (hx1 : 0 ≤ x 1) (hT : x 0 + x 1 = T)
    (hbranch : 0 < x 1 ∨ T < β / α) :
    archetypalCRN.massActionRHS (archetypalRates α β) x = 0 ↔
      (T ≥ β / α ∧ x 0 = β / α ∧ x 1 = T - β / α) ∨
        (T < β / α ∧ x 0 = T ∧ x 1 = 0) := by
  rw [archetypal_nonneg_steadyState_iff hα hx1 hT]
  constructor
  · rintro (h | ⟨hx0_eq, hx1_zero⟩)
    · exact Or.inl h
    · rcases hbranch with hx1_pos | hT_lt
      · exact False.elim ((lt_irrefl (0 : ℝ)) (hx1_zero ▸ hx1_pos))
      · exact Or.inr ⟨hT_lt, hx0_eq, hx1_zero⟩
  · rintro (h | ⟨_, hx0_eq, hx1_zero⟩)
    · exact Or.inl h
    · exact Or.inr ⟨hx0_eq, hx1_zero⟩

/-- Every point given by the piecewise steady-state formula with `0 ≤ T` is a nonnegative steady
state of `archetypalCRN`. -/
theorem archetypal_piecewise_steadyState_isSteadyState {α β T : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hT0 : 0 ≤ T) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : (T ≥ β / α ∧ x 0 = β / α ∧ x 1 = T - β / α) ∨
      (T < β / α ∧ x 0 = T ∧ x 1 = 0)) :
    0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 = T ∧
      archetypalCRN.massActionRHS (archetypalRates α β) x = 0 := by
  rcases hx with ⟨hT_ge, hx0_eq, hx1_eq⟩ | ⟨_, hx0_eq, hx1_eq⟩
  · have hx0 : 0 ≤ x 0 := by rw [hx0_eq]; positivity
    exact ⟨hx0, by linarith, by linarith,
      (archetypal_nonneg_steadyState_iff hα (by linarith) (by linarith)).mpr
        (Or.inl ⟨hT_ge, hx0_eq, hx1_eq⟩)⟩
  · exact ⟨by linarith, by linarith, by linarith,
      (archetypal_nonneg_steadyState_iff hα (by linarith) (by linarith)).mpr
        (Or.inr ⟨hx0_eq, hx1_eq⟩)⟩

/-- Exact positive-equilibrium characterization for `archetypalSys α β` on the conservation line
`x 0 + x 1 = T`: positive equilibria exist iff `T > β / α`, and are uniquely `(β / α, T - β / α)`.
-/
theorem archetypal_positiveEquilibrium_iff {α β T : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {x : EuclideanSpace ℝ (Fin 2)} (hT : x 0 + x 1 = T) :
    (archetypalSys α β).IsPositiveEquilibrium x ↔
      T > β / α ∧ x 0 = β / α ∧ x 1 = T - β / α := by
  rw [archetypalSys_def,
    ChemicalReactionNetwork.isPositiveEquilibrium_toRationalReactionSystem_iff]
  constructor
  · rintro ⟨hx_pos, hrhs⟩
    rcases (archetypal_nonneg_steadyState_iff hα (hx_pos 1).le hT).mp hrhs with
      ⟨_, hx0_eq, hx1_eq⟩ | ⟨_, hx1_zero⟩
    · exact ⟨by linarith [hx_pos 1], hx0_eq, hx1_eq⟩
    · exact False.elim ((ne_of_gt (hx_pos 1)) hx1_zero)
  · rintro ⟨hT_gt, hx0_eq, hx1_eq⟩
    have hx0_pos : 0 < x 0 := by rw [hx0_eq]; positivity
    have hx1_pos : 0 < x 1 := by linarith
    have hx_pos : ∀ k : Fin 2, 0 < x k := fun k ↦ by fin_cases k <;> assumption
    exact ⟨hx_pos, (archetypal_nonneg_steadyState_iff hα hx1_pos.le hT).mpr
      (Or.inl ⟨hT_gt.le, hx0_eq, hx1_eq⟩)⟩

private lemma add_smul_eUnit_sum (x₀ : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) (lam : ℝ) :
    (x₀ + lam • eUnit i) 0 + (x₀ + lam • eUnit i) 1 = x₀ 0 + x₀ 1 + lam := by
  rw [PiLp.add_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul,
    eUnit_apply, eUnit_apply]
  fin_cases i <;> simp <;> ring

private lemma archetypal_existsUnique_positiveEquilibrium {α β T : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hT_gt : β / α < T) :
    ∃! x : EuclideanSpace ℝ (Fin 2),
      (archetypalSys α β).IsPositiveEquilibrium x ∧ x 0 + x 1 = T := by
  let xStar : EuclideanSpace ℝ (Fin 2) :=
    (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![β / α, T - β / α]
  have hxStar0 : xStar 0 = β / α := rfl
  have hxStar1 : xStar 1 = T - β / α := rfl
  have hxStar_sum : xStar 0 + xStar 1 = T := by rw [hxStar0, hxStar1]; ring
  have hxStar_eq : (archetypalSys α β).IsPositiveEquilibrium xStar :=
    (archetypal_positiveEquilibrium_iff hα hβ hxStar_sum).mpr ⟨hT_gt, hxStar0, hxStar1⟩
  refine ⟨xStar, ⟨hxStar_eq, hxStar_sum⟩, ?_⟩
  rintro y ⟨hy_eq, hy_sum⟩
  obtain ⟨_, hy0, hy1⟩ := (archetypal_positiveEquilibrium_iff hα hβ hy_sum).mp hy_eq
  refine PiLp.ext fun k ↦ ?_
  fin_cases k
  · exact hy0.trans hxStar0.symm
  · exact hy1.trans hxStar1.symm

/-- For `α > 0` and `β > 0`, `archetypalSys α β` has well-defined dose-response curves for both
input species `i = 0` (`X`) and `i = 1` (`Y`). -/
theorem archetypal_hasWellDefinedDoseResponse {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (i : Fin 2) :
    (archetypalSys α β).HasWellDefinedDoseResponse i := by
  rw [RationalReactionSystem.hasWellDefinedDoseResponse_iff]
  intro x₀ hx₀
  rw [RationalReactionSystem.hasWellDefinedDoseResponseAt_iff]
  refine ⟨β / α, fun lam hlam ↦ ?_⟩
  have hT_gt : x₀ 0 + x₀ 1 + lam > β / α := by linarith [hx₀ 0, hx₀ 1]
  obtain ⟨xStar, ⟨hxStar_eq, hxStar_sum⟩, huniq⟩ :=
    archetypal_existsUnique_positiveEquilibrium hα hβ hT_gt
  have hxStar_mem : xStar ∈ (archetypalSys α β).stoichiometricCompatibilityClass
      (x₀ + lam • eUnit i) := by
    rw [archetypal_mem_stoichiometricCompatibilityClass_iff, add_smul_eUnit_sum]
    exact hxStar_sum
  refine ⟨xStar, ⟨hxStar_eq, hxStar_mem⟩, fun y ⟨hy_eq, hy_mem⟩ ↦ ?_⟩
  rw [archetypal_mem_stoichiometricCompatibilityClass_iff, add_smul_eUnit_sum] at hy_mem
  exact huniq y ⟨hy_eq, hy_mem⟩

/-- For all `lam > β / α`, the dose-response curve of species `X` in `archetypalSys α β` is
identically equal to `β / α`. -/
theorem archetypal_doseResponseCurve_eq {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (i : Fin 2)
    {x₀ : EuclideanSpace ℝ (Fin 2)} (hx₀ : ∀ k, 0 < x₀ k) {lam : ℝ} (hlam : β / α < lam) :
    (archetypalSys α β).doseResponseCurve i 0 x₀ lam = β / α := by
  have hT_gt : x₀ 0 + x₀ 1 + lam > β / α := by linarith [hx₀ 0, hx₀ 1]
  obtain ⟨xStar, ⟨hxStar_eq, hxStar_sum⟩, huniq⟩ :=
    archetypal_existsUnique_positiveEquilibrium hα hβ hT_gt
  have hxStar_mem : xStar ∈ (archetypalSys α β).stoichiometricCompatibilityClass
      (x₀ + lam • eUnit i) := by
    rw [archetypal_mem_stoichiometricCompatibilityClass_iff, add_smul_eUnit_sum]
    exact hxStar_sum
  have hxStar0 : xStar 0 = β / α :=
    ((archetypal_positiveEquilibrium_iff hα hβ hxStar_sum).mp hxStar_eq).2.1
  refine ((archetypalSys α β).doseResponseCurve_eq_of_unique hxStar_eq hxStar_mem ?_).trans hxStar0
  intro y hy_eq hy_mem
  rw [archetypal_mem_stoichiometricCompatibilityClass_iff, add_smul_eUnit_sum] at hy_mem
  exact huniq y ⟨hy_eq, hy_mem⟩

/-- Species `0` (`X`) exhibits exact absolute concentration robustness (`AdmitsACR`) with
steady-state concentration `β / α` in `archetypalSys α β`. -/
theorem archetypal_admitsACR {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    (archetypalSys α β).AdmitsACR 0 := by
  rw [RationalReactionSystem.admitsACR_iff]
  let T : ℝ := β / α + 1
  let xStar : EuclideanSpace ℝ (Fin 2) :=
    (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![β / α, 1]
  have hxStar0 : xStar 0 = β / α := rfl
  have hxStar1 : xStar 1 = 1 := rfl
  have hxStar_sum : xStar 0 + xStar 1 = T := by rw [hxStar0, hxStar1]
  have hxStar_eq : (archetypalSys α β).IsPositiveEquilibrium xStar :=
    (archetypal_positiveEquilibrium_iff hα hβ hxStar_sum).mpr
      ⟨by linarith, hxStar0, by rw [hxStar1]; ring⟩
  refine ⟨β / α, div_pos hβ hα, ⟨xStar, hxStar_eq⟩, fun x hx ↦ ?_⟩
  obtain ⟨_, hx0, _⟩ := (archetypal_positiveEquilibrium_iff hα hβ rfl).mp hx
  exact hx0

/-- Species `0` (`X`) exhibits uniform asymptotic ACR (`AdmitsUniformAACR`) with respect to both
input species `i = 0, 1` in `archetypalSys α β`. -/
theorem archetypal_admitsUniformAACR {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (i : Fin 2) :
    (archetypalSys α β).AdmitsUniformAACR i 0 :=
  (archetypal_admitsACR hα hβ).admitsUniformAACR (archetypal_hasWellDefinedDoseResponse hα hβ i)

/-! ### 2. Modified archetypal aACR network -/

/-- The modified archetypal two-species chemical reaction network obtained by adding `X → Y`:
`X + Y → 2Y`, `Y → X`, `X → Y`. -/
def modifiedArchetypalCRN : ChemicalReactionNetwork 2 where
  complexes := {![1, 1], ![0, 2], ![0, 1], ![1, 0]}
  reactions := {(![1, 1], ![0, 2]), (![0, 1], ![1, 0]), (![1, 0], ![0, 1])}
  mem_complexes_source := by decide
  mem_complexes_target := by decide
  loopless := by decide

theorem modifiedArchetypalCRN_reactions :
    modifiedArchetypalCRN.reactions =
      {(![1, 1], ![0, 2]), (![0, 1], ![1, 0]), (![1, 0], ![0, 1])} := rfl

/-- Mass-action rate assignment for `modifiedArchetypalCRN` with rate `α` for `X + Y → 2Y`,
`β` for `Y → X`, and `γ` for `X → Y`. -/
def modifiedArchetypalRates (α β γ : ℝ) (e : (Fin 2 → ℕ) × (Fin 2 → ℕ)) : ℝ :=
  if e = (![1, 1], ![0, 2]) then α
  else if e = (![0, 1], ![1, 0]) then β
  else if e = (![1, 0], ![0, 1]) then γ
  else 0

theorem modifiedArchetypalRates_def (α β γ : ℝ) (e : (Fin 2 → ℕ) × (Fin 2 → ℕ)) :
    modifiedArchetypalRates α β γ e =
      if e = (![1, 1], ![0, 2]) then α
      else if e = (![0, 1], ![1, 0]) then β
      else if e = (![1, 0], ![0, 1]) then γ
      else 0 := rfl

@[simp]
theorem modifiedArchetypalRates_react (α β γ : ℝ) :
    modifiedArchetypalRates α β γ (![1, 1], ![0, 2]) = α := by
  rw [modifiedArchetypalRates_def]
  exact ite_eq_left_iff.mpr fun h ↦ absurd rfl h

@[simp]
theorem modifiedArchetypalRates_inact (α β γ : ℝ) :
    modifiedArchetypalRates α β γ (![0, 1], ![1, 0]) = β := by
  have hne : ((![0, 1], ![1, 0]) : (Fin 2 → ℕ) × (Fin 2 → ℕ)) ≠ (![1, 1], ![0, 2]) := by decide
  rw [modifiedArchetypalRates_def, ite_eq_right_iff.mpr fun h ↦ absurd h hne]
  exact ite_eq_left_iff.mpr fun h ↦ absurd rfl h

@[simp]
theorem modifiedArchetypalRates_act (α β γ : ℝ) :
    modifiedArchetypalRates α β γ (![1, 0], ![0, 1]) = γ := by
  have hne1 : ((![1, 0], ![0, 1]) : (Fin 2 → ℕ) × (Fin 2 → ℕ)) ≠ (![1, 1], ![0, 2]) := by decide
  have hne2 : ((![1, 0], ![0, 1]) : (Fin 2 → ℕ) × (Fin 2 → ℕ)) ≠ (![0, 1], ![1, 0]) := by decide
  rw [modifiedArchetypalRates_def, ite_eq_right_iff.mpr fun h ↦ absurd h hne1,
    ite_eq_right_iff.mpr fun h ↦ absurd h hne2]
  exact ite_eq_left_iff.mpr fun h ↦ absurd rfl h

theorem modifiedArchetypalRates_other (α β γ : ℝ) {e : (Fin 2 → ℕ) × (Fin 2 → ℕ)}
    (h1 : e ≠ (![1, 1], ![0, 2])) (h2 : e ≠ (![0, 1], ![1, 0]))
    (h3 : e ≠ (![1, 0], ![0, 1])) :
    modifiedArchetypalRates α β γ e = 0 := by
  rw [modifiedArchetypalRates_def]
  split_ifs <;> first | rfl | contradiction

/-- The rational reaction system associated with `modifiedArchetypalCRN` and rate constants
`(α, β, γ)`. -/
noncomputable def modifiedArchetypalSys (α β γ : ℝ) : RationalReactionSystem 2 :=
  modifiedArchetypalCRN.toRationalReactionSystem (modifiedArchetypalRates α β γ)

theorem modifiedArchetypalSys_def (α β γ : ℝ) :
    modifiedArchetypalSys α β γ =
      modifiedArchetypalCRN.toRationalReactionSystem (modifiedArchetypalRates α β γ) := rfl

/-- `α_total = (1, 1)` remains a positive conservation law of `modifiedArchetypalSys α β γ`. -/
theorem modifiedArchetypal_isPositiveConservationLaw (α β γ : ℝ) :
    (modifiedArchetypalSys α β γ).IsPositiveConservationLaw α_total := by
  rw [RationalReactionSystem.isPositiveConservationLaw_iff]
  refine ⟨?_, fun k ↦ by fin_cases k <;> simp, fun hzero ↦ ?_⟩
  · rw [modifiedArchetypalSys_def,
      ChemicalReactionNetwork.isConservationLaw_toRationalReactionSystem_iff]
    intro e he
    rw [modifiedArchetypalCRN_reactions, Finset.mem_insert, Finset.mem_insert,
      Finset.mem_singleton] at he
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    rcases he with rfl | rfl | rfl <;>
      simp [RCLike.inner_apply, conj_trivial, reactionVector_apply]
    norm_num
  · have h0 : α_total 0 = 0 := by rw [hzero]; simp
    norm_num at h0

/-- Stoichiometric compatibility classes of `modifiedArchetypalSys α β γ` are level sets of
`x 0 + x 1`. -/
theorem modifiedArchetypal_mem_stoichiometricCompatibilityClass_iff (α β γ : ℝ)
    (x₀ x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ (modifiedArchetypalSys α β γ).stoichiometricCompatibilityClass x₀ ↔
      x 0 + x 1 = x₀ 0 + x₀ 1 := by
  constructor
  · intro hx
    have hcons := inner_eq_of_mem_stoichiometricCompatibilityClass
      (modifiedArchetypal_isPositiveConservationLaw α β γ).1 hx
    rwa [inner_α_total, inner_α_total] at hcons
  · intro hsum
    rw [modifiedArchetypalSys_def,
      ChemicalReactionNetwork.toRationalReactionSystem_stoichiometricCompatibilityClass,
      ChemicalReactionNetwork.mem_stoichiometricCompatibilityClass_iff]
    have he1 : ((![1, 1], ![0, 2]) : (Fin 2 → ℕ) × (Fin 2 → ℕ)) ∈
        modifiedArchetypalCRN.reactions := by
      rw [modifiedArchetypalCRN_reactions]; decide
    have hvec : x - x₀ = (x₀ 0 - x 0) • reactionVector (![1, 1], ![0, 2]) := by
      refine PiLp.ext fun k ↦ ?_
      fin_cases k <;> simp [reactionVector_apply]
      linarith
    have hmem := modifiedArchetypalCRN.stoichiometricSubspace.smul_mem (x₀ 0 - x 0)
      (modifiedArchetypalCRN.reactionVector_mem_stoichiometricSubspace he1)
    rwa [← hvec] at hmem

private lemma modifiedArchetypalCRN_massActionRHS_apply (α β γ : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (k : Fin 2) :
    modifiedArchetypalCRN.massActionRHS (modifiedArchetypalRates α β γ) x k =
      α * (x 0 * x 1) * ((![0, 2] k : ℝ) - (![1, 1] k : ℝ)) +
        β * x 1 * ((![1, 0] k : ℝ) - (![0, 1] k : ℝ)) +
        γ * x 0 * ((![0, 1] k : ℝ) - (![1, 0] k : ℝ)) := by
  rw [ChemicalReactionNetwork.massActionRHS_apply, modifiedArchetypalCRN_reactions]
  have hne1 : ((![1, 1], ![0, 2]) : (Fin 2 → ℕ) × (Fin 2 → ℕ)) ∉
      ({(![0, 1], ![1, 0]), (![1, 0], ![0, 1])} : Finset ((Fin 2 → ℕ) × (Fin 2 → ℕ))) := by
    decide
  have hne2 : ((![0, 1], ![1, 0]) : (Fin 2 → ℕ) × (Fin 2 → ℕ)) ∉
      ({(![1, 0], ![0, 1])} : Finset ((Fin 2 → ℕ) × (Fin 2 → ℕ))) := by
    decide
  rw [Finset.sum_insert hne1, Finset.sum_insert hne2, Finset.sum_singleton,
    modifiedArchetypalRates_react, modifiedArchetypalRates_inact, modifiedArchetypalRates_act]
  simp only [monomialRate_def, Fin.prod_univ_two]
  fin_cases k <;> (simp; ring)

theorem modifiedArchetypalCRN_massActionRHS_zero (α β γ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    modifiedArchetypalCRN.massActionRHS (modifiedArchetypalRates α β γ) x 0 =
      -α * x 0 * x 1 + β * x 1 - γ * x 0 := by
  rw [modifiedArchetypalCRN_massActionRHS_apply]
  simp
  ring

theorem modifiedArchetypalCRN_massActionRHS_one (α β γ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    modifiedArchetypalCRN.massActionRHS (modifiedArchetypalRates α β γ) x 1 =
      α * x 0 * x 1 - β * x 1 + γ * x 0 := by
  rw [modifiedArchetypalCRN_massActionRHS_apply]
  simp
  ring

private lemma modifiedArchetypalCRN_massActionRHS_eq_zero_iff (α β γ : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    modifiedArchetypalCRN.massActionRHS (modifiedArchetypalRates α β γ) x = 0 ↔
      -α * x 0 * x 1 + β * x 1 - γ * x 0 = 0 := by
  constructor
  · intro h
    have h0 : modifiedArchetypalCRN.massActionRHS (modifiedArchetypalRates α β γ) x 0 = 0 := by
      rw [h]; simp
    rwa [modifiedArchetypalCRN_massActionRHS_zero] at h0
  · intro h
    refine PiLp.ext fun k ↦ ?_
    fin_cases k
    · change modifiedArchetypalCRN.massActionRHS (modifiedArchetypalRates α β γ) x 0 = 0
      rw [modifiedArchetypalCRN_massActionRHS_zero]
      exact h
    · change modifiedArchetypalCRN.massActionRHS (modifiedArchetypalRates α β γ) x 1 = 0
      rw [modifiedArchetypalCRN_massActionRHS_one]
      linarith

/-- Discriminant `Δ(α, β, γ, T) = (α T - β + γ)^2 + 4 β γ` of the quadratic steady-state equation
for `modifiedArchetypalSys α β γ`. -/
def modifiedArchetypalDelta (α β γ T : ℝ) : ℝ :=
  (α * T - β + γ) ^ 2 + 4 * β * γ

theorem modifiedArchetypalDelta_def (α β γ T : ℝ) :
    modifiedArchetypalDelta α β γ T = (α * T - β + γ) ^ 2 + 4 * β * γ := rfl

theorem modifiedArchetypalDelta_nonneg {α β γ : ℝ} (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (T : ℝ) :
    0 ≤ modifiedArchetypalDelta α β γ T := by
  rw [modifiedArchetypalDelta_def]
  positivity

theorem modifiedArchetypalDelta_pos {α β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ) (T : ℝ) :
    0 < modifiedArchetypalDelta α β γ T := by
  rw [modifiedArchetypalDelta_def]
  positivity

theorem modifiedArchetypalDelta_eq_sub (α β γ T : ℝ) :
    modifiedArchetypalDelta α β γ T = (β + γ + α * T) ^ 2 - 4 * α * β * T := by
  rw [modifiedArchetypalDelta_def]
  ring

theorem modifiedArchetypalDelta_eq_add (α β γ T : ℝ) :
    modifiedArchetypalDelta α β γ T = (-β - γ + α * T) ^ 2 + 4 * α * γ * T := by
  rw [modifiedArchetypalDelta_def]
  ring

/-- Explicit steady-state concentration of species `X` in `modifiedArchetypalSys α β γ` as a
function of total concentration `T`. -/
noncomputable def modifiedArchetypalX (α β γ T : ℝ) : ℝ :=
  (β + γ + α * T - Real.sqrt (modifiedArchetypalDelta α β γ T)) / (2 * α)

theorem modifiedArchetypalX_def (α β γ T : ℝ) :
    modifiedArchetypalX α β γ T =
      (β + γ + α * T - Real.sqrt (modifiedArchetypalDelta α β γ T)) / (2 * α) := rfl

/-- Explicit steady-state concentration of species `Y` in `modifiedArchetypalSys α β γ` as a
function of total concentration `T`. -/
noncomputable def modifiedArchetypalY (α β γ T : ℝ) : ℝ :=
  (-β - γ + α * T + Real.sqrt (modifiedArchetypalDelta α β γ T)) / (2 * α)

theorem modifiedArchetypalY_def (α β γ T : ℝ) :
    modifiedArchetypalY α β γ T =
      (-β - γ + α * T + Real.sqrt (modifiedArchetypalDelta α β γ T)) / (2 * α) := rfl

theorem modifiedArchetypalX_add_Y {α : ℝ} (hα : α ≠ 0) (β γ T : ℝ) :
    modifiedArchetypalX α β γ T + modifiedArchetypalY α β γ T = T := by
  rw [modifiedArchetypalX_def, modifiedArchetypalY_def]
  field_simp
  ring

/-- Rationalized-numerator representation of `modifiedArchetypalX α β γ T`. -/
theorem modifiedArchetypalX_eq_div {α β γ T : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    (hT : 0 < T) :
    modifiedArchetypalX α β γ T =
      (2 * β * T) / (β + γ + α * T + Real.sqrt (modifiedArchetypalDelta α β γ T)) := by
  rw [modifiedArchetypalX_def]
  have hdelta_nonneg : 0 ≤ modifiedArchetypalDelta α β γ T :=
    modifiedArchetypalDelta_nonneg hβ.le hγ.le T
  have hsqrt_nonneg : 0 ≤ Real.sqrt (modifiedArchetypalDelta α β γ T) :=
    Real.sqrt_nonneg _
  have hden_pos : 0 < β + γ + α * T + Real.sqrt (modifiedArchetypalDelta α β γ T) := by
    positivity
  rw [div_eq_div_iff (by positivity) hden_pos.ne']
  have hsq : Real.sqrt (modifiedArchetypalDelta α β γ T) ^ 2 =
      modifiedArchetypalDelta α β γ T := Real.sq_sqrt hdelta_nonneg
  calc
    (β + γ + α * T - Real.sqrt (modifiedArchetypalDelta α β γ T)) *
        (β + γ + α * T + Real.sqrt (modifiedArchetypalDelta α β γ T))
      = (β + γ + α * T) ^ 2 - Real.sqrt (modifiedArchetypalDelta α β γ T) ^ 2 := by ring
    _ = (β + γ + α * T) ^ 2 - modifiedArchetypalDelta α β γ T := by rw [hsq]
    _ = 4 * α * β * T := by rw [modifiedArchetypalDelta_eq_sub]; ring
    _ = 2 * β * T * (2 * α) := by ring

/-- For `α, β, γ, T > 0`, `modifiedArchetypalX α β γ T` is strictly positive. -/
theorem modifiedArchetypalX_pos {α β γ T : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    (hT : 0 < T) :
    0 < modifiedArchetypalX α β γ T := by
  rw [modifiedArchetypalX_eq_div hα hβ hγ hT]
  have hsqrt_nonneg : 0 ≤ Real.sqrt (modifiedArchetypalDelta α β γ T) :=
    Real.sqrt_nonneg _
  positivity

/-- For `α, β, γ > 0` and any `T : ℝ`, `modifiedArchetypalX α β γ T` is strictly less than
`β / α`. -/
theorem modifiedArchetypalX_lt {α β γ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (T : ℝ) :
    modifiedArchetypalX α β γ T < β / α := by
  rw [modifiedArchetypalX_def, div_lt_div_iff₀ (by positivity) hα]
  have hsq_lt : (α * T - β + γ) ^ 2 < modifiedArchetypalDelta α β γ T := by
    rw [modifiedArchetypalDelta_def]
    linarith [mul_pos hβ hγ]
  have hsqrt_lt : |α * T - β + γ| < Real.sqrt (modifiedArchetypalDelta α β γ T) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq_lt
  have hle_abs : α * T - β + γ ≤ |α * T - β + γ| := le_abs_self _
  have hnum : β + γ + α * T - Real.sqrt (modifiedArchetypalDelta α β γ T) < 2 * β := by linarith
  calc
    (β + γ + α * T - Real.sqrt (modifiedArchetypalDelta α β γ T)) * α
      < (2 * β) * α := mul_lt_mul_of_pos_right hnum hα
    _ = β * (2 * α) := by ring

/-- For `α, γ, T > 0`, `modifiedArchetypalY α β γ T` is strictly positive. -/
theorem modifiedArchetypalY_pos {α γ T : ℝ} (hα : 0 < α) (β : ℝ) (hγ : 0 < γ) (hT : 0 < T) :
    0 < modifiedArchetypalY α β γ T := by
  rw [modifiedArchetypalY_def]
  have hsq_lt : (-β - γ + α * T) ^ 2 < modifiedArchetypalDelta α β γ T := by
    rw [modifiedArchetypalDelta_eq_add]
    have h4 : 0 < 4 * α * γ * T := by positivity
    linarith
  have hsqrt_lt : |-β - γ + α * T| < Real.sqrt (modifiedArchetypalDelta α β γ T) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq_lt
  have hneg_le : -(-β - γ + α * T) ≤ |-β - γ + α * T| := neg_le_abs _
  exact div_pos (by linarith) (by positivity)

private lemma modifiedArchetypal_completing_square (α β γ T x0 x1 : ℝ) (hT : x0 + x1 = T) :
    (2 * α * x0 - (β + γ + α * T)) ^ 2 - modifiedArchetypalDelta α β γ T =
      4 * α * (-α * x0 * x1 + β * x1 - γ * x0) := by
  have hx1 : x1 = T - x0 := by linarith
  rw [hx1, modifiedArchetypalDelta_def]
  ring

/-- Steady-state characterization for `modifiedArchetypalCRN` on `x 0 + x 1 = T` with `0 ≤ x 1`
when `T > 0`. -/
theorem modifiedArchetypal_nonneg_steadyState_iff {α β γ T : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hT_pos : 0 < T)
    {x : EuclideanSpace ℝ (Fin 2)} (hx1 : 0 ≤ x 1) (hT : x 0 + x 1 = T) :
    modifiedArchetypalCRN.massActionRHS (modifiedArchetypalRates α β γ) x = 0 ↔
      x 0 = modifiedArchetypalX α β γ T ∧ x 1 = modifiedArchetypalY α β γ T := by
  rw [modifiedArchetypalCRN_massActionRHS_eq_zero_iff]
  have hsq_delta : Real.sqrt (modifiedArchetypalDelta α β γ T) ^ 2 =
      modifiedArchetypalDelta α β γ T :=
    Real.sq_sqrt (modifiedArchetypalDelta_nonneg hβ.le hγ.le T)
  constructor
  · intro hrhs
    have hcs := modifiedArchetypal_completing_square α β γ T (x 0) (x 1) hT
    rw [hrhs, mul_zero, sub_eq_zero, ← hsq_delta, sq_eq_sq_iff_eq_or_eq_neg] at hcs
    rcases hcs with hplus | hminus
    · exfalso
      have hx1_eq : x 1 = (-β - γ + α * T - Real.sqrt (modifiedArchetypalDelta α β γ T)) /
          (2 * α) := by
        have hx0_eq : x 0 = (β + γ + α * T + Real.sqrt (modifiedArchetypalDelta α β γ T)) /
            (2 * α) := by rw [eq_div_iff (by positivity)]; linarith
        rw [show x 1 = T - x 0 by linarith, hx0_eq]
        field_simp
        ring
      have hsq_lt : (-β - γ + α * T) ^ 2 < modifiedArchetypalDelta α β γ T := by
        rw [modifiedArchetypalDelta_eq_add]
        have h4 : 0 < 4 * α * γ * T := by positivity
        linarith
      have hsqrt_lt : |-β - γ + α * T| < Real.sqrt (modifiedArchetypalDelta α β γ T) := by
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq_lt
      have hle_abs : -β - γ + α * T ≤ |-β - γ + α * T| := le_abs_self _
      have hx1_neg : x 1 < 0 := by
        rw [hx1_eq]
        exact div_neg_of_neg_of_pos (by linarith) (by positivity)
      linarith
    · have hx0_eq : x 0 = modifiedArchetypalX α β γ T := by
        rw [modifiedArchetypalX_def, eq_div_iff (by positivity)]
        linarith
      exact ⟨hx0_eq, by linarith [modifiedArchetypalX_add_Y hα.ne' β γ T]⟩
  · rintro ⟨hx0_eq, _⟩
    have hcs := modifiedArchetypal_completing_square α β γ T (x 0) (x 1) hT
    have hzero : (2 * α * x 0 - (β + γ + α * T)) ^ 2 -
        modifiedArchetypalDelta α β γ T = 0 := by
      rw [hx0_eq, modifiedArchetypalX_def, mul_div_cancel₀ _ (by positivity),
        sub_sub_cancel_left, neg_sq, hsq_delta, sub_self]
    rw [hzero] at hcs
    exact (mul_eq_zero.mp hcs.symm).resolve_left (by linarith)

/-- Exact positive-equilibrium characterization for `modifiedArchetypalSys α β γ` on
`x 0 + x 1 = T` when `T > 0`. -/
theorem modifiedArchetypal_positiveEquilibrium_iff {α β γ T : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hT_pos : 0 < T)
    {x : EuclideanSpace ℝ (Fin 2)} (hT : x 0 + x 1 = T) :
    (modifiedArchetypalSys α β γ).IsPositiveEquilibrium x ↔
      x 0 = modifiedArchetypalX α β γ T ∧ x 1 = modifiedArchetypalY α β γ T := by
  rw [modifiedArchetypalSys_def,
    ChemicalReactionNetwork.isPositiveEquilibrium_toRationalReactionSystem_iff]
  constructor
  · rintro ⟨hx_pos, hrhs⟩
    exact (modifiedArchetypal_nonneg_steadyState_iff hα hβ hγ hT_pos
      (hx_pos 1).le hT).mp hrhs
  · rintro ⟨hx0_eq, hx1_eq⟩
    have hx0_pos : 0 < x 0 := hx0_eq ▸ modifiedArchetypalX_pos hα hβ hγ hT_pos
    have hx1_pos : 0 < x 1 := hx1_eq ▸ modifiedArchetypalY_pos hα β hγ hT_pos
    have hx_pos : ∀ k : Fin 2, 0 < x k := fun k ↦ by fin_cases k <;> assumption
    exact ⟨hx_pos, (modifiedArchetypal_nonneg_steadyState_iff hα hβ hγ hT_pos
      hx1_pos.le hT).mpr ⟨hx0_eq, hx1_eq⟩⟩

/-- For any `α, β, γ > 0` and any `T > 0`, `modifiedArchetypalSys α β γ` admits a unique positive
equilibrium on the conservation line `x 0 + x 1 = T`, with `0 < x 0 < β / α`. -/
theorem modifiedArchetypal_existsUnique_positiveEquilibrium {α β γ T : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hT_pos : 0 < T) :
    ∃! x : EuclideanSpace ℝ (Fin 2),
      (modifiedArchetypalSys α β γ).IsPositiveEquilibrium x ∧ x 0 + x 1 = T := by
  let xStar : EuclideanSpace ℝ (Fin 2) :=
    (WithLp.equiv 2 (Fin 2 → ℝ)).symm
      ![modifiedArchetypalX α β γ T, modifiedArchetypalY α β γ T]
  have hxStar0 : xStar 0 = modifiedArchetypalX α β γ T := rfl
  have hxStar1 : xStar 1 = modifiedArchetypalY α β γ T := rfl
  have hxStar_sum : xStar 0 + xStar 1 = T := by
    rw [hxStar0, hxStar1]; exact modifiedArchetypalX_add_Y hα.ne' β γ T
  have hxStar_eq : (modifiedArchetypalSys α β γ).IsPositiveEquilibrium xStar :=
    (modifiedArchetypal_positiveEquilibrium_iff hα hβ hγ hT_pos hxStar_sum).mpr
      ⟨hxStar0, hxStar1⟩
  refine ⟨xStar, ⟨hxStar_eq, hxStar_sum⟩, fun y ⟨hy_eq, hy_sum⟩ ↦ ?_⟩
  obtain ⟨hy0, hy1⟩ :=
    (modifiedArchetypal_positiveEquilibrium_iff hα hβ hγ hT_pos hy_sum).mp hy_eq
  refine PiLp.ext fun k ↦ ?_
  fin_cases k <;> simp [hy0, hy1, hxStar0, hxStar1]

/-- For `α, β, γ > 0`, `modifiedArchetypalSys α β γ` has well-defined dose-response curves for
both input species `i = 0` (`X`) and `i = 1` (`Y`). -/
theorem modifiedArchetypal_hasWellDefinedDoseResponse {α β γ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (i : Fin 2) :
    (modifiedArchetypalSys α β γ).HasWellDefinedDoseResponse i := by
  rw [RationalReactionSystem.hasWellDefinedDoseResponse_iff]
  intro x₀ hx₀
  rw [RationalReactionSystem.hasWellDefinedDoseResponseAt_iff]
  refine ⟨0, fun lam hlam ↦ ?_⟩
  have hT_pos : 0 < x₀ 0 + x₀ 1 + lam := by linarith [hx₀ 0, hx₀ 1]
  obtain ⟨xStar, ⟨hxStar_eq, hxStar_sum⟩, huniq⟩ :=
    modifiedArchetypal_existsUnique_positiveEquilibrium hα hβ hγ hT_pos
  have hxStar_mem : xStar ∈ (modifiedArchetypalSys α β γ).stoichiometricCompatibilityClass
      (x₀ + lam • eUnit i) := by
    rw [modifiedArchetypal_mem_stoichiometricCompatibilityClass_iff, add_smul_eUnit_sum]
    exact hxStar_sum
  refine ⟨xStar, ⟨hxStar_eq, hxStar_mem⟩, fun y ⟨hy_eq, hy_mem⟩ ↦ ?_⟩
  rw [modifiedArchetypal_mem_stoichiometricCompatibilityClass_iff, add_smul_eUnit_sum] at hy_mem
  exact huniq y ⟨hy_eq, hy_mem⟩

/-- For all `lam > 0`, the dose-response curve of species `X` in `modifiedArchetypalSys α β γ`
equals `modifiedArchetypalX α β γ (x₀ 0 + x₀ 1 + lam)`. -/
theorem modifiedArchetypal_doseResponseCurve_eq {α β γ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (i : Fin 2)
    {x₀ : EuclideanSpace ℝ (Fin 2)} (hx₀ : ∀ k, 0 < x₀ k) {lam : ℝ} (hlam : 0 < lam) :
    (modifiedArchetypalSys α β γ).doseResponseCurve i 0 x₀ lam =
      modifiedArchetypalX α β γ (x₀ 0 + x₀ 1 + lam) := by
  have hT_pos : 0 < x₀ 0 + x₀ 1 + lam := by linarith [hx₀ 0, hx₀ 1]
  obtain ⟨xStar, ⟨hxStar_eq, hxStar_sum⟩, huniq⟩ :=
    modifiedArchetypal_existsUnique_positiveEquilibrium hα hβ hγ hT_pos
  have hxStar_mem : xStar ∈ (modifiedArchetypalSys α β γ).stoichiometricCompatibilityClass
      (x₀ + lam • eUnit i) := by
    rw [modifiedArchetypal_mem_stoichiometricCompatibilityClass_iff, add_smul_eUnit_sum]
    exact hxStar_sum
  have hxStar0 : xStar 0 = modifiedArchetypalX α β γ (x₀ 0 + x₀ 1 + lam) :=
    ((modifiedArchetypal_positiveEquilibrium_iff hα hβ hγ hT_pos hxStar_sum).mp hxStar_eq).1
  refine ((modifiedArchetypalSys α β γ).doseResponseCurve_eq_of_unique
    (j := 0) hxStar_eq hxStar_mem ?_).trans hxStar0
  intro y hy_eq hy_mem
  rw [modifiedArchetypal_mem_stoichiometricCompatibilityClass_iff, add_smul_eUnit_sum] at hy_mem
  exact huniq y ⟨hy_eq, hy_mem⟩

/-- As total concentration `T → ∞`, `modifiedArchetypalX α β γ T` converges to `β / α`. -/
theorem modifiedArchetypal_tendsto_div {α β γ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) :
    Filter.Tendsto (modifiedArchetypalX α β γ) Filter.atTop (nhds (β / α)) := by
  let g : ℝ → ℝ := fun T ↦
    (2 * β) / ((β + γ) / T + α + Real.sqrt ((α - (β - γ) / T) ^ 2 + 4 * β * γ / T ^ 2))
  have hg_eq : ∀ T : ℝ, 0 < T → modifiedArchetypalX α β γ T = g T := by
    intro T hT
    rw [modifiedArchetypalX_eq_div hα hβ hγ hT]
    have hdelta_eq : modifiedArchetypalDelta α β γ T =
        T ^ 2 * ((α - (β - γ) / T) ^ 2 + 4 * β * γ / T ^ 2) := by
      rw [modifiedArchetypalDelta_def]
      field_simp
      ring
    have hsqrt_eq : Real.sqrt (modifiedArchetypalDelta α β γ T) =
        T * Real.sqrt ((α - (β - γ) / T) ^ 2 + 4 * β * γ / T ^ 2) := by
      rw [hdelta_eq, Real.sqrt_mul (sq_nonneg T), Real.sqrt_sq hT.le]
    dsimp only [g]
    rw [hsqrt_eq]
    field_simp
  have h1 : Filter.Tendsto (fun T : ℝ ↦ (β + γ) / T) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have h2 : Filter.Tendsto (fun T : ℝ ↦ (β - γ) / T) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have h3 : Filter.Tendsto (fun T : ℝ ↦ 4 * β * γ / T ^ 2) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
  have h5 : Filter.Tendsto
      (fun T : ℝ ↦ Real.sqrt ((α - (β - γ) / T) ^ 2 + 4 * β * γ / T ^ 2))
      Filter.atTop (nhds α) := by
    have hsqrt_lim : Real.sqrt ((α - 0) ^ 2 + 0) = α := by simp [Real.sqrt_sq hα.le]
    nth_rw 2 [← hsqrt_lim]
    exact Real.continuous_sqrt.continuousAt.tendsto.comp
      (((tendsto_const_nhds.sub h2).pow 2).add h3)
  have hden : Filter.Tendsto
      (fun T : ℝ ↦ (β + γ) / T + α + Real.sqrt ((α - (β - γ) / T) ^ 2 + 4 * β * γ / T ^ 2))
      Filter.atTop (nhds (0 + α + α)) :=
    (h1.add tendsto_const_nhds).add h5
  have hratio : Filter.Tendsto g Filter.atTop (nhds (β / α)) := by
    rw [show β / α = (2 * β) / (0 + α + α) by field_simp; ring]
    exact tendsto_const_nhds.div hden (by linarith)
  exact hratio.congr' ((Filter.eventually_gt_atTop (0 : ℝ)).mono fun T hT ↦ (hg_eq T hT).symm)

/-- Species `0` (`X`) exhibits uniform asymptotic ACR (`AdmitsUniformAACR`) with limit `β / α`
with respect to both input species `i = 0, 1` in `modifiedArchetypalSys α β γ`. -/
theorem modifiedArchetypal_admitsUniformAACR {α β γ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (i : Fin 2) :
    (modifiedArchetypalSys α β γ).AdmitsUniformAACR i 0 := by
  rw [RationalReactionSystem.admitsUniformAACR_iff]
  refine ⟨modifiedArchetypal_hasWellDefinedDoseResponse hα hβ hγ i, β / α, div_pos hβ hα, ?_⟩
  intro x₀ hx₀
  have hcomp : Filter.Tendsto (fun lam : ℝ ↦ modifiedArchetypalX α β γ (x₀ 0 + x₀ 1 + lam))
      Filter.atTop (nhds (β / α)) :=
    (modifiedArchetypal_tendsto_div hα hβ hγ).comp
      (Filter.tendsto_atTop_add_const_left Filter.atTop (x₀ 0 + x₀ 1) tendsto_id)
  refine hcomp.congr' ((Filter.eventually_gt_atTop (0 : ℝ)).mono fun lam hlam ↦ ?_)
  exact (modifiedArchetypal_doseResponseCurve_eq hα hβ hγ i hx₀ hlam).symm

/-- Species `0` (`X`) does not exhibit exact ACR (`¬ AdmitsACR 0`) in `modifiedArchetypalSys α β γ`
for any `α, β, γ > 0`. -/
theorem modifiedArchetypal_not_admitsACR {α β γ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) :
    ¬ (modifiedArchetypalSys α β γ).AdmitsACR 0 := by
  rw [RationalReactionSystem.admitsACR_iff]
  rintro ⟨c, _, ⟨xStar, hxStar⟩, hconst⟩
  have hTStar : 0 < xStar 0 + xStar 1 := by
    rw [modifiedArchetypalSys_def,
      ChemicalReactionNetwork.isPositiveEquilibrium_toRationalReactionSystem_iff] at hxStar
    linarith [hxStar.1 0, hxStar.1 1]
  obtain ⟨hxStar0, _⟩ :=
    (modifiedArchetypal_positiveEquilibrium_iff hα hβ hγ hTStar rfl).mp hxStar
  have hc_lt : c < β / α :=
    (hconst xStar hxStar).symm.trans hxStar0 ▸
      modifiedArchetypalX_lt hα hβ hγ (xStar 0 + xStar 1)
  have hval_T : ∀ T : ℝ, 0 < T → modifiedArchetypalX α β γ T = c := by
    intro T hT
    obtain ⟨xT, ⟨hxT_eq, hxT_sum⟩, _⟩ :=
      modifiedArchetypal_existsUnique_positiveEquilibrium hα hβ hγ hT
    obtain ⟨hxT0, _⟩ := (modifiedArchetypal_positiveEquilibrium_iff hα hβ hγ hT hxT_sum).mp hxT_eq
    exact hxT0.symm.trans (hconst xT hxT_eq)
  have htend_c : Filter.Tendsto (modifiedArchetypalX α β γ) Filter.atTop (nhds c) :=
    tendsto_const_nhds.congr' ((Filter.eventually_gt_atTop (0 : ℝ)).mono fun T hT ↦
      (hval_T T hT).symm)
  have hc_eq_div : c = β / α :=
    tendsto_nhds_unique htend_c (modifiedArchetypal_tendsto_div hα hβ hγ)
  linarith

/-- Stable steady-state branch `(min T (β / α), T - min T (β / α))` of the unmodified
archetypal network on `X + Y = T`. -/
noncomputable def archetypalStableVec (α β T : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![min T (β / α), T - min T (β / α)]

/-- Unstable steady-state branch `(max T (β / α), T - max T (β / α))` of the unmodified
archetypal network on `X + Y = T`. -/
noncomputable def archetypalUnstableVec (α β T : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![max T (β / α), T - max T (β / α)]

/-- Upper (unstable) steady-state `X`-branch `(β + γ + α * T + √Δ) / (2 * α)` of the modified
archetypal network on `X + Y = T`. -/
noncomputable def modifiedArchetypalUnstableX (α β γ T : ℝ) : ℝ :=
  (β + γ + α * T + Real.sqrt (modifiedArchetypalDelta α β γ T)) / (2 * α)

/-- Upper (unstable) steady-state `Y`-branch `T - modifiedArchetypalUnstableX α β γ T` of the
modified archetypal network on `X + Y = T`. -/
noncomputable def modifiedArchetypalUnstableY (α β γ T : ℝ) : ℝ :=
  T - modifiedArchetypalUnstableX α β γ T

/-- Stable steady-state branch `(modifiedArchetypalX α β γ T, modifiedArchetypalY α β γ T)` of
the modified archetypal network on `X + Y = T`. -/
noncomputable def modifiedArchetypalStableVec (α β γ T : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![modifiedArchetypalX α β γ T, modifiedArchetypalY α β γ T]

/-- Unstable steady-state branch
`(modifiedArchetypalUnstableX α β γ T, modifiedArchetypalUnstableY α β γ T)` of the modified
archetypal network on `X + Y = T`. -/
noncomputable def modifiedArchetypalUnstableVec (α β γ T : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm
    ![modifiedArchetypalUnstableX α β γ T, modifiedArchetypalUnstableY α β γ T]

private lemma archetypalStableVec_zero_eq {α : ℝ} (hα : 0 < α) (β T : ℝ) :
    archetypalStableVec α β T 0 = (β + α * T - |α * T - β|) / (2 * α) := by
  dsimp [archetypalStableVec]
  rcases le_total T (β / α) with hle | hge
  · rw [min_eq_left hle, abs_of_nonpos (by rw [le_div_iff₀ hα] at hle; linarith)]
    field_simp [hα.ne']; ring
  · rw [min_eq_right hge, abs_of_nonneg (by rw [div_le_iff₀ hα] at hge; linarith)]
    field_simp [hα.ne']; ring

private lemma archetypalUnstableVec_zero_eq {α : ℝ} (hα : 0 < α) (β T : ℝ) :
    archetypalUnstableVec α β T 0 = (β + α * T + |α * T - β|) / (2 * α) := by
  dsimp [archetypalUnstableVec]
  rcases le_total T (β / α) with hle | hge
  · rw [max_eq_right hle, abs_of_nonpos (by rw [le_div_iff₀ hα] at hle; linarith)]
    field_simp [hα.ne']; ring
  · rw [max_eq_left hge, abs_of_nonneg (by rw [div_le_iff₀ hα] at hge; linarith)]
    field_simp [hα.ne']; ring

/-- Over all of `ℝ^2`, the steady-state variety of `archetypalCRN` decomposes into the stable
branch `archetypalStableVec` (tangential derivative `-|α * T - β| ≤ 0`, strictly `< 0` for
`T ≠ β / α`) and the unstable branch `archetypalUnstableVec` (tangential derivative
`|α * T - β| ≥ 0`, strictly `> 0` for `T ≠ β / α`). -/
theorem archetypal_steadyState_decomposition {α : ℝ} (hα : 0 < α) (β : ℝ) :
    (∀ x : EuclideanSpace ℝ (Fin 2),
      archetypalCRN.massActionRHS (archetypalRates α β) x = 0 ↔
        x = archetypalStableVec α β (x 0 + x 1) ∨
          x = archetypalUnstableVec α β (x 0 + x 1)) ∧
    (∀ T : ℝ, 2 * α * archetypalStableVec α β T 0 - (β + α * T) = -|α * T - β|) ∧
    (∀ T : ℝ, 2 * α * archetypalUnstableVec α β T 0 - (β + α * T) = |α * T - β|) := by
  refine ⟨fun x ↦ ?_, fun T ↦ ?_, fun T ↦ ?_⟩
  · constructor
    · intro h0
      have hx0 : -α * x 0 * x 1 + β * x 1 = 0 := by
        simpa [archetypalCRN_massActionRHS_zero] using congr_arg (fun v ↦ v 0) h0
      have hfac : (β - α * x 0) * x 1 = 0 := by linarith
      rcases mul_eq_zero.mp hfac with hroot | hy0
      · have hx_eq : x 0 = β / α := by rw [eq_div_iff hα.ne']; linarith
        rcases le_total 0 (x 1) with hy_nonneg | hy_nonpos
        · have hge : β / α ≤ x 0 + x 1 := by linarith
          left; ext k; fin_cases k
          · dsimp [archetypalStableVec]; rw [min_eq_right hge]; exact hx_eq
          · dsimp [archetypalStableVec]; rw [min_eq_right hge, hx_eq]; ring
        · have hle : x 0 + x 1 ≤ β / α := by linarith
          right; ext k; fin_cases k
          · dsimp [archetypalUnstableVec]; rw [max_eq_right hle]; exact hx_eq
          · dsimp [archetypalUnstableVec]; rw [max_eq_right hle, hx_eq]; ring
      · rcases le_total (x 0 + x 1) (β / α) with hle | hge
        · left; ext k; fin_cases k
          · dsimp [archetypalStableVec]; rw [min_eq_left hle, hy0]; ring
          · dsimp [archetypalStableVec]; rw [min_eq_left hle, hy0]; ring
        · right; ext k; fin_cases k
          · dsimp [archetypalUnstableVec]; rw [max_eq_left hge, hy0]; ring
          · dsimp [archetypalUnstableVec]; rw [max_eq_left hge, hy0]; ring
    · intro hbr
      rcases hbr with hbr | hbr
      · rw [hbr]; ext k; fin_cases k
        · dsimp [archetypalStableVec]; rw [archetypalCRN_massActionRHS_zero]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
          rcases le_total (x 0 + x 1) (β / α) with hle | hge
          · rw [min_eq_left hle]; ring
          · rw [min_eq_right hge]; field_simp [hα.ne']; ring
        · dsimp [archetypalStableVec]; rw [archetypalCRN_massActionRHS_one]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
          rcases le_total (x 0 + x 1) (β / α) with hle | hge
          · rw [min_eq_left hle]; ring
          · rw [min_eq_right hge]; field_simp [hα.ne']; ring
      · rw [hbr]; ext k; fin_cases k
        · dsimp [archetypalUnstableVec]; rw [archetypalCRN_massActionRHS_zero]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
          rcases le_total (x 0 + x 1) (β / α) with hle | hge
          · rw [max_eq_right hle]; field_simp [hα.ne']; ring
          · rw [max_eq_left hge]; ring
        · dsimp [archetypalUnstableVec]; rw [archetypalCRN_massActionRHS_one]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
          rcases le_total (x 0 + x 1) (β / α) with hle | hge
          · rw [max_eq_right hle]; field_simp [hα.ne']; ring
          · rw [max_eq_left hge]; ring
  · rw [archetypalStableVec_zero_eq hα]; field_simp [hα.ne']; ring
  · rw [archetypalUnstableVec_zero_eq hα]; field_simp [hα.ne']; ring

/-- Over all of `ℝ^2`, for `α, β, γ > 0`, the steady-state variety of `modifiedArchetypalCRN`
decomposes into the stable branch `modifiedArchetypalStableVec` (tangential derivative
`-√Δ < 0`) and the unstable branch `modifiedArchetypalUnstableVec` (tangential derivative
`+√Δ > 0`). -/
theorem modifiedArchetypal_steadyState_decomposition {α β γ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) :
    (∀ x : EuclideanSpace ℝ (Fin 2),
      modifiedArchetypalCRN.massActionRHS (modifiedArchetypalRates α β γ) x = 0 ↔
        x = modifiedArchetypalStableVec α β γ (x 0 + x 1) ∨
          x = modifiedArchetypalUnstableVec α β γ (x 0 + x 1)) ∧
    (∀ T : ℝ, 2 * α * modifiedArchetypalStableVec α β γ T 0 - (β + γ + α * T) =
      -Real.sqrt (modifiedArchetypalDelta α β γ T)) ∧
    (∀ T : ℝ, 2 * α * modifiedArchetypalUnstableVec α β γ T 0 - (β + γ + α * T) =
      Real.sqrt (modifiedArchetypalDelta α β γ T)) := by
  refine ⟨fun x ↦ ?_, fun T ↦ ?_, fun T ↦ ?_⟩
  · set T := x 0 + x 1
    have hΔ := modifiedArchetypalDelta_pos (α := α) hβ hγ T
    have hsq : Real.sqrt (modifiedArchetypalDelta α β γ T) ^ 2 =
        modifiedArchetypalDelta α β γ T := Real.sq_sqrt hΔ.le
    have hΔ_id : modifiedArchetypalDelta α β γ T -
        ((α * T - β + γ) ^ 2 + 4 * β * γ) = 0 := by
      dsimp [modifiedArchetypalDelta]; ring
    constructor
    · intro h0
      have hx0 : -α * x 0 * x 1 + β * x 1 - γ * x 0 = 0 := by
        simpa [modifiedArchetypalCRN_massActionRHS_zero] using congr_arg (fun v ↦ v 0) h0
      have hT_eq : T - x 0 - x 1 = 0 := by dsimp [T]; ring
      have hquad : α * x 0 ^ 2 - (β + γ + α * T) * x 0 + β * T = 0 := by
        linear_combination hx0 - (β - α * x 0) * hT_eq
      have hfac : (2 * α * x 0 - (β + γ + α * T) +
            Real.sqrt (modifiedArchetypalDelta α β γ T)) *
          (2 * α * x 0 - (β + γ + α * T) -
            Real.sqrt (modifiedArchetypalDelta α β γ T)) = 0 := by
        have hid : (2 * α * x 0 - (β + γ + α * T)) ^ 2 -
            modifiedArchetypalDelta α β γ T =
            4 * α * (α * x 0 ^ 2 - (β + γ + α * T) * x 0 + β * T) := by
          dsimp [modifiedArchetypalDelta]; ring
        linear_combination hid + 4 * α * hquad - hsq
      rcases mul_eq_zero.mp hfac with hm | hp
      · left; ext k; fin_cases k
        · dsimp [modifiedArchetypalStableVec, modifiedArchetypalX]
          rw [eq_div_iff (by positivity)]; linarith
        · dsimp [modifiedArchetypalStableVec, modifiedArchetypalY]
          rw [eq_div_iff (by positivity)]; dsimp [T] at hm ⊢; linarith
      · right; ext k; fin_cases k
        · dsimp [modifiedArchetypalUnstableVec, modifiedArchetypalUnstableX]
          rw [eq_div_iff (by positivity)]; linarith
        · dsimp [modifiedArchetypalUnstableVec, modifiedArchetypalUnstableY,
            modifiedArchetypalUnstableX]
          rw [eq_sub_iff_add_eq, add_comm, ← eq_sub_iff_add_eq, div_eq_iff (by positivity)]
          dsimp [T] at hp ⊢; linarith
    · intro hbr
      rcases hbr with hbr | hbr
      · rw [hbr]; ext k; fin_cases k
        · dsimp [modifiedArchetypalStableVec, modifiedArchetypalX, modifiedArchetypalY]
          rw [modifiedArchetypalCRN_massActionRHS_zero]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
          field_simp [hα.ne']; linear_combination hsq + hΔ_id
        · dsimp [modifiedArchetypalStableVec, modifiedArchetypalX, modifiedArchetypalY]
          rw [modifiedArchetypalCRN_massActionRHS_one]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
          field_simp [hα.ne']; linear_combination -hsq - hΔ_id
      · rw [hbr]; ext k; fin_cases k
        · dsimp [modifiedArchetypalUnstableVec, modifiedArchetypalUnstableX,
            modifiedArchetypalUnstableY]
          rw [modifiedArchetypalCRN_massActionRHS_zero]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
          field_simp [hα.ne']; linear_combination hsq + hΔ_id
        · dsimp [modifiedArchetypalUnstableVec, modifiedArchetypalUnstableX,
            modifiedArchetypalUnstableY]
          rw [modifiedArchetypalCRN_massActionRHS_one]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
          field_simp [hα.ne']; linear_combination -hsq - hΔ_id
  · dsimp [modifiedArchetypalStableVec, modifiedArchetypalX]; field_simp [hα.ne']; ring
  · dsimp [modifiedArchetypalUnstableVec, modifiedArchetypalUnstableX]; field_simp [hα.ne']; ring

private lemma sqrt_modifiedArchetypalDelta_sub_abs_le
    {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ) (u : ℝ) :
    abs (Real.sqrt ((u + γ) ^ 2 + 4 * β * γ) - |u|) ≤ γ + 2 * Real.sqrt (β * γ) := by
  have hΔ : 0 ≤ (u + γ) ^ 2 + 4 * β * γ := by positivity
  set s := Real.sqrt ((u + γ) ^ 2 + 4 * β * γ)
  have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg _
  have hs_sq : s ^ 2 = (u + γ) ^ 2 + 4 * β * γ := Real.sq_sqrt hΔ
  have hup : s ≤ |u| + γ + 2 * Real.sqrt (β * γ) := by
    have hr : (|u| + γ + 2 * Real.sqrt (β * γ)) ^ 2 =
        u ^ 2 + 2 * |u| * γ + γ ^ 2 + 4 * (β * γ) +
          4 * (|u| + γ) * Real.sqrt (β * γ) := by
      have hsq1 : (|u| + γ + 2 * Real.sqrt (β * γ)) ^ 2 =
          |u| ^ 2 + 2 * |u| * γ + γ ^ 2 + (2 * Real.sqrt (β * γ)) ^ 2 +
            4 * (|u| + γ) * Real.sqrt (β * γ) := by ring
      rw [hsq1, sq_abs, mul_pow, Real.sq_sqrt (by positivity)]; ring
    have h1 : s ^ 2 ≤ (|u| + γ + 2 * Real.sqrt (β * γ)) ^ 2 := by
      nlinarith [le_abs_self u, Real.sqrt_nonneg (β * γ), abs_nonneg u]
    nlinarith [abs_nonneg u, Real.sqrt_nonneg (β * γ)]
  have hlow : |u| ≤ s + γ := by
    have hug : |u + γ| ≤ s := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by linarith [mul_pos hβ hγ])
    have htri : |u| ≤ |u + γ| + |γ| := by
      simpa [add_sub_cancel_right] using abs_add_le (u + γ) (-γ)
    rw [abs_of_pos hγ] at htri
    linarith
  rw [abs_le]
  constructor <;> linarith [Real.sqrt_nonneg (β * γ)]

private lemma modifiedArchetypal_branch_dist_le
    {α β γ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (T : ℝ) :
    dist (modifiedArchetypalStableVec α β γ T) (archetypalStableVec α β T) ≤
        2 * ((γ + Real.sqrt (β * γ)) / α) ∧
      dist (modifiedArchetypalUnstableVec α β γ T) (archetypalUnstableVec α β T) ≤
        2 * ((γ + Real.sqrt (β * γ)) / α) := by
  have hbound := sqrt_modifiedArchetypalDelta_sub_abs_le hβ hγ (α * T - β)
  have h0_s : |modifiedArchetypalStableVec α β γ T 0 - archetypalStableVec α β T 0| ≤
      (γ + Real.sqrt (β * γ)) / α := by
    dsimp [modifiedArchetypalStableVec, modifiedArchetypalX, modifiedArchetypalDelta]
    rw [archetypalStableVec_zero_eq hα]
    have hdiff : (β + γ + α * T - Real.sqrt ((α * T - β + γ) ^ 2 + 4 * β * γ)) / (2 * α) -
        (β + α * T - |α * T - β|) / (2 * α) =
        (γ - (Real.sqrt ((α * T - β + γ) ^ 2 + 4 * β * γ) - |α * T - β|)) / (2 * α) := by
      field_simp [hα.ne']; ring
    rw [hdiff, abs_div, abs_of_pos (by positivity : 0 < 2 * α), div_le_div_iff₀ (by positivity) hα]
    have habs : abs (γ - (Real.sqrt ((α * T - β + γ) ^ 2 + 4 * β * γ) - |α * T - β|)) ≤
        2 * γ + 2 * Real.sqrt (β * γ) := by
      rw [abs_le] at hbound ⊢; constructor <;> linarith
    have hmul : (2 * γ + 2 * Real.sqrt (β * γ)) * α = (γ + Real.sqrt (β * γ)) * (2 * α) := by ring
    nlinarith
  have h0_u : |modifiedArchetypalUnstableVec α β γ T 0 - archetypalUnstableVec α β T 0| ≤
      (γ + Real.sqrt (β * γ)) / α := by
    dsimp [modifiedArchetypalUnstableVec, modifiedArchetypalUnstableX, modifiedArchetypalDelta]
    rw [archetypalUnstableVec_zero_eq hα]
    have hdiff : (β + γ + α * T + Real.sqrt ((α * T - β + γ) ^ 2 + 4 * β * γ)) / (2 * α) -
        (β + α * T + |α * T - β|) / (2 * α) =
        (γ + (Real.sqrt ((α * T - β + γ) ^ 2 + 4 * β * γ) - |α * T - β|)) / (2 * α) := by
      field_simp [hα.ne']; ring
    rw [hdiff, abs_div, abs_of_pos (by positivity : 0 < 2 * α), div_le_div_iff₀ (by positivity) hα]
    have habs : abs (γ + (Real.sqrt ((α * T - β + γ) ^ 2 + 4 * β * γ) - |α * T - β|)) ≤
        2 * γ + 2 * Real.sqrt (β * γ) := by
      rw [abs_le] at hbound ⊢; constructor <;> linarith
    have hmul : (2 * γ + 2 * Real.sqrt (β * γ)) * α = (γ + Real.sqrt (β * γ)) * (2 * α) := by ring
    nlinarith
  have hvec_bound : ∀ u v : EuclideanSpace ℝ (Fin 2),
      u 0 + u 1 = T → v 0 + v 1 = T →
      |u 0 - v 0| ≤ (γ + Real.sqrt (β * γ)) / α →
      dist u v ≤ 2 * ((γ + Real.sqrt (β * γ)) / α) := by
    intro u v hu hv h0
    have h1 : |u 1 - v 1| ≤ (γ + Real.sqrt (β * γ)) / α := by
      have : u 1 - v 1 = -(u 0 - v 0) := by linarith
      rwa [this, abs_neg]
    rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    have hsq0 : (u 0 - v 0) ^ 2 ≤ ((γ + Real.sqrt (β * γ)) / α) ^ 2 := by
      nlinarith [sq_abs (u 0 - v 0), abs_nonneg (u 0 - v 0)]
    have hsq1 : (u 1 - v 1) ^ 2 ≤ ((γ + Real.sqrt (β * γ)) / α) ^ 2 := by
      nlinarith [sq_abs (u 1 - v 1), abs_nonneg (u 1 - v 1)]
    have hrhs : 0 ≤ (γ + Real.sqrt (β * γ)) / α :=
      div_nonneg (add_nonneg hγ.le (Real.sqrt_nonneg _)) hα.le
    nlinarith
  refine ⟨hvec_bound _ _ ?_ ?_ h0_s, hvec_bound _ _ ?_ ?_ h0_u⟩
  · dsimp [modifiedArchetypalStableVec, modifiedArchetypalY, modifiedArchetypalX]
    field_simp [hα.ne']; ring
  · dsimp [archetypalStableVec]; ring
  · dsimp [modifiedArchetypalUnstableVec, modifiedArchetypalUnstableY, modifiedArchetypalUnstableX]
    field_simp [hα.ne']; ring
  · dsimp [archetypalUnstableVec]; ring

private lemma tendsto_archetypal_unif_err (α β : ℝ) :
    Filter.Tendsto (fun γ : ℝ ↦ 2 * ((γ + Real.sqrt (β * γ)) / α))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have h0 : Filter.Tendsto (fun γ : ℝ ↦ 2 * ((γ + Real.sqrt (β * γ)) / α)) (nhds 0) (nhds 0) := by
    have hlim : Filter.Tendsto (fun γ : ℝ ↦ 2 * ((γ + Real.sqrt (β * γ)) / α)) (nhds 0)
        (nhds (2 * ((0 + Real.sqrt (β * 0)) / α))) :=
      ((tendsto_id.add (Real.continuous_sqrt.continuousAt.tendsto.comp
        (tendsto_const_nhds.mul tendsto_id))).div_const α).const_mul 2
    simpa using hlim
  exact h0.mono_left nhdsWithin_le_nhds

/-- As `γ → 0⁺`, the stable steady-state variety `modifiedArchetypalStableVec α β γ T` converges
uniformly over all `T : ℝ` in `EuclideanSpace ℝ (Fin 2)` to `archetypalStableVec α β T`. -/
theorem modifiedArchetypalStableVec_tendstoUniformly
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    TendstoUniformly (fun γ : ℝ ↦ modifiedArchetypalStableVec α β γ)
      (archetypalStableVec α β) (nhdsWithin 0 (Set.Ioi 0)) := by
  rw [Metric.tendstoUniformly_iff]; intro ε hε
  filter_upwards [(tendsto_archetypal_unif_err α β).eventually (gt_mem_nhds hε),
    self_mem_nhdsWithin] with γ hγ_err (hγ : 0 < γ) T
  rw [dist_comm]
  exact lt_of_le_of_lt (modifiedArchetypal_branch_dist_le hα hβ hγ T).1 hγ_err

/-- As `γ → 0⁺`, the unstable steady-state variety `modifiedArchetypalUnstableVec α β γ T`
converges uniformly over all `T : ℝ` in `EuclideanSpace ℝ (Fin 2)` to
`archetypalUnstableVec α β T`. -/
theorem modifiedArchetypalUnstableVec_tendstoUniformly
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    TendstoUniformly (fun γ : ℝ ↦ modifiedArchetypalUnstableVec α β γ)
      (archetypalUnstableVec α β) (nhdsWithin 0 (Set.Ioi 0)) := by
  rw [Metric.tendstoUniformly_iff]; intro ε hε
  filter_upwards [(tendsto_archetypal_unif_err α β).eventually (gt_mem_nhds hε),
    self_mem_nhdsWithin] with γ hγ_err (hγ : 0 < γ) T
  rw [dist_comm]
  exact lt_of_le_of_lt (modifiedArchetypal_branch_dist_le hα hβ hγ T).2 hγ_err

/-! ### 3. Concrete intended-domain witness -/

/-- Non-degenerate intended-domain witness instantiating `archetypalSys 2 3` and
`modifiedArchetypalSys 2 3 1` on positive baseline concentration `x₀ = (1, 4)` and conservation
law `α_total = (1, 1)`. -/
theorem archetypal_intended_domain_witness :
    let x₀ : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1, 4]
    (∀ k : Fin 2, 0 < x₀ k) ∧
      (archetypalSys 2 3).IsPositiveConservationLaw α_total ∧
      (archetypalSys 2 3).AdmitsACR 0 ∧
      (archetypalSys 2 3).AdmitsUniformAACR 0 0 ∧
      (archetypalSys 2 3).AdmitsUniformAACR 1 0 ∧
      (modifiedArchetypalSys 2 3 1).IsPositiveConservationLaw α_total ∧
      ¬ (modifiedArchetypalSys 2 3 1).AdmitsACR 0 ∧
      (modifiedArchetypalSys 2 3 1).AdmitsUniformAACR 0 0 ∧
      (modifiedArchetypalSys 2 3 1).AdmitsUniformAACR 1 0 ∧
      0 < (modifiedArchetypalSys 2 3 1).doseResponseCurve 0 0 x₀ 1 ∧
      (modifiedArchetypalSys 2 3 1).doseResponseCurve 0 0 x₀ 1 < 3 / 2 := by
  intro x₀
  have hx₀ : ∀ k : Fin 2, 0 < x₀ k := fun k ↦ by fin_cases k <;> norm_num [x₀]
  have hcurve : (modifiedArchetypalSys 2 3 1).doseResponseCurve 0 0 x₀ 1 =
      modifiedArchetypalX 2 3 1 (x₀ 0 + x₀ 1 + 1) :=
    modifiedArchetypal_doseResponseCurve_eq (by norm_num) (by norm_num) (by norm_num) 0 hx₀
      (by norm_num)
  refine ⟨hx₀, archetypal_isPositiveConservationLaw 2 3,
    archetypal_admitsACR (by norm_num) (by norm_num),
    archetypal_admitsUniformAACR (by norm_num) (by norm_num) 0,
    archetypal_admitsUniformAACR (by norm_num) (by norm_num) 1,
    modifiedArchetypal_isPositiveConservationLaw 2 3 1,
    modifiedArchetypal_not_admitsACR (by norm_num) (by norm_num) (by norm_num),
    modifiedArchetypal_admitsUniformAACR (by norm_num) (by norm_num) (by norm_num) 0,
    modifiedArchetypal_admitsUniformAACR (by norm_num) (by norm_num) (by norm_num) 1, ?_, ?_⟩
  · rw [hcurve]
    exact modifiedArchetypalX_pos (by norm_num) (by norm_num) (by norm_num)
      (by linarith [hx₀ 0, hx₀ 1])
  · rw [hcurve]
    exact modifiedArchetypalX_lt (by norm_num) (by norm_num) (by norm_num) (x₀ 0 + x₀ 1 + 1)

end Papers.arxiv_2505_21900
