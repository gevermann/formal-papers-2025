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

public import Papers.arxiv_2505_21900.EnvZOmpRUnmodified

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FinCases

/-!
# Source Statement Discrepancies and Mass-Action Counterexamples

This module formalizes three statement discrepancies in Hong, Rojas La Luz, and Craciun,
*Asymptotic Robustness in Biochemical Systems* (`arXiv:2505.21900`), together with explicit
mass-action counterexamples and exact algebraic proofs under standard Lean axioms.

## Main declarations

- `threeSpeciesReversibleCRN`, `threeSpeciesReversibleSys`, `threeSpeciesConservationLaw`,
  `counterexample_uniformAACR_threeSpeciesCRN`: three-species reversible mass-action network
  $X_2 \rightleftharpoons X_3$ with unit rate constants, demonstrating that a system can have
  well-defined dose-response curves for input $X_1$ and a positive conservation law
  $X_2 + X_3$ supported on $\{X_2, X_3\}$ while neither species in the support admits uniform
  asymptotic ACR (`AdmitsUniformAACR`) because the limiting concentration depends on the baseline
  state $\mathbf{x}_0$.
- `fourSpeciesSwitchingCRN`, `fourSpeciesSwitchingSys`, `fourSpeciesConservationLaw`,
  `counterexample_pointwiseAACR_fourSpeciesCRN`: four-species mass-action network with unit rate
  constants, well-defined dose-response curves for input $X_3$, and positive conservation law
  $X_1 + X_2$ supported on $\{X_1, X_2\}$, where $X_2$ vanishes asymptotically at
  $\mathbf{x}_{01} = (1, 1, 1, 3)$ and $X_1$ vanishes asymptotically at
  $\mathbf{x}_{02} = (1, 1, 1, 1)$, showing that neither species in the support admits
  pointwise asymptotic ACR (`AdmitsPointwiseAACR`) across all baseline states.
- `envZLiteralPrintedRHS`, `envZLiteralPrintedRHS_sum_X_species`, `envZLiteralPrintedRHS_yp_eq`,
  `envZPrintedSS`, `envZUnmodifiedSys_isPositiveEquilibrium_printedSS`,
  `envZLiteralPrintedRHS_ne_zero_of_printedSS`, `envZUnmodified_no_posEquilibrium_of_le_c`,
  `envZUnmodifiedSys_not_hasWellDefinedDoseResponse`: analysis of the printed EnvZ--OmpR ODE
  rate-constant subscript typo and the positive-equilibrium domain restriction $T_2 > c$ on
  `envZUnmodifiedSys`.

## Source correspondence

From `main_arXiv_251031.tex`:
- Section 5.1, Definition 5.2 (`\label{def:aACR}`, lines 438--444) and Theorem 5.3
  (`\label{thm:main_theorem}`, lines 466--469): quantifier order between the baseline state
  $\mathbf{x}_0$, the asymptotic limit $a_{i,j}$, and the surviving species $X_j \in \Sigma$.
- Section 5.4, Example 5.10 (`\label{ex:analysis-biochem-unmod}`, lines 586--665): literal printed
  ODE system (lines 588--596), steady-state variety parameterization (lines 615--621), and
  positive equilibrium threshold $T_2 > c = \frac{k_2(k_{-5}+k_6)}{k_5 k_6}$.

## Formalization Notes

1. **Quantifier order in Definition 5.2 vs. Theorem 5.3
   (`counterexample_uniformAACR_threeSpeciesCRN`, `counterexample_pointwiseAACR_fourSpeciesCRN`)**:
   Definition 5.2 defines aACR with an $\mathbf{x}_0$-independent limit
   $a_{i,j} > 0$, whereas Theorem 5.3 (`thm:main_theorem`) asserts $\exists X_j \in \Sigma$
   admitting aACR with respect to $X_i$. In `threeSpeciesReversibleCRN`, the limit of every
   species in $\Sigma = \{X_2, X_3\}$ equals $\frac{1}{2}(x_{0,2} + x_{0,3})$, so uniform aACR
   fails for all $X_j \in \Sigma$. In `fourSpeciesSwitchingCRN`, $X_1$ survives at $(1,1,1,3)$
   while $X_2$ survives at $(1,1,1,1)$, so even pointwise aACR (`AdmitsPointwiseAACR`) fails for
   every fixed $X_j \in \Sigma$; the proof of Theorem 5.3 establishes $\forall \mathbf{x}_0 \in
   \mathbb{R}^n_{>0},\, \exists X_j \in \Sigma,\, \mathrm{AdmitsAACRAt}\ i\ j\ \mathbf{x}_0$.
2. **EnvZ--OmpR printed ODE rate-constant subscript typo (`envZLiteralPrintedRHS`)**: In
   `main_arXiv_251031.tex:588-596`, the printed ODE system writes $-(k_{-1}+k_{-1})[XT]$,
   $k_{-1}[XT]$, $k_2[X_\mathrm{P}][Y]$, $k_3[X_\mathrm{P}Y]$, $k_{-3}[XT][Y_\mathrm{P}]$, and
   $k_4[XTY_\mathrm{P}]$ in place of $k_2, k_3, k_4, k_5, k_6$. While total $X$-species mass
   remains conserved (`envZLiteralPrintedRHS_sum_X_species`), the printed ODEs represent the
   mass-action system with shifted rate constants and disagree with the steady-state formulas
   in lines 615--621 whenever $k_3 \neq k_4$ or
   $k_2(k_{-5}+k_6)/(k_5 k_6) \neq k_{-1}(k_{-5}+k_4)/(k_{-3} k_4)$.
3. **Unmodified EnvZ--OmpR positive-equilibrium domain
   (`envZUnmodified_no_posEquilibrium_of_le_c`)**:
   In `main_arXiv_251031.tex:618-665`, every positive steady state satisfies
   $[\overline{Y_\mathrm{P}}] = c := \frac{k_2(k_{-5}+k_6)}{k_5 k_6}$ and $T_2 > c$, so
   compatibility classes with $T_2(\mathbf{x}_0) \le c$ admit no positive equilibrium for any
   input dose $\lambda \in \mathbb{R}$.
-/

@[expose] public section

open Filter Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2505_21900

attribute [local simp] ChemicalReactionNetwork.mem_complexes_source
/-! ### 1. Counterexample 1: Uniform vs. baseline-dependent asymptotic limits -/

/-- Three-species reversible chemical reaction network `X₂ ⇌ X₃` with inert species `X₁`. -/
def threeSpeciesReversibleCRN : ChemicalReactionNetwork 3 where
  complexes := {![0, 1, 0], ![0, 0, 1]}
  reactions := {(![0, 1, 0], ![0, 0, 1]), (![0, 0, 1], ![0, 1, 0])}
  mem_complexes_source := by decide
  mem_complexes_target := by decide
  loopless := by decide

/-- Rational reaction system induced by `threeSpeciesReversibleCRN` with unit rate constants. -/
noncomputable def threeSpeciesReversibleSys : RationalReactionSystem 3 :=
  threeSpeciesReversibleCRN.toRationalReactionSystem (fun _ ↦ 1)

theorem threeSpeciesReversibleSys_def :
    threeSpeciesReversibleSys =
      threeSpeciesReversibleCRN.toRationalReactionSystem (fun _ ↦ 1) := rfl

/-- Conservation-law vector `(0, 1, 1)` corresponding to `X₂ + X₃`. -/
noncomputable def threeSpeciesConservationLaw : EuclideanSpace ℝ (Fin 3) :=
  (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![0, 1, 1]

theorem threeSpeciesConservationLaw_def :
    threeSpeciesConservationLaw = (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![0, 1, 1] := rfl

@[simp]
theorem threeSpeciesConservationLaw_apply (k : Fin 3) :
    threeSpeciesConservationLaw k = (![0, 1, 1] : Fin 3 → ℝ) k := rfl

private lemma threeSpeciesReversibleCRN_massActionRHS_eq
    (x : EuclideanSpace ℝ (Fin 3)) (k : Fin 3) :
    threeSpeciesReversibleCRN.massActionRHS (fun _ ↦ 1) x k =
      x 1 * (((![0, 0, 1] : Fin 3 → ℕ) k : ℝ) - ((![0, 1, 0] : Fin 3 → ℕ) k : ℝ)) +
        x 2 * (((![0, 1, 0] : Fin 3 → ℕ) k : ℝ) - ((![0, 0, 1] : Fin 3 → ℕ) k : ℝ)) := by
  rw [ChemicalReactionNetwork.massActionRHS_apply]
  simp only [threeSpeciesReversibleCRN]
  have hne : (![0, 1, 0], ![0, 0, 1]) ∉
      ({(![0, 0, 1], ![0, 1, 0])} : Finset ((Fin 3 → ℕ) × (Fin 3 → ℕ))) := by decide
  rw [Finset.sum_insert hne, Finset.sum_singleton]
  simp [monomialRate_def, Fin.prod_univ_three]

private lemma threeSpeciesReversibleCRN_massActionRHS_zero (x : EuclideanSpace ℝ (Fin 3)) :
    threeSpeciesReversibleCRN.massActionRHS (fun _ ↦ 1) x 0 = 0 := by
  rw [threeSpeciesReversibleCRN_massActionRHS_eq]
  simp

private lemma threeSpeciesReversibleCRN_massActionRHS_one (x : EuclideanSpace ℝ (Fin 3)) :
    threeSpeciesReversibleCRN.massActionRHS (fun _ ↦ 1) x 1 = -x 1 + x 2 := by
  rw [threeSpeciesReversibleCRN_massActionRHS_eq]
  simp

private lemma threeSpeciesReversibleCRN_massActionRHS_two (x : EuclideanSpace ℝ (Fin 3)) :
    threeSpeciesReversibleCRN.massActionRHS (fun _ ↦ 1) x 2 = x 1 - x 2 := by
  rw [threeSpeciesReversibleCRN_massActionRHS_eq]
  simp
  ring

/-- `threeSpeciesConservationLaw` is a positive conservation law of `threeSpeciesReversibleSys`. -/
theorem threeSpeciesReversibleSys_isPositiveConservationLaw :
    threeSpeciesReversibleSys.IsPositiveConservationLaw threeSpeciesConservationLaw := by
  rw [threeSpeciesReversibleSys_def, RationalReactionSystem.isPositiveConservationLaw_iff,
    ChemicalReactionNetwork.isConservationLaw_toRationalReactionSystem_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro e he
    have he' : e ∈ ({(![0, 1, 0], ![0, 0, 1]), (![0, 0, 1], ![0, 1, 0])} :
        Finset ((Fin 3 → ℕ) × (Fin 3 → ℕ))) := he
    rcases Finset.mem_insert.mp he' with rfl | he2
    · simp [PiLp.inner_apply, Fin.sum_univ_three]
    · rw [Finset.mem_singleton] at he2
      rcases he2 with rfl
      simp [PiLp.inner_apply, Fin.sum_univ_three]
  · intro k
    fin_cases k <;> norm_num
  · intro hzero
    have h1 := congr_arg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) hzero
    norm_num at h1

/-- Species `0` (`X₁`) does not lie in the support of `threeSpeciesConservationLaw`. -/
theorem zero_notMem_conservationSupport_threeSpecies :
    (0 : Fin 3) ∉ conservationSupport threeSpeciesConservationLaw := by
  rw [mem_conservationSupport_iff]
  norm_num

/-- The support of `threeSpeciesConservationLaw` is `{1, 2}`. -/
theorem conservationSupport_threeSpecies :
    conservationSupport threeSpeciesConservationLaw = {1, 2} := by
  ext k
  fin_cases k <;> simp [mem_conservationSupport_iff]

private lemma eUnit_zero_isConservationLaw_threeSpecies :
    threeSpeciesReversibleSys.IsConservationLaw (eUnit (0 : Fin 3)) := by
  rw [threeSpeciesReversibleSys_def,
    ChemicalReactionNetwork.isConservationLaw_toRationalReactionSystem_iff]
  intro e he
  have he' : e ∈ ({(![0, 1, 0], ![0, 0, 1]), (![0, 0, 1], ![0, 1, 0])} :
      Finset ((Fin 3 → ℕ) × (Fin 3 → ℕ))) := he
  rcases Finset.mem_insert.mp he' with rfl | he2
  · simp [PiLp.inner_apply]
  · rw [Finset.mem_singleton] at he2
    rcases he2 with rfl
    simp [PiLp.inner_apply]

/-- Explicit unique positive equilibrium in the compatibility class of `x₀ + lam • eUnit 0`
for `threeSpeciesReversibleSys`. -/
theorem threeSpeciesReversibleSys_unique_posEquilibrium
    {x₀ : EuclideanSpace ℝ (Fin 3)} (hx₀ : ∀ k, 0 < x₀ k) {lam : ℝ} (hlam : 0 < lam) :
    let x : EuclideanSpace ℝ (Fin 3) :=
      (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![x₀ 0 + lam, (x₀ 1 + x₀ 2) / 2, (x₀ 1 + x₀ 2) / 2]
    threeSpeciesReversibleSys.IsPositiveEquilibrium x ∧
      x ∈ threeSpeciesReversibleSys.stoichiometricCompatibilityClass (x₀ + lam • eUnit 0) ∧
      ∀ y : EuclideanSpace ℝ (Fin 3), threeSpeciesReversibleSys.IsPositiveEquilibrium y →
        y ∈ threeSpeciesReversibleSys.stoichiometricCompatibilityClass (x₀ + lam • eUnit 0) →
        y = x := by
  intro x
  have hx_pos : ∀ k, 0 < x k := by
    intro k
    fin_cases k <;> dsimp [x] <;> linarith [hx₀ 0, hx₀ 1, hx₀ 2]
  have hx_rhs : threeSpeciesReversibleCRN.massActionRHS (fun _ ↦ 1) x = 0 := by
    ext k
    fin_cases k
    · simp [threeSpeciesReversibleCRN_massActionRHS_zero]
    · simp [threeSpeciesReversibleCRN_massActionRHS_one, x]
    · simp [threeSpeciesReversibleCRN_massActionRHS_two, x]
  have hx_eq : threeSpeciesReversibleSys.IsPositiveEquilibrium x := by
    rw [threeSpeciesReversibleSys_def,
      ChemicalReactionNetwork.isPositiveEquilibrium_toRationalReactionSystem_iff]
    exact ⟨hx_pos, hx_rhs⟩
  have hmem_rxn : (![0, 1, 0], ![0, 0, 1]) ∈ threeSpeciesReversibleCRN.reactions := by
    simp [threeSpeciesReversibleCRN]
  have hx_mem :
      x ∈ threeSpeciesReversibleSys.stoichiometricCompatibilityClass (x₀ + lam • eUnit 0) := by
    rw [threeSpeciesReversibleSys_def,
      ChemicalReactionNetwork.toRationalReactionSystem_stoichiometricCompatibilityClass,
      ChemicalReactionNetwork.mem_stoichiometricCompatibilityClass_iff]
    have hdiff : x - (x₀ + lam • eUnit 0) =
        ((x₀ 1 - x₀ 2) / 2) • reactionVector (![0, 1, 0], ![0, 0, 1]) := by
      ext k
      fin_cases k <;> dsimp [x] <;> simp <;> ring
    rw [hdiff]
    exact Submodule.smul_mem _ _
      (threeSpeciesReversibleCRN.reactionVector_mem_stoichiometricSubspace hmem_rxn)
  refine ⟨hx_eq, hx_mem, fun y hy_eq hy_mem ↦ ?_⟩
  rw [threeSpeciesReversibleSys_def,
    ChemicalReactionNetwork.isPositiveEquilibrium_toRationalReactionSystem_iff] at hy_eq
  have hy12 : y 1 = y 2 := by
    have h1 := congr_arg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) hy_eq.2
    rw [threeSpeciesReversibleCRN_massActionRHS_one] at h1
    simp only [PiLp.zero_apply] at h1
    linarith
  have hy0 : y 0 = x₀ 0 + lam := by
    have hcons0 := inner_eq_of_mem_stoichiometricCompatibilityClass
      eUnit_zero_isConservationLaw_threeSpecies hy_mem
    have he0 : ⟪eUnit (0 : Fin 3), eUnit (0 : Fin 3)⟫_ℝ = 1 := by
      rw [inner_eUnit_left]
      simp
    rw [inner_add_right, inner_smul_right, inner_eUnit_left, inner_eUnit_left, he0,
      mul_one] at hcons0
    exact hcons0
  have hy_sum : y 1 + y 2 = x₀ 1 + x₀ 2 := by
    have hconsα := inner_eq_of_mem_stoichiometricCompatibilityClass
      threeSpeciesReversibleSys_isPositiveConservationLaw.1 hy_mem
    rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_three, Fin.sum_univ_three] at hconsα
    simpa [add_comm, add_left_comm, add_assoc] using hconsα
  ext k
  fin_cases k
  · simp [x, hy0]
  · simp [x]; linarith
  · simp [x]; linarith

/-- `threeSpeciesReversibleSys` has well-defined dose-response curves for input `0` (`X₁`). -/
theorem threeSpeciesReversibleSys_hasWellDefinedDoseResponse :
    threeSpeciesReversibleSys.HasWellDefinedDoseResponse 0 := by
  rw [RationalReactionSystem.hasWellDefinedDoseResponse_iff]
  intro x₀ hx₀
  rw [RationalReactionSystem.hasWellDefinedDoseResponseAt_iff]
  refine ⟨0, fun lam hlam ↦ ?_⟩
  obtain ⟨hx_eq, hx_mem, huniq⟩ := threeSpeciesReversibleSys_unique_posEquilibrium hx₀ hlam
  exact ⟨_, ⟨hx_eq, hx_mem⟩, fun y hy ↦ huniq y hy.1 hy.2⟩

private lemma threeSpeciesReversibleSys_doseResponseCurve_eq
    {x₀ : EuclideanSpace ℝ (Fin 3)} (hx₀ : ∀ k, 0 < x₀ k) {lam : ℝ} (hlam : 0 < lam)
    {j : Fin 3} (hj : j ∈ ({1, 2} : Finset (Fin 3))) :
    threeSpeciesReversibleSys.doseResponseCurve 0 j x₀ lam = (x₀ 1 + x₀ 2) / 2 := by
  obtain ⟨hx_eq, hx_mem, huniq⟩ := threeSpeciesReversibleSys_unique_posEquilibrium hx₀ hlam
  rw [threeSpeciesReversibleSys.doseResponseCurve_eq_of_unique hx_eq hx_mem huniq]
  rcases Finset.mem_insert.mp hj with rfl | hj2
  · rfl
  · rw [Finset.mem_singleton] at hj2
    rcases hj2 with rfl
    rfl

/-- Neither species in the support `{1, 2}` of `threeSpeciesConservationLaw` admits uniform
asymptotic ACR with respect to input `0` (`X₁`), because the limiting steady-state value
`(x₀ 1 + x₀ 2) / 2` depends on the baseline state `x₀`. -/
theorem threeSpeciesReversibleSys_not_admitsUniformAACR :
    ∀ j ∈ conservationSupport threeSpeciesConservationLaw,
      ¬ threeSpeciesReversibleSys.AdmitsUniformAACR 0 j := by
  rw [conservationSupport_threeSpecies]
  intro j hj hadm
  rw [RationalReactionSystem.admitsUniformAACR_iff] at hadm
  obtain ⟨_, a, _, ha_lim⟩ := hadm
  let x₀₁ : EuclideanSpace ℝ (Fin 3) := (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![1, 1, 1]
  let x₀₂ : EuclideanSpace ℝ (Fin 3) := (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![1, 2, 2]
  have hx₀₁ : ∀ k, 0 < x₀₁ k := by intro k; fin_cases k <;> dsimp [x₀₁] <;> norm_num
  have hx₀₂ : ∀ k, 0 < x₀₂ k := by intro k; fin_cases k <;> dsimp [x₀₂] <;> norm_num
  have hlim₁ : Filter.Tendsto (threeSpeciesReversibleSys.doseResponseCurve 0 j x₀₁)
      Filter.atTop (nhds 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with lam hlam
    rw [threeSpeciesReversibleSys_doseResponseCurve_eq hx₀₁ hlam hj]
    norm_num [x₀₁]
  have hlim₂ : Filter.Tendsto (threeSpeciesReversibleSys.doseResponseCurve 0 j x₀₂)
      Filter.atTop (nhds 2) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with lam hlam
    rw [threeSpeciesReversibleSys_doseResponseCurve_eq hx₀₂ hlam hj]
    norm_num [x₀₂]
  have h1a : (1 : ℝ) = a := tendsto_nhds_unique hlim₁ (ha_lim x₀₁ hx₀₁)
  have h2a : (2 : ℝ) = a := tendsto_nhds_unique hlim₂ (ha_lim x₀₂ hx₀₂)
  linarith

/-- Every species in the support `{1, 2}` of `threeSpeciesConservationLaw` admits pointwise
asymptotic ACR (`AdmitsPointwiseAACR`), with baseline-dependent limit `(x₀ 1 + x₀ 2) / 2`. -/
theorem threeSpeciesReversibleSys_admitsPointwiseAACR :
    ∀ j ∈ conservationSupport threeSpeciesConservationLaw,
      threeSpeciesReversibleSys.AdmitsPointwiseAACR 0 j := by
  rw [conservationSupport_threeSpecies]
  intro j hj
  rw [RationalReactionSystem.admitsPointwiseAACR_iff]
  refine ⟨threeSpeciesReversibleSys_hasWellDefinedDoseResponse, fun x₀ hx₀ ↦ ?_⟩
  refine ⟨(x₀ 1 + x₀ 2) / 2, by linarith [hx₀ 1, hx₀ 2], ?_⟩
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with lam hlam
  exact (threeSpeciesReversibleSys_doseResponseCurve_eq hx₀ hlam hj).symm

/-- Counterexample 1: `threeSpeciesReversibleSys` has well-defined dose-response curves for input
`0` and a positive conservation law `α = (0, 1, 1)` supported on `{1, 2}`, yet no species
`j ∈ conservationSupport α` satisfies `AdmitsUniformAACR`. -/
theorem counterexample_uniformAACR_threeSpeciesCRN :
    threeSpeciesReversibleSys.HasWellDefinedDoseResponse 0 ∧
      threeSpeciesReversibleSys.IsPositiveConservationLaw threeSpeciesConservationLaw ∧
      (0 : Fin 3) ∉ conservationSupport threeSpeciesConservationLaw ∧
      ∀ j ∈ conservationSupport threeSpeciesConservationLaw,
        ¬ threeSpeciesReversibleSys.AdmitsUniformAACR 0 j :=
  ⟨threeSpeciesReversibleSys_hasWellDefinedDoseResponse,
    threeSpeciesReversibleSys_isPositiveConservationLaw,
    zero_notMem_conservationSupport_threeSpecies,
    threeSpeciesReversibleSys_not_admitsUniformAACR⟩

/-! ### 2. Counterexample 2: Baseline-dependent selection of the surviving species -/

/-- Four-species mass-action reaction network demonstrating that the surviving species in a
positive conservation law can switch depending on the baseline state `x₀`. -/
def fourSpeciesSwitchingCRN : ChemicalReactionNetwork 4 where
  complexes :=
    {![1, 1, 1, 1], ![2, 0, 1, 1], ![2, 1, 1, 0], ![1, 2, 1, 0], ![0, 3, 1, 0],
     ![0, 1, 0, 0], ![1, 0, 0, 0]}
  reactions :=
    {(![1, 1, 1, 1], ![2, 0, 1, 1]),
     (![2, 1, 1, 0], ![1, 2, 1, 0]),
     (![1, 2, 1, 0], ![0, 3, 1, 0]),
     (![0, 1, 0, 0], ![1, 0, 0, 0]),
     (![1, 0, 0, 0], ![0, 1, 0, 0])}
  mem_complexes_source := by decide
  mem_complexes_target := by decide
  loopless := by decide

/-- Rational reaction system induced by `fourSpeciesSwitchingCRN` with unit rate constants. -/
noncomputable def fourSpeciesSwitchingSys : RationalReactionSystem 4 :=
  fourSpeciesSwitchingCRN.toRationalReactionSystem (fun _ ↦ 1)

theorem fourSpeciesSwitchingSys_def :
    fourSpeciesSwitchingSys =
      fourSpeciesSwitchingCRN.toRationalReactionSystem (fun _ ↦ 1) := rfl

/-- Conservation-law vector `(1, 1, 0, 0)` corresponding to `X₁ + X₂`. -/
noncomputable def fourSpeciesConservationLaw : EuclideanSpace ℝ (Fin 4) :=
  (WithLp.equiv 2 (Fin 4 → ℝ)).symm ![1, 1, 0, 0]

theorem fourSpeciesConservationLaw_def :
    fourSpeciesConservationLaw = (WithLp.equiv 2 (Fin 4 → ℝ)).symm ![1, 1, 0, 0] := rfl

@[simp]
theorem fourSpeciesConservationLaw_apply (k : Fin 4) :
    fourSpeciesConservationLaw k = (![1, 1, 0, 0] : Fin 4 → ℝ) k := rfl

private lemma fourSpeciesSwitchingCRN_massActionRHS_apply
    (x : EuclideanSpace ℝ (Fin 4)) (k : Fin 4) :
    fourSpeciesSwitchingCRN.massActionRHS (fun _ ↦ 1) x k =
      ∑ e ∈ ({(![1, 1, 1, 1], ![2, 0, 1, 1]),
          (![2, 1, 1, 0], ![1, 2, 1, 0]),
          (![1, 2, 1, 0], ![0, 3, 1, 0]),
          (![0, 1, 0, 0], ![1, 0, 0, 0]),
          (![1, 0, 0, 0], ![0, 1, 0, 0])} : Finset ((Fin 4 → ℕ) × (Fin 4 → ℕ))),
        monomialRate e.1 x * ((e.2 k : ℝ) - (e.1 k : ℝ)) := by
  rw [ChemicalReactionNetwork.massActionRHS_apply]
  simp [fourSpeciesSwitchingCRN]

private lemma sum_fourSpeciesSwitching_reactions
    (f : (Fin 4 → ℕ) × (Fin 4 → ℕ) → ℝ) :
    (∑ e ∈ ({(![1, 1, 1, 1], ![2, 0, 1, 1]),
        (![2, 1, 1, 0], ![1, 2, 1, 0]),
        (![1, 2, 1, 0], ![0, 3, 1, 0]),
        (![0, 1, 0, 0], ![1, 0, 0, 0]),
        (![1, 0, 0, 0], ![0, 1, 0, 0])} : Finset ((Fin 4 → ℕ) × (Fin 4 → ℕ))), f e) =
      f (![1, 1, 1, 1], ![2, 0, 1, 1]) + f (![2, 1, 1, 0], ![1, 2, 1, 0]) +
        f (![1, 2, 1, 0], ![0, 3, 1, 0]) + f (![0, 1, 0, 0], ![1, 0, 0, 0]) +
        f (![1, 0, 0, 0], ![0, 1, 0, 0]) := by
  have h1 : (![1, 1, 1, 1], ![2, 0, 1, 1]) ∉
      ({(![2, 1, 1, 0], ![1, 2, 1, 0]), (![1, 2, 1, 0], ![0, 3, 1, 0]),
        (![0, 1, 0, 0], ![1, 0, 0, 0]), (![1, 0, 0, 0], ![0, 1, 0, 0])} :
        Finset ((Fin 4 → ℕ) × (Fin 4 → ℕ))) := by decide
  have h2 : (![2, 1, 1, 0], ![1, 2, 1, 0]) ∉
      ({(![1, 2, 1, 0], ![0, 3, 1, 0]), (![0, 1, 0, 0], ![1, 0, 0, 0]),
        (![1, 0, 0, 0], ![0, 1, 0, 0])} :
        Finset ((Fin 4 → ℕ) × (Fin 4 → ℕ))) := by decide
  have h3 : (![1, 2, 1, 0], ![0, 3, 1, 0]) ∉
      ({(![0, 1, 0, 0], ![1, 0, 0, 0]), (![1, 0, 0, 0], ![0, 1, 0, 0])} :
        Finset ((Fin 4 → ℕ) × (Fin 4 → ℕ))) := by decide
  have h4 : (![0, 1, 0, 0], ![1, 0, 0, 0]) ∉
      ({(![1, 0, 0, 0], ![0, 1, 0, 0])} :
        Finset ((Fin 4 → ℕ) × (Fin 4 → ℕ))) := by decide
  rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_insert h3,
    Finset.sum_insert h4, Finset.sum_singleton]
  ring

private lemma fourSpeciesSwitchingCRN_massActionRHS_zero (x : EuclideanSpace ℝ (Fin 4)) :
    fourSpeciesSwitchingCRN.massActionRHS (fun _ ↦ 1) x 0 =
      x 0 * x 1 * x 2 * (x 3 - (x 0 + x 1)) + (x 1 - x 0) := by
  rw [fourSpeciesSwitchingCRN_massActionRHS_apply, sum_fourSpeciesSwitching_reactions]
  simp [monomialRate_def, Fin.prod_univ_four]
  ring

private lemma fourSpeciesSwitchingCRN_massActionRHS_one (x : EuclideanSpace ℝ (Fin 4)) :
    fourSpeciesSwitchingCRN.massActionRHS (fun _ ↦ 1) x 1 =
      -(x 0 * x 1 * x 2 * (x 3 - (x 0 + x 1)) + (x 1 - x 0)) := by
  rw [fourSpeciesSwitchingCRN_massActionRHS_apply, sum_fourSpeciesSwitching_reactions]
  simp [monomialRate_def, Fin.prod_univ_four]
  ring

private lemma fourSpeciesSwitchingCRN_massActionRHS_two (x : EuclideanSpace ℝ (Fin 4)) :
    fourSpeciesSwitchingCRN.massActionRHS (fun _ ↦ 1) x 2 = 0 := by
  rw [fourSpeciesSwitchingCRN_massActionRHS_apply, sum_fourSpeciesSwitching_reactions]
  simp [monomialRate_def, Fin.prod_univ_four]

private lemma fourSpeciesSwitchingCRN_massActionRHS_three (x : EuclideanSpace ℝ (Fin 4)) :
    fourSpeciesSwitchingCRN.massActionRHS (fun _ ↦ 1) x 3 = 0 := by
  rw [fourSpeciesSwitchingCRN_massActionRHS_apply, sum_fourSpeciesSwitching_reactions]
  simp [monomialRate_def, Fin.prod_univ_four]

/-- `fourSpeciesConservationLaw` is a positive conservation law of `fourSpeciesSwitchingSys`. -/
theorem fourSpeciesSwitchingSys_isPositiveConservationLaw :
    fourSpeciesSwitchingSys.IsPositiveConservationLaw fourSpeciesConservationLaw := by
  rw [fourSpeciesSwitchingSys_def, RationalReactionSystem.isPositiveConservationLaw_iff,
    ChemicalReactionNetwork.isConservationLaw_toRationalReactionSystem_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro e he
    have he' : e ∈ ({(![1, 1, 1, 1], ![2, 0, 1, 1]),
        (![2, 1, 1, 0], ![1, 2, 1, 0]),
        (![1, 2, 1, 0], ![0, 3, 1, 0]),
        (![0, 1, 0, 0], ![1, 0, 0, 0]),
        (![1, 0, 0, 0], ![0, 1, 0, 0])} : Finset ((Fin 4 → ℕ) × (Fin 4 → ℕ))) := he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he'
    rcases he' with rfl | rfl | rfl | rfl | rfl <;>
      simp [PiLp.inner_apply, Fin.sum_univ_four] <;> norm_num
  · intro k
    fin_cases k <;> norm_num
  · intro hzero
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 4) ↦ v 0) hzero
    norm_num at h0

/-- Species `2` (`X₃`) does not lie in the support of `fourSpeciesConservationLaw`. -/
theorem two_notMem_conservationSupport_fourSpecies :
    (2 : Fin 4) ∉ conservationSupport fourSpeciesConservationLaw := by
  rw [mem_conservationSupport_iff]
  norm_num

/-- The support of `fourSpeciesConservationLaw` is `{0, 1}`. -/
theorem conservationSupport_fourSpecies :
    conservationSupport fourSpeciesConservationLaw = {0, 1} := by
  ext k
  fin_cases k <;> simp [mem_conservationSupport_iff]

private lemma eUnit_isConservationLaw_fourSpecies {m : Fin 4} (hm : m = 2 ∨ m = 3) :
    fourSpeciesSwitchingSys.IsConservationLaw (eUnit m) := by
  rw [fourSpeciesSwitchingSys_def,
    ChemicalReactionNetwork.isConservationLaw_toRationalReactionSystem_iff]
  intro e he
  have he' : e ∈ ({(![1, 1, 1, 1], ![2, 0, 1, 1]),
      (![2, 1, 1, 0], ![1, 2, 1, 0]),
      (![1, 2, 1, 0], ![0, 3, 1, 0]),
      (![0, 1, 0, 0], ![1, 0, 0, 0]),
      (![1, 0, 0, 0], ![0, 1, 0, 0])} : Finset ((Fin 4 → ℕ) × (Fin 4 → ℕ))) := he
  simp only [Finset.mem_insert, Finset.mem_singleton] at he'
  rcases hm with rfl | rfl <;>
    rcases he' with rfl | rfl | rfl | rfl | rfl <;>
    simp [PiLp.inner_apply]

private def switchingPoly (K T x : ℝ) : ℝ :=
  K * x * (T - x) + (T - 2 * x)

private lemma existsUnique_Ioo_switchingPoly {K T : ℝ} (hT : 0 < T) :
    ∃! x : ℝ, x ∈ Set.Ioo 0 T ∧ switchingPoly K T x = 0 := by
  by_cases hK0 : K = 0
  · subst hK0
    refine ⟨T / 2, ⟨⟨by linarith, by linarith⟩, by simp [switchingPoly]; ring⟩, ?_⟩
    rintro y ⟨_, hy⟩
    simp only [switchingPoly, zero_mul, zero_add] at hy
    linarith
  · let s : ℝ := Real.sqrt ((K * T) ^ 2 + 4)
    have hsq_pos : 0 < (K * T) ^ 2 + 4 := by positivity
    have hs_pos : 0 < s := Real.sqrt_pos.mpr hsq_pos
    have hs_sq : s ^ 2 = (K * T) ^ 2 + 4 := Real.sq_sqrt hsq_pos.le
    let r₁ : ℝ := (K * T - 2 + s) / (2 * K)
    let r₂ : ℝ := (K * T - 2 - s) / (2 * K)
    have hfac : ∀ x : ℝ, switchingPoly K T x = -K * (x - r₁) * (x - r₂) := by
      intro x
      dsimp [switchingPoly, r₁, r₂]
      field_simp
      linear_combination -hs_sq
    have hprod : r₁ * r₂ = -T / K := by
      dsimp [r₁, r₂]
      field_simp
      linear_combination -hs_sq
    have hTprod : (T - r₁) * (T - r₂) = T / K := by
      dsimp [r₁, r₂]
      field_simp
      linear_combination -hs_sq
    have hdiff : r₁ - r₂ = s / K := by
      dsimp [r₁, r₂]
      field_simp
      ring
    have hr₁_root : switchingPoly K T r₁ = 0 := by
      rw [hfac r₁]
      ring
    rcases lt_or_gt_of_ne hK0 with hKneg | hKpos
    · have hr12 : r₁ < r₂ := by
        have hlt : s / K < 0 := div_neg_of_pos_of_neg hs_pos hKneg
        linarith
      have hTprod_neg : (T - r₁) * (T - r₂) < 0 := by
        rw [hTprod]
        exact div_neg_of_pos_of_neg hT hKneg
      have hr₁_lt_T : r₁ < T := by
        by_contra hge
        push Not at hge
        have h1 : T - r₁ ≤ 0 := sub_nonpos.mpr hge
        have h2 : T - r₂ ≤ 0 := by linarith
        have hmul : 0 ≤ (T - r₁) * (T - r₂) := mul_nonneg_of_nonpos_of_nonpos h1 h2
        linarith
      have hT_lt_r₂ : T < r₂ := by
        by_contra hle
        push Not at hle
        have h1 : 0 < T - r₁ := sub_pos.mpr hr₁_lt_T
        have h2 : 0 ≤ T - r₂ := sub_nonneg.mpr hle
        have hmul : 0 ≤ (T - r₁) * (T - r₂) := mul_nonneg h1.le h2
        linarith
      have hr₂_pos : 0 < r₂ := lt_trans hT hT_lt_r₂
      have hr₁_pos : 0 < r₁ := by
        have hprod_pos : 0 < r₁ * r₂ := by
          rw [hprod]
          exact div_pos_of_neg_of_neg (neg_neg_of_pos hT) hKneg
        exact pos_of_mul_pos_left hprod_pos hr₂_pos.le
      refine ⟨r₁, ⟨⟨hr₁_pos, hr₁_lt_T⟩, hr₁_root⟩, ?_⟩
      rintro y ⟨⟨_, hyT⟩, hy_root⟩
      rw [hfac y, mul_eq_zero, mul_eq_zero, neg_eq_zero, sub_eq_zero, sub_eq_zero] at hy_root
      rcases hy_root with (hk0 | hy_eq) | hy_eq
      · exact False.elim (hK0 hk0)
      · exact hy_eq
      · rw [hy_eq] at hyT
        exact False.elim (lt_irrefl r₂ (lt_trans hyT hT_lt_r₂))
    · have hr21 : r₂ < r₁ := by
        have hgt : 0 < s / K := div_pos hs_pos hKpos
        linarith
      have hprod_neg : r₁ * r₂ < 0 := by
        rw [hprod]
        exact div_neg_of_neg_of_pos (neg_neg_of_pos hT) hKpos
      have hr₁_pos : 0 < r₁ := by
        by_contra hle
        push Not at hle
        have h2 : r₂ ≤ 0 := by linarith
        have hmul : 0 ≤ r₁ * r₂ := mul_nonneg_of_nonpos_of_nonpos hle h2
        linarith
      have hr₂_neg : r₂ < 0 := by
        by_contra hge
        push Not at hge
        have hmul : 0 ≤ r₁ * r₂ := mul_nonneg hr₁_pos.le hge
        linarith
      have hT_sub_r₂ : 0 < T - r₂ := by linarith
      have hTprod_pos : 0 < (T - r₁) * (T - r₂) := by
        rw [hTprod]
        exact div_pos hT hKpos
      have hr₁_lt_T : r₁ < T := by
        have h1 : 0 < T - r₁ := pos_of_mul_pos_left hTprod_pos hT_sub_r₂.le
        linarith
      refine ⟨r₁, ⟨⟨hr₁_pos, hr₁_lt_T⟩, hr₁_root⟩, ?_⟩
      rintro y ⟨⟨hy0, _⟩, hy_root⟩
      rw [hfac y, mul_eq_zero, mul_eq_zero, neg_eq_zero, sub_eq_zero, sub_eq_zero] at hy_root
      rcases hy_root with (hk0 | hy_eq) | hy_eq
      · exact False.elim (hK0 hk0)
      · exact hy_eq
      · rw [hy_eq] at hy0
        exact False.elim (lt_irrefl r₂ (lt_trans hr₂_neg hy0))

private lemma fourSpeciesSwitchingSys_mem_compatibilityClass_iff
    (x₀ : EuclideanSpace ℝ (Fin 4)) (lam : ℝ) (y : EuclideanSpace ℝ (Fin 4)) :
    y ∈ fourSpeciesSwitchingSys.stoichiometricCompatibilityClass (x₀ + lam • eUnit 2) ↔
      y 0 + y 1 = x₀ 0 + x₀ 1 ∧ y 2 = x₀ 2 + lam ∧ y 3 = x₀ 3 := by
  constructor
  · intro hymem
    have hconsα := inner_eq_of_mem_stoichiometricCompatibilityClass
      fourSpeciesSwitchingSys_isPositiveConservationLaw.1 hymem
    have hcons2 := inner_eq_of_mem_stoichiometricCompatibilityClass
      (eUnit_isConservationLaw_fourSpecies (m := 2) (Or.inl rfl)) hymem
    have hcons3 := inner_eq_of_mem_stoichiometricCompatibilityClass
      (eUnit_isConservationLaw_fourSpecies (m := 3) (Or.inr rfl)) hymem
    refine ⟨?_, ?_, ?_⟩
    · rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_four, Fin.sum_univ_four] at hconsα
      simpa [add_comm, add_left_comm, add_assoc] using hconsα
    · have he2 : ⟪eUnit (2 : Fin 4), eUnit (2 : Fin 4)⟫_ℝ = 1 := by
        rw [inner_eUnit_left]
        simp
      rw [inner_add_right, inner_smul_right, inner_eUnit_left, inner_eUnit_left, he2,
        mul_one] at hcons2
      exact hcons2
    · rw [inner_add_right, inner_smul_right, inner_eUnit_left, inner_eUnit_left] at hcons3
      simpa using hcons3
  · rintro ⟨h01, h2, h3⟩
    rw [fourSpeciesSwitchingSys_def,
      ChemicalReactionNetwork.toRationalReactionSystem_stoichiometricCompatibilityClass,
      ChemicalReactionNetwork.mem_stoichiometricCompatibilityClass_iff]
    have hrxn1 : (![1, 1, 1, 1], ![2, 0, 1, 1]) ∈ fourSpeciesSwitchingCRN.reactions := by
      simp [fourSpeciesSwitchingCRN]
    have hdiff : y - (x₀ + lam • eUnit 2) =
        (y 0 - x₀ 0) • reactionVector (![1, 1, 1, 1], ![2, 0, 1, 1]) := by
      ext k
      fin_cases k
      · simp; ring
      · simp; linarith
      · simp [h2]
      · simp [h3]
    rw [hdiff]
    exact Submodule.smul_mem _ _
      (fourSpeciesSwitchingCRN.reactionVector_mem_stoichiometricSubspace hrxn1)

private lemma fourSpeciesSwitchingSys_posEquilibrium_iff
    {x₀ : EuclideanSpace ℝ (Fin 4)} (hx₀ : ∀ k, 0 < x₀ k) {lam : ℝ} (hlam : 0 < lam)
    (y : EuclideanSpace ℝ (Fin 4)) :
    (fourSpeciesSwitchingSys.IsPositiveEquilibrium y ∧
        y ∈ fourSpeciesSwitchingSys.stoichiometricCompatibilityClass (x₀ + lam • eUnit 2)) ↔
      (y 0 ∈ Set.Ioo 0 (x₀ 0 + x₀ 1) ∧
        switchingPoly ((x₀ 2 + lam) * (x₀ 3 - (x₀ 0 + x₀ 1))) (x₀ 0 + x₀ 1) (y 0) = 0 ∧
        y 1 = (x₀ 0 + x₀ 1) - y 0 ∧ y 2 = x₀ 2 + lam ∧ y 3 = x₀ 3) := by
  rw [fourSpeciesSwitchingSys_def,
    ChemicalReactionNetwork.isPositiveEquilibrium_toRationalReactionSystem_iff,
    ← fourSpeciesSwitchingSys_def, fourSpeciesSwitchingSys_mem_compatibilityClass_iff]
  constructor
  · rintro ⟨⟨hy_pos, hy_rhs⟩, h01, h2, h3⟩
    have hy1 : y 1 = (x₀ 0 + x₀ 1) - y 0 := by linarith
    have hy0_lt : y 0 < x₀ 0 + x₀ 1 := by linarith [hy_pos 1]
    have hrhs0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 4) ↦ v 0) hy_rhs
    rw [fourSpeciesSwitchingCRN_massActionRHS_zero, h01, h2, h3, hy1] at hrhs0
    simp only [PiLp.zero_apply] at hrhs0
    refine ⟨⟨hy_pos 0, hy0_lt⟩, ?_, hy1, h2, h3⟩
    dsimp [switchingPoly]
    linear_combination hrhs0
  · rintro ⟨⟨hy0_pos, hy0_lt⟩, hpoly, hy1, h2, h3⟩
    have h01 : y 0 + y 1 = x₀ 0 + x₀ 1 := by linarith
    have hy_pos : ∀ k, 0 < y k := by
      intro k
      fin_cases k
      · exact hy0_pos
      · dsimp; linarith
      · dsimp; linarith [hx₀ 2]
      · dsimp; linarith [hx₀ 3]
    have hrhs0 : fourSpeciesSwitchingCRN.massActionRHS (fun _ ↦ 1) y 0 = 0 := by
      rw [fourSpeciesSwitchingCRN_massActionRHS_zero, h01, h2, h3, hy1]
      dsimp [switchingPoly] at hpoly
      linear_combination hpoly
    have hy_rhs : fourSpeciesSwitchingCRN.massActionRHS (fun _ ↦ 1) y = 0 := by
      ext k
      fin_cases k
      · exact hrhs0
      · dsimp
        rw [fourSpeciesSwitchingCRN_massActionRHS_one, ← fourSpeciesSwitchingCRN_massActionRHS_zero,
          hrhs0, neg_zero]
      · exact fourSpeciesSwitchingCRN_massActionRHS_two y
      · exact fourSpeciesSwitchingCRN_massActionRHS_three y
    exact ⟨⟨hy_pos, hy_rhs⟩, h01, h2, h3⟩

private lemma fourSpeciesSwitchingSys_unique_posEquilibrium
    {x₀ : EuclideanSpace ℝ (Fin 4)} (hx₀ : ∀ k, 0 < x₀ k) {lam : ℝ} (hlam : 0 < lam) :
    ∃! x : EuclideanSpace ℝ (Fin 4),
      fourSpeciesSwitchingSys.IsPositiveEquilibrium x ∧
        x ∈ fourSpeciesSwitchingSys.stoichiometricCompatibilityClass (x₀ + lam • eUnit 2) := by
  have hT : 0 < x₀ 0 + x₀ 1 := add_pos (hx₀ 0) (hx₀ 1)
  obtain ⟨u, ⟨hu_mem, hu_root⟩, hu_uniq⟩ :=
    existsUnique_Ioo_switchingPoly (K := (x₀ 2 + lam) * (x₀ 3 - (x₀ 0 + x₀ 1))) hT
  let x : EuclideanSpace ℝ (Fin 4) :=
    (WithLp.equiv 2 (Fin 4 → ℝ)).symm ![u, (x₀ 0 + x₀ 1) - u, x₀ 2 + lam, x₀ 3]
  have hx_spec :
      fourSpeciesSwitchingSys.IsPositiveEquilibrium x ∧
        x ∈ fourSpeciesSwitchingSys.stoichiometricCompatibilityClass (x₀ + lam • eUnit 2) := by
    rw [fourSpeciesSwitchingSys_posEquilibrium_iff hx₀ hlam]
    exact ⟨hu_mem, hu_root, rfl, rfl, rfl⟩
  refine ⟨x, hx_spec, fun y hy ↦ ?_⟩
  dsimp only at hy
  rw [fourSpeciesSwitchingSys_posEquilibrium_iff hx₀ hlam] at hy
  rcases hy with ⟨hy0_mem, hy0_root, hy1, hy2, hy3⟩
  have hy0_eq : y 0 = u := hu_uniq (y 0) ⟨hy0_mem, hy0_root⟩
  ext k
  fin_cases k
  · simp [x, hy0_eq]
  · simp [x, hy1, hy0_eq]
  · simp [x, hy2]
  · simp [x, hy3]

/-- `fourSpeciesSwitchingSys` has well-defined dose-response curves for input `2` (`X₃`). -/
theorem fourSpeciesSwitchingSys_hasWellDefinedDoseResponse :
    fourSpeciesSwitchingSys.HasWellDefinedDoseResponse 2 := by
  rw [RationalReactionSystem.hasWellDefinedDoseResponse_iff]
  intro x₀ hx₀
  rw [RationalReactionSystem.hasWellDefinedDoseResponseAt_iff]
  exact ⟨0, fun lam hlam ↦ fourSpeciesSwitchingSys_unique_posEquilibrium hx₀ hlam⟩

private lemma fourSpeciesSwitchingSys_doseResponseCurve_spec
    {x₀ : EuclideanSpace ℝ (Fin 4)} (hx₀ : ∀ k, 0 < x₀ k) {lam : ℝ} (hlam : 0 < lam) :
    let u := fourSpeciesSwitchingSys.doseResponseCurve 2 0 x₀ lam
    u ∈ Set.Ioo 0 (x₀ 0 + x₀ 1) ∧
      switchingPoly ((x₀ 2 + lam) * (x₀ 3 - (x₀ 0 + x₀ 1))) (x₀ 0 + x₀ 1) u = 0 ∧
      fourSpeciesSwitchingSys.doseResponseCurve 2 1 x₀ lam = (x₀ 0 + x₀ 1) - u := by
  have huniq := fourSpeciesSwitchingSys_unique_posEquilibrium hx₀ hlam
  have hspec := fourSpeciesSwitchingSys.doseResponseVec_spec_of_exists huniq.exists
  rw [fourSpeciesSwitchingSys_posEquilibrium_iff hx₀ hlam] at hspec
  exact ⟨hspec.1, hspec.2.1, hspec.2.2.1⟩

private lemma tendsto_two_div_one_add :
    Filter.Tendsto (fun lam : ℝ ↦ 2 / (1 + lam)) Filter.atTop (nhds 0) :=
  tendsto_const_nhds.div_atTop (tendsto_const_nhds.add_atTop tendsto_id)

/-- At baseline state `(1, 1, 1, 3)`, species `0` (`X₁`) converges to `2` and species `1` (`X₂`)
converges to `0` as `lam → ∞`, so species `1` does not admit aACR there. -/
theorem fourSpeciesSwitchingSys_tendsto_x₀₁ :
    let x₀₁ : EuclideanSpace ℝ (Fin 4) := (WithLp.equiv 2 (Fin 4 → ℝ)).symm ![1, 1, 1, 3]
    Filter.Tendsto (fourSpeciesSwitchingSys.doseResponseCurve 2 0 x₀₁) Filter.atTop (nhds 2) ∧
      Filter.Tendsto (fourSpeciesSwitchingSys.doseResponseCurve 2 1 x₀₁) Filter.atTop (nhds 0) ∧
      fourSpeciesSwitchingSys.AdmitsAACRAt 2 0 x₀₁ ∧
      ¬ fourSpeciesSwitchingSys.AdmitsAACRAt 2 1 x₀₁ := by
  intro x₀₁
  have hx₀₁ : ∀ k, 0 < x₀₁ k := by intro k; fin_cases k <;> dsimp [x₀₁] <;> norm_num
  have hbound : ∀ᶠ lam : ℝ in Filter.atTop,
      0 ≤ 2 - fourSpeciesSwitchingSys.doseResponseCurve 2 0 x₀₁ lam ∧
        2 - fourSpeciesSwitchingSys.doseResponseCurve 2 0 x₀₁ lam ≤ 2 / (1 + lam) := by
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with lam hlam
    obtain ⟨⟨hu_pos, hu_lt⟩, hpoly, _⟩ :=
      fourSpeciesSwitchingSys_doseResponseCurve_spec hx₀₁ hlam
    set u := fourSpeciesSwitchingSys.doseResponseCurve 2 0 x₀₁ lam
    have hsum : x₀₁ 0 + x₀₁ 1 = 2 := by norm_num [x₀₁]
    have h2 : x₀₁ 2 = 1 := by norm_num [x₀₁]
    have h3 : x₀₁ 3 = 3 := by norm_num [x₀₁]
    rw [hsum] at hu_lt
    rw [hsum, h2, h3] at hpoly
    dsimp [switchingPoly] at hpoly
    have heq : (1 + lam) * u * (2 - u) = 2 * u - 2 := by linarith
    have hlam1 : 0 < 1 + lam := by linarith
    have h2u_pos : 0 < 2 - u := by linarith
    have hprod_pos : 0 < 2 * u - 2 := by
      rw [← heq]
      exact mul_pos (mul_pos hlam1 hu_pos) h2u_pos
    have hu_gt1 : 1 < u := by linarith
    have hden_pos : 0 < (1 + lam) * u := mul_pos hlam1 hu_pos
    have hdiv_eq : 2 - u = (2 * u - 2) / ((1 + lam) * u) := by
      field_simp
      linarith
    refine ⟨h2u_pos.le, ?_⟩
    rw [hdiv_eq, div_le_div_iff₀ hden_pos hlam1]
    nlinarith
  have hdiff_lim : Filter.Tendsto
      (fun lam ↦ 2 - fourSpeciesSwitchingSys.doseResponseCurve 2 0 x₀₁ lam)
      Filter.atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds tendsto_two_div_one_add
      (hbound.mono fun _ h ↦ h.1) (hbound.mono fun _ h ↦ h.2)
  have h0_lim : Filter.Tendsto (fourSpeciesSwitchingSys.doseResponseCurve 2 0 x₀₁)
      Filter.atTop (nhds 2) := by
    have hsub : Filter.Tendsto
        (fun lam ↦ 2 - (2 - fourSpeciesSwitchingSys.doseResponseCurve 2 0 x₀₁ lam))
        Filter.atTop (nhds (2 - 0)) := tendsto_const_nhds.sub hdiff_lim
    simpa using hsub
  have h1_lim : Filter.Tendsto (fourSpeciesSwitchingSys.doseResponseCurve 2 1 x₀₁)
      Filter.atTop (nhds 0) := by
    refine hdiff_lim.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with lam hlam
    have hspec := (fourSpeciesSwitchingSys_doseResponseCurve_spec hx₀₁ hlam).2.2
    have hsum : x₀₁ 0 + x₀₁ 1 = 2 := by norm_num [x₀₁]
    rw [hspec, hsum]
  have hwd := fourSpeciesSwitchingSys_hasWellDefinedDoseResponse x₀₁ hx₀₁
  refine ⟨h0_lim, h1_lim, ⟨hwd, 2, by norm_num, h0_lim⟩, fun hadm ↦ ?_⟩
  exact hadm.not_extinctAt ⟨hwd, h1_lim⟩

/-- At baseline state `(1, 1, 1, 1)`, species `0` (`X₁`) converges to `0` and species `1` (`X₂`)
converges to `2` as `lam → ∞`, so species `0` does not admit aACR there. -/
theorem fourSpeciesSwitchingSys_tendsto_x₀₂ :
    let x₀₂ : EuclideanSpace ℝ (Fin 4) := (WithLp.equiv 2 (Fin 4 → ℝ)).symm ![1, 1, 1, 1]
    Filter.Tendsto (fourSpeciesSwitchingSys.doseResponseCurve 2 0 x₀₂) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fourSpeciesSwitchingSys.doseResponseCurve 2 1 x₀₂) Filter.atTop (nhds 2) ∧
      fourSpeciesSwitchingSys.AdmitsAACRAt 2 1 x₀₂ ∧
      ¬ fourSpeciesSwitchingSys.AdmitsAACRAt 2 0 x₀₂ := by
  intro x₀₂
  have hx₀₂ : ∀ k, 0 < x₀₂ k := by intro k; fin_cases k <;> dsimp [x₀₂] <;> norm_num
  have hbound : ∀ᶠ lam : ℝ in Filter.atTop,
      0 ≤ fourSpeciesSwitchingSys.doseResponseCurve 2 0 x₀₂ lam ∧
        fourSpeciesSwitchingSys.doseResponseCurve 2 0 x₀₂ lam ≤ 2 / (1 + lam) := by
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with lam hlam
    obtain ⟨⟨hu_pos, hu_lt⟩, hpoly, _⟩ :=
      fourSpeciesSwitchingSys_doseResponseCurve_spec hx₀₂ hlam
    set u := fourSpeciesSwitchingSys.doseResponseCurve 2 0 x₀₂ lam
    have hsum : x₀₂ 0 + x₀₂ 1 = 2 := by norm_num [x₀₂]
    have h2 : x₀₂ 2 = 1 := by norm_num [x₀₂]
    have h3 : x₀₂ 3 = 1 := by norm_num [x₀₂]
    rw [hsum] at hu_lt
    rw [hsum, h2, h3] at hpoly
    dsimp [switchingPoly] at hpoly
    have heq : (1 + lam) * u * (2 - u) = 2 - 2 * u := by linarith
    have hlam1 : 0 < 1 + lam := by linarith
    have h2u_pos : 0 < 2 - u := by linarith
    have hnum_pos : 0 < 2 - 2 * u := by
      rw [← heq]
      exact mul_pos (mul_pos hlam1 hu_pos) h2u_pos
    have hu_lt1 : u < 1 := by linarith
    have hden_pos : 0 < (1 + lam) * (2 - u) := mul_pos hlam1 h2u_pos
    have hdiv_eq : u = (2 - 2 * u) / ((1 + lam) * (2 - u)) := by
      field_simp
      linarith
    refine ⟨hu_pos.le, ?_⟩
    rw [hdiv_eq, div_le_div_iff₀ hden_pos hlam1]
    nlinarith
  have h0_lim : Filter.Tendsto (fourSpeciesSwitchingSys.doseResponseCurve 2 0 x₀₂)
      Filter.atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds tendsto_two_div_one_add
      (hbound.mono fun _ h ↦ h.1) (hbound.mono fun _ h ↦ h.2)
  have h1_lim : Filter.Tendsto (fourSpeciesSwitchingSys.doseResponseCurve 2 1 x₀₂)
      Filter.atTop (nhds 2) := by
    have hsub : Filter.Tendsto
        (fun lam ↦ 2 - fourSpeciesSwitchingSys.doseResponseCurve 2 0 x₀₂ lam)
        Filter.atTop (nhds 2) := by
      simpa using tendsto_const_nhds.sub h0_lim
    refine hsub.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with lam hlam
    have hspec := (fourSpeciesSwitchingSys_doseResponseCurve_spec hx₀₂ hlam).2.2
    have hsum : x₀₂ 0 + x₀₂ 1 = 2 := by norm_num [x₀₂]
    rw [hspec, hsum]
  have hwd := fourSpeciesSwitchingSys_hasWellDefinedDoseResponse x₀₂ hx₀₂
  refine ⟨h0_lim, h1_lim, ⟨hwd, 2, by norm_num, h1_lim⟩, fun hadm ↦ ?_⟩
  exact hadm.not_extinctAt ⟨hwd, h0_lim⟩

/-- Neither species in the support `{0, 1}` of `fourSpeciesConservationLaw` admits pointwise
asymptotic ACR across all positive baseline states. -/
theorem fourSpeciesSwitchingSys_not_admitsPointwiseAACR :
    ∀ j ∈ conservationSupport fourSpeciesConservationLaw,
      ¬ fourSpeciesSwitchingSys.AdmitsPointwiseAACR 2 j := by
  rw [conservationSupport_fourSpecies]
  intro j hj hadm
  rcases Finset.mem_insert.mp hj with rfl | hj1
  · let x₀₂ : EuclideanSpace ℝ (Fin 4) := (WithLp.equiv 2 (Fin 4 → ℝ)).symm ![1, 1, 1, 1]
    have hx₀₂ : ∀ k, 0 < x₀₂ k := by intro k; fin_cases k <;> dsimp [x₀₂] <;> norm_num
    exact fourSpeciesSwitchingSys_tendsto_x₀₂.2.2.2 (hadm.admitsAACRAt hx₀₂)
  · rw [Finset.mem_singleton] at hj1
    rcases hj1 with rfl
    let x₀₁ : EuclideanSpace ℝ (Fin 4) := (WithLp.equiv 2 (Fin 4 → ℝ)).symm ![1, 1, 1, 3]
    have hx₀₁ : ∀ k, 0 < x₀₁ k := by intro k; fin_cases k <;> dsimp [x₀₁] <;> norm_num
    exact fourSpeciesSwitchingSys_tendsto_x₀₁.2.2.2 (hadm.admitsAACRAt hx₀₁)

/-- Counterexample 2: `fourSpeciesSwitchingSys` has well-defined dose-response curves for input
`2` and a positive conservation law `α = (1, 1, 0, 0)` supported on `{0, 1}`, yet no fixed species
`j ∈ conservationSupport α` satisfies `AdmitsPointwiseAACR` (nor `AdmitsUniformAACR`) across all
positive baseline states `x₀`. -/
theorem counterexample_pointwiseAACR_fourSpeciesCRN :
    fourSpeciesSwitchingSys.HasWellDefinedDoseResponse 2 ∧
      fourSpeciesSwitchingSys.IsPositiveConservationLaw fourSpeciesConservationLaw ∧
      (2 : Fin 4) ∉ conservationSupport fourSpeciesConservationLaw ∧
      (∀ j ∈ conservationSupport fourSpeciesConservationLaw,
        ¬ fourSpeciesSwitchingSys.AdmitsPointwiseAACR 2 j) ∧
      (∀ j ∈ conservationSupport fourSpeciesConservationLaw,
        ¬ fourSpeciesSwitchingSys.AdmitsUniformAACR 2 j) :=
  ⟨fourSpeciesSwitchingSys_hasWellDefinedDoseResponse,
    fourSpeciesSwitchingSys_isPositiveConservationLaw,
    two_notMem_conservationSupport_fourSpecies,
    fourSpeciesSwitchingSys_not_admitsPointwiseAACR,
    fun j hj hu ↦ fourSpeciesSwitchingSys_not_admitsPointwiseAACR j hj hu.admitsPointwiseAACR⟩

/-! ### 3. Discrepancy 3: EnvZ--OmpR printed ODE rate-constant typo and equilibrium domain -/

/-- The literal printed ODE right-hand side for the unmodified EnvZ--OmpR system on
`(X, XT, X_P, Y, Y_P, X_PY, XTY_P)`. -/
noncomputable def envZLiteralPrintedRHS
    (r : EnvZRates) (x : EuclideanSpace ℝ (Fin 7)) : EuclideanSpace ℝ (Fin 7) :=
  (WithLp.equiv 2 (Fin 7 → ℝ)).symm
    ![-r.k1 * x 0 + r.km1 * x 1 + r.k3 * x 5,
      r.k1 * x 0 - (r.km1 + r.km1) * x 1 - r.km3 * x 1 * x 4 + (r.km5 + r.k4) * x 6,
      r.km1 * x 1 - r.k2 * x 2 * x 3 + r.km3 * x 5,
      r.k4 * x 6 - r.k2 * x 2 * x 3 + r.km3 * x 5,
      r.k3 * x 5 - r.km3 * x 1 * x 4 + r.km5 * x 6,
      r.k2 * x 2 * x 3 - (r.km3 + r.k3) * x 5,
      r.km3 * x 1 * x 4 - (r.km5 + r.k4) * x 6]

@[simp]
theorem envZLiteralPrintedRHS_zero (r : EnvZRates) (x : EuclideanSpace ℝ (Fin 7)) :
    envZLiteralPrintedRHS r x 0 = -r.k1 * x 0 + r.km1 * x 1 + r.k3 * x 5 := rfl

@[simp]
theorem envZLiteralPrintedRHS_one (r : EnvZRates) (x : EuclideanSpace ℝ (Fin 7)) :
    envZLiteralPrintedRHS r x 1 =
      r.k1 * x 0 - (r.km1 + r.km1) * x 1 - r.km3 * x 1 * x 4 + (r.km5 + r.k4) * x 6 := rfl

@[simp]
theorem envZLiteralPrintedRHS_two (r : EnvZRates) (x : EuclideanSpace ℝ (Fin 7)) :
    envZLiteralPrintedRHS r x 2 = r.km1 * x 1 - r.k2 * x 2 * x 3 + r.km3 * x 5 := rfl

@[simp]
theorem envZLiteralPrintedRHS_three (r : EnvZRates) (x : EuclideanSpace ℝ (Fin 7)) :
    envZLiteralPrintedRHS r x 3 = r.k4 * x 6 - r.k2 * x 2 * x 3 + r.km3 * x 5 := rfl

@[simp]
theorem envZLiteralPrintedRHS_four (r : EnvZRates) (x : EuclideanSpace ℝ (Fin 7)) :
    envZLiteralPrintedRHS r x 4 = r.k3 * x 5 - r.km3 * x 1 * x 4 + r.km5 * x 6 := rfl

@[simp]
theorem envZLiteralPrintedRHS_five (r : EnvZRates) (x : EuclideanSpace ℝ (Fin 7)) :
    envZLiteralPrintedRHS r x 5 = r.k2 * x 2 * x 3 - (r.km3 + r.k3) * x 5 := rfl

@[simp]
theorem envZLiteralPrintedRHS_six (r : EnvZRates) (x : EuclideanSpace ℝ (Fin 7)) :
    envZLiteralPrintedRHS r x 6 = r.km3 * x 1 * x 4 - (r.km5 + r.k4) * x 6 := rfl

/-- In the literal printed EnvZ--OmpR ODEs, the sum of the five `X`-species components
(`0, 1, 2, 5, 6`) vanishes identically, so `T₁` remains conserved because the repeated
`-(k_{-1} + k_{-1})[XT]` term is paired with `+k_{-1}[XT]` in `d[X_P]/dt`. -/
theorem envZLiteralPrintedRHS_sum_X_species
    (r : EnvZRates) (x : EuclideanSpace ℝ (Fin 7)) :
    envZLiteralPrintedRHS r x 0 + envZLiteralPrintedRHS r x 1 +
      envZLiteralPrintedRHS r x 2 + envZLiteralPrintedRHS r x 5 +
      envZLiteralPrintedRHS r x 6 = 0 := by
  simp only [envZLiteralPrintedRHS_zero, envZLiteralPrintedRHS_one,
    envZLiteralPrintedRHS_two, envZLiteralPrintedRHS_five, envZLiteralPrintedRHS_six]
  ring

/-- The literal printed EnvZ--OmpR ODEs admit positive steady states (for instance at unit rates
and `(2, 1, 1, 2, 2, 1, 1)`), corresponding to shifted rate constants. -/
theorem envZLiteralPrintedRHS_has_positive_equilibrium :
    ∃ x : EuclideanSpace ℝ (Fin 7),
      (∀ i, 0 < x i) ∧ envZLiteralPrintedRHS EnvZRates.unit x = 0 := by
  have hunit : EnvZRates.unit = ⟨1, 1, 1, 1, 1, 1, 1, 1, 1, 1⟩ := rfl
  let x : EuclideanSpace ℝ (Fin 7) := (WithLp.equiv 2 (Fin 7 → ℝ)).symm ![2, 1, 1, 2, 2, 1, 1]
  refine ⟨x, ?_, ?_⟩
  · intro i
    fin_cases i <;> dsimp [x] <;> norm_num
  · ext i
    fin_cases i <;> simp [x, hunit] <;> norm_num

/-- Any positive steady state of `envZLiteralPrintedRHS` satisfies
`x 4 = r.km1 * (r.km5 + r.k4) / (r.km3 * r.k4)` instead of
`envZc r = r.k2 * (r.km5 + r.k6) / (r.k5 * r.k6)`. -/
theorem envZLiteralPrintedRHS_yp_eq {r : EnvZRates} (hr : r.IsPositiveUnmodified)
    {x : EuclideanSpace ℝ (Fin 7)} (hx_pos : ∀ i, 0 < x i)
    (hx_eq : envZLiteralPrintedRHS r x = 0) :
    x 4 = r.km1 * (r.km5 + r.k4) / (r.km3 * r.k4) := by
  obtain ⟨_, _, _, _, hkm3, hk4, _, _, _⟩ := hr
  have h2 : r.km1 * x 1 - r.k2 * x 2 * x 3 + r.km3 * x 5 = 0 := by
    simpa using congr_arg (fun v : EuclideanSpace ℝ (Fin 7) ↦ v 2) hx_eq
  have h3 : r.k4 * x 6 - r.k2 * x 2 * x 3 + r.km3 * x 5 = 0 := by
    simpa using congr_arg (fun v : EuclideanSpace ℝ (Fin 7) ↦ v 3) hx_eq
  have h5 : r.k2 * x 2 * x 3 - (r.km3 + r.k3) * x 5 = 0 := by
    simpa using congr_arg (fun v : EuclideanSpace ℝ (Fin 7) ↦ v 5) hx_eq
  have h6 : r.km3 * x 1 * x 4 - (r.km5 + r.k4) * x 6 = 0 := by
    simpa using congr_arg (fun v : EuclideanSpace ℝ (Fin 7) ↦ v 6) hx_eq
  have hx5 : r.k3 * x 5 = r.km1 * x 1 := by linarith
  have hx6 : r.k4 * x 6 = r.k3 * x 5 := by linarith
  have hx6' : r.k4 * x 6 = r.km1 * x 1 := by linarith
  have hx1_ne : x 1 ≠ 0 := ne_of_gt (hx_pos 1)
  have hmul : r.km3 * x 1 * (r.k4 * x 4) = (r.km5 + r.k4) * (r.km1 * x 1) := by
    calc
      r.km3 * x 1 * (r.k4 * x 4) = r.k4 * (r.km3 * x 1 * x 4) := by ring
      _ = r.k4 * ((r.km5 + r.k4) * x 6) := by rw [sub_eq_zero.mp h6]
      _ = (r.km5 + r.k4) * (r.k4 * x 6) := by ring
      _ = (r.km5 + r.k4) * (r.km1 * x 1) := by rw [hx6']
  have hdiv : x 4 * (r.km3 * r.k4) = r.km1 * (r.km5 + r.k4) := by
    apply mul_right_cancel₀ hx1_ne
    linear_combination hmul
  rw [eq_div_iff (mul_ne_zero hkm3.ne' hk4.ne')]
  exact hdiv

/-- Steady-state concentration vector parameterized by `(y, xy)` for the unmodified EnvZ--OmpR
system. -/
noncomputable def envZPrintedSS (r : EnvZRates) (y xy : ℝ) : EuclideanSpace ℝ (Fin 7) :=
  (WithLp.equiv 2 (Fin 7 → ℝ)).symm
    ![(r.km1 + r.k2) * r.k4 * xy / (r.k1 * r.k2),
      r.k4 * xy / r.k2,
      (r.km3 + r.k4) * xy / (r.k3 * y),
      y,
      envZc r,
      xy,
      r.k4 * xy / r.k6]

@[simp]
theorem envZPrintedSS_apply (r : EnvZRates) (y xy : ℝ) (i : Fin 7) :
    envZPrintedSS r y xy i =
      (![(r.km1 + r.k2) * r.k4 * xy / (r.k1 * r.k2),
        r.k4 * xy / r.k2,
        (r.km3 + r.k4) * xy / (r.k3 * y),
        y,
        envZc r,
        xy,
        r.k4 * xy / r.k6] : Fin 7 → ℝ) i := rfl

/-- For positive rate constants `r` and any `y, xy > 0`, the steady-state formula `envZPrintedSS
r y xy` is a genuine positive equilibrium of the true unmodified EnvZ--OmpR mass-action system
`envZUnmodifiedSys r`. -/
theorem envZUnmodifiedSys_isPositiveEquilibrium_printedSS
    {r : EnvZRates} (hr : r.IsPositiveUnmodified) {y xy : ℝ} (hy : 0 < y) (hxy : 0 < xy) :
    (envZUnmodifiedSys r).IsPositiveEquilibrium (envZPrintedSS r y xy) := by
  rw [envZUnmodified_positiveEquilibrium_iff hr]
  refine ⟨hxy, hy, ?_, ?_, rfl, ?_, ?_⟩
  · simp [envZPrintedSS]; ring
  · simp [envZPrintedSS]; ring
  · simp [envZPrintedSS, envZb_def]; ring
  · simp [envZPrintedSS]; ring

/-- The literal printed EnvZ--OmpR ODE right-hand side does not vanish on the printed steady-state
variety whenever `r.k3 ≠ r.k4` or `envZc r ≠ r.km1 * (r.km5 + r.k4) / (r.km3 * r.k4)`. -/
theorem envZLiteralPrintedRHS_ne_zero_of_printedSS
    {r : EnvZRates} (hr : r.IsPositiveUnmodified) {y xy : ℝ} (hy : 0 < y) (hxy : 0 < xy)
    (hne : r.k3 ≠ r.k4 ∨
      envZc r ≠ r.km1 * (r.km5 + r.k4) / (r.km3 * r.k4)) :
    envZLiteralPrintedRHS r (envZPrintedSS r y xy) ≠ 0 := by
  intro hzero
  rcases hne with h34 | hyp
  · have h0 : -r.k1 * ((r.km1 + r.k2) * r.k4 * xy / (r.k1 * r.k2)) +
        r.km1 * (r.k4 * xy / r.k2) + r.k3 * xy = 0 := by
      simpa using congr_arg (fun v : EuclideanSpace ℝ (Fin 7) ↦ v 0) hzero
    obtain ⟨hk1, _, hk2, _, _, _, _, _, _⟩ := hr
    have hsimp : -r.k1 * ((r.km1 + r.k2) * r.k4 * xy / (r.k1 * r.k2)) +
        r.km1 * (r.k4 * xy / r.k2) + r.k3 * xy = (r.k3 - r.k4) * xy := by
      field_simp [hk1.ne', hk2.ne']; ring
    rw [hsimp] at h0
    rcases mul_eq_zero.mp h0 with hsub | hxy0
    · exact h34 (sub_eq_zero.mp hsub)
    · exact hxy.ne' hxy0
  · have hx_pos : ∀ i, 0 < envZPrintedSS r y xy i :=
      (envZUnmodifiedSys_isPositiveEquilibrium_printedSS hr hy hxy).1
    have hyp_eq := envZLiteralPrintedRHS_yp_eq hr hx_pos hzero
    change envZc r = r.km1 * (r.km5 + r.k4) / (r.km3 * r.k4) at hyp_eq
    exact hyp hyp_eq

/-- At any positive equilibrium `x` of `envZUnmodifiedSys r`, total `Y`-species concentration
satisfies `x 3 + x 4 + x 5 + x 6 > envZc r`. -/
theorem envZUnmodifiedSys_sum_Y_gt {r : EnvZRates} (hr : r.IsPositiveUnmodified)
    {x : EuclideanSpace ℝ (Fin 7)} (hx : (envZUnmodifiedSys r).IsPositiveEquilibrium x) :
    envZc r < x 3 + x 4 + x 5 + x 6 := by
  have hyp := ((envZUnmodified_positiveEquilibrium_iff hr x).mp hx).2.2.2.2.1
  linarith [hx.1 3, hx.1 5, hx.1 6]

/-- Discrepancy 3 (domain of positive equilibria for the unmodified EnvZ--OmpR system): whenever
the baseline total `Y`-species concentration satisfies `x₀ 3 + x₀ 4 + x₀ 5 + x₀ 6 ≤ envZc r`, no
positive equilibrium exists in the compatibility class of `x₀ + lam • eUnit 0` for any `lam : ℝ`. -/
theorem envZUnmodified_no_posEquilibrium_of_le_c
    {r : EnvZRates} (hr : r.IsPositiveUnmodified) {x₀ : EuclideanSpace ℝ (Fin 7)}
    (hx₀ : x₀ 3 + x₀ 4 + x₀ 5 + x₀ 6 ≤ envZc r) (lam : ℝ) :
    ¬ ∃ x : EuclideanSpace ℝ (Fin 7),
      (envZUnmodifiedSys r).IsPositiveEquilibrium x ∧
        x ∈ (envZUnmodifiedSys r).stoichiometricCompatibilityClass (x₀ + lam • eUnit 0) := by
  rintro ⟨x, hx_eq, hx_mem⟩
  have hgt := envZUnmodifiedSys_sum_Y_gt hr hx_eq
  have hsum_eq : x 3 + x 4 + x 5 + x 6 = x₀ 3 + x₀ 4 + x₀ 5 + x₀ 6 := by
    have hcons := inner_eq_of_mem_stoichiometricCompatibilityClass
      (envZUnmodifiedSys_isPositiveConservationLaw_Y r).1 hx_mem
    simpa [inner_envZAlphaY] using hcons
  linarith

/-- Because compatibility classes with `T₂ ≤ envZc r` admit no positive steady state for any `lam`,
`envZUnmodifiedSys r` does not have well-defined dose-response curves on all of `ℝ^7_{>0}`. -/
theorem envZUnmodifiedSys_not_hasWellDefinedDoseResponse
    {r : EnvZRates} (hr : r.IsPositiveUnmodified) :
    ¬ (envZUnmodifiedSys r).HasWellDefinedDoseResponse 0 := by
  rw [RationalReactionSystem.hasWellDefinedDoseResponse_iff]
  push Not
  have hc_pos : 0 < envZc r := envZc_pos hr
  let x₀ : EuclideanSpace ℝ (Fin 7) :=
    (WithLp.equiv 2 (Fin 7 → ℝ)).symm ![1, 1, 1, envZc r / 4, envZc r / 4, envZc r / 4, envZc r / 4]
  have hx₀_pos : ∀ i, 0 < x₀ i := by
    intro i
    fin_cases i <;> dsimp [x₀] <;> linarith
  have hx₀_le : x₀ 3 + x₀ 4 + x₀ 5 + x₀ 6 ≤ envZc r := by
    dsimp [x₀]
    linarith
  refine ⟨x₀, hx₀_pos, ?_⟩
  rw [RationalReactionSystem.hasWellDefinedDoseResponseAt_iff]
  rintro ⟨lam₀, hlam₀⟩
  obtain ⟨x, ⟨hx_eq, hx_mem⟩, _⟩ := hlam₀ (lam₀ + 1) (lt_add_one lam₀)
  exact envZUnmodified_no_posEquilibrium_of_le_c hr hx₀_le (lam₀ + 1) ⟨x, hx_eq, hx_mem⟩

end Papers.arxiv_2505_21900
