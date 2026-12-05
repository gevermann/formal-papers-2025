module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moein Khalighi, Leo Lahti, Faïçal Ndaïrou,
   Peter Rashkov, Delfim F. M. Torres, "Fractional modelling of COVID-19 transmission
   incorporating asymptomatic and super-spreader individuals", arXiv:2501.03428 (v1),
   https://arxiv.org/abs/2501.03428, DOI: https://doi.org/10.1016/j.mbs.2024.109373. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_03428.DiseaseFreeStability
public import Papers.arxiv_2501_03428.FractionalPreliminaries
public import Papers.arxiv_2501_03428.ModelAndReproduction

/-!
# Lipschitz Analysis, Picard Contraction, and Generalized Ulam–Hyers Stability

Formalizes the second half of Section 4 (`\label{sec:analysis}`, lines 647–924) of Khalighi,
Lahti, Ndaïrou, Rashkov, and Torres (2025), *Fractional modelling of COVID-19 transmission
incorporating asymptomatic and super-spreader individuals* (`arXiv:2501.03428v1`), in Lean with
standard axioms:

1. **Global Incommensurate Existence and Uniqueness Bridge**: `clampedCovidVectorField`, global
   Lipschitz and linear growth bounds on $\mathbb{R}^8$, global existence and uniqueness on
   $[0, +\infty)$ (`existsUnique_global_clamped_covid_volterra_solution`), and equivalence and
   uniqueness for trajectories in `feasibleRegion p.N`.
2. **Coordinatewise and Coupled Lipschitz Analysis**: diagonal constants
   $\Sigma_1, \dots, \Sigma_6, \Sigma$ (`CovidParams.sigma1`..`CovidParams.sigmaMax`),
   single-coordinate variation `updateCoord`, self-dependency bounds `\label{eq18}`–`\label{eq20}`
   and `norm_diagVariation_le_sigmaMax`, counterexamples showing full coupled variation on
   `feasibleRegion p.N` and `ODE.boxCube (Fin 8) 0 p.N` can exceed $\Sigma \|X - X^*\|$, and the
   repaired coupled Lipschitz bound `lipschitzOnWith_covidVectorField_feasibleRegion`.
3. **Picard Contraction and Local Uniqueness**: `covidPicardOp`, `covidPicardIter`,
`maxFractionalFactor`, uniform supremum norms
   `supNormOnIcc` and `supInfNormOnIcc`, contraction estimates, and
   `theorem4_5_existsUnique_volterra_solution`.
4. **Ulam–Hyers and Generalized Ulam–Hyers Stability (Theorem 4.6)**: Caputo perturbation
   inequality \eqref{eq:10} (`SatisfiesCaputoPerturbationOn`), integral inequality \eqref{eq:32}
   (`SatisfiesIntegralPerturbationOn`) and $C^1$ bridge
   `satisfiesIntegralPerturbationOn_of_caputo_perturbation`, stability constant $\Sigma_G$
   (`ulamHyersConstantSigmaG`), closed-form identity `ulamHyersConstantSigmaG_eq_div`, and
   `theorem4_6_ulamHyers_bound`, `theorem4_6_generalized_ulamHyers_stability`,
   `covid_feasible_generalized_ulamHyers_stability`.

## Main declarations

- `clampedCovidVectorField`, `lipschitzWith_clampedCovidVectorField`,
  `norm_clampedCovidVectorField_le_mul_norm`,
  `existsUnique_global_clamped_covid_volterra_solution`,
  `isIncommensurateVolterraSolutionOn_covidVectorField_iff_clamped`,
  `eqOn_covid_volterra_solutionOn_of_mem_feasibleRegion`.
- `CovidParams.sigma1`..`CovidParams.sigma6`, `CovidParams.sigmaMax`, `updateCoord`,
  `abs_covidVectorField_zero_sub_updateCoord_le`..
  `abs_covidVectorField_seven_sub_updateCoord_eq_zero`,
  `diagVariation`, `norm_diagVariation_le_sigmaMax`,
  `errata_lemma4_4_coupled_lipschitz_counterexample`,
  `lemma4_4_standing_hypotheses_nonvacuous`, `lemma4_4_not_coupled_lipschitz_with_sigmaMax`,
  `errata_lemma4_4_exposed_variation_exceeds_sigma2`,
  `errata_lemma4_4_susceptible_variation_boxCube`,
  `CovidParams.coupledLipschitzConst`, `lipschitzOnWith_covidVectorField_feasibleRegion`,
  `norm_covidVectorField_sub_le_coupledLipschitzConst_on_feasibleRegion`.
- `covidPicardOp`, `covidPicardIter`, `maxFractionalFactor`, `infNorm`, `supNormOnIcc`,
  `supInfNormOnIcc`, `abs_incommensurateVolterraOp_sub_apply_le`,
  `infNorm_incommensurateVolterraOp_sub_le`, `supInfNormOnIcc_incommensurateVolterraOp_sub_le`,
  `theorem4_5_existsUnique_volterra_solution`,
  `theorem4_5_covid_existsUnique_positive_volterra`, `theorem4_5_covid_picard_contraction`.
- `SatisfiesCaputoPerturbationOn`, `satisfiesCaputoPerturbationOn_iff_exists_perturbation`,
  `SatisfiesIntegralPerturbationOn`, `satisfiesIntegralPerturbationOn_of_caputo_perturbation`,
  `epsMax`, `ulamHyersConstantSigmaG`, `ulamHyersConstantSigmaG_eq_div`,
  `theorem4_6_ulamHyers_bound`, `theorem4_6_generalized_ulamHyers_stability`,
  `covid_feasible_generalized_ulamHyers_stability`,
  `covid_generalized_ulamHyers_stability_of_nonneg`,
  `covid_generalized_ulamHyers_stability_of_caputo`,
  `theorem4_5_and_4_6_nondegenerate_witness`.

## Source correspondence

- Section 4 (`\label{sec:analysis}`, lines 647–924): Lemma 4.4 (`\label{lemm:lips}`, lines
  652–717), Theorem 4.5 (`\label{theo: 1}`, lines 719–822), Theorem 4.6 (lines 824–923).

## Formalization notes

- In Lemma 4.4 (`\label{lemm:lips}`, lines 652–717), the coordinatewise calculation varies one
  state variable at a time while holding the other seven fixed and omits cross-compartment coupling
  terms when passing from \eqref{eq18}–\eqref{eq20} to \eqref{lemm:lips}. We formalize the exact
  diagonal self-dependency bound (`norm_diagVariation_le_sigmaMax`), a non-vacuity witness and
  disproof of the unadjusted coupled bound with constant $\Sigma$
  (`lemma4_4_standing_hypotheses_nonvacuous`, `lemma4_4_not_coupled_lipschitz_with_sigmaMax`,
  `errata_lemma4_4_coupled_lipschitz_counterexample`,
  `errata_lemma4_4_exposed_variation_exceeds_sigma2`,
  `errata_lemma4_4_susceptible_variation_boxCube`), and the repaired full coupled Lipschitz bound
  on $\Omega$ (`lipschitzOnWith_covidVectorField_feasibleRegion`).
-/

@[expose] public section

open Filter Function MeasureTheory Metric Real Set
open scoped ContDiff Nat NNReal Topology

namespace Papers.arxiv_2501_03428

private lemma forall_fin8' {P : Fin 8 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3)
    (h4 : P 4) (h5 : P 5) (h6 : P 6) (h7 : P 7) (i : Fin 8) : P i := by
  fin_cases i <;>
    first | exact h0 | exact h1 | exact h2 | exact h3 | exact h4 | exact h5 | exact h6 | exact h7

/-! ### 1. Global Incommensurate Existence and Uniqueness Bridge (Theorem 2.3 to Theorem 4.1) -/

section ClampedGlobalBridge
/-- The COVID-19 vector field clamped to $[0, p.N]^8$, agreeing with `covidVectorField p` on
`ODE.boxCube (Fin 8) 0 p.N` and `feasibleRegion p.N` while extending globally as a Lipschitz
bounded vector field on $\mathbb{R}^8$. -/
noncomputable def clampedCovidVectorField (p : CovidParams) (hN : 0 ≤ p.N)
    (X : EuclideanSpace ℝ (Fin 8)) : EuclideanSpace ℝ (Fin 8) :=
  covidVectorField p (ODE.clampCube hN X)
/-- Definitional unfolding of `clampedCovidVectorField`. -/
theorem clampedCovidVectorField_def (p : CovidParams) (hN : 0 ≤ p.N)
    (X : EuclideanSpace ℝ (Fin 8)) :
    clampedCovidVectorField p hN X = covidVectorField p (ODE.clampCube hN X) := rfl
/-- `clampedCovidVectorField p hN` agrees with `covidVectorField p` on
`ODE.boxCube (Fin 8) 0 p.N`. -/
theorem clampedCovidVectorField_eq_on_boxCube (p : CovidParams) (hN : 0 ≤ p.N)
    {X : EuclideanSpace ℝ (Fin 8)} (hX : X ∈ ODE.boxCube (Fin 8) 0 p.N) :
    clampedCovidVectorField p hN X = covidVectorField p X := by
  rw [clampedCovidVectorField_def, ODE.clampCube_eq_self hN hX]
/-- `clampedCovidVectorField p hN` agrees with `covidVectorField p` on `feasibleRegion p.N`. -/
theorem clampedCovidVectorField_eq_on_feasibleRegion (p : CovidParams) (hN : 0 ≤ p.N)
    {X : EuclideanSpace ℝ (Fin 8)} (hX : X ∈ feasibleRegion p.N) :
    clampedCovidVectorField p hN X = covidVectorField p X :=
  clampedCovidVectorField_eq_on_boxCube p hN (feasibleRegion_subset_boxCube p.N hX)
private lemma abs_projIcc_nonneg_le {u r : ℝ} (hu : 0 ≤ u) :
    |(Set.projIcc 0 u hu r : ℝ)| ≤ |r| := by
  rw [Set.coe_projIcc]
  rcases le_total r 0 with hr | hr
  · rw [min_eq_right (hr.trans hu), max_eq_left hr, abs_zero]; exact abs_nonneg r
  · rw [abs_of_nonneg hr]
    rcases le_total u r with hur | hur
    · rw [min_eq_left hur, max_eq_right hu, abs_of_nonneg hu]; exact hur
    · rw [min_eq_right hur, max_eq_right hr, abs_of_nonneg hr]
private lemma norm_clampCube_nonneg_le {u : ℝ} (hu : 0 ≤ u) (X : EuclideanSpace ℝ (Fin 8)) :
    ‖ODE.clampCube hu X‖ ≤ ‖X‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [ODE.clampCube_apply, ← sq_abs, ← sq_abs (X i)]
  exact sq_le_sq.mpr (by simpa using abs_projIcc_nonneg_le hu (r := X i))
/-- Global Lipschitz continuity of `clampedCovidVectorField p hN.le` on $\mathbb{R}^8$. -/
theorem lipschitzWith_clampedCovidVectorField (p : CovidParams) (hN : 0 < p.N) :
    LipschitzWith ((4 * p.N / p.N) * ‖linMapA1 p‖ + ‖linMapA2 p‖).toNNReal
      (clampedCovidVectorField p hN.le) := by
  have hbox := lipschitzOnWith_covidVectorField_boxCube p hN hN.le
  refine LipschitzWith.of_dist_le_mul fun X Y ↦
    (hbox.dist_le_mul _ (ODE.clampCube_mem_boxCube hN.le X) _
      (ODE.clampCube_mem_boxCube hN.le Y)).trans ?_
  exact mul_le_mul_of_nonneg_left (by
    simpa only [NNReal.coe_one, one_mul] using
      (ODE.lipschitzWith_one_clampCube hN.le).dist_le_mul X Y) (NNReal.coe_nonneg _)
/-- Global linear growth bound $\|F_{\mathrm{clamp}}(X)\| \le (\|A_1\| + \|A_2\|) \|X\|$ on
$\mathbb{R}^8$, matching the linear growth inequality of Theorem 4.1 (lines 489–492). -/
theorem norm_clampedCovidVectorField_le_mul_norm (p : CovidParams) (hN : 0 < p.N)
    (X : EuclideanSpace ℝ (Fin 8)) :
    ‖clampedCovidVectorField p hN.le X‖ ≤ (‖linMapA1 p‖ + ‖linMapA2 p‖) * ‖X‖ := by
  let Y := ODE.clampCube hN.le X
  have hY : Y ∈ ODE.boxCube (Fin 8) 0 p.N := ODE.clampCube_mem_boxCube hN.le X
  have hSY : |stateS Y / p.N| ≤ 1 := by
    rw [stateS_def, abs_of_nonneg (div_nonneg (hY 0).1 hN.le), div_le_one hN]; exact (hY 0).2
  rw [clampedCovidVectorField_def, covidVectorField_eq_matrixA1_add_matrixA2 p hN.ne' Y]
  have h1 : ‖(stateS Y / p.N) • linMapA1 p Y‖ ≤ ‖linMapA1 p Y‖ := by
    rw [norm_smul, Real.norm_eq_abs]; exact mul_le_of_le_one_left (norm_nonneg _) hSY
  have h2 : ‖linMapA1 p Y‖ + ‖linMapA2 p Y‖ ≤ (‖linMapA1 p‖ + ‖linMapA2 p‖) * ‖Y‖ := by
    rw [add_mul]; exact add_le_add ((linMapA1 p).le_opNorm Y) ((linMapA2 p).le_opNorm Y)
  have h3 : (‖linMapA1 p‖ + ‖linMapA2 p‖) * ‖Y‖ ≤ (‖linMapA1 p‖ + ‖linMapA2 p‖) * ‖X‖ :=
    mul_le_mul_of_nonneg_left (norm_clampCube_nonneg_le hN.le X) (by positivity)
  exact ((norm_add_le _ _).trans (add_le_add h1 le_rfl)).trans (h2.trans h3)
/-- **Global existence and uniqueness on $[0, +\infty)$ for the clamped incommensurate COVID-19
Volterra system** (bridging Theorem 2.3 and Theorem 4.1). -/
theorem existsUnique_global_clamped_covid_volterra_solution (p : CovidParams) (hN : 0 < p.N)
    {α : Fin 8 → ℝ} (hα : ∀ i, 0 < α i) (X₀ : EuclideanSpace ℝ (Fin 8)) :
    ∃! X : ℝ → EuclideanSpace ℝ (Fin 8),
      IsIncommensurateVolterraSolution α (fun _ ↦ clampedCovidVectorField p hN.le) X₀ X := by
  have hL := lipschitzWith_clampedCovidVectorField p hN
  exact existsUnique_global_incommensurateVolterraSolution_of_locallyLipschitz
    (f := fun _ ↦ clampedCovidVectorField p hN.le) (w₀ := 0) (l₀ := ‖linMapA1 p‖ + ‖linMapA2 p‖)
    hα le_rfl (by positivity) (fun _ ↦ continuousOn_const)
    (fun _ _ _ _ ↦ ⟨_, fun _ _ ↦ hL.lipschitzOnWith⟩)
    (fun _ _ X ↦ by simpa only [zero_add] using norm_clampedCovidVectorField_le_mul_norm p hN X) X₀
/-- **Equivalence of the unclamped and clamped COVID-19 Volterra integral equations on
`feasibleRegion p.N`**. -/
theorem isIncommensurateVolterraSolutionOn_covidVectorField_iff_clamped
    (p : CovidParams) (hN : 0 ≤ p.N) {α : Fin 8 → ℝ}
    {X₀ : EuclideanSpace ℝ (Fin 8)} {T : ℝ} {X : ℝ → EuclideanSpace ℝ (Fin 8)}
    (hX_feas : ∀ t ∈ Icc 0 T, X t ∈ feasibleRegion p.N) :
    IsIncommensurateVolterraSolutionOn α (fun _ ↦ covidVectorField p) X₀ T X ↔
      IsIncommensurateVolterraSolutionOn α (fun _ ↦ clampedCovidVectorField p hN) X₀ T X := by
  refine ⟨fun h ↦ ⟨h.1, fun t ht ↦ ?_⟩, fun h ↦ ⟨h.1, fun t ht ↦ ?_⟩⟩ <;> {
    rw [h.2 t ht]; ext i; rw [incommensurateVolterraOp_apply, incommensurateVolterraOp_apply]
    congr 1; refine MeasureTheory.riemannLiouvilleIntegral_congr fun s hs ↦ ?_
    rw [clampedCovidVectorField_eq_on_feasibleRegion p hN
      (hX_feas s ⟨hs.1.le, hs.2.le.trans ht.2⟩)] }
/-- **Unconditional uniqueness on $[0, T]$ for incommensurate COVID-19 Volterra trajectories in
`feasibleRegion p.N`**. -/
theorem eqOn_covid_volterra_solutionOn_of_mem_feasibleRegion (p : CovidParams) (hN : 0 < p.N)
    {α : Fin 8 → ℝ} (hα : ∀ i, 0 < α i) {X₀ : EuclideanSpace ℝ (Fin 8)} {T : ℝ}
    {X Y : ℝ → EuclideanSpace ℝ (Fin 8)}
    (hX : IsIncommensurateVolterraSolutionOn α (fun _ ↦ covidVectorField p) X₀ T X)
    (hY : IsIncommensurateVolterraSolutionOn α (fun _ ↦ covidVectorField p) X₀ T Y)
    (hX_feas : ∀ t ∈ Icc 0 T, X t ∈ feasibleRegion p.N)
    (hY_feas : ∀ t ∈ Icc 0 T, Y t ∈ feasibleRegion p.N) : EqOn X Y (Icc 0 T) := by
  have hL := lipschitzOnWith_covidVectorField_boxCube p hN hN.le
  exact eqOn_incommensurateVolterraSolutionOn_of_lipschitzOnWith
    (f := fun _ ↦ covidVectorField p) (S := ODE.boxCube (Fin 8) 0 p.N) hα
    (fun _ _ ↦ continuousOn_const) (fun _ _ ↦ hL) hX hY
    (fun t ht ↦ feasibleRegion_subset_boxCube p.N (hX_feas t ht))
    (fun t ht ↦ feasibleRegion_subset_boxCube p.N (hY_feas t ht))
end ClampedGlobalBridge

/-! ### 2. Lemma 4.4 — Diagonal Constants, Erratum 3, and Coupled Bound -/

section Lemma44Lipschitz
/-- First diagonal Lipschitz constant $\Sigma_1 = |\beta + l \beta + \beta' + \beta''|$. -/
def CovidParams.sigma1 (p : CovidParams) : ℝ := |p.β + p.l * p.β + p.β' + p.β''|
/-- Second diagonal Lipschitz constant $\Sigma_2 = |\kappa|$ (equation (14), line 708). -/
def CovidParams.sigma2 (p : CovidParams) : ℝ := |p.κ|
/-- Third diagonal Lipschitz constant $\Sigma_3 = |\gamma_a + \gamma_i + \delta_i|$. -/
def CovidParams.sigma3 (p : CovidParams) : ℝ := |p.γa + p.γi + p.δi|
/-- Fourth diagonal Lipschitz constant $\Sigma_4 = |\gamma_a + \gamma_i + \delta_p|$. -/
def CovidParams.sigma4 (p : CovidParams) : ℝ := |p.γa + p.γi + p.δp|
/-- Fifth diagonal Lipschitz constant $\Sigma_5 = |\delta_a|$ (equation (14), line 711). -/
def CovidParams.sigma5 (p : CovidParams) : ℝ := |p.δa|
/-- Sixth diagonal Lipschitz constant $\Sigma_6 = |\gamma_r + \delta_h|$ (line 712). -/
def CovidParams.sigma6 (p : CovidParams) : ℝ := |p.γr + p.δh|
/-- Maximum diagonal Lipschitz constant $\Sigma = \max_{1 \le k \le 6} \Sigma_k$ (line 670). -/
def CovidParams.sigmaMax (p : CovidParams) : ℝ :=
  max p.sigma1 (max p.sigma2 (max p.sigma3 (max p.sigma4 (max p.sigma5 p.sigma6))))
/-- Definitional unfolding of `CovidParams.sigma1`. -/
theorem CovidParams.sigma1_def (p : CovidParams) :
    p.sigma1 = |p.β + p.l * p.β + p.β' + p.β''| := rfl
/-- Definitional unfolding of `CovidParams.sigma2`. -/
theorem CovidParams.sigma2_def (p : CovidParams) : p.sigma2 = |p.κ| := rfl
/-- Definitional unfolding of `CovidParams.sigma3`. -/
theorem CovidParams.sigma3_def (p : CovidParams) : p.sigma3 = |p.γa + p.γi + p.δi| := rfl
/-- Definitional unfolding of `CovidParams.sigma4`. -/
theorem CovidParams.sigma4_def (p : CovidParams) : p.sigma4 = |p.γa + p.γi + p.δp| := rfl
/-- Definitional unfolding of `CovidParams.sigma5`. -/
theorem CovidParams.sigma5_def (p : CovidParams) : p.sigma5 = |p.δa| := rfl
/-- Definitional unfolding of `CovidParams.sigma6`. -/
theorem CovidParams.sigma6_def (p : CovidParams) : p.sigma6 = |p.γr + p.δh| := rfl
/-- Definitional unfolding of `CovidParams.sigmaMax`. -/
theorem CovidParams.sigmaMax_def (p : CovidParams) :
    p.sigmaMax =
      max p.sigma1 (max p.sigma2 (max p.sigma3 (max p.sigma4 (max p.sigma5 p.sigma6)))) := rfl
/-- Non-negativity of `CovidParams.sigma1`. -/
theorem CovidParams.sigma1_nonneg (p : CovidParams) : 0 ≤ p.sigma1 := abs_nonneg _
/-- Non-negativity of `CovidParams.sigma2`. -/
theorem CovidParams.sigma2_nonneg (p : CovidParams) : 0 ≤ p.sigma2 := abs_nonneg _
/-- Non-negativity of `CovidParams.sigma3`. -/
theorem CovidParams.sigma3_nonneg (p : CovidParams) : 0 ≤ p.sigma3 := abs_nonneg _
/-- Non-negativity of `CovidParams.sigma4`. -/
theorem CovidParams.sigma4_nonneg (p : CovidParams) : 0 ≤ p.sigma4 := abs_nonneg _
/-- Non-negativity of `CovidParams.sigma5`. -/
theorem CovidParams.sigma5_nonneg (p : CovidParams) : 0 ≤ p.sigma5 := abs_nonneg _
/-- Non-negativity of `CovidParams.sigma6`. -/
theorem CovidParams.sigma6_nonneg (p : CovidParams) : 0 ≤ p.sigma6 := abs_nonneg _
/-- `p.sigma1 ≤ p.sigmaMax`. -/
theorem CovidParams.sigma1_le_sigmaMax (p : CovidParams) : p.sigma1 ≤ p.sigmaMax := le_max_left _ _
/-- `p.sigma2 ≤ p.sigmaMax`. -/
theorem CovidParams.sigma2_le_sigmaMax (p : CovidParams) : p.sigma2 ≤ p.sigmaMax :=
  (le_max_left _ _).trans (le_max_right _ _)
/-- `p.sigma3 ≤ p.sigmaMax`. -/
theorem CovidParams.sigma3_le_sigmaMax (p : CovidParams) : p.sigma3 ≤ p.sigmaMax :=
  (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
/-- `p.sigma4 ≤ p.sigmaMax`. -/
theorem CovidParams.sigma4_le_sigmaMax (p : CovidParams) : p.sigma4 ≤ p.sigmaMax :=
  (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
/-- `p.sigma5 ≤ p.sigmaMax`. -/
theorem CovidParams.sigma5_le_sigmaMax (p : CovidParams) : p.sigma5 ≤ p.sigmaMax :=
  (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans (le_max_right _ _))))
/-- `p.sigma6 ≤ p.sigmaMax`. -/
theorem CovidParams.sigma6_le_sigmaMax (p : CovidParams) : p.sigma6 ≤ p.sigmaMax :=
  (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans (le_max_right _ _))))
/-- Non-negativity of `CovidParams.sigmaMax`. -/
theorem CovidParams.sigmaMax_nonneg (p : CovidParams) : 0 ≤ p.sigmaMax :=
  p.sigma1_nonneg.trans p.sigma1_le_sigmaMax
/-- Strict positivity of `CovidParams.sigmaMax` for valid parameters. -/
theorem CovidParams.IsValid.sigmaMax_pos {p : CovidParams} (hp : p.IsValid) : 0 < p.sigmaMax :=
  (abs_pos.mpr hp.κ_pos.ne').trans_le p.sigma2_le_sigmaMax
/-- Single-coordinate update of a state vector in `EuclideanSpace ℝ (Fin 8)`, replacing coordinate
$i$ by $v$ while holding all other coordinates fixed (equations (10)–(13) of Lemma 4.4). -/
def updateCoord (X : EuclideanSpace ℝ (Fin 8)) (i : Fin 8) (v : ℝ) : EuclideanSpace ℝ (Fin 8) :=
  WithLp.toLp 2 (Function.update X.ofLp i v)
/-- Definitional unfolding of `updateCoord`. -/
theorem updateCoord_def (X : EuclideanSpace ℝ (Fin 8)) (i : Fin 8) (v : ℝ) :
    updateCoord X i v = WithLp.toLp 2 (Function.update X.ofLp i v) := rfl
/-- Evaluating `updateCoord X i v` at index `i` returns `v`. -/
@[simp, grind =] theorem updateCoord_self (X : EuclideanSpace ℝ (Fin 8)) (i : Fin 8) (v : ℝ) :
    updateCoord X i v i = v := by
  change Function.update X.ofLp i v i = v; exact Function.update_self i v X.ofLp
/-- Evaluating `updateCoord X i v` at `j ≠ i` returns `X j`. -/
@[simp, grind =] theorem updateCoord_of_ne (X : EuclideanSpace ℝ (Fin 8)) {i j : Fin 8} (v : ℝ)
    (hij : j ≠ i) : updateCoord X i v j = X j := by
  change Function.update X.ofLp i v j = X.ofLp j; exact Function.update_of_ne hij v X.ofLp
/-- Exact algebraic factorization of the $S$-coordinate variation of $G_1$ when only $S$ varies
(equation (10), lines 680–684). -/
theorem covidVectorField_zero_sub_updateCoord (p : CovidParams)
    (X : EuclideanSpace ℝ (Fin 8)) (sStar : ℝ) :
    covidVectorField p X 0 - covidVectorField p (updateCoord X 0 sStar) 0 =
      -(p.β * (stateI X / p.N) + p.l * p.β * (stateH X / p.N) +
        p.β' * (stateP X / p.N) + p.β'' * (stateA X / p.N)) * (stateS X - sStar) := by
  simp only [covidVectorField_apply_zero, stateS_def, stateI_def, stateP_def, stateA_def,
    stateH_def, updateCoord_self, updateCoord_of_ne X sStar (by decide : (2 : Fin 8) ≠ 0),
    updateCoord_of_ne X sStar (by decide : (3 : Fin 8) ≠ 0),
    updateCoord_of_ne X sStar (by decide : (4 : Fin 8) ≠ 0),
    updateCoord_of_ne X sStar (by decide : (5 : Fin 8) ≠ 0)]; ring
/-- **Coordinate 1 self-dependency Lipschitz bound** (`\label{eq18}`, line 692). -/
theorem abs_covidVectorField_zero_sub_updateCoord_le {p : CovidParams} (hp : p.IsNonneg)
    {X : EuclideanSpace ℝ (Fin 8)} (hX : X ∈ feasibleRegion p.N) (sStar : ℝ) :
    |covidVectorField p X 0 - covidVectorField p (updateCoord X 0 sStar) 0| ≤
      p.sigma1 * |stateS X - sStar| := by
  rw [covidVectorField_zero_sub_updateCoord, abs_mul, abs_neg]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  have hI_div : stateI X / p.N ≤ 1 :=
    (div_le_one hp.N_pos).mpr (coord_le_of_mem_feasibleRegion hX 2)
  have hP_div : stateP X / p.N ≤ 1 :=
    (div_le_one hp.N_pos).mpr (coord_le_of_mem_feasibleRegion hX 3)
  have hA_div : stateA X / p.N ≤ 1 :=
    (div_le_one hp.N_pos).mpr (coord_le_of_mem_feasibleRegion hX 4)
  have hH_div : stateH X / p.N ≤ 1 :=
    (div_le_one hp.N_pos).mpr (coord_le_of_mem_feasibleRegion hX 5)
  have hI_nn : 0 ≤ stateI X / p.N := div_nonneg (hX.1 2) hp.N_pos.le
  have hP_nn : 0 ≤ stateP X / p.N := div_nonneg (hX.1 3) hp.N_pos.le
  have hA_nn : 0 ≤ stateA X / p.N := div_nonneg (hX.1 4) hp.N_pos.le
  have hH_nn : 0 ≤ stateH X / p.N := div_nonneg (hX.1 5) hp.N_pos.le
  have := hp.β_nonneg; have := hp.β'_nonneg; have := hp.β''_nonneg; have := hp.l_nonneg
  have hsum_nn : 0 ≤ p.β * (stateI X / p.N) + p.l * p.β * (stateH X / p.N) +
      p.β' * (stateP X / p.N) + p.β'' * (stateA X / p.N) := by positivity
  have hsum_le : p.β * (stateI X / p.N) + p.l * p.β * (stateH X / p.N) +
      p.β' * (stateP X / p.N) + p.β'' * (stateA X / p.N) ≤
      p.β + p.l * p.β + p.β' + p.β'' := by
    have h1 := mul_le_mul_of_nonneg_left hI_div hp.β_nonneg
    have h2 := mul_le_mul_of_nonneg_left hH_div (mul_nonneg hp.l_nonneg hp.β_nonneg)
    have h3 := mul_le_mul_of_nonneg_left hP_div hp.β'_nonneg
    have h4 := mul_le_mul_of_nonneg_left hA_div hp.β''_nonneg
    linarith
  rw [abs_of_nonneg hsum_nn, CovidParams.sigma1_def]; exact hsum_le.trans (le_abs_self _)
/-- **Coordinate 2 self-dependency Lipschitz bound** (`\label{eq19}`, line 697). -/
theorem abs_covidVectorField_one_sub_updateCoord_le (p : CovidParams)
    (X : EuclideanSpace ℝ (Fin 8)) (eStar : ℝ) :
    |covidVectorField p X 1 - covidVectorField p (updateCoord X 1 eStar) 1| ≤
      p.sigma2 * |stateE X - eStar| := by
  have heq : covidVectorField p X 1 - covidVectorField p (updateCoord X 1 eStar) 1 =
      -p.κ * (stateE X - eStar) := by
    simp only [covidVectorField_apply_one, stateS_def, stateE_def, stateI_def, stateP_def,
      stateA_def, stateH_def, updateCoord_self,
      updateCoord_of_ne X eStar (by decide : (0 : Fin 8) ≠ 1),
      updateCoord_of_ne X eStar (by decide : (2 : Fin 8) ≠ 1),
      updateCoord_of_ne X eStar (by decide : (3 : Fin 8) ≠ 1),
      updateCoord_of_ne X eStar (by decide : (4 : Fin 8) ≠ 1),
      updateCoord_of_ne X eStar (by decide : (5 : Fin 8) ≠ 1)]; ring
  rw [heq, abs_mul, abs_neg, CovidParams.sigma2_def]
/-- **Coordinate 3 self-dependency Lipschitz bound** (`\label{eq19}`, line 698). -/
theorem abs_covidVectorField_two_sub_updateCoord_le (p : CovidParams)
    (X : EuclideanSpace ℝ (Fin 8)) (iStar : ℝ) :
    |covidVectorField p X 2 - covidVectorField p (updateCoord X 2 iStar) 2| ≤
      p.sigma3 * |stateI X - iStar| := by
  have heq : covidVectorField p X 2 - covidVectorField p (updateCoord X 2 iStar) 2 =
      -(p.γa + p.γi + p.δi) * (stateI X - iStar) := by
    simp only [covidVectorField_apply_two, stateE_def, stateI_def, updateCoord_self,
      updateCoord_of_ne X iStar (by decide : (1 : Fin 8) ≠ 2)]; ring
  rw [heq, abs_mul, abs_neg, CovidParams.sigma3_def]
/-- **Coordinate 4 self-dependency Lipschitz bound** (`\label{eq19}`, line 699). -/
theorem abs_covidVectorField_three_sub_updateCoord_le (p : CovidParams)
    (X : EuclideanSpace ℝ (Fin 8)) (pStar : ℝ) :
    |covidVectorField p X 3 - covidVectorField p (updateCoord X 3 pStar) 3| ≤
      p.sigma4 * |stateP X - pStar| := by
  have heq : covidVectorField p X 3 - covidVectorField p (updateCoord X 3 pStar) 3 =
      -(p.γa + p.γi + p.δp) * (stateP X - pStar) := by
    simp only [covidVectorField_apply_three, stateE_def, stateP_def, updateCoord_self,
      updateCoord_of_ne X pStar (by decide : (1 : Fin 8) ≠ 3)]; ring
  rw [heq, abs_mul, abs_neg, CovidParams.sigma4_def]
/-- **Coordinate 5 self-dependency Lipschitz bound** (`\label{eq19}`, line 700). -/
theorem abs_covidVectorField_four_sub_updateCoord_le (p : CovidParams)
    (X : EuclideanSpace ℝ (Fin 8)) (aStar : ℝ) :
    |covidVectorField p X 4 - covidVectorField p (updateCoord X 4 aStar) 4| ≤
      p.sigma5 * |stateA X - aStar| := by
  have heq : covidVectorField p X 4 - covidVectorField p (updateCoord X 4 aStar) 4 =
      -p.δa * (stateA X - aStar) := by
    simp only [covidVectorField_apply_four, stateE_def, stateA_def, updateCoord_self,
      updateCoord_of_ne X aStar (by decide : (1 : Fin 8) ≠ 4)]; ring
  rw [heq, abs_mul, abs_neg, CovidParams.sigma5_def]
/-- **Coordinate 6 self-dependency Lipschitz bound** (`\label{eq19}`, line 701). -/
theorem abs_covidVectorField_five_sub_updateCoord_le (p : CovidParams)
    (X : EuclideanSpace ℝ (Fin 8)) (hStar : ℝ) :
    |covidVectorField p X 5 - covidVectorField p (updateCoord X 5 hStar) 5| ≤
      p.sigma6 * |stateH X - hStar| := by
  have heq : covidVectorField p X 5 - covidVectorField p (updateCoord X 5 hStar) 5 =
      -(p.γr + p.δh) * (stateH X - hStar) := by
    simp only [covidVectorField_apply_five, stateI_def, stateP_def, stateH_def, updateCoord_self,
      updateCoord_of_ne X hStar (by decide : (2 : Fin 8) ≠ 5),
      updateCoord_of_ne X hStar (by decide : (3 : Fin 8) ≠ 5)]; ring
  rw [heq, abs_mul, abs_neg, CovidParams.sigma6_def]
/-- **Coordinate 7 self-dependency vanishing** (`\label{eq19}`, line 702). -/
theorem abs_covidVectorField_six_sub_updateCoord_eq_zero (p : CovidParams)
    (X : EuclideanSpace ℝ (Fin 8)) (rStar : ℝ) :
    |covidVectorField p X 6 - covidVectorField p (updateCoord X 6 rStar) 6| = 0 := by
  simp only [covidVectorField_apply_six, stateI_def, stateP_def, stateH_def,
    updateCoord_of_ne X rStar (by decide : (2 : Fin 8) ≠ 6),
    updateCoord_of_ne X rStar (by decide : (3 : Fin 8) ≠ 6),
    updateCoord_of_ne X rStar (by decide : (5 : Fin 8) ≠ 6), sub_self, abs_zero]
/-- **Coordinate 8 self-dependency vanishing** (`\label{eq19}`, line 703). -/
theorem abs_covidVectorField_seven_sub_updateCoord_eq_zero (p : CovidParams)
    (X : EuclideanSpace ℝ (Fin 8)) (fStar : ℝ) :
    |covidVectorField p X 7 - covidVectorField p (updateCoord X 7 fStar) 7| = 0 := by
  simp only [covidVectorField_apply_seven, stateI_def, stateP_def, stateA_def, stateH_def,
    updateCoord_of_ne X fStar (by decide : (2 : Fin 8) ≠ 7),
    updateCoord_of_ne X fStar (by decide : (3 : Fin 8) ≠ 7),
    updateCoord_of_ne X fStar (by decide : (4 : Fin 8) ≠ 7),
    updateCoord_of_ne X fStar (by decide : (5 : Fin 8) ≠ 7), sub_self, abs_zero]
/-- The diagonal self-variation vector
$\Delta_{\mathrm{diag}}(X, X^*)_i = G_i(X) - G_i(\mathrm{updateCoord}\,X\,i\,X_i^*)$
analyzed in equations \eqref{eq18}–\eqref{eq20} of Lemma 4.4. -/
noncomputable def diagVariation (p : CovidParams)
    (X XStar : EuclideanSpace ℝ (Fin 8)) : EuclideanSpace ℝ (Fin 8) :=
  WithLp.toLp 2 fun i : Fin 8 ↦
    covidVectorField p X i - covidVectorField p (updateCoord X i (XStar i)) i
/-- Componentwise evaluation of `diagVariation`. -/
@[simp, grind =] theorem diagVariation_apply (p : CovidParams)
    (X XStar : EuclideanSpace ℝ (Fin 8)) (i : Fin 8) :
    diagVariation p X XStar i =
      covidVectorField p X i - covidVectorField p (updateCoord X i (XStar i)) i := rfl
/-- Each component of `diagVariation p X XStar` is bounded by `p.sigmaMax * |X i - XStar i|`
for $X \in \mathrm{feasibleRegion}\,p.N$ under `p.IsNonneg`. -/
theorem abs_diagVariation_apply_le_sigmaMax {p : CovidParams} (hp : p.IsNonneg)
    {X : EuclideanSpace ℝ (Fin 8)} (hX : X ∈ feasibleRegion p.N)
    (XStar : EuclideanSpace ℝ (Fin 8)) (i : Fin 8) :
    |diagVariation p X XStar i| ≤ p.sigmaMax * |X i - XStar i| := by
  revert i; refine forall_fin8' ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact (abs_covidVectorField_zero_sub_updateCoord_le hp hX (XStar 0)).trans
      (mul_le_mul_of_nonneg_right p.sigma1_le_sigmaMax (abs_nonneg _))
  · exact (abs_covidVectorField_one_sub_updateCoord_le p X (XStar 1)).trans
      (mul_le_mul_of_nonneg_right p.sigma2_le_sigmaMax (abs_nonneg _))
  · exact (abs_covidVectorField_two_sub_updateCoord_le p X (XStar 2)).trans
      (mul_le_mul_of_nonneg_right p.sigma3_le_sigmaMax (abs_nonneg _))
  · exact (abs_covidVectorField_three_sub_updateCoord_le p X (XStar 3)).trans
      (mul_le_mul_of_nonneg_right p.sigma4_le_sigmaMax (abs_nonneg _))
  · exact (abs_covidVectorField_four_sub_updateCoord_le p X (XStar 4)).trans
      (mul_le_mul_of_nonneg_right p.sigma5_le_sigmaMax (abs_nonneg _))
  · exact (abs_covidVectorField_five_sub_updateCoord_le p X (XStar 5)).trans
      (mul_le_mul_of_nonneg_right p.sigma6_le_sigmaMax (abs_nonneg _))
  · rw [diagVariation_apply, abs_covidVectorField_six_sub_updateCoord_eq_zero]
    exact mul_nonneg p.sigmaMax_nonneg (abs_nonneg _)
  · rw [diagVariation_apply, abs_covidVectorField_seven_sub_updateCoord_eq_zero]
    exact mul_nonneg p.sigmaMax_nonneg (abs_nonneg _)
/-- **Diagonal Lipschitz bound proved in Lemma 4.4** (`\label{lemm:lips}`, lines 677–716): for
every $X \in \mathrm{feasibleRegion}\,p.N$ (under `p.IsNonneg`) and every $X^* \in \mathbb{R}^8$,
$\|\Delta_{\mathrm{diag}}(X, X^*)\| \le \Sigma \|X - X^*\|$. -/
theorem norm_diagVariation_le_sigmaMax {p : CovidParams} (hp : p.IsNonneg)
    {X : EuclideanSpace ℝ (Fin 8)} (hX : X ∈ feasibleRegion p.N)
    (XStar : EuclideanSpace ℝ (Fin 8)) :
    ‖diagVariation p X XStar‖ ≤ p.sigmaMax * ‖X - XStar‖ := by
  have hnn : 0 ≤ p.sigmaMax * ‖X - XStar‖ := mul_nonneg p.sigmaMax_nonneg (norm_nonneg _)
  rw [← sq_le_sq₀ (norm_nonneg _) hnn, EuclideanSpace.real_norm_sq_eq, mul_pow,
    EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have h1 := abs_diagVariation_apply_le_sigmaMax hp hX XStar i
  have h2 : |diagVariation p X XStar i| ^ 2 ≤ (p.sigmaMax * |X i - XStar i|) ^ 2 :=
    (sq_le_sq₀ (abs_nonneg _) (mul_nonneg p.sigmaMax_nonneg (abs_nonneg _))).mpr h1
  simpa only [sq_abs, PiLp.sub_apply, mul_pow] using h2
/-- Concrete valid parameter tuple witnessing that the full coupled variation
$\|G(X) - G(X^*)\|$ on the mass simplex $\sum_{i=1}^8 X_i = N \subseteq \Omega$ can strictly
exceed $\Sigma \|X - X^*\|$. -/
noncomputable def sampleLipschitzCounterexampleParams : CovidParams :=
  ⟨10, 1 / 10, 1 / 10, 1 / 100, 1, 1 / 4, 1 / 4, 4, 4, 1, 2, 2, 1, 1, 100⟩
/-- `sampleLipschitzCounterexampleParams` satisfies `CovidParams.IsValid`. -/
theorem sampleLipschitzCounterexampleParams_isValid :
    sampleLipschitzCounterexampleParams.IsValid := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [sampleLipschitzCounterexampleParams]
/-- **Erratum 3 Counterexample 1 (on the mass simplex $\sum_{i=1}^8 X_i = N \subseteq \Omega$)**:
for `p = sampleLipschitzCounterexampleParams` (`p.IsValid`), the disease-free equilibrium
$X = (100, 0, 0, 0, 0, 0, 0, 0)$ and $X^* = (90, 0, 10, 0, 0, 0, 0, 0)$ both belong to
`feasibleRegion p.N` with total population $p.N$, yet $\Sigma \|X - X^*\| < \|G(X) - G(X^*)\|$. -/
theorem errata_lemma4_4_coupled_lipschitz_counterexample :
    let p := sampleLipschitzCounterexampleParams
    let X : EuclideanSpace ℝ (Fin 8) := diseaseFreeEquilibrium p.N
    let XStar : EuclideanSpace ℝ (Fin 8) :=
      WithLp.toLp 2 fun i : Fin 8 ↦ if i = 0 then 90 else if i = 2 then 10 else 0
    p.IsValid ∧ X ∈ feasibleRegion p.N ∧ XStar ∈ feasibleRegion p.N ∧
      totalPopulation X = p.N ∧ totalPopulation XStar = p.N ∧
      p.sigmaMax * ‖X - XStar‖ < ‖covidVectorField p X - covidVectorField p XStar‖ := by
  intro p X XStar
  have hp : p.IsValid := sampleLipschitzCounterexampleParams_isValid
  have hX_mem : X ∈ feasibleRegion p.N := diseaseFreeEquilibrium_mem_feasibleRegion hp.N_pos.le
  have hX_tot : totalPopulation X = p.N := totalPopulation_diseaseFreeEquilibrium p.N
  have hXStar_tot : totalPopulation XStar = p.N := by
    rw [totalPopulation_def, Fin.sum_univ_eight]
    simp only [XStar, p, sampleLipschitzCounterexampleParams, Fin.isValue, Fin.reduceEq, ↓reduceIte]
    norm_num
  have hXStar_mem : XStar ∈ feasibleRegion p.N :=
    ⟨by refine forall_fin8' ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp [XStar], hXStar_tot.le⟩
  have hsigma : p.sigmaMax = 103 / 10 := by
    simp only [CovidParams.sigmaMax, CovidParams.sigma1, CovidParams.sigma2, CovidParams.sigma3,
      CovidParams.sigma4, CovidParams.sigma5, CovidParams.sigma6, p,
      sampleLipschitzCounterexampleParams]; norm_num
  have hdiff_sq : ‖X - XStar‖ ^ 2 = 200 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_eight]
    simp only [PiLp.sub_apply, ← stateS_def, ← stateE_def, ← stateI_def, ← stateP_def,
      ← stateA_def, ← stateH_def, ← stateR_def, ← stateF_def, X,
      stateS_diseaseFreeEquilibrium, stateE_diseaseFreeEquilibrium, stateI_diseaseFreeEquilibrium,
      stateP_diseaseFreeEquilibrium, stateA_diseaseFreeEquilibrium, stateH_diseaseFreeEquilibrium,
      stateR_diseaseFreeEquilibrium, stateF_diseaseFreeEquilibrium]
    simp only [stateS_def, stateE_def, stateI_def, stateP_def, stateA_def, stateH_def,
      stateR_def, stateF_def, XStar, p, sampleLipschitzCounterexampleParams,
      Fin.isValue, Fin.reduceEq, ↓reduceIte]; norm_num
  have hF_sq : ‖covidVectorField p X - covidVectorField p XStar‖ ^ 2 = 29800 := by
    have hFX : covidVectorField p X = 0 := covidVectorField_diseaseFreeEquilibrium p
    rw [hFX, zero_sub, norm_neg, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_eight]
    simp only [covidVectorField_apply_zero, covidVectorField_apply_one,
      covidVectorField_apply_two, covidVectorField_apply_three, covidVectorField_apply_four,
      covidVectorField_apply_five, covidVectorField_apply_six, covidVectorField_apply_seven,
      stateS_def, stateE_def, stateI_def, stateP_def, stateA_def, stateH_def,
      XStar, p, sampleLipschitzCounterexampleParams, Fin.isValue, Fin.reduceEq, ↓reduceIte]
    norm_num
  have hlt_sq : (p.sigmaMax * ‖X - XStar‖) ^ 2 <
      ‖covidVectorField p X - covidVectorField p XStar‖ ^ 2 := by
    rw [mul_pow, hsigma, hdiff_sq, hF_sq]; norm_num
  have hlt : p.sigmaMax * ‖X - XStar‖ < ‖covidVectorField p X - covidVectorField p XStar‖ := by
    nlinarith [hlt_sq, norm_nonneg (covidVectorField p X - covidVectorField p XStar),
      mul_nonneg p.sigmaMax_nonneg (norm_nonneg (X - XStar))]
  exact ⟨hp, hX_mem, hXStar_mem, hX_tot, hXStar_tot, hlt⟩
/-- **Non-vacuity witness for the standing hypotheses of Lemma 4.4**:
there exist valid parameters $p$ with $\Sigma > 0$ and distinct states $X, X^* \in
\mathrm{feasibleRegion}\,p.N$ both on the mass simplex $\sum_{i=1}^8 X_i = p.N$. -/
theorem lemma4_4_standing_hypotheses_nonvacuous :
    ∃ (p : CovidParams) (X XStar : EuclideanSpace ℝ (Fin 8)),
      p.IsValid ∧ 0 < p.sigmaMax ∧
      X ∈ feasibleRegion p.N ∧ XStar ∈ feasibleRegion p.N ∧
      totalPopulation X = p.N ∧ totalPopulation XStar = p.N ∧ X ≠ XStar := by
  let p := sampleLipschitzCounterexampleParams
  let X : EuclideanSpace ℝ (Fin 8) := diseaseFreeEquilibrium p.N
  let XStar : EuclideanSpace ℝ (Fin 8) :=
    WithLp.toLp 2 fun i : Fin 8 ↦ if i = 0 then 90 else if i = 2 then 10 else 0
  obtain ⟨hp, hX, hXStar, hX_tot, hXStar_tot, -⟩ :=
    errata_lemma4_4_coupled_lipschitz_counterexample
  have hne : X ≠ XStar := fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 8) ↦ v 0) h
    have hX0 : X 0 = 100 := by
      change stateS (diseaseFreeEquilibrium p.N) = 100
      rw [stateS_diseaseFreeEquilibrium]
      rfl
    have hXStar0 : XStar 0 = 90 := by simp [XStar]
    linarith
  exact ⟨p, X, XStar, hp, hp.sigmaMax_pos, hX, hXStar, hX_tot, hXStar_tot, hne⟩
/-- **Disproof of the unadjusted coupled Lipschitz bound with constant $\Sigma$ in Lemma 4.4**:
under all standing hypotheses ($p$ valid and $X, X^* \in
\mathrm{feasibleRegion}\,p.N$), the coupled difference $\|G(X) - G(X^*)\|$ need not be bounded by
$\Sigma \|X - X^*\|$. -/
theorem lemma4_4_not_coupled_lipschitz_with_sigmaMax :
    ¬ ∀ (p : CovidParams), p.IsValid →
      ∀ X ∈ feasibleRegion p.N, ∀ XStar ∈ feasibleRegion p.N,
        ‖covidVectorField p X - covidVectorField p XStar‖ ≤ p.sigmaMax * ‖X - XStar‖ := by
  intro hall
  obtain ⟨hp, hX, hXStar, _, _, hlt⟩ := errata_lemma4_4_coupled_lipschitz_counterexample
  exact not_le_of_gt hlt (hall _ hp _ hX _ hXStar)
/-- **Erratum 3 Counterexample 2 (exposed-compartment off-diagonal spillover on $\Omega$)**:
for *every* valid parameter tuple `p : CovidParams`, $X = (0, p.N, 0, 0, 0, 0, 0, 0) \in
\mathrm{feasibleRegion}\,p.N$ and $X^* = 0 \in \mathrm{feasibleRegion}\,p.N$ differ only in $E$,
yet $\|G(X) - G(X^*)\| > \Sigma_2 \|X - X^*\|$. -/
theorem errata_lemma4_4_exposed_variation_exceeds_sigma2 {p : CovidParams} (hp : p.IsValid) :
    let X : EuclideanSpace ℝ (Fin 8) :=
      WithLp.toLp 2 fun i : Fin 8 ↦ if i = 1 then p.N else 0
    let XStar : EuclideanSpace ℝ (Fin 8) := 0
    X ∈ feasibleRegion p.N ∧ XStar ∈ feasibleRegion p.N ∧ totalPopulation X = p.N ∧
      ‖covidVectorField p X - covidVectorField p XStar‖ ^ 2 =
        (1 + p.ρ₁ ^ 2 + p.ρ₂ ^ 2 + (1 - p.ρ₁ - p.ρ₂) ^ 2) * (p.sigma2 * ‖X - XStar‖) ^ 2 ∧
      p.sigma2 * ‖X - XStar‖ < ‖covidVectorField p X - covidVectorField p XStar‖ := by
  intro X XStar
  have hX_tot : totalPopulation X = p.N := by
    rw [totalPopulation_def, Fin.sum_univ_eight]; simp [X]
  have hX_mem : X ∈ feasibleRegion p.N :=
    ⟨by refine forall_fin8' ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp [X, hp.N_pos.le], hX_tot.le⟩
  have hXStar_mem : XStar ∈ feasibleRegion p.N :=
    ⟨fun _ ↦ le_rfl, by rw [totalPopulation_def]; simp [XStar, hp.N_pos.le]⟩
  have hdiff_sq : ‖X - XStar‖ ^ 2 = p.N ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_eight]; simp [X, XStar]
  have hF_sq : ‖covidVectorField p X - covidVectorField p XStar‖ ^ 2 =
      (1 + p.ρ₁ ^ 2 + p.ρ₂ ^ 2 + (1 - p.ρ₁ - p.ρ₂) ^ 2) * (p.sigma2 * ‖X - XStar‖) ^ 2 := by
    rw [mul_pow, hdiff_sq, CovidParams.sigma2_def, sq_abs,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_eight]
    simp only [PiLp.sub_apply, covidVectorField_apply_zero, covidVectorField_apply_one,
      covidVectorField_apply_two, covidVectorField_apply_three, covidVectorField_apply_four,
      covidVectorField_apply_five, covidVectorField_apply_six, covidVectorField_apply_seven,
      stateS_def, stateE_def, stateI_def, stateP_def, stateA_def, stateH_def,
      X, XStar, PiLp.zero_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte]; ring
  have hpos_factor : 1 < 1 + p.ρ₁ ^ 2 + p.ρ₂ ^ 2 + (1 - p.ρ₁ - p.ρ₂) ^ 2 := by
    have := sq_pos_of_pos hp.ρ₁_pos; have := sq_pos_of_pos hp.ρ₂_pos
    have := sq_pos_of_pos hp.one_sub_ρ_pos; linarith
  have hbase_pos : 0 < (p.sigma2 * ‖X - XStar‖) ^ 2 := by
    rw [mul_pow, hdiff_sq, CovidParams.sigma2_def, sq_abs]
    have := hp.κ_pos; have := hp.N_pos; positivity
  have hlt_sq : (p.sigma2 * ‖X - XStar‖) ^ 2 <
      ‖covidVectorField p X - covidVectorField p XStar‖ ^ 2 := by rw [hF_sq]; nlinarith
  have hlt : p.sigma2 * ‖X - XStar‖ < ‖covidVectorField p X - covidVectorField p XStar‖ := by
    nlinarith [hlt_sq, norm_nonneg (covidVectorField p X - covidVectorField p XStar),
      mul_nonneg p.sigma2_nonneg (norm_nonneg (X - XStar))]
  exact ⟨hX_mem, hXStar_mem, hX_tot, hF_sq, hlt⟩
/-- **Erratum 3 Counterexample 3 (susceptible variation on $[0, p.N]^8$ and Model M3)**:
for *every* valid parameter tuple `p : CovidParams`, $X = (p.N, 0, p.N, p.N, p.N, p.N, 0, 0)$ and
$X^* = (0, 0, p.N, p.N, p.N, p.N, 0, 0)$ in `ODE.boxCube (Fin 8) 0 p.N` differ only in $S$, yet
$\|G(X) - G(X^*)\| = \sqrt{2}\,\Sigma_1 \|X - X^*\| > \Sigma_1 \|X - X^*\|$. -/
theorem errata_lemma4_4_susceptible_variation_boxCube {p : CovidParams} (hp : p.IsValid) :
    let X : EuclideanSpace ℝ (Fin 8) :=
      WithLp.toLp 2 fun i : Fin 8 ↦ if i = 0 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 then p.N else 0
    let XStar : EuclideanSpace ℝ (Fin 8) :=
      WithLp.toLp 2 fun i : Fin 8 ↦ if i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 then p.N else 0
    X ∈ ODE.boxCube (Fin 8) 0 p.N ∧ XStar ∈ ODE.boxCube (Fin 8) 0 p.N ∧
      ‖covidVectorField p X - covidVectorField p XStar‖ =
        Real.sqrt 2 * p.sigma1 * ‖X - XStar‖ ∧
      p.sigma1 * ‖X - XStar‖ < ‖covidVectorField p X - covidVectorField p XStar‖ := by
  intro X XStar
  have hX_box : X ∈ ODE.boxCube (Fin 8) 0 p.N := by
    refine forall_fin8' ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp [X, hp.N_pos.le]
  have hXStar_box : XStar ∈ ODE.boxCube (Fin 8) 0 p.N := by
    refine forall_fin8' ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp [XStar, hp.N_pos.le]
  have hdiff_norm : ‖X - XStar‖ = p.N := by
    have hsq : ‖X - XStar‖ ^ 2 = p.N ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_eight]; simp [X, XStar]
    exact (sq_eq_sq₀ (norm_nonneg _) hp.N_pos.le).mp hsq
  have hσ1_pos : 0 < p.sigma1 := by
    rw [CovidParams.sigma1_def]
    have := hp.β_pos; have := hp.l_pos; have := hp.β'_pos; have := hp.β''_pos
    exact abs_pos.mpr (by positivity)
  have hF_norm : ‖covidVectorField p X - covidVectorField p XStar‖ =
      Real.sqrt 2 * p.sigma1 * ‖X - XStar‖ := by
    have hsq : ‖covidVectorField p X - covidVectorField p XStar‖ ^ 2 =
        (Real.sqrt 2 * p.sigma1 * ‖X - XStar‖) ^ 2 := by
      rw [hdiff_norm, mul_pow, mul_pow, Real.sq_sqrt (by norm_num),
        CovidParams.sigma1_def, sq_abs, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_eight]
      simp only [PiLp.sub_apply, covidVectorField_apply_zero, covidVectorField_apply_one,
        covidVectorField_apply_two, covidVectorField_apply_three, covidVectorField_apply_four,
        covidVectorField_apply_five, covidVectorField_apply_six, covidVectorField_apply_seven,
        stateS_def, stateE_def, stateI_def, stateP_def, stateA_def, stateH_def,
        X, XStar, Fin.isValue, Fin.reduceEq, or_self, or_true, true_or,
        ↓reduceIte, div_self hp.N_pos.ne']; ring
    exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  have hlt : p.sigma1 * ‖X - XStar‖ < ‖covidVectorField p X - covidVectorField p XStar‖ := by
    rw [hF_norm, hdiff_norm]
    have hsqrt2 : (1 : ℝ) < Real.sqrt 2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hprod_pos : 0 < p.sigma1 * p.N := mul_pos hσ1_pos hp.N_pos
    nlinarith
  exact ⟨hX_box, hXStar_box, hF_norm, hlt⟩
/-- Repaired coupled Lipschitz constant $L_{\Omega} = 4 \|A_1\| + \|A_2\|$ for
`covidVectorField p` on `feasibleRegion p.N` and `ODE.boxCube (Fin 8) 0 p.N`. -/
noncomputable def CovidParams.coupledLipschitzConst (p : CovidParams) : ℝ :=
  4 * ‖linMapA1 p‖ + ‖linMapA2 p‖
/-- Definitional unfolding of `CovidParams.coupledLipschitzConst`. -/
theorem CovidParams.coupledLipschitzConst_def (p : CovidParams) :
    p.coupledLipschitzConst = 4 * ‖linMapA1 p‖ + ‖linMapA2 p‖ := rfl
/-- Non-negativity of `CovidParams.coupledLipschitzConst`. -/
theorem CovidParams.coupledLipschitzConst_nonneg (p : CovidParams) :
    0 ≤ p.coupledLipschitzConst := by rw [CovidParams.coupledLipschitzConst_def]; positivity
/-- **Repaired Lemma 4.4 — Coupled Lipschitz continuity on
`feasibleRegion p.N`**. -/
theorem lipschitzOnWith_covidVectorField_feasibleRegion (p : CovidParams) (hN : 0 < p.N) :
    LipschitzOnWith p.coupledLipschitzConst.toNNReal
      (covidVectorField p) (feasibleRegion p.N) := by
  have hbox := lipschitzOnWith_covidVectorField_boxCube p hN hN.le
  have heq : (4 * p.N / p.N) * ‖linMapA1 p‖ + ‖linMapA2 p‖ = p.coupledLipschitzConst := by
    rw [CovidParams.coupledLipschitzConst_def, mul_div_cancel_right₀ 4 hN.ne']
  rw [heq] at hbox; exact hbox.mono (feasibleRegion_subset_boxCube p.N)
/-- **Repaired Lemma 4.4 — Norm difference bound on `feasibleRegion p.N`**. -/
theorem norm_covidVectorField_sub_le_coupledLipschitzConst_on_feasibleRegion
    (p : CovidParams) (hN : 0 < p.N) {X XStar : EuclideanSpace ℝ (Fin 8)}
    (hX : X ∈ feasibleRegion p.N) (hXStar : XStar ∈ feasibleRegion p.N) :
    ‖covidVectorField p X - covidVectorField p XStar‖ ≤
      p.coupledLipschitzConst * ‖X - XStar‖ := by
  have hlip := (lipschitzOnWith_covidVectorField_feasibleRegion p hN).dist_le_mul X hX XStar hXStar
  simpa only [dist_eq_norm, Real.coe_toNNReal _ p.coupledLipschitzConst_nonneg] using hlip
end Lemma44Lipschitz

/-! ### 3. Theorem 4.5 — Picard Operator $\mathcal{P}$ and Contraction -/

section Theorem45Picard
/-- The Picard integral operator $\mathcal{P}$ for the incommensurate fractional COVID-19 system
(equation `\label{eq:longEquation}`, lines 768–780). -/
noncomputable def covidPicardOp (α : Fin 8 → ℝ) (p : CovidParams)
    (X₀ : EuclideanSpace ℝ (Fin 8)) (X : ℝ → EuclideanSpace ℝ (Fin 8)) (t : ℝ) :
    EuclideanSpace ℝ (Fin 8) :=
  incommensurateVolterraOp α (fun _ Y ↦ covidVectorField p Y) X₀ X t
/-- Definitional unfolding of `covidPicardOp`. -/
theorem covidPicardOp_def (α : Fin 8 → ℝ) (p : CovidParams)
    (X₀ : EuclideanSpace ℝ (Fin 8)) (X : ℝ → EuclideanSpace ℝ (Fin 8)) (t : ℝ) :
    covidPicardOp α p X₀ X t =
      incommensurateVolterraOp α (fun _ Y ↦ covidVectorField p Y) X₀ X t := rfl
/-- Componentwise evaluation of `covidPicardOp` (equation `\label{eq11}`, lines 734–745). -/
@[simp, grind =] theorem covidPicardOp_apply (α : Fin 8 → ℝ) (p : CovidParams)
    (X₀ : EuclideanSpace ℝ (Fin 8)) (X : ℝ → EuclideanSpace ℝ (Fin 8)) (t : ℝ) (i : Fin 8) :
    covidPicardOp α p X₀ X t i =
      X₀ i + MeasureTheory.riemannLiouvilleIntegral (α i) 0
        (fun s ↦ covidVectorField p (X s) i) t := rfl
/-- Interval-integral formula for the $i$-th coordinate of `covidPicardOp` for $t \ge 0$. -/
theorem covidPicardOp_apply_eq_intervalIntegral (α : Fin 8 → ℝ) (p : CovidParams)
    (X₀ : EuclideanSpace ℝ (Fin 8)) (X : ℝ → EuclideanSpace ℝ (Fin 8))
    {t : ℝ} (ht : 0 ≤ t) (i : Fin 8) :
    covidPicardOp α p X₀ X t i =
      X₀ i + (Real.Gamma (α i))⁻¹ *
        ∫ s in (0 : ℝ)..t, (t - s) ^ (α i - 1) * covidVectorField p (X s) i :=
  incommensurateVolterraOp_apply_eq_intervalIntegral α (fun _ Y ↦ covidVectorField p Y) X₀ X ht i
/-- At initial time $t = 0$, `covidPicardOp α p X₀ X 0 = X₀`. -/
@[simp, grind =] theorem covidPicardOp_zero_time (α : Fin 8 → ℝ) (p : CovidParams)
    (X₀ : EuclideanSpace ℝ (Fin 8)) (X : ℝ → EuclideanSpace ℝ (Fin 8)) :
    covidPicardOp α p X₀ X 0 = X₀ :=
  incommensurateVolterraOp_zero_time α (fun _ Y ↦ covidVectorField p Y) X₀ X
/-- The Picard iteration sequence $X_{n+1}(t) = \mathcal{P}(X_n)(t)$ starting from $X_0$
(equation (16), lines 748–759). -/
noncomputable def covidPicardIter (α : Fin 8 → ℝ) (p : CovidParams)
    (X₀ : EuclideanSpace ℝ (Fin 8)) : ℕ → ℝ → EuclideanSpace ℝ (Fin 8)
  | 0 => fun _ ↦ X₀
  | n + 1 => covidPicardOp α p X₀ (covidPicardIter α p X₀ n)
/-- Zeroth Picard iterate `covidPicardIter α p X₀ 0 t = X₀`. -/
@[simp, grind =] theorem covidPicardIter_zero (α : Fin 8 → ℝ) (p : CovidParams)
    (X₀ : EuclideanSpace ℝ (Fin 8)) (t : ℝ) : covidPicardIter α p X₀ 0 t = X₀ := rfl
/-- Successor recurrence for `covidPicardIter`. -/
@[simp, grind =] theorem covidPicardIter_succ (α : Fin 8 → ℝ) (p : CovidParams)
    (X₀ : EuclideanSpace ℝ (Fin 8)) (n : ℕ) :
    covidPicardIter α p X₀ (n + 1) = covidPicardOp α p X₀ (covidPicardIter α p X₀ n) := rfl
/-- The first Picard iterate `covidPicardIter α p X₀ 1` coincides with
`incommensuratePicardIterate1 p α X₀`. -/
theorem covidPicardIter_one_eq_incommensuratePicardIterate1 (α : Fin 8 → ℝ) (p : CovidParams)
    (X₀ : EuclideanSpace ℝ (Fin 8)) (t : ℝ) :
    covidPicardIter α p X₀ 1 t = incommensuratePicardIterate1 p α X₀ t := rfl
/-- Fixed-point characterization of solutions to the COVID-19 Volterra system on $[0, T]$. -/
theorem isIncommensurateVolterraSolutionOn_covid_iff_fixedPt (α : Fin 8 → ℝ) (p : CovidParams)
    (X₀ : EuclideanSpace ℝ (Fin 8)) (T : ℝ) (X : ℝ → EuclideanSpace ℝ (Fin 8)) :
    IsIncommensurateVolterraSolutionOn α (fun _ Y ↦ covidVectorField p Y) X₀ T X ↔
      ContinuousOn X (Icc 0 T) ∧ ∀ t ∈ Icc 0 T, X t = covidPicardOp α p X₀ X t := Iff.rfl
/-- The maximum fractional integral kernel factor
$\max_{i \in \{S, E, I, P, A, H, R, F\}} \frac{T^{\alpha_i}}{\Gamma(\alpha_i + 1)}$
(equation (15), line 723). -/
noncomputable def maxFractionalFactor (α : Fin 8 → ℝ) (T : ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i ↦ T ^ (α i) / Real.Gamma (α i + 1))
/-- Definitional unfolding of `maxFractionalFactor`. -/
theorem maxFractionalFactor_def (α : Fin 8 → ℝ) (T : ℝ) :
    maxFractionalFactor α T =
      Finset.univ.sup' Finset.univ_nonempty (fun i ↦ T ^ (α i) / Real.Gamma (α i + 1)) := rfl
/-- Every coordinate kernel factor $\frac{T^{\alpha_i}}{\Gamma(\alpha_i + 1)}$ is at most
`maxFractionalFactor α T`. -/
theorem div_gamma_add_one_le_maxFractionalFactor (α : Fin 8 → ℝ) (T : ℝ) (i : Fin 8) :
    T ^ (α i) / Real.Gamma (α i + 1) ≤ maxFractionalFactor α T :=
  Finset.le_sup' (fun j ↦ T ^ (α j) / Real.Gamma (α j + 1)) (Finset.mem_univ i)
/-- For $0 \le t \le T$ and $\alpha_i > 0$,
$\frac{t^{\alpha_i}}{\Gamma(\alpha_i + 1)} \le \mathrm{maxFractionalFactor}\,\alpha\,T$. -/
theorem rpow_div_gamma_add_one_le_maxFractionalFactor {α : Fin 8 → ℝ} {t T : ℝ}
    (hα : ∀ i, 0 < α i) (ht : t ∈ Icc 0 T) (i : Fin 8) :
    t ^ (α i) / Real.Gamma (α i + 1) ≤ maxFractionalFactor α T := by
  have hGi : 0 < Real.Gamma (α i + 1) := Real.Gamma_pos_of_pos (by linarith [hα i])
  exact (div_le_div_of_nonneg_right (Real.rpow_le_rpow ht.1 ht.2 (hα i).le) hGi.le).trans
    (div_gamma_add_one_le_maxFractionalFactor α T i)
/-- Non-negativity of `maxFractionalFactor α T` for $\alpha_i > 0$ and $T \ge 0$. -/
theorem maxFractionalFactor_nonneg {α : Fin 8 → ℝ} {T : ℝ}
    (hα : ∀ i, 0 < α i) (hT : 0 ≤ T) : 0 ≤ maxFractionalFactor α T := by
  have hG0 : 0 < Real.Gamma (α 0 + 1) := Real.Gamma_pos_of_pos (by linarith [hα 0])
  exact (div_nonneg (Real.rpow_nonneg hT _) hG0.le).trans
    (div_gamma_add_one_le_maxFractionalFactor α T 0)
/-- Strict positivity of `maxFractionalFactor α T` for $\alpha_i > 0$ and $T > 0$. -/
theorem maxFractionalFactor_pos {α : Fin 8 → ℝ} {T : ℝ}
    (hα : ∀ i, 0 < α i) (hT : 0 < T) : 0 < maxFractionalFactor α T := by
  have hG0 : 0 < Real.Gamma (α 0 + 1) := Real.Gamma_pos_of_pos (by linarith [hα 0])
  exact (div_pos (Real.rpow_pos_of_pos hT _) hG0).trans_le
    (div_gamma_add_one_le_maxFractionalFactor α T 0)
/-- Coordinatewise $\ell^\infty$ norm $\|v\|_\infty = \max_{1 \le i \le 8} |v_i|$ on
`EuclideanSpace ℝ (Fin 8)`. -/
noncomputable def infNorm (v : EuclideanSpace ℝ (Fin 8)) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |v i|)
/-- Definitional unfolding of `infNorm`. -/
theorem infNorm_def (v : EuclideanSpace ℝ (Fin 8)) :
    infNorm v = Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |v i|) := rfl
/-- For every coordinate $i$, `|v i| ≤ infNorm v`. -/
theorem abs_apply_le_infNorm (v : EuclideanSpace ℝ (Fin 8)) (i : Fin 8) : |v i| ≤ infNorm v :=
  Finset.le_sup' (fun j ↦ |v j|) (Finset.mem_univ i)
/-- `infNorm v ≤ M` iff `∀ i, |v i| ≤ M`. -/
theorem infNorm_le_iff {v : EuclideanSpace ℝ (Fin 8)} {M : ℝ} :
    infNorm v ≤ M ↔ ∀ i : Fin 8, |v i| ≤ M := by
  rw [infNorm_def, Finset.sup'_le_iff]
  exact ⟨fun h i ↦ h i (Finset.mem_univ i), fun h i _ ↦ h i⟩
/-- Non-negativity of `infNorm v`. -/
theorem infNorm_nonneg (v : EuclideanSpace ℝ (Fin 8)) : 0 ≤ infNorm v :=
  (abs_nonneg (v 0)).trans (abs_apply_le_infNorm v 0)
/-- `infNorm v ≤ ‖v‖`. -/
theorem infNorm_le_norm (v : EuclideanSpace ℝ (Fin 8)) : infNorm v ≤ ‖v‖ :=
  infNorm_le_iff.mpr fun i ↦ by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v i
/-- `‖v‖ ≤ Real.sqrt 8 * infNorm v`. -/
theorem norm_le_sqrt_eight_mul_infNorm (v : EuclideanSpace ℝ (Fin 8)) :
    ‖v‖ ≤ Real.sqrt 8 * infNorm v := by
  have hnn : 0 ≤ Real.sqrt 8 * infNorm v := mul_nonneg (Real.sqrt_nonneg _) (infNorm_nonneg v)
  rw [← sq_le_sq₀ (norm_nonneg v) hnn, EuclideanSpace.real_norm_sq_eq, mul_pow,
    Real.sq_sqrt (by norm_num)]
  calc ∑ i : Fin 8, v i ^ 2
      ≤ ∑ _i : Fin 8, infNorm v ^ 2 := Finset.sum_le_sum fun i _ ↦ by
        rw [← sq_abs]
        exact (sq_le_sq₀ (abs_nonneg _) (infNorm_nonneg v)).mpr (abs_apply_le_infNorm v i)
    _ = 8 * infNorm v ^ 2 := by simp
/-- Triangle inequality for `infNorm`. -/
theorem infNorm_add_le (u v : EuclideanSpace ℝ (Fin 8)) :
    infNorm (u + v) ≤ infNorm u + infNorm v :=
  infNorm_le_iff.mpr fun i ↦ by
    rw [PiLp.add_apply]
    exact (abs_add_le (u i) (v i)).trans
      (add_le_add (abs_apply_le_infNorm u i) (abs_apply_le_infNorm v i))
/-- Uniform Euclidean supremum norm $\sup_{t \in [0, T]} \|Y(t)\|$ on $[0, T]$. -/
noncomputable def supNormOnIcc (T : ℝ) (Y : ℝ → EuclideanSpace ℝ (Fin 8)) : ℝ :=
  sSup ((fun t ↦ ‖Y t‖) '' Icc 0 T)
/-- Definitional unfolding of `supNormOnIcc`. -/
theorem supNormOnIcc_def (T : ℝ) (Y : ℝ → EuclideanSpace ℝ (Fin 8)) :
    supNormOnIcc T Y = sSup ((fun t ↦ ‖Y t‖) '' Icc 0 T) := rfl
/-- Uniform $\ell^\infty$ supremum norm $\sup_{t \in [0, T]} \|Y(t)\|_\infty$ on $[0, T]$. -/
noncomputable def supInfNormOnIcc (T : ℝ) (Y : ℝ → EuclideanSpace ℝ (Fin 8)) : ℝ :=
  sSup ((fun t ↦ infNorm (Y t)) '' Icc 0 T)
/-- Definitional unfolding of `supInfNormOnIcc`. -/
theorem supInfNormOnIcc_def (T : ℝ) (Y : ℝ → EuclideanSpace ℝ (Fin 8)) :
    supInfNormOnIcc T Y = sSup ((fun t ↦ infNorm (Y t)) '' Icc 0 T) := rfl
private lemma continuous_infNorm : Continuous infNorm := by
  unfold infNorm
  have hproj (i : Fin 8) : Continuous fun v : EuclideanSpace ℝ (Fin 8) ↦ |v i| :=
    continuous_abs.comp (EuclideanSpace.proj i).continuous
  exact Continuous.finset_sup' Finset.univ_nonempty fun i _ ↦ hproj i
/-- For $Y$ continuous on $[0, T]$ and $t \in [0, T]$,
$\|Y(t)\| \le \mathrm{supNormOnIcc}\,T\,Y$. -/
theorem norm_le_supNormOnIcc {T : ℝ} {Y : ℝ → EuclideanSpace ℝ (Fin 8)}
    (hY : ContinuousOn Y (Icc 0 T)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖Y t‖ ≤ supNormOnIcc T Y :=
  le_csSup (isCompact_Icc.image_of_continuousOn hY.norm).bddAbove (mem_image_of_mem _ ht)
/-- If $T \ge 0$ and $\|Y(t)\| \le M$ on $[0, T]$, then $\mathrm{supNormOnIcc}\,T\,Y \le M$. -/
theorem supNormOnIcc_le {T M : ℝ} {Y : ℝ → EuclideanSpace ℝ (Fin 8)}
    (hT : 0 ≤ T) (hM : ∀ t ∈ Icc 0 T, ‖Y t‖ ≤ M) : supNormOnIcc T Y ≤ M :=
  csSup_le ((nonempty_Icc.mpr hT).image (fun t ↦ ‖Y t‖))
    (by rintro _ ⟨t, ht, rfl⟩; exact hM t ht)
/-- Non-negativity of `supNormOnIcc T Y` for $T \ge 0$ and $Y$ continuous on $[0, T]$. -/
theorem supNormOnIcc_nonneg {T : ℝ} {Y : ℝ → EuclideanSpace ℝ (Fin 8)}
    (hT : 0 ≤ T) (hY : ContinuousOn Y (Icc 0 T)) : 0 ≤ supNormOnIcc T Y :=
  (norm_nonneg (Y 0)).trans (norm_le_supNormOnIcc hY ⟨le_rfl, hT⟩)
/-- For $Y$ continuous on $[0, T]$ and $t \in [0, T]$,
$\mathrm{infNorm}\,(Y(t)) \le \mathrm{supInfNormOnIcc}\,T\,Y$. -/
theorem infNorm_le_supInfNormOnIcc {T : ℝ} {Y : ℝ → EuclideanSpace ℝ (Fin 8)}
    (hY : ContinuousOn Y (Icc 0 T)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    infNorm (Y t) ≤ supInfNormOnIcc T Y :=
  le_csSup (isCompact_Icc.image_of_continuousOn (continuous_infNorm.comp_continuousOn hY)).bddAbove
    (mem_image_of_mem _ ht)
/-- If $T \ge 0$ and $\mathrm{infNorm}\,(Y(t)) \le M$ on $[0, T]$, then
$\mathrm{supInfNormOnIcc}\,T\,Y \le M$. -/
theorem supInfNormOnIcc_le {T M : ℝ} {Y : ℝ → EuclideanSpace ℝ (Fin 8)}
    (hT : 0 ≤ T) (hM : ∀ t ∈ Icc 0 T, infNorm (Y t) ≤ M) : supInfNormOnIcc T Y ≤ M :=
  csSup_le ((nonempty_Icc.mpr hT).image (fun t ↦ infNorm (Y t)))
    (by rintro _ ⟨t, ht, rfl⟩; exact hM t ht)
/-- Non-negativity of `supInfNormOnIcc T Y` for $T \ge 0$ and $Y$ continuous on $[0, T]$. -/
theorem supInfNormOnIcc_nonneg {T : ℝ} {Y : ℝ → EuclideanSpace ℝ (Fin 8)}
    (hT : 0 ≤ T) (hY : ContinuousOn Y (Icc 0 T)) : 0 ≤ supInfNormOnIcc T Y :=
  (infNorm_nonneg (Y 0)).trans (infNorm_le_supInfNormOnIcc hY ⟨le_rfl, hT⟩)
private lemma abs_incommensurateVolterraOp_sub_apply_le_of_bound {α : Fin 8 → ℝ}
    {G : EuclideanSpace ℝ (Fin 8) → EuclideanSpace ℝ (Fin 8)}
    {D : Set (EuclideanSpace ℝ (Fin 8))} {M T : ℝ}
    (X₀ : EuclideanSpace ℝ (Fin 8)) {X XStar : ℝ → EuclideanSpace ℝ (Fin 8)}
    (hα : ∀ i, 0 < α i) (hM_nn : 0 ≤ M) (hG_cont : ContinuousOn G D)
    (hX_cont : ContinuousOn X (Icc 0 T)) (hXStar_cont : ContinuousOn XStar (Icc 0 T))
    (hXD : ∀ t ∈ Icc 0 T, X t ∈ D) (hXStarD : ∀ t ∈ Icc 0 T, XStar t ∈ D)
    (hbound : ∀ s ∈ Icc 0 T, ∀ j : Fin 8, |G (X s) j - G (XStar s) j| ≤ M)
    {t : ℝ} (ht : t ∈ Icc 0 T) (i : Fin 8) :
    |incommensurateVolterraOp α (fun _ ↦ G) X₀ X t i -
        incommensurateVolterraOp α (fun _ ↦ G) X₀ XStar t i| ≤
      maxFractionalFactor α T * M := by
  have hGX : ContinuousOn (fun s ↦ G (X s) i) (Icc 0 t) :=
    (((EuclideanSpace.proj i).continuous.comp_continuousOn
      (hG_cont.comp hX_cont hXD)).mono (Icc_subset_Icc_right ht.2))
  have hGXStar : ContinuousOn (fun s ↦ G (XStar s) i) (Icc 0 t) :=
    (((EuclideanSpace.proj i).continuous.comp_continuousOn
      (hG_cont.comp hXStar_cont hXStarD)).mono (Icc_subset_Icc_right ht.2))
  have hsub : incommensurateVolterraOp α (fun _ ↦ G) X₀ X t i -
      incommensurateVolterraOp α (fun _ ↦ G) X₀ XStar t i =
      MeasureTheory.riemannLiouvilleIntegral (α i) 0 (fun s ↦ G (X s) i - G (XStar s) i) t := by
    rw [incommensurateVolterraOp_apply, incommensurateVolterraOp_apply, add_sub_add_left_eq_sub,
      ← MeasureTheory.riemannLiouvilleIntegral_sub
        (MeasureTheory.ContinuousOn.riemannLiouvilleIntegrable (hα i) hGX)
        (MeasureTheory.ContinuousOn.riemannLiouvilleIntegrable (hα i) hGXStar)]; rfl
  rw [hsub, ← Real.norm_eq_abs]
  have hrl := MeasureTheory.norm_riemannLiouvilleIntegral_le
    (f := fun s ↦ G (X s) i - G (XStar s) i) (M := M) (hα i) ht.1 fun s hs ↦ by
    rw [Real.norm_eq_abs]; exact hbound s ⟨hs.1.le, hs.2.le.trans ht.2⟩ i
  rw [sub_zero, mul_comm M, mul_div_right_comm] at hrl
  exact hrl.trans (mul_le_mul_of_nonneg_right
    (rpow_div_gamma_add_one_le_maxFractionalFactor hα ht i) hM_nn)
/-- **Componentwise Volterra Picard contraction estimate (equation (18), lines 784–815)**. -/
theorem abs_incommensurateVolterraOp_sub_apply_le {α : Fin 8 → ℝ}
    {G : EuclideanSpace ℝ (Fin 8) → EuclideanSpace ℝ (Fin 8)}
    {D : Set (EuclideanSpace ℝ (Fin 8))} {L T : ℝ}
    (X₀ : EuclideanSpace ℝ (Fin 8)) {X XStar : ℝ → EuclideanSpace ℝ (Fin 8)}
    (hα : ∀ i, 0 < α i) (hL : 0 ≤ L) (hG_cont : ContinuousOn G D)
    (hG_lip : ∀ u ∈ D, ∀ v ∈ D, ‖G u - G v‖ ≤ L * ‖u - v‖)
    (hX_cont : ContinuousOn X (Icc 0 T)) (hXStar_cont : ContinuousOn XStar (Icc 0 T))
    (hXD : ∀ t ∈ Icc 0 T, X t ∈ D) (hXStarD : ∀ t ∈ Icc 0 T, XStar t ∈ D)
    {t : ℝ} (ht : t ∈ Icc 0 T) (i : Fin 8) :
    |incommensurateVolterraOp α (fun _ ↦ G) X₀ X t i -
        incommensurateVolterraOp α (fun _ ↦ G) X₀ XStar t i| ≤
      L * maxFractionalFactor α T * supNormOnIcc T (X - XStar) := by
  have hM_nn : 0 ≤ L * supNormOnIcc T (X - XStar) :=
    mul_nonneg hL (supNormOnIcc_nonneg (ht.1.trans ht.2) (hX_cont.sub hXStar_cont))
  have h1 := abs_incommensurateVolterraOp_sub_apply_le_of_bound X₀ hα hM_nn hG_cont hX_cont
    hXStar_cont hXD hXStarD (fun s hs j ↦ ?_) ht i
  · linarith
  · have hcoord : |G (X s) j - G (XStar s) j| ≤ ‖G (X s) - G (XStar s)‖ := by
      simpa only [PiLp.sub_apply, Real.norm_eq_abs] using
        PiLp.norm_apply_le (G (X s) - G (XStar s)) j
    exact hcoord.trans ((hG_lip (X s) (hXD s hs) (XStar s) (hXStarD s hs)).trans
      (mul_le_mul_of_nonneg_left (norm_le_supNormOnIcc (hX_cont.sub hXStar_cont) hs) hL))
/-- **Pointwise $\ell^\infty$ Volterra Picard contraction estimate (equation (18), lines
784–815)**. -/
theorem infNorm_incommensurateVolterraOp_sub_le {α : Fin 8 → ℝ}
    {G : EuclideanSpace ℝ (Fin 8) → EuclideanSpace ℝ (Fin 8)}
    {D : Set (EuclideanSpace ℝ (Fin 8))} {L T : ℝ}
    (X₀ : EuclideanSpace ℝ (Fin 8)) {X XStar : ℝ → EuclideanSpace ℝ (Fin 8)}
    (hα : ∀ i, 0 < α i) (hL : 0 ≤ L) (hG_cont : ContinuousOn G D)
    (hG_lip : ∀ u ∈ D, ∀ v ∈ D, infNorm (G u - G v) ≤ L * infNorm (u - v))
    (hX_cont : ContinuousOn X (Icc 0 T)) (hXStar_cont : ContinuousOn XStar (Icc 0 T))
    (hXD : ∀ t ∈ Icc 0 T, X t ∈ D) (hXStarD : ∀ t ∈ Icc 0 T, XStar t ∈ D)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    infNorm (incommensurateVolterraOp α (fun _ ↦ G) X₀ X t -
        incommensurateVolterraOp α (fun _ ↦ G) X₀ XStar t) ≤
      L * maxFractionalFactor α T * supInfNormOnIcc T (X - XStar) := by
  rw [infNorm_le_iff]; intro i; rw [PiLp.sub_apply]
  have hM_nn : 0 ≤ L * supInfNormOnIcc T (X - XStar) :=
    mul_nonneg hL (supInfNormOnIcc_nonneg (ht.1.trans ht.2) (hX_cont.sub hXStar_cont))
  have h1 := abs_incommensurateVolterraOp_sub_apply_le_of_bound X₀ hα hM_nn hG_cont hX_cont
    hXStar_cont hXD hXStarD (fun s hs j ↦ ?_) ht i
  · linarith
  · have hcoord : |G (X s) j - G (XStar s) j| ≤ infNorm (G (X s) - G (XStar s)) := by
      simpa only [PiLp.sub_apply] using abs_apply_le_infNorm (G (X s) - G (XStar s)) j
    exact hcoord.trans ((hG_lip (X s) (hXD s hs) (XStar s) (hXStarD s hs)).trans
      (mul_le_mul_of_nonneg_left (infNorm_le_supInfNormOnIcc (hX_cont.sub hXStar_cont) hs) hL))
/-- **Uniform $\ell^\infty$ Volterra Picard contraction estimate on $[0, T]$ (equation (18))**. -/
theorem supInfNormOnIcc_incommensurateVolterraOp_sub_le {α : Fin 8 → ℝ}
    {G : EuclideanSpace ℝ (Fin 8) → EuclideanSpace ℝ (Fin 8)}
    {D : Set (EuclideanSpace ℝ (Fin 8))} {L T : ℝ}
    (X₀ : EuclideanSpace ℝ (Fin 8)) {X XStar : ℝ → EuclideanSpace ℝ (Fin 8)}
    (hα : ∀ i, 0 < α i) (hL : 0 ≤ L) (hT : 0 ≤ T) (hG_cont : ContinuousOn G D)
    (hG_lip : ∀ u ∈ D, ∀ v ∈ D, infNorm (G u - G v) ≤ L * infNorm (u - v))
    (hX_cont : ContinuousOn X (Icc 0 T)) (hXStar_cont : ContinuousOn XStar (Icc 0 T))
    (hXD : ∀ t ∈ Icc 0 T, X t ∈ D) (hXStarD : ∀ t ∈ Icc 0 T, XStar t ∈ D) :
    supInfNormOnIcc T (incommensurateVolterraOp α (fun _ ↦ G) X₀ X -
        incommensurateVolterraOp α (fun _ ↦ G) X₀ XStar) ≤
      L * maxFractionalFactor α T * supInfNormOnIcc T (X - XStar) :=
  supInfNormOnIcc_le hT fun _ ht ↦
    infNorm_incommensurateVolterraOp_sub_le X₀ hα hL hG_cont hG_lip hX_cont hXStar_cont
      hXD hXStarD ht
/-- **Theorem 4.5 (`\label{theo: 1}`, lines 719–822) — Contraction uniqueness and existence**:
for any $T \ge 0$, fractional orders $\alpha_i > 0$, and vector field $G : \mathbb{R}^8 \to
\mathbb{R}^8$ that is $L$-Lipschitz in `infNorm`, if
$L \cdot \mathrm{maxFractionalFactor}\,\alpha\,T < 1$, then the Volterra system admits a unique
continuous solution on $[0, T]$ starting at $X_0$. -/
theorem theorem4_5_existsUnique_volterra_solution {α : Fin 8 → ℝ}
    {G : EuclideanSpace ℝ (Fin 8) → EuclideanSpace ℝ (Fin 8)}
    {L T : ℝ} (X₀ : EuclideanSpace ℝ (Fin 8))
    (hα : ∀ i, 0 < α i) (hL : 0 ≤ L) (hT : 0 ≤ T)
    (hG_lip : ∀ u v, infNorm (G u - G v) ≤ L * infNorm (u - v))
    (hcontr : L * maxFractionalFactor α T < 1) :
    ∃ X : ℝ → EuclideanSpace ℝ (Fin 8),
      IsIncommensurateVolterraSolutionOn α (fun _ ↦ G) X₀ T X ∧
      ∀ Y : ℝ → EuclideanSpace ℝ (Fin 8),
        IsIncommensurateVolterraSolutionOn α (fun _ ↦ G) X₀ T Y → EqOn Y X (Icc 0 T) := by
  have hL2_nn : 0 ≤ Real.sqrt 8 * L := mul_nonneg (Real.sqrt_nonneg _) hL
  have hG_lip2 : LipschitzWith (Real.sqrt 8 * L).toNNReal G := by
    refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
    rw [Real.coe_toNNReal _ hL2_nn, dist_eq_norm, dist_eq_norm]
    calc ‖G u - G v‖
        ≤ Real.sqrt 8 * infNorm (G u - G v) := norm_le_sqrt_eight_mul_infNorm _
      _ ≤ Real.sqrt 8 * (L * infNorm (u - v)) :=
        mul_le_mul_of_nonneg_left (hG_lip u v) (Real.sqrt_nonneg _)
      _ ≤ Real.sqrt 8 * (L * ‖u - v‖) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (infNorm_le_norm _) hL) (Real.sqrt_nonneg _)
      _ = (Real.sqrt 8 * L) * ‖u - v‖ := by ring
  obtain ⟨X, hX_sol, _⟩ := existsUnique_incommensurateVolterraSolutionOn_of_lipschitz
    (f := fun _ ↦ G) hα hT (fun _ ↦ continuousOn_const) (fun _ _ ↦ hG_lip2) X₀
  refine ⟨X, hX_sol, fun Y hY_sol t ht ↦ ?_⟩
  have hdiff_le : supInfNormOnIcc T (Y - X) ≤
      (L * maxFractionalFactor α T) * supInfNormOnIcc T (Y - X) := by
    refine supInfNormOnIcc_le hT fun s hs ↦ ?_
    change infNorm (Y s - X s) ≤ _; rw [hY_sol.2 s hs, hX_sol.2 s hs]
    exact infNorm_incommensurateVolterraOp_sub_le (D := univ) X₀ hα hL
      hG_lip2.continuous.continuousOn (fun u _ v _ ↦ hG_lip u v) hY_sol.1 hX_sol.1
      (fun _ _ ↦ mem_univ _) (fun _ _ ↦ mem_univ _) hs
  have hsup_nn : 0 ≤ supInfNormOnIcc T (Y - X) :=
    supInfNormOnIcc_nonneg hT (hY_sol.1.sub hX_sol.1)
  have hsup_zero : supInfNormOnIcc T (Y - X) = 0 := by nlinarith
  have hpt : infNorm (Y t - X t) ≤ 0 :=
    hsup_zero ▸ infNorm_le_supInfNormOnIcc (hY_sol.1.sub hX_sol.1) ht
  ext i
  have hi : |Y t i - X t i| ≤ 0 := by
    simpa only [PiLp.sub_apply] using (abs_apply_le_infNorm (Y t - X t) i).trans hpt
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hi)
private lemma infNorm_covidVectorField_sub_le_boxCube (p : CovidParams) {R : ℝ}
    (hN : 0 < p.N) (hR : 0 ≤ R) {u v : EuclideanSpace ℝ (Fin 8)}
    (hu : u ∈ ODE.boxCube (Fin 8) 0 R) (hv : v ∈ ODE.boxCube (Fin 8) 0 R) :
    infNorm (covidVectorField p u - covidVectorField p v) ≤
      Real.sqrt 8 * ((4 * R / p.N) * ‖linMapA1 p‖ + ‖linMapA2 p‖) * infNorm (u - v) := by
  have hK_nn : 0 ≤ (4 * R / p.N) * ‖linMapA1 p‖ + ‖linMapA2 p‖ := by positivity
  have hlip := (lipschitzOnWith_covidVectorField_boxCube p hN hR).dist_le_mul u hu v hv
  rw [Real.coe_toNNReal _ hK_nn, dist_eq_norm, dist_eq_norm] at hlip
  calc infNorm (covidVectorField p u - covidVectorField p v)
      ≤ ‖covidVectorField p u - covidVectorField p v‖ := infNorm_le_norm _
    _ ≤ ((4 * R / p.N) * ‖linMapA1 p‖ + ‖linMapA2 p‖) * ‖u - v‖ := hlip
    _ ≤ ((4 * R / p.N) * ‖linMapA1 p‖ + ‖linMapA2 p‖) * (Real.sqrt 8 * infNorm (u - v)) :=
      mul_le_mul_of_nonneg_left (norm_le_sqrt_eight_mul_infNorm _) hK_nn
    _ = Real.sqrt 8 * ((4 * R / p.N) * ‖linMapA1 p‖ + ‖linMapA2 p‖) * infNorm (u - v) := by ring
/-- **Theorem 4.5 instantiated on the COVID-19 Volterra system with strictly positive initial
data**: for nonnegative parameters $p$ (`p.IsNonneg`), incommensurate fractional orders
$\alpha_i \in (0, 1]$, and strictly positive initial state $X_0 \in (0, \infty)^8$, there exists a
unique continuous Volterra solution $X$ on $[0, T]$, and all eight compartments stay strictly
positive on $[0, T]$. -/
theorem theorem4_5_covid_existsUnique_positive_volterra {p : CovidParams} (hp : p.IsNonneg)
    {α : Fin 8 → ℝ} (hα0 : ∀ i, 0 < α i) (hα1 : ∀ i, α i ≤ 1) {T : ℝ}
    {X₀ : EuclideanSpace ℝ (Fin 8)} (hX₀ : ∀ i : Fin 8, 0 < X₀ i) :
    ∃ X : ℝ → EuclideanSpace ℝ (Fin 8),
      IsIncommensurateVolterraSolutionOn α (fun _ ↦ covidVectorField p) X₀ T X ∧
      (∀ t ∈ Icc 0 T, ∀ i : Fin 8, 0 < X t i) ∧
      ∀ Y : ℝ → EuclideanSpace ℝ (Fin 8),
        IsIncommensurateVolterraSolutionOn α (fun _ ↦ covidVectorField p) X₀ T Y →
        EqOn Y X (Icc 0 T) := by
  obtain ⟨X, hX_sol, -⟩ :=
    existsUnique_global_covid_volterra_solution hp hα0 hα1 (fun i ↦ (hX₀ i).le)
  have hX_on : IsIncommensurateVolterraSolutionOn α (fun _ ↦ covidVectorField p) X₀ T X :=
    hX_sol.restrict T
  exact ⟨X, hX_on, covid_volterraOn_pos_of_pos_init hp hα0 hα1 hX₀ hX_on,
    fun Y hY ↦ eqOn_covid_volterra_solutionOn p hp.N_pos hα0 hY hX_on⟩
/-- **Theorem 4.5 — Picard contraction estimate for `covidPicardOp` on
`ODE.boxCube (Fin 8) 0 R`**: for $p.N > 0$, $R \ge 0$, $\alpha_i > 0$, $T \ge 0$, and continuous
trajectories $X, X^* : [0, T] \to [0, R]^8$, the Picard operator satisfies the uniform $\ell^\infty$
contraction estimate with Lipschitz factor
$L_R = \sqrt{8}\left(\frac{4 R}{p.N} \|A_1\| + \|A_2\|\right)$. -/
theorem theorem4_5_covid_picard_contraction (p : CovidParams) {α : Fin 8 → ℝ} {T R : ℝ}
    (X₀ : EuclideanSpace ℝ (Fin 8)) {X XStar : ℝ → EuclideanSpace ℝ (Fin 8)}
    (hN : 0 < p.N) (hR : 0 ≤ R) (hα : ∀ i, 0 < α i) (hT : 0 ≤ T)
    (hX_cont : ContinuousOn X (Icc 0 T)) (hXStar_cont : ContinuousOn XStar (Icc 0 T))
    (hX_box : ∀ t ∈ Icc 0 T, X t ∈ ODE.boxCube (Fin 8) 0 R)
    (hXStar_box : ∀ t ∈ Icc 0 T, XStar t ∈ ODE.boxCube (Fin 8) 0 R) :
    supInfNormOnIcc T (covidPicardOp α p X₀ X - covidPicardOp α p X₀ XStar) ≤
      Real.sqrt 8 * ((4 * R / p.N) * ‖linMapA1 p‖ + ‖linMapA2 p‖) *
        maxFractionalFactor α T * supInfNormOnIcc T (X - XStar) :=
  supInfNormOnIcc_incommensurateVolterraOp_sub_le (D := ODE.boxCube (Fin 8) 0 R) X₀ hα
    (by positivity) hT (contDiff_covidVectorField p (n := ⊤)).continuous.continuousOn
    (fun _ hu _ hv ↦ infNorm_covidVectorField_sub_le_boxCube p hN hR hu hv)
    hX_cont hXStar_cont hX_box hXStar_box
end Theorem45Picard

/-! ### 4. Theorem 4.6 — Ulam–Hyers and Generalized Ulam–Hyers Stability -/

section Theorem46UlamHyers
/-- Predicate asserting that $\bar{X} : \mathbb{R} \to \mathbb{R}^8$ satisfies the fractional
Caputo differential inequality \eqref{eq:10} (line 828) on $[0, T]$ with tolerance vector
$\epsilon : \mathrm{Fin}\,8 \to \mathbb{R}$. -/
def SatisfiesCaputoPerturbationOn (α : Fin 8 → ℝ)
    (G : EuclideanSpace ℝ (Fin 8) → EuclideanSpace ℝ (Fin 8))
    (T : ℝ) (ε : Fin 8 → ℝ) (XBar : ℝ → EuclideanSpace ℝ (Fin 8)) : Prop :=
  ∀ t ∈ Icc 0 T, ∀ i : Fin 8,
    |incommensurateCaputoDeriv α XBar t i - G (XBar t) i| ≤ ε i
/-- Unfolding equivalence for `SatisfiesCaputoPerturbationOn`. -/
@[simp, grind =] theorem satisfiesCaputoPerturbationOn_iff {α : Fin 8 → ℝ}
    {G : EuclideanSpace ℝ (Fin 8) → EuclideanSpace ℝ (Fin 8)}
    {T : ℝ} {ε : Fin 8 → ℝ} {XBar : ℝ → EuclideanSpace ℝ (Fin 8)} :
    SatisfiesCaputoPerturbationOn α G T ε XBar ↔
      ∀ t ∈ Icc 0 T, ∀ i : Fin 8,
        |incommensurateCaputoDeriv α XBar t i - G (XBar t) i| ≤ ε i := Iff.rfl
/-- **Perturbation characterization of \eqref{eq:10}** (lines 833–840): $\bar{X}$ satisfies
\eqref{eq:10} on $[0, T]$ iff there exists a perturbation $h$ with $|h_i(t)| \le \epsilon_i$ and
${}^{\mathrm{C}} D^{(\alpha)}_{0^+} \bar{X}(t) = G(\bar{X}(t)) + h(t)$ on $[0, T]$. -/
theorem satisfiesCaputoPerturbationOn_iff_exists_perturbation (α : Fin 8 → ℝ)
    (G : EuclideanSpace ℝ (Fin 8) → EuclideanSpace ℝ (Fin 8))
    (T : ℝ) (ε : Fin 8 → ℝ) (XBar : ℝ → EuclideanSpace ℝ (Fin 8)) :
    SatisfiesCaputoPerturbationOn α G T ε XBar ↔
      ∃ h : ℝ → EuclideanSpace ℝ (Fin 8),
        (∀ t ∈ Icc 0 T, ∀ i : Fin 8, |h t i| ≤ ε i) ∧
        (∀ t ∈ Icc 0 T, incommensurateCaputoDeriv α XBar t = G (XBar t) + h t) := by
  constructor
  · intro hpert
    refine ⟨fun t ↦ incommensurateCaputoDeriv α XBar t - G (XBar t),
      fun t ht i ↦ by simpa only [PiLp.sub_apply] using hpert t ht i,
      fun t _ ↦ (add_sub_cancel (G (XBar t)) (incommensurateCaputoDeriv α XBar t)).symm⟩
  · rintro ⟨h, hbound, heq⟩ t ht i
    have hsub : incommensurateCaputoDeriv α XBar t i - G (XBar t) i = h t i := by
      have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 8) ↦ v i) (heq t ht)
      dsimp only [PiLp.add_apply] at h1; linarith
    rw [hsub]; exact hbound t ht i
/-- Predicate asserting that $\bar{X} : \mathbb{R} \to \mathbb{R}^8$ is continuous on $[0, T]$ and
satisfies the associated fractional Volterra integral inequality \eqref{eq:32} (lines 845–851). -/
def SatisfiesIntegralPerturbationOn (α : Fin 8 → ℝ)
    (G : EuclideanSpace ℝ (Fin 8) → EuclideanSpace ℝ (Fin 8))
    (T : ℝ) (ε : Fin 8 → ℝ) (XBar : ℝ → EuclideanSpace ℝ (Fin 8)) : Prop :=
  ContinuousOn XBar (Icc 0 T) ∧
    ∀ t ∈ Icc 0 T, ∀ i : Fin 8,
      |XBar t i - incommensurateVolterraOp α (fun _ ↦ G) (XBar 0) XBar t i| ≤
        (T ^ (α i) / Real.Gamma (α i + 1)) * ε i
/-- Unfolding equivalence for `SatisfiesIntegralPerturbationOn`. -/
@[simp, grind =] theorem satisfiesIntegralPerturbationOn_iff {α : Fin 8 → ℝ}
    {G : EuclideanSpace ℝ (Fin 8) → EuclideanSpace ℝ (Fin 8)}
    {T : ℝ} {ε : Fin 8 → ℝ} {XBar : ℝ → EuclideanSpace ℝ (Fin 8)} :
    SatisfiesIntegralPerturbationOn α G T ε XBar ↔
      ContinuousOn XBar (Icc 0 T) ∧
        ∀ t ∈ Icc 0 T, ∀ i : Fin 8,
          |XBar t i - incommensurateVolterraOp α (fun _ ↦ G) (XBar 0) XBar t i| ≤
            (T ^ (α i) / Real.Gamma (α i + 1)) * ε i := Iff.rfl
/-- **Derivation of the integral inequality \eqref{eq:32} from the Caputo differential inequality
\eqref{eq:10}** (lines 841–851). -/
theorem satisfiesIntegralPerturbationOn_of_caputo_perturbation {α : Fin 8 → ℝ}
    {G : EuclideanSpace ℝ (Fin 8) → EuclideanSpace ℝ (Fin 8)}
    {T : ℝ} {ε : Fin 8 → ℝ} {XBar : ℝ → EuclideanSpace ℝ (Fin 8)}
    (hα0 : ∀ i, 0 < α i) (hα1 : ∀ i, α i < 1) (hG_cont : Continuous G)
    (hXBar_c1 : ∀ i, ContDiffOn ℝ 1 (fun t ↦ XBar t i) (Icc 0 T))
    (hpert : SatisfiesCaputoPerturbationOn α G T ε XBar) :
    SatisfiesIntegralPerturbationOn α G T ε XBar := by
  have hXBar_cont : ContinuousOn XBar (Icc 0 T) := by
    change ContinuousOn ((EuclideanSpace.equiv (Fin 8) ℝ).symm ∘ fun t i ↦ XBar t i) (Icc 0 T)
    exact (EuclideanSpace.equiv (Fin 8) ℝ).symm.continuous.comp_continuousOn
      (continuousOn_pi.mpr fun i ↦ (hXBar_c1 i).continuousOn)
  refine ⟨hXBar_cont, fun t ht i ↦ ?_⟩
  have hT_nn : 0 ≤ T := ht.1.trans ht.2
  have hε_nn : 0 ≤ ε i := (abs_nonneg _).trans (hpert t ht i)
  have hGi : 0 < Real.Gamma (α i + 1) := Real.Gamma_pos_of_pos (by linarith [hα0 i])
  rcases ht.1.eq_or_lt with ht0 | ht_pos
  · subst ht0; rw [incommensurateVolterraOp_zero_time, sub_self, abs_zero]
    exact mul_nonneg (div_nonneg (Real.rpow_nonneg hT_nn _) hGi.le) hε_nn
  · have hT_pos : 0 < T := ht_pos.trans_le ht.2
    have hderiv_cont : ContinuousOn (derivWithin (fun u ↦ XBar u i) (Icc 0 T)) (Icc 0 T) :=
      (hXBar_c1 i).continuousOn_derivWithin (uniqueDiffOn_Icc hT_pos) le_rfl
    have hcap_eq : EqOn (MeasureTheory.caputoDeriv (α i) 0 (fun u ↦ XBar u i))
        (MeasureTheory.riemannLiouvilleIntegral (1 - α i) 0
          (derivWithin (fun u ↦ XBar u i) (Icc 0 T))) (Ioo 0 t) := fun s hs ↦ by
      rw [MeasureTheory.caputoDeriv_def]
      exact MeasureTheory.riemannLiouvilleIntegral_congr fun u hu ↦
        (derivWithin_of_mem_nhds (Icc_mem_nhds hu.1 (hu.2.trans (hs.2.trans_le ht.2)))).symm
    have hcap_int : MeasureTheory.RiemannLiouvilleIntegrable (α i) 0
        (MeasureTheory.caputoDeriv (α i) 0 (fun u ↦ XBar u i)) t := by
      have hint_proxy := MeasureTheory.ContinuousOn.riemannLiouvilleIntegrable (hα0 i)
        ((MeasureTheory.continuousOn_riemannLiouvilleIntegral (sub_pos.mpr (hα1 i)) hT_nn
          hderiv_cont).mono (Icc_subset_Icc_right ht.2))
      rw [MeasureTheory.riemannLiouvilleIntegrable_iff] at hint_proxy ⊢
      refine hint_proxy.congr_fun (fun s hs ↦ ?_) measurableSet_Ioo
      dsimp only; rw [hcap_eq hs]
    have hG_int : MeasureTheory.RiemannLiouvilleIntegrable (α i) 0 (fun s ↦ G (XBar s) i) t :=
      MeasureTheory.ContinuousOn.riemannLiouvilleIntegrable (hα0 i)
        ((((EuclideanSpace.proj i).continuous.comp hG_cont).comp_continuousOn hXBar_cont).mono
          (Icc_subset_Icc_right ht.2))
    have hftc := MeasureTheory.riemannLiouvilleIntegral_caputoDeriv (hα0 i) (hα1 i) (hXBar_c1 i) ht
    have hrew : XBar t i - incommensurateVolterraOp α (fun _ ↦ G) (XBar 0) XBar t i =
        MeasureTheory.riemannLiouvilleIntegral (α i) 0
          (fun s ↦ MeasureTheory.caputoDeriv (α i) 0 (fun u ↦ XBar u i) s - G (XBar s) i) t := by
      rw [incommensurateVolterraOp_apply]
      have hsub := MeasureTheory.riemannLiouvilleIntegral_sub hcap_int hG_int
      change MeasureTheory.riemannLiouvilleIntegral (α i) 0
        (fun s ↦ MeasureTheory.caputoDeriv (α i) 0 (fun u ↦ XBar u i) s - G (XBar s) i) t = _
        at hsub
      rw [hsub, hftc]; ring
    rw [hrew, ← Real.norm_eq_abs]
    have hrl := MeasureTheory.norm_riemannLiouvilleIntegral_le
      (f := fun s ↦ MeasureTheory.caputoDeriv (α i) 0 (fun u ↦ XBar u i) s - G (XBar s) i)
      (M := ε i) (hα0 i) ht.1 fun s hs ↦ by
      rw [Real.norm_eq_abs, ← incommensurateCaputoDeriv_apply]
      exact hpert s ⟨hs.1.le, hs.2.le.trans ht.2⟩ i
    rw [sub_zero, mul_comm (ε i), mul_div_right_comm] at hrl
    exact hrl.trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (Real.rpow_le_rpow ht.1 ht.2 (hα0 i).le) hGi.le) hε_nn)
/-- Maximum perturbation tolerance $\bar{\epsilon} = \max_{1 \le i \le 8} \epsilon_i$ (line 914). -/
noncomputable def epsMax (ε : Fin 8 → ℝ) : ℝ := Finset.univ.sup' Finset.univ_nonempty ε
/-- Definitional unfolding of `epsMax`. -/
theorem epsMax_def (ε : Fin 8 → ℝ) : epsMax ε = Finset.univ.sup' Finset.univ_nonempty ε := rfl
/-- For every coordinate $i$, `ε i ≤ epsMax ε`. -/
theorem le_epsMax (ε : Fin 8 → ℝ) (i : Fin 8) : ε i ≤ epsMax ε :=
  Finset.le_sup' ε (Finset.mem_univ i)
/-- The generalized Ulam–Hyers stability constant
$\Sigma_G = \max_{i \in \{S, E, I, P, A, H, R, F\}}
\frac{T^{\alpha_i}}{\Gamma(\alpha_i + 1) - T^{\alpha_i} \Sigma}$ (equation (24), line 920). -/
noncomputable def ulamHyersConstantSigmaG (α : Fin 8 → ℝ) (T σ : ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty
    (fun i ↦ T ^ (α i) / (Real.Gamma (α i + 1) - T ^ (α i) * σ))
/-- Definitional unfolding of `ulamHyersConstantSigmaG`. -/
theorem ulamHyersConstantSigmaG_def (α : Fin 8 → ℝ) (T σ : ℝ) :
    ulamHyersConstantSigmaG α T σ =
      Finset.univ.sup' Finset.univ_nonempty
        (fun i ↦ T ^ (α i) / (Real.Gamma (α i + 1) - T ^ (α i) * σ)) := rfl
/-- **Exact algebraic identity for $\Sigma_G$**: whenever $\alpha_i > 0$, $\sigma \ge 0$, and
$\sigma \cdot \mathrm{maxFractionalFactor}\,\alpha\,T < 1$,
$\Sigma_G = \frac{\mathrm{maxFractionalFactor}\,\alpha\,T}
{1 - \sigma \cdot \mathrm{maxFractionalFactor}\,\alpha\,T}$. -/
theorem ulamHyersConstantSigmaG_eq_div {α : Fin 8 → ℝ} {T σ : ℝ}
    (hα : ∀ i, 0 < α i) (hσ : 0 ≤ σ) (hcontr : σ * maxFractionalFactor α T < 1) :
    ulamHyersConstantSigmaG α T σ =
      maxFractionalFactor α T / (1 - σ * maxFractionalFactor α T) := by
  have h1M : 0 < 1 - σ * maxFractionalFactor α T := sub_pos.mpr hcontr
  have hterm_eq (i : Fin 8) :
      T ^ (α i) / (Real.Gamma (α i + 1) - T ^ (α i) * σ) =
        (T ^ (α i) / Real.Gamma (α i + 1)) /
          (1 - σ * (T ^ (α i) / Real.Gamma (α i + 1))) := by
    have hGi : 0 < Real.Gamma (α i + 1) := Real.Gamma_pos_of_pos (by linarith [hα i])
    have hdenom : 1 - σ * (T ^ (α i) / Real.Gamma (α i + 1)) =
        (Real.Gamma (α i + 1) - T ^ (α i) * σ) / Real.Gamma (α i + 1) := by field_simp [hGi.ne']
    rw [hdenom, div_div_div_cancel_right₀ hGi.ne']
  have hterm_le (i : Fin 8) :
      T ^ (α i) / (Real.Gamma (α i + 1) - T ^ (α i) * σ) ≤
        maxFractionalFactor α T / (1 - σ * maxFractionalFactor α T) := by
    rw [hterm_eq i]
    let a := T ^ (α i) / Real.Gamma (α i + 1)
    let M := maxFractionalFactor α T
    have haM : a ≤ M := div_gamma_add_one_le_maxFractionalFactor α T i
    have h1a : 0 < 1 - σ * a := by
      have : σ * a ≤ σ * M := mul_le_mul_of_nonneg_left haM hσ
      linarith
    rw [div_le_div_iff₀ h1a h1M]; nlinarith
  apply le_antisymm
  · rw [ulamHyersConstantSigmaG_def, Finset.sup'_le_iff]; exact fun i _ ↦ hterm_le i
  · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun i ↦ T ^ (α i) / Real.Gamma (α i + 1))
    have hM_eq : maxFractionalFactor α T = T ^ (α i₀) / Real.Gamma (α i₀ + 1) := hi₀
    rw [hM_eq, ← hterm_eq i₀, ulamHyersConstantSigmaG_def]
    exact Finset.le_sup'
      (fun i ↦ T ^ (α i) / (Real.Gamma (α i + 1) - T ^ (α i) * σ)) (Finset.mem_univ i₀)
/-- Non-negativity of `ulamHyersConstantSigmaG α T σ`. -/
theorem ulamHyersConstantSigmaG_nonneg {α : Fin 8 → ℝ} {T σ : ℝ}
    (hα : ∀ i, 0 < α i) (hT : 0 ≤ T) (hσ : 0 ≤ σ)
    (hcontr : σ * maxFractionalFactor α T < 1) : 0 ≤ ulamHyersConstantSigmaG α T σ := by
  rw [ulamHyersConstantSigmaG_eq_div hα hσ hcontr]
  exact div_nonneg (maxFractionalFactor_nonneg hα hT) (sub_pos.mpr hcontr).le
/-- Strict positivity of `ulamHyersConstantSigmaG α T σ` for $T > 0$. -/
theorem ulamHyersConstantSigmaG_pos {α : Fin 8 → ℝ} {T σ : ℝ}
    (hα : ∀ i, 0 < α i) (hT : 0 < T) (hσ : 0 ≤ σ)
    (hcontr : σ * maxFractionalFactor α T < 1) : 0 < ulamHyersConstantSigmaG α T σ := by
  rw [ulamHyersConstantSigmaG_eq_div hα hσ hcontr]
  exact div_pos (maxFractionalFactor_pos hα hT) (sub_pos.mpr hcontr)
/-- **Theorem 4.6 (lines 878–923) — Quantitative Ulam–Hyers Stability Estimate**. -/
theorem theorem4_6_ulamHyers_bound {α : Fin 8 → ℝ}
    {G : EuclideanSpace ℝ (Fin 8) → EuclideanSpace ℝ (Fin 8)}
    {D : Set (EuclideanSpace ℝ (Fin 8))} {T σ : ℝ} {ε : Fin 8 → ℝ}
    {XBar X : ℝ → EuclideanSpace ℝ (Fin 8)}
    (hα : ∀ i, 0 < α i) (hT : 0 ≤ T) (hσ : 0 ≤ σ) (hG_cont : ContinuousOn G D)
    (hG_lip : ∀ u ∈ D, ∀ v ∈ D, infNorm (G u - G v) ≤ σ * infNorm (u - v))
    (hcontr : σ * maxFractionalFactor α T < 1)
    (hXBar : SatisfiesIntegralPerturbationOn α G T ε XBar)
    (hX : IsIncommensurateVolterraSolutionOn α (fun _ ↦ G) (XBar 0) T X)
    (hXBarD : ∀ t ∈ Icc 0 T, XBar t ∈ D) (hXD : ∀ t ∈ Icc 0 T, X t ∈ D) :
    supInfNormOnIcc T (XBar - X) ≤ ulamHyersConstantSigmaG α T σ * epsMax ε := by
  let M := maxFractionalFactor α T
  have hstep : supInfNormOnIcc T (XBar - X) ≤
      M * epsMax ε + (σ * M) * supInfNormOnIcc T (XBar - X) := by
    refine supInfNormOnIcc_le hT fun t ht ↦ ?_
    have hsplit : (XBar - X) t =
        (XBar t - incommensurateVolterraOp α (fun _ ↦ G) (XBar 0) XBar t) +
        (incommensurateVolterraOp α (fun _ ↦ G) (XBar 0) XBar t -
          incommensurateVolterraOp α (fun _ ↦ G) (XBar 0) X t) := by
      change XBar t - X t = _; rw [← hX.2 t ht]; abel
    rw [hsplit]; refine (infNorm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [infNorm_le_iff]; intro i; rw [PiLp.sub_apply]
      refine (hXBar.2 t ht i).trans ?_
      have hGi : 0 < Real.Gamma (α i + 1) := Real.Gamma_pos_of_pos (by linarith [hα i])
      have hfac_nn : 0 ≤ T ^ (α i) / Real.Gamma (α i + 1) :=
        div_nonneg (Real.rpow_nonneg hT _) hGi.le
      calc (T ^ (α i) / Real.Gamma (α i + 1)) * ε i
          ≤ (T ^ (α i) / Real.Gamma (α i + 1)) * epsMax ε :=
            mul_le_mul_of_nonneg_left (le_epsMax ε i) hfac_nn
        _ ≤ M * epsMax ε := by
            by_cases hT0 : T = 0
            · subst hT0; simp [M, maxFractionalFactor, Real.zero_rpow (hα _).ne']
            · have hT_pos : 0 < T := lt_of_le_of_ne hT (Ne.symm hT0)
              have hG0 : 0 < Real.Gamma (α 0 + 1) := Real.Gamma_pos_of_pos (by linarith [hα 0])
              have h0 := (abs_nonneg _).trans (hXBar.2 0 ⟨le_rfl, hT⟩ 0)
              have hε0 : 0 ≤ ε 0 := nonneg_of_mul_nonneg_right h0
                (div_pos (Real.rpow_pos_of_pos hT_pos _) hG0)
              exact mul_le_mul_of_nonneg_right
                (div_gamma_add_one_le_maxFractionalFactor α T i) (hε0.trans (le_epsMax ε 0))
    · exact infNorm_incommensurateVolterraOp_sub_le (X₀ := XBar 0) hα hσ hG_cont hG_lip
        hXBar.1 hX.1 hXBarD hXD ht
  have h1 : (1 - σ * M) * supInfNormOnIcc T (XBar - X) ≤ M * epsMax ε := by linarith
  have hpos : 0 < 1 - σ * M := sub_pos.mpr hcontr
  rw [ulamHyersConstantSigmaG_eq_div hα hσ hcontr, div_mul_eq_mul_div, le_div_iff₀ hpos, mul_comm]
  exact h1
/-- **Theorem 4.6 (lines 867–883) — Generalized Ulam–Hyers Stability**. -/
theorem theorem4_6_generalized_ulamHyers_stability {α : Fin 8 → ℝ}
    {G : EuclideanSpace ℝ (Fin 8) → EuclideanSpace ℝ (Fin 8)}
    {T σ : ℝ} (hα : ∀ i, 0 < α i) (hT : 0 ≤ T) (hσ : 0 ≤ σ)
    (hG_lip : ∀ u v, infNorm (G u - G v) ≤ σ * infNorm (u - v))
    (hcontr : σ * maxFractionalFactor α T < 1) :
    let Φ : ℝ → ℝ := fun e ↦ ulamHyersConstantSigmaG α T σ * e
    Continuous Φ ∧ Φ 0 = 0 ∧ (∀ e ≥ 0, 0 ≤ Φ e) ∧
      ∀ (ε : Fin 8 → ℝ) (XBar : ℝ → EuclideanSpace ℝ (Fin 8)),
        SatisfiesIntegralPerturbationOn α G T ε XBar →
        ∃ X : ℝ → EuclideanSpace ℝ (Fin 8),
          IsIncommensurateVolterraSolutionOn α (fun _ ↦ G) (XBar 0) T X ∧
          supInfNormOnIcc T (XBar - X) ≤ Φ (epsMax ε) := by
  intro Φ
  have hσG_nn : 0 ≤ ulamHyersConstantSigmaG α T σ :=
    ulamHyersConstantSigmaG_nonneg hα hT hσ hcontr
  have hL2_nn : 0 ≤ Real.sqrt 8 * σ := mul_nonneg (Real.sqrt_nonneg _) hσ
  have hG_cont : Continuous G := by
    refine (LipschitzWith.of_dist_le_mul (K := (Real.sqrt 8 * σ).toNNReal) fun u v ↦ ?_).continuous
    rw [Real.coe_toNNReal _ hL2_nn, dist_eq_norm, dist_eq_norm]
    calc ‖G u - G v‖
        ≤ Real.sqrt 8 * infNorm (G u - G v) := norm_le_sqrt_eight_mul_infNorm _
      _ ≤ Real.sqrt 8 * (σ * infNorm (u - v)) :=
        mul_le_mul_of_nonneg_left (hG_lip u v) (Real.sqrt_nonneg _)
      _ ≤ Real.sqrt 8 * (σ * ‖u - v‖) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (infNorm_le_norm _) hσ) (Real.sqrt_nonneg _)
      _ = (Real.sqrt 8 * σ) * ‖u - v‖ := by ring
  refine ⟨continuous_const.mul continuous_id, mul_zero _,
    fun e he ↦ mul_nonneg hσG_nn he, fun ε XBar hXBar ↦ ?_⟩
  obtain ⟨X, hX_sol, _⟩ := theorem4_5_existsUnique_volterra_solution
    (X₀ := XBar 0) hα hσ hT hG_lip hcontr
  exact ⟨X, hX_sol, theorem4_6_ulamHyers_bound (D := univ) hα hT hσ hG_cont.continuousOn
    (fun u _ v _ ↦ hG_lip u v) hcontr hXBar hX_sol (fun _ _ ↦ mem_univ _) (fun _ _ ↦ mem_univ _)⟩
/-- **Theorem 4.6 instantiated on the COVID-19 vector field on `feasibleRegion p.N`**. -/
theorem covid_feasible_generalized_ulamHyers_stability (p : CovidParams) (hN : 0 < p.N)
    {α : Fin 8 → ℝ} {T : ℝ} {ε : Fin 8 → ℝ} {XBar X : ℝ → EuclideanSpace ℝ (Fin 8)}
    (hα : ∀ i, 0 < α i) (hT : 0 ≤ T)
    (hcontr : (Real.sqrt 8 * p.coupledLipschitzConst) * maxFractionalFactor α T < 1)
    (hXBar : SatisfiesIntegralPerturbationOn α (covidVectorField p) T ε XBar)
    (hX : IsIncommensurateVolterraSolutionOn α (fun _ ↦ covidVectorField p) (XBar 0) T X)
    (hXBar_feas : ∀ t ∈ Icc 0 T, XBar t ∈ feasibleRegion p.N)
    (hX_feas : ∀ t ∈ Icc 0 T, X t ∈ feasibleRegion p.N) :
    supInfNormOnIcc T (XBar - X) ≤
      ulamHyersConstantSigmaG α T (Real.sqrt 8 * p.coupledLipschitzConst) * epsMax ε := by
  refine theorem4_6_ulamHyers_bound (D := feasibleRegion p.N) hα hT
    (mul_nonneg (Real.sqrt_nonneg _) p.coupledLipschitzConst_nonneg)
    (contDiff_covidVectorField p (n := ⊤)).continuous.continuousOn
    (fun u hu v hv ↦ ?_) hcontr hXBar hX hXBar_feas hX_feas
  calc infNorm (covidVectorField p u - covidVectorField p v)
      ≤ ‖covidVectorField p u - covidVectorField p v‖ := infNorm_le_norm _
    _ ≤ p.coupledLipschitzConst * ‖u - v‖ :=
      norm_covidVectorField_sub_le_coupledLipschitzConst_on_feasibleRegion p hN hu hv
    _ ≤ p.coupledLipschitzConst * (Real.sqrt 8 * infNorm (u - v)) :=
      mul_le_mul_of_nonneg_left (norm_le_sqrt_eight_mul_infNorm _) p.coupledLipschitzConst_nonneg
    _ = (Real.sqrt 8 * p.coupledLipschitzConst) * infNorm (u - v) := by ring
/-- **Theorem 4.6 on the unclamped nonnegative COVID-19 Volterra system** on $[0, R]^8$ without
assuming incommensurate $\Omega$-invariance. -/
theorem covid_generalized_ulamHyers_stability_of_nonneg {p : CovidParams} (hp : p.IsNonneg)
    {α : Fin 8 → ℝ} (hα0 : ∀ i, 0 < α i) (hα1 : ∀ i, α i ≤ 1) {T R : ℝ} (hT : 0 ≤ T) (hR : 0 ≤ R)
    {ε : Fin 8 → ℝ} {XBar : ℝ → EuclideanSpace ℝ (Fin 8)}
    (hXBar : SatisfiesIntegralPerturbationOn α (covidVectorField p) T ε XBar)
    (hXBar_box : ∀ t ∈ Icc 0 T, XBar t ∈ ODE.boxCube (Fin 8) 0 R)
    (hR_apriori : aprioriCovidVolterraBound p α (XBar 0) T ≤ R)
    (hcontr : Real.sqrt 8 * ((4 * R / p.N) * ‖linMapA1 p‖ + ‖linMapA2 p‖) *
      maxFractionalFactor α T < 1) :
    ∃ X : ℝ → EuclideanSpace ℝ (Fin 8),
      IsIncommensurateVolterraSolutionOn α (fun _ ↦ covidVectorField p) (XBar 0) T X ∧
      (∀ t ∈ Icc 0 T, X t ∈ ODE.nonnegOrthant (Fin 8)) ∧
      supInfNormOnIcc T (XBar - X) ≤ ulamHyersConstantSigmaG α T
        (Real.sqrt 8 * ((4 * R / p.N) * ‖linMapA1 p‖ + ‖linMapA2 p‖)) * epsMax ε := by
  have hXBar0_nn : XBar 0 ∈ ODE.nonnegOrthant (Fin 8) := fun i ↦ (hXBar_box 0 ⟨le_rfl, hT⟩ i).1
  obtain ⟨X, hX_sol, -⟩ := existsUnique_global_covid_volterra_solution hp hα0 hα1 hXBar0_nn
  have hX_on := hX_sol.restrict T
  have hX_nn := covid_volterraOn_mem_nonnegOrthant hp hα0 hα1 hXBar0_nn hX_on
  have hX_box : ∀ t ∈ Icc 0 T, X t ∈ ODE.boxCube (Fin 8) 0 R := fun t ht i ↦
    ⟨hX_nn t ht i, (le_abs_self (X t i)).trans ((abs_apply_le_infNorm (X t) i).trans
      ((infNorm_le_norm (X t)).trans
        ((norm_le_aprioriCovidVolterraBound hp hα0 hα1 hXBar0_nn hX_on ht).1.trans hR_apriori)))⟩
  exact ⟨X, hX_on, hX_nn, theorem4_6_ulamHyers_bound (D := ODE.boxCube (Fin 8) 0 R) hα0 hT
    (by have := hp.N_pos; positivity) (contDiff_covidVectorField p (n := ⊤)).continuous.continuousOn
    (fun _ hu _ hv ↦ infNorm_covidVectorField_sub_le_boxCube p hp.N_pos hR hu hv)
    hcontr hXBar hX_on hXBar_box hX_box⟩
/-- **Theorem 4.6 from the Caputo differential perturbation inequality \eqref{eq:10}** on the
unclamped nonnegative COVID-19 model. -/
theorem covid_generalized_ulamHyers_stability_of_caputo {p : CovidParams} (hp : p.IsNonneg)
    {α : Fin 8 → ℝ} (hα0 : ∀ i, 0 < α i) (hα1 : ∀ i, α i < 1) {T R : ℝ} (hT : 0 ≤ T) (hR : 0 ≤ R)
    {ε : Fin 8 → ℝ} {XBar : ℝ → EuclideanSpace ℝ (Fin 8)}
    (hXBar_c1 : ∀ i, ContDiffOn ℝ 1 (fun t ↦ XBar t i) (Icc 0 T))
    (hpert : SatisfiesCaputoPerturbationOn α (covidVectorField p) T ε XBar)
    (hXBar_box : ∀ t ∈ Icc 0 T, XBar t ∈ ODE.boxCube (Fin 8) 0 R)
    (hR_apriori : aprioriCovidVolterraBound p α (XBar 0) T ≤ R)
    (hcontr : Real.sqrt 8 * ((4 * R / p.N) * ‖linMapA1 p‖ + ‖linMapA2 p‖) *
      maxFractionalFactor α T < 1) :
    ∃ X : ℝ → EuclideanSpace ℝ (Fin 8),
      IsIncommensurateVolterraSolutionOn α (fun _ ↦ covidVectorField p) (XBar 0) T X ∧
      (∀ t ∈ Icc 0 T, X t ∈ ODE.nonnegOrthant (Fin 8)) ∧
      supInfNormOnIcc T (XBar - X) ≤ ulamHyersConstantSigmaG α T
        (Real.sqrt 8 * ((4 * R / p.N) * ‖linMapA1 p‖ + ‖linMapA2 p‖)) * epsMax ε :=
  covid_generalized_ulamHyers_stability_of_nonneg hp hα0 (fun i ↦ (hα1 i).le) hT hR
    (satisfiesIntegralPerturbationOn_of_caputo_perturbation hα0 hα1
      (contDiff_covidVectorField p (n := ⊤)).continuous hXBar_c1 hpert)
    hXBar_box hR_apriori hcontr
/-- **Non-degenerate joint-hypothesis witness for Theorems 4.5 and 4.6**: valid parameters $p$,
incommensurate orders $\alpha_i \in (0, 1)$, strictly positive $X_0$, $T > 0$, $R > 0$, $\varepsilon
> 0$, and non-stationary $C^1$ trajectory $\bar{X}$ in $[0, R]^8$ satisfying both
`SatisfiesCaputoPerturbationOn` and `SatisfiesIntegralPerturbationOn`, a priori/contraction bounds,
and the Theorem 4.5–4.6 conclusions. -/
theorem theorem4_5_and_4_6_nondegenerate_witness :
    ∃ (p : CovidParams) (α : Fin 8 → ℝ) (X₀ : EuclideanSpace ℝ (Fin 8)) (T R : ℝ)
      (ε : Fin 8 → ℝ) (XBar : ℝ → EuclideanSpace ℝ (Fin 8)),
      p.IsValid ∧ (∀ i : Fin 8, α i ∈ Ioo 0 1) ∧ (∃ i j : Fin 8, α i ≠ α j) ∧
      (∀ i : Fin 8, 0 < X₀ i) ∧ 0 < T ∧ 0 < R ∧ (∀ i : Fin 8, 0 < ε i) ∧
      XBar 0 = X₀ ∧ covidVectorField p (XBar 0) ≠ 0 ∧
      (∀ i : Fin 8, ContDiffOn ℝ 1 (fun t ↦ XBar t i) (Icc 0 T)) ∧
      SatisfiesCaputoPerturbationOn α (covidVectorField p) T ε XBar ∧
      SatisfiesIntegralPerturbationOn α (covidVectorField p) T ε XBar ∧
      (∀ t ∈ Icc 0 T, XBar t ∈ ODE.boxCube (Fin 8) 0 R) ∧
      aprioriCovidVolterraBound p α (XBar 0) T ≤ R ∧
      Real.sqrt 8 * ((4 * R / p.N) * ‖linMapA1 p‖ + ‖linMapA2 p‖) *
        maxFractionalFactor α T < 1 ∧
      0 < ulamHyersConstantSigmaG α T
        (Real.sqrt 8 * ((4 * R / p.N) * ‖linMapA1 p‖ + ‖linMapA2 p‖)) ∧
      ∃ X : ℝ → EuclideanSpace ℝ (Fin 8),
        IsIncommensurateVolterraSolutionOn α (fun _ ↦ covidVectorField p) X₀ T X ∧
        (∀ t ∈ Icc 0 T, ∀ i : Fin 8, 0 < X t i) := by
  let p := sampleLipschitzCounterexampleParams
  have hp := sampleLipschitzCounterexampleParams_isValid
  let α : Fin 8 → ℝ := fun i ↦ if i = 0 then 3 / 4 else 1 / 2
  have hα_mem : ∀ i : Fin 8, α i ∈ Ioo 0 1 := fun i ↦ by dsimp only [α]; split_ifs <;> norm_num
  let X₀ : EuclideanSpace ℝ (Fin 8) := WithLp.toLp 2 fun _ : Fin 8 ↦ 1
  have hX₀_pos : ∀ i : Fin 8, 0 < X₀ i := fun _ ↦ by simp [X₀]
  let R : ℝ := aprioriCovidVolterraBound p α X₀ 1 + 1
  have hl_nn : 0 ≤ (stateS X₀ / p.N) * ‖linMapA1 p‖ + ‖linMapA2 p‖ := by
    have := hp.N_pos; have hS0 : 0 ≤ stateS X₀ := (hX₀_pos 0).le; positivity
  have hR_nn : 0 ≤ aprioriCovidVolterraBound p α X₀ 1 :=
    aprioriVolterraBound_nonneg X₀ (fun i ↦ (hα_mem i).1) le_rfl hl_nn zero_le_one
  have hR_pos : 0 < R := by linarith
  let L : ℝ := Real.sqrt 8 * ((4 * R / p.N) * ‖linMapA1 p‖ + ‖linMapA2 p‖)
  have hL_nn : 0 ≤ L := by have := hp.N_pos; positivity
  let c : ℝ := 1 / (2 * (L + 1)); have hc_pos : 0 < c := by positivity
  let gMin : ℝ := min (Real.Gamma (3 / 4 + 1)) (Real.Gamma (1 / 2 + 1))
  have hgMin_pos : 0 < gMin :=
    lt_min (Real.Gamma_pos_of_pos (by norm_num)) (Real.Gamma_pos_of_pos (by norm_num))
  let T : ℝ := min 1 ((c * gMin) ^ 2)
  have hT_pos : 0 < T := lt_min zero_lt_one (sq_pos_of_pos (mul_pos hc_pos hgMin_pos))
  have hT_le1 : T ≤ 1 := min_le_left _ _
  have hR_ap : aprioriCovidVolterraBound p α X₀ T ≤ R := by
    have hle : aprioriCovidVolterraBound p α X₀ T ≤ aprioriCovidVolterraBound p α X₀ 1 := by
      rw [aprioriCovidVolterraBound_def, aprioriCovidVolterraBound_def,
        aprioriVolterraBound_def, aprioriVolterraBound_def]
      have hw : volterraKernelWeight α T = volterraKernelWeight α 1 := by
        rw [volterraKernelWeight_def, volterraKernelWeight_def, max_eq_right hT_le1, max_self]
      rw [hw]
      have hg_mono := gronwallAmplification_mono (alphaMin_pos (fun i ↦ (hα_mem i).1))
        (mul_nonneg (volterraKernelWeight_pos (fun i ↦ (hα_mem i).1) 1).le hl_nn) hT_pos.le hT_le1
      simp only [mul_zero, zero_mul, zero_div, add_zero]
      exact mul_le_mul_of_nonneg_right hg_mono (norm_nonneg X₀)
    linarith
  have hM_le : maxFractionalFactor α T ≤ c := by
    rw [maxFractionalFactor_def, Finset.sup'_le_iff]; intro i _
    have hT_pow : T ^ (α i) ≤ T ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge hT_pos hT_le1 (by dsimp only [α]; split_ifs <;> norm_num)
    have hT_half : T ^ (1 / 2 : ℝ) ≤ c * gMin := by
      calc T ^ (1 / 2 : ℝ) ≤ ((c * gMin) ^ 2) ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow hT_pos.le (min_le_right _ _) (by norm_num)
        _ = c * gMin := by
            rw [← Real.rpow_natCast (c * gMin) 2,
              ← Real.rpow_mul (mul_nonneg hc_pos.le hgMin_pos.le)]; norm_num
    have hGi_ge : gMin ≤ Real.Gamma (α i + 1) := by
      dsimp only [α, gMin]; split_ifs <;> [exact min_le_left _ _; exact min_le_right _ _]
    rw [div_le_iff₀ (lt_of_lt_of_le hgMin_pos hGi_ge)]
    exact (hT_pow.trans hT_half).trans (mul_le_mul_of_nonneg_left hGi_ge hc_pos.le)
  have hcontr : L * maxFractionalFactor α T < 1 := by
    calc L * maxFractionalFactor α T ≤ L * c := mul_le_mul_of_nonneg_left hM_le hL_nn
      _ = L / (2 * (L + 1)) := by dsimp only [c]; ring
      _ < 1 := by rw [div_lt_one (by positivity)]; linarith
  let ε : Fin 8 → ℝ := fun i ↦ |covidVectorField p X₀ i| + 1
  let XBar : ℝ → EuclideanSpace ℝ (Fin 8) := fun _ ↦ X₀
  have hXBar_ne : covidVectorField p (XBar 0) ≠ 0 := fun h0 ↦ by
    have h7 := congrArg (fun v : EuclideanSpace ℝ (Fin 8) ↦ v 7) h0
    norm_num [XBar, X₀, p, sampleLipschitzCounterexampleParams, covidVectorField_apply_seven,
      stateI_def, stateP_def, stateA_def, stateH_def] at h7
  have hpert : SatisfiesCaputoPerturbationOn α (covidVectorField p) T ε XBar := fun t _ i ↦ by
    rw [incommensurateCaputoDeriv_const, PiLp.zero_apply, zero_sub, abs_neg]; linarith
  have hint := satisfiesIntegralPerturbationOn_of_caputo_perturbation (fun i ↦ (hα_mem i).1)
    (fun i ↦ (hα_mem i).2) (contDiff_covidVectorField p (n := ⊤)).continuous
    (fun _ ↦ contDiffOn_const) hpert
  obtain ⟨X, hX_sol, hX_pos, -⟩ := theorem4_5_covid_existsUnique_positive_volterra
    hp.isNonneg (fun i ↦ (hα_mem i).1) (fun i ↦ (hα_mem i).2.le) hX₀_pos (T := T)
  exact ⟨p, α, X₀, T, R, ε, XBar, hp, hα_mem, ⟨0, 1, by norm_num [α]⟩, hX₀_pos, hT_pos, hR_pos,
    fun _ ↦ by dsimp only [ε]; positivity, rfl, hXBar_ne, fun _ ↦ contDiffOn_const, hpert, hint,
    fun _ _ i ↦ ⟨(hX₀_pos i).le, by change (1 : ℝ) ≤ R; linarith⟩, hR_ap, hcontr,
    ulamHyersConstantSigmaG_pos (fun i ↦ (hα_mem i).1) hT_pos hL_nn hcontr, X, hX_sol, hX_pos⟩
end Theorem46UlamHyers

end Papers.arxiv_2501_03428
