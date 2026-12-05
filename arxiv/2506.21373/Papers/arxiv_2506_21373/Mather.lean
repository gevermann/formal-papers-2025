module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yurii Averboukh, "Proximal aiming in weak
   KAM theory with nonsmooth Lagrangian", arXiv:2506.21373, https://arxiv.org/abs/2506.21373v2.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_21373.Mollification
public import Papers.arxiv_2506_21373.WeakKAM

/-!
# Existence of Mather Measures and Mañé Critical Value Identity

This module combines the periodic Hamilton–Jacobi viscosity solution existence theorem of
`WeakKAM` with the torus mollification and Prokhorov occupation-measure variational bounds of
`Mollification` to establish the unconditional existence of Mather minimizing probability measures
and the Mañé critical value action identity for continuous superlinear Lagrangians on
`UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)`, under standard Lean axioms:

- **Unconditional Mather measure existence**: `exists_isMatherMeasure` proves that every
  continuous superlinear Lagrangian `L` admits a holonomic probability measure `μ` minimizing
  `measureActionEReal L` over all holonomic probability measures, without assuming a priori that a
  viscosity solution is given.
- **Mañé critical value action identity**: `measureActionEReal_eq_neg_maneCriticalValue` and
  `integral_eq_neg_maneCriticalValue` prove that whenever `H_bar` is a Mañé critical value of `L`
  and `μ` is a Mather measure of `L`, the Lagrangian `L` is `μ`-integrable and
  `∫ xv, L xv ∂μ = -H_bar`.
- **Combined characterization and non-degenerate nonsmooth witness**:
  `mather_existence_and_mane_critical_value` packages both conclusions of the Mather measure
  theorem, and `isMatherMeasure_dirac_zero_nonsmoothModelLagrangian` exhibits an explicit Mather
  measure for the nonsmooth model Lagrangian `nonsmoothModelLagrangian d` (`[NeZero d]`).

## Main declarations

- `Papers.arxiv_2506_21373.exists_isMatherMeasure`
- `Papers.arxiv_2506_21373.measureActionEReal_eq_neg_maneCriticalValue`
- `Papers.arxiv_2506_21373.integrable_of_isMatherMeasure`
- `Papers.arxiv_2506_21373.integral_eq_neg_maneCriticalValue`
- `Papers.arxiv_2506_21373.mather_existence_and_mane_critical_value`
- `Papers.arxiv_2506_21373.isMatherMeasure_dirac_zero_nonsmoothModelLagrangian`

## Source correspondence

From `th49_aiming_weak_KAM_en_ba.tex`:
- `\label{mather:th:mather}`: `exists_isMatherMeasure`,
  `measureActionEReal_eq_neg_maneCriticalValue`, `integrable_of_isMatherMeasure`,
  `integral_eq_neg_maneCriticalValue`, `mather_existence_and_mane_critical_value`

## Formalization notes

- In `\label{mather:th:mather}` (`arXiv:2506.21373v2`, line 479), the second sentence reads
  "Moreover, if $H$ is a Ma\~n\'e critical value", where $H$ is a typographical slip for the
  effective Hamiltonian constant $\overline{H}$ appearing on the right-hand side $-\overline{H}$ of
  line 480 (`IsManeCriticalValue L H_bar` in `integral_eq_neg_maneCriticalValue`).
-/

@[expose] public section

namespace Papers.arxiv_2506_21373

open MeasureTheory

/-! ### Unconditional Mather measure existence and Mañé critical value identity -/

section MatherTheorem

variable {d : ℕ}

/-- Unconditional existence of a Mather measure: every continuous superlinear Lagrangian `L` on
`UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)` admits a Mather probability measure `μ` with
`L` integrable against `μ`. -/
theorem exists_isMatherMeasure
    {L : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hL_cont : Continuous L) (hL_sup : IsSuperlinearLagrangian L) :
    ∃ μ : ProbabilityMeasure (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)),
      IsMatherMeasure L μ ∧
      Integrable L (μ : Measure (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d))) := by
  obtain ⟨φ, H_bar, hvisc⟩ := exists_isViscositySolution hL_cont hL_sup
  obtain ⟨μ, hμ, _, hμ_int, _⟩ := exists_isMatherMeasure_of_isViscositySolution hL_cont hL_sup hvisc
  exact ⟨μ, hμ, hμ_int⟩

/-- If `H_bar` is a Mañé critical value of a continuous superlinear Lagrangian `L` and `μ` is any
Mather measure of `L`, then `measureActionEReal L μ = ((-H_bar : ℝ) : EReal)`. -/
theorem measureActionEReal_eq_neg_maneCriticalValue
    {L : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ} {H_bar : ℝ}
    {μ : ProbabilityMeasure (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hL_cont : Continuous L) (hL_sup : IsSuperlinearLagrangian L)
    (hH : IsManeCriticalValue L H_bar) (hμ : IsMatherMeasure L μ) :
    measureActionEReal L μ = ((-H_bar : ℝ) : EReal) := by
  obtain ⟨φ, hvisc⟩ := isManeCriticalValue_iff.mp hH
  obtain ⟨μ₀, hμ₀, hμ₀_act, _, _⟩ :=
    exists_isMatherMeasure_of_isViscositySolution hL_cont hL_sup hvisc
  obtain ⟨hμ_hol, hμ_le⟩ := isMatherMeasure_iff_forall_le.mp hμ
  obtain ⟨hμ₀_hol, hμ₀_le⟩ := isMatherMeasure_iff_forall_le.mp hμ₀
  exact (le_antisymm (hμ_le μ₀ hμ₀_hol) (hμ₀_le μ hμ_hol)).trans hμ₀_act

/-- Every Mather measure `μ` of a continuous superlinear Lagrangian `L` renders `L` Bochner
integrable. -/
theorem integrable_of_isMatherMeasure
    {L : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    {μ : ProbabilityMeasure (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hL_cont : Continuous L) (hL_sup : IsSuperlinearLagrangian L)
    (hμ : IsMatherMeasure L μ) :
    Integrable L (μ : Measure (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d))) := by
  obtain ⟨H_bar, hH, _⟩ := exists_unique_isManeCriticalValue hL_cont hL_sup
  have hact := measureActionEReal_eq_neg_maneCriticalValue hL_cont hL_sup hH hμ
  by_contra hnot
  have htop := measureActionEReal_eq_top_of_not_integrable hL_cont hL_sup hnot
  rw [htop] at hact
  exact EReal.top_ne_coe _ hact

/-- If `H_bar` is a Mañé critical value of a continuous superlinear Lagrangian `L` and `μ` is any
Mather measure of `L`, then `L` is `μ`-integrable and
`∫ xv, L xv ∂μ = -H_bar`. -/
theorem integral_eq_neg_maneCriticalValue
    {L : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ} {H_bar : ℝ}
    {μ : ProbabilityMeasure (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hL_cont : Continuous L) (hL_sup : IsSuperlinearLagrangian L)
    (hH : IsManeCriticalValue L H_bar) (hμ : IsMatherMeasure L μ) :
    (∫ xv, L xv ∂(μ : Measure (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)))) = -H_bar := by
  have hint := integrable_of_isMatherMeasure hL_cont hL_sup hμ
  have hact := measureActionEReal_eq_neg_maneCriticalValue hL_cont hL_sup hH hμ
  rw [measureActionEReal_eq_integral hint] at hact
  exact EReal.coe_eq_coe_iff.mp hact

/-- Combined Mather measure theorem for a continuous superlinear Lagrangian `L` on
`UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)`: a Mather measure `μ` exists, and for every Mañé
critical value `H_bar` and every Mather measure `μ`, `L` is `μ`-integrable and
`∫ xv, L xv ∂μ = -H_bar`. -/
theorem mather_existence_and_mane_critical_value
    {L : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hL_cont : Continuous L) (hL_sup : IsSuperlinearLagrangian L) :
    (∃ μ : ProbabilityMeasure (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)),
      IsMatherMeasure L μ) ∧
    (∀ {H_bar : ℝ} {μ : ProbabilityMeasure (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d))},
      IsManeCriticalValue L H_bar → IsMatherMeasure L μ →
        Integrable L (μ : Measure (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d))) ∧
          (∫ xv, L xv ∂(μ : Measure (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)))) =
            -H_bar) :=
  ⟨let ⟨μ, hμ, _⟩ := exists_isMatherMeasure hL_cont hL_sup; ⟨μ, hμ⟩,
    fun hH hμ ↦ ⟨integrable_of_isMatherMeasure hL_cont hL_sup hμ,
      integral_eq_neg_maneCriticalValue hL_cont hL_sup hH hμ⟩⟩

end MatherTheorem

/-! ### Non-degenerate nonsmooth model Lagrangian Mather measure witness -/

section NonsmoothMatherWitness

variable {d : ℕ}

/-- On `nonsmoothModelLagrangian d` (`d ≠ 0`), the Dirac probability measure concentrated at
`(0, 0)` is a Mather measure with action `0 = -0`. -/
theorem isMatherMeasure_dirac_zero_nonsmoothModelLagrangian [NeZero d] :
    let L := nonsmoothModelLagrangian d
    let μ₀ : ProbabilityMeasure (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)) :=
      (Measure.dirac ((0 : UnitAddTorus (Fin d)),
        (0 : EuclideanSpace ℝ (Fin d)))).toProbabilityMeasure
    Continuous L ∧ IsSuperlinearLagrangian L ∧
      ¬ DifferentiableAt ℝ (fun v ↦ L (0, v)) 0 ∧
      ¬ DifferentiableAt ℝ (fun z ↦ L (Dynamics.toUnitAddTorus z, 0)) 0 ∧
      IsManeCriticalValue L 0 ∧ IsMatherMeasure L μ₀ ∧
      (∫ xv, L xv ∂(μ₀ : Measure (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)))) = -0 := by
  intro L μ₀
  have hcont : Continuous L := continuous_nonsmoothModelLagrangian
  have hsup : IsSuperlinearLagrangian L := isSuperlinearLagrangian_nonsmoothModelLagrangian
  have hcrit : IsManeCriticalValue L 0 := isManeCriticalValue_zero_nonsmoothModelLagrangian
  have hhol : IsHolonomicMeasure μ₀ := isHolonomicMeasure_dirac_zero
  have hint_eq :
      (∫ xv, L xv ∂(μ₀ : Measure (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)))) = -0 := by
    dsimp only [μ₀, L]
    rw [Measure.coe_toProbabilityMeasure, integral_dirac, nonsmoothModelLagrangian_apply]
    simp
  have hμ₀_int :
      Integrable L (μ₀ : Measure (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d))) := by
    dsimp only [μ₀]
    rw [Measure.coe_toProbabilityMeasure]
    exact integrable_dirac (by simp)
  have hact_eq : measureActionEReal L μ₀ = ((-0 : ℝ) : EReal) := by
    rw [measureActionEReal_eq_integral hμ₀_int, hint_eq]
  have hmather : IsMatherMeasure L μ₀ := by
    rw [isMatherMeasure_iff_forall_le]
    refine ⟨hhol, fun ν hν ↦ ?_⟩
    obtain ⟨φ, hvisc⟩ := isManeCriticalValue_iff.mp hcrit
    obtain ⟨hφ_cont, hsub, _⟩ := isViscositySolution_iff.mp hvisc
    have hlow := neg_le_measureActionEReal_of_isHolonomicMeasure hcont hsup hφ_cont hsub hν
    rwa [hact_eq]
  exact ⟨hcont, hsup, not_differentiableAt_vel_nonsmoothModelLagrangian 0,
    not_differentiableAt_pos_nonsmoothModelLagrangian 0, hcrit, hmather, hint_eq⟩

end NonsmoothMatherWitness

end Papers.arxiv_2506_21373
