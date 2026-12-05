module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonas Tucek, Miloslav Capek, Lukas Jelinek,
   "Density-Based Topology Optimization for Characteristic Modes Manipulation",
   arXiv:2502.03985v1, https://arxiv.org/abs/2502.03985v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2502_03985/README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Papers.arxiv_2502_03985.DensityFiltering
public import Papers.arxiv_2502_03985.GeneralizedEigenmodes
public import Papers.arxiv_2502_03985.MaterialInterpolation
public import Papers.arxiv_2502_03985.ModalObservables

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Topology Optimization Tasks for Characteristic Modes Manipulation

This module formalizes the general nested and filtered density-based topology optimization
formulations for characteristic mode manipulation, together with the four concrete single-mode and
multi-mode optimization tasks in Jonas Tucek, Miloslav Capek, and Lukas Jelinek, *Density-Based
Topology Optimization for Characteristic Modes Manipulation* (`arXiv:2502.03985v1`, Sections III
and V).

## Main declarations

* `Papers.arxiv_2502_03985.IsFeasibleNestedTopOpt`,
  `Papers.arxiv_2502_03985.IsOptimalNestedTopOpt`,
  `Papers.arxiv_2502_03985.IsFeasibleFilteredTopOpt`,
  `Papers.arxiv_2502_03985.IsOptimalFilteredTopOpt`,
  `Papers.arxiv_2502_03985.IsFeasibleFilteredTopOpt.to_nested`: general nested and
  density/Heaviside-filtered CMA topology optimization feasibility and optimality predicates, and
  preservation of nested feasibility under `filteredDensity`.
* `Papers.arxiv_2502_03985.resonanceTaskObjective`,
  `Papers.arxiv_2502_03985.resonanceTaskObjective_pos_of_posDef`,
  `Papers.arxiv_2502_03985.IsFeasibleResonanceTask`,
  `Papers.arxiv_2502_03985.IsOptimalResonanceTask`: single-mode loss-penalized resonance tuning
  objective and task, including strict positivity for positive-definite `R₀` and `R_ρ` when `0 < ν`
  (explaining why exact zero loss is unattainable at positive resistivity).
* `Papers.arxiv_2502_03985.areaFraction`,
  `Papers.arxiv_2502_03985.HasMinAreaFraction`,
  `Papers.arxiv_2502_03985.exists_isDesignBox_hasMinAreaFraction_iff`,
  `Papers.arxiv_2502_03985.convex_isDesignBox_inter_hasMinAreaFraction`,
  `Papers.arxiv_2502_03985.hasDerivAt_areaFraction_filteredDensity_coord`,
  `Papers.arxiv_2502_03985.IsFeasibleAreaResonanceTask`,
  `Papers.arxiv_2502_03985.IsOptimalAreaResonanceTask`: relative surface-area functional, minimum
  area-fraction constraint, sharp feasibility range `Sf ≤ 1`, convexity, filtered coordinate
  derivative, and area-constrained resonance tuning task.
* `Papers.arxiv_2502_03985.modalQObjective`,
  `Papers.arxiv_2502_03985.modalQObjective_nonneg`,
  `Papers.arxiv_2502_03985.modalQObjective_smul`,
  `Papers.arxiv_2502_03985.modalQObjective_of_unit_power`,
  `Papers.arxiv_2502_03985.IsFeasibleModalQTask`,
  `Papers.arxiv_2502_03985.IsOptimalModalQTask`: combined modal Q-factor and resonance-penalty
  objective `Q₁ + γ (|λ₁|² + ν |δ₁|²)`, complex scale invariance, unit-power quadratic reduction,
  and modal bandwidth optimization task.
* `Papers.arxiv_2502_03985.mimoMaxResonanceObj`,
  `Papers.arxiv_2502_03985.mimoMaxAbsLam`,
  `Papers.arxiv_2502_03985.IsFeasibleMimoBound`,
  `Papers.arxiv_2502_03985.IsOptimalMimoBound`,
  `Papers.arxiv_2502_03985.linearIndependent_of_pairwise_ne_lossyCMAMode`,
  `Papers.arxiv_2502_03985.isOptimalMimoBound_iff_isOptimal_mimoMax`,
  `Papers.arxiv_2502_03985.mimoMaxResonanceObj_zero_eq_sq_mimoMaxAbsLam`,
  `Papers.arxiv_2502_03985.mimoMaxResonanceObj_zero_le_iff`: multi-mode MIMO min-max and smooth
  auxiliary-variable bound formulations over linearly independent characteristic modes, automatic
  linear independence for distinct characteristic numbers, exact epigraph optimality equivalence,
  and order equivalence with `max_m |λ_m|` at `ν = 0`.
* `Papers.arxiv_2502_03985.exists_joint_feasible_tasks_witness`: joint `2 × 2` positive-definite
  non-vacuity witness simultaneously inhabiting all four optimization formulations.

## Source correspondence

* Section III (`\label{sec:Manipulation}`, `main.tex` ll. 628–656),
  `\label{eq:general TopOpt task}` and `\label{eq:filters TopOpt task}`:
  `IsFeasibleNestedTopOpt`, `IsOptimalNestedTopOpt`, `IsFeasibleFilteredTopOpt`,
  `IsOptimalFilteredTopOpt`, `IsFeasibleFilteredTopOpt.to_nested`.
* Subsection V-A (`\label{sec:resonance}`, `main.tex` ll. 690–703),
  `\label{eq:MakeModeResonant1}`: `resonanceTaskObjective`,
  `resonanceTaskObjective_pos_of_posDef`, `IsFeasibleResonanceTask`, `IsOptimalResonanceTask`.
* Subsection V-B (`main.tex` ll. 755–772), `\label{eq:ReverseAreaConstraint}`:
  `areaFraction`, `HasMinAreaFraction`, `exists_isDesignBox_hasMinAreaFraction_iff`,
  `convex_isDesignBox_inter_hasMinAreaFraction`, `hasDerivAt_areaFraction_filteredDensity_coord`,
  `IsFeasibleAreaResonanceTask`, `IsOptimalAreaResonanceTask`.
* Subsection V-C (`main.tex` ll. 833–844), `\label{eq:minQ}`:
  `modalQObjective`, `modalQObjective_nonneg`, `modalQObjective_smul`,
  `modalQObjective_of_unit_power`, `IsFeasibleModalQTask`, `IsOptimalModalQTask`.
* Subsection V-D (`main.tex` ll. 889–921), `\label{eq:minmax}` and `\label{eq:CMA MIMO}`:
  `mimoMaxResonanceObj`, `mimoMaxAbsLam`, `IsFeasibleMimoBound`, `IsOptimalMimoBound`,
  `linearIndependent_of_pairwise_ne_lossyCMAMode`, `isOptimalMimoBound_iff_isOptimal_mimoMax`,
  `mimoMaxResonanceObj_zero_eq_sq_mimoMaxAbsLam`, `mimoMaxResonanceObj_zero_le_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2502_03985

open Matrix

/-! ### Nested and filtered topology optimization tasks -/

section TopOptFormulations

variable {t n ι : Type*} [Fintype t] [Fintype n]

/-- Feasibility predicate for the nested CMA topology optimization problem with inequality
constraints `h i ξ I ρ ≤ 0`, lossy CMA eigenmode constraint, and box bounds `0 ≤ ρ_t ≤ 1`. -/
def IsFeasibleNestedTopOpt (R₀ X₀ : Matrix n n ℝ) (Rvac Rmet : ℝ) (Ψ : t → Matrix n n ℝ)
    (h : ι → ℂ → (n → ℂ) → (t → ℝ) → ℝ) (ρ : t → ℝ) (ξ : ℂ) (I : n → ℂ) : Prop :=
  IsDesignBox ρ ∧ IsLossyCMAMode R₀ X₀ (materialMatrix Rvac Rmet Ψ ρ) ξ I ∧
    ∀ i, h i ξ I ρ ≤ 0

theorem isFeasibleNestedTopOpt_def (R₀ X₀ : Matrix n n ℝ) (Rvac Rmet : ℝ)
    (Ψ : t → Matrix n n ℝ) (h : ι → ℂ → (n → ℂ) → (t → ℝ) → ℝ) (ρ : t → ℝ) (ξ : ℂ)
    (I : n → ℂ) : IsFeasibleNestedTopOpt R₀ X₀ Rvac Rmet Ψ h ρ ξ I = (IsDesignBox ρ ∧
      IsLossyCMAMode R₀ X₀ (materialMatrix Rvac Rmet Ψ ρ) ξ I ∧ ∀ i, h i ξ I ρ ≤ 0) := by rfl

@[simp, grind =]
theorem isFeasibleNestedTopOpt_iff {R₀ X₀ : Matrix n n ℝ} {Rvac Rmet : ℝ} {Ψ : t → Matrix n n ℝ}
    {h : ι → ℂ → (n → ℂ) → (t → ℝ) → ℝ} {ρ : t → ℝ} {ξ : ℂ} {I : n → ℂ} :
    IsFeasibleNestedTopOpt R₀ X₀ Rvac Rmet Ψ h ρ ξ I ↔ IsDesignBox ρ ∧
      IsLossyCMAMode R₀ X₀ (materialMatrix Rvac Rmet Ψ ρ) ξ I ∧ ∀ i, h i ξ I ρ ≤ 0 := by rfl

/-- Global optimality predicate for the nested CMA topology optimization problem with objective `f`
and inequality constraints `h`. -/
def IsOptimalNestedTopOpt (R₀ X₀ : Matrix n n ℝ) (Rvac Rmet : ℝ) (Ψ : t → Matrix n n ℝ)
    (f : ℂ → (n → ℂ) → (t → ℝ) → ℝ) (h : ι → ℂ → (n → ℂ) → (t → ℝ) → ℝ)
    (ρ : t → ℝ) (ξ : ℂ) (I : n → ℂ) : Prop :=
  IsFeasibleNestedTopOpt R₀ X₀ Rvac Rmet Ψ h ρ ξ I ∧
    ∀ ρ' ξ' I', IsFeasibleNestedTopOpt R₀ X₀ Rvac Rmet Ψ h ρ' ξ' I' → f ξ I ρ ≤ f ξ' I' ρ'

theorem isOptimalNestedTopOpt_def (R₀ X₀ : Matrix n n ℝ) (Rvac Rmet : ℝ) (Ψ : t → Matrix n n ℝ)
    (f : ℂ → (n → ℂ) → (t → ℝ) → ℝ) (h : ι → ℂ → (n → ℂ) → (t → ℝ) → ℝ) (ρ : t → ℝ)
    (ξ : ℂ) (I : n → ℂ) : IsOptimalNestedTopOpt R₀ X₀ Rvac Rmet Ψ f h ρ ξ I =
      (IsFeasibleNestedTopOpt R₀ X₀ Rvac Rmet Ψ h ρ ξ I ∧ ∀ ρ' ξ' I',
        IsFeasibleNestedTopOpt R₀ X₀ Rvac Rmet Ψ h ρ' ξ' I' → f ξ I ρ ≤ f ξ' I' ρ') := by rfl

@[simp, grind =]
theorem isOptimalNestedTopOpt_iff {R₀ X₀ : Matrix n n ℝ} {Rvac Rmet : ℝ} {Ψ : t → Matrix n n ℝ}
    {f : ℂ → (n → ℂ) → (t → ℝ) → ℝ} {h : ι → ℂ → (n → ℂ) → (t → ℝ) → ℝ}
    {ρ : t → ℝ} {ξ : ℂ} {I : n → ℂ} :
    IsOptimalNestedTopOpt R₀ X₀ Rvac Rmet Ψ f h ρ ξ I ↔
      IsFeasibleNestedTopOpt R₀ X₀ Rvac Rmet Ψ h ρ ξ I ∧ ∀ ρ' ξ' I',
        IsFeasibleNestedTopOpt R₀ X₀ Rvac Rmet Ψ h ρ' ξ' I' → f ξ I ρ ≤ f ξ' I' ρ' := by rfl

/-- Feasibility predicate for the filtered CMA topology optimization problem evaluated at the
projected physical density `filteredDensity W β η ρ`. -/
def IsFeasibleFilteredTopOpt (R₀ X₀ : Matrix n n ℝ) (Rvac Rmet : ℝ) (Ψ : t → Matrix n n ℝ)
    (W : Matrix t t ℝ) (β η : ℝ) (h : ι → ℂ → (n → ℂ) → (t → ℝ) → ℝ)
    (ρ : t → ℝ) (ξ : ℂ) (I : n → ℂ) : Prop :=
  IsDesignBox ρ ∧
    IsLossyCMAMode R₀ X₀ (materialMatrix Rvac Rmet Ψ (filteredDensity W β η ρ)) ξ I ∧
    ∀ i, h i ξ I (filteredDensity W β η ρ) ≤ 0

theorem isFeasibleFilteredTopOpt_def (R₀ X₀ : Matrix n n ℝ) (Rvac Rmet : ℝ)
    (Ψ : t → Matrix n n ℝ) (W : Matrix t t ℝ) (β η : ℝ) (h : ι → ℂ → (n → ℂ) → (t → ℝ) → ℝ)
    (ρ : t → ℝ) (ξ : ℂ) (I : n → ℂ) :
    IsFeasibleFilteredTopOpt R₀ X₀ Rvac Rmet Ψ W β η h ρ ξ I = (IsDesignBox ρ ∧
      IsLossyCMAMode R₀ X₀ (materialMatrix Rvac Rmet Ψ (filteredDensity W β η ρ)) ξ I ∧
      ∀ i, h i ξ I (filteredDensity W β η ρ) ≤ 0) := by rfl

@[simp, grind =]
theorem isFeasibleFilteredTopOpt_iff {R₀ X₀ : Matrix n n ℝ} {Rvac Rmet : ℝ} {Ψ : t → Matrix n n ℝ}
    {W : Matrix t t ℝ} {β η : ℝ} {h : ι → ℂ → (n → ℂ) → (t → ℝ) → ℝ}
    {ρ : t → ℝ} {ξ : ℂ} {I : n → ℂ} :
    IsFeasibleFilteredTopOpt R₀ X₀ Rvac Rmet Ψ W β η h ρ ξ I ↔ IsDesignBox ρ ∧
      IsLossyCMAMode R₀ X₀ (materialMatrix Rvac Rmet Ψ (filteredDensity W β η ρ)) ξ I ∧
      ∀ i, h i ξ I (filteredDensity W β η ρ) ≤ 0 := by rfl

/-- Global optimality predicate for the filtered CMA topology optimization problem evaluated at
`filteredDensity W β η ρ`. -/
def IsOptimalFilteredTopOpt (R₀ X₀ : Matrix n n ℝ) (Rvac Rmet : ℝ) (Ψ : t → Matrix n n ℝ)
    (W : Matrix t t ℝ) (β η : ℝ) (f : ℂ → (n → ℂ) → (t → ℝ) → ℝ)
    (h : ι → ℂ → (n → ℂ) → (t → ℝ) → ℝ) (ρ : t → ℝ) (ξ : ℂ) (I : n → ℂ) : Prop :=
  IsFeasibleFilteredTopOpt R₀ X₀ Rvac Rmet Ψ W β η h ρ ξ I ∧
    ∀ ρ' ξ' I', IsFeasibleFilteredTopOpt R₀ X₀ Rvac Rmet Ψ W β η h ρ' ξ' I' →
      f ξ I (filteredDensity W β η ρ) ≤ f ξ' I' (filteredDensity W β η ρ')

theorem isOptimalFilteredTopOpt_def (R₀ X₀ : Matrix n n ℝ) (Rvac Rmet : ℝ)
    (Ψ : t → Matrix n n ℝ) (W : Matrix t t ℝ) (β η : ℝ) (f : ℂ → (n → ℂ) → (t → ℝ) → ℝ)
    (h : ι → ℂ → (n → ℂ) → (t → ℝ) → ℝ) (ρ : t → ℝ) (ξ : ℂ) (I : n → ℂ) :
    IsOptimalFilteredTopOpt R₀ X₀ Rvac Rmet Ψ W β η f h ρ ξ I =
      (IsFeasibleFilteredTopOpt R₀ X₀ Rvac Rmet Ψ W β η h ρ ξ I ∧ ∀ ρ' ξ' I',
        IsFeasibleFilteredTopOpt R₀ X₀ Rvac Rmet Ψ W β η h ρ' ξ' I' →
          f ξ I (filteredDensity W β η ρ) ≤ f ξ' I' (filteredDensity W β η ρ')) := by rfl

@[simp, grind =]
theorem isOptimalFilteredTopOpt_iff {R₀ X₀ : Matrix n n ℝ} {Rvac Rmet : ℝ} {Ψ : t → Matrix n n ℝ}
    {W : Matrix t t ℝ} {β η : ℝ} {f : ℂ → (n → ℂ) → (t → ℝ) → ℝ}
    {h : ι → ℂ → (n → ℂ) → (t → ℝ) → ℝ} {ρ : t → ℝ} {ξ : ℂ} {I : n → ℂ} :
    IsOptimalFilteredTopOpt R₀ X₀ Rvac Rmet Ψ W β η f h ρ ξ I ↔
      IsFeasibleFilteredTopOpt R₀ X₀ Rvac Rmet Ψ W β η h ρ ξ I ∧ ∀ ρ' ξ' I',
        IsFeasibleFilteredTopOpt R₀ X₀ Rvac Rmet Ψ W β η h ρ' ξ' I' →
          f ξ I (filteredDensity W β η ρ) ≤ f ξ' I' (filteredDensity W β η ρ') := by rfl

/-- Under nonnegative filter weights `W` with strictly positive row sums, `0 < β`, and
`η ∈ (0, 1)`, any filtered feasible tuple `(ρ, ξ, I)` induces a nested feasible tuple
`(filteredDensity W β η ρ, ξ, I)`. -/
theorem IsFeasibleFilteredTopOpt.to_nested {R₀ X₀ : Matrix n n ℝ} {Rvac Rmet : ℝ}
    {Ψ : t → Matrix n n ℝ} {W : Matrix t t ℝ} {β η : ℝ}
    {h : ι → ℂ → (n → ℂ) → (t → ℝ) → ℝ} {ρ : t → ℝ} {ξ : ℂ} {I : n → ℂ}
    (hf : IsFeasibleFilteredTopOpt R₀ X₀ Rvac Rmet Ψ W β η h ρ ξ I)
    (hW_nonneg : ∀ i j, 0 ≤ W i j) (hW_pos : ∀ i, 0 < ∑ j, W i j)
    (hβ : 0 < β) (hη : η ∈ Set.Ioo (0 : ℝ) 1) :
    IsFeasibleNestedTopOpt R₀ X₀ Rvac Rmet Ψ h (filteredDensity W β η ρ) ξ I := by
  rw [isFeasibleFilteredTopOpt_iff] at hf
  exact ⟨isDesignBox_filteredDensity hW_nonneg hW_pos hβ hη hf.1, hf.2.1, hf.2.2⟩

end TopOptFormulations

/-! ### Single-mode resonance tuning task -/

section ResonanceTuning

/-- Single-mode resonance tuning objective `|λ|² + ν |δ|²` evaluated on a complex characteristic
number `ξ = λ - i δ`. -/
noncomputable def resonanceTaskObjective (ν : ℝ) (ξ : ℂ) : ℝ :=
  resonanceObjective ν ξ.re (-ξ.im)

theorem resonanceTaskObjective_def (ν : ℝ) (ξ : ℂ) :
    resonanceTaskObjective ν ξ = resonanceObjective ν ξ.re (-ξ.im) := by rfl

/-- Explicit real-imaginary quadratic form `ξ.re ^ 2 + ν * ξ.im ^ 2` of `resonanceTaskObjective`. -/
theorem resonanceTaskObjective_eq (ν : ℝ) (ξ : ℂ) :
    resonanceTaskObjective ν ξ = ξ.re ^ 2 + ν * ξ.im ^ 2 := by
  rw [resonanceTaskObjective_def, resonanceObjective_def, neg_sq]

@[simp, grind =] theorem resonanceTaskObjective_zero (ν : ℝ) :
    resonanceTaskObjective ν 0 = 0 := by
  simp [resonanceTaskObjective_def]

@[simp, grind =] theorem resonanceTaskObjective_zero_param (ξ : ℂ) :
    resonanceTaskObjective 0 ξ = ξ.re ^ 2 := by
  rw [resonanceTaskObjective_def, resonanceObjective_zero_param]

/-- For nonnegative loss weight `0 ≤ ν`, `resonanceTaskObjective ν ξ` is nonnegative. -/
theorem resonanceTaskObjective_nonneg {ν : ℝ} (hν : 0 ≤ ν) (ξ : ℂ) :
    0 ≤ resonanceTaskObjective ν ξ := resonanceObjective_nonneg hν ξ.re (-ξ.im)

/-- For strictly positive loss weight `0 < ν`, `resonanceTaskObjective ν ξ` vanishes iff `ξ = 0`. -/
theorem resonanceTaskObjective_eq_zero_iff_of_pos {ν : ℝ} (hν : 0 < ν) {ξ : ℂ} :
    resonanceTaskObjective ν ξ = 0 ↔ ξ = 0 := by
  rw [resonanceTaskObjective_def, resonanceObjective_eq_zero_iff_of_pos hν, neg_eq_zero,
    Complex.ext_iff]
  simp

/-- At zero loss weight `ν = 0`, `resonanceTaskObjective 0 ξ` vanishes iff `ξ.re = 0`. -/
theorem resonanceTaskObjective_zero_param_eq_zero_iff (ξ : ℂ) :
    resonanceTaskObjective 0 ξ = 0 ↔ ξ.re = 0 :=
  resonanceObjective_zero_param_eq_zero_iff ξ.re (-ξ.im)

/-- When `R₀` and `Rρ` are positive definite, `X₀` is symmetric, and `0 < ν`, every lossy CMA mode
has strictly positive `resonanceTaskObjective ν ξ` because ohmic dissipation forces `ξ.im < 0`. -/
theorem resonanceTaskObjective_pos_of_posDef {n : Type*} [Fintype n]
    {R₀ X₀ Rρ : Matrix n n ℝ} {ξ : ℂ} {I : n → ℂ} (hMode : IsLossyCMAMode R₀ X₀ Rρ ξ I)
    (hR₀ : R₀.PosDef) (hX₀ : X₀.IsSymm) (hRρ : Rρ.PosDef) {ν : ℝ} (hν : 0 < ν) :
    0 < resonanceTaskObjective ν ξ := by
  have him : ξ.im < 0 := hMode.im_neg_of_posDef hR₀ hX₀ hRρ
  rw [resonanceTaskObjective_eq]
  linarith [sq_nonneg ξ.re, mul_pos hν (sq_pos_of_ne_zero him.ne)]

variable {t n : Type*} [Fintype t] [Fintype n]

/-- Feasibility predicate for the single-mode filtered resonance tuning problem. -/
def IsFeasibleResonanceTask (R₀ X₀ : Matrix n n ℝ) (Rvac Rmet : ℝ) (Ψ : t → Matrix n n ℝ)
    (W : Matrix t t ℝ) (β η : ℝ) (ρ : t → ℝ) (ξ : ℂ) (I : n → ℂ) : Prop :=
  IsDesignBox ρ ∧
    IsLossyCMAMode R₀ X₀ (materialMatrix Rvac Rmet Ψ (filteredDensity W β η ρ)) ξ I

@[simp, grind =]
theorem isFeasibleResonanceTask_iff {R₀ X₀ : Matrix n n ℝ} {Rvac Rmet : ℝ} {Ψ : t → Matrix n n ℝ}
    {W : Matrix t t ℝ} {β η : ℝ} {ρ : t → ℝ} {ξ : ℂ} {I : n → ℂ} :
    IsFeasibleResonanceTask R₀ X₀ Rvac Rmet Ψ W β η ρ ξ I ↔ IsDesignBox ρ ∧
      IsLossyCMAMode R₀ X₀ (materialMatrix Rvac Rmet Ψ (filteredDensity W β η ρ)) ξ I := by rfl

/-- Global optimality predicate for the single-mode filtered resonance tuning problem. -/
def IsOptimalResonanceTask (R₀ X₀ : Matrix n n ℝ) (Rvac Rmet : ℝ) (Ψ : t → Matrix n n ℝ)
    (W : Matrix t t ℝ) (β η ν : ℝ) (ρ : t → ℝ) (ξ : ℂ) (I : n → ℂ) : Prop :=
  IsFeasibleResonanceTask R₀ X₀ Rvac Rmet Ψ W β η ρ ξ I ∧
    ∀ ρ' ξ' I', IsFeasibleResonanceTask R₀ X₀ Rvac Rmet Ψ W β η ρ' ξ' I' →
      resonanceTaskObjective ν ξ ≤ resonanceTaskObjective ν ξ'

@[simp, grind =]
theorem isOptimalResonanceTask_iff {R₀ X₀ : Matrix n n ℝ} {Rvac Rmet : ℝ} {Ψ : t → Matrix n n ℝ}
    {W : Matrix t t ℝ} {β η ν : ℝ} {ρ : t → ℝ} {ξ : ℂ} {I : n → ℂ} :
    IsOptimalResonanceTask R₀ X₀ Rvac Rmet Ψ W β η ν ρ ξ I ↔
      IsFeasibleResonanceTask R₀ X₀ Rvac Rmet Ψ W β η ρ ξ I ∧ ∀ ρ' ξ' I',
        IsFeasibleResonanceTask R₀ X₀ Rvac Rmet Ψ W β η ρ' ξ' I' →
          resonanceTaskObjective ν ξ ≤ resonanceTaskObjective ν ξ' := by rfl

/-- Any feasible tuple attaining `resonanceTaskObjective ν ξ = 0` with `0 ≤ ν` is globally optimal
for `IsOptimalResonanceTask`. -/
theorem isOptimalResonanceTask_of_zero {R₀ X₀ : Matrix n n ℝ} {Rvac Rmet : ℝ} {Ψ : t → Matrix n n ℝ}
    {W : Matrix t t ℝ} {β η ν : ℝ} {ρ : t → ℝ} {ξ : ℂ} {I : n → ℂ} (hν : 0 ≤ ν)
    (hf : IsFeasibleResonanceTask R₀ X₀ Rvac Rmet Ψ W β η ρ ξ I)
    (h0 : resonanceTaskObjective ν ξ = 0) :
    IsOptimalResonanceTask R₀ X₀ Rvac Rmet Ψ W β η ν ρ ξ I :=
  ⟨hf, fun _ ξ' _ _ ↦ h0 ▸ resonanceTaskObjective_nonneg hν ξ'⟩

end ResonanceTuning

/-! ### Surface area fraction constraint and constrained resonance tuning -/

section AreaConstraint

variable {t : Type*} [Fintype t]

/-- Relative surface area fraction `(∑ i, ρ i * A i) / A₀` of a density field `ρ` with element
areas `A` and total design-domain area `A₀`. -/
noncomputable def areaFraction (A : t → ℝ) (A₀ : ℝ) (ρ : t → ℝ) : ℝ :=
  (∑ i, ρ i * A i) / A₀

theorem areaFraction_def (A : t → ℝ) (A₀ : ℝ) :
    areaFraction A A₀ = fun ρ ↦ (∑ i, ρ i * A i) / A₀ := by rfl

theorem areaFraction_apply (A : t → ℝ) (A₀ : ℝ) (ρ : t → ℝ) :
    areaFraction A A₀ ρ = (∑ i, ρ i * A i) / A₀ := by rfl

@[simp] theorem areaFraction_zero (A : t → ℝ) (A₀ : ℝ) : areaFraction A A₀ 0 = 0 := by
  simp [areaFraction_apply]

/-- Evaluation of `areaFraction` on a constant density field `fun _ ↦ c`. -/
theorem areaFraction_const (A : t → ℝ) (A₀ c : ℝ) :
    areaFraction A A₀ (fun _ ↦ c) = c * ((∑ i, A i) / A₀) := by
  rw [areaFraction_apply, ← Finset.mul_sum, mul_div_assoc]

/-- When the element areas sum to `A₀ ≠ 0`, the unit conductor design `1` has area fraction `1`. -/
theorem areaFraction_one {A : t → ℝ} {A₀ : ℝ} (hA₀ : A₀ ≠ 0) (hsum : ∑ i, A i = A₀) :
    areaFraction A A₀ 1 = 1 := by
  rw [areaFraction_apply]; simp only [Pi.one_apply, one_mul, hsum, div_self hA₀]

/-- Additivity of `areaFraction` in the density vector `ρ`. -/
theorem areaFraction_add (A : t → ℝ) (A₀ : ℝ) (ρ₁ ρ₂ : t → ℝ) :
    areaFraction A A₀ (ρ₁ + ρ₂) = areaFraction A A₀ ρ₁ + areaFraction A A₀ ρ₂ := by
  simp only [areaFraction_apply, Pi.add_apply, add_mul, Finset.sum_add_distrib, add_div]

/-- Real scalar homogeneity of `areaFraction` in the density vector `ρ`. -/
theorem areaFraction_smul (A : t → ℝ) (A₀ c : ℝ) (ρ : t → ℝ) :
    areaFraction A A₀ (c • ρ) = c * areaFraction A A₀ ρ := by
  simp only [areaFraction_apply, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum,
    mul_div_assoc]

/-- Coordinatewise monotonicity of `areaFraction` under nonnegative areas `A i ≥ 0` and `A₀ ≥ 0`. -/
theorem areaFraction_mono {A : t → ℝ} {A₀ : ℝ} (hA : ∀ i, 0 ≤ A i) (hA₀ : 0 ≤ A₀)
    {ρ₁ ρ₂ : t → ℝ} (hρ : ∀ i, ρ₁ i ≤ ρ₂ i) : areaFraction A A₀ ρ₁ ≤ areaFraction A A₀ ρ₂ :=
  div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hρ i) (hA i)) hA₀

/-- For nonnegative element areas summing to `A₀ > 0`, `areaFraction A A₀` maps `IsDesignBox` into
`[0, 1]`. -/
theorem areaFraction_mem_Icc {A : t → ℝ} {A₀ : ℝ} (hA : ∀ i, 0 ≤ A i) (hA₀ : 0 < A₀)
    (hsum : ∑ i, A i = A₀) {ρ : t → ℝ} (hρ : IsDesignBox ρ) :
    areaFraction A A₀ ρ ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨by rw [← areaFraction_zero A A₀]; exact areaFraction_mono hA hA₀.le hρ.nonneg,
    by rw [← areaFraction_one hA₀.ne' hsum]; exact areaFraction_mono hA hA₀.le hρ.le_one⟩

/-- Minimum relative area-fraction constraint `Sf ≤ areaFraction A A₀ ρ`. -/
def HasMinAreaFraction (A : t → ℝ) (A₀ Sf : ℝ) (ρ : t → ℝ) : Prop :=
  Sf ≤ areaFraction A A₀ ρ

theorem hasMinAreaFraction_def (A : t → ℝ) (A₀ Sf : ℝ) (ρ : t → ℝ) :
    HasMinAreaFraction A A₀ Sf ρ = (Sf ≤ areaFraction A A₀ ρ) := by rfl

@[simp, grind =]
theorem hasMinAreaFraction_iff {A : t → ℝ} {A₀ Sf : ℝ} {ρ : t → ℝ} :
    HasMinAreaFraction A A₀ Sf ρ ↔ Sf ≤ areaFraction A A₀ ρ := by rfl

/-- When `A i ≥ 0`, `0 < A₀`, and `∑ i, A i = A₀`, a design-box vector satisfying
`HasMinAreaFraction A A₀ Sf` exists if and only if `Sf ≤ 1`. -/
theorem exists_isDesignBox_hasMinAreaFraction_iff {A : t → ℝ} {A₀ Sf : ℝ}
    (hA : ∀ i, 0 ≤ A i) (hA₀ : 0 < A₀) (hsum : ∑ i, A i = A₀) :
    (∃ ρ : t → ℝ, IsDesignBox ρ ∧ HasMinAreaFraction A A₀ Sf ρ) ↔ Sf ≤ 1 := by
  refine ⟨fun ⟨ρ, hρ, hmin⟩ ↦ (hasMinAreaFraction_iff.mp hmin).trans
    (areaFraction_mem_Icc hA hA₀ hsum hρ).2, fun hSf ↦ ⟨1, isDesignBox_one, ?_⟩⟩
  rw [hasMinAreaFraction_iff, areaFraction_one hA₀.ne' hsum]; exact hSf

/-- Convexity of the halfspace `{ρ | HasMinAreaFraction A A₀ Sf ρ}` over `ℝ`. -/
theorem convex_hasMinAreaFraction (A : t → ℝ) (A₀ Sf : ℝ) :
    Convex ℝ {ρ : t → ℝ | HasMinAreaFraction A A₀ Sf ρ} := by
  intro ρ₁ h₁ ρ₂ h₂ a b ha hb hab
  change HasMinAreaFraction A A₀ Sf (a • ρ₁ + b • ρ₂)
  rw [hasMinAreaFraction_iff, areaFraction_add, areaFraction_smul, areaFraction_smul]
  linarith [mul_le_mul_of_nonneg_left (hasMinAreaFraction_iff.mp h₁) ha,
    mul_le_mul_of_nonneg_left (hasMinAreaFraction_iff.mp h₂) hb,
    show a * Sf + b * Sf = Sf by linear_combination Sf * hab]

/-- Convexity of the intersection `{ρ | IsDesignBox ρ ∧ HasMinAreaFraction A A₀ Sf ρ}`. -/
theorem convex_isDesignBox_inter_hasMinAreaFraction (A : t → ℝ) (A₀ Sf : ℝ) :
    Convex ℝ {ρ : t → ℝ | IsDesignBox ρ ∧ HasMinAreaFraction A A₀ Sf ρ} :=
  convex_isDesignBox.inter (convex_hasMinAreaFraction A A₀ Sf)

/-- Exact partial derivative `A k / A₀` of `areaFraction A A₀` with respect to coordinate `ρ k`. -/
theorem hasDerivAt_areaFraction_coord [DecidableEq t] (A : t → ℝ) (A₀ : ℝ)
    (ρ : t → ℝ) (k : t) :
    HasDerivAt (fun s ↦ areaFraction A A₀ (Function.update ρ k s)) (A k / A₀) (ρ k) := by
  have hfn : (fun s ↦ areaFraction A A₀ (Function.update ρ k s)) =
      fun s ↦ (s * A k + ∑ i ∈ Finset.univ.erase k, ρ i * A i) / A₀ := by
    ext s; rw [areaFraction_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ k),
      Function.update_self]
    congr 2; exact Finset.sum_congr rfl fun i hi ↦
      by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  have hnum : HasDerivAt
      (fun s : ℝ ↦ s * A k + ∑ i ∈ Finset.univ.erase k, ρ i * A i) (A k) (ρ k) := by
    simpa using ((hasDerivAt_id (ρ k)).mul_const (A k)).add_const
      (∑ i ∈ Finset.univ.erase k, ρ i * A i)
  rw [hfn]; exact hnum.div_const A₀

/-- Exact partial derivative of the filtered area fraction
`areaFraction A A₀ (filteredDensity W β η ρ)` with respect to raw design coordinate `ρ k`. -/
theorem hasDerivAt_areaFraction_filteredDensity_coord [DecidableEq t] (A : t → ℝ) (A₀ : ℝ)
    (W : Matrix t t ℝ) (β η : ℝ) (ρ : t → ℝ) (k : t) :
    HasDerivAt (fun s ↦ areaFraction A A₀ (filteredDensity W β η (Function.update ρ k s)))
      ((∑ j, heavisideScalarDeriv β η (densityFilter W ρ j) *
        (W j k / ∑ m, W j m) * A j) / A₀) (ρ k) := by
  simpa only [areaFraction_apply] using (HasDerivAt.fun_sum fun j _ ↦
    (hasDerivAt_filteredDensity_coord W β η ρ k j).mul_const (A j)).div_const A₀

variable {n : Type*} [Fintype n]

/-- Feasibility predicate for single-mode resonance tuning under a minimum relative area-fraction
constraint on `filteredDensity W β η ρ`. -/
def IsFeasibleAreaResonanceTask (R₀ X₀ : Matrix n n ℝ) (Rvac Rmet : ℝ) (Ψ : t → Matrix n n ℝ)
    (W : Matrix t t ℝ) (β η : ℝ) (A : t → ℝ) (A₀ Sf : ℝ)
    (ρ : t → ℝ) (ξ : ℂ) (I : n → ℂ) : Prop :=
  IsFeasibleResonanceTask R₀ X₀ Rvac Rmet Ψ W β η ρ ξ I ∧
    HasMinAreaFraction A A₀ Sf (filteredDensity W β η ρ)

@[simp, grind =]
theorem isFeasibleAreaResonanceTask_iff {R₀ X₀ : Matrix n n ℝ} {Rvac Rmet : ℝ}
    {Ψ : t → Matrix n n ℝ} {W : Matrix t t ℝ} {β η : ℝ} {A : t → ℝ} {A₀ Sf : ℝ}
    {ρ : t → ℝ} {ξ : ℂ} {I : n → ℂ} :
    IsFeasibleAreaResonanceTask R₀ X₀ Rvac Rmet Ψ W β η A A₀ Sf ρ ξ I ↔
      IsFeasibleResonanceTask R₀ X₀ Rvac Rmet Ψ W β η ρ ξ I ∧
        HasMinAreaFraction A A₀ Sf (filteredDensity W β η ρ) := by rfl

/-- Global optimality predicate for area-constrained single-mode resonance tuning. -/
def IsOptimalAreaResonanceTask (R₀ X₀ : Matrix n n ℝ) (Rvac Rmet : ℝ) (Ψ : t → Matrix n n ℝ)
    (W : Matrix t t ℝ) (β η ν : ℝ) (A : t → ℝ) (A₀ Sf : ℝ)
    (ρ : t → ℝ) (ξ : ℂ) (I : n → ℂ) : Prop :=
  IsFeasibleAreaResonanceTask R₀ X₀ Rvac Rmet Ψ W β η A A₀ Sf ρ ξ I ∧
    ∀ ρ' ξ' I', IsFeasibleAreaResonanceTask R₀ X₀ Rvac Rmet Ψ W β η A A₀ Sf ρ' ξ' I' →
      resonanceTaskObjective ν ξ ≤ resonanceTaskObjective ν ξ'

@[simp, grind =]
theorem isOptimalAreaResonanceTask_iff {R₀ X₀ : Matrix n n ℝ} {Rvac Rmet : ℝ}
    {Ψ : t → Matrix n n ℝ} {W : Matrix t t ℝ} {β η ν : ℝ} {A : t → ℝ} {A₀ Sf : ℝ}
    {ρ : t → ℝ} {ξ : ℂ} {I : n → ℂ} :
    IsOptimalAreaResonanceTask R₀ X₀ Rvac Rmet Ψ W β η ν A A₀ Sf ρ ξ I ↔
      IsFeasibleAreaResonanceTask R₀ X₀ Rvac Rmet Ψ W β η A A₀ Sf ρ ξ I ∧ ∀ ρ' ξ' I',
        IsFeasibleAreaResonanceTask R₀ X₀ Rvac Rmet Ψ W β η A A₀ Sf ρ' ξ' I' →
          resonanceTaskObjective ν ξ ≤ resonanceTaskObjective ν ξ' := by rfl

end AreaConstraint

/-! ### Modal Q-factor resonance tuning task -/

section ModalQTask

variable {t n : Type*} [Fintype n]

/-- Combined modal Q-factor and resonance-penalty objective `Q₁ + γ (|λ₁|² + ν |δ₁|²)`. -/
noncomputable def modalQObjective (R₀ X₀' : Matrix n n ℝ) (γ ν : ℝ) (ξ : ℂ) (I : n → ℂ) : ℝ :=
  modalQFactor R₀ X₀' I + γ * resonanceObjective ν ξ.re (-ξ.im)

theorem modalQObjective_def (R₀ X₀' : Matrix n n ℝ) (γ ν : ℝ) (ξ : ℂ) (I : n → ℂ) :
    modalQObjective R₀ X₀' γ ν ξ I =
      modalQFactor R₀ X₀' I + γ * resonanceObjective ν ξ.re (-ξ.im) := by rfl

/-- Nonnegativity of `modalQObjective` for positive-definite `R₀`, positive-semidefinite `X₀'`,
`0 ≤ γ`, `0 ≤ ν`, and nonzero current `I ≠ 0`. -/
theorem modalQObjective_nonneg {R₀ X₀' : Matrix n n ℝ} (hR₀ : R₀.PosDef) (hX₀' : X₀'.PosSemidef)
    {γ ν : ℝ} (hγ : 0 ≤ γ) (hν : 0 ≤ ν) (ξ : ℂ) {I : n → ℂ} (hI : I ≠ 0) :
    0 ≤ modalQObjective R₀ X₀' γ ν ξ I := by
  have hQ : 0 ≤ modalQFactor R₀ X₀' I := by
    rw [modalQFactor_def, ← hermitianForm_def, ← realHermitianQuad_def,
      ← hermitianForm_def, ← realHermitianQuad_def]
    exact div_nonneg (realHermitianQuad_nonneg_of_posSemidef hX₀' I)
      (mul_pos two_pos (realHermitianQuad_pos_of_posDef hR₀ hI)).le
  rw [modalQObjective_def]
  exact add_nonneg hQ (mul_nonneg hγ (resonanceObjective_nonneg hν ξ.re (-ξ.im)))

/-- Invariance of `modalQObjective` under nonzero complex scalar multiplication `c • I`. -/
theorem modalQObjective_smul (R₀ X₀' : Matrix n n ℝ) (γ ν : ℝ) (ξ : ℂ) (I : n → ℂ)
    {c : ℂ} (hc : c ≠ 0) :
    modalQObjective R₀ X₀' γ ν ξ (c • I) = modalQObjective R₀ X₀' γ ν ξ I := by
  rw [modalQObjective_def, modalQObjective_def, modalQFactor_smul R₀ X₀' I hc]

/-- Under unit radiated power `Re(Iᴴ R₀ I) = 1`, `modalQObjective` simplifies to a real quadratic
form in `(I_Re, I_Im)` plus `γ * resonanceObjective ν ξ.re (-ξ.im)`. -/
theorem modalQObjective_of_unit_power {R₀ : Matrix n n ℝ} (X₀' : Matrix n n ℝ) (γ ν : ℝ)
    (ξ : ℂ) {I : n → ℂ} (hP : (star I ⬝ᵥ (R₀.map Complex.ofReal *ᵥ I)).re = 1) :
    modalQObjective R₀ X₀' γ ν ξ I =
      ((fun i ↦ (I i).re) ⬝ᵥ (X₀' *ᵥ fun i ↦ (I i).re) +
        (fun i ↦ (I i).im) ⬝ᵥ (X₀' *ᵥ fun i ↦ (I i).im)) / 2 +
      γ * resonanceObjective ν ξ.re (-ξ.im) := by
  rw [modalQObjective_def, modalQFactor_of_unit_power X₀' hP]

variable [Fintype t]

/-- Feasibility predicate for single-mode modal Q-factor and resonance tuning. -/
def IsFeasibleModalQTask (R₀ X₀ : Matrix n n ℝ) (Rvac Rmet : ℝ) (Ψ : t → Matrix n n ℝ)
    (W : Matrix t t ℝ) (β η : ℝ) (ρ : t → ℝ) (ξ : ℂ) (I : n → ℂ) : Prop :=
  IsDesignBox ρ ∧
    IsLossyCMAMode R₀ X₀ (materialMatrix Rvac Rmet Ψ (filteredDensity W β η ρ)) ξ I

@[simp, grind =]
theorem isFeasibleModalQTask_iff {R₀ X₀ : Matrix n n ℝ} {Rvac Rmet : ℝ} {Ψ : t → Matrix n n ℝ}
    {W : Matrix t t ℝ} {β η : ℝ} {ρ : t → ℝ} {ξ : ℂ} {I : n → ℂ} :
    IsFeasibleModalQTask R₀ X₀ Rvac Rmet Ψ W β η ρ ξ I ↔ IsDesignBox ρ ∧
      IsLossyCMAMode R₀ X₀ (materialMatrix Rvac Rmet Ψ (filteredDensity W β η ρ)) ξ I := by rfl

/-- Global optimality predicate for single-mode modal Q-factor and resonance tuning. -/
def IsOptimalModalQTask (R₀ X₀ X₀' : Matrix n n ℝ) (Rvac Rmet : ℝ) (Ψ : t → Matrix n n ℝ)
    (W : Matrix t t ℝ) (β η γ ν : ℝ) (ρ : t → ℝ) (ξ : ℂ) (I : n → ℂ) : Prop :=
  IsFeasibleModalQTask R₀ X₀ Rvac Rmet Ψ W β η ρ ξ I ∧
    ∀ ρ' ξ' I', IsFeasibleModalQTask R₀ X₀ Rvac Rmet Ψ W β η ρ' ξ' I' →
      modalQObjective R₀ X₀' γ ν ξ I ≤ modalQObjective R₀ X₀' γ ν ξ' I'

@[simp, grind =]
theorem isOptimalModalQTask_iff {R₀ X₀ X₀' : Matrix n n ℝ} {Rvac Rmet : ℝ} {Ψ : t → Matrix n n ℝ}
    {W : Matrix t t ℝ} {β η γ ν : ℝ} {ρ : t → ℝ} {ξ : ℂ} {I : n → ℂ} :
    IsOptimalModalQTask R₀ X₀ X₀' Rvac Rmet Ψ W β η γ ν ρ ξ I ↔
      IsFeasibleModalQTask R₀ X₀ Rvac Rmet Ψ W β η ρ ξ I ∧ ∀ ρ' ξ' I',
        IsFeasibleModalQTask R₀ X₀ Rvac Rmet Ψ W β η ρ' ξ' I' →
          modalQObjective R₀ X₀' γ ν ξ I ≤ modalQObjective R₀ X₀' γ ν ξ' I' := by rfl

end ModalQTask

/-! ### Multi-mode min-max and MIMO bound formulation -/

section MimoTasks

variable {t n ι : Type*} [Fintype t] [Fintype n]

/-- Multi-mode penalized min-max objective `max_{m ∈ S} (|λ_m|² + ν |δ_m|²)` over a nonempty finite
mode index set `S`. -/
noncomputable def mimoMaxResonanceObj (S : Finset ι) (hS : S.Nonempty) (ν : ℝ)
    (ξ : ι → ℂ) : ℝ := S.sup' hS (fun m ↦ resonanceTaskObjective ν (ξ m))

theorem mimoMaxResonanceObj_def (S : Finset ι) (hS : S.Nonempty) (ν : ℝ) (ξ : ι → ℂ) :
    mimoMaxResonanceObj S hS ν ξ =
      S.sup' hS (fun m ↦ resonanceTaskObjective ν (ξ m)) := by rfl

/-- Multi-mode reactive min-max objective `max_{m ∈ S} |λ_m|` over a nonempty finite mode index set
`S`. -/
noncomputable def mimoMaxAbsLam (S : Finset ι) (hS : S.Nonempty) (ξ : ι → ℂ) : ℝ :=
  S.sup' hS (fun m ↦ |(ξ m).re|)

theorem mimoMaxAbsLam_def (S : Finset ι) (hS : S.Nonempty) (ξ : ι → ℂ) :
    mimoMaxAbsLam S hS ξ = S.sup' hS (fun m ↦ |(ξ m).re|) := by rfl

/-- Nonnegativity of `mimoMaxResonanceObj S hS ν ξ` when `0 ≤ ν`. -/
theorem mimoMaxResonanceObj_nonneg (S : Finset ι) (hS : S.Nonempty) {ν : ℝ} (hν : 0 ≤ ν)
    (ξ : ι → ℂ) : 0 ≤ mimoMaxResonanceObj S hS ν ξ := by
  rw [mimoMaxResonanceObj_def]; obtain ⟨m, hm⟩ := hS
  exact (resonanceTaskObjective_nonneg hν (ξ m)).trans
    (Finset.le_sup' (fun k ↦ resonanceTaskObjective ν (ξ k)) hm)

/-- Nonnegativity of `mimoMaxAbsLam S hS ξ`. -/
theorem mimoMaxAbsLam_nonneg (S : Finset ι) (hS : S.Nonempty) (ξ : ι → ℂ) :
    0 ≤ mimoMaxAbsLam S hS ξ := by
  rw [mimoMaxAbsLam_def]; obtain ⟨m, hm⟩ := hS
  exact (abs_nonneg _).trans (Finset.le_sup' (fun k ↦ |(ξ k).re|) hm)

/-- Feasibility predicate for the multi-mode MIMO auxiliary-bound formulation with epigraph bound
`z ≥ 0`, `ℂ`-linearly independent indexed mode currents `(I m)_{m ∈ S}`, and modewise inequalities
`|λ_m|² + ν |δ_m|² ≤ z` for `m ∈ S`. -/
def IsFeasibleMimoBound (R₀ X₀ : Matrix n n ℝ) (Rvac Rmet : ℝ) (Ψ : t → Matrix n n ℝ)
    (W : Matrix t t ℝ) (β η ν : ℝ) (S : Finset ι)
    (ρ : t → ℝ) (z : ℝ) (ξ : ι → ℂ) (I : ι → n → ℂ) : Prop :=
  IsDesignBox ρ ∧ 0 ≤ z ∧ LinearIndependent ℂ (fun m : S ↦ I m) ∧
    (∀ m ∈ S, IsLossyCMAMode R₀ X₀
      (materialMatrix Rvac Rmet Ψ (filteredDensity W β η ρ)) (ξ m) (I m)) ∧
    ∀ m ∈ S, resonanceTaskObjective ν (ξ m) ≤ z

@[simp, grind =]
theorem isFeasibleMimoBound_iff {R₀ X₀ : Matrix n n ℝ} {Rvac Rmet : ℝ} {Ψ : t → Matrix n n ℝ}
    {W : Matrix t t ℝ} {β η ν : ℝ} {S : Finset ι}
    {ρ : t → ℝ} {z : ℝ} {ξ : ι → ℂ} {I : ι → n → ℂ} :
    IsFeasibleMimoBound R₀ X₀ Rvac Rmet Ψ W β η ν S ρ z ξ I ↔
      IsDesignBox ρ ∧ 0 ≤ z ∧ LinearIndependent ℂ (fun m : S ↦ I m) ∧
        (∀ m ∈ S, IsLossyCMAMode R₀ X₀
          (materialMatrix Rvac Rmet Ψ (filteredDensity W β η ρ)) (ξ m) (I m)) ∧
        ∀ m ∈ S, resonanceTaskObjective ν (ξ m) ≤ z := by rfl

/-- Distinct characteristic numbers `(ξ m)_{m ∈ S}` of lossy CMA modes for positive-definite `R₀`
automatically have `ℂ`-linearly independent mode currents `(I m)_{m ∈ S}`. -/
theorem linearIndependent_of_pairwise_ne_lossyCMAMode {R₀ X₀ Rρ : Matrix n n ℝ}
    (hR₀ : R₀.PosDef) {S : Finset ι} {ξ : ι → ℂ} {I : ι → n → ℂ}
    (hMode : ∀ m ∈ S, IsLossyCMAMode R₀ X₀ Rρ (ξ m) (I m))
    (hPair : (S : Set ι).Pairwise fun m₁ m₂ ↦ ξ m₁ ≠ ξ m₂) :
    LinearIndependent ℂ (fun m : S ↦ I m) := by
  classical
  have hR₀_inj : ∀ v : n → ℂ, R₀.map Complex.ofReal *ᵥ v = 0 → v = 0 := fun v hv ↦ by
    by_contra hv_ne
    have hpos := realHermitianQuad_pos_of_posDef hR₀ hv_ne
    have hzero : realHermitianQuad R₀ v = 0 := by
      simp [realHermitianQuad_def, hermitianForm_def, hv]
    linarith
  rw [linearIndependent_iff']
  intro s
  induction s using Finset.induction with
  | empty => intro g _ m hm; exact absurd hm (Finset.notMem_empty m)
  | insert a s ha ih =>
    intro g hsum
    have hMsum : R₀.map Complex.ofReal *ᵥ ∑ m ∈ insert a s, (g m * ξ m) • I m = 0 := by
      have h0 : lossySystemMatrix X₀ Rρ *ᵥ ∑ m ∈ insert a s, g m • I m = 0 := by
        rw [hsum, mulVec_zero]
      rw [mulVec_sum] at h0
      have h1 : (∑ m ∈ insert a s, lossySystemMatrix X₀ Rρ *ᵥ (g m • I m)) =
          ∑ m ∈ insert a s, R₀.map Complex.ofReal *ᵥ ((g m * ξ m) • I m) := by
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [mulVec_smul, (isLossyCMAMode_iff.mp (hMode m m.2)).2, smul_smul, mulVec_smul]
      rw [h1, ← mulVec_sum] at h0
      exact h0
    have hsum_xi : ∑ m ∈ insert a s, (g m * ξ m) • I m = 0 := hR₀_inj _ hMsum
    have hsum_a : ∑ m ∈ insert a s, (g m * ξ a) • I m = 0 := by
      have hsc : ξ a • ∑ m ∈ insert a s, g m • I m = 0 := by rw [hsum, smul_zero]
      rw [Finset.smul_sum] at hsc
      simpa only [smul_smul, mul_comm (ξ a)] using hsc
    have hdiff : ∑ m ∈ s, (g m * (ξ m - ξ a)) • I m = 0 := by
      have hsub : (∑ m ∈ insert a s, (g m * ξ m) • I m) -
          ∑ m ∈ insert a s, (g m * ξ a) • I m = 0 := by rw [hsum_xi, hsum_a, sub_self]
      rw [Finset.sum_insert ha, Finset.sum_insert ha, add_sub_add_left_eq_sub,
        ← Finset.sum_sub_distrib] at hsub
      refine (Finset.sum_congr rfl fun m _ ↦ ?_).symm.trans hsub
      rw [mul_sub, sub_smul]
    have hg_s : ∀ m ∈ s, g m = 0 := fun m hm ↦ by
      have hmul := ih (fun k ↦ g k * (ξ k - ξ a)) hdiff m hm
      have hne_sub : (m : ι) ≠ (a : ι) := fun hEq ↦ ha (Subtype.ext hEq ▸ hm)
      exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr (hPair m.2 a.2 hne_sub))
    have hga : g a = 0 := by
      rw [Finset.sum_insert ha,
        Finset.sum_eq_zero fun m hm ↦ by rw [hg_s m hm, zero_smul], add_zero] at hsum
      exact (smul_eq_zero.mp hsum).resolve_right (isLossyCMAMode_iff.mp (hMode a a.2)).1
    intro m hm
    rcases Finset.mem_insert.mp hm with rfl | hms
    · exact hga
    · exact hg_s m hms

/-- Global optimality predicate for minimizing the auxiliary bound `z` in the MIMO bound
formulation. -/
def IsOptimalMimoBound (R₀ X₀ : Matrix n n ℝ) (Rvac Rmet : ℝ) (Ψ : t → Matrix n n ℝ)
    (W : Matrix t t ℝ) (β η ν : ℝ) (S : Finset ι)
    (ρ : t → ℝ) (z : ℝ) (ξ : ι → ℂ) (I : ι → n → ℂ) : Prop :=
  IsFeasibleMimoBound R₀ X₀ Rvac Rmet Ψ W β η ν S ρ z ξ I ∧
    ∀ ρ' z' ξ' I', IsFeasibleMimoBound R₀ X₀ Rvac Rmet Ψ W β η ν S ρ' z' ξ' I' → z ≤ z'

@[simp, grind =]
theorem isOptimalMimoBound_iff {R₀ X₀ : Matrix n n ℝ} {Rvac Rmet : ℝ} {Ψ : t → Matrix n n ℝ}
    {W : Matrix t t ℝ} {β η ν : ℝ} {S : Finset ι}
    {ρ : t → ℝ} {z : ℝ} {ξ : ι → ℂ} {I : ι → n → ℂ} :
    IsOptimalMimoBound R₀ X₀ Rvac Rmet Ψ W β η ν S ρ z ξ I ↔
      IsFeasibleMimoBound R₀ X₀ Rvac Rmet Ψ W β η ν S ρ z ξ I ∧ ∀ ρ' z' ξ' I',
        IsFeasibleMimoBound R₀ X₀ Rvac Rmet Ψ W β η ν S ρ' z' ξ' I' → z ≤ z' := by rfl

/-- Epigraph feasibility equivalence: for `0 ≤ ν` and nonempty `S`, `IsFeasibleMimoBound` is
equivalent to `mimoMaxResonanceObj S hS ν ξ ≤ z` (with `0 ≤ z` automatic). -/
theorem isFeasibleMimoBound_iff_le {R₀ X₀ : Matrix n n ℝ} {Rvac Rmet : ℝ} {Ψ : t → Matrix n n ℝ}
    {W : Matrix t t ℝ} {β η ν : ℝ} (hν : 0 ≤ ν) (S : Finset ι) (hS : S.Nonempty)
    {ρ : t → ℝ} {z : ℝ} {ξ : ι → ℂ} {I : ι → n → ℂ} :
    IsFeasibleMimoBound R₀ X₀ Rvac Rmet Ψ W β η ν S ρ z ξ I ↔ IsDesignBox ρ ∧
      LinearIndependent ℂ (fun m : S ↦ I m) ∧
      (∀ m ∈ S, IsLossyCMAMode R₀ X₀ (materialMatrix Rvac Rmet Ψ (filteredDensity W β η ρ))
        (ξ m) (I m)) ∧ mimoMaxResonanceObj S hS ν ξ ≤ z := by
  rw [isFeasibleMimoBound_iff]; constructor
  · rintro ⟨hρ, _, hLin, hMode, hle⟩; exact ⟨hρ, hLin, hMode, Finset.sup'_le hS _ hle⟩
  · rintro ⟨hρ, hLin, hMode, hsup⟩
    exact ⟨hρ, (mimoMaxResonanceObj_nonneg S hS hν ξ).trans hsup, hLin, hMode,
      fun m hm ↦ (Finset.le_sup' (fun k ↦ resonanceTaskObjective ν (ξ k)) hm).trans hsup⟩

/-- Exact epigraph optimality equivalence between `IsOptimalMimoBound` and direct minimization of
`mimoMaxResonanceObj S hS ν` over linearly independent characteristic modes. -/
theorem isOptimalMimoBound_iff_isOptimal_mimoMax {R₀ X₀ : Matrix n n ℝ} {Rvac Rmet : ℝ}
    {Ψ : t → Matrix n n ℝ} {W : Matrix t t ℝ} {β η ν : ℝ} (hν : 0 ≤ ν)
    (S : Finset ι) (hS : S.Nonempty) {ρ : t → ℝ} {z : ℝ} {ξ : ι → ℂ} {I : ι → n → ℂ} :
    IsOptimalMimoBound R₀ X₀ Rvac Rmet Ψ W β η ν S ρ z ξ I ↔ IsDesignBox ρ ∧
      LinearIndependent ℂ (fun m : S ↦ I m) ∧
      (∀ m ∈ S, IsLossyCMAMode R₀ X₀ (materialMatrix Rvac Rmet Ψ (filteredDensity W β η ρ))
        (ξ m) (I m)) ∧ z = mimoMaxResonanceObj S hS ν ξ ∧
      ∀ (ρ' : t → ℝ) (ξ' : ι → ℂ) (I' : ι → n → ℂ), IsDesignBox ρ' →
        LinearIndependent ℂ (fun m : S ↦ I' m) →
        (∀ m ∈ S, IsLossyCMAMode R₀ X₀ (materialMatrix Rvac Rmet Ψ (filteredDensity W β η ρ'))
          (ξ' m) (I' m)) → mimoMaxResonanceObj S hS ν ξ ≤ mimoMaxResonanceObj S hS ν ξ' := by
  rw [isOptimalMimoBound_iff, isFeasibleMimoBound_iff_le hν S hS]; constructor
  · rintro ⟨⟨hρ, hLin, hMode, hle⟩, hopt⟩
    have hz : z = mimoMaxResonanceObj S hS ν ξ := le_antisymm
      (hopt _ _ _ _ ((isFeasibleMimoBound_iff_le hν S hS).mpr ⟨hρ, hLin, hMode, le_rfl⟩)) hle
    refine ⟨hρ, hLin, hMode, hz, fun ρ' ξ' I' hρ' hLin' hMode' ↦ ?_⟩
    exact hz ▸ hopt _ _ _ _
      ((isFeasibleMimoBound_iff_le hν S hS).mpr ⟨hρ', hLin', hMode', le_rfl⟩)
  · rintro ⟨hρ, hLin, hMode, rfl, hopt⟩
    refine ⟨⟨hρ, hLin, hMode, le_rfl⟩, fun ρ' z' ξ' I' hf' ↦ ?_⟩
    obtain ⟨hρ', hLin', hMode', hz'⟩ := (isFeasibleMimoBound_iff_le hν S hS).mp hf'
    exact (hopt ρ' ξ' I' hρ' hLin' hMode').trans hz'

/-- At zero loss weight `ν = 0`, `mimoMaxResonanceObj S hS 0 ξ` equals `(mimoMaxAbsLam S hS ξ) ^ 2`.
-/
theorem mimoMaxResonanceObj_zero_eq_sq_mimoMaxAbsLam (S : Finset ι) (hS : S.Nonempty)
    (ξ : ι → ℂ) : mimoMaxResonanceObj S hS 0 ξ = mimoMaxAbsLam S hS ξ ^ 2 := by
  rw [mimoMaxResonanceObj_def, mimoMaxAbsLam_def]; refine le_antisymm ?_ ?_
  · refine Finset.sup'_le hS _ fun m hm ↦ ?_
    rw [resonanceTaskObjective_zero_param, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (Finset.le_sup' (fun k ↦ |(ξ k).re|) hm) 2
  · obtain ⟨m₀, hm₀, hm₀_eq⟩ := Finset.exists_mem_eq_sup' hS (fun k ↦ |(ξ k).re|)
    rw [hm₀_eq, sq_abs, ← resonanceTaskObjective_zero_param (ξ m₀)]
    exact Finset.le_sup' (fun k ↦ resonanceTaskObjective 0 (ξ k)) hm₀

/-- Order equivalence between `mimoMaxResonanceObj S hS 0` and `mimoMaxAbsLam S hS`. -/
theorem mimoMaxResonanceObj_zero_le_iff (S : Finset ι) (hS : S.Nonempty) (ξ₁ ξ₂ : ι → ℂ) :
    mimoMaxResonanceObj S hS 0 ξ₁ ≤ mimoMaxResonanceObj S hS 0 ξ₂ ↔
      mimoMaxAbsLam S hS ξ₁ ≤ mimoMaxAbsLam S hS ξ₂ := by
  rw [mimoMaxResonanceObj_zero_eq_sq_mimoMaxAbsLam, mimoMaxResonanceObj_zero_eq_sq_mimoMaxAbsLam]
  have h₁ := mimoMaxAbsLam_nonneg S hS ξ₁; have h₂ := mimoMaxAbsLam_nonneg S hS ξ₂
  exact ⟨fun hsq ↦ by nlinarith, fun hle ↦ pow_le_pow_left₀ h₁ hle 2⟩

end MimoTasks

/-! ### Non-vacuity witness on symmetric positive-definite `2 × 2` matrices -/

section NonVacuity

private def witnessR₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 2 else 1
private def witnessX₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 1 else -1
private def witnessΨ : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
  fun k ↦ if k = 0 then (1 : Matrix (Fin 2) (Fin 2) ℝ) else Matrix.of fun _ _ ↦ 1

private lemma witnessR₀_posDef : witnessR₀.PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [witnessR₀]) fun x hx ↦ ?_
  have hexp : star x ⬝ᵥ (witnessR₀ *ᵥ x) = x 0 ^ 2 + x 1 ^ 2 + (x 0 + x 1) ^ 2 := by
    simp [Fin.sum_univ_two, dotProduct, mulVec, witnessR₀]; ring
  rw [hexp]; rcases eq_or_ne (x 0) 0 with h0 | h0
  · have h1 : x 1 ≠ 0 := fun h1 ↦ hx (funext fun i ↦ by fin_cases i <;> simp [h0, h1])
    have : 0 < x 1 ^ 2 := sq_pos_of_ne_zero h1; positivity
  · have : 0 < x 0 ^ 2 := sq_pos_of_ne_zero h0; positivity

private lemma witnessΨ_posSemidef (k : Fin 2) : (witnessΨ k).PosSemidef := by
  match k with
  | 0 => simpa [witnessΨ] using (PosDef.one (n := Fin 2) (R := ℝ)).posSemidef
  | 1 =>
    refine PosSemidef.of_dotProduct_mulVec_nonneg
      (by ext i j; fin_cases i <;> fin_cases j <;> simp [witnessΨ]) fun x ↦ ?_
    have hexp : star x ⬝ᵥ (witnessΨ 1 *ᵥ x) = (x 0 + x 1) ^ 2 := by
      simp [Fin.sum_univ_two, dotProduct, mulVec, witnessΨ]; ring
    rw [hexp]; exact sq_nonneg _

/-- Joint non-vacuity witness on symmetric positive-definite `2 × 2` matrices proving simultaneous
feasibility of `IsFeasibleResonanceTask`, `IsFeasibleAreaResonanceTask`, `IsFeasibleModalQTask`,
and `IsFeasibleMimoBound` with `0 < ν`, distinct eigenvalues `ξ 0 ≠ ξ 1`, and linearly independent
mode currents (plus global optimality at `ν = 0`). -/
theorem exists_joint_feasible_tasks_witness :
    ∃ (R₀ X₀ X₀' : Matrix (Fin 2) (Fin 2) ℝ) (Rvac Rmet : ℝ)
      (Ψ : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) (W : Matrix (Fin 2) (Fin 2) ℝ)
      (β η ν : ℝ) (A : Fin 2 → ℝ) (A₀ Sf : ℝ)
      (ρ : Fin 2 → ℝ) (z : ℝ) (ξ : Fin 2 → ℂ) (I : Fin 2 → Fin 2 → ℂ),
      R₀.PosDef ∧ X₀.IsSymm ∧ X₀'.PosDef ∧ (∀ k, (Ψ k).PosSemidef) ∧
        0 < Rmet ∧ Rmet < Rvac ∧ 0 < β ∧ η ∈ Set.Ioo (0 : ℝ) 1 ∧ 0 < ν ∧ ξ 0 ≠ ξ 1 ∧
        (∀ i j, 0 ≤ W i j) ∧ (∀ i, 0 < ∑ j, W i j) ∧
        (∀ i, 0 ≤ A i) ∧ 0 < A₀ ∧ ∑ i, A i = A₀ ∧
        IsFeasibleResonanceTask R₀ X₀ Rvac Rmet Ψ W β η ρ (ξ 0) (I 0) ∧
        IsFeasibleAreaResonanceTask R₀ X₀ Rvac Rmet Ψ W β η A A₀ Sf ρ (ξ 0) (I 0) ∧
        IsFeasibleModalQTask R₀ X₀ Rvac Rmet Ψ W β η ρ (ξ 0) (I 0) ∧
        IsFeasibleMimoBound R₀ X₀ Rvac Rmet Ψ W β η ν Finset.univ ρ z ξ I ∧
        IsOptimalResonanceTask R₀ X₀ Rvac Rmet Ψ W β η 0 ρ (ξ 0) (I 0) := by
  let W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of (conicFilterWeight 1 fun i : Fin 2 ↦ (i : ℝ))
  let ρ : Fin 2 → ℝ := fun _ ↦ 1 / 2
  let ξ : Fin 2 → ℂ := fun m ↦ if m = 0 then -4 * Complex.I else 2 - 4 * Complex.I
  let I : Fin 2 → Fin 2 → ℂ := fun m i ↦ if m = 0 then 1 else if i = 0 then 1 else -1
  have hW_pos : ∀ i, 0 < ∑ j, W i j := fun i ↦ rowSum_conicFilterWeight_pos one_pos _ i
  have hfilt : filteredDensity W 1 (1 / 2) ρ = ρ := filteredDensity_const_half hW_pos one_pos
  have hsurf : surfaceResistivity 8 1 (1 / 2) = 4 := by
    rw [surfaceResistivity_half (by norm_num) (by norm_num), Real.one_rpow, mul_one,
      show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num)]
    norm_num
  have hmat : materialMatrix 8 1 witnessΨ (filteredDensity W 1 (1 / 2) ρ) = 4 • witnessR₀ := by
    rw [hfilt]; ext i j; rw [materialMatrix_apply, Fin.sum_univ_two]
    simp only [ρ, hsurf, Matrix.smul_apply]
    fin_cases i <;> fin_cases j <;> norm_num [witnessΨ, witnessR₀]
  have hmode (m : Fin 2) : IsLossyCMAMode witnessR₀ witnessX₀
      (materialMatrix 8 1 witnessΨ (filteredDensity W 1 (1 / 2) ρ)) (ξ m) (I m) := by
    rw [isLossyCMAMode_iff, hmat]
    refine ⟨fun h0 ↦ by have h00 := congrFun h0 0; fin_cases m <;> norm_num [I] at h00, ?_⟩
    ext i; fin_cases m <;> fin_cases i <;>
      (apply Complex.ext <;> norm_num [lossySystemMatrix_apply, mulVec, dotProduct,
        Fin.sum_univ_two, witnessX₀, witnessR₀, ξ, I])
  have hξ01 : ξ 0 ≠ ξ 1 := by
    intro hEq; have hre := congrArg Complex.re hEq; norm_num [ξ] at hre
  have hLin : LinearIndependent ℂ (fun m : (Finset.univ : Finset (Fin 2)) ↦ I m) :=
    linearIndependent_of_pairwise_ne_lossyCMAMode witnessR₀_posDef (fun m _ ↦ hmode m)
      fun m₁ _ m₂ _ hne ↦ by
        fin_cases m₁ <;> fin_cases m₂
        · exact absurd rfl hne
        · exact hξ01
        · exact hξ01.symm
        · exact absurd rfl hne
  have hres : IsFeasibleResonanceTask witnessR₀ witnessX₀ 8 1 witnessΨ
      W 1 (1 / 2) ρ (ξ 0) (I 0) := ⟨isDesignBox_const_half, hmode 0⟩
  have harea : IsFeasibleAreaResonanceTask witnessR₀ witnessX₀ 8 1 witnessΨ
      W 1 (1 / 2) (fun _ ↦ 1 / 2) 1 (1 / 2) ρ (ξ 0) (I 0) := by
    refine ⟨hres, ?_⟩
    rw [hasMinAreaFraction_iff, hfilt, areaFraction_apply, Fin.sum_univ_two]; norm_num [ρ]
  have hmimo : IsFeasibleMimoBound witnessR₀ witnessX₀ 8 1 witnessΨ
      W 1 (1 / 2) 1 Finset.univ ρ 20 ξ I :=
    ⟨isDesignBox_const_half, by norm_num, hLin, fun m _ ↦ hmode m,
      fun m _ ↦ by fin_cases m <;> norm_num [resonanceTaskObjective_eq, ξ]⟩
  exact ⟨witnessR₀, witnessX₀, witnessR₀, 8, 1, witnessΨ, W, 1, 1 / 2, 1,
    fun _ ↦ 1 / 2, 1, 1 / 2, ρ, 20, ξ, I, witnessR₀_posDef,
    by ext i j; fin_cases i <;> fin_cases j <;> simp [witnessX₀],
    witnessR₀_posDef, witnessΨ_posSemidef, by norm_num, by norm_num, one_pos,
    ⟨by norm_num, by norm_num⟩, one_pos, hξ01,
    fun i j ↦ conicFilterWeight_nonneg 1 _ i j, hW_pos,
    fun _ ↦ by norm_num, by norm_num, by norm_num [Fin.sum_univ_two], hres, harea, hres, hmimo,
    isOptimalResonanceTask_of_zero le_rfl hres (by simp [resonanceTaskObjective_zero_param, ξ])⟩

end NonVacuity

end Papers.arxiv_2502_03985

end
