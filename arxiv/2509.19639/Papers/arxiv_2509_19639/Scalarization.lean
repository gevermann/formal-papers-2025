module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I. B. Wadhawan, M. M. Rizvi, "Green
   Inventory Management: Leveraging Multiobjective Reverse Logistics", arXiv:2509.19639v2,
   https://arxiv.org/abs/2509.19639v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.Optimization.Multiobjective.LocalCriticality
public import Papers.arxiv_2509_19639.Energy

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Feasible-Value-Constraint Scalarization (`arXiv:2509.19639v2`)

Formalization of the feasible-value-constraint scalarization framework in Section 6
of Wadhawan and Rizvi, *Green Inventory Management: Leveraging Multiobjective Reverse Logistics*
(`arXiv:2509.19639v2`, `EPQ_V2_ArXiV.tex`):
- The strictly positive normalized weight simplex `fvcWeightSet` (`W`).
- The feasible-value-constraint scalarization subproblems `(P_{\hat{x}}^1)`–`(P_{\hat{x}}^4)`
  (`\eqref{nchep1}`–`\eqref{nchep4}`) for the inventory-GHG and
  inventory-energy bi-objective models.
- Weak and strong Pareto-efficiency soundness, exact positive-objective and utopia-shifted Pareto
  completeness with weight balancing `w_1 J_1(\hat{x}) = w_2 J_2(\hat{x})`, compact slice
  minimization over mixed-integer decision vectors, and attainment of scalarized minima.

## Main declarations

- `Papers.arxiv_2509_19639.fvcWeightSet`,
  `Papers.arxiv_2509_19639.fvcConstraintSet1`,
  `Papers.arxiv_2509_19639.fvcConstraintSet2`,
  `Papers.arxiv_2509_19639.ghgFVCSet1`,
  `Papers.arxiv_2509_19639.ghgFVCSet2`,
  `Papers.arxiv_2509_19639.energyFVCSet1`,
  `Papers.arxiv_2509_19639.energyFVCSet2`.
- `Papers.arxiv_2509_19639.isWeaklyEfficient_of_isMinOn_fvc1`,
  `Papers.arxiv_2509_19639.isWeaklyEfficient_of_isMinOn_fvc2`,
  `Papers.arxiv_2509_19639.isEfficient_of_isMinOn_fvc1_of_obj_eq`,
  `Papers.arxiv_2509_19639.isEfficient_of_isMinOn_fvc2_of_obj_eq`,
  `Papers.arxiv_2509_19639.isEfficient_of_unique_isMinOn_fvc1`,
  `Papers.arxiv_2509_19639.isEfficient_of_unique_isMinOn_fvc2`,
  `Papers.arxiv_2509_19639.exists_fvcWeight_balance_and_isMinOn_of_isEfficient`,
  `Papers.arxiv_2509_19639.exists_fvcWeight_shifted_of_isEfficient`.
- `Papers.arxiv_2509_19639.exists_isMinOn_ghgFVCSet1`,
  `Papers.arxiv_2509_19639.exists_isMinOn_ghgFVCSet2`,
  `Papers.arxiv_2509_19639.exists_isMinOn_energyFVCSet1`,
  `Papers.arxiv_2509_19639.exists_isMinOn_energyFVCSet2`.

## Source correspondence

- `EPQ_V2_ArXiV.tex` (`arXiv:2509.19639v2`):
  - Section 6.1 (, `\eqref{nchep1}`, `\eqref{nchep2}`, lines 698–734):
    `fvcWeightSet`, `ghgFVCSet1`, `ghgFVCSet2`, `exists_isMinOn_ghgFVCSet1`,
    `exists_isMinOn_ghgFVCSet2`.
  - Section 6.2 (, `\eqref{nchep3}`, `\eqref{nchep4}`, lines 795–827):
    `energyFVCSet1`, `energyFVCSet2`, `exists_fvcWeight_shifted_of_isEfficient`,
    `exists_isMinOn_energyFVCSet1`, `exists_isMinOn_energyFVCSet2`.
-/

public section

namespace Papers.arxiv_2509_19639

/-! ### Feasible-Value-Constraint Weights and Subproblems -/

/-- Strictly positive normalized weight set `W = {w ∈ ℝ^2 | w_1, w_2 > 0 ∧ w_1 + w_2 = 1}`. -/
def fvcWeightSet : Set (Fin 2 → ℝ) :=
  {w | 0 < w 0 ∧ 0 < w 1 ∧ w 0 + w 1 = 1}

/-- Definitional equality for `fvcWeightSet`. -/
theorem fvcWeightSet_def :
    fvcWeightSet = {w | 0 < w 0 ∧ 0 < w 1 ∧ w 0 + w 1 = 1} := by rfl

@[simp, grind =]
theorem mem_fvcWeightSet_iff {w : Fin 2 → ℝ} :
    w ∈ fvcWeightSet ↔ 0 < w 0 ∧ 0 < w 1 ∧ w 0 + w 1 = 1 := by rfl

/-- Feasible set `{x ∈ S | w 1 * J x 1 ≤ w 0 * J xHat 0}` of the first feasible-value-constraint
scalarization subproblem minimizing `w 0 * J x 0`. -/
def fvcConstraintSet1 {U : Type*} (S : Set U) (J : U → Fin 2 → ℝ) (w : Fin 2 → ℝ)
    (xHat : U) : Set U :=
  {x ∈ S | w 1 * J x 1 ≤ w 0 * J xHat 0}

/-- Definitional equality for `fvcConstraintSet1`. -/
theorem fvcConstraintSet1_def {U : Type*} (S : Set U) (J : U → Fin 2 → ℝ) (w : Fin 2 → ℝ)
    (xHat : U) : fvcConstraintSet1 S J w xHat = {x ∈ S | w 1 * J x 1 ≤ w 0 * J xHat 0} := by rfl

@[simp, grind =]
theorem mem_fvcConstraintSet1_iff {U : Type*} {S : Set U} {J : U → Fin 2 → ℝ}
    {w : Fin 2 → ℝ} {xHat x : U} :
    x ∈ fvcConstraintSet1 S J w xHat ↔ x ∈ S ∧ w 1 * J x 1 ≤ w 0 * J xHat 0 := by rfl

/-- Feasible set `{x ∈ S | w 0 * J x 0 ≤ w 1 * J xHat 1}` of the second feasible-value-constraint
scalarization subproblem minimizing `w 1 * J x 1`. -/
def fvcConstraintSet2 {U : Type*} (S : Set U) (J : U → Fin 2 → ℝ) (w : Fin 2 → ℝ)
    (xHat : U) : Set U :=
  {x ∈ S | w 0 * J x 0 ≤ w 1 * J xHat 1}

/-- Definitional equality for `fvcConstraintSet2`. -/
theorem fvcConstraintSet2_def {U : Type*} (S : Set U) (J : U → Fin 2 → ℝ) (w : Fin 2 → ℝ)
    (xHat : U) : fvcConstraintSet2 S J w xHat = {x ∈ S | w 0 * J x 0 ≤ w 1 * J xHat 1} := by rfl

@[simp, grind =]
theorem mem_fvcConstraintSet2_iff {U : Type*} {S : Set U} {J : U → Fin 2 → ℝ}
    {w : Fin 2 → ℝ} {xHat x : U} :
    x ∈ fvcConstraintSet2 S J w xHat ↔ x ∈ S ∧ w 0 * J x 0 ≤ w 1 * J xHat 1 := by rfl

/-- Feasible set of the first inventory-GHG feasible-value-constraint subproblem
`\eqref{nchep1}`. -/
noncomputable def ghgFVCSet1 (par : InventoryRates) (env : EnvironmentalRates) (w : Fin 2 → ℝ)
    (xHat : Fin 5 → ℝ) : Set (Fin 5 → ℝ) :=
  fvcConstraintSet1 par.feasibleSet (ghgBiObj par env) w xHat

/-- Definitional equality for `ghgFVCSet1`. -/
theorem ghgFVCSet1_def (par : InventoryRates) (env : EnvironmentalRates) (w : Fin 2 → ℝ)
    (xHat : Fin 5 → ℝ) :
    ghgFVCSet1 par env w xHat = fvcConstraintSet1 par.feasibleSet (ghgBiObj par env) w xHat :=
  by rfl

@[simp, grind =]
theorem mem_ghgFVCSet1_iff {par : InventoryRates} {env : EnvironmentalRates} {w : Fin 2 → ℝ}
    {xHat x : Fin 5 → ℝ} :
    x ∈ ghgFVCSet1 par env w xHat ↔
      x ∈ par.feasibleSet ∧ w 1 * ghgCost par env x ≤ w 0 * par.inventoryCost xHat := by
  simp only [ghgFVCSet1_def, mem_fvcConstraintSet1_iff, ghgBiObj_zero, ghgBiObj_one]

/-- Feasible set of the second inventory-GHG feasible-value-constraint subproblem
`\eqref{nchep2}`. -/
noncomputable def ghgFVCSet2 (par : InventoryRates) (env : EnvironmentalRates) (w : Fin 2 → ℝ)
    (xHat : Fin 5 → ℝ) : Set (Fin 5 → ℝ) :=
  fvcConstraintSet2 par.feasibleSet (ghgBiObj par env) w xHat

/-- Definitional equality for `ghgFVCSet2`. -/
theorem ghgFVCSet2_def (par : InventoryRates) (env : EnvironmentalRates) (w : Fin 2 → ℝ)
    (xHat : Fin 5 → ℝ) :
    ghgFVCSet2 par env w xHat = fvcConstraintSet2 par.feasibleSet (ghgBiObj par env) w xHat :=
  by rfl

@[simp, grind =]
theorem mem_ghgFVCSet2_iff {par : InventoryRates} {env : EnvironmentalRates} {w : Fin 2 → ℝ}
    {xHat x : Fin 5 → ℝ} :
    x ∈ ghgFVCSet2 par env w xHat ↔
      x ∈ par.feasibleSet ∧ w 0 * par.inventoryCost x ≤ w 1 * ghgCost par env xHat := by
  simp only [ghgFVCSet2_def, mem_fvcConstraintSet2_iff, ghgBiObj_zero, ghgBiObj_one]

/-- Feasible set of the first inventory-energy feasible-value-constraint subproblem
`\eqref{nchep3}`. -/
noncomputable def energyFVCSet1 (par : InventoryRates) (env : EnvironmentalRates) (w : Fin 2 → ℝ)
    (xHat : Fin 5 → ℝ) : Set (Fin 5 → ℝ) :=
  fvcConstraintSet1 par.feasibleSet (energyBiObj par env) w xHat

/-- Definitional equality for `energyFVCSet1`. -/
theorem energyFVCSet1_def (par : InventoryRates) (env : EnvironmentalRates) (w : Fin 2 → ℝ)
    (xHat : Fin 5 → ℝ) :
    energyFVCSet1 par env w xHat =
      fvcConstraintSet1 par.feasibleSet (energyBiObj par env) w xHat := by rfl

@[simp, grind =]
theorem mem_energyFVCSet1_iff {par : InventoryRates} {env : EnvironmentalRates} {w : Fin 2 → ℝ}
    {xHat x : Fin 5 → ℝ} :
    x ∈ energyFVCSet1 par env w xHat ↔
      x ∈ par.feasibleSet ∧ w 1 * energyCost par env x ≤ w 0 * par.inventoryCost xHat := by
  simp only [energyFVCSet1_def, mem_fvcConstraintSet1_iff, energyBiObj_zero, energyBiObj_one]

/-- Feasible set of the second inventory-energy feasible-value-constraint subproblem
`\eqref{nchep4}`. -/
noncomputable def energyFVCSet2 (par : InventoryRates) (env : EnvironmentalRates) (w : Fin 2 → ℝ)
    (xHat : Fin 5 → ℝ) : Set (Fin 5 → ℝ) :=
  fvcConstraintSet2 par.feasibleSet (energyBiObj par env) w xHat

/-- Definitional equality for `energyFVCSet2`. -/
theorem energyFVCSet2_def (par : InventoryRates) (env : EnvironmentalRates) (w : Fin 2 → ℝ)
    (xHat : Fin 5 → ℝ) :
    energyFVCSet2 par env w xHat =
      fvcConstraintSet2 par.feasibleSet (energyBiObj par env) w xHat := by rfl

@[simp, grind =]
theorem mem_energyFVCSet2_iff {par : InventoryRates} {env : EnvironmentalRates} {w : Fin 2 → ℝ}
    {xHat x : Fin 5 → ℝ} :
    x ∈ energyFVCSet2 par env w xHat ↔
      x ∈ par.feasibleSet ∧ w 0 * par.inventoryCost x ≤ w 1 * energyCost par env xHat := by
  simp only [energyFVCSet2_def, mem_fvcConstraintSet2_iff, energyBiObj_zero, energyBiObj_one]

/-! ### Pareto Soundness and Completeness of Feasible-Value-Constraint Scalarization -/

/-- Any feasible minimizer of `fvcConstraintSet1 S J w xHat` with `w ∈ fvcWeightSet` is weakly
Pareto efficient on `S` for `J`. -/
theorem isWeaklyEfficient_of_isMinOn_fvc1 {U : Type*} {S : Set U} {J : U → Fin 2 → ℝ}
    {w : Fin 2 → ℝ} {xHat xStar : U} (hw : w ∈ fvcWeightSet)
    (hxStar : xStar ∈ fvcConstraintSet1 S J w xHat)
    (hmin : IsMinOn (fun x ↦ w 0 * J x 0) (fvcConstraintSet1 S J w xHat) xStar) :
    Multiobjective.IsWeaklyEfficient S J xStar := by
  rw [mem_fvcWeightSet_iff] at hw
  rw [mem_fvcConstraintSet1_iff] at hxStar
  refine Multiobjective.isWeaklyEfficient_iff.mpr ⟨hxStar.1, fun x hxS hdom ↦ ?_⟩
  rw [Multiobjective.stronglyDominates_fin_two] at hdom
  have hxFVC : x ∈ fvcConstraintSet1 S J w xHat :=
    ⟨hxS, le_trans (mul_le_mul_of_nonneg_left hdom.2.le hw.2.1.le) hxStar.2⟩
  have hle : w 0 * J xStar 0 ≤ w 0 * J x 0 := hmin hxFVC
  nlinarith [hw.1, hdom.1]

/-- Any feasible minimizer of `fvcConstraintSet2 S J w xHat` with `w ∈ fvcWeightSet` is weakly
Pareto efficient on `S` for `J`. -/
theorem isWeaklyEfficient_of_isMinOn_fvc2 {U : Type*} {S : Set U} {J : U → Fin 2 → ℝ}
    {w : Fin 2 → ℝ} {xHat xStar : U} (hw : w ∈ fvcWeightSet)
    (hxStar : xStar ∈ fvcConstraintSet2 S J w xHat)
    (hmin : IsMinOn (fun x ↦ w 1 * J x 1) (fvcConstraintSet2 S J w xHat) xStar) :
    Multiobjective.IsWeaklyEfficient S J xStar := by
  rw [mem_fvcWeightSet_iff] at hw
  rw [mem_fvcConstraintSet2_iff] at hxStar
  refine Multiobjective.isWeaklyEfficient_iff.mpr ⟨hxStar.1, fun x hxS hdom ↦ ?_⟩
  rw [Multiobjective.stronglyDominates_fin_two] at hdom
  have hxFVC : x ∈ fvcConstraintSet2 S J w xHat :=
    ⟨hxS, le_trans (mul_le_mul_of_nonneg_left hdom.1.le hw.1.le) hxStar.2⟩
  have hle : w 1 * J xStar 1 ≤ w 1 * J x 1 := hmin hxFVC
  nlinarith [hw.2.1, hdom.2]

/-- Objective-unique minimizer Pareto efficiency for `fvcConstraintSet1`. -/
theorem isEfficient_of_isMinOn_fvc1_of_obj_eq {U : Type*} {S : Set U} {J : U → Fin 2 → ℝ}
    {w : Fin 2 → ℝ} {xHat xStar : U} (hw : w ∈ fvcWeightSet)
    (hxStar : xStar ∈ fvcConstraintSet1 S J w xHat)
    (hmin : IsMinOn (fun x ↦ w 0 * J x 0) (fvcConstraintSet1 S J w xHat) xStar)
    (huniq : ∀ x ∈ fvcConstraintSet1 S J w xHat, J x 0 = J xStar 0 → J x = J xStar) :
    Multiobjective.IsEfficient S J xStar := by
  rw [mem_fvcWeightSet_iff] at hw
  rw [mem_fvcConstraintSet1_iff] at hxStar
  refine Multiobjective.isEfficient_iff_eq_of_le.mpr ⟨hxStar.1, fun x hxS hle ↦ ?_⟩
  have hxFVC : x ∈ fvcConstraintSet1 S J w xHat :=
    ⟨hxS, le_trans (mul_le_mul_of_nonneg_left (hle 1) hw.2.1.le) hxStar.2⟩
  have hminx : w 0 * J xStar 0 ≤ w 0 * J x 0 := hmin hxFVC
  have h0_ge : J xStar 0 ≤ J x 0 := (mul_le_mul_iff_right₀ hw.1).mp hminx
  exact huniq x hxFVC (le_antisymm (hle 0) h0_ge)

/-- Objective-unique minimizer Pareto efficiency for `fvcConstraintSet2`. -/
theorem isEfficient_of_isMinOn_fvc2_of_obj_eq {U : Type*} {S : Set U} {J : U → Fin 2 → ℝ}
    {w : Fin 2 → ℝ} {xHat xStar : U} (hw : w ∈ fvcWeightSet)
    (hxStar : xStar ∈ fvcConstraintSet2 S J w xHat)
    (hmin : IsMinOn (fun x ↦ w 1 * J x 1) (fvcConstraintSet2 S J w xHat) xStar)
    (huniq : ∀ x ∈ fvcConstraintSet2 S J w xHat, J x 1 = J xStar 1 → J x = J xStar) :
    Multiobjective.IsEfficient S J xStar := by
  rw [mem_fvcWeightSet_iff] at hw
  rw [mem_fvcConstraintSet2_iff] at hxStar
  refine Multiobjective.isEfficient_iff_eq_of_le.mpr ⟨hxStar.1, fun x hxS hle ↦ ?_⟩
  have hxFVC : x ∈ fvcConstraintSet2 S J w xHat :=
    ⟨hxS, le_trans (mul_le_mul_of_nonneg_left (hle 0) hw.1.le) hxStar.2⟩
  have hminx : w 1 * J xStar 1 ≤ w 1 * J x 1 := hmin hxFVC
  have h1_ge : J xStar 1 ≤ J x 1 := (mul_le_mul_iff_right₀ hw.2.1).mp hminx
  exact huniq x hxFVC (le_antisymm (hle 1) h1_ge)

/-- Unique minimizer Pareto efficiency for `fvcConstraintSet1`. -/
theorem isEfficient_of_unique_isMinOn_fvc1 {U : Type*} {S : Set U} {J : U → Fin 2 → ℝ}
    {w : Fin 2 → ℝ} {xHat xStar : U} (hw : w ∈ fvcWeightSet)
    (hxStar : xStar ∈ fvcConstraintSet1 S J w xHat)
    (hmin : IsMinOn (fun x ↦ w 0 * J x 0) (fvcConstraintSet1 S J w xHat) xStar)
    (huniq : ∀ x ∈ fvcConstraintSet1 S J w xHat,
      IsMinOn (fun y ↦ w 0 * J y 0) (fvcConstraintSet1 S J w xHat) x → x = xStar) :
    Multiobjective.IsEfficient S J xStar := by
  refine isEfficient_of_isMinOn_fvc1_of_obj_eq hw hxStar hmin fun x hx heq ↦ ?_
  have hminx : IsMinOn (fun y ↦ w 0 * J y 0) (fvcConstraintSet1 S J w xHat) x := by
    intro y hy
    change w 0 * J x 0 ≤ w 0 * J y 0
    rw [heq]
    exact hmin hy
  rw [huniq x hx hminx]

/-- Unique minimizer Pareto efficiency for `fvcConstraintSet2`. -/
theorem isEfficient_of_unique_isMinOn_fvc2 {U : Type*} {S : Set U} {J : U → Fin 2 → ℝ}
    {w : Fin 2 → ℝ} {xHat xStar : U} (hw : w ∈ fvcWeightSet)
    (hxStar : xStar ∈ fvcConstraintSet2 S J w xHat)
    (hmin : IsMinOn (fun x ↦ w 1 * J x 1) (fvcConstraintSet2 S J w xHat) xStar)
    (huniq : ∀ x ∈ fvcConstraintSet2 S J w xHat,
      IsMinOn (fun y ↦ w 1 * J y 1) (fvcConstraintSet2 S J w xHat) x → x = xStar) :
    Multiobjective.IsEfficient S J xStar := by
  refine isEfficient_of_isMinOn_fvc2_of_obj_eq hw hxStar hmin fun x hx heq ↦ ?_
  have hminx : IsMinOn (fun y ↦ w 1 * J y 1) (fvcConstraintSet2 S J w xHat) x := by
    intro y hy
    change w 1 * J x 1 ≤ w 1 * J y 1
    rw [heq]
    exact hmin hy
  rw [huniq x hx hminx]

/-- **Completeness of the feasible-value-constraint approach**: every Pareto-efficient point
`xStar` with strictly positive objective coordinates `0 < J xStar 0` and `0 < J xStar 1` admits
an explicit weight vector `w ∈ fvcWeightSet` satisfying `w 0 * J xStar 0 = w 1 * J xStar 1` such
that `xStar` is an objective-unique minimizer of both `fvcConstraintSet1` and
`fvcConstraintSet2`. -/
theorem exists_fvcWeight_balance_and_isMinOn_of_isEfficient {U : Type*} {S : Set U}
    {J : U → Fin 2 → ℝ} {xStar : U} (hEff : Multiobjective.IsEfficient S J xStar)
    (hJ0 : 0 < J xStar 0) (hJ1 : 0 < J xStar 1) :
    ∃ w ∈ fvcWeightSet, w 0 * J xStar 0 = w 1 * J xStar 1 ∧
      xStar ∈ fvcConstraintSet1 S J w xStar ∧
      IsMinOn (fun x ↦ w 0 * J x 0) (fvcConstraintSet1 S J w xStar) xStar ∧
      (∀ x ∈ fvcConstraintSet1 S J w xStar,
        w 0 * J x 0 = w 0 * J xStar 0 → J x = J xStar) ∧
      xStar ∈ fvcConstraintSet2 S J w xStar ∧
      IsMinOn (fun x ↦ w 1 * J x 1) (fvcConstraintSet2 S J w xStar) xStar ∧
      (∀ x ∈ fvcConstraintSet2 S J w xStar,
        w 1 * J x 1 = w 1 * J xStar 1 → J x = J xStar) := by
  let denom : ℝ := J xStar 0 + J xStar 1
  have hden : 0 < denom := add_pos hJ0 hJ1
  let w : Fin 2 → ℝ := ![J xStar 1 / denom, J xStar 0 / denom]
  have hw0 : 0 < w 0 := div_pos hJ1 hden
  have hw1 : 0 < w 1 := div_pos hJ0 hden
  have hwSum : w 0 + w 1 = 1 := by
    simp only [w, Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp [hden.ne']
    ring
  have hbal : w 0 * J xStar 0 = w 1 * J xStar 1 := by
    simp only [w, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hx1 : xStar ∈ fvcConstraintSet1 S J w xStar := ⟨hEff.mem, hbal.symm.le⟩
  have hx2 : xStar ∈ fvcConstraintSet2 S J w xStar := ⟨hEff.mem, hbal.le⟩
  have hmin1 : IsMinOn (fun x ↦ w 0 * J x 0) (fvcConstraintSet1 S J w xStar) xStar := by
    intro x hx
    rw [mem_fvcConstraintSet1_iff] at hx
    have h1_le : J x 1 ≤ J xStar 1 := (mul_le_mul_iff_right₀ hw1).mp (hx.2.trans hbal.le)
    by_contra hlt
    change ¬ w 0 * J xStar 0 ≤ w 0 * J x 0 at hlt
    push Not at hlt
    have h0_lt : J x 0 < J xStar 0 := (mul_lt_mul_iff_right₀ hw0).mp hlt
    have hpi : J x < J xStar := Pi.lt_def.mpr ⟨Fin.forall_fin_two.mpr ⟨h0_lt.le, h1_le⟩, 0, h0_lt⟩
    exact hEff.not_lt hx.1 hpi
  have hmin2 : IsMinOn (fun x ↦ w 1 * J x 1) (fvcConstraintSet2 S J w xStar) xStar := by
    intro x hx
    rw [mem_fvcConstraintSet2_iff] at hx
    have h0_le : J x 0 ≤ J xStar 0 := (mul_le_mul_iff_right₀ hw0).mp (hx.2.trans hbal.symm.le)
    by_contra hlt
    change ¬ w 1 * J xStar 1 ≤ w 1 * J x 1 at hlt
    push Not at hlt
    have h1_lt : J x 1 < J xStar 1 := (mul_lt_mul_iff_right₀ hw1).mp hlt
    have hpi : J x < J xStar := Pi.lt_def.mpr ⟨Fin.forall_fin_two.mpr ⟨h0_le, h1_lt.le⟩, 1, h1_lt⟩
    exact hEff.not_lt hx.1 hpi
  have huniq1 : ∀ x ∈ fvcConstraintSet1 S J w xStar,
      w 0 * J x 0 = w 0 * J xStar 0 → J x = J xStar := by
    intro x hx heq
    rw [mem_fvcConstraintSet1_iff] at hx
    have h0 : J x 0 = J xStar 0 := (mul_right_inj' hw0.ne').mp heq
    have h1 : J x 1 ≤ J xStar 1 := (mul_le_mul_iff_right₀ hw1).mp (hx.2.trans hbal.le)
    exact (Multiobjective.isEfficient_iff_eq_of_le.mp hEff).2 x hx.1
      (fun i ↦ by fin_cases i <;> [exact h0.le; exact h1])
  have huniq2 : ∀ x ∈ fvcConstraintSet2 S J w xStar,
      w 1 * J x 1 = w 1 * J xStar 1 → J x = J xStar := by
    intro x hx heq
    rw [mem_fvcConstraintSet2_iff] at hx
    have h1 : J x 1 = J xStar 1 := (mul_right_inj' hw1.ne').mp heq
    have h0 : J x 0 ≤ J xStar 0 := (mul_le_mul_iff_right₀ hw0).mp (hx.2.trans hbal.symm.le)
    exact (Multiobjective.isEfficient_iff_eq_of_le.mp hEff).2 x hx.1
      (fun i ↦ by fin_cases i <;> [exact h0; exact h1.le])
  exact ⟨w, ⟨hw0, hw1, hwSum⟩, hbal, hx1, hmin1, huniq1, hx2, hmin2, huniq2⟩

/-- Utopia-shifted completeness: relative to any reference vector `z` strictly below `J xStar`
(such as a strict utopia vector `(-1000, -1000)` on line 826 of `EPQ_V2_ArXiV.tex`), every
Pareto-efficient point `xStar` is captured by `fvcConstraintSet1` and `fvcConstraintSet2` on
`fun x i ↦ J x i - z i`. -/
theorem exists_fvcWeight_shifted_of_isEfficient {U : Type*} {S : Set U}
    {J : U → Fin 2 → ℝ} {z : Fin 2 → ℝ} {xStar : U}
    (hEff : Multiobjective.IsEfficient S J xStar) (hz0 : z 0 < J xStar 0)
    (hz1 : z 1 < J xStar 1) :
    let J' : U → Fin 2 → ℝ := fun x i ↦ J x i - z i
    ∃ w ∈ fvcWeightSet, w 0 * J' xStar 0 = w 1 * J' xStar 1 ∧
      xStar ∈ fvcConstraintSet1 S J' w xStar ∧
      IsMinOn (fun x ↦ w 0 * J' x 0) (fvcConstraintSet1 S J' w xStar) xStar ∧
      xStar ∈ fvcConstraintSet2 S J' w xStar ∧
      IsMinOn (fun x ↦ w 1 * J' x 1) (fvcConstraintSet2 S J' w xStar) xStar := by
  intro J'
  have hEff' : Multiobjective.IsEfficient S J' xStar := by
    refine Multiobjective.isEfficient_iff_eq_of_le.mpr ⟨hEff.mem, fun x hx hle ↦ ?_⟩
    have hle_orig : J x ≤ J xStar := fun i ↦ by have hi := hle i; dsimp [J'] at hi; linarith
    have heq_orig := (Multiobjective.isEfficient_iff_eq_of_le.mp hEff).2 x hx hle_orig
    ext i
    dsimp [J']
    rw [heq_orig]
  obtain ⟨w, hw, hbal, hx1, hmin1, _, hx2, hmin2, _⟩ :=
    exists_fvcWeight_balance_and_isMinOn_of_isEfficient hEff' (sub_pos.mpr hz0) (sub_pos.mpr hz1)
  exact ⟨w, hw, hbal, hx1, hmin1, hx2, hmin2⟩

/-! ### Compact Slice Minimization Over Mixed-Integer Subsets -/

/-- Attainment of a global minimizer of `f` over a nonempty subset `S ⊆ par.feasibleSet` whose
integer projections `(Q_p, Q_r, m, n)` are finite, whose `s ∈ [0, 1]` slices are closed, and along
which `s ↦ f (setQuality x s)` is continuous. -/
theorem exists_isMinOn_of_finite_intTuples_closed_slices (par : InventoryRates)
    {S : Set (Fin 5 → ℝ)} (hS_sub : S ⊆ par.feasibleSet) (hS_ne : S.Nonempty)
    (hS_fin : {t : ℕ × ℕ × ℕ × ℕ |
      ∃ s : ℝ, decisionVec t.1 t.2.1 t.2.2.1 t.2.2.2 s ∈ S}.Finite)
    (hS_closed : ∀ t : ℕ × ℕ × ℕ × ℕ,
      IsClosed {s ∈ Set.Icc (0 : ℝ) 1 | decisionVec t.1 t.2.1 t.2.2.1 t.2.2.2 s ∈ S})
    (f : (Fin 5 → ℝ) → ℝ) (hf_cont : ∀ x : Fin 5 → ℝ, Continuous fun s ↦ f (setQuality x s)) :
    ∃ xStar ∈ S, IsMinOn f S xStar := by
  classical
  let T : Finset (ℕ × ℕ × ℕ × ℕ) := hS_fin.toFinset
  let base : ℕ × ℕ × ℕ × ℕ → Fin 5 → ℝ := fun t ↦ decisionVec t.1 t.2.1 t.2.2.1 t.2.2.2 0
  let slice : ℕ × ℕ × ℕ × ℕ → Set ℝ := fun t ↦
    {s ∈ Set.Icc (0 : ℝ) 1 | decisionVec t.1 t.2.1 t.2.2.1 t.2.2.2 s ∈ S}
  have hslice_compact : ∀ t : ℕ × ℕ × ℕ × ℕ, IsCompact (slice t) := fun t ↦
    isCompact_Icc.of_isClosed_subset (hS_closed t) (fun _ hs ↦ hs.1)
  have hf_slice_cont : ∀ t : ℕ × ℕ × ℕ × ℕ,
      Continuous fun s ↦ f (decisionVec t.1 t.2.1 t.2.2.1 t.2.2.2 s) := by
    intro t
    have heq : (fun s ↦ f (decisionVec t.1 t.2.1 t.2.2.1 t.2.2.2 s)) =
        fun s ↦ f (setQuality (base t) s) := by
      funext s
      dsimp [base]
      rw [setQuality_decisionVec]
    rw [heq]
    exact hf_cont (base t)
  have hmin_slice : ∀ t : ℕ × ℕ × ℕ × ℕ, (slice t).Nonempty →
      ∃ s ∈ slice t,
        IsMinOn (fun s ↦ f (decisionVec t.1 t.2.1 t.2.2.1 t.2.2.2 s)) (slice t) s :=
    fun t hne ↦ (hslice_compact t).exists_isMinOn hne (hf_slice_cont t).continuousOn
  let pickS : ℕ × ℕ × ℕ × ℕ → ℝ := fun t ↦
    if hne : (slice t).Nonempty then (hmin_slice t hne).choose else 0
  have hdecomp : ∀ x ∈ S, ∃ Qp Qr m n, (Qp, Qr, m, n) ∈ T ∧
      x 4 ∈ slice (Qp, Qr, m, n) ∧ decisionVec Qp Qr m n (x 4) = x := by
    intro x hx
    have hx_feas := hS_sub hx
    rw [InventoryRates.mem_feasibleSet_iff, isIntegralDecision_iff] at hx_feas
    rcases hx_feas with ⟨⟨⟨Qp, _, h0⟩, ⟨Qr, _, h1⟩, ⟨m, _, h2⟩, ⟨n, _, h3⟩, hs0, hs1⟩, _, _⟩
    have hxeq : decisionVec Qp Qr m n (x 4) = x := by
      ext i
      fin_cases i
      · exact (decisionVec_zero Qp Qr m n (x 4)).trans h0.symm
      · exact (decisionVec_one Qp Qr m n (x 4)).trans h1.symm
      · exact (decisionVec_two Qp Qr m n (x 4)).trans h2.symm
      · exact (decisionVec_three Qp Qr m n (x 4)).trans h3.symm
      · exact decisionVec_four Qp Qr m n (x 4)
    have htT : (Qp, Qr, m, n) ∈ T := hS_fin.mem_toFinset.mpr ⟨x 4, hxeq.symm ▸ hx⟩
    exact ⟨Qp, Qr, m, n, htT, ⟨⟨hs0, hs1⟩, hxeq.symm ▸ hx⟩, hxeq⟩
  have hTne : T.Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hS_ne
    obtain ⟨Qp, Qr, m, n, htT, _⟩ := hdecomp x₀ hx₀
    exact ⟨(Qp, Qr, m, n), htT⟩
  have hAllNe : ∀ t ∈ T, (slice t).Nonempty := by
    intro t ht
    obtain ⟨s, hs⟩ := hS_fin.mem_toFinset.mp ht
    have hs_feas := hS_sub hs
    rw [InventoryRates.mem_feasibleSet_iff, isIntegralDecision_decisionVec_iff] at hs_feas
    exact ⟨s, ⟨⟨hs_feas.1.2.2.2.2.1, hs_feas.1.2.2.2.2.2⟩, hs⟩⟩
  obtain ⟨tStar, htStar, htStarMin⟩ :=
    T.exists_min_image (fun t ↦ f (decisionVec t.1 t.2.1 t.2.2.1 t.2.2.2 (pickS t))) hTne
  have hneStar : (slice tStar).Nonempty := hAllNe tStar htStar
  have hsStar : pickS tStar ∈ slice tStar := by
    simpa only [pickS, dite_eq_left hneStar] using (hmin_slice tStar hneStar).choose_spec.1
  refine ⟨decisionVec tStar.1 tStar.2.1 tStar.2.2.1 tStar.2.2.2 (pickS tStar), hsStar.2,
    fun y hy ↦ ?_⟩
  obtain ⟨Qp, Qr, m, n, htT, hys, hyeq⟩ := hdecomp y hy
  have hneT : (slice (Qp, Qr, m, n)).Nonempty := ⟨y 4, hys⟩
  have hstep1 := htStarMin (Qp, Qr, m, n) htT
  have hstep2 :
      f (decisionVec Qp Qr m n (pickS (Qp, Qr, m, n))) ≤
        f (decisionVec Qp Qr m n (y 4)) := by
    have hmin_y :
        f (decisionVec Qp Qr m n (hmin_slice (Qp, Qr, m, n) hneT).choose) ≤
          f (decisionVec Qp Qr m n (y 4)) :=
      (hmin_slice (Qp, Qr, m, n) hneT).choose_spec.2 hys
    simpa only [pickS, dite_eq_left hneT] using hmin_y
  exact hyeq ▸ (hstep1.trans hstep2)

private lemma isClosed_feasibleSlice (par : InventoryRates) (t : ℕ × ℕ × ℕ × ℕ) :
    IsClosed
      {s ∈ Set.Icc (0 : ℝ) 1 | decisionVec t.1 t.2.1 t.2.2.1 t.2.2.2 s ∈ par.feasibleSet} := by
  by_cases hbase :
      1 ≤ t.1 ∧ 1 ≤ t.2.1 ∧ 1 ≤ t.2.2.1 ∧ 1 ≤ t.2.2.2 ∧
        par.PosRateDenoms (decisionVec t.1 t.2.1 t.2.2.1 t.2.2.2 0)
  · have heq :
        {s ∈ Set.Icc (0 : ℝ) 1 | decisionVec t.1 t.2.1 t.2.2.1 t.2.2.2 s ∈ par.feasibleSet} =
          Set.Icc (0 : ℝ) 1 ∩
            {s | par.remanStockLHS (setQuality (decisionVec t.1 t.2.1 t.2.2.1 t.2.2.2 0) s) ≤
              (t.2.2.2 : ℝ) * par.p * par.q * (t.1 : ℝ)} := by
      ext s
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Icc,
        InventoryRates.mem_feasibleSet_iff, isIntegralDecision_decisionVec_iff,
        setQuality_decisionVec, decisionVec_zero, decisionVec_three]
      constructor
      · rintro ⟨hs, _, _, hcon⟩
        exact ⟨hs, hcon⟩
      · rintro ⟨hs, hcon⟩
        have hden : par.PosRateDenoms (decisionVec t.1 t.2.1 t.2.2.1 t.2.2.2 s) := by
          rw [← setQuality_decisionVec t.1 t.2.1 t.2.2.1 t.2.2.2 0 s,
            InventoryRates.posRateDenoms_setQuality_iff]
          exact hbase.2.2.2.2
        exact ⟨hs, ⟨hbase.1, hbase.2.1, hbase.2.2.1, hbase.2.2.2.1, hs.1, hs.2⟩, hden, hcon⟩
    rw [heq]
    exact isClosed_Icc.inter
      (isClosed_le (par.continuous_remanStockLHS_setQuality _) continuous_const)
  · have hempty :
        {s ∈ Set.Icc (0 : ℝ) 1 |
          decisionVec t.1 t.2.1 t.2.2.1 t.2.2.2 s ∈ par.feasibleSet} = ∅ := by
      ext s
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro _ hmem
      rw [InventoryRates.mem_feasibleSet_iff, isIntegralDecision_decisionVec_iff] at hmem
      have hden0 : par.PosRateDenoms (decisionVec t.1 t.2.1 t.2.2.1 t.2.2.2 0) := by
        rw [← setQuality_decisionVec t.1 t.2.1 t.2.2.1 t.2.2.2 s 0,
          InventoryRates.posRateDenoms_setQuality_iff]
        exact hmem.2.1
      exact hbase ⟨hmem.1.1, hmem.1.2.1, hmem.1.2.2.1, hmem.1.2.2.2.1, hden0⟩
    rw [hempty]
    exact isClosed_empty

/-- Closedness of the `s ∈ [0, 1]` slice of `{x ∈ par.feasibleSet | g x ≤ M}` for any function `g`
continuous in `s`. -/
theorem isClosed_feasibleSlice_le (par : InventoryRates) (t : ℕ × ℕ × ℕ × ℕ)
    (g : (Fin 5 → ℝ) → ℝ) (hg : ∀ x : Fin 5 → ℝ, Continuous fun s ↦ g (setQuality x s))
    (M : ℝ) :
    IsClosed {s ∈ Set.Icc (0 : ℝ) 1 |
      decisionVec t.1 t.2.1 t.2.2.1 t.2.2.2 s ∈ par.feasibleSet ∧
        g (decisionVec t.1 t.2.1 t.2.2.1 t.2.2.2 s) ≤ M} := by
  have heq :
      {s ∈ Set.Icc (0 : ℝ) 1 |
          decisionVec t.1 t.2.1 t.2.2.1 t.2.2.2 s ∈ par.feasibleSet ∧
            g (decisionVec t.1 t.2.1 t.2.2.1 t.2.2.2 s) ≤ M} =
        {s ∈ Set.Icc (0 : ℝ) 1 | decisionVec t.1 t.2.1 t.2.2.1 t.2.2.2 s ∈ par.feasibleSet} ∩
          {s | g (setQuality (decisionVec t.1 t.2.1 t.2.2.1 t.2.2.2 0) s) ≤ M} := by
    ext s
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, setQuality_decisionVec]
    tauto
  rw [heq]
  exact (isClosed_feasibleSlice par t).inter (isClosed_le (hg _) continuous_const)

private lemma isClosed_feasibleSlice_le_le (par : InventoryRates) (t : ℕ × ℕ × ℕ × ℕ)
    (g₁ g₂ : (Fin 5 → ℝ) → ℝ)
    (hg₁ : ∀ x : Fin 5 → ℝ, Continuous fun s ↦ g₁ (setQuality x s))
    (hg₂ : ∀ x : Fin 5 → ℝ, Continuous fun s ↦ g₂ (setQuality x s))
    (M₁ M₂ : ℝ) :
    IsClosed {s ∈ Set.Icc (0 : ℝ) 1 |
      decisionVec t.1 t.2.1 t.2.2.1 t.2.2.2 s ∈ par.feasibleSet ∧
        g₁ (decisionVec t.1 t.2.1 t.2.2.1 t.2.2.2 s) ≤ M₁ ∧
        g₂ (decisionVec t.1 t.2.1 t.2.2.1 t.2.2.2 s) ≤ M₂} := by
  have heq :
      {s ∈ Set.Icc (0 : ℝ) 1 |
          decisionVec t.1 t.2.1 t.2.2.1 t.2.2.2 s ∈ par.feasibleSet ∧
            g₁ (decisionVec t.1 t.2.1 t.2.2.1 t.2.2.2 s) ≤ M₁ ∧
            g₂ (decisionVec t.1 t.2.1 t.2.2.1 t.2.2.2 s) ≤ M₂} =
        {s ∈ Set.Icc (0 : ℝ) 1 | decisionVec t.1 t.2.1 t.2.2.1 t.2.2.2 s ∈ par.feasibleSet} ∩
          ({s | g₁ (setQuality (decisionVec t.1 t.2.1 t.2.2.1 t.2.2.2 0) s) ≤ M₁} ∩
            {s | g₂ (setQuality (decisionVec t.1 t.2.1 t.2.2.1 t.2.2.2 0) s) ≤ M₂}) := by
    ext s
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, setQuality_decisionVec]
    tauto
  rw [heq]
  exact (isClosed_feasibleSlice par t).inter
    ((isClosed_le (hg₁ _) continuous_const).inter (isClosed_le (hg₂ _) continuous_const))

/-- Finiteness (`Set.Finite`) of the set of integer tuples `(Q_p, Q_r, m, n)` appearing in any
inventory-cost sublevel set `{x ∈ par.feasibleSet | par.inventoryCost x ≤ M}` when `r < 1`. -/
theorem finite_intTuples_inventorySublevel (par : InventoryRates)
    (hpar : par.PosAssumptions) (hr : par.r < 1) (M : ℝ) :
    {t : ℕ × ℕ × ℕ × ℕ | ∃ s : ℝ, decisionVec t.1 t.2.1 t.2.2.1 t.2.2.2 s ∈ par.feasibleSet ∧
      par.inventoryCost (decisionVec t.1 t.2.1 t.2.2.1 t.2.2.2 s) ≤ M}.Finite := by
  obtain ⟨S, hS⟩ := par.finite_intTuples_sublevel_feasibleSet hpar hr M
  refine S.finite_toSet.subset ?_
  rintro ⟨Qp, Qr, m, n⟩ ⟨s, hx, hcost⟩
  obtain ⟨Qp', Qr', m', n', htS, hxeq⟩ := hS _ hx hcost
  have h0 : (Qp : ℝ) = Qp' := by simpa only [decisionVec_zero] using congrFun hxeq 0
  have h1 : (Qr : ℝ) = Qr' := by simpa only [decisionVec_one] using congrFun hxeq 1
  have h2 : (m : ℝ) = m' := by simpa only [decisionVec_two] using congrFun hxeq 2
  have h3 : (n : ℝ) = n' := by simpa only [decisionVec_three] using congrFun hxeq 3
  obtain rfl := Nat.cast_injective h0
  obtain rfl := Nat.cast_injective h1
  obtain rfl := Nat.cast_injective h2
  obtain rfl := Nat.cast_injective h3
  exact htS

/-! ### Solvability of the Four Scalarized Subproblems -/

/-- Attainment of an optimal solution to `ghgFVCSet1 par env w xHat` whenever its feasible set is
nonempty and `r < 1`. -/
theorem exists_isMinOn_ghgFVCSet1 (par : InventoryRates) (env : EnvironmentalRates)
    (hpar : par.PosAssumptions) (hr : par.r < 1) {w : Fin 2 → ℝ} (hw : w ∈ fvcWeightSet)
    {xHat : Fin 5 → ℝ} (hne : (ghgFVCSet1 par env w xHat).Nonempty) :
    ∃ xStar ∈ ghgFVCSet1 par env w xHat,
      IsMinOn (fun x ↦ w 0 * par.inventoryCost x) (ghgFVCSet1 par env w xHat) xStar := by
  rw [mem_fvcWeightSet_iff] at hw
  obtain ⟨x₀, hx₀⟩ := hne
  let M : ℝ := par.inventoryCost x₀
  let S : Set (Fin 5 → ℝ) := {x ∈ ghgFVCSet1 par env w xHat | par.inventoryCost x ≤ M}
  have hS_sub : S ⊆ par.feasibleSet := fun _ hx ↦ (mem_ghgFVCSet1_iff.mp hx.1).1
  have hS_ne : S.Nonempty := ⟨x₀, hx₀, le_rfl⟩
  have hS_fin :
      {t : ℕ × ℕ × ℕ × ℕ | ∃ s : ℝ, decisionVec t.1 t.2.1 t.2.2.1 t.2.2.2 s ∈ S}.Finite := by
    refine (finite_intTuples_inventorySublevel par hpar hr M).subset ?_
    rintro t ⟨s, hs⟩
    exact ⟨s, (mem_ghgFVCSet1_iff.mp hs.1).1, hs.2⟩
  have hS_closed : ∀ t : ℕ × ℕ × ℕ × ℕ,
      IsClosed {s ∈ Set.Icc (0 : ℝ) 1 | decisionVec t.1 t.2.1 t.2.2.1 t.2.2.2 s ∈ S} := by
    intro t
    have hsub := isClosed_feasibleSlice_le_le par t (fun x ↦ w 1 * ghgCost par env x)
      par.inventoryCost (fun x ↦ continuous_const.mul (continuous_ghgCost_setQuality par env x))
      par.continuous_inventoryCost_setQuality (w 0 * par.inventoryCost xHat) M
    convert hsub using 3
    simp only [S, Set.mem_ofPred_eq, mem_ghgFVCSet1_iff, and_assoc]
  have hf_cont : ∀ x : Fin 5 → ℝ, Continuous fun s ↦ w 0 * par.inventoryCost (setQuality x s) :=
    fun x ↦ continuous_const.mul (par.continuous_inventoryCost_setQuality x)
  obtain ⟨xStar, hxStar, hmin⟩ := exists_isMinOn_of_finite_intTuples_closed_slices par
    hS_sub hS_ne hS_fin hS_closed (fun x ↦ w 0 * par.inventoryCost x) hf_cont
  refine ⟨xStar, hxStar.1, fun y hy ↦ ?_⟩
  by_cases hyM : par.inventoryCost y ≤ M
  · exact hmin ⟨hy, hyM⟩
  · have hlt : M < par.inventoryCost y := lt_of_not_ge hyM
    have hle0 : w 0 * par.inventoryCost xStar ≤ w 0 * M :=
      (mul_le_mul_iff_right₀ hw.1).mpr hxStar.2
    exact hle0.trans ((mul_le_mul_iff_right₀ hw.1).mpr hlt.le)

/-- Attainment of an optimal solution to `ghgFVCSet2 par env w xHat` whenever its feasible set is
nonempty and `r < 1`. -/
theorem exists_isMinOn_ghgFVCSet2 (par : InventoryRates) (env : EnvironmentalRates)
    (hpar : par.PosAssumptions) (hr : par.r < 1) {w : Fin 2 → ℝ} (hw : w ∈ fvcWeightSet)
    {xHat : Fin 5 → ℝ} (hne : (ghgFVCSet2 par env w xHat).Nonempty) :
    ∃ xStar ∈ ghgFVCSet2 par env w xHat,
      IsMinOn (fun x ↦ w 1 * ghgCost par env x) (ghgFVCSet2 par env w xHat) xStar := by
  rw [mem_fvcWeightSet_iff] at hw
  let M : ℝ := w 1 * ghgCost par env xHat / w 0
  have hS_sub : ghgFVCSet2 par env w xHat ⊆ par.feasibleSet := fun _ hx ↦
    (mem_ghgFVCSet2_iff.mp hx).1
  have hS_fin :
      {t : ℕ × ℕ × ℕ × ℕ |
        ∃ s : ℝ, decisionVec t.1 t.2.1 t.2.2.1 t.2.2.2 s ∈ ghgFVCSet2 par env w xHat}.Finite := by
    refine (finite_intTuples_inventorySublevel par hpar hr M).subset ?_
    rintro t ⟨s, hs⟩
    rw [mem_ghgFVCSet2_iff] at hs
    exact ⟨s, hs.1, (le_div_iff₀' hw.1).mpr hs.2⟩
  have hS_closed : ∀ t : ℕ × ℕ × ℕ × ℕ,
      IsClosed {s ∈ Set.Icc (0 : ℝ) 1 |
        decisionVec t.1 t.2.1 t.2.2.1 t.2.2.2 s ∈ ghgFVCSet2 par env w xHat} := by
    intro t
    simpa only [mem_ghgFVCSet2_iff] using
      isClosed_feasibleSlice_le par t (fun x ↦ w 0 * par.inventoryCost x)
        (fun x ↦ continuous_const.mul (par.continuous_inventoryCost_setQuality x))
        (w 1 * ghgCost par env xHat)
  have hf_cont : ∀ x : Fin 5 → ℝ, Continuous fun s ↦ w 1 * ghgCost par env (setQuality x s) :=
    fun x ↦ continuous_const.mul (continuous_ghgCost_setQuality par env x)
  exact exists_isMinOn_of_finite_intTuples_closed_slices par
    hS_sub hne hS_fin hS_closed (fun x ↦ w 1 * ghgCost par env x) hf_cont

/-- Attainment of an optimal solution to `energyFVCSet1 par env w xHat` whenever its feasible set is
nonempty, across the full range `0 < r ≤ 1`. -/
theorem exists_isMinOn_energyFVCSet1 (par : InventoryRates) (env : EnvironmentalRates)
    (hpar : par.PosAssumptions) (henv : env.PosEnergy) {w : Fin 2 → ℝ} (hw : w ∈ fvcWeightSet)
    {xHat : Fin 5 → ℝ} (hne : (energyFVCSet1 par env w xHat).Nonempty) :
    ∃ xStar ∈ energyFVCSet1 par env w xHat,
      IsMinOn (fun x ↦ w 0 * par.inventoryCost x) (energyFVCSet1 par env w xHat) xStar := by
  rw [mem_fvcWeightSet_iff] at hw
  let M : ℝ := w 0 * par.inventoryCost xHat / w 1
  have hS_sub : energyFVCSet1 par env w xHat ⊆ par.feasibleSet := fun _ hx ↦
    (mem_energyFVCSet1_iff.mp hx).1
  have hS_fin :
      {t : ℕ × ℕ × ℕ × ℕ |
        ∃ s : ℝ,
          decisionVec t.1 t.2.1 t.2.2.1 t.2.2.2 s ∈ energyFVCSet1 par env w xHat}.Finite := by
    refine (finite_intTuples_energySublevel_feasibleSet par env hpar henv M).subset ?_
    rintro t ⟨s, hs⟩
    rw [mem_energyFVCSet1_iff] at hs
    exact ⟨s, hs.1, (le_div_iff₀' hw.2.1).mpr hs.2⟩
  have hS_closed : ∀ t : ℕ × ℕ × ℕ × ℕ,
      IsClosed {s ∈ Set.Icc (0 : ℝ) 1 |
        decisionVec t.1 t.2.1 t.2.2.1 t.2.2.2 s ∈ energyFVCSet1 par env w xHat} := by
    intro t
    simpa only [mem_energyFVCSet1_iff] using
      isClosed_feasibleSlice_le par t (fun x ↦ w 1 * energyCost par env x)
        (fun x ↦ continuous_const.mul (continuous_energyCost_setQuality par env x))
        (w 0 * par.inventoryCost xHat)
  have hf_cont : ∀ x : Fin 5 → ℝ, Continuous fun s ↦ w 0 * par.inventoryCost (setQuality x s) :=
    fun x ↦ continuous_const.mul (par.continuous_inventoryCost_setQuality x)
  exact exists_isMinOn_of_finite_intTuples_closed_slices par
    hS_sub hne hS_fin hS_closed (fun x ↦ w 0 * par.inventoryCost x) hf_cont

/-- Attainment of an optimal solution to `energyFVCSet2 par env w xHat` whenever its feasible set is
nonempty, across the full range `0 < r ≤ 1`. -/
theorem exists_isMinOn_energyFVCSet2 (par : InventoryRates) (env : EnvironmentalRates)
    (hpar : par.PosAssumptions) (henv : env.PosEnergy) {w : Fin 2 → ℝ} (hw : w ∈ fvcWeightSet)
    {xHat : Fin 5 → ℝ} (hne : (energyFVCSet2 par env w xHat).Nonempty) :
    ∃ xStar ∈ energyFVCSet2 par env w xHat,
      IsMinOn (fun x ↦ w 1 * energyCost par env x) (energyFVCSet2 par env w xHat) xStar := by
  rw [mem_fvcWeightSet_iff] at hw
  obtain ⟨x₀, hx₀⟩ := hne
  let M : ℝ := energyCost par env x₀
  let S : Set (Fin 5 → ℝ) := {x ∈ energyFVCSet2 par env w xHat | energyCost par env x ≤ M}
  have hS_sub : S ⊆ par.feasibleSet := fun _ hx ↦ (mem_energyFVCSet2_iff.mp hx.1).1
  have hS_ne : S.Nonempty := ⟨x₀, hx₀, le_rfl⟩
  have hS_fin :
      {t : ℕ × ℕ × ℕ × ℕ | ∃ s : ℝ, decisionVec t.1 t.2.1 t.2.2.1 t.2.2.2 s ∈ S}.Finite := by
    refine (finite_intTuples_energySublevel_feasibleSet par env hpar henv M).subset ?_
    rintro t ⟨s, hs⟩
    exact ⟨s, (mem_energyFVCSet2_iff.mp hs.1).1, hs.2⟩
  have hS_closed : ∀ t : ℕ × ℕ × ℕ × ℕ,
      IsClosed {s ∈ Set.Icc (0 : ℝ) 1 | decisionVec t.1 t.2.1 t.2.2.1 t.2.2.2 s ∈ S} := by
    intro t
    have hsub := isClosed_feasibleSlice_le_le par t (fun x ↦ w 0 * par.inventoryCost x)
      (energyCost par env)
      (fun x ↦ continuous_const.mul (par.continuous_inventoryCost_setQuality x))
      (continuous_energyCost_setQuality par env) (w 1 * energyCost par env xHat) M
    convert hsub using 3
    simp only [S, Set.mem_ofPred_eq, mem_energyFVCSet2_iff, and_assoc]
  have hf_cont : ∀ x : Fin 5 → ℝ, Continuous fun s ↦ w 1 * energyCost par env (setQuality x s) :=
    fun x ↦ continuous_const.mul (continuous_energyCost_setQuality par env x)
  obtain ⟨xStar, hxStar, hmin⟩ := exists_isMinOn_of_finite_intTuples_closed_slices par
    hS_sub hS_ne hS_fin hS_closed (fun x ↦ w 1 * energyCost par env x) hf_cont
  refine ⟨xStar, hxStar.1, fun y hy ↦ ?_⟩
  by_cases hyM : energyCost par env y ≤ M
  · exact hmin ⟨hy, hyM⟩
  · have hlt : M < energyCost par env y := lt_of_not_ge hyM
    have hle0 : w 1 * energyCost par env xStar ≤ w 1 * M :=
      (mul_le_mul_iff_right₀ hw.2.1).mpr hxStar.2
    exact hle0.trans ((mul_le_mul_iff_right₀ hw.2.1).mpr hlt.le)

end Papers.arxiv_2509_19639
