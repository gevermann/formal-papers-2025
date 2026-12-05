module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Michael Ruderman, Denis Efimov, "Modified global finite-time quasi-continuous second-order
robust feedback control", arXiv:2512.05727 (v1), https://arxiv.org/abs/2512.05727. Original
paper copyright (c) 2025 Michael Ruderman and Denis Efimov, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Analysis.ODE.FilippovSignum

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Modified Quasi-Continuous Second-Order Control System and Planar Regions

Formalization of the planar second-order control system, modified quasi-continuous feedback law,
Filippov differential inclusion, disturbance class, and state-space regions from Ruderman and
Efimov (`arXiv:2512.05727v1`, Sections 2–3).

1. **State-space regions**: the undamped closed region `quadrantU` (`x₁ * x₂ ≥ 0`), the open
   convergence region `quadrantC` (`x₁ * x₂ < 0`), the parabolic sub-region `regionCa γ`
   (`x ∈ quadrantC ∧ x₂² < 2γ|x₁|`), and the switching axes `switchingAxes` (`x₁ = 0 ∨ x₂ = 0`),
   with partition, topological, symmetry, and coordinate lemmas.
2. **Feedback control laws and Filippov inclusion**: the modified nonlinear damping term
   `dampingTerm`, the feedback control law `controlLaw γ`, the comparison control law
   `previousControlLaw`, the non-autonomous Filippov set-valued right-hand sides
   `modifiedQCInclusion` and `previousQCInclusion`, the bounded measurable disturbance predicate
   `IsBoundedMeasurableDisturbance`, and global Filippov solutions `IsModifiedQCSol` with negation,
   time-shift, concatenation, regularity, and ODE-bridge properties.
3. **Comparison, domain, and reaching-time optimality properties**: coincidence on `quadrantC` and
   divergence in the interior of `quadrantU` versus the previous law, well-definedness across the
   entire `x₂`-axis, uniform control amplitude bound `|u| ≤ γ` on `quadrantU`, and reaching-time
   lower bound `|x₂(0)| ≤ γ T`.

## Main declarations

- `Papers.«arxiv-2512.05727».quadrantU`, `Papers.«arxiv-2512.05727».quadrantC`,
  `Papers.«arxiv-2512.05727».regionCa`, `Papers.«arxiv-2512.05727».switchingAxes`: state-space
  partition and switching set, with `_def`, `_iff`, symmetry, and topological lemmas.
- `Papers.«arxiv-2512.05727».dampingTerm`, `Papers.«arxiv-2512.05727».controlLaw`,
  `Papers.«arxiv-2512.05727».previousControlLaw`: nonlinear damping, modified feedback law, and
  comparison feedback law, including continuity across `x₂ = 0` for `x₁ ≠ 0`.
- `Papers.«arxiv-2512.05727».modifiedQCInclusion`, `Papers.«arxiv-2512.05727».previousQCInclusion`:
  Filippov differential inclusion right-hand sides and singleton/convex-compactness properties.
- `Papers.«arxiv-2512.05727».IsBoundedMeasurableDisturbance`,
  `Papers.«arxiv-2512.05727».isBoundedMeasurableDisturbance_zero`,
  `Papers.«arxiv-2512.05727».IsBoundedMeasurableDisturbance.neg`,
  `Papers.«arxiv-2512.05727».IsBoundedMeasurableDisturbance.shift`,
  `Papers.«arxiv-2512.05727».IsBoundedMeasurableDisturbance.intervalIntegrable`,
  `Papers.«arxiv-2512.05727».isBoundedMeasurableDisturbance_sin`: $L^\infty([0,\infty))$ measurable
  disturbance predicate and sinusoidal example.
- `Papers.«arxiv-2512.05727».IsModifiedQCSol`,
  `Papers.«arxiv-2512.05727».IsModifiedQCSol.neg`,
  `Papers.«arxiv-2512.05727».IsModifiedQCSol.shift`,
  `Papers.«arxiv-2512.05727».IsModifiedQCSol.concat`,
  `Papers.«arxiv-2512.05727».IsModifiedQCSol.isAbsolutelyContinuousOn`,
  `Papers.«arxiv-2512.05727».IsModifiedQCSol.ae_hasDerivAt_mem`,
  `Papers.«arxiv-2512.05727».isModifiedQCSol_of_hasDerivAt`: global Filippov solution predicate
  and structural/ODE-bridge theorems.
- `Papers.«arxiv-2512.05727».controlLaw_eq_previous_on_C`,
  `Papers.«arxiv-2512.05727».controlLaw_ne_previous_on_U`,
  `Papers.«arxiv-2512.05727».modifiedQCInclusion_eq_previous_on_C`,
  `Papers.«arxiv-2512.05727».isModifiedQCSol_iff_previous_of_mem_C`,
  `Papers.«arxiv-2512.05727».controlLaw_defined_on_x2_axis`,
  `Papers.«arxiv-2512.05727».abs_controlLaw_le_on_U`,
  `Papers.«arxiv-2512.05727».reaching_time_lower_bound_in_U`: trajectory comparison, full-plane
  well-definedness, control bound, and reaching-time optimality on `quadrantU`.

## Source correspondence

- `IFACWC26_paperA_v1.tex` (`arXiv:2512.05727v1`):
  - `\label{sec:2}`, `\label{eq:2:1}`, `\label{eq:2:2}`, `\label{eq:2:3}`:
    `dampingTerm`, `controlLaw`, `previousControlLaw`, `modifiedQCInclusion`,
    `previousQCInclusion`, `IsBoundedMeasurableDisturbance`, `IsModifiedQCSol`.
  - `\label{rem:1}`: `controlLaw_eq_previous_on_C`, `controlLaw_ne_previous_on_U`,
    `modifiedQCInclusion_eq_previous_on_C`, `isModifiedQCSol_iff_previous_of_mem_C`.
  - `\label{rem:2}`: `controlLaw_defined_on_x2_axis`.
  - `\label{rem:3}`: `abs_controlLaw_le_on_U`, `reaching_time_lower_bound_in_U`,
    `div_le_reaching_time_in_U`, `reaching_time_lower_bound_of_sol_in_U`.
  - `\label{sec:3}`, `\label{eq:3:1}`, `\label{eq:3:2}`, `\label{eq:3:2:1}`, line 165, and
    `\label{sec:4}` ($\mathcal{X}$), `\label{sec:4:sub:3}`:
    `quadrantU`, `quadrantC`, `regionCa`, `switchingAxes`,
    `continuousAt_dampingTerm_of_snd_zero`, `continuousAt_controlLaw_of_fst_ne_zero`,
    `isBoundedMeasurableDisturbance_sin`.
-/

@[expose] public section

open Filter MeasureTheory Metric Set Topology

namespace Papers.arxiv_2512_05727

/-! ## 1. Planar State-Space Regions -/

section StateSpaceRegions

/-- Undamped closed subset $U = \{x \in \mathbb{R}^2 : x_1 x_2 \ge 0\}$ (quadrants I and III
together with the coordinate axes). -/
def quadrantU : Set (ℝ × ℝ) := {x | 0 ≤ x.1 * x.2}

/-- Definitional unfolding of `Papers.«arxiv-2512.05727».quadrantU`. -/
theorem quadrantU_def : quadrantU = {x : ℝ × ℝ | 0 ≤ x.1 * x.2} := rfl

/-- Membership characterization of `Papers.«arxiv-2512.05727».quadrantU`. -/
@[simp, grind =]
theorem mem_quadrantU_iff {x : ℝ × ℝ} : x ∈ quadrantU ↔ 0 ≤ x.1 * x.2 := Iff.rfl

/-- Open convergence subset $C = \{x \in \mathbb{R}^2 : x_1 x_2 < 0\}$ (open quadrants II and IV).
-/
def quadrantC : Set (ℝ × ℝ) := {x | x.1 * x.2 < 0}

/-- Definitional unfolding of `Papers.«arxiv-2512.05727».quadrantC`. -/
theorem quadrantC_def : quadrantC = {x : ℝ × ℝ | x.1 * x.2 < 0} := rfl

/-- Membership characterization of `Papers.«arxiv-2512.05727».quadrantC`. -/
@[simp, grind =]
theorem mem_quadrantC_iff {x : ℝ × ℝ} : x ∈ quadrantC ↔ x.1 * x.2 < 0 := Iff.rfl

/-- Analytic-solution subset $C_a = \{x \in C : x_2^2 < 2 \gamma |x_1|\}$ for gain `γ`. -/
def regionCa (γ : ℝ) : Set (ℝ × ℝ) := {x | x ∈ quadrantC ∧ x.2 ^ 2 < 2 * γ * |x.1|}

/-- Definitional unfolding of `Papers.«arxiv-2512.05727».regionCa`. -/
theorem regionCa_def (γ : ℝ) :
    regionCa γ = {x : ℝ × ℝ | x ∈ quadrantC ∧ x.2 ^ 2 < 2 * γ * |x.1|} := rfl

/-- Membership characterization of `Papers.«arxiv-2512.05727».regionCa`. -/
@[simp, grind =]
theorem mem_regionCa_iff {γ : ℝ} {x : ℝ × ℝ} :
    x ∈ regionCa γ ↔ x ∈ quadrantC ∧ x.2 ^ 2 < 2 * γ * |x.1| := Iff.rfl

/-- `regionCa γ` is a subset of `quadrantC`. -/
theorem regionCa_subset_quadrantC (γ : ℝ) : regionCa γ ⊆ quadrantC := fun _ hx ↦ hx.1

/-- Coordinate switching axes $\mathcal{X} = \{x \in \mathbb{R}^2 : x_1 = 0 \vee x_2 = 0\}$. -/
def switchingAxes : Set (ℝ × ℝ) := {x | x.1 = 0 ∨ x.2 = 0}

/-- Definitional unfolding of `Papers.«arxiv-2512.05727».switchingAxes`. -/
theorem switchingAxes_def : switchingAxes = {x : ℝ × ℝ | x.1 = 0 ∨ x.2 = 0} := rfl

/-- Membership characterization of `Papers.«arxiv-2512.05727».switchingAxes`. -/
@[simp, grind =]
theorem mem_switchingAxes_iff {x : ℝ × ℝ} : x ∈ switchingAxes ↔ x.1 = 0 ∨ x.2 = 0 := Iff.rfl

/-- `quadrantU` and `quadrantC` cover the whole plane $\mathbb{R}^2$. -/
@[simp]
theorem quadrantU_union_quadrantC : quadrantU ∪ quadrantC = Set.univ := by
  ext x
  simp only [mem_union, mem_quadrantU_iff, mem_quadrantC_iff, mem_univ, iff_true]
  exact le_or_gt 0 (x.1 * x.2)

/-- `quadrantU` and `quadrantC` are disjoint. -/
theorem disjoint_quadrantU_quadrantC : Disjoint quadrantU quadrantC :=
  Set.disjoint_left.mpr fun _ hxU hxC ↦
    not_le_of_gt (mem_quadrantC_iff.mp hxC) (mem_quadrantU_iff.mp hxU)

/-- The complement of `quadrantU` is `quadrantC`. -/
@[simp]
theorem compl_quadrantU : quadrantUᶜ = quadrantC := by
  ext x; simp [not_le]

/-- The complement of `quadrantC` is `quadrantU`. -/
@[simp]
theorem compl_quadrantC : quadrantCᶜ = quadrantU := by
  ext x; simp [not_lt]

/-- `quadrantC` is the union of open quadrants IV (`x.1 > 0 ∧ x.2 < 0`) and II
(`x.1 < 0 ∧ x.2 > 0`). -/
theorem mem_quadrantC_iff_quadrants {x : ℝ × ℝ} :
    x ∈ quadrantC ↔ (0 < x.1 ∧ x.2 < 0) ∨ (x.1 < 0 ∧ 0 < x.2) := by
  rw [mem_quadrantC_iff, mul_neg_iff]

/-- `quadrantU` is the union of closed quadrants I (`x.1 ≥ 0 ∧ x.2 ≥ 0`) and III
(`x.1 ≤ 0 ∧ x.2 ≤ 0`). -/
theorem mem_quadrantU_iff_quadrants {x : ℝ × ℝ} :
    x ∈ quadrantU ↔ (0 ≤ x.1 ∧ 0 ≤ x.2) ∨ (x.1 ≤ 0 ∧ x.2 ≤ 0) := by
  rw [mem_quadrantU_iff, mul_nonneg_iff]

/-- Origin reflection invariance of `quadrantU`. -/
theorem neg_mem_quadrantU_iff {x : ℝ × ℝ} : -x ∈ quadrantU ↔ x ∈ quadrantU := by
  simp [Prod.fst_neg, Prod.snd_neg]

/-- Origin reflection invariance of `quadrantC`. -/
theorem neg_mem_quadrantC_iff {x : ℝ × ℝ} : -x ∈ quadrantC ↔ x ∈ quadrantC := by
  simp [Prod.fst_neg, Prod.snd_neg]

/-- Origin reflection invariance of `regionCa γ`. -/
theorem neg_mem_regionCa_iff {γ : ℝ} {x : ℝ × ℝ} : -x ∈ regionCa γ ↔ x ∈ regionCa γ := by
  simp [Prod.fst_neg, Prod.snd_neg]

/-- Origin reflection invariance of `switchingAxes`. -/
theorem neg_mem_switchingAxes_iff {x : ℝ × ℝ} : -x ∈ switchingAxes ↔ x ∈ switchingAxes := by
  simp [Prod.fst_neg, Prod.snd_neg]

/-- `quadrantC` is open in `ℝ × ℝ`. -/
theorem isOpen_quadrantC : IsOpen quadrantC := by
  rw [quadrantC_def]
  exact isOpen_lt (continuous_fst.mul continuous_snd) continuous_const

/-- `quadrantU` is closed in `ℝ × ℝ`. -/
theorem isClosed_quadrantU : IsClosed quadrantU := by
  rw [quadrantU_def]
  exact isClosed_le continuous_const (continuous_fst.mul continuous_snd)

/-- `switchingAxes` is closed in `ℝ × ℝ`. -/
theorem isClosed_switchingAxes : IsClosed switchingAxes := by
  rw [switchingAxes_def]
  exact (isClosed_eq continuous_fst continuous_const).union
    (isClosed_eq continuous_snd continuous_const)

/-- The origin belongs to `quadrantU`. -/
theorem zero_mem_quadrantU : (0 : ℝ × ℝ) ∈ quadrantU := by simp

/-- The origin does not belong to `quadrantC`. -/
theorem zero_not_mem_quadrantC : (0 : ℝ × ℝ) ∉ quadrantC := by simp

/-- The origin belongs to `switchingAxes`. -/
theorem zero_mem_switchingAxes : (0 : ℝ × ℝ) ∈ switchingAxes := by simp

/-- Equivalence characterizing the complement of `switchingAxes`. -/
theorem not_mem_switchingAxes_iff {x : ℝ × ℝ} : x ∉ switchingAxes ↔ x.1 ≠ 0 ∧ x.2 ≠ 0 := by
  rw [mem_switchingAxes_iff, not_or]

/-- `switchingAxes` is the zero locus of `x.1 * x.2`. -/
theorem mem_switchingAxes_iff_mul_eq_zero {x : ℝ × ℝ} : x ∈ switchingAxes ↔ x.1 * x.2 = 0 := by
  rw [mem_switchingAxes_iff, mul_eq_zero]

/-- Any point in `quadrantC` has nonzero first coordinate. -/
theorem fst_ne_zero_of_mem_quadrantC {x : ℝ × ℝ} (hx : x ∈ quadrantC) : x.1 ≠ 0 := by
  intro h0
  rw [mem_quadrantC_iff, h0, zero_mul] at hx
  exact lt_irrefl 0 hx

/-- Any point in `quadrantC` has nonzero second coordinate. -/
theorem snd_ne_zero_of_mem_quadrantC {x : ℝ × ℝ} (hx : x ∈ quadrantC) : x.2 ≠ 0 := by
  intro h0
  rw [mem_quadrantC_iff, h0, mul_zero] at hx
  exact lt_irrefl 0 hx

end StateSpaceRegions

/-! ## 2. Feedback Control Laws and Filippov Differential Inclusion -/

section ControlLaws

/-- Modified nonlinear damping term $\delta(x)$, equal to $|x_2| |x_1|^{-1} x_2$ when
$x_1 x_2 < 0$ and `0` otherwise. -/
noncomputable def dampingTerm (x : ℝ × ℝ) : ℝ :=
  if x.1 * x.2 < 0 then |x.2| * |x.1|⁻¹ * x.2 else 0

/-- Definitional unfolding of `Papers.«arxiv-2512.05727».dampingTerm`. -/
theorem dampingTerm_def (x : ℝ × ℝ) :
    dampingTerm x = if x.1 * x.2 < 0 then |x.2| * |x.1|⁻¹ * x.2 else 0 := rfl

/-- On `quadrantC`, `dampingTerm x` equals `|x.2| * |x.1|⁻¹ * x.2`. -/
theorem dampingTerm_eq_of_mem_quadrantC {x : ℝ × ℝ} (hx : x ∈ quadrantC) :
    dampingTerm x = |x.2| * |x.1|⁻¹ * x.2 :=
  ite_eq_left (mem_quadrantC_iff.mp hx)

/-- Algebraic simplification of `dampingTerm x` everywhere on `quadrantC`. -/
theorem dampingTerm_eq_neg_sq_div_of_mem_quadrantC {x : ℝ × ℝ} (hx : x ∈ quadrantC) :
    dampingTerm x = -(x.2 ^ 2 / x.1) := by
  rw [dampingTerm_eq_of_mem_quadrantC hx]
  rcases mem_quadrantC_iff_quadrants.mp hx with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩
  · rw [abs_of_neg hx2, abs_of_pos hx1]
    ring
  · rw [abs_of_pos hx2, abs_of_neg hx1, inv_neg]
    ring

/-- Explicit formula for `dampingTerm` in quadrant IV (`0 < x.1`, `x.2 < 0`). -/
theorem dampingTerm_eq_iv {x : ℝ × ℝ} (hx1 : 0 < x.1) (hx2 : x.2 < 0) :
    dampingTerm x = -(x.2 ^ 2 / x.1) :=
  dampingTerm_eq_neg_sq_div_of_mem_quadrantC (mem_quadrantC_iff_quadrants.mpr (Or.inl ⟨hx1, hx2⟩))

/-- Explicit formula for `dampingTerm` in quadrant II (`x.1 < 0`, `0 < x.2`). -/
theorem dampingTerm_eq_ii {x : ℝ × ℝ} (hx1 : x.1 < 0) (hx2 : 0 < x.2) :
    dampingTerm x = -(x.2 ^ 2 / x.1) :=
  dampingTerm_eq_neg_sq_div_of_mem_quadrantC (mem_quadrantC_iff_quadrants.mpr (Or.inr ⟨hx1, hx2⟩))

/-- On `quadrantU`, `dampingTerm x` vanishes identically. -/
theorem dampingTerm_eq_zero_of_mem_quadrantU {x : ℝ × ℝ} (hx : x ∈ quadrantU) :
    dampingTerm x = 0 :=
  ite_eq_right (not_lt.mpr (mem_quadrantU_iff.mp hx))

/-- `dampingTerm` vanishes at the origin. -/
@[simp]
theorem dampingTerm_zero : dampingTerm 0 = 0 := by
  simp [dampingTerm_def]

/-- `dampingTerm` vanishes everywhere along the `x₂`-axis. -/
@[simp]
theorem dampingTerm_zero_fst (x₂ : ℝ) : dampingTerm (0, x₂) = 0 := by
  simp [dampingTerm_def]

/-- `dampingTerm` vanishes everywhere along the `x₁`-axis. -/
@[simp]
theorem dampingTerm_zero_snd (x₁ : ℝ) : dampingTerm (x₁, 0) = 0 := by
  simp [dampingTerm_def]

/-- Odd symmetry of `dampingTerm`: `dampingTerm (-x) = -dampingTerm x`. -/
@[simp, grind =]
theorem dampingTerm_neg (x : ℝ × ℝ) : dampingTerm (-x) = -dampingTerm x := by
  by_cases hx : x.1 * x.2 < 0
  · have hneg : (-x).1 * (-x).2 < 0 := by simpa [Prod.fst_neg, Prod.snd_neg] using hx
    rw [dampingTerm_def, dampingTerm_def, ite_eq_left hneg, ite_eq_left hx]
    simp [Prod.fst_neg, Prod.snd_neg]
  · have hneg : ¬ (-x).1 * (-x).2 < 0 := by simpa [Prod.fst_neg, Prod.snd_neg] using hx
    rw [dampingTerm_def, dampingTerm_def, ite_eq_right hneg, ite_eq_right hx, neg_zero]

/-- `dampingTerm` is continuous on `quadrantC`. -/
theorem continuousOn_dampingTerm_quadrantC : ContinuousOn dampingTerm quadrantC := by
  have hcont : ContinuousOn (fun x : ℝ × ℝ ↦ |x.2| * |x.1|⁻¹ * x.2) quadrantC := by
    intro x hx
    have hx1 : |x.1| ≠ 0 := abs_ne_zero.mpr (fst_ne_zero_of_mem_quadrantC hx)
    refine (((continuous_abs.comp continuous_snd).continuousAt.mul
      ((continuous_abs.comp continuous_fst).continuousAt.inv₀ hx1)).mul
      continuous_snd.continuousAt).continuousWithinAt
  exact hcont.congr fun _ hx ↦ dampingTerm_eq_of_mem_quadrantC hx

/-- `dampingTerm` is continuous at every point of `quadrantC`. -/
theorem continuousAt_dampingTerm_of_mem_quadrantC {x : ℝ × ℝ} (hx : x ∈ quadrantC) :
    ContinuousAt dampingTerm x :=
  continuousOn_dampingTerm_quadrantC.continuousAt (isOpen_quadrantC.mem_nhds hx)

/-- `dampingTerm` is continuous at every point `(x₁, 0)` on the `x₁`-axis with `x₁ ≠ 0`. -/
theorem continuousAt_dampingTerm_of_snd_zero {x₁ : ℝ} (hx₁ : x₁ ≠ 0) :
    ContinuousAt dampingTerm (x₁, 0) := by
  rw [ContinuousAt, dampingTerm_zero_snd]
  have hpos : 0 < |x₁| := abs_pos.mpr hx₁
  have hbound : ∀ᶠ y : ℝ × ℝ in 𝓝 (x₁, 0),
      ‖dampingTerm y‖ ≤ (2 / |x₁|) * y.2 ^ 2 := by
    have hnhds : {y : ℝ × ℝ | |x₁| / 2 < |y.1|} ∈ 𝓝 (x₁, (0 : ℝ)) :=
      (isOpen_lt continuous_const (continuous_abs.comp continuous_fst)).mem_nhds (by
        change |x₁| / 2 < |x₁|; linarith)
    filter_upwards [hnhds] with y hy
    change |x₁| / 2 < |y.1| at hy
    rw [Real.norm_eq_abs]
    by_cases hyC : y.1 * y.2 < 0
    · have hy1 : 0 < |y.1| := lt_trans (half_pos hpos) hy
      rw [dampingTerm_def, ite_eq_left hyC, abs_mul, abs_mul, abs_inv, abs_abs, abs_abs,
        mul_assoc, mul_comm |y.1|⁻¹ |y.2|, ← mul_assoc, ← sq, mul_comm (|y.2| ^ 2) |y.1|⁻¹,
        ← div_eq_inv_mul, sq_abs]
      have hinv : |y.1|⁻¹ ≤ 2 / |x₁| := by
        rw [inv_eq_one_div, div_le_div_iff₀ hy1 hpos]
        linarith
      calc y.2 ^ 2 / |y.1| = |y.1|⁻¹ * y.2 ^ 2 := by rw [div_eq_inv_mul]
        _ ≤ (2 / |x₁|) * y.2 ^ 2 := mul_le_mul_of_nonneg_right hinv (sq_nonneg y.2)
    · rw [dampingTerm_def, ite_eq_right hyC, abs_zero]
      exact mul_nonneg (div_nonneg zero_le_two hpos.le) (sq_nonneg y.2)
  have hlim : Tendsto (fun y : ℝ × ℝ ↦ (2 / |x₁|) * y.2 ^ 2) (𝓝 (x₁, 0)) (𝓝 0) := by
    have h0 : Tendsto (fun y : ℝ × ℝ ↦ (2 / |x₁|) * y.2 ^ 2) (𝓝 (x₁, 0))
        (𝓝 ((2 / |x₁|) * (0 : ℝ) ^ 2)) :=
      (continuous_const.mul (continuous_snd.pow 2)).continuousAt.tendsto
    simpa only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] using h0
  exact tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hbound hlim)

/-- `dampingTerm` is continuous at every point `(x₁, x₂)` with `x₁ ≠ 0`. -/
theorem continuousAt_dampingTerm_of_fst_ne_zero {x : ℝ × ℝ} (hx₁ : x.1 ≠ 0) :
    ContinuousAt dampingTerm x := by
  rcases lt_trichotomy (x.1 * x.2) 0 with hlt | heq | hgt
  · exact continuousAt_dampingTerm_of_mem_quadrantC hlt
  · obtain hx10 | hx20 := mul_eq_zero.mp heq
    · exact absurd hx10 hx₁
    · rcases x with ⟨x₁, x₂⟩
      dsimp only at hx₁ hx20
      subst hx20
      exact continuousAt_dampingTerm_of_snd_zero hx₁
  · have hopen : IsOpen {y : ℝ × ℝ | 0 < y.1 * y.2} :=
      isOpen_lt continuous_const (continuous_fst.mul continuous_snd)
    have hmem : {y : ℝ × ℝ | 0 < y.1 * y.2} ∈ 𝓝 x := hopen.mem_nhds hgt
    have hev : dampingTerm =ᶠ[𝓝 x] fun _ ↦ 0 :=
      Filter.mem_of_superset hmem fun y hy ↦
        dampingTerm_eq_zero_of_mem_quadrantU (mem_quadrantU_iff.mpr (le_of_lt hy))
    exact (continuousAt_const : ContinuousAt (fun _ : ℝ × ℝ ↦ (0 : ℝ)) x).congr hev.symm

/-- Modified quasi-continuous second-order robust feedback control law
$u(x) = -\gamma\,\mathrm{sign}(x_1) - \delta(x)$. -/
noncomputable def controlLaw (γ : ℝ) (x : ℝ × ℝ) : ℝ :=
  -γ * ODE.scalarSgn x.1 - dampingTerm x

/-- Definitional unfolding of `Papers.«arxiv-2512.05727».controlLaw`. -/
theorem controlLaw_def (γ : ℝ) (x : ℝ × ℝ) :
    controlLaw γ x = -γ * ODE.scalarSgn x.1 - dampingTerm x := rfl

/-- Odd symmetry of `controlLaw`: `controlLaw γ (-x) = -controlLaw γ x`. -/
@[simp, grind =]
theorem controlLaw_neg (γ : ℝ) (x : ℝ × ℝ) : controlLaw γ (-x) = -controlLaw γ x := by
  rw [controlLaw_def, controlLaw_def, Prod.fst_neg, ODE.scalarSgn_neg, dampingTerm_neg]
  ring

/-- `controlLaw γ` vanishes at the origin. -/
@[simp]
theorem controlLaw_zero (γ : ℝ) : controlLaw γ 0 = 0 := by
  simp [controlLaw_def]

/-- `controlLaw γ` vanishes everywhere along the `x₂`-axis. -/
@[simp]
theorem controlLaw_zero_fst (γ x₂ : ℝ) : controlLaw γ (0, x₂) = 0 := by
  simp [controlLaw_def]

/-- Explicit formula for `controlLaw γ` in quadrant IV (`0 < x.1`, `x.2 < 0`). -/
theorem controlLaw_eq_iv {γ : ℝ} {x : ℝ × ℝ} (hx1 : 0 < x.1) (hx2 : x.2 < 0) :
    controlLaw γ x = -γ + x.2 ^ 2 / x.1 := by
  rw [controlLaw_def, ODE.scalarSgn_of_pos hx1, dampingTerm_eq_iv hx1 hx2]
  ring

/-- Explicit formula for `controlLaw γ` in quadrant II (`x.1 < 0`, `0 < x.2`). -/
theorem controlLaw_eq_ii {γ : ℝ} {x : ℝ × ℝ} (hx1 : x.1 < 0) (hx2 : 0 < x.2) :
    controlLaw γ x = γ + x.2 ^ 2 / x.1 := by
  rw [controlLaw_def, ODE.scalarSgn_of_neg hx1, dampingTerm_eq_ii hx1 hx2]
  ring

/-- On `quadrantU`, `controlLaw γ` reduces to `-γ * ODE.scalarSgn x.1`. -/
theorem controlLaw_eq_of_mem_quadrantU {γ : ℝ} {x : ℝ × ℝ} (hx : x ∈ quadrantU) :
    controlLaw γ x = -γ * ODE.scalarSgn x.1 := by
  rw [controlLaw_def, dampingTerm_eq_zero_of_mem_quadrantU hx, sub_zero]

/-- `controlLaw γ` is continuous at every point `(x₁, x₂)` with `x₁ ≠ 0`, and in particular
across the switching axis `x₂ = 0` outside the origin. -/
theorem continuousAt_controlLaw_of_fst_ne_zero (γ : ℝ) {x : ℝ × ℝ} (hx₁ : x.1 ≠ 0) :
    ContinuousAt (controlLaw γ) x := by
  have hsgn : ContinuousAt (fun y : ℝ × ℝ ↦ -γ * ODE.scalarSgn y.1) x := by
    rcases lt_or_gt_of_ne hx₁ with hlt | hgt
    · have hmem : {y : ℝ × ℝ | y.1 < 0} ∈ 𝓝 x :=
        (isOpen_lt continuous_fst continuous_const).mem_nhds hlt
      have hev : (fun y : ℝ × ℝ ↦ -γ * ODE.scalarSgn y.1) =ᶠ[𝓝 x] fun _ ↦ γ :=
        Filter.mem_of_superset hmem fun y (hy : y.1 < 0) ↦ by
          change -γ * ODE.scalarSgn y.1 = γ
          rw [ODE.scalarSgn_of_neg hy]
          ring
      exact (continuousAt_const : ContinuousAt (fun _ : ℝ × ℝ ↦ γ) x).congr hev.symm
    · have hmem : {y : ℝ × ℝ | 0 < y.1} ∈ 𝓝 x :=
        (isOpen_lt continuous_const continuous_fst).mem_nhds hgt
      have hev : (fun y : ℝ × ℝ ↦ -γ * ODE.scalarSgn y.1) =ᶠ[𝓝 x] fun _ ↦ -γ :=
        Filter.mem_of_superset hmem fun y (hy : 0 < y.1) ↦ by
          change -γ * ODE.scalarSgn y.1 = -γ
          rw [ODE.scalarSgn_of_pos hy]
          ring
      exact (continuousAt_const : ContinuousAt (fun _ : ℝ × ℝ ↦ -γ) x).congr hev.symm
  have hsum : ContinuousAt (fun y : ℝ × ℝ ↦ -γ * ODE.scalarSgn y.1 - dampingTerm y) x :=
    hsgn.sub (continuousAt_dampingTerm_of_fst_ne_zero hx₁)
  have hfun : controlLaw γ = fun y : ℝ × ℝ ↦ -γ * ODE.scalarSgn y.1 - dampingTerm y :=
    funext fun y ↦ controlLaw_def γ y
  rw [hfun]
  exact hsum

/-- Previous quasi-continuous robust control law with active damping throughout `x₁ ≠ 0`. -/
noncomputable def previousControlLaw (γ : ℝ) (x : ℝ × ℝ) : ℝ :=
  -γ * ODE.scalarSgn x.1 - if x.1 = 0 then 0 else |x.2| * |x.1|⁻¹ * x.2

/-- Definitional unfolding of `Papers.«arxiv-2512.05727».previousControlLaw`. -/
theorem previousControlLaw_def (γ : ℝ) (x : ℝ × ℝ) :
    previousControlLaw γ x =
      -γ * ODE.scalarSgn x.1 - if x.1 = 0 then 0 else |x.2| * |x.1|⁻¹ * x.2 := rfl

/-- Odd symmetry of `previousControlLaw`. -/
@[simp, grind =]
theorem previousControlLaw_neg (γ : ℝ) (x : ℝ × ℝ) :
    previousControlLaw γ (-x) = -previousControlLaw γ x := by
  rw [previousControlLaw_def, previousControlLaw_def, Prod.fst_neg, Prod.snd_neg,
    ODE.scalarSgn_neg]
  by_cases hx1 : x.1 = 0
  · simp [hx1]
  · have hneg1 : -x.1 ≠ 0 := neg_ne_zero.mpr hx1
    rw [ite_eq_right hneg1, ite_eq_right hx1, abs_neg, abs_neg]
    ring

/-- `previousControlLaw γ` vanishes at the origin. -/
@[simp]
theorem previousControlLaw_zero (γ : ℝ) : previousControlLaw γ 0 = 0 := by
  simp [previousControlLaw_def]

/-- Filippov set-valued right-hand side for the closed-loop modified quasi-continuous system. -/
noncomputable def modifiedQCInclusion (γ : ℝ) (d : ℝ → ℝ) (t : ℝ) (x : ℝ × ℝ) :
    Set (ℝ × ℝ) :=
  {(x.2, -γ * s - dampingTerm x + d t) | s ∈ ODE.setValuedSgn x.1}

/-- Definitional unfolding of `Papers.«arxiv-2512.05727».modifiedQCInclusion`. -/
theorem modifiedQCInclusion_def (γ : ℝ) (d : ℝ → ℝ) (t : ℝ) (x : ℝ × ℝ) :
    modifiedQCInclusion γ d t x =
      {(x.2, -γ * s - dampingTerm x + d t) | s ∈ ODE.setValuedSgn x.1} := rfl

/-- Membership characterization for `Papers.«arxiv-2512.05727».modifiedQCInclusion`. -/
@[simp, grind =]
theorem mem_modifiedQCInclusion_iff {γ : ℝ} {d : ℝ → ℝ} {t : ℝ} {x v : ℝ × ℝ} :
    v ∈ modifiedQCInclusion γ d t x ↔
      v.1 = x.2 ∧ ∃ s ∈ ODE.setValuedSgn x.1, v.2 = -γ * s - dampingTerm x + d t := by
  rw [modifiedQCInclusion_def]
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact ⟨rfl, s, hs, rfl⟩
  · rintro ⟨h1, s, hs, h2⟩
    exact ⟨s, hs, Prod.ext h1.symm h2.symm⟩

/-- Off the switching line `x.1 = 0`, `modifiedQCInclusion` reduces to a singleton. -/
theorem modifiedQCInclusion_of_fst_ne_zero {γ : ℝ} {d : ℝ → ℝ} {t : ℝ} {x : ℝ × ℝ}
    (hx : x.1 ≠ 0) :
    modifiedQCInclusion γ d t x = {(x.2, controlLaw γ x + d t)} := by
  ext v
  rw [mem_modifiedQCInclusion_iff, Set.mem_singleton_iff]
  rcases lt_or_gt_of_ne hx with hlt | hgt
  · rw [ODE.setValuedSgn_of_neg hlt, controlLaw_def, ODE.scalarSgn_of_neg hlt]
    constructor
    · rintro ⟨h1, s, hs, h2⟩
      rw [Set.mem_singleton_iff] at hs
      subst hs
      exact Prod.ext h1 h2
    · intro hv
      rw [hv]
      exact ⟨rfl, -1, rfl, rfl⟩
  · rw [ODE.setValuedSgn_of_pos hgt, controlLaw_def, ODE.scalarSgn_of_pos hgt]
    constructor
    · rintro ⟨h1, s, hs, h2⟩
      rw [Set.mem_singleton_iff] at hs
      subst hs
      exact Prod.ext h1 h2
    · intro hv
      rw [hv]
      exact ⟨rfl, 1, rfl, rfl⟩

/-- The canonical feedback vector `(x.2, controlLaw γ x + d t)` always belongs to
`modifiedQCInclusion γ d t x`. -/
theorem controlLaw_add_mem_modifiedQCInclusion (γ : ℝ) (d : ℝ → ℝ) (t : ℝ) (x : ℝ × ℝ) :
    (x.2, controlLaw γ x + d t) ∈ modifiedQCInclusion γ d t x := by
  rw [mem_modifiedQCInclusion_iff]
  exact ⟨rfl, ODE.scalarSgn x.1, ODE.scalarSgn_mem_setValuedSgn x.1, by rw [controlLaw_def]⟩

/-- Origin-reflection symmetry of `modifiedQCInclusion`: negating state, velocity, and disturbance
preserves inclusion membership. -/
theorem neg_mem_modifiedQCInclusion_neg {γ : ℝ} {d : ℝ → ℝ} {t : ℝ} {x v : ℝ × ℝ}
    (hv : v ∈ modifiedQCInclusion γ d t x) :
    -v ∈ modifiedQCInclusion γ (-d) t (-x) := by
  rw [mem_modifiedQCInclusion_iff] at hv ⊢
  rcases hv with ⟨h1, s, hs, h2⟩
  refine ⟨by simp [h1], -s, ?_, ?_⟩
  · rw [Prod.fst_neg]
    exact ODE.neg_mem_setValuedSgn_neg hs
  · rw [Prod.snd_neg, h2, dampingTerm_neg, Pi.neg_apply]
    ring

/-- Every value `modifiedQCInclusion γ d t x` is nonempty. -/
theorem nonempty_modifiedQCInclusion (γ : ℝ) (d : ℝ → ℝ) (t : ℝ) (x : ℝ × ℝ) :
    (modifiedQCInclusion γ d t x).Nonempty :=
  ⟨_, controlLaw_add_mem_modifiedQCInclusion γ d t x⟩

/-- Every value `modifiedQCInclusion γ d t x` is convex. -/
theorem convex_modifiedQCInclusion (γ : ℝ) (d : ℝ → ℝ) (t : ℝ) (x : ℝ × ℝ) :
    Convex ℝ (modifiedQCInclusion γ d t x) := by
  intro v₁ hv₁ v₂ hv₂ a b ha hb hab
  rw [mem_modifiedQCInclusion_iff] at hv₁ hv₂ ⊢
  rcases hv₁ with ⟨h1₁, s₁, hs₁, h2₁⟩
  rcases hv₂ with ⟨h1₂, s₂, hs₂, h2₂⟩
  refine ⟨?_, a • s₁ + b • s₂, ODE.convex_setValuedSgn x.1 hs₁ hs₂ ha hb hab, ?_⟩
  · simp [h1₁, h1₂, smul_eq_mul]
    linear_combination x.2 * hab
  · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, h2₁, h2₂]
    calc a * (-γ * s₁ - dampingTerm x + d t) + b * (-γ * s₂ - dampingTerm x + d t)
        = -γ * (a * s₁ + b * s₂) + (a + b) * (-dampingTerm x + d t) := by ring
      _ = -γ * (a * s₁ + b * s₂) - dampingTerm x + d t := by rw [hab]; ring

/-- Every value `modifiedQCInclusion γ d t x` is compact. -/
theorem isCompact_modifiedQCInclusion (γ : ℝ) (d : ℝ → ℝ) (t : ℝ) (x : ℝ × ℝ) :
    IsCompact (modifiedQCInclusion γ d t x) := by
  have heq : modifiedQCInclusion γ d t x =
      (fun s : ℝ ↦ (x.2, -γ * s - dampingTerm x + d t)) '' ODE.setValuedSgn x.1 := rfl
  rw [heq]
  refine (ODE.isCompact_setValuedSgn x.1).image ?_
  exact continuous_const.prodMk (((continuous_const.mul continuous_id).sub continuous_const).add
    continuous_const)

/-- Filippov set-valued right-hand side for the previous quasi-continuous control system. -/
noncomputable def previousQCInclusion (γ : ℝ) (d : ℝ → ℝ) (t : ℝ) (x : ℝ × ℝ) :
    Set (ℝ × ℝ) :=
  {(x.2, -γ * s - (if x.1 = 0 then 0 else |x.2| * |x.1|⁻¹ * x.2) + d t) |
    s ∈ ODE.setValuedSgn x.1}

/-- Definitional unfolding of `Papers.«arxiv-2512.05727».previousQCInclusion`. -/
theorem previousQCInclusion_def (γ : ℝ) (d : ℝ → ℝ) (t : ℝ) (x : ℝ × ℝ) :
    previousQCInclusion γ d t x =
      {(x.2, -γ * s - (if x.1 = 0 then 0 else |x.2| * |x.1|⁻¹ * x.2) + d t) |
        s ∈ ODE.setValuedSgn x.1} := rfl

/-- Membership characterization for `Papers.«arxiv-2512.05727».previousQCInclusion`. -/
@[simp, grind =]
theorem mem_previousQCInclusion_iff {γ : ℝ} {d : ℝ → ℝ} {t : ℝ} {x v : ℝ × ℝ} :
    v ∈ previousQCInclusion γ d t x ↔
      v.1 = x.2 ∧ ∃ s ∈ ODE.setValuedSgn x.1,
        v.2 = -γ * s - (if x.1 = 0 then 0 else |x.2| * |x.1|⁻¹ * x.2) + d t := by
  rw [previousQCInclusion_def]
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact ⟨rfl, s, hs, rfl⟩
  · rintro ⟨h1, s, hs, h2⟩
    exact ⟨s, hs, Prod.ext h1.symm h2.symm⟩

/-- Lebesgue-measurable disturbance `d : ℝ → ℝ` with essential supremum bound `|d t| ≤ D` on
`[0, ∞)`. -/
def IsBoundedMeasurableDisturbance (D : ℝ) (d : ℝ → ℝ) : Prop :=
  AEStronglyMeasurable d (volume.restrict (Set.Ici 0)) ∧
    ∀ᵐ t ∂(volume.restrict (Set.Ici 0)), |d t| ≤ D

/-- Definitional unfolding of `Papers.«arxiv-2512.05727».IsBoundedMeasurableDisturbance`. -/
theorem isBoundedMeasurableDisturbance_def (D : ℝ) (d : ℝ → ℝ) :
    IsBoundedMeasurableDisturbance D d =
      (AEStronglyMeasurable d (volume.restrict (Set.Ici 0)) ∧
        ∀ᵐ t ∂(volume.restrict (Set.Ici 0)), |d t| ≤ D) := rfl

/-- Characterization of `Papers.«arxiv-2512.05727».IsBoundedMeasurableDisturbance`. -/
@[simp, grind =]
theorem isBoundedMeasurableDisturbance_iff {D : ℝ} {d : ℝ → ℝ} :
    IsBoundedMeasurableDisturbance D d ↔
      AEStronglyMeasurable d (volume.restrict (Set.Ici 0)) ∧
        ∀ᵐ t ∂(volume.restrict (Set.Ici 0)), |d t| ≤ D := Iff.rfl

/-- Any admissible disturbance bound `D` is nonnegative. -/
theorem IsBoundedMeasurableDisturbance.nonneg {D : ℝ} {d : ℝ → ℝ}
    (hd : IsBoundedMeasurableDisturbance D d) : 0 ≤ D := by
  have _hne : NeZero (volume.restrict (Set.Ici (0 : ℝ))) := ⟨fun h0 ↦ by
    have h1 := congrArg (fun μ : Measure ℝ ↦ μ (Set.Ici 0)) h0
    simp at h1⟩
  obtain ⟨t, ht⟩ := hd.2.exists
  exact le_trans (abs_nonneg (d t)) ht

/-- The zero disturbance belongs to `IsBoundedMeasurableDisturbance D` whenever `0 ≤ D`. -/
theorem isBoundedMeasurableDisturbance_zero {D : ℝ} (hD : 0 ≤ D) :
    IsBoundedMeasurableDisturbance D 0 :=
  ⟨aestronglyMeasurable_const, Eventually.of_forall fun _ ↦ by simpa using hD⟩

/-- Negating a disturbance preserves `IsBoundedMeasurableDisturbance D`. -/
theorem IsBoundedMeasurableDisturbance.neg {D : ℝ} {d : ℝ → ℝ}
    (hd : IsBoundedMeasurableDisturbance D d) :
    IsBoundedMeasurableDisturbance D (-d) :=
  ⟨hd.1.neg, hd.2.mono fun _ ht ↦ by simpa using ht⟩

/-- Forward time-shifting by `s ≥ 0` preserves `IsBoundedMeasurableDisturbance D`. -/
theorem IsBoundedMeasurableDisturbance.shift {D : ℝ} {d : ℝ → ℝ}
    (hd : IsBoundedMeasurableDisturbance D d) {s : ℝ} (hs : 0 ≤ s) :
    IsBoundedMeasurableDisturbance D (fun t ↦ d (t + s)) := by
  have hqmp : MeasureTheory.QuasiMeasurePreserving (fun t : ℝ ↦ t + s)
      (volume.restrict (Set.Ici 0)) (volume.restrict (Set.Ici 0)) := by
    have hm : Measurable (fun t : ℝ ↦ t + s) := (continuous_id.add continuous_const).measurable
    refine ⟨hm.aemeasurable, Measure.AbsolutelyContinuous.mk fun A hA hA0 ↦ ?_⟩
    rw [Measure.map_apply hm hA, Measure.restrict_apply (hm hA)]
    rw [Measure.restrict_apply hA] at hA0
    have hsub : (fun t : ℝ ↦ t + s) ⁻¹' A ∩ Set.Ici 0 ⊆
        (fun t : ℝ ↦ t + s) ⁻¹' (A ∩ Set.Ici 0) := by
      rintro t ⟨htA, ht0⟩
      exact ⟨htA, add_nonneg (mem_Ici.mp ht0) hs⟩
    have hle : volume ((fun t : ℝ ↦ t + s) ⁻¹' A ∩ Set.Ici 0) ≤ 0 := by
      refine (measure_mono hsub).trans_eq ?_
      rw [(measurePreserving_add_right (volume : Measure ℝ) s).measure_preimage
        (hA.inter measurableSet_Ici).nullMeasurableSet, hA0]
    exact le_antisymm hle zero_le
  exact ⟨hd.1.comp_quasiMeasurePreserving hqmp, hqmp.ae hd.2⟩

/-- Sinusoidal disturbances `t ↦ A * Real.sin (ω * t)` with `|A| ≤ D` belong to
`IsBoundedMeasurableDisturbance D`. -/
theorem isBoundedMeasurableDisturbance_sin {D : ℝ} (A ω : ℝ) (hA : |A| ≤ D) :
    IsBoundedMeasurableDisturbance D (fun t ↦ A * Real.sin (ω * t)) := by
  refine ⟨?_, Eventually.of_forall fun t ↦ ?_⟩
  · exact (continuous_const.mul (Real.continuous_sin.comp
      (continuous_const.mul continuous_id))).aestronglyMeasurable
  · rw [abs_mul]
    calc |A| * |Real.sin (ω * t)| ≤ |A| * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_sin_le_one (ω * t)) (abs_nonneg A)
      _ = |A| := mul_one |A|
      _ ≤ D := hA

/-- Restricting a bounded measurable disturbance to `[0, T]` preserves strong measurability. -/
theorem IsBoundedMeasurableDisturbance.aestronglyMeasurable_Icc {D T : ℝ} {d : ℝ → ℝ}
    (hd : IsBoundedMeasurableDisturbance D d) :
    AEStronglyMeasurable d (volume.restrict (Set.Icc 0 T)) :=
  hd.1.mono_measure (Measure.restrict_mono Set.Icc_subset_Ici_self le_rfl)

/-- On `[0, T]`, a bounded measurable disturbance satisfies `|d t| ≤ D` almost everywhere. -/
theorem IsBoundedMeasurableDisturbance.ae_abs_le_Icc {D T : ℝ} {d : ℝ → ℝ}
    (hd : IsBoundedMeasurableDisturbance D d) :
    ∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)), |d t| ≤ D :=
  ae_restrict_of_ae_restrict_of_subset Set.Icc_subset_Ici_self hd.2

/-- Every bounded measurable disturbance is interval integrable on `[0, T]` (`0 ≤ T`). -/
theorem IsBoundedMeasurableDisturbance.intervalIntegrable {D T : ℝ} (hT : 0 ≤ T) {d : ℝ → ℝ}
    (hd : IsBoundedMeasurableDisturbance D d) :
    IntervalIntegrable d volume 0 T := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hT]
  refine (integrableOn_const (C := D) (hs := measure_Icc_lt_top.ne)).mono'
    hd.aestronglyMeasurable_Icc ?_
  filter_upwards [hd.ae_abs_le_Icc] with t ht
  simpa [Real.norm_eq_abs] using ht

/-- Global forward Filippov differential inclusion solution on `[0, ∞)` for the modified
quasi-continuous control system. -/
def IsModifiedQCSol (γ : ℝ) (d : ℝ → ℝ) (x : ℝ → ℝ × ℝ) : Prop :=
  ODE.IsNonautDiffInclusionSolFrom (modifiedQCInclusion γ d) 0 x

/-- Definitional unfolding of `Papers.«arxiv-2512.05727».IsModifiedQCSol`. -/
theorem isModifiedQCSol_def (γ : ℝ) (d : ℝ → ℝ) (x : ℝ → ℝ × ℝ) :
    IsModifiedQCSol γ d x =
      ODE.IsNonautDiffInclusionSolFrom (modifiedQCInclusion γ d) 0 x := rfl

/-- Characterization of `Papers.«arxiv-2512.05727».IsModifiedQCSol`. -/
@[simp, grind =]
theorem isModifiedQCSol_iff {γ : ℝ} {d : ℝ → ℝ} {x : ℝ → ℝ × ℝ} :
    IsModifiedQCSol γ d x ↔
      ODE.IsNonautDiffInclusionSolFrom (modifiedQCInclusion γ d) 0 x := Iff.rfl

/-- Any `IsModifiedQCSol` is continuous on `Set.Ici 0`. -/
theorem IsModifiedQCSol.continuousOn {γ : ℝ} {d : ℝ → ℝ} {x : ℝ → ℝ × ℝ}
    (hx : IsModifiedQCSol γ d x) : ContinuousOn x (Set.Ici 0) :=
  (ODE.isNonautDiffInclusionSolFrom_iff.mp (isModifiedQCSol_iff.mp hx)).1

/-- Origin-reflection symmetry of global solutions: negating `x` and `d` preserves
`IsModifiedQCSol`. -/
theorem IsModifiedQCSol.neg {γ : ℝ} {d : ℝ → ℝ} {x : ℝ → ℝ × ℝ}
    (hx : IsModifiedQCSol γ d x) : IsModifiedQCSol γ (-d) (-x) := by
  rw [isModifiedQCSol_iff, ODE.isNonautDiffInclusionSolFrom_iff] at hx ⊢
  refine ⟨hx.1.neg, fun T hT ↦ ?_⟩
  obtain ⟨v, hv, hrep, hae⟩ := ODE.isNonautDiffInclusionSolOn_iff.mp (hx.2 T hT)
  rw [ODE.isNonautDiffInclusionSolOn_iff]
  refine ⟨-v, hv.neg, fun t ht ↦ ?_, hae.mono fun t ht ↦ ?_⟩
  · simp only [Pi.neg_apply, intervalIntegral.integral_neg]
    rw [hrep t ht]
    ring_nf
  · exact neg_mem_modifiedQCInclusion_neg ht

/-- Forward time-shift invariance of `IsModifiedQCSol` for `s ≥ 0`. -/
theorem IsModifiedQCSol.shift {γ : ℝ} {d : ℝ → ℝ} {x : ℝ → ℝ × ℝ}
    (hx : IsModifiedQCSol γ d x) {s : ℝ} (hs : 0 ≤ s) :
    IsModifiedQCSol γ (fun t ↦ d (t + s)) (fun t ↦ x (t + s)) := by
  rw [isModifiedQCSol_iff] at hx ⊢
  exact hx.shift hs

/-- Concatenation of two global solutions `x₁` (under `d`) and `x₂` (under `t ↦ d (t + s)`)
at time `s ≥ 0` matching at `x₂ 0 = x₁ s`. -/
theorem IsModifiedQCSol.concat {γ : ℝ} {d : ℝ → ℝ} {x₁ x₂ : ℝ → ℝ × ℝ} {s : ℝ}
    (hs : 0 ≤ s) (h₁ : IsModifiedQCSol γ d x₁)
    (h₂ : IsModifiedQCSol γ (fun t ↦ d (t + s)) x₂) (hmatch : x₂ 0 = x₁ s) :
    IsModifiedQCSol γ d (fun t ↦ if t ≤ s then x₁ t else x₂ (t - s)) := by
  rw [isModifiedQCSol_iff] at h₁ h₂ ⊢
  have h₂_shift : ODE.IsNonautDiffInclusionSolFrom (modifiedQCInclusion γ d) s
      (fun t ↦ x₂ (t - s)) := by
    rw [ODE.isNonautDiffInclusionSolFrom_iff] at h₂ ⊢
    refine ⟨h₂.1.comp (continuous_id.sub continuous_const).continuousOn
      (fun _ ht ↦ sub_nonneg.mpr ht), fun T hT ↦ ?_⟩
    obtain ⟨v, hv, hrep, hae⟩ :=
      ODE.isNonautDiffInclusionSolOn_iff.mp (h₂.2 (T - s) (sub_pos.mpr hT))
    rw [ODE.isNonautDiffInclusionSolOn_iff]
    have hw_int : IntervalIntegrable (fun u ↦ v (u - s)) volume s T := by
      simpa only [zero_add, sub_add_cancel] using hv.comp_sub_right s
    refine ⟨fun u ↦ v (u - s), hw_int, fun t ht ↦ ?_, ?_⟩
    · dsimp only
      have hsub_mem : t - s ∈ Set.Icc 0 (T - s) := ⟨sub_nonneg.mpr ht.1, sub_le_sub_right ht.2 s⟩
      have hcomp : ∫ u in s..t, v (u - s) = ∫ u in (0 : ℝ)..(t - s), v u := by
        simpa only [sub_self] using intervalIntegral.integral_comp_sub_right v s (a := s) (b := t)
      rw [hcomp, sub_self]
      exact hrep (t - s) hsub_mem
    · rw [ae_restrict_iff' measurableSet_Icc] at hae ⊢
      have hcomp :=
        (measurePreserving_sub_right (volume : Measure ℝ) s).quasiMeasurePreserving.ae hae
      filter_upwards [hcomp] with t ht htmem
      have hmem : t - s ∈ Set.Icc 0 (T - s) := ⟨sub_nonneg.mpr htmem.1, sub_le_sub_right htmem.2 s⟩
      simpa only [modifiedQCInclusion_def, sub_add_cancel] using ht hmem
  exact h₁.concat hs h₂_shift (by simpa using hmatch)

/-- Every `IsModifiedQCSol` is Bochner-integral absolutely continuous on `[0, T]` for `0 ≤ T`. -/
theorem IsModifiedQCSol.isAbsolutelyContinuousOn {γ : ℝ} {d : ℝ → ℝ} {x : ℝ → ℝ × ℝ}
    (hx : IsModifiedQCSol γ d x) {T : ℝ} (hT : 0 ≤ T) :
    ODE.IsAbsolutelyContinuousOn x 0 T :=
  ODE.IsNonautDiffInclusionSolFrom.isAbsolutelyContinuousOn (isModifiedQCSol_iff.mp hx) hT

/-- Every `IsModifiedQCSol` satisfies `HasDerivAt x (deriv x t) t` and
`deriv x t ∈ modifiedQCInclusion γ d t (x t)` almost everywhere on `[0, T]` for `0 ≤ T`. -/
theorem IsModifiedQCSol.ae_hasDerivAt_mem {γ : ℝ} {d : ℝ → ℝ} {x : ℝ → ℝ × ℝ}
    (hx : IsModifiedQCSol γ d x) {T : ℝ} (hT : 0 ≤ T) :
    ∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)),
      HasDerivAt x (deriv x t) t ∧ deriv x t ∈ modifiedQCInclusion γ d t (x t) :=
  ODE.IsNonautDiffInclusionSolFrom.ae_hasDerivAt_mem (isModifiedQCSol_iff.mp hx) hT

/-- The identically zero trajectory is a global solution whenever `|d t| ≤ γ` a.e. on `[0, ∞)`. -/
theorem isModifiedQCSol_zero {γ : ℝ} {d : ℝ → ℝ}
    (hd : ∀ᵐ t ∂(volume.restrict (Set.Ici 0)), |d t| ≤ γ) :
    IsModifiedQCSol γ d 0 := by
  have hγ : 0 ≤ γ := by
    have _hne : NeZero (volume.restrict (Set.Ici (0 : ℝ))) := ⟨fun h0 ↦ by
      have h1 := congrArg (fun μ : Measure ℝ ↦ μ (Set.Ici 0)) h0
      simp at h1⟩
    obtain ⟨t, ht⟩ := hd.exists
    exact le_trans (abs_nonneg (d t)) ht
  rw [isModifiedQCSol_iff, ODE.isNonautDiffInclusionSolFrom_iff]
  refine ⟨continuousOn_const, fun T hT ↦ ?_⟩
  rw [ODE.isNonautDiffInclusionSolOn_iff]
  refine ⟨0, intervalIntegrable_const, fun _ _ ↦ by simp, ?_⟩
  have hsub : Set.Icc (0 : ℝ) T ⊆ Set.Ici 0 := fun _ ht ↦ ht.1
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hd] with t ht
  rw [mem_modifiedQCInclusion_iff]
  refine ⟨rfl, ?_⟩
  simp only [Pi.zero_apply, Prod.fst_zero, Prod.snd_zero, dampingTerm_zero]
  rcases eq_or_lt_of_le hγ with rfl | hpos
  · have hd0 : d t = 0 := abs_nonpos_iff.mp ht
    exact ⟨0, by rw [ODE.setValuedSgn_zero]; norm_num, by simp [hd0]⟩
  · refine ⟨d t / γ, ?_, ?_⟩
    · rw [ODE.setValuedSgn_zero, Set.mem_Icc, ← abs_le, abs_div, abs_of_pos hpos]
      exact (div_le_one hpos).mpr ht
    · field_simp [hpos.ne']
      ring

/-- Helper: finite-horizon Filippov inclusion criterion from `ODE.IsAbsolutelyContinuousOn` and
almost-everywhere `HasDerivAt` off `x₁ = 0`. -/
private lemma isNonautDiffInclusionSolOn_modifiedQC_of_isAbsolutelyContinuousOn
    {γ T : ℝ} (hT : 0 < T) {d : ℝ → ℝ} {x : ℝ → ℝ × ℝ}
    (hx_ac : ODE.IsAbsolutelyContinuousOn x 0 T)
    (hx_ne : ∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)), (x t).1 ≠ 0)
    (hderiv : ∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)),
      (x t).1 ≠ 0 → HasDerivAt x ((x t).2, controlLaw γ (x t) + d t) t) :
    ODE.IsNonautDiffInclusionSolOn (modifiedQCInclusion γ d) 0 T x := by
  obtain ⟨v, hv, hrep⟩ := ODE.isAbsolutelyContinuousOn_iff.mp hx_ac
  rw [ODE.isNonautDiffInclusionSolOn_iff]
  refine ⟨v, hv, hrep, ?_⟩
  filter_upwards [ODE.IsAbsolutelyContinuousOn.ae_hasDerivAt hT.le hv hrep, hx_ne, hderiv]
    with t hvt hne hdt
  rw [hvt.unique (hdt hne)]
  exact controlLaw_add_mem_modifiedQCInclusion γ d t (x t)

/-- Finite-horizon bridge from classical ODE solutions off a countable exceptional set (including
crossings of `x₁ = 0`) to `ODE.IsNonautDiffInclusionSolOn (modifiedQCInclusion γ d) 0 T x`. -/
theorem isNonautDiffInclusionSolOn_modifiedQC_of_hasDerivAt_off_countable
    {γ T : ℝ} (hT : 0 < T) {d : ℝ → ℝ} {x : ℝ → ℝ × ℝ}
    (hx_cont : ContinuousOn x (Set.Icc 0 T))
    {s : Set ℝ} (hs : s.Countable)
    (hderiv : ∀ t ∈ Set.Ioo 0 T \ s,
      HasDerivAt x ((x t).2, controlLaw γ (x t) + d t) t)
    (hint : IntervalIntegrable (fun t ↦ ((x t).2, controlLaw γ (x t) + d t)) volume 0 T) :
    ODE.IsNonautDiffInclusionSolOn (modifiedQCInclusion γ d) 0 T x := by
  have hx_cont_u : ContinuousOn x (uIcc 0 T) := by rwa [uIcc_of_le hT.le]
  have hd_u : ∀ t ∈ Set.Ioo (min 0 T) (max 0 T) \ s,
      HasDerivAt x ((x t).2, controlLaw γ (x t) + d t) t := by
    simpa only [min_eq_left hT.le, max_eq_right hT.le] using hderiv
  have hac := hx_cont_u.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable hs hd_u hint
  have hae_s : ∀ᵐ u ∂volume, u ∉ s := hs.ae_notMem volume
  rw [ODE.isNonautDiffInclusionSolOn_iff]
  refine ⟨fun t ↦ ((x t).2, controlLaw γ (x t) + d t), hint, fun t ht ↦ ?_, ?_⟩
  · have hsub : uIcc 0 t ⊆ uIcc 0 T :=
      uIcc_subset_uIcc left_mem_uIcc (by rwa [uIcc_of_le hT.le])
    have hae_t : ∀ᵐ u : ℝ ∂volume, u ≠ t := by simp [ae_iff, measure_singleton]
    have hV : ∀ᵐ u ∂volume, u ∈ uIoc 0 t →
        HasDerivAt x ((x u).2, controlLaw γ (x u) + d u) u := by
      filter_upwards [hae_s, hae_t] with u hus hut humem
      rw [uIoc_of_le ht.1] at humem
      exact hderiv u ⟨⟨humem.1, humem.2.lt_of_ne hut |>.trans_le ht.2⟩, hus⟩
    have hftc := (hac.mono hsub).integral_eq_sub_of_ae_hasDerivAt hV
    exact eq_add_of_sub_eq' hftc.symm
  · exact Eventually.of_forall fun t ↦ controlLaw_add_mem_modifiedQCInclusion γ d t (x t)

/-- Bridge from Carathéodory ODE solutions off `x₁ = 0` to `IsModifiedQCSol`. -/
theorem isModifiedQCSol_of_hasDerivAt {γ : ℝ} {d : ℝ → ℝ} {x : ℝ → ℝ × ℝ}
    (hx_ac : ∀ T > 0, ODE.IsAbsolutelyContinuousOn x 0 T)
    (hx_ne : ∀ T > 0, ∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)), (x t).1 ≠ 0)
    (hderiv : ∀ T > 0, ∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)),
      (x t).1 ≠ 0 → HasDerivAt x ((x t).2, controlLaw γ (x t) + d t) t) :
    IsModifiedQCSol γ d x := by
  rw [isModifiedQCSol_iff, ODE.isNonautDiffInclusionSolFrom_iff]
  refine ⟨fun t ht ↦ ?_, fun T hT ↦
    isNonautDiffInclusionSolOn_modifiedQC_of_isAbsolutelyContinuousOn hT
      (hx_ac T hT) (hx_ne T hT) (hderiv T hT)⟩
  have hcont_Icc : ContinuousOn x (Set.Icc 0 (t + 1)) :=
    (hx_ac (t + 1) (by linarith [mem_Ici.mp ht])).continuousOn (by linarith [mem_Ici.mp ht])
  have hmem_nhds : Set.Icc (0 : ℝ) (t + 1) ∈ 𝓝[Set.Ici 0] t := by
    rw [mem_nhdsWithin]
    refine ⟨Set.Iio (t + 1), isOpen_Iio, by change t < t + 1; linarith, fun u hu ↦ ?_⟩
    exact ⟨hu.2, le_of_lt hu.1⟩
  exact (hcont_Icc t ⟨mem_Ici.mp ht, by linarith⟩).mono_of_mem_nhdsWithin hmem_nhds

/-- Bridge from classical or piecewise-smooth ODE solutions off a countable exceptional set to
`IsModifiedQCSol`. -/
theorem isModifiedQCSol_of_hasDerivAt_off_countable {γ : ℝ} {d : ℝ → ℝ} {x : ℝ → ℝ × ℝ}
    (hx_cont : ContinuousOn x (Set.Ici 0))
    (hderiv : ∀ T > 0, ∃ s : Set ℝ, s.Countable ∧
      ∀ t ∈ Set.Ioo 0 T \ s, HasDerivAt x ((x t).2, controlLaw γ (x t) + d t) t)
    (hint : ∀ T > 0,
      IntervalIntegrable (fun t ↦ ((x t).2, controlLaw γ (x t) + d t)) volume 0 T) :
    IsModifiedQCSol γ d x := by
  rw [isModifiedQCSol_iff, ODE.isNonautDiffInclusionSolFrom_iff]
  refine ⟨hx_cont, fun T hT ↦ ?_⟩
  obtain ⟨s, hs, hd⟩ := hderiv T hT
  exact isNonautDiffInclusionSolOn_modifiedQC_of_hasDerivAt_off_countable hT
    (hx_cont.mono Set.Icc_subset_Ici_self) hs hd (hint T hT)

end ControlLaws

/-! ## 3. Comparison with Previous Control, Full-Plane Domain, and Reaching-Time Optimality -/

section Remarks

/-- In `quadrantC`, the modified feedback law `controlLaw` coincides with `previousControlLaw`. -/
theorem controlLaw_eq_previous_on_C {γ : ℝ} {x : ℝ × ℝ} (hx : x ∈ quadrantC) :
    controlLaw γ x = previousControlLaw γ x := by
  rw [controlLaw_def, previousControlLaw_def, dampingTerm_eq_of_mem_quadrantC hx,
    ite_eq_right (fst_ne_zero_of_mem_quadrantC hx)]

/-- In the interior of `quadrantU` (`0 < x.1 * x.2`, hence `x.1 ≠ 0` and `x.2 ≠ 0`),
`controlLaw` strictly differs from `previousControlLaw`. -/
theorem controlLaw_ne_previous_on_U {γ : ℝ} {x : ℝ × ℝ} (hx : 0 < x.1 * x.2) :
    controlLaw γ x ≠ previousControlLaw γ x := by
  have hx1 : x.1 ≠ 0 := left_ne_zero_of_mul hx.ne'
  have hx2 : x.2 ≠ 0 := right_ne_zero_of_mul hx.ne'
  rw [controlLaw_def, previousControlLaw_def,
    dampingTerm_eq_zero_of_mem_quadrantU (mem_quadrantU_iff.mpr hx.le),
    ite_eq_right hx1, sub_zero]
  intro heq
  have hzero : |x.2| * |x.1|⁻¹ * x.2 = 0 := by linarith
  rcases mul_eq_zero.mp hzero with hmul | hx2_zero
  · rcases mul_eq_zero.mp hmul with h2 | h1
    · exact hx2 (abs_eq_zero.mp h2)
    · exact hx1 (abs_eq_zero.mp (inv_eq_zero.mp h1))
  · exact hx2 hx2_zero

/-- In `quadrantC`, the Filippov differential inclusions `modifiedQCInclusion` and
`previousQCInclusion` coincide. -/
theorem modifiedQCInclusion_eq_previous_on_C {γ : ℝ} {d : ℝ → ℝ} {t : ℝ} {x : ℝ × ℝ}
    (hx : x ∈ quadrantC) :
    modifiedQCInclusion γ d t x = previousQCInclusion γ d t x := by
  ext v
  rw [mem_modifiedQCInclusion_iff, mem_previousQCInclusion_iff,
    dampingTerm_eq_of_mem_quadrantC hx, ite_eq_right (fst_ne_zero_of_mem_quadrantC hx)]

/-- Any forward trajectory remaining in `quadrantC ∪ {(0, 0)}` solves `modifiedQCInclusion` iff it
solves `previousQCInclusion`. -/
theorem isModifiedQCSol_iff_previous_of_mem_C {γ : ℝ} {d : ℝ → ℝ} {x : ℝ → ℝ × ℝ}
    (hxC : ∀ t ≥ 0, x t ∈ quadrantC ∪ {(0, 0)}) :
    IsModifiedQCSol γ d x ↔
      ODE.IsNonautDiffInclusionSolFrom (previousQCInclusion γ d) 0 x := by
  have hpoint : ∀ t ≥ 0, modifiedQCInclusion γ d t (x t) = previousQCInclusion γ d t (x t) := by
    intro t ht
    rcases hxC t ht with hC | h0
    · exact modifiedQCInclusion_eq_previous_on_C hC
    · rw [Set.mem_singleton_iff] at h0
      ext v
      rw [mem_modifiedQCInclusion_iff, mem_previousQCInclusion_iff, h0]
      simp
  rw [isModifiedQCSol_iff, ODE.isNonautDiffInclusionSolFrom_iff,
    ODE.isNonautDiffInclusionSolFrom_iff]
  refine and_congr Iff.rfl (forall₂_congr fun T hT ↦ ?_)
  rw [ODE.isNonautDiffInclusionSolOn_iff, ODE.isNonautDiffInclusionSolOn_iff]
  refine exists_congr fun v ↦ and_congr Iff.rfl (and_congr Iff.rfl ?_)
  constructor
  · intro hae
    filter_upwards [hae, ae_restrict_mem measurableSet_Icc] with t ht htmem
    rwa [← hpoint t htmem.1]
  · intro hae
    filter_upwards [hae, ae_restrict_mem measurableSet_Icc] with t ht htmem
    rwa [hpoint t htmem.1]

/-- The modified control law and Filippov inclusion are well-defined across the entire `x₂`-axis
`(0, x₂)` (`x₂ ∈ ℝ`), with zero damping, zero point-evaluated control, and nonempty convex compact
inclusion values. -/
theorem controlLaw_defined_on_x2_axis (γ : ℝ) (d : ℝ → ℝ) (t x₂ : ℝ) :
    dampingTerm (0, x₂) = 0 ∧
      controlLaw γ (0, x₂) = 0 ∧
      (modifiedQCInclusion γ d t (0, x₂)).Nonempty ∧
      Convex ℝ (modifiedQCInclusion γ d t (0, x₂)) ∧
      IsCompact (modifiedQCInclusion γ d t (0, x₂)) :=
  ⟨dampingTerm_zero_fst x₂, controlLaw_zero_fst γ x₂,
    nonempty_modifiedQCInclusion γ d t (0, x₂),
    convex_modifiedQCInclusion γ d t (0, x₂),
    isCompact_modifiedQCInclusion γ d t (0, x₂)⟩

/-- On `quadrantU`, the modified control amplitude is uniformly bounded by `γ` whenever `0 ≤ γ`. -/
theorem abs_controlLaw_le_on_U {γ : ℝ} (hγ : 0 ≤ γ) {x : ℝ × ℝ} (hx : x ∈ quadrantU) :
    |controlLaw γ x| ≤ γ := by
  rw [controlLaw_eq_of_mem_quadrantU hx, abs_mul, abs_neg, abs_of_nonneg hγ]
  calc γ * |ODE.scalarSgn x.1| ≤ γ * 1 :=
        mul_le_mul_of_nonneg_left (ODE.abs_scalarSgn_le_one x.1) hγ
    _ = γ := mul_one γ

/-- **Reaching-time lower bound in `quadrantU`**: for any AC trajectory–control pair `(x, u)` on
`[0, T]` (`0 ≤ T`) satisfying `(x'₁, x'₂) = (x₂, u)` a.e., `|u t| ≤ γ` a.e., and `(x T).2 = 0`,
one necessarily has `|(x 0).2| ≤ γ * T`. -/
theorem reaching_time_lower_bound_in_U {γ T : ℝ} {x : ℝ → ℝ × ℝ} {u : ℝ → ℝ}
    (hT : 0 ≤ T) (hx : ODE.IsAbsolutelyContinuousOn x 0 T)
    (hderiv : ∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)), HasDerivAt x ((x t).2, u t) t)
    (hu : ∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)), |u t| ≤ γ)
    (hxT : (x T).2 = 0) :
    |(x 0).2| ≤ γ * T := by
  obtain ⟨v, hv, hrep⟩ := ODE.isAbsolutelyContinuousOn_iff.mp hx
  let p₂ : ℝ × ℝ →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ ℝ ℝ
  have hrep₂ : (x T).2 = (x 0).2 + ∫ s in (0 : ℝ)..T, (v s).2 := by
    have h0 := congrArg p₂ (hrep T (right_mem_Icc.mpr hT))
    rw [map_add, ← p₂.intervalIntegral_comp_comm hv] at h0
    exact h0
  have hint_eq : -(x 0).2 = ∫ s in (0 : ℝ)..T, (v s).2 := by
    linarith [hxT, hrep₂]
  have hae_v₂ : ∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)), (v t).2 = u t := by
    filter_upwards [ODE.IsAbsolutelyContinuousOn.ae_hasDerivAt hT hv hrep, hderiv]
      with t hvt hdt
    exact congrArg Prod.snd (hvt.unique hdt)
  have hae_bdd : ∀ᵐ t ∂volume, t ∈ Set.uIoc 0 T → ‖(v t).2‖ ≤ γ := by
    rw [ae_restrict_iff' measurableSet_Icc] at hae_v₂ hu
    filter_upwards [hae_v₂, hu] with t ht_eq ht_le ht_mem
    rw [uIoc_of_le hT] at ht_mem
    have ht_icc : t ∈ Set.Icc 0 T := ⟨ht_mem.1.le, ht_mem.2⟩
    rw [Real.norm_eq_abs, ht_eq ht_icc]
    exact ht_le ht_icc
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const_ae hae_bdd
  rw [← hint_eq, sub_zero, Real.norm_eq_abs, abs_neg, abs_of_nonneg hT] at hnorm
  exact hnorm

/-- Division form of the reaching-time lower bound in `quadrantU` for `0 < γ`:
`|(x 0).2| / γ ≤ T`, matching `T_{U_±} = |x₂(0)| / γ`. -/
theorem div_le_reaching_time_in_U {γ T : ℝ} (hγ : 0 < γ) {x : ℝ → ℝ × ℝ} {u : ℝ → ℝ}
    (hT : 0 ≤ T) (hx : ODE.IsAbsolutelyContinuousOn x 0 T)
    (hderiv : ∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)), HasDerivAt x ((x t).2, u t) t)
    (hu : ∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)), |u t| ≤ γ)
    (hxT : (x T).2 = 0) :
    |(x 0).2| / γ ≤ T :=
  (div_le_iff₀ hγ).mpr (by rw [mul_comm]; exact reaching_time_lower_bound_in_U hT hx hderiv hu hxT)

/-- Any unperturbed `modifiedQCInclusion γ 0` solution on `[0, T]` (`0 ≤ T`, `0 ≤ γ`) remaining in
`quadrantU` and reaching `x₂ T = 0` satisfies `|(x 0).2| ≤ γ * T`. -/
theorem reaching_time_lower_bound_of_sol_in_U {γ T : ℝ} (hγ : 0 ≤ γ) (hT : 0 ≤ T)
    {x : ℝ → ℝ × ℝ} (hx : ODE.IsNonautDiffInclusionSolOn (modifiedQCInclusion γ 0) 0 T x)
    (hxU : ∀ t ∈ Set.Icc 0 T, x t ∈ quadrantU) (hxT : (x T).2 = 0) :
    |(x 0).2| ≤ γ * T := by
  obtain ⟨v, hv, hrep, hae⟩ := ODE.isNonautDiffInclusionSolOn_iff.mp hx
  have hderiv : ∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)), HasDerivAt x ((x t).2, (v t).2) t := by
    filter_upwards [ODE.IsAbsolutelyContinuousOn.ae_hasDerivAt hT hv hrep, hae]
      with t hvt hmem
    obtain ⟨h1, _, _⟩ := mem_modifiedQCInclusion_iff.mp hmem
    rwa [← h1]
  have hu : ∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)), |(v t).2| ≤ γ := by
    filter_upwards [hae, ae_restrict_mem measurableSet_Icc] with t hmem htmem
    obtain ⟨_, s, hs, h2⟩ := mem_modifiedQCInclusion_iff.mp hmem
    have hs_abs : |s| ≤ 1 := (ODE.mem_setValuedSgn_iff.mp hs).1
    rw [h2, dampingTerm_eq_zero_of_mem_quadrantU (hxU t htmem), Pi.zero_apply, sub_zero, add_zero,
      abs_mul, abs_neg, abs_of_nonneg hγ]
    calc γ * |s| ≤ γ * 1 := mul_le_mul_of_nonneg_left hs_abs hγ
      _ = γ := mul_one γ
  exact reaching_time_lower_bound_in_U hT ⟨v, hv, hrep⟩ hderiv hu hxT

/-- Non-vacuity and sharpness sanity check: the nonzero constant curve `t ↦ (1, 0)` does not
solve `modifiedQCInclusion 1 0`. -/
theorem not_isModifiedQCSol_const_nonzero :
    ¬ IsModifiedQCSol 1 0 (fun _ ↦ (1, 0)) := by
  intro hsol
  have hae := hsol.ae_hasDerivAt_mem zero_le_one
  have _hne : NeZero (volume.restrict (Set.Icc (0 : ℝ) 1)) := ⟨fun h0 ↦ by
    have h1 := congrArg (fun μ : Measure ℝ ↦ μ (Set.Icc 0 1)) h0
    simp at h1⟩
  obtain ⟨t, _, hmem⟩ := hae.exists
  have h0 : deriv (fun _ : ℝ ↦ ((1 : ℝ), (0 : ℝ))) t = (0, 0) :=
    (hasDerivAt_const t ((1 : ℝ), (0 : ℝ))).deriv
  rw [h0, modifiedQCInclusion_of_fst_ne_zero one_ne_zero, Set.mem_singleton_iff] at hmem
  have h2 := congrArg Prod.snd hmem
  rw [controlLaw_eq_of_mem_quadrantU (by simp), ODE.scalarSgn_of_pos one_pos] at h2
  norm_num at h2

end Remarks

end Papers.arxiv_2512_05727
