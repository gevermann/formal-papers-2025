module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saori Morimoto, Makoto Katori, Hiraku
   Nishimori, "Interacting Particle Systems Modeling Self-Propelled Motions", arXiv:2502.08543
   (v1), https://arxiv.org/abs/2502.08543v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-!
# Stochastic Newtonian and Viscous-Motion Models for Camphor Disks

This module formalizes Sections 1, 2.1, and 3.1 of Saori Morimoto, Makoto Katori, and Hiraku
Nishimori, *"Interacting Particle Systems Modeling Self-Propelled Motions"* (`arXiv:2502.08543v1`),
under standard Lean axioms:

- **Section 1 background**: the surface-tension function `surfaceTension` and camphor supply-rate
  profile `supplyRate` from the deterministic model of Nishimori et al. (2017).
- **Section 2.1 3D stochastic Newtonian-motion model**: default sensing-box dimensions, the four
  directional sensing regions around a camphor disk on the water surface `z = 0`, the empirical
  point-mass measure `empiricalMeasure3D` of surviving random walkers, the asymmetry-induced
  driving force `drivingForce3D`, and the discrete Newtonian equations of motion `newtonianTraj`
  with confinement to the plane `z = 0`.
- **Section 3.1 1D stochastic viscous-motion model**: the 1D empirical measure
  `empiricalMeasure1D`, viscous velocity and position updates, and the exact single-generation
  walker-count difference formula under one-unit walker survival.
-/

@[expose] public section

namespace Papers.arxiv_2502_08543

open MeasureTheory Set
open scoped ENNReal

noncomputable section

/-! ## Section 1: Surface Tension and Supply Rate -/

/-- Surface tension `\gamma(u)` as a function of camphor concentration `u`, where `\gamma_0`
is the surface tension of pure water, `\gamma_1` is the surface tension of a saturated camphor
aqueous solution, and `\beta` is a positive sensitivity constant. -/
def surfaceTension (γ₀ γ₁ β u : ℝ) : ℝ :=
  (γ₀ - γ₁) / ((β * u) ^ 2 + 1) + γ₁

/-- Definitional unfolding of `surfaceTension`. -/
theorem surfaceTension_def (γ₀ γ₁ β u : ℝ) :
    surfaceTension γ₀ γ₁ β u = (γ₀ - γ₁) / ((β * u) ^ 2 + 1) + γ₁ :=
  rfl

/-- At zero camphor concentration `u = 0`, the surface tension equals `\gamma_0`. -/
@[simp]
theorem surfaceTension_zero (γ₀ γ₁ β : ℝ) :
    surfaceTension γ₀ γ₁ β 0 = γ₀ := by
  simp [surfaceTension]

/-- When both `\gamma_0` and `\gamma_1` are nonnegative, `surfaceTension` is nonnegative. -/
theorem surfaceTension_nonneg {γ₀ γ₁ : ℝ} (h₀ : 0 ≤ γ₀) (h₁ : 0 ≤ γ₁) (β u : ℝ) :
    0 ≤ surfaceTension γ₀ γ₁ β u := by
  have hden : (0 : ℝ) < (β * u) ^ 2 + 1 := by positivity
  have hden_ne : (β * u) ^ 2 + 1 ≠ 0 := hden.ne'
  have hrew : surfaceTension γ₀ γ₁ β u =
      (γ₀ + γ₁ * (β * u) ^ 2) / ((β * u) ^ 2 + 1) := by
    rw [surfaceTension_def]
    field_simp [hden_ne]
    ring
  rw [hrew]
  exact div_nonneg (by positivity) hden.le

/-- Lower bound `\gamma_1 \le \gamma(u)` when `\gamma_1 \le \gamma_0`. -/
theorem le_surfaceTension {γ₀ γ₁ : ℝ} (hγ : γ₁ ≤ γ₀) (β u : ℝ) :
    γ₁ ≤ surfaceTension γ₀ γ₁ β u := by
  rw [surfaceTension_def]
  have hfrac : 0 ≤ (γ₀ - γ₁) / ((β * u) ^ 2 + 1) :=
    div_nonneg (sub_nonneg.mpr hγ) (by positivity)
  linarith

/-- Upper bound `\gamma(u) \le \gamma_0` when `\gamma_1 \le \gamma_0`. -/
theorem surfaceTension_le {γ₀ γ₁ : ℝ} (hγ : γ₁ ≤ γ₀) (β u : ℝ) :
    surfaceTension γ₀ γ₁ β u ≤ γ₀ := by
  rw [surfaceTension_def]
  have hden : (1 : ℝ) ≤ (β * u) ^ 2 + 1 := by nlinarith [sq_nonneg (β * u)]
  have hfrac : (γ₀ - γ₁) / ((β * u) ^ 2 + 1) ≤ γ₀ - γ₁ :=
    div_le_self (sub_nonneg.mpr hγ) hden
  linarith

/-- Surface tension is strictly decreasing in `|u|` when `\gamma_1 < \gamma_0` and `\beta \ne 0`. -/
theorem surfaceTension_strictAnti_abs {γ₀ γ₁ β u₁ u₂ : ℝ}
    (hγ : γ₁ < γ₀) (hβ : β ≠ 0) (hu : |u₁| < |u₂|) :
    surfaceTension γ₀ γ₁ β u₂ < surfaceTension γ₀ γ₁ β u₁ := by
  rw [surfaceTension_def, surfaceTension_def]
  have hsq_u : u₁ ^ 2 < u₂ ^ 2 := sq_lt_sq.mpr hu
  have hβ_sq : 0 < β ^ 2 := sq_pos_of_ne_zero hβ
  have hden_lt : (β * u₁) ^ 2 + 1 < (β * u₂) ^ 2 + 1 := by
    have : β ^ 2 * u₁ ^ 2 < β ^ 2 * u₂ ^ 2 := mul_lt_mul_of_pos_left hsq_u hβ_sq
    linarith [show (β * u₁) ^ 2 = β ^ 2 * u₁ ^ 2 by ring,
      show (β * u₂) ^ 2 = β ^ 2 * u₂ ^ 2 by ring]
  have hfrac : (γ₀ - γ₁) / ((β * u₂) ^ 2 + 1) < (γ₀ - γ₁) / ((β * u₁) ^ 2 + 1) :=
    div_lt_div_of_pos_left (sub_pos.mpr hγ) (by positivity) hden_lt
  linarith

/-- Camphor supply rate `S(x, x_c; r)` from a disk of radius `r` centered at `x_c` to the
water surface at position `x`. -/
def supplyRate (S₀ r x x_c : ℝ) : ℝ :=
  if |x - x_c| ≤ r then S₀ else 0

/-- Definitional unfolding of `supplyRate`. -/
theorem supplyRate_def (S₀ r x x_c : ℝ) :
    supplyRate S₀ r x x_c = if |x - x_c| ≤ r then S₀ else 0 :=
  rfl

/-- Inside the disk (`|x - x_c| \le r`), the supply rate equals `S_0`. -/
@[simp]
theorem supplyRate_of_abs_sub_le {S₀ r x x_c : ℝ} (h : |x - x_c| ≤ r) :
    supplyRate S₀ r x x_c = S₀ := by
  simp [supplyRate, h]

/-- Outside the disk (`r < |x - x_c|`), the supply rate vanishes. -/
@[simp]
theorem supplyRate_of_abs_sub_gt {S₀ r x x_c : ℝ} (h : r < |x - x_c|) :
    supplyRate S₀ r x x_c = 0 := by
  simp [supplyRate, not_le.mpr h]

/-- The supply rate is nonnegative whenever `0 \le S_0`. -/
theorem supplyRate_nonneg {S₀ : ℝ} (hS : 0 ≤ S₀) (r x x_c : ℝ) :
    0 ≤ supplyRate S₀ r x x_c := by
  rw [supplyRate_def]
  split_ifs
  · exact hS
  · exact le_rfl

/-- Symmetry of the supply rate in `x` and `x_c`. -/
theorem supplyRate_symm (S₀ r x x_c : ℝ) :
    supplyRate S₀ r x x_c = supplyRate S₀ r x_c x := by
  simp [supplyRate, abs_sub_comm]

/-! ## Section 2.1: 3D Stochastic Newtonian-Motion Model -/

/-- Default sensing-box length in the `x`-direction. -/
def defaultLx : ℝ := 2

/-- Default sensing-box length in the `y`-direction. -/
def defaultLy : ℝ := 2

/-- Default sensing-box depth in the `z`-direction. -/
def defaultLz : ℝ := 1

/-- Sensing region `\Lambda_{x+}(r)` in the positive `x`-direction around `r`. -/
def regionXPos (Lₓ Lᵧ L_z : ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    Set (EuclideanSpace ℝ (Fin 3)) :=
  {ξ | r 0 ≤ ξ 0 ∧ ξ 0 < r 0 + Lₓ ∧
    r 1 - Lᵧ / 2 ≤ ξ 1 ∧ ξ 1 ≤ r 1 + Lᵧ / 2 ∧
    -L_z ≤ ξ 2 ∧ ξ 2 ≤ 0}

/-- Sensing region `\Lambda_{x-}(r)` in the negative `x`-direction around `r`. -/
def regionXNeg (Lₓ Lᵧ L_z : ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    Set (EuclideanSpace ℝ (Fin 3)) :=
  {ξ | r 0 - Lₓ ≤ ξ 0 ∧ ξ 0 < r 0 ∧
    r 1 - Lᵧ / 2 ≤ ξ 1 ∧ ξ 1 ≤ r 1 + Lᵧ / 2 ∧
    -L_z ≤ ξ 2 ∧ ξ 2 ≤ 0}

/-- Sensing region `\Lambda_{y+}(r)` in the positive `y`-direction around `r`. -/
def regionYPos (Lₓ Lᵧ L_z : ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    Set (EuclideanSpace ℝ (Fin 3)) :=
  {ξ | r 0 - Lₓ / 2 ≤ ξ 0 ∧ ξ 0 ≤ r 0 + Lₓ / 2 ∧
    r 1 ≤ ξ 1 ∧ ξ 1 < r 1 + Lᵧ ∧
    -L_z ≤ ξ 2 ∧ ξ 2 ≤ 0}

/-- Sensing region `\Lambda_{y-}(r)` in the negative `y`-direction around `r`. -/
def regionYNeg (Lₓ Lᵧ L_z : ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    Set (EuclideanSpace ℝ (Fin 3)) :=
  {ξ | r 0 - Lₓ / 2 ≤ ξ 0 ∧ ξ 0 ≤ r 0 + Lₓ / 2 ∧
    r 1 - Lᵧ ≤ ξ 1 ∧ ξ 1 < r 1 ∧
    -L_z ≤ ξ 2 ∧ ξ 2 ≤ 0}

/-- Total sensing region `\Lambda(r) = \Lambda_{x+}(r) \cup \Lambda_{x-}(r) \cup
\Lambda_{y+}(r) \cup \Lambda_{y-}(r)` around `r`. -/
def sensingRegion (Lₓ Lᵧ L_z : ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    Set (EuclideanSpace ℝ (Fin 3)) :=
  regionXPos Lₓ Lᵧ L_z r ∪ regionXNeg Lₓ Lᵧ L_z r ∪
    regionYPos Lₓ Lᵧ L_z r ∪ regionYNeg Lₓ Lᵧ L_z r

/-- Membership characterization for `regionXPos`. -/
@[simp]
theorem mem_regionXPos {Lₓ Lᵧ L_z : ℝ} {r ξ : EuclideanSpace ℝ (Fin 3)} :
    ξ ∈ regionXPos Lₓ Lᵧ L_z r ↔
      r 0 ≤ ξ 0 ∧ ξ 0 < r 0 + Lₓ ∧
      r 1 - Lᵧ / 2 ≤ ξ 1 ∧ ξ 1 ≤ r 1 + Lᵧ / 2 ∧
      -L_z ≤ ξ 2 ∧ ξ 2 ≤ 0 :=
  Iff.rfl

/-- Membership characterization for `regionXNeg`. -/
@[simp]
theorem mem_regionXNeg {Lₓ Lᵧ L_z : ℝ} {r ξ : EuclideanSpace ℝ (Fin 3)} :
    ξ ∈ regionXNeg Lₓ Lᵧ L_z r ↔
      r 0 - Lₓ ≤ ξ 0 ∧ ξ 0 < r 0 ∧
      r 1 - Lᵧ / 2 ≤ ξ 1 ∧ ξ 1 ≤ r 1 + Lᵧ / 2 ∧
      -L_z ≤ ξ 2 ∧ ξ 2 ≤ 0 :=
  Iff.rfl

/-- Membership characterization for `regionYPos`. -/
@[simp]
theorem mem_regionYPos {Lₓ Lᵧ L_z : ℝ} {r ξ : EuclideanSpace ℝ (Fin 3)} :
    ξ ∈ regionYPos Lₓ Lᵧ L_z r ↔
      r 0 - Lₓ / 2 ≤ ξ 0 ∧ ξ 0 ≤ r 0 + Lₓ / 2 ∧
      r 1 ≤ ξ 1 ∧ ξ 1 < r 1 + Lᵧ ∧
      -L_z ≤ ξ 2 ∧ ξ 2 ≤ 0 :=
  Iff.rfl

/-- Membership characterization for `regionYNeg`. -/
@[simp]
theorem mem_regionYNeg {Lₓ Lᵧ L_z : ℝ} {r ξ : EuclideanSpace ℝ (Fin 3)} :
    ξ ∈ regionYNeg Lₓ Lᵧ L_z r ↔
      r 0 - Lₓ / 2 ≤ ξ 0 ∧ ξ 0 ≤ r 0 + Lₓ / 2 ∧
      r 1 - Lᵧ ≤ ξ 1 ∧ ξ 1 < r 1 ∧
      -L_z ≤ ξ 2 ∧ ξ 2 ≤ 0 :=
  Iff.rfl

/-- The positive and negative `x`-sensing regions are disjoint. -/
theorem disjoint_regionXPos_regionXNeg (Lₓ Lᵧ L_z : ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    Disjoint (regionXPos Lₓ Lᵧ L_z r) (regionXNeg Lₓ Lᵧ L_z r) := by
  rw [Set.disjoint_left]
  intro ξ hpos hneg
  linarith [hpos.1, hneg.2.1]

/-- The positive and negative `y`-sensing regions are disjoint. -/
theorem disjoint_regionYPos_regionYNeg (Lₓ Lᵧ L_z : ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    Disjoint (regionYPos Lₓ Lᵧ L_z r) (regionYNeg Lₓ Lᵧ L_z r) := by
  rw [Set.disjoint_left]
  intro ξ hpos hneg
  linarith [hpos.2.2.1, hneg.2.2.2.1]

/-- Any point in the total sensing region `\Lambda(r)` lies in `-L_z \le z \le 0`. -/
theorem mem_sensingRegion_z_bounds {Lₓ Lᵧ L_z : ℝ} {r ξ : EuclideanSpace ℝ (Fin 3)}
    (hξ : ξ ∈ sensingRegion Lₓ Lᵧ L_z r) :
    -L_z ≤ ξ 2 ∧ ξ 2 ≤ 0 := by
  rcases hξ with ((h | h) | h) | h
  · exact h.2.2.2.2
  · exact h.2.2.2.2
  · exact h.2.2.2.2
  · exact h.2.2.2.2

private lemma measure_finset_sum_apply {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (A : Set α) :
    (∑ i ∈ s, μ i) A = ∑ i ∈ s, μ i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma dirac_apply_ne_top {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (x : α) (A : Set α) : Measure.dirac x A ≠ ⊤ := by
  by_cases hx : x ∈ A <;> simp [Measure.dirac_apply, hx]

private lemma dirac_apply_toReal {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (x : α) (A : Set α) [Decidable (x ∈ A)] :
    (Measure.dirac x A).toReal = if x ∈ A then 1 else 0 := by
  by_cases hx : x ∈ A <;> simp [Measure.dirac_apply, hx]

/-- 3D empirical point-mass measure `\Xi_t` of surviving random walkers at discrete time `t`,
where walker `(s, j)` is released at time `s < t`, has annihilation time `\tau s j`, and
follows walk `W s j` scaled by `1 / \sqrt{m_1}` with `m_2` substeps per unit time. -/
def empiricalMeasure3D (N m₁ m₂ : ℕ) (τ : ℕ → Fin N → WithTop ℕ)
    (W : ℕ → Fin N → ℕ → EuclideanSpace ℝ (Fin 3)) (t : ℕ) :
    Measure (EuclideanSpace ℝ (Fin 3)) :=
  ∑ s ∈ Finset.range t, ∑ j : Fin N,
    if (t : WithTop ℕ) < τ s j then
      Measure.dirac ((1 / Real.sqrt m₁) • W s j (m₂ * (t - s)))
    else 0

/-- Every set has finite measure under `empiricalMeasure3D`. -/
theorem empiricalMeasure3D_ne_top (N m₁ m₂ : ℕ) (τ : ℕ → Fin N → WithTop ℕ)
    (W : ℕ → Fin N → ℕ → EuclideanSpace ℝ (Fin 3)) (t : ℕ)
    (A : Set (EuclideanSpace ℝ (Fin 3))) :
    empiricalMeasure3D N m₁ m₂ τ W t A ≠ ⊤ := by
  simp only [empiricalMeasure3D, measure_finset_sum_apply]
  refine ENNReal.sum_ne_top.mpr fun s _ => ENNReal.sum_ne_top.mpr fun j _ => ?_
  split_ifs
  · exact dirac_apply_ne_top _ A
  · simp

/-- Evaluating `(empiricalMeasure3D N m₁ m₂ τ W t A).toReal` yields the exact surviving walker
count in `A` at time `t`. -/
theorem empiricalMeasure3D_apply (N m₁ m₂ : ℕ) (τ : ℕ → Fin N → WithTop ℕ)
    (W : ℕ → Fin N → ℕ → EuclideanSpace ℝ (Fin 3)) (t : ℕ)
    (A : Set (EuclideanSpace ℝ (Fin 3))) [DecidablePred (· ∈ A)] :
    (empiricalMeasure3D N m₁ m₂ τ W t A).toReal =
      ∑ s ∈ Finset.range t, ∑ j : Fin N,
        if (t : WithTop ℕ) < τ s j ∧
          (1 / Real.sqrt m₁) • W s j (m₂ * (t - s)) ∈ A then (1 : ℝ) else 0 := by
  simp only [empiricalMeasure3D, measure_finset_sum_apply]
  rw [ENNReal.toReal_sum]
  · refine Finset.sum_congr rfl fun s _ => ?_
    rw [ENNReal.toReal_sum]
    · refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hτ : (t : WithTop ℕ) < τ s j
      · by_cases hmem : (1 / Real.sqrt m₁) • W s j (m₂ * (t - s)) ∈ A
        · simp only [hτ, hmem, and_self, ite_true, dirac_apply_toReal]
        · simp only [hτ, hmem, and_false, ite_true, ite_false, dirac_apply_toReal]
      · simp [hτ]
    · intro j _
      split_ifs
      · exact dirac_apply_ne_top _ A
      · simp
  · intro s _
    refine ENNReal.sum_ne_top.mpr fun j _ => ?_
    split_ifs
    · exact dirac_apply_ne_top _ A
    · simp

/-- Asymmetry-induced 3D driving force `F(r, \Xi)` acting on a camphor disk at `r` on the
water surface `z = 0`. -/
def drivingForce3D (Lₓ Lᵧ L_z β : ℝ) (Ξ : Measure (EuclideanSpace ℝ (Fin 3)))
    (r : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![
    -β * ((Ξ (regionXPos Lₓ Lᵧ L_z r)).toReal - (Ξ (regionXNeg Lₓ Lᵧ L_z r)).toReal),
    -β * ((Ξ (regionYPos Lₓ Lᵧ L_z r)).toReal - (Ξ (regionYNeg Lₓ Lᵧ L_z r)).toReal),
    0
  ]

/-- `x`-component of `drivingForce3D`. -/
@[simp]
theorem drivingForce3D_x (Lₓ Lᵧ L_z β : ℝ) (Ξ : Measure (EuclideanSpace ℝ (Fin 3)))
    (r : EuclideanSpace ℝ (Fin 3)) :
    drivingForce3D Lₓ Lᵧ L_z β Ξ r 0 =
      -β * ((Ξ (regionXPos Lₓ Lᵧ L_z r)).toReal - (Ξ (regionXNeg Lₓ Lᵧ L_z r)).toReal) :=
  rfl

/-- `y`-component of `drivingForce3D`. -/
@[simp]
theorem drivingForce3D_y (Lₓ Lᵧ L_z β : ℝ) (Ξ : Measure (EuclideanSpace ℝ (Fin 3)))
    (r : EuclideanSpace ℝ (Fin 3)) :
    drivingForce3D Lₓ Lᵧ L_z β Ξ r 1 =
      -β * ((Ξ (regionYPos Lₓ Lᵧ L_z r)).toReal - (Ξ (regionYNeg Lₓ Lᵧ L_z r)).toReal) :=
  rfl

/-- Vertical (`z`) component of `drivingForce3D` vanishes identically. -/
@[simp]
theorem drivingForce3D_z (Lₓ Lᵧ L_z β : ℝ) (Ξ : Measure (EuclideanSpace ℝ (Fin 3)))
    (r : EuclideanSpace ℝ (Fin 3)) :
    drivingForce3D Lₓ Lᵧ L_z β Ξ r 2 = 0 :=
  rfl

/-- When `\beta > 0` and fewer walkers occupy `\Lambda_{x+}(r)` than `\Lambda_{x-}(r)`, the
`x`-component of the driving force pushes in the positive `x`-direction. -/
theorem drivingForce3D_x_pos_of_lt {Lₓ Lᵧ L_z β : ℝ} (hβ : 0 < β)
    {Ξ : Measure (EuclideanSpace ℝ (Fin 3))} {r : EuclideanSpace ℝ (Fin 3)}
    (hlt : (Ξ (regionXPos Lₓ Lᵧ L_z r)).toReal < (Ξ (regionXNeg Lₓ Lᵧ L_z r)).toReal) :
    0 < drivingForce3D Lₓ Lᵧ L_z β Ξ r 0 := by
  rw [drivingForce3D_x]
  nlinarith

/-- When `\beta > 0` and fewer walkers occupy `\Lambda_{y+}(r)` than `\Lambda_{y-}(r)`, the
`y`-component of the driving force pushes in the positive `y`-direction. -/
theorem drivingForce3D_y_pos_of_lt {Lₓ Lᵧ L_z β : ℝ} (hβ : 0 < β)
    {Ξ : Measure (EuclideanSpace ℝ (Fin 3))} {r : EuclideanSpace ℝ (Fin 3)}
    (hlt : (Ξ (regionYPos Lₓ Lᵧ L_z r)).toReal < (Ξ (regionYNeg Lₓ Lᵧ L_z r)).toReal) :
    0 < drivingForce3D Lₓ Lᵧ L_z β Ξ r 1 := by
  rw [drivingForce3D_y]
  nlinarith

/-- One discrete Newtonian velocity step `v(t + 1) = v(t) + m⁻¹ • (-\mu • v(t) + F)`. -/
def newtonianStepVel (m μ : ℝ) (F v : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  v + m⁻¹ • (-μ • v + F)

/-- One discrete Newtonian position step `r(t + 1) = r(t) + v(t + 1)`. -/
def newtonianStepPos (r vNext : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  r + vNext

/-- Discrete Newtonian trajectory `(r(t), v(t))` of a camphor disk starting from `(r_0, v_0)`
coupled to the empirical measure sequence `\Xi_t`. -/
def newtonianTraj (m μ Lₓ Lᵧ L_z β : ℝ) (Ξ : ℕ → Measure (EuclideanSpace ℝ (Fin 3)))
    (r₀ v₀ : EuclideanSpace ℝ (Fin 3)) :
    ℕ → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)
  | 0 => (r₀, v₀)
  | t + 1 =>
    let rv := newtonianTraj m μ Lₓ Lᵧ L_z β Ξ r₀ v₀ t
    let vNext := newtonianStepVel m μ (drivingForce3D Lₓ Lᵧ L_z β (Ξ t) rv.1) rv.2
    (newtonianStepPos rv.1 vNext, vNext)

/-- When `m \ne 0`, `newtonianStepVel` satisfies `m • (v(t+1) - v(t)) = -\mu • v(t) + F`. -/
theorem newtonianStepVel_spec {m : ℝ} (hm : m ≠ 0) (μ : ℝ)
    (F v : EuclideanSpace ℝ (Fin 3)) :
    m • (newtonianStepVel m μ F v - v) = -μ • v + F := by
  rw [newtonianStepVel, add_sub_cancel_left, smul_smul, mul_inv_cancel₀ hm, one_smul]

/-- If the initial position and velocity lie on the water surface `z = 0`, the entire discrete
Newtonian trajectory remains confined to `z = 0`. -/
theorem newtonianTraj_z_eq_zero (m μ Lₓ Lᵧ L_z β : ℝ)
    (Ξ : ℕ → Measure (EuclideanSpace ℝ (Fin 3)))
    {r₀ v₀ : EuclideanSpace ℝ (Fin 3)} (hr₀ : r₀ 2 = 0) (hv₀ : v₀ 2 = 0) (t : ℕ) :
    (newtonianTraj m μ Lₓ Lᵧ L_z β Ξ r₀ v₀ t).1 2 = 0 ∧
      (newtonianTraj m μ Lₓ Lᵧ L_z β Ξ r₀ v₀ t).2 2 = 0 := by
  induction t with
  | zero => exact ⟨hr₀, hv₀⟩
  | succ t ih =>
    rcases ih with ⟨ihr, ihv⟩
    simp [newtonianTraj, newtonianStepPos, newtonianStepVel, ihr, ihv]

/-! ## Section 3.1: 1D Stochastic Viscous-Motion Model -/

/-- 1D empirical point-mass measure `\Xi_t` of surviving random walkers at discrete time `t`. -/
def empiricalMeasure1D (N m₁ m₂ : ℕ) (τ : ℕ → Fin N → WithTop ℕ)
    (W : ℕ → Fin N → ℕ → ℝ) (t : ℕ) : Measure ℝ :=
  ∑ s ∈ Finset.range t, ∑ j : Fin N,
    if (t : WithTop ℕ) < τ s j then
      Measure.dirac ((1 / Real.sqrt m₁) * W s j (m₂ * (t - s)))
    else 0

/-- Every subset of `ℝ` has finite measure under `empiricalMeasure1D`. -/
theorem empiricalMeasure1D_ne_top (N m₁ m₂ : ℕ) (τ : ℕ → Fin N → WithTop ℕ)
    (W : ℕ → Fin N → ℕ → ℝ) (t : ℕ) (A : Set ℝ) :
    empiricalMeasure1D N m₁ m₂ τ W t A ≠ ⊤ := by
  simp only [empiricalMeasure1D, measure_finset_sum_apply]
  refine ENNReal.sum_ne_top.mpr fun s _ => ENNReal.sum_ne_top.mpr fun j _ => ?_
  split_ifs
  · exact dirac_apply_ne_top _ A
  · simp

/-- Evaluating `(empiricalMeasure1D N m₁ m₂ τ W t A).toReal` yields the exact surviving walker
count in `A` at time `t`. -/
theorem empiricalMeasure1D_apply (N m₁ m₂ : ℕ) (τ : ℕ → Fin N → WithTop ℕ)
    (W : ℕ → Fin N → ℕ → ℝ) (t : ℕ) (A : Set ℝ) [DecidablePred (· ∈ A)] :
    (empiricalMeasure1D N m₁ m₂ τ W t A).toReal =
      ∑ s ∈ Finset.range t, ∑ j : Fin N,
        if (t : WithTop ℕ) < τ s j ∧
          (1 / Real.sqrt m₁) * W s j (m₂ * (t - s)) ∈ A then (1 : ℝ) else 0 := by
  simp only [empiricalMeasure1D, measure_finset_sum_apply]
  rw [ENNReal.toReal_sum]
  · refine Finset.sum_congr rfl fun s _ => ?_
    rw [ENNReal.toReal_sum]
    · refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hτ : (t : WithTop ℕ) < τ s j
      · by_cases hmem : (1 / Real.sqrt m₁) * W s j (m₂ * (t - s)) ∈ A
        · simp only [hτ, hmem, and_self, ite_true, dirac_apply_toReal]
        · simp only [hτ, hmem, and_false, ite_true, ite_false, dirac_apply_toReal]
      · simp [hτ]
    · intro j _
      split_ifs
      · exact dirac_apply_ne_top _ A
      · simp
  · intro s _
    refine ENNReal.sum_ne_top.mpr fun j _ => ?_
    split_ifs
    · exact dirac_apply_ne_top _ A
    · simp

/-- 1D driving force `F(x, \Xi) = -\beta [\Xi([x, x + L_x)) - \Xi([x - L_x, x))]`. -/
def viscousForce1D (Lₓ β : ℝ) (Ξ : Measure ℝ) (x : ℝ) : ℝ :=
  -β * ((Ξ (Set.Ico x (x + Lₓ))).toReal - (Ξ (Set.Ico (x - Lₓ) x)).toReal)

/-- Velocity update `v(t + 1) = \mu⁻¹ F(x(t), \Xi_t)` in the 1D stochastic viscous-motion
model. -/
def viscousVelUpdate (μ Lₓ β : ℝ) (Ξ : Measure ℝ) (x : ℝ) : ℝ :=
  μ⁻¹ * viscousForce1D Lₓ β Ξ x

/-- Position update `x(t + 1) = x(t) + v(t + 1)` in the 1D stochastic viscous-motion model. -/
def viscousPosUpdate (x vNext : ℝ) : ℝ :=
  x + vNext

/-- Expanded walker-sum form of the 1D viscous velocity update. -/
theorem viscousVelUpdate_eq_sum (N m₁ m₂ : ℕ) (τ : ℕ → Fin N → WithTop ℕ)
    (W : ℕ → Fin N → ℕ → ℝ) (μ Lₓ β : ℝ) (t : ℕ) (x : ℝ) :
    viscousVelUpdate μ Lₓ β (empiricalMeasure1D N m₁ m₂ τ W t) x =
      -(β / μ) * ∑ s ∈ Finset.range t,
        ((∑ j : Fin N, if (t : WithTop ℕ) < τ s j ∧
            (1 / Real.sqrt m₁) * W s j (m₂ * (t - s)) ∈ Set.Ico x (x + Lₓ)
          then (1 : ℝ) else 0) -
         (∑ j : Fin N, if (t : WithTop ℕ) < τ s j ∧
            (1 / Real.sqrt m₁) * W s j (m₂ * (t - s)) ∈ Set.Ico (x - Lₓ) x
          then (1 : ℝ) else 0)) := by
  rw [viscousVelUpdate, viscousForce1D, empiricalMeasure1D_apply, empiricalMeasure1D_apply,
    ← Finset.sum_sub_distrib]
  have hcoeff : μ⁻¹ * (-β) = -(β / μ) := by
    rw [div_eq_mul_inv]
    ring
  calc
    μ⁻¹ * (-β * ∑ s ∈ Finset.range t,
        ((∑ j : Fin N, if (t : WithTop ℕ) < τ s j ∧
            (1 / Real.sqrt m₁) * W s j (m₂ * (t - s)) ∈ Set.Ico x (x + Lₓ)
          then (1 : ℝ) else 0) -
         (∑ j : Fin N, if (t : WithTop ℕ) < τ s j ∧
            (1 / Real.sqrt m₁) * W s j (m₂ * (t - s)) ∈ Set.Ico (x - Lₓ) x
          then (1 : ℝ) else 0)))
        = (μ⁻¹ * (-β)) * ∑ s ∈ Finset.range t,
            ((∑ j : Fin N, if (t : WithTop ℕ) < τ s j ∧
                (1 / Real.sqrt m₁) * W s j (m₂ * (t - s)) ∈ Set.Ico x (x + Lₓ)
              then (1 : ℝ) else 0) -
             (∑ j : Fin N, if (t : WithTop ℕ) < τ s j ∧
                (1 / Real.sqrt m₁) * W s j (m₂ * (t - s)) ∈ Set.Ico (x - Lₓ) x
              then (1 : ℝ) else 0)) := by
          ring
    _ = _ := by rw [hcoeff]

/-- One-step survival specialization: when every random walker survives for exactly one unit of
time (`(t : WithTop ℕ) < \tau s j \leftrightarrow s + 1 = t`), the viscous velocity update
reduces to the single-generation difference of walker counts released at `t - 1`. -/
theorem viscousVelUpdate_simple (N m₁ m₂ : ℕ) (τ : ℕ → Fin N → WithTop ℕ)
    (W : ℕ → Fin N → ℕ → ℝ) (μ Lₓ β : ℝ) {t : ℕ} (ht : 1 ≤ t)
    (hτ : ∀ s j, (t : WithTop ℕ) < τ s j ↔ s + 1 = t) (x : ℝ) :
    viscousVelUpdate μ Lₓ β (empiricalMeasure1D N m₁ m₂ τ W t) x =
      -(β / μ) *
        ((∑ j : Fin N,
            if (1 / Real.sqrt m₁) * W (t - 1) j m₂ ∈ Set.Ico x (x + Lₓ) then (1 : ℝ) else 0) -
         (∑ j : Fin N,
            if (1 / Real.sqrt m₁) * W (t - 1) j m₂ ∈ Set.Ico (x - Lₓ) x then (1 : ℝ) else 0)) := by
  rw [viscousVelUpdate_eq_sum]
  congr 1
  rw [Finset.sum_eq_single (t - 1)]
  · have hsub : t - (t - 1) = 1 := by omega
    have hsurv : ∀ j : Fin N, (t : WithTop ℕ) < τ (t - 1) j := fun j =>
      (hτ (t - 1) j).mpr (by omega)
    simp [hsurv, hsub]
  · intro s _ hs
    have hnsurv : ∀ j : Fin N, ¬((t : WithTop ℕ) < τ s j) := fun j h =>
      hs (by have := (hτ s j).mp h; omega)
    simp [hnsurv]
  · intro hnot
    exfalso
    exact hnot (Finset.mem_range.mpr (by omega))

/-- Corresponding one-step survival position update `x(t + 1) = x(t) + v(t + 1)`. -/
theorem viscousPosUpdate_simple (N m₁ m₂ : ℕ) (τ : ℕ → Fin N → WithTop ℕ)
    (W : ℕ → Fin N → ℕ → ℝ) (μ Lₓ β : ℝ) {t : ℕ} (ht : 1 ≤ t)
    (hτ : ∀ s j, (t : WithTop ℕ) < τ s j ↔ s + 1 = t) (x : ℝ) :
    viscousPosUpdate x (viscousVelUpdate μ Lₓ β (empiricalMeasure1D N m₁ m₂ τ W t) x) =
      x - (β / μ) *
        ((∑ j : Fin N,
            if (1 / Real.sqrt m₁) * W (t - 1) j m₂ ∈ Set.Ico x (x + Lₓ) then (1 : ℝ) else 0) -
         (∑ j : Fin N,
            if (1 / Real.sqrt m₁) * W (t - 1) j m₂ ∈ Set.Ico (x - Lₓ) x then (1 : ℝ) else 0)) := by
  rw [viscousPosUpdate, viscousVelUpdate_simple N m₁ m₂ τ W μ Lₓ β ht hτ x]
  ring

end

end Papers.arxiv_2502_08543
