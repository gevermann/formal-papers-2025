module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: François Pacaud, Armin Nurkanović, Anton
   Pozharskiy, Alexis Montoison, and Sungho Shin, "An Augmented Lagrangian Method on GPU for
   Security-Constrained AC Optimal Power Flow", arXiv:2510.13333 (v1, 2025-10-15),
   https://arxiv.org/abs/2510.13333v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.AugmentedLagrangian.SlackFormulation
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2510_13333.Defs
public import Papers.arxiv_2510_13333.PowerFlow

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Recourse Complementarity, Contingency Screening, and Vertical MPCC Lifting

This module re-exports `Papers.arxiv_2510_13333.PowerFlow` and develops the recourse
complementarity equivalences, contingency screening theory, and slack-variable lifting to the
vertical MPCC formulation for corrective AC-SCOPF:

1. **Complementarity API**: `SCOPF.complements_comm`, `SCOPF.Complements.right_eq_zero_of_pos`,
   `SCOPF.Complements.left_eq_zero_of_pos`, `SCOPF.vecComplements_iff_mul_nonpos`,
   `SCOPF.vecComplements_iff_dotProduct_eq_zero`.
2. **Automatic Generation Control / droop control**: `SCOPF.agcClipScalar`, `SCOPF.agcClip`,
   `SCOPF.agcClip_eq_clampBox`, `SCOPF.IsDroopComplementarityScalar`,
   `SCOPF.exists_isDroopComplementarityScalar_iff`, `SCOPF.exists_isDroopComplementarity_iff`,
   `SCOPF.isDroopComplementarityScalar_unique_multipliers`,
   `SCOPF.exists_nonunique_droop_multipliers_of_eq_bounds`.
3. **PV/PQ voltage control switching**: `SCOPF.IsPVPQComplementarityScalar`,
   `SCOPF.IsPVPQComplementarityScalar.regime_cases`,
   `SCOPF.IsPVPQComplementarityScalar.eq_of_strict_interior`,
   `SCOPF.exists_isPVPQComplementarityScalar_iff`, `SCOPF.exists_isPVPQComplementarity_iff`.
4. **Corrective SCOPF screening and vertical MPCC lifting**: `SCOPF.CoordProblem` contingency
   screening (`exists_recourse_isFeasible_iff`), structural infeasibility and conflicting
   contingencies (`IsStructurallyInfeasible`, `AreConflictingContingencies`), slack lifting
   (`toVerticalMPCC`, `liftToVarSpace`, `continuous_projX0`..`continuous_projUk`,
   `continuousAt_liftToVarSpace`), and exact feasibility, global-minimizer, and local-minimizer
   equivalences (`exists_isFeasible_toVerticalMPCC_iff`, `isMin_toVerticalMPCC_iff`,
   `isLocalMinOn_toVerticalMPCC_iff`).
-/

@[expose] public section

namespace Papers.arxiv_2510_13333

open scoped BigOperators

namespace SCOPF

/-! ### 1. Scalar and Vector Complementarity Lemmas -/

section ComplementarityLemmas

/-- Symmetry of scalar complementarity. -/
theorem complements_comm (a b : ℝ) : Complements a b ↔ Complements b a := by
  simp only [complements_iff, mul_comm]; tauto

/-- If `Complements a b` and `0 < a`, then `b = 0`. -/
theorem Complements.right_eq_zero_of_pos {a b : ℝ} (h : Complements a b) (ha : 0 < a) :
    b = 0 := (mul_eq_zero.mp h.2.2).resolve_left ha.ne'

/-- If `Complements a b` and `0 < b`, then `a = 0`. -/
theorem Complements.left_eq_zero_of_pos {a b : ℝ} (h : Complements a b) (hb : 0 < b) :
    a = 0 := (mul_eq_zero.mp h.2.2).resolve_right hb.ne'

/-- Componentwise complementarity is equivalent to nonnegativity together with componentwise
nonpositive products `a i * b i ≤ 0`. -/
theorem vecComplements_iff_mul_nonpos {ι : Type*} (a b : ι → ℝ) :
    VecComplements a b ↔ (∀ i, 0 ≤ a i) ∧ (∀ i, 0 ≤ b i) ∧ ∀ i, a i * b i ≤ 0 := by
  rw [vecComplements_iff]
  refine and_congr_right fun ha ↦ and_congr_right fun hb ↦
    forall_congr' fun i ↦ ⟨fun h ↦ h.le, fun h ↦ le_antisymm h (mul_nonneg (ha i) (hb i))⟩

/-- On a finite index type `ι`, vector complementarity is equivalent to nonnegativity and
vanishing inner product `a ⬝ᵥ b = 0`. -/
theorem vecComplements_iff_dotProduct_eq_zero {ι : Type*} [Fintype ι] (a b : ι → ℝ) :
    VecComplements a b ↔ (∀ i, 0 ≤ a i) ∧ (∀ i, 0 ≤ b i) ∧ a ⬝ᵥ b = 0 := by
  rw [vecComplements_iff]
  refine and_congr_right fun ha ↦ and_congr_right fun hb ↦ ?_
  rw [dotProduct, Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ mul_nonneg (ha i) (hb i)]
  simp

end ComplementarityLemmas

/-! ### 2. Automatic Generation Control (Droop Control) Equivalence -/

section DroopControl

/-- Scalar clipped automatic generation control active power output
`min (max (p₀ + α * Δ) pMin) pMax`. -/
def agcClipScalar (p₀ α Δ pMin pMax : ℝ) : ℝ :=
  min (max (p₀ + α * Δ) pMin) pMax

/-- Definitional unfolding of `SCOPF.agcClipScalar`. -/
theorem agcClipScalar_def (p₀ α Δ pMin pMax : ℝ) :
    agcClipScalar p₀ α Δ pMin pMax = min (max (p₀ + α * Δ) pMin) pMax := rfl

@[simp, grind =] theorem agcClipScalar_apply (p₀ α Δ pMin pMax : ℝ) :
    agcClipScalar p₀ α Δ pMin pMax = min (max (p₀ + α * Δ) pMin) pMax := rfl

/-- Vector clipped automatic generation control active power output across generators `GIdx`. -/
def agcClip {GIdx : Type*} (p₀ α : GIdx → ℝ) (Δ : ℝ) (pMin pMax : GIdx → ℝ) : GIdx → ℝ :=
  fun g ↦ agcClipScalar (p₀ g) (α g) Δ (pMin g) (pMax g)

/-- Definitional unfolding of `SCOPF.agcClip`. -/
theorem agcClip_def {GIdx : Type*} (p₀ α : GIdx → ℝ) (Δ : ℝ) (pMin pMax : GIdx → ℝ) :
    agcClip p₀ α Δ pMin pMax = fun g ↦ agcClipScalar (p₀ g) (α g) Δ (pMin g) (pMax g) := rfl

@[simp, grind =] theorem agcClip_apply {GIdx : Type*}
    (p₀ α : GIdx → ℝ) (Δ : ℝ) (pMin pMax : GIdx → ℝ) (g : GIdx) :
    agcClip p₀ α Δ pMin pMax g = min (max (p₀ g + α g * Δ) (pMin g)) (pMax g) := rfl

/-- Whenever `pMin ≤ pMax`, `agcClip` agrees with `AugmentedLagrangian.clampBox` on `p₀ + Δ • α`. -/
theorem agcClip_eq_clampBox {GIdx : Type*} {pMin pMax : GIdx → ℝ} (hbd : pMin ≤ pMax)
    (p₀ α : GIdx → ℝ) (Δ : ℝ) :
    agcClip p₀ α Δ pMin pMax = AugmentedLagrangian.clampBox pMin pMax (p₀ + Δ • α) := by
  ext g
  simp only [agcClip_apply, AugmentedLagrangian.clampBox_apply, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, mul_comm Δ (α g)]
  have hle := hbd g
  rcases le_total (p₀ g + α g * Δ) (pMin g) with h1 | h1
  · rw [max_eq_right h1, min_eq_left hle, min_eq_right (h1.trans hle), max_eq_left h1]
  · rcases le_total (p₀ g + α g * Δ) (pMax g) with h2 | h2
    · rw [max_eq_left h1, min_eq_left h2, min_eq_right h2, max_eq_right h1]
    · rw [max_eq_left h1, min_eq_right h2, min_eq_left h2, max_eq_right hle]

/-- Scalar droop complementarity system:
`πPlus - πMinus = p - (p₀ + α * Δ)`, `Complements πMinus (pMax - p)`, and
`Complements πPlus (p - pMin)`. -/
def IsDroopComplementarityScalar (p₀ α Δ pMin pMax p πPlus πMinus : ℝ) : Prop :=
  πPlus - πMinus = p - (p₀ + α * Δ) ∧
    Complements πMinus (pMax - p) ∧
    Complements πPlus (p - pMin)

/-- Definitional unfolding of `SCOPF.IsDroopComplementarityScalar`. -/
theorem isDroopComplementarityScalar_def (p₀ α Δ pMin pMax p πPlus πMinus : ℝ) :
    IsDroopComplementarityScalar p₀ α Δ pMin pMax p πPlus πMinus =
      (πPlus - πMinus = p - (p₀ + α * Δ) ∧
        Complements πMinus (pMax - p) ∧ Complements πPlus (p - pMin)) := rfl

@[simp, grind =] theorem isDroopComplementarityScalar_iff
    (p₀ α Δ pMin pMax p πPlus πMinus : ℝ) :
    IsDroopComplementarityScalar p₀ α Δ pMin pMax p πPlus πMinus ↔
      πPlus - πMinus = p - (p₀ + α * Δ) ∧
        Complements πMinus (pMax - p) ∧ Complements πPlus (p - pMin) := Iff.rfl

/-- Exact scalar equivalence between the nonsmooth clipped droop law and existence of nonnegative
multipliers `(πPlus, πMinus)` satisfying `IsDroopComplementarityScalar` whenever `pMin ≤ pMax`. -/
theorem exists_isDroopComplementarityScalar_iff {p₀ α Δ pMin pMax p : ℝ} (hbd : pMin ≤ pMax) :
    (∃ πPlus πMinus : ℝ, IsDroopComplementarityScalar p₀ α Δ pMin pMax p πPlus πMinus) ↔
      p = agcClipScalar p₀ α Δ pMin pMax := by
  set y : ℝ := p₀ + α * Δ
  constructor
  · rintro ⟨πPlus, πMinus, heq, ⟨hπm, hup, hmul_m⟩, ⟨hπp, hlo, hmul_p⟩⟩
    rw [agcClipScalar_apply]
    rcases le_total y pMin with hy_lo | hy_lo
    · rw [max_eq_right hy_lo, min_eq_left hbd]
      by_contra hne
      have hgt : pMin < p := lt_of_le_of_ne (by linarith) (Ne.symm hne)
      have hπp0 : πPlus = 0 := (mul_eq_zero.mp hmul_p).resolve_right (sub_pos.mpr hgt).ne'
      linarith
    · rcases le_total y pMax with hy_hi | hy_hi
      · rw [max_eq_left hy_lo, min_eq_left hy_hi]
        rcases lt_trichotomy p y with hlt | hEq | hgt
        · have hπm_pos : 0 < πMinus := by linarith
          have hp_eq : p = pMax := by
            have := (mul_eq_zero.mp hmul_m).resolve_left hπm_pos.ne'; linarith
          linarith
        · exact hEq
        · have hπp_pos : 0 < πPlus := by linarith
          have hp_eq : p = pMin := by
            have := (mul_eq_zero.mp hmul_p).resolve_left hπp_pos.ne'; linarith
          linarith
      · rw [max_eq_left hy_lo, min_eq_right hy_hi]
        by_contra hne
        have hlt : p < pMax := lt_of_le_of_ne (by linarith) hne
        have hπm0 : πMinus = 0 := (mul_eq_zero.mp hmul_m).resolve_right (sub_pos.mpr hlt).ne'
        linarith
  · rintro rfl
    rw [agcClipScalar_apply]
    rcases le_total y pMin with hy_lo | hy_lo
    · rw [max_eq_right hy_lo, min_eq_left hbd]
      exact ⟨pMin - y, 0, by ring, ⟨le_rfl, sub_nonneg.mpr hbd, zero_mul _⟩,
        ⟨sub_nonneg.mpr hy_lo, by linarith, by ring⟩⟩
    · rcases le_total y pMax with hy_hi | hy_hi
      · rw [max_eq_left hy_lo, min_eq_left hy_hi]
        exact ⟨0, 0, by ring, ⟨le_rfl, sub_nonneg.mpr hy_hi, zero_mul _⟩,
          ⟨le_rfl, sub_nonneg.mpr hy_lo, zero_mul _⟩⟩
      · rw [max_eq_left hy_lo, min_eq_right hy_hi]
        exact ⟨0, y - pMax, by ring, ⟨sub_nonneg.mpr hy_hi, by linarith, by ring⟩,
          ⟨le_rfl, sub_nonneg.mpr hbd, zero_mul _⟩⟩

/-- When `pMin < pMax`, the droop complementarity multipliers `(πPlus, πMinus)` are uniquely
determined as `πPlus = max (pMin - (p₀ + α * Δ)) 0` and `πMinus = max ((p₀ + α * Δ) - pMax) 0`. -/
theorem isDroopComplementarityScalar_unique_multipliers
    {p₀ α Δ pMin pMax p πPlus πMinus : ℝ} (hbd : pMin < pMax)
    (h : IsDroopComplementarityScalar p₀ α Δ pMin pMax p πPlus πMinus) :
    πPlus = max (pMin - (p₀ + α * Δ)) 0 ∧ πMinus = max ((p₀ + α * Δ) - pMax) 0 := by
  have hp : p = agcClipScalar p₀ α Δ pMin pMax :=
    (exists_isDroopComplementarityScalar_iff hbd.le).mp ⟨πPlus, πMinus, h⟩
  rcases h with ⟨heq, ⟨hπm, _, hmul_m⟩, ⟨hπp, _, hmul_p⟩⟩
  have hprod : πPlus * πMinus = 0 := by
    by_contra hne
    have hπp_pos : 0 < πPlus := lt_of_le_of_ne hπp fun h0 ↦ hne (by simp [← h0])
    have hπm_pos : 0 < πMinus := lt_of_le_of_ne hπm fun h0 ↦ hne (by simp [← h0])
    have h1 := (mul_eq_zero.mp hmul_p).resolve_left hπp_pos.ne'
    have h2 := (mul_eq_zero.mp hmul_m).resolve_left hπm_pos.ne'
    linarith
  rw [hp, agcClipScalar_apply] at heq
  rcases le_total (p₀ + α * Δ) pMin with hy_lo | hy_lo
  · rw [max_eq_right hy_lo, min_eq_left hbd.le] at heq
    have hπm0 : πMinus = 0 := by
      rcases mul_eq_zero.mp hprod with h0 | h0
      · linarith
      · exact h0
    rw [max_eq_left (by linarith), max_eq_right (by linarith)]
    exact ⟨by linarith, hπm0⟩
  · rcases le_total (p₀ + α * Δ) pMax with hy_hi | hy_hi
    · rw [max_eq_left hy_lo, min_eq_left hy_hi] at heq
      have hπp0 : πPlus = 0 := by
        rcases mul_eq_zero.mp hprod with h0 | h0
        · exact h0
        · linarith
      rw [max_eq_right (by linarith), max_eq_right (by linarith)]
      exact ⟨hπp0, by linarith⟩
    · rw [max_eq_left hy_lo, min_eq_right hy_hi] at heq
      have hπp0 : πPlus = 0 := by
        rcases mul_eq_zero.mp hprod with h0 | h0
        · exact h0
        · linarith
      rw [max_eq_right (by linarith), max_eq_left (by linarith)]
      exact ⟨hπp0, by linarith⟩

/-- Sharpness of `pMin < pMax` for multiplier uniqueness: when `pMin = pMax`, distinct nonnegative
multiplier pairs `(πPlus, πMinus)` satisfy `IsDroopComplementarityScalar`. -/
theorem exists_nonunique_droop_multipliers_of_eq_bounds (p₀ α Δ pBar : ℝ) :
    ∃ (πPlus₁ πMinus₁ πPlus₂ πMinus₂ : ℝ),
      (πPlus₁, πMinus₁) ≠ (πPlus₂, πMinus₂) ∧
      IsDroopComplementarityScalar p₀ α Δ pBar pBar pBar πPlus₁ πMinus₁ ∧
      IsDroopComplementarityScalar p₀ α Δ pBar pBar pBar πPlus₂ πMinus₂ := by
  have ⟨π₁, μ₁, h₁⟩ := (exists_isDroopComplementarityScalar_iff (p₀ := p₀) (α := α) (Δ := Δ)
    (pMin := pBar) (pMax := pBar) (p := pBar) le_rfl).mpr (by
      rw [agcClipScalar_apply]; rcases le_total (p₀ + α * Δ) pBar with h | h
      · rw [max_eq_right h, min_self]
      · rw [max_eq_left h, min_eq_right h])
  refine ⟨π₁, μ₁, π₁ + 1, μ₁ + 1, by simp, h₁, ?_⟩
  rcases h₁ with ⟨heq, ⟨hμ, _, _⟩, ⟨hπ, _, _⟩⟩
  exact ⟨by linarith, ⟨by linarith, by linarith, by ring⟩, ⟨by linarith, by linarith, by ring⟩⟩

@[simp, grind =] theorem isDroopComplementarity_iff_forall {GIdx : Type*}
    (p₀ α : GIdx → ℝ) (Δ : ℝ) (pMin pMax p πPlus πMinus : GIdx → ℝ) :
    IsDroopComplementarity p₀ α Δ pMin pMax p πPlus πMinus ↔
      ∀ g, IsDroopComplementarityScalar (p₀ g) (α g) Δ (pMin g) (pMax g) (p g)
        (πPlus g) (πMinus g) := by
  rw [isDroopComplementarity_def]
  constructor
  · rintro ⟨heq, hM, hP⟩ g; exact ⟨heq g, hM g, hP g⟩
  · intro h; exact ⟨fun g ↦ (h g).1, fun g ↦ (h g).2.1, fun g ↦ (h g).2.2⟩

/-- Exact vector equivalence between `p = agcClip p₀ α Δ pMin pMax` and existence of
`(πPlus, πMinus)` satisfying `IsDroopComplementarity` whenever `pMin ≤ pMax`. -/
theorem exists_isDroopComplementarity_iff {GIdx : Type*}
    {p₀ α pMin pMax p : GIdx → ℝ} {Δ : ℝ} (hbd : pMin ≤ pMax) :
    (∃ πPlus πMinus : GIdx → ℝ, IsDroopComplementarity p₀ α Δ pMin pMax p πPlus πMinus) ↔
      p = agcClip p₀ α Δ pMin pMax := by
  constructor
  · rintro ⟨πPlus, πMinus, h⟩
    ext g
    exact (exists_isDroopComplementarityScalar_iff (hbd g)).mp
      ⟨πPlus g, πMinus g, (isDroopComplementarity_iff_forall ..).mp h g⟩
  · intro hp
    have hex : ∀ g, ∃ z : ℝ × ℝ,
        IsDroopComplementarityScalar (p₀ g) (α g) Δ (pMin g) (pMax g) (p g) z.1 z.2 := fun g ↦ by
      obtain ⟨a, b, hab⟩ := (exists_isDroopComplementarityScalar_iff (hbd g)).mpr
        (congr_fun hp g)
      exact ⟨(a, b), hab⟩
    choose z hz using hex
    exact ⟨fun g ↦ (z g).1, fun g ↦ (z g).2,
      (isDroopComplementarity_iff_forall ..).mpr hz⟩

end DroopControl

/-! ### 3. PV/PQ Voltage Control Switching Complementarity -/

section PVPQControl

/-- Scalar PV/PQ bus voltage switching complementarity condition:
`νPlus - νMinus = v - v₀`, `Complements νMinus (qMax - q)`, and `Complements νPlus (q - qMin)`. -/
def IsPVPQComplementarityScalar (v₀ qMin qMax v q νPlus νMinus : ℝ) : Prop :=
  νPlus - νMinus = v - v₀ ∧
    Complements νMinus (qMax - q) ∧
    Complements νPlus (q - qMin)

/-- Definitional unfolding of `SCOPF.IsPVPQComplementarityScalar`. -/
theorem isPVPQComplementarityScalar_def (v₀ qMin qMax v q νPlus νMinus : ℝ) :
    IsPVPQComplementarityScalar v₀ qMin qMax v q νPlus νMinus =
      (νPlus - νMinus = v - v₀ ∧
        Complements νMinus (qMax - q) ∧ Complements νPlus (q - qMin)) := rfl

@[simp, grind =] theorem isPVPQComplementarityScalar_iff
    (v₀ qMin qMax v q νPlus νMinus : ℝ) :
    IsPVPQComplementarityScalar v₀ qMin qMax v q νPlus νMinus ↔
      νPlus - νMinus = v - v₀ ∧
        Complements νMinus (qMax - q) ∧ Complements νPlus (q - qMin) := Iff.rfl

/-- Physical PV/PQ switching trichotomy: reactive power stays within `[qMin, qMax]` and either
nominal PV voltage `v = v₀` holds, or `v < v₀` with `q = qMax`, or `v₀ < v` with `q = qMin`. -/
theorem IsPVPQComplementarityScalar.regime_cases
    {v₀ qMin qMax v q νPlus νMinus : ℝ}
    (h : IsPVPQComplementarityScalar v₀ qMin qMax v q νPlus νMinus) :
    q ∈ Set.Icc qMin qMax ∧
      (v = v₀ ∨ (v < v₀ ∧ q = qMax) ∨ (v₀ < v ∧ q = qMin)) := by
  rcases h with ⟨heq, ⟨hνm, hup, hmul_m⟩, ⟨hνp, hlo, hmul_p⟩⟩
  refine ⟨⟨by linarith, by linarith⟩, ?_⟩
  rcases lt_trichotomy v v₀ with hlt | hEq | hgt
  · right; left
    have hνm_pos : 0 < νMinus := by linarith
    have h0 := (mul_eq_zero.mp hmul_m).resolve_left hνm_pos.ne'
    exact ⟨hlt, by linarith⟩
  · exact Or.inl hEq
  · right; right
    have hνp_pos : 0 < νPlus := by linarith
    have h0 := (mul_eq_zero.mp hmul_p).resolve_left hνp_pos.ne'
    exact ⟨hgt, by linarith⟩

/-- When `qMin < q < qMax`, PV/PQ switching enforces `v = v₀` and `νPlus = νMinus = 0`. -/
theorem IsPVPQComplementarityScalar.eq_of_strict_interior
    {v₀ qMin qMax v q νPlus νMinus : ℝ}
    (h : IsPVPQComplementarityScalar v₀ qMin qMax v q νPlus νMinus)
    (hlo : qMin < q) (hhi : q < qMax) :
    v = v₀ ∧ νPlus = 0 ∧ νMinus = 0 := by
  rcases h with ⟨heq, hM, hP⟩
  have hνm0 : νMinus = 0 := hM.left_eq_zero_of_pos (sub_pos.mpr hhi)
  have hνp0 : νPlus = 0 := hP.left_eq_zero_of_pos (sub_pos.mpr hlo)
  exact ⟨by linarith, hνp0, hνm0⟩

/-- Exact scalar bidirectional equivalence between `IsPVPQComplementarityScalar` and the three
physical PV/PQ voltage-reactive regimes whenever `qMin ≤ qMax`. -/
theorem exists_isPVPQComplementarityScalar_iff {v₀ qMin qMax v q : ℝ} (hbd : qMin ≤ qMax) :
    (∃ νPlus νMinus : ℝ, IsPVPQComplementarityScalar v₀ qMin qMax v q νPlus νMinus) ↔
      q ∈ Set.Icc qMin qMax ∧
        (v = v₀ ∨ (v < v₀ ∧ q = qMax) ∨ (v₀ < v ∧ q = qMin)) := by
  constructor
  · rintro ⟨νPlus, νMinus, h⟩; exact h.regime_cases
  · rintro ⟨⟨hq1, hq2⟩, hreg⟩
    rcases hreg with rfl | ⟨hlt, rfl⟩ | ⟨hgt, rfl⟩
    · exact ⟨0, 0, by ring, ⟨le_rfl, sub_nonneg.mpr hq2, zero_mul _⟩,
        ⟨le_rfl, sub_nonneg.mpr hq1, zero_mul _⟩⟩
    · exact ⟨0, v₀ - v, by ring, ⟨by linarith, by linarith, by ring⟩,
        ⟨le_rfl, sub_nonneg.mpr hbd, zero_mul _⟩⟩
    · exact ⟨v - v₀, 0, by ring, ⟨le_rfl, sub_nonneg.mpr hbd, zero_mul _⟩,
        ⟨by linarith, by linarith, by ring⟩⟩

@[simp, grind =] theorem isPVPQComplementarity_iff_forall {PVIdx : Type*}
    (v₀ qMin qMax v q νPlus νMinus : PVIdx → ℝ) :
    IsPVPQComplementarity v₀ qMin qMax v q νPlus νMinus ↔
      ∀ b, IsPVPQComplementarityScalar (v₀ b) (qMin b) (qMax b) (v b) (q b)
        (νPlus b) (νMinus b) := by
  rw [isPVPQComplementarity_def]
  constructor
  · rintro ⟨heq, hM, hP⟩ b; exact ⟨heq b, hM b, hP b⟩
  · intro h; exact ⟨fun b ↦ (h b).1, fun b ↦ (h b).2.1, fun b ↦ (h b).2.2⟩

/-- Exact vector equivalence between existence of `(νPlus, νMinus)` satisfying
`IsPVPQComplementarity` and componentwise satisfaction of the PV/PQ switching trichotomy whenever
`qMin ≤ qMax`. -/
theorem exists_isPVPQComplementarity_iff {PVIdx : Type*}
    {v₀ qMin qMax v q : PVIdx → ℝ} (hbd : qMin ≤ qMax) :
    (∃ νPlus νMinus : PVIdx → ℝ, IsPVPQComplementarity v₀ qMin qMax v q νPlus νMinus) ↔
      ∀ b, q b ∈ Set.Icc (qMin b) (qMax b) ∧
        (v b = v₀ b ∨ (v b < v₀ b ∧ q b = qMax b) ∨ (v₀ b < v b ∧ q b = qMin b)) := by
  constructor
  · rintro ⟨νPlus, νMinus, h⟩ b
    exact ((isPVPQComplementarity_iff_forall ..).mp h b).regime_cases
  · intro h
    have hex : ∀ b, ∃ z : ℝ × ℝ,
        IsPVPQComplementarityScalar (v₀ b) (qMin b) (qMax b) (v b) (q b) z.1 z.2 := fun b ↦ by
      obtain ⟨z1, z2, hz⟩ := (exists_isPVPQComplementarityScalar_iff (hbd b)).mpr (h b)
      exact ⟨(z1, z2), hz⟩
    choose z hz using hex
    exact ⟨fun b ↦ (z b).1, fun b ↦ (z b).2, (isPVPQComplementarity_iff_forall ..).mpr hz⟩

end PVPQControl

/-! ### 4. Coordinate-Space Corrective SCOPF and Slack Lifting to Vertical MPCC -/

namespace CoordProblem

section Basic

variable {ιX₀ ιU₀ ιXₖ ιUₖ KIdx Eq₀ Ineq₀ Eqₖ Ineqₖ Compₖ : Type*}

/-- Contingency `k` is feasible at base control `u₀` if a post-contingency recourse solution
`(xₖ, uₖ)` exists. -/
def IsContingencyFeasible (P : CoordProblem ιX₀ ιU₀ ιXₖ ιUₖ KIdx Eq₀ Ineq₀ Eqₖ Ineqₖ Compₖ)
    (k : KIdx) (u₀ : ιU₀ → ℝ) : Prop :=
  ∃ xₖ uₖ, P.IsContingencySol k u₀ xₖ uₖ

/-- Definitional unfolding of `CoordProblem.IsContingencyFeasible`. -/
theorem isContingencyFeasible_def
    (P : CoordProblem ιX₀ ιU₀ ιXₖ ιUₖ KIdx Eq₀ Ineq₀ Eqₖ Ineqₖ Compₖ)
    (k : KIdx) (u₀ : ιU₀ → ℝ) :
    P.IsContingencyFeasible k u₀ = ∃ xₖ uₖ, P.IsContingencySol k u₀ xₖ uₖ := rfl

@[simp, grind =] theorem isContingencyFeasible_iff
    (P : CoordProblem ιX₀ ιU₀ ιXₖ ιUₖ KIdx Eq₀ Ineq₀ Eqₖ Ineqₖ Compₖ)
    (k : KIdx) (u₀ : ιU₀ → ℝ) :
    P.IsContingencyFeasible k u₀ ↔ ∃ xₖ uₖ, P.IsContingencySol k u₀ xₖ uₖ := Iff.rfl

/-- A base-case pair `(x₀, u₀)` extends to a jointly feasible corrective SCOPF solution iff it is
base-feasible and every contingency screening problem is feasible at `u₀`. -/
theorem exists_recourse_isFeasible_iff
    (P : CoordProblem ιX₀ ιU₀ ιXₖ ιUₖ KIdx Eq₀ Ineq₀ Eqₖ Ineqₖ Compₖ)
    (x₀ : ιX₀ → ℝ) (u₀ : ιU₀ → ℝ) :
    (∃ (x : KIdx → ιXₖ → ℝ) (u : KIdx → ιUₖ → ℝ), P.IsFeasible x₀ u₀ x u) ↔
      P.IsBaseFeasible x₀ u₀ ∧ ∀ k, P.IsContingencyFeasible k u₀ := by
  constructor
  · rintro ⟨x, u, hbase, hcont⟩
    exact ⟨hbase, fun k ↦ ⟨x k, u k, hcont k⟩⟩
  · rintro ⟨hbase, hcont⟩
    have hex : ∀ k, ∃ xu : (ιXₖ → ℝ) × (ιUₖ → ℝ), P.IsContingencySol k u₀ xu.1 xu.2 := fun k ↦ by
      obtain ⟨xₖ, uₖ, h⟩ := hcont k
      exact ⟨(xₖ, uₖ), h⟩
    choose xu hxu using hex
    exact ⟨fun k ↦ (xu k).1, fun k ↦ (xu k).2, hbase, hxu⟩

/-- Contingency `k` is structurally infeasible if no base control `u₀` makes contingency `k`
feasible. -/
def IsStructurallyInfeasible (P : CoordProblem ιX₀ ιU₀ ιXₖ ιUₖ KIdx Eq₀ Ineq₀ Eqₖ Ineqₖ Compₖ)
    (k : KIdx) : Prop :=
  ∀ u₀, ¬ P.IsContingencyFeasible k u₀

/-- Definitional unfolding of `CoordProblem.IsStructurallyInfeasible`. -/
theorem isStructurallyInfeasible_def
    (P : CoordProblem ιX₀ ιU₀ ιXₖ ιUₖ KIdx Eq₀ Ineq₀ Eqₖ Ineqₖ Compₖ) (k : KIdx) :
    P.IsStructurallyInfeasible k = ∀ u₀, ¬ P.IsContingencyFeasible k u₀ := rfl

/-- Contingencies `k` and `l` are conflicting if no single base control `u₀` makes both
contingencies simultaneously feasible. -/
def AreConflictingContingencies
    (P : CoordProblem ιX₀ ιU₀ ιXₖ ιUₖ KIdx Eq₀ Ineq₀ Eqₖ Ineqₖ Compₖ) (k l : KIdx) : Prop :=
  ∀ u₀, ¬ (P.IsContingencyFeasible k u₀ ∧ P.IsContingencyFeasible l u₀)

/-- Definitional unfolding of `CoordProblem.AreConflictingContingencies`. -/
theorem areConflictingContingencies_def
    (P : CoordProblem ιX₀ ιU₀ ιXₖ ιUₖ KIdx Eq₀ Ineq₀ Eqₖ Ineqₖ Compₖ) (k l : KIdx) :
    P.AreConflictingContingencies k l =
      ∀ u₀, ¬ (P.IsContingencyFeasible k u₀ ∧ P.IsContingencyFeasible l u₀) := rfl

/-- Any structurally infeasible contingency renders the full corrective SCOPF infeasible. -/
theorem not_exists_isFeasible_of_structurallyInfeasible
    (P : CoordProblem ιX₀ ιU₀ ιXₖ ιUₖ KIdx Eq₀ Ineq₀ Eqₖ Ineqₖ Compₖ) {k : KIdx}
    (hk : P.IsStructurallyInfeasible k) :
    ¬ ∃ x₀ u₀ x u, P.IsFeasible x₀ u₀ x u := by
  rintro ⟨x₀, u₀, x, u, _, hcont⟩
  exact hk u₀ ⟨x k, u k, hcont k⟩

/-- Any pair of conflicting contingencies renders the full corrective SCOPF infeasible. -/
theorem not_exists_isFeasible_of_conflicting
    (P : CoordProblem ιX₀ ιU₀ ιXₖ ιUₖ KIdx Eq₀ Ineq₀ Eqₖ Ineqₖ Compₖ) {k l : KIdx}
    (hkl : P.AreConflictingContingencies k l) :
    ¬ ∃ x₀ u₀ x u, P.IsFeasible x₀ u₀ x u := by
  rintro ⟨x₀, u₀, x, u, _, hcont⟩
  exact hkl u₀ ⟨⟨x k, u k, hcont k⟩, ⟨x l, u l, hcont l⟩⟩

end Basic

section VerticalLifting

variable {ιX₀ ιU₀ ιXₖ ιUₖ KIdx Eq₀ Ineq₀ Eqₖ Ineqₖ Compₖ : Type*}

/-- Nonnegative `w₀` index type for slack-variable vertical MPCC reformulation:
splits unconstrained primal coordinates `(x₀, u₀, x, u)` into positive and negative parts
`z = z⁺ - z⁻` (`z⁺, z⁻ ≥ 0`) and appends nonnegative inequality slacks `s₀ ≥ 0`, `sₖ ≥ 0`. -/
abbrev LiftW0Idx (ιX₀ ιU₀ ιXₖ ιUₖ KIdx Ineq₀ Ineqₖ : Type*) :=
  ((ιX₀ ⊕ ιX₀) ⊕ (ιU₀ ⊕ ιU₀) ⊕ (KIdx × (ιXₖ ⊕ ιXₖ)) ⊕ (KIdx × (ιUₖ ⊕ ιUₖ))) ⊕
    (Ineq₀ ⊕ (KIdx × Ineqₖ))

/-- Equality constraint index type for the lifted vertical MPCC:
base equalities `g₀ = 0`, base slack equalities `h₀ + s₀ = 0`, contingency equalities `gₖ = 0`,
contingency slack equalities `hₖ + sₖ = 0`, and vertical complementarity slack equalities
`G(xₖ, uₖ) - w₁ = 0` and `H(xₖ, uₖ) - w₂ = 0`. -/
abbrev LiftEqIdx (KIdx Eq₀ Ineq₀ Eqₖ Ineqₖ Compₖ : Type*) :=
  Eq₀ ⊕ Ineq₀ ⊕ (KIdx × Eqₖ) ⊕ (KIdx × Ineqₖ) ⊕ (KIdx × Compₖ) ⊕ (KIdx × Compₖ)

/-- Reconstruct `x₀` from `w₀` via `x₀⁺ - x₀⁻`. -/
def projX0 (w : MPCC.VarSpace (LiftW0Idx ιX₀ ιU₀ ιXₖ ιUₖ KIdx Ineq₀ Ineqₖ) (KIdx × Compₖ)) :
    ιX₀ → ℝ :=
  fun i ↦ MPCC.vecW0 w (.inl (.inl (.inl i))) - MPCC.vecW0 w (.inl (.inl (.inr i)))

/-- Reconstruct `u₀` from `w₀` via `u₀⁺ - u₀⁻`. -/
def projU0 (w : MPCC.VarSpace (LiftW0Idx ιX₀ ιU₀ ιXₖ ιUₖ KIdx Ineq₀ Ineqₖ) (KIdx × Compₖ)) :
    ιU₀ → ℝ :=
  fun i ↦ MPCC.vecW0 w (.inl (.inr (.inl (.inl i)))) -
    MPCC.vecW0 w (.inl (.inr (.inl (.inr i))))

/-- Reconstruct `xₖ` from `w₀` via `xₖ⁺ - xₖ⁻`. -/
def projXk (w : MPCC.VarSpace (LiftW0Idx ιX₀ ιU₀ ιXₖ ιUₖ KIdx Ineq₀ Ineqₖ) (KIdx × Compₖ))
    (k : KIdx) : ιXₖ → ℝ :=
  fun i ↦ MPCC.vecW0 w (.inl (.inr (.inr (.inl (k, .inl i))))) -
    MPCC.vecW0 w (.inl (.inr (.inr (.inl (k, .inr i)))))

/-- Reconstruct `uₖ` from `w₀` via `uₖ⁺ - uₖ⁻`. -/
def projUk (w : MPCC.VarSpace (LiftW0Idx ιX₀ ιU₀ ιXₖ ιUₖ KIdx Ineq₀ Ineqₖ) (KIdx × Compₖ))
    (k : KIdx) : ιUₖ → ℝ :=
  fun i ↦ MPCC.vecW0 w (.inl (.inr (.inr (.inr (k, .inl i))))) -
    MPCC.vecW0 w (.inl (.inr (.inr (.inr (k, .inr i)))))

/-- Canonical slack-variable reformulation of `P : CoordProblem ...` as a vertical MPCC
`MPCC.VerticalMPCC` over `MPCC.VarSpace`. -/
def toVerticalMPCC (P : CoordProblem ιX₀ ιU₀ ιXₖ ιUₖ KIdx Eq₀ Ineq₀ Eqₖ Ineqₖ Compₖ) :
    MPCC.VerticalMPCC (LiftW0Idx ιX₀ ιU₀ ιXₖ ιUₖ KIdx Ineq₀ Ineqₖ) (KIdx × Compₖ)
      (LiftEqIdx KIdx Eq₀ Ineq₀ Eqₖ Ineqₖ Compₖ) where
  obj w := P.obj (projX0 w) (projU0 w)
  eqCon
    | .inl i => fun w ↦ P.baseEq (projX0 w) (projU0 w) i
    | .inr (.inl j) => fun w ↦
        P.baseIneq (projX0 w) (projU0 w) j + MPCC.vecW0 w (.inr (.inl j))
    | .inr (.inr (.inl (k, i))) => fun w ↦
        P.contEq k (projU0 w) (projXk w k) (projUk w k) i
    | .inr (.inr (.inr (.inl (k, j)))) => fun w ↦
        P.contIneq k (projXk w k) (projUk w k) j + MPCC.vecW0 w (.inr (.inr (k, j)))
    | .inr (.inr (.inr (.inr (.inl (k, c))))) => fun w ↦
        P.compG (projXk w k) (projUk w k) c - MPCC.vecW1 w (k, c)
    | .inr (.inr (.inr (.inr (.inr (k, c))))) => fun w ↦
        P.compH (projXk w k) (projUk w k) c - MPCC.vecW2 w (k, c)

/-- Lift any `(x₀, u₀, x, u)` into `MPCC.VarSpace` using positive/negative parts `max z 0`,
`max (-z) 0`, inequality slacks `-h₀`, `-hₖ`, and vertical complementarity slacks `(G, H)`. -/
def liftToVarSpace (P : CoordProblem ιX₀ ιU₀ ιXₖ ιUₖ KIdx Eq₀ Ineq₀ Eqₖ Ineqₖ Compₖ)
    (x₀ : ιX₀ → ℝ) (u₀ : ιU₀ → ℝ) (x : KIdx → ιXₖ → ℝ) (u : KIdx → ιUₖ → ℝ) :
    MPCC.VarSpace (LiftW0Idx ιX₀ ιU₀ ιXₖ ιUₖ KIdx Ineq₀ Ineqₖ) (KIdx × Compₖ) :=
  MPCC.mkVar
    (fun idx ↦ match idx with
      | .inl (.inl (.inl i)) => max (x₀ i) 0
      | .inl (.inl (.inr i)) => max (-x₀ i) 0
      | .inl (.inr (.inl (.inl i))) => max (u₀ i) 0
      | .inl (.inr (.inl (.inr i))) => max (-u₀ i) 0
      | .inl (.inr (.inr (.inl (k, .inl i)))) => max (x k i) 0
      | .inl (.inr (.inr (.inl (k, .inr i)))) => max (-x k i) 0
      | .inl (.inr (.inr (.inr (k, .inl i)))) => max (u k i) 0
      | .inl (.inr (.inr (.inr (k, .inr i)))) => max (-u k i) 0
      | .inr (.inl j) => -P.baseIneq x₀ u₀ j
      | .inr (.inr (k, j)) => -P.contIneq k (x k) (u k) j)
    (fun kc ↦ P.compG (x kc.1) (u kc.1) kc.2)
    (fun kc ↦ P.compH (x kc.1) (u kc.1) kc.2)

private lemma max_pos_sub_max_neg (a : ℝ) : max a 0 - max (-a) 0 = a := by
  rcases le_total 0 a with h | h
  · rw [max_eq_left h, max_eq_right (by linarith)]; ring
  · rw [max_eq_right h, max_eq_left (by linarith)]; ring

@[simp] theorem projX0_liftToVarSpace
    (P : CoordProblem ιX₀ ιU₀ ιXₖ ιUₖ KIdx Eq₀ Ineq₀ Eqₖ Ineqₖ Compₖ)
    (x₀ : ιX₀ → ℝ) (u₀ : ιU₀ → ℝ) (x : KIdx → ιXₖ → ℝ) (u : KIdx → ιUₖ → ℝ) :
    projX0 (P.liftToVarSpace x₀ u₀ x u) = x₀ :=
  funext fun i ↦ max_pos_sub_max_neg (x₀ i)

@[simp] theorem projU0_liftToVarSpace
    (P : CoordProblem ιX₀ ιU₀ ιXₖ ιUₖ KIdx Eq₀ Ineq₀ Eqₖ Ineqₖ Compₖ)
    (x₀ : ιX₀ → ℝ) (u₀ : ιU₀ → ℝ) (x : KIdx → ιXₖ → ℝ) (u : KIdx → ιUₖ → ℝ) :
    projU0 (P.liftToVarSpace x₀ u₀ x u) = u₀ :=
  funext fun i ↦ max_pos_sub_max_neg (u₀ i)

@[simp] theorem projXk_liftToVarSpace
    (P : CoordProblem ιX₀ ιU₀ ιXₖ ιUₖ KIdx Eq₀ Ineq₀ Eqₖ Ineqₖ Compₖ)
    (x₀ : ιX₀ → ℝ) (u₀ : ιU₀ → ℝ) (x : KIdx → ιXₖ → ℝ) (u : KIdx → ιUₖ → ℝ) (k : KIdx) :
    projXk (P.liftToVarSpace x₀ u₀ x u) k = x k :=
  funext fun i ↦ max_pos_sub_max_neg (x k i)

@[simp] theorem projUk_liftToVarSpace
    (P : CoordProblem ιX₀ ιU₀ ιXₖ ιUₖ KIdx Eq₀ Ineq₀ Eqₖ Ineqₖ Compₖ)
    (x₀ : ιX₀ → ℝ) (u₀ : ιU₀ → ℝ) (x : KIdx → ιXₖ → ℝ) (u : KIdx → ιUₖ → ℝ) (k : KIdx) :
    projUk (P.liftToVarSpace x₀ u₀ x u) k = u k :=
  funext fun i ↦ max_pos_sub_max_neg (u k i)

/-- Every vertically feasible `w` for `P.toVerticalMPCC` projects to a feasible corrective SCOPF
solution `(projX0 w, projU0 w, projXk w, projUk w)` with the same objective value. -/
theorem isFeasible_proj_of_toVerticalMPCC
    (P : CoordProblem ιX₀ ιU₀ ιXₖ ιUₖ KIdx Eq₀ Ineq₀ Eqₖ Ineqₖ Compₖ)
    {w : MPCC.VarSpace (LiftW0Idx ιX₀ ιU₀ ιXₖ ιUₖ KIdx Ineq₀ Ineqₖ) (KIdx × Compₖ)}
    (heq : ∀ idx, P.toVerticalMPCC.eqCon idx w = 0)
    (hw0 : ∀ j, 0 ≤ MPCC.vecW0 w j)
    (hcomp : VecComplements (MPCC.vecW1 w) (MPCC.vecW2 w)) :
    P.IsFeasible (projX0 w) (projU0 w) (projXk w) (projUk w) ∧
      P.toVerticalMPCC.obj w = P.obj (projX0 w) (projU0 w) := by
  refine ⟨⟨⟨fun i ↦ heq (.inl i), fun j ↦ ?_⟩, fun k ↦ ⟨fun i ↦ heq (.inr (.inr (.inl (k, i)))),
    fun j ↦ ?_, fun c ↦ ?_⟩⟩, rfl⟩
  · have hj : P.baseIneq (projX0 w) (projU0 w) j + MPCC.vecW0 w (.inr (.inl j)) = 0 :=
      heq (.inr (.inl j))
    have hs := hw0 (.inr (.inl j))
    linarith
  · have hj : P.contIneq k (projXk w k) (projUk w k) j + MPCC.vecW0 w (.inr (.inr (k, j))) = 0 :=
      heq (.inr (.inr (.inr (.inl (k, j)))))
    have hs := hw0 (.inr (.inr (k, j)))
    linarith
  · have hG : P.compG (projXk w k) (projUk w k) c - MPCC.vecW1 w (k, c) = 0 :=
      heq (.inr (.inr (.inr (.inr (.inl (k, c))))))
    have hH : P.compH (projXk w k) (projUk w k) c - MPCC.vecW2 w (k, c) = 0 :=
      heq (.inr (.inr (.inr (.inr (.inr (k, c))))))
    rw [sub_eq_zero.mp hG, sub_eq_zero.mp hH]
    exact hcomp (k, c)

/-- Conversely, every feasible `(x₀, u₀, x, u)` of `P` lifts via `P.liftToVarSpace` to a feasible
point of `P.toVerticalMPCC` with identical objective value. -/
theorem isFeasible_liftToVarSpace
    (P : CoordProblem ιX₀ ιU₀ ιXₖ ιUₖ KIdx Eq₀ Ineq₀ Eqₖ Ineqₖ Compₖ)
    {x₀ : ιX₀ → ℝ} {u₀ : ιU₀ → ℝ} {x : KIdx → ιXₖ → ℝ} {u : KIdx → ιUₖ → ℝ}
    (hfeas : P.IsFeasible x₀ u₀ x u) :
    let w := P.liftToVarSpace x₀ u₀ x u
    (∀ idx, P.toVerticalMPCC.eqCon idx w = 0) ∧
      (∀ j, 0 ≤ MPCC.vecW0 w j) ∧
      VecComplements (MPCC.vecW1 w) (MPCC.vecW2 w) ∧
      P.toVerticalMPCC.obj w = P.obj x₀ u₀ := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro (i | j | ⟨k, i⟩ | ⟨k, j⟩ | ⟨k, c⟩ | ⟨k, c⟩)
    · simpa [toVerticalMPCC] using hfeas.1.1 i
    · change P.baseIneq (projX0 (P.liftToVarSpace x₀ u₀ x u))
        (projU0 (P.liftToVarSpace x₀ u₀ x u)) j + (-P.baseIneq x₀ u₀ j) = 0
      simp
    · simpa [toVerticalMPCC] using (hfeas.2 k).1 i
    · change P.contIneq k (projXk (P.liftToVarSpace x₀ u₀ x u) k)
        (projUk (P.liftToVarSpace x₀ u₀ x u) k) j + (-P.contIneq k (x k) (u k) j) = 0
      simp
    · change P.compG (projXk (P.liftToVarSpace x₀ u₀ x u) k)
        (projUk (P.liftToVarSpace x₀ u₀ x u) k) c - P.compG (x k) (u k) c = 0
      simp
    · change P.compH (projXk (P.liftToVarSpace x₀ u₀ x u) k)
        (projUk (P.liftToVarSpace x₀ u₀ x u) k) c - P.compH (x k) (u k) c = 0
      simp
  · rintro (((i | i) | (i | i) | ⟨k, i | i⟩ | ⟨k, i | i⟩) | (j | ⟨k, j⟩)) <;>
      simp only [liftToVarSpace, MPCC.vecW0_mkVar]
    all_goals first
      | exact le_max_right _ _ | linarith [hfeas.1.2 j] | linarith [(hfeas.2 k).2.1 j]
  · exact fun ⟨k, c⟩ ↦ (hfeas.2 k).2.2 c
  · simp [toVerticalMPCC]

/-- **Exact feasibility equivalence between corrective SCOPF and its slack-lifted vertical
MPCC**. -/
theorem exists_isFeasible_toVerticalMPCC_iff
    (P : CoordProblem ιX₀ ιU₀ ιXₖ ιUₖ KIdx Eq₀ Ineq₀ Eqₖ Ineqₖ Compₖ) :
    (∃ x₀ u₀ x u, P.IsFeasible x₀ u₀ x u) ↔
      ∃ w, (∀ idx, P.toVerticalMPCC.eqCon idx w = 0) ∧
        (∀ j, 0 ≤ MPCC.vecW0 w j) ∧
        VecComplements (MPCC.vecW1 w) (MPCC.vecW2 w) := by
  constructor
  · rintro ⟨x₀, u₀, x, u, hfeas⟩
    obtain ⟨heq, hw0, hcomp, _⟩ := P.isFeasible_liftToVarSpace hfeas
    exact ⟨P.liftToVarSpace x₀ u₀ x u, heq, hw0, hcomp⟩
  · rintro ⟨w, heq, hw0, hcomp⟩
    exact ⟨projX0 w, projU0 w, projXk w, projUk w,
      (P.isFeasible_proj_of_toVerticalMPCC heq hw0 hcomp).1⟩

/-- **Exact global-minimizer equivalence between corrective SCOPF and its slack-lifted vertical
MPCC**. -/
theorem isMin_toVerticalMPCC_iff
    (P : CoordProblem ιX₀ ιU₀ ιXₖ ιUₖ KIdx Eq₀ Ineq₀ Eqₖ Ineqₖ Compₖ)
    (x₀ : ιX₀ → ℝ) (u₀ : ιU₀ → ℝ) (x : KIdx → ιXₖ → ℝ) (u : KIdx → ιUₖ → ℝ) :
    (P.IsFeasible x₀ u₀ x u ∧
      ∀ x₀' u₀' x' u', P.IsFeasible x₀' u₀' x' u' → P.obj x₀ u₀ ≤ P.obj x₀' u₀') ↔
    ((∀ idx, P.toVerticalMPCC.eqCon idx (P.liftToVarSpace x₀ u₀ x u) = 0) ∧
      (∀ j, 0 ≤ MPCC.vecW0 (P.liftToVarSpace x₀ u₀ x u) j) ∧
      VecComplements (MPCC.vecW1 (P.liftToVarSpace x₀ u₀ x u))
        (MPCC.vecW2 (P.liftToVarSpace x₀ u₀ x u)) ∧
      ∀ w', (∀ idx, P.toVerticalMPCC.eqCon idx w' = 0) →
        (∀ j, 0 ≤ MPCC.vecW0 w' j) →
        VecComplements (MPCC.vecW1 w') (MPCC.vecW2 w') →
        P.toVerticalMPCC.obj (P.liftToVarSpace x₀ u₀ x u) ≤ P.toVerticalMPCC.obj w') := by
  constructor
  · rintro ⟨hfeas, hmin⟩
    obtain ⟨heq, hw0, hcomp, hobj⟩ := P.isFeasible_liftToVarSpace hfeas
    refine ⟨heq, hw0, hcomp, fun w' heq' hw0' hcomp' ↦ ?_⟩
    obtain ⟨hfeas', hobj'⟩ := P.isFeasible_proj_of_toVerticalMPCC heq' hw0' hcomp'
    rw [hobj, hobj']
    exact hmin _ _ _ _ hfeas'
  · rintro ⟨heq, hw0, hcomp, hmin⟩
    obtain ⟨hfeas_proj, _⟩ := P.isFeasible_proj_of_toVerticalMPCC heq hw0 hcomp
    rw [projX0_liftToVarSpace, projU0_liftToVarSpace,
      show projXk (P.liftToVarSpace x₀ u₀ x u) = x from funext (P.projXk_liftToVarSpace x₀ u₀ x u),
      show projUk (P.liftToVarSpace x₀ u₀ x u) = u from funext (P.projUk_liftToVarSpace x₀ u₀ x u)]
      at hfeas_proj
    refine ⟨hfeas_proj, fun x₀' u₀' x' u' hfeas' ↦ ?_⟩
    obtain ⟨heq', hw0', hcomp', _⟩ := P.isFeasible_liftToVarSpace hfeas'
    have hle := hmin (P.liftToVarSpace x₀' u₀' x' u') heq' hw0' hcomp'
    simpa [toVerticalMPCC] using hle

private lemma continuous_varCoord
    (idx : MPCC.VarIdx (LiftW0Idx ιX₀ ιU₀ ιXₖ ιUₖ KIdx Ineq₀ Ineqₖ) (KIdx × Compₖ)) :
    Continuous (fun w :
      MPCC.VarSpace (LiftW0Idx ιX₀ ιU₀ ιXₖ ιUₖ KIdx Ineq₀ Ineqₖ) (KIdx × Compₖ) ↦ w idx) :=
  PiLp.continuous_apply 2
    (fun _ : MPCC.VarIdx (LiftW0Idx ιX₀ ιU₀ ιXₖ ιUₖ KIdx Ineq₀ Ineqₖ) (KIdx × Compₖ) ↦ ℝ) idx

/-- Continuity of the coordinate projection `projX0` on `MPCC.VarSpace`. -/
theorem continuous_projX0 :
    Continuous (projX0 (ιX₀ := ιX₀) (ιU₀ := ιU₀) (ιXₖ := ιXₖ) (ιUₖ := ιUₖ)
      (KIdx := KIdx) (Ineq₀ := Ineq₀) (Ineqₖ := Ineqₖ) (Compₖ := Compₖ)) :=
  continuous_pi fun i ↦ (continuous_varCoord (.inl (.inl (.inl (.inl i))))).sub
    (continuous_varCoord (.inl (.inl (.inl (.inr i)))))

/-- Continuity of the coordinate projection `projU0` on `MPCC.VarSpace`. -/
theorem continuous_projU0 :
    Continuous (projU0 (ιX₀ := ιX₀) (ιU₀ := ιU₀) (ιXₖ := ιXₖ) (ιUₖ := ιUₖ)
      (KIdx := KIdx) (Ineq₀ := Ineq₀) (Ineqₖ := Ineqₖ) (Compₖ := Compₖ)) :=
  continuous_pi fun i ↦ (continuous_varCoord (.inl (.inl (.inr (.inl (.inl i)))))).sub
    (continuous_varCoord (.inl (.inl (.inr (.inl (.inr i))))))

/-- Continuity of the coordinate projection `projXk` on `MPCC.VarSpace`. -/
theorem continuous_projXk :
    Continuous (projXk (ιX₀ := ιX₀) (ιU₀ := ιU₀) (ιXₖ := ιXₖ) (ιUₖ := ιUₖ)
      (KIdx := KIdx) (Ineq₀ := Ineq₀) (Ineqₖ := Ineqₖ) (Compₖ := Compₖ)) :=
  continuous_pi fun k ↦ continuous_pi fun i ↦
    (continuous_varCoord (.inl (.inl (.inr (.inr (.inl (k, .inl i))))))).sub
      (continuous_varCoord (.inl (.inl (.inr (.inr (.inl (k, .inr i)))))))

/-- Continuity of the coordinate projection `projUk` on `MPCC.VarSpace`. -/
theorem continuous_projUk :
    Continuous (projUk (ιX₀ := ιX₀) (ιU₀ := ιU₀) (ιXₖ := ιXₖ) (ιUₖ := ιUₖ)
      (KIdx := KIdx) (Ineq₀ := Ineq₀) (Ineqₖ := Ineqₖ) (Compₖ := Compₖ)) :=
  continuous_pi fun k ↦ continuous_pi fun i ↦
    (continuous_varCoord (.inl (.inl (.inr (.inr (.inr (k, .inl i))))))).sub
      (continuous_varCoord (.inl (.inl (.inr (.inr (.inr (k, .inr i)))))))

/-- Pointwise continuity of `P.liftToVarSpace` at `(x₀, u₀, x, u)` when `P.baseIneq`,
`P.contIneq`, `P.compG`, and `P.compH` are continuous at `(x₀, u₀)` and `(x k, u k)`. -/
theorem continuousAt_liftToVarSpace
    (P : CoordProblem ιX₀ ιU₀ ιXₖ ιUₖ KIdx Eq₀ Ineq₀ Eqₖ Ineqₖ Compₖ)
    (x₀ : ιX₀ → ℝ) (u₀ : ιU₀ → ℝ) (x : KIdx → ιXₖ → ℝ) (u : KIdx → ιUₖ → ℝ)
    (hbaseIneq : ∀ j, ContinuousAt
      (fun p : (ιX₀ → ℝ) × (ιU₀ → ℝ) ↦ P.baseIneq p.1 p.2 j) (x₀, u₀))
    (hcontIneq : ∀ k j, ContinuousAt
      (fun p : (ιXₖ → ℝ) × (ιUₖ → ℝ) ↦ P.contIneq k p.1 p.2 j) (x k, u k))
    (hcompG : ∀ k c, ContinuousAt
      (fun p : (ιXₖ → ℝ) × (ιUₖ → ℝ) ↦ P.compG p.1 p.2 c) (x k, u k))
    (hcompH : ∀ k c, ContinuousAt
      (fun p : (ιXₖ → ℝ) × (ιUₖ → ℝ) ↦ P.compH p.1 p.2 c) (x k, u k)) :
    ContinuousAt
      (fun z : (ιX₀ → ℝ) × (ιU₀ → ℝ) × (KIdx → ιXₖ → ℝ) × (KIdx → ιUₖ → ℝ) ↦
        P.liftToVarSpace z.1 z.2.1 z.2.2.1 z.2.2.2)
      (x₀, u₀, x, u) := by
  let Coord := (ιX₀ → ℝ) × (ιU₀ → ℝ) × (KIdx → ιXₖ → ℝ) × (KIdx → ιUₖ → ℝ)
  have hx0 : Continuous (fun z : Coord ↦ z.1) := continuous_fst
  have hu0 : Continuous (fun z : Coord ↦ z.2.1) := continuous_fst.comp continuous_snd
  have hx : Continuous (fun z : Coord ↦ z.2.2.1) :=
    continuous_fst.comp (continuous_snd.comp continuous_snd)
  have hu : Continuous (fun z : Coord ↦ z.2.2.2) :=
    continuous_snd.comp (continuous_snd.comp continuous_snd)
  refine (PiLp.continuous_toLp 2 _).continuousAt.comp (continuousAt_pi.mpr fun idx ↦ ?_)
  rcases idx with (((i | i) | (i | i) | ⟨k, i | i⟩ | ⟨k, i | i⟩) | (j | ⟨k, j⟩)) |
    (⟨k, c⟩ | ⟨k, c⟩)
  · exact ((continuous_apply i).comp hx0).continuousAt.max continuousAt_const
  · exact ((continuous_apply i).comp hx0).neg.continuousAt.max continuousAt_const
  · exact ((continuous_apply i).comp hu0).continuousAt.max continuousAt_const
  · exact ((continuous_apply i).comp hu0).neg.continuousAt.max continuousAt_const
  · exact ((continuous_apply i).comp ((continuous_apply k).comp hx)).continuousAt.max
      continuousAt_const
  · exact ((continuous_apply i).comp ((continuous_apply k).comp hx)).neg.continuousAt.max
      continuousAt_const
  · exact ((continuous_apply i).comp ((continuous_apply k).comp hu)).continuousAt.max
      continuousAt_const
  · exact ((continuous_apply i).comp ((continuous_apply k).comp hu)).neg.continuousAt.max
      continuousAt_const
  · exact (hbaseIneq j).neg.comp_of_eq (hx0.prodMk hu0).continuousAt rfl
  · exact (hcontIneq k j).neg.comp_of_eq
      (((continuous_apply k).comp hx).prodMk ((continuous_apply k).comp hu)).continuousAt rfl
  · exact (hcompG k c).comp_of_eq
      (((continuous_apply k).comp hx).prodMk ((continuous_apply k).comp hu)).continuousAt rfl
  · exact (hcompH k c).comp_of_eq
      (((continuous_apply k).comp hx).prodMk ((continuous_apply k).comp hu)).continuousAt rfl

/-- **Exact local-minimizer equivalence between corrective SCOPF and its slack-lifted vertical
MPCC**: when `P.baseIneq`, `P.contIneq`, `P.compG`, and `P.compH` are continuous at
`(x₀, u₀, x, u)`, `(x₀, u₀, x, u)` is a feasible local minimizer of `P` on the product
coordinate space `(ιX₀ → ℝ) × (ιU₀ → ℝ) × (KIdx → ιXₖ → ℝ) × (KIdx → ιUₖ → ℝ)` iff
`P.liftToVarSpace x₀ u₀ x u` is a feasible local minimizer of `P.toVerticalMPCC` on
`MPCC.VarSpace`. -/
theorem isLocalMinOn_toVerticalMPCC_iff
    (P : CoordProblem ιX₀ ιU₀ ιXₖ ιUₖ KIdx Eq₀ Ineq₀ Eqₖ Ineqₖ Compₖ)
    (x₀ : ιX₀ → ℝ) (u₀ : ιU₀ → ℝ) (x : KIdx → ιXₖ → ℝ) (u : KIdx → ιUₖ → ℝ)
    (hbaseIneq : ∀ j, ContinuousAt
      (fun p : (ιX₀ → ℝ) × (ιU₀ → ℝ) ↦ P.baseIneq p.1 p.2 j) (x₀, u₀))
    (hcontIneq : ∀ k j, ContinuousAt
      (fun p : (ιXₖ → ℝ) × (ιUₖ → ℝ) ↦ P.contIneq k p.1 p.2 j) (x k, u k))
    (hcompG : ∀ k c, ContinuousAt
      (fun p : (ιXₖ → ℝ) × (ιUₖ → ℝ) ↦ P.compG p.1 p.2 c) (x k, u k))
    (hcompH : ∀ k c, ContinuousAt
      (fun p : (ιXₖ → ℝ) × (ιUₖ → ℝ) ↦ P.compH p.1 p.2 c) (x k, u k)) :
    (P.IsFeasible x₀ u₀ x u ∧
      IsLocalMinOn
        (fun z : (ιX₀ → ℝ) × (ιU₀ → ℝ) × (KIdx → ιXₖ → ℝ) × (KIdx → ιUₖ → ℝ) ↦
          P.obj z.1 z.2.1)
        {z | P.IsFeasible z.1 z.2.1 z.2.2.1 z.2.2.2}
        (x₀, u₀, x, u)) ↔
    ((∀ idx, P.toVerticalMPCC.eqCon idx (P.liftToVarSpace x₀ u₀ x u) = 0) ∧
      (∀ j, 0 ≤ MPCC.vecW0 (P.liftToVarSpace x₀ u₀ x u) j) ∧
      VecComplements (MPCC.vecW1 (P.liftToVarSpace x₀ u₀ x u))
        (MPCC.vecW2 (P.liftToVarSpace x₀ u₀ x u)) ∧
      IsLocalMinOn P.toVerticalMPCC.obj
        {w' | (∀ idx, P.toVerticalMPCC.eqCon idx w' = 0) ∧
          (∀ j, 0 ≤ MPCC.vecW0 w' j) ∧
          VecComplements (MPCC.vecW1 w') (MPCC.vecW2 w')}
        (P.liftToVarSpace x₀ u₀ x u)) := by
  let Coord := (ιX₀ → ℝ) × (ιU₀ → ℝ) × (KIdx → ιXₖ → ℝ) × (KIdx → ιUₖ → ℝ)
  let S : Set Coord := {z | P.IsFeasible z.1 z.2.1 z.2.2.1 z.2.2.2}
  let T : Set (MPCC.VarSpace (LiftW0Idx ιX₀ ιU₀ ιXₖ ιUₖ KIdx Ineq₀ Ineqₖ) (KIdx × Compₖ)) :=
    {w' | (∀ idx, P.toVerticalMPCC.eqCon idx w' = 0) ∧
      (∀ j, 0 ≤ MPCC.vecW0 w' j) ∧ VecComplements (MPCC.vecW1 w') (MPCC.vecW2 w')}
  let π : MPCC.VarSpace (LiftW0Idx ιX₀ ιU₀ ιXₖ ιUₖ KIdx Ineq₀ Ineqₖ) (KIdx × Compₖ) → Coord :=
    fun w' ↦ (projX0 w', projU0 w', projXk w', projUk w')
  let L : Coord → MPCC.VarSpace (LiftW0Idx ιX₀ ιU₀ ιXₖ ιUₖ KIdx Ineq₀ Ineqₖ) (KIdx × Compₖ) :=
    fun z ↦ P.liftToVarSpace z.1 z.2.1 z.2.2.1 z.2.2.2
  have hπ_cont : Continuous π :=
    continuous_projX0.prodMk (continuous_projU0.prodMk (continuous_projXk.prodMk continuous_projUk))
  have hπ_maps : Set.MapsTo π T S := fun w' hw' ↦
    (P.isFeasible_proj_of_toVerticalMPCC hw'.1 hw'.2.1 hw'.2.2).1
  have hL_maps : Set.MapsTo L S T := fun z hz ↦ by
    obtain ⟨h1, h2, h3, _⟩ := P.isFeasible_liftToVarSpace hz
    exact ⟨h1, h2, h3⟩
  have hπL : ∀ z, π (L z) = z := fun z ↦ by ext <;> simp [π, L]
  constructor
  · rintro ⟨hfeas, hmin⟩
    obtain ⟨heq, hw0, hcomp, _⟩ := P.isFeasible_liftToVarSpace hfeas
    refine ⟨heq, hw0, hcomp, ?_⟩
    have htend :
        Filter.Tendsto π (nhdsWithin (L (x₀, u₀, x, u)) T) (nhdsWithin (x₀, u₀, x, u) S) := by
      have h0 := (hπ_cont.continuousAt (x :=
        L (x₀, u₀, x, u))).continuousWithinAt.tendsto_nhdsWithin
        hπ_maps
      rwa [hπL] at h0
    rw [IsLocalMinOn, IsMinFilter]
    filter_upwards [htend.eventually hmin] with w' hw'
    simpa [toVerticalMPCC, π, L] using hw'
  · rintro ⟨heq, hw0, hcomp, hmin⟩
    obtain ⟨hfeas_proj, _⟩ := P.isFeasible_proj_of_toVerticalMPCC heq hw0 hcomp
    have hfeas : P.IsFeasible x₀ u₀ x u := by
      simpa only [L, projX0_liftToVarSpace, projU0_liftToVarSpace,
        show projXk (P.liftToVarSpace x₀ u₀ x u) = x from
          funext fun k ↦ P.projXk_liftToVarSpace x₀ u₀ x u k,
        show projUk (P.liftToVarSpace x₀ u₀ x u) = u from
          funext fun k ↦ P.projUk_liftToVarSpace x₀ u₀ x u k]
        using hfeas_proj
    refine ⟨hfeas, ?_⟩
    have hL_cont : ContinuousAt L (x₀, u₀, x, u) :=
      P.continuousAt_liftToVarSpace x₀ u₀ x u hbaseIneq hcontIneq hcompG hcompH
    have htend :
        Filter.Tendsto L (nhdsWithin (x₀, u₀, x, u) S) (nhdsWithin (L (x₀, u₀, x, u)) T) :=
      hL_cont.continuousWithinAt.tendsto_nhdsWithin hL_maps
    rw [IsLocalMinOn, IsMinFilter]
    filter_upwards [htend.eventually hmin] with z hz
    change P.toVerticalMPCC.obj (L (x₀, u₀, x, u)) ≤ P.toVerticalMPCC.obj (L z) at hz
    simpa [toVerticalMPCC, L] using hz

end VerticalLifting

end CoordProblem

end SCOPF

end Papers.arxiv_2510_13333
