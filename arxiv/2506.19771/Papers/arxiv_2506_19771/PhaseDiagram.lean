/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Parameshwar R. Pasnoori, Patrick Azaria,
   "Interplay between Symmetry Breaking and Interactions in a Symmetry Protected Topological
   Phase", arXiv:2506.19771 (v1), https://arxiv.org/abs/2506.19771. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_19771.ThermodynamicCharges
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Trivial and Mid-Gap Phase Diagrams, Boundary Symmetries, and Phase Boundaries

This module formalizes Sections 4–6 (`sec:trivial`, `sec:topological`, Tables I & II,
`sec:phaseboundaries`), Figures `pd.pdf` and `pd2.pdf`, and Appendix B.2–B.4 (`A₁`–`A₄`) of
`arXiv:2506.19771v1`.

## Main declarations

* `Papers.arxiv_2506_19771.solitonDispersion`: soliton dispersion `m * cosh (γ * θ)` and its
  strict minimum at `θ = 0` in the trivial phase.
* `Papers.arxiv_2506_19771.subPhase_A1_spectrum`,
  `Papers.arxiv_2506_19771.subPhase_A2_spectrum`,
  `Papers.arxiv_2506_19771.subPhase_A3_spectrum`,
  `Papers.arxiv_2506_19771.subPhase_A4_spectrum`: unique ground state and parity-sector lowest
  states across all four mid-gap sub-phases.
* `Papers.arxiv_2506_19771.topologicalPoint_degeneracy`: 2-fold degeneracy in both even and odd
  fermionic parity sectors at `φ_L = φ_R = 0`.
* `Papers.arxiv_2506_19771.MidGapState.relEnergy_conj`,
  `Papers.arxiv_2506_19771.MidGapState.relEnergy_spaceParity`: charge conjugation and space
  parity symmetries of the mid-gap spectrum.
* `Papers.arxiv_2506_19771.criticalBoundaryField`,
  `Papers.arxiv_2506_19771.regionI_regionII_partition`: phase-boundary asymptotics and the
  cylinder phase diagram of `pd2.pdf`.
* `Papers.arxiv_2506_19771.nonvacuity_regularized_repulsive_A1`: explicit joint-hypothesis
  witness in the regularized repulsive `A₁` regime.
-/

public section

noncomputable section

namespace Papers.arxiv_2506_19771

open Filter Real Topology

/-! ### 1. Trivial Phase (`sec:trivial`) -/

/-- Soliton excitation dispersion `m_θ = m * cosh (γ(u) * θ)` in the trivial phase. -/
@[expose] def solitonDispersion (m u θ : ℝ) : ℝ := m * Real.cosh (scalingGamma u * θ)

/-- Unfolding lemma for `solitonDispersion`. -/
theorem solitonDispersion_def (m u θ : ℝ) :
    solitonDispersion m u θ = m * Real.cosh (scalingGamma u * θ) := rfl

/-- At zero rapidity `θ = 0`, the soliton dispersion equals the soliton mass gap `m`. -/
@[simp]
theorem solitonDispersion_zero (m u : ℝ) : solitonDispersion m u 0 = m := by
  simp [solitonDispersion_def]

/-- For non-negative soliton mass `0 ≤ m`, `m ≤ solitonDispersion m u θ`. -/
theorem le_solitonDispersion {m : ℝ} (hm : 0 ≤ m) (u θ : ℝ) :
    m ≤ solitonDispersion m u θ := by
  rw [solitonDispersion_def]
  calc m = m * 1 := (mul_one m).symm
    _ ≤ m * Real.cosh (scalingGamma u * θ) :=
      mul_le_mul_of_nonneg_left (Real.one_le_cosh _) hm

/-- For `0 < m`, `0 < u`, and `θ ≠ 0`, soliton excitations lie strictly above the mass gap `m`. -/
theorem lt_solitonDispersion {m u θ : ℝ} (hm : 0 < m) (hu : 0 < u) (hθ : θ ≠ 0) :
    m < solitonDispersion m u θ := by
  rw [solitonDispersion_def]
  have hγ : scalingGamma u ≠ 0 := by
    rw [scalingGamma_def]
    exact div_ne_zero Real.pi_ne_zero (mul_ne_zero two_ne_zero hu.ne')
  have hlt : 1 < Real.cosh (scalingGamma u * θ) :=
    Real.one_lt_cosh.mpr (mul_ne_zero hγ hθ)
  calc m = m * 1 := (mul_one m).symm
    _ < m * Real.cosh (scalingGamma u * θ) := mul_lt_mul_of_pos_left hlt hm

/-- The ground state `|0⟩` in the trivial phase has even fermionic parity `𝒫 = 1`. -/
@[simp]
theorem fermionicParity_zero : fermionicParity 0 = 1 := by
  decide

/-- Odd-charge soliton/anti-soliton excitations `𝒩 = ±1` have odd fermionic parity `𝒫 = -1`. -/
theorem fermionicParity_soliton :
    fermionicParity 1 = -1 ∧ fermionicParity (-1) = -1 := by
  decide

/-- Trivial-phase ground-state parity and boundary-offset summary: `|0⟩` has even parity `1` and
vanishing boundary charge offset at `φ_L = φ_R = 0`. -/
theorem trivialPhase_groundState_summary (u : ℝ) :
    fermionicParity 0 = 1 ∧
      trivialCCFiniteCharge u 0 0 = 0 ∧
      trivialOrigFiniteCharge u 0 0 = 0 := by
  simp [trivialCCFiniteCharge_def, trivialOrigFiniteCharge_def]

/-! ### 2. Bound-State Energy Monotonicity and Pairwise Mid-Gap Bounds -/

private lemma scalingGamma_pos {u : ℝ} (hu : 0 < u) : 0 < scalingGamma u := by
  rw [scalingGamma_def]
  exact div_pos Real.pi_pos (mul_pos two_pos hu)

private lemma abs_scalingGamma_mul_lt {u φ : ℝ} (hu : 0 < u) (hφ : InRegionI u φ) :
    |scalingGamma u * φ| < π / 2 := by
  rw [scalingGamma_def, abs_mul, abs_of_pos (div_pos Real.pi_pos (mul_pos two_pos hu))]
  have hlt : |φ| < u := abs_lt.mpr ((inRegionI_iff u φ).mp hφ)
  calc (π / (2 * u)) * |φ| < (π / (2 * u)) * u :=
        mul_lt_mul_of_pos_left hlt (div_pos Real.pi_pos (mul_pos two_pos hu))
    _ = π / 2 := by field_simp [hu.ne']

/-- For `0 < m`, `0 < u`, and `0 < φ < u`, the boundary bound-state energy is strictly positive. -/
theorem boundStateEnergy_pos_of_pos {m u φ : ℝ} (hm : 0 < m) (hu : 0 < u)
    (hφ0 : 0 < φ) (hφu : φ < u) : 0 < boundStateEnergy m u φ := by
  rw [boundStateEnergy_def]
  have hI : InRegionI u φ := (inRegionI_iff u φ).mpr ⟨by linarith, hφu⟩
  have harg : scalingGamma u * φ < π / 2 := (abs_lt.mp (abs_scalingGamma_mul_lt hu hI)).2
  have hpos : 0 < scalingGamma u * φ := mul_pos (scalingGamma_pos hu) hφ0
  exact mul_pos hm (Real.sin_pos_of_pos_of_lt_pi hpos (by linarith [Real.pi_pos]))

/-- For `0 < m`, `0 < u`, and `-u < φ < 0`, the boundary bound-state energy is strictly negative. -/
theorem boundStateEnergy_neg_of_neg {m u φ : ℝ} (hm : 0 < m) (hu : 0 < u)
    (hφu : -u < φ) (hφ0 : φ < 0) : boundStateEnergy m u φ < 0 := by
  have hpos : 0 < boundStateEnergy m u (-φ) :=
    boundStateEnergy_pos_of_pos hm hu (by linarith) (by linarith)
  rw [boundStateEnergy_neg] at hpos
  linarith

/-- On Region I `(-u, u)` with `0 < m` and `0 < u`, `boundStateEnergy m u` is strictly
increasing. -/
theorem boundStateEnergy_lt_boundStateEnergy_iff {m u φ₁ φ₂ : ℝ} (hm : 0 < m) (hu : 0 < u)
    (h₁ : InRegionI u φ₁) (h₂ : InRegionI u φ₂) :
    boundStateEnergy m u φ₁ < boundStateEnergy m u φ₂ ↔ φ₁ < φ₂ := by
  have harg₁ := abs_le.mp (abs_scalingGamma_mul_lt hu h₁).le
  have harg₂ := abs_le.mp (abs_scalingGamma_mul_lt hu h₂).le
  have hγ : 0 < scalingGamma u := scalingGamma_pos hu
  rw [boundStateEnergy_def, boundStateEnergy_def, mul_lt_mul_iff_right₀ hm]
  constructor
  · intro hsin
    have hlt : scalingGamma u * φ₁ < scalingGamma u * φ₂ :=
      Real.strictMonoOn_sin.lt_iff_lt harg₁ harg₂ |>.mp hsin
    exact (mul_lt_mul_iff_right₀ hγ).mp hlt
  · intro hlt
    exact Real.strictMonoOn_sin harg₁ harg₂ (mul_lt_mul_of_pos_left hlt hγ)

/-- On Region I `(-u, u)`, `|boundStateEnergy m u φ| = boundStateEnergy m u |φ|` for `0 ≤ m`
and `0 < u`. -/
theorem abs_boundStateEnergy_eq {m u φ : ℝ} (hm : 0 ≤ m) (hu : 0 < u) (hφ : InRegionI u φ) :
    |boundStateEnergy m u φ| = boundStateEnergy m u |φ| := by
  rw [boundStateEnergy_def, boundStateEnergy_def, abs_mul, abs_of_nonneg hm]
  have harg : |scalingGamma u * φ| ≤ π :=
    le_trans (abs_scalingGamma_mul_lt hu hφ).le (by linarith [Real.pi_pos])
  rw [Real.abs_sin_eq_sin_abs_of_abs_le_pi harg, abs_mul, abs_of_pos (scalingGamma_pos hu)]

/-- On Region I `(-u, u)` with `0 < m` and `0 < u`, `|m₁| < |m₂|` iff `|φ₁| < |φ₂|`. -/
theorem abs_boundStateEnergy_lt_abs_iff {m u φ₁ φ₂ : ℝ} (hm : 0 < m) (hu : 0 < u)
    (h₁ : InRegionI u φ₁) (h₂ : InRegionI u φ₂) :
    |boundStateEnergy m u φ₁| < |boundStateEnergy m u φ₂| ↔ |φ₁| < |φ₂| := by
  have hI₁ : InRegionI u |φ₁| := (inRegionI_iff u |φ₁|).mpr
    ⟨by linarith [abs_nonneg φ₁], abs_lt.mpr ((inRegionI_iff u φ₁).mp h₁)⟩
  have hI₂ : InRegionI u |φ₂| := (inRegionI_iff u |φ₂|).mpr
    ⟨by linarith [abs_nonneg φ₂], abs_lt.mpr ((inRegionI_iff u φ₂).mp h₂)⟩
  rw [abs_boundStateEnergy_eq hm.le hu h₁, abs_boundStateEnergy_eq hm.le hu h₂]
  exact boundStateEnergy_lt_boundStateEnergy_iff hm hu hI₁ hI₂

/-- Every pairwise energy difference among the four mid-gap states is strictly below `2 * m`. -/
theorem midGapState_pairwise_gap_lt {m u φL φR : ℝ} (hm : 0 < m) (hu : 0 < u)
    (hL : InRegionI u φL) (hR : InRegionI u φR) (s₁ s₂ : MidGapState) :
    |s₁.relEnergy m u φL φR - s₂.relEnergy m u φL φR| < 2 * m := by
  have hmL := abs_lt.mp (abs_boundStateEnergy_lt hm hu hL)
  have hmR := abs_lt.mp (abs_boundStateEnergy_lt hm hu hR)
  cases s₁ <;> cases s₂ <;>
    simp only [MidGapState.relEnergy_ketNegOne, MidGapState.relEnergy_ketZeroL,
      MidGapState.relEnergy_ketZeroR, MidGapState.relEnergy_ketPosOne] <;>
    rw [abs_lt] <;> constructor <;> linarith

/-- The two-bound-state gap `m_L + m_R` can strictly exceed `m` inside sub-phase `A₁` (while
remaining strictly below `2 * m`). -/
theorem midGapState_sum_gt_mass_exists {m u : ℝ} (hm : 0 < m) (hu : 0 < u) :
    ∃ φL φR : ℝ, InSubPhase u φL φR .A1 ∧
      m < MidGapState.ketPosOne.relEnergy m u φL φR := by
  refine ⟨u / 2, u / 2, ⟨by linarith, by linarith, by linarith, by linarith⟩, ?_⟩
  have harg : scalingGamma u * (u / 2) = π / 4 := by
    rw [scalingGamma_def]
    field_simp [hu.ne']
    ring
  rw [MidGapState.relEnergy_ketPosOne, boundStateEnergy_def, harg, Real.sin_pi_div_four]
  have hsqrt : 1 < Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  have hcalc : m * (Real.sqrt 2 / 2) + m * (Real.sqrt 2 / 2) = m * Real.sqrt 2 := by ring
  rw [hcalc]
  exact lt_mul_of_one_lt_right hm hsqrt

/-! ### 3. Sub-Phase Ground-State and Parity-Sector Classification (`A₁`–`A₄`) -/

/-- In sub-phase `A₁` (`0 < φ_L, φ_R < u`), `|-1⟩` is the unique ground state, and in the
even-parity sector `{|0⟩_L, |0⟩_R}`, the lowest state is `|0⟩_L` for `φ_L < φ_R`, `|0⟩_R` for
`φ_R < φ_L`, and degenerate iff `φ_L = φ_R`. -/
theorem subPhase_A1_spectrum {m u φL φR : ℝ} (hm : 0 < m) (hu : 0 < u)
    (hA : InSubPhase u φL φR .A1) :
    (∀ s : MidGapState, s ≠ .ketNegOne →
      MidGapState.ketNegOne.relEnergy m u φL φR < s.relEnergy m u φL φR) ∧
    (MidGapState.ketZeroL.relEnergy m u φL φR <
        MidGapState.ketZeroR.relEnergy m u φL φR ↔ φL < φR) ∧
    (MidGapState.ketZeroR.relEnergy m u φL φR <
        MidGapState.ketZeroL.relEnergy m u φL φR ↔ φR < φL) ∧
    (MidGapState.ketZeroL.relEnergy m u φL φR =
        MidGapState.ketZeroR.relEnergy m u φL φR ↔ φL = φR) := by
  rcases hA with ⟨hL0, hLu, hR0, hRu⟩
  have hmL : 0 < boundStateEnergy m u φL := boundStateEnergy_pos_of_pos hm hu hL0 hLu
  have hmR : 0 < boundStateEnergy m u φR := boundStateEnergy_pos_of_pos hm hu hR0 hRu
  have hIL : InRegionI u φL := (inRegionI_iff u φL).mpr ⟨by linarith, hLu⟩
  have hIR : InRegionI u φR := (inRegionI_iff u φR).mpr ⟨by linarith, hRu⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s hs
    cases s with
    | ketNegOne => exact absurd rfl hs
    | ketZeroL => simpa using hmL
    | ketZeroR => simpa using hmR
    | ketPosOne =>
      simp only [MidGapState.relEnergy_ketNegOne, MidGapState.relEnergy_ketPosOne]
      linarith
  · simp only [MidGapState.relEnergy_ketZeroL, MidGapState.relEnergy_ketZeroR]
    exact boundStateEnergy_lt_boundStateEnergy_iff hm hu hIL hIR
  · simp only [MidGapState.relEnergy_ketZeroL, MidGapState.relEnergy_ketZeroR]
    exact boundStateEnergy_lt_boundStateEnergy_iff hm hu hIR hIL
  · simp only [MidGapState.relEnergy_ketZeroL, MidGapState.relEnergy_ketZeroR]
    constructor
    · intro heq
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact absurd heq
          ((boundStateEnergy_lt_boundStateEnergy_iff hm hu hIL hIR).mpr hlt).ne
      · exact absurd heq.symm
          ((boundStateEnergy_lt_boundStateEnergy_iff hm hu hIR hIL).mpr hgt).ne
    · intro heq; rw [heq]

/-- In sub-phase `A₂` (`-u < φ_L < 0 < φ_R < u`), `|0⟩_L` is the unique ground state across the
entire quadrant, and in the odd-parity sector `{|-1⟩, |+1⟩}`, `|-1⟩` is lower iff `|φ_L| < φ_R`,
`|+1⟩` is lower iff `φ_R < |φ_L|`, and they are degenerate iff `φ_L + φ_R = 0`. -/
theorem subPhase_A2_spectrum {m u φL φR : ℝ} (hm : 0 < m) (hu : 0 < u)
    (hA : InSubPhase u φL φR .A2) :
    (∀ s : MidGapState, s ≠ .ketZeroL →
      MidGapState.ketZeroL.relEnergy m u φL φR < s.relEnergy m u φL φR) ∧
    (MidGapState.ketNegOne.relEnergy m u φL φR <
        MidGapState.ketPosOne.relEnergy m u φL φR ↔ |φL| < φR) ∧
    (MidGapState.ketPosOne.relEnergy m u φL φR <
        MidGapState.ketNegOne.relEnergy m u φL φR ↔ φR < |φL|) ∧
    (MidGapState.ketNegOne.relEnergy m u φL φR =
        MidGapState.ketPosOne.relEnergy m u φL φR ↔ φL + φR = 0) := by
  rcases hA with ⟨hLu, hL0, hR0, hRu⟩
  have hmL : boundStateEnergy m u φL < 0 := boundStateEnergy_neg_of_neg hm hu hLu hL0
  have hmR : 0 < boundStateEnergy m u φR := boundStateEnergy_pos_of_pos hm hu hR0 hRu
  have hIL : InRegionI u φL := (inRegionI_iff u φL).mpr ⟨hLu, by linarith⟩
  have hIR : InRegionI u φR := (inRegionI_iff u φR).mpr ⟨by linarith, hRu⟩
  have hmL_abs : |boundStateEnergy m u φL| = -boundStateEnergy m u φL := abs_of_neg hmL
  have hmR_abs : |boundStateEnergy m u φR| = boundStateEnergy m u φR := abs_of_pos hmR
  have hφR_abs : |φR| = φR := abs_of_pos hR0
  have hiff := abs_boundStateEnergy_lt_abs_iff hm hu hIL hIR
  have hiff2 := abs_boundStateEnergy_lt_abs_iff hm hu hIR hIL
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s hs
    cases s with
    | ketZeroL => exact absurd rfl hs
    | ketNegOne =>
      simp only [MidGapState.relEnergy_ketZeroL, MidGapState.relEnergy_ketNegOne]
      linarith
    | ketZeroR =>
      simp only [MidGapState.relEnergy_ketZeroL, MidGapState.relEnergy_ketZeroR]
      linarith
    | ketPosOne =>
      simp only [MidGapState.relEnergy_ketZeroL, MidGapState.relEnergy_ketPosOne]
      linarith
  · simp only [MidGapState.relEnergy_ketNegOne, MidGapState.relEnergy_ketPosOne]
    rw [hmL_abs, hmR_abs, hφR_abs] at hiff
    constructor
    · intro h; exact hiff.mp (by linarith)
    · intro h; linarith [hiff.mpr h]
  · simp only [MidGapState.relEnergy_ketNegOne, MidGapState.relEnergy_ketPosOne]
    rw [hmL_abs, hmR_abs, hφR_abs] at hiff2
    constructor
    · intro h; exact hiff2.mp (by linarith)
    · intro h; linarith [hiff2.mpr h]
  · simp only [MidGapState.relEnergy_ketNegOne, MidGapState.relEnergy_ketPosOne]
    have hIL_neg : InRegionI u (-φL) := (inRegionI_iff u (-φL)).mpr ⟨by linarith, by linarith⟩
    have hmon := boundStateEnergy_lt_boundStateEnergy_iff hm hu hIL_neg hIR
    have hmon2 := boundStateEnergy_lt_boundStateEnergy_iff hm hu hIR hIL_neg
    rw [boundStateEnergy_neg] at hmon hmon2
    constructor
    · intro heq
      by_contra hne
      have hne' : -φL ≠ φR := fun h ↦ hne (by linarith)
      rcases lt_or_gt_of_ne hne' with hlt | hgt
      · linarith [hmon.mpr hlt]
      · linarith [hmon2.mpr hgt]
    · intro hsum
      have hsub : φL = -φR := by linarith
      rw [hsub, boundStateEnergy_neg]
      ring

/-- In sub-phase `A₃` (`-u < φ_L, φ_R < 0`), `|+1⟩` is the unique ground state, and in the
even-parity sector `{|0⟩_L, |0⟩_R}`, the lowest state is `|0⟩_L` for `|φ_R| < |φ_L|`, `|0⟩_R` for
`|φ_L| < |φ_R|`, and degenerate iff `φ_L = φ_R`. -/
theorem subPhase_A3_spectrum {m u φL φR : ℝ} (hm : 0 < m) (hu : 0 < u)
    (hA : InSubPhase u φL φR .A3) :
    (∀ s : MidGapState, s ≠ .ketPosOne →
      MidGapState.ketPosOne.relEnergy m u φL φR < s.relEnergy m u φL φR) ∧
    (MidGapState.ketZeroL.relEnergy m u φL φR <
        MidGapState.ketZeroR.relEnergy m u φL φR ↔ |φR| < |φL|) ∧
    (MidGapState.ketZeroR.relEnergy m u φL φR <
        MidGapState.ketZeroL.relEnergy m u φL φR ↔ |φL| < |φR|) ∧
    (MidGapState.ketZeroL.relEnergy m u φL φR =
        MidGapState.ketZeroR.relEnergy m u φL φR ↔ φL = φR) := by
  rcases hA with ⟨hLu, hL0, hRu, hR0⟩
  have hmL : boundStateEnergy m u φL < 0 := boundStateEnergy_neg_of_neg hm hu hLu hL0
  have hmR : boundStateEnergy m u φR < 0 := boundStateEnergy_neg_of_neg hm hu hRu hR0
  have hIL : InRegionI u φL := (inRegionI_iff u φL).mpr ⟨hLu, by linarith⟩
  have hIR : InRegionI u φR := (inRegionI_iff u φR).mpr ⟨hRu, by linarith⟩
  have habsL : |φL| = -φL := abs_of_neg hL0
  have habsR : |φR| = -φR := abs_of_neg hR0
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s hs
    cases s with
    | ketPosOne => exact absurd rfl hs
    | ketNegOne =>
      simp only [MidGapState.relEnergy_ketPosOne, MidGapState.relEnergy_ketNegOne]
      linarith
    | ketZeroL =>
      simp only [MidGapState.relEnergy_ketPosOne, MidGapState.relEnergy_ketZeroL]
      linarith
    | ketZeroR =>
      simp only [MidGapState.relEnergy_ketPosOne, MidGapState.relEnergy_ketZeroR]
      linarith
  · simp only [MidGapState.relEnergy_ketZeroL, MidGapState.relEnergy_ketZeroR]
    rw [boundStateEnergy_lt_boundStateEnergy_iff hm hu hIL hIR, habsL, habsR]
    constructor <;> intro h <;> linarith
  · simp only [MidGapState.relEnergy_ketZeroL, MidGapState.relEnergy_ketZeroR]
    rw [boundStateEnergy_lt_boundStateEnergy_iff hm hu hIR hIL, habsL, habsR]
    constructor <;> intro h <;> linarith
  · simp only [MidGapState.relEnergy_ketZeroL, MidGapState.relEnergy_ketZeroR]
    constructor
    · intro heq
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact absurd heq
          ((boundStateEnergy_lt_boundStateEnergy_iff hm hu hIL hIR).mpr hlt).ne
      · exact absurd heq.symm
          ((boundStateEnergy_lt_boundStateEnergy_iff hm hu hIR hIL).mpr hgt).ne
    · intro heq; rw [heq]

/-- In sub-phase `A₄` (`-u < φ_R < 0 < φ_L < u`), `|0⟩_R` is the unique ground state, and in the
odd-parity sector `{|-1⟩, |+1⟩}`, `|-1⟩` is lower iff `|φ_R| < φ_L`, `|+1⟩` is lower iff
`φ_L < |φ_R|`, and they are degenerate iff `φ_L + φ_R = 0`. -/
theorem subPhase_A4_spectrum {m u φL φR : ℝ} (hm : 0 < m) (hu : 0 < u)
    (hA : InSubPhase u φL φR .A4) :
    (∀ s : MidGapState, s ≠ .ketZeroR →
      MidGapState.ketZeroR.relEnergy m u φL φR < s.relEnergy m u φL φR) ∧
    (MidGapState.ketNegOne.relEnergy m u φL φR <
        MidGapState.ketPosOne.relEnergy m u φL φR ↔ |φR| < φL) ∧
    (MidGapState.ketPosOne.relEnergy m u φL φR <
        MidGapState.ketNegOne.relEnergy m u φL φR ↔ φL < |φR|) ∧
    (MidGapState.ketNegOne.relEnergy m u φL φR =
        MidGapState.ketPosOne.relEnergy m u φL φR ↔ φL + φR = 0) := by
  rcases hA with ⟨hL0, hLu, hRu, hR0⟩
  have hmL : 0 < boundStateEnergy m u φL := boundStateEnergy_pos_of_pos hm hu hL0 hLu
  have hmR : boundStateEnergy m u φR < 0 := boundStateEnergy_neg_of_neg hm hu hRu hR0
  have hIL : InRegionI u φL := (inRegionI_iff u φL).mpr ⟨by linarith, hLu⟩
  have hIR : InRegionI u φR := (inRegionI_iff u φR).mpr ⟨hRu, by linarith⟩
  have hmL_abs : |boundStateEnergy m u φL| = boundStateEnergy m u φL := abs_of_pos hmL
  have hmR_abs : |boundStateEnergy m u φR| = -boundStateEnergy m u φR := abs_of_neg hmR
  have hφL_abs : |φL| = φL := abs_of_pos hL0
  have hiff := abs_boundStateEnergy_lt_abs_iff hm hu hIR hIL
  have hiff2 := abs_boundStateEnergy_lt_abs_iff hm hu hIL hIR
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s hs
    cases s with
    | ketZeroR => exact absurd rfl hs
    | ketNegOne =>
      simp only [MidGapState.relEnergy_ketZeroR, MidGapState.relEnergy_ketNegOne]
      linarith
    | ketZeroL =>
      simp only [MidGapState.relEnergy_ketZeroR, MidGapState.relEnergy_ketZeroL]
      linarith
    | ketPosOne =>
      simp only [MidGapState.relEnergy_ketZeroR, MidGapState.relEnergy_ketPosOne]
      linarith
  · simp only [MidGapState.relEnergy_ketNegOne, MidGapState.relEnergy_ketPosOne]
    rw [hmL_abs, hmR_abs, hφL_abs] at hiff
    constructor
    · intro h; exact hiff.mp (by linarith)
    · intro h; linarith [hiff.mpr h]
  · simp only [MidGapState.relEnergy_ketNegOne, MidGapState.relEnergy_ketPosOne]
    rw [hmL_abs, hmR_abs, hφL_abs] at hiff2
    constructor
    · intro h; exact hiff2.mp (by linarith)
    · intro h; linarith [hiff2.mpr h]
  · simp only [MidGapState.relEnergy_ketNegOne, MidGapState.relEnergy_ketPosOne]
    have hIR_neg : InRegionI u (-φR) := (inRegionI_iff u (-φR)).mpr ⟨by linarith, by linarith⟩
    have hmon := boundStateEnergy_lt_boundStateEnergy_iff hm hu hIR_neg hIL
    have hmon2 := boundStateEnergy_lt_boundStateEnergy_iff hm hu hIL hIR_neg
    rw [boundStateEnergy_neg] at hmon hmon2
    constructor
    · intro heq
      by_contra hne
      have hne' : -φR ≠ φL := fun h ↦ hne (by linarith)
      rcases lt_or_gt_of_ne hne' with hlt | hgt
      · linarith [hmon.mpr hlt]
      · linarith [hmon2.mpr hgt]
    · intro hsum
      have hsub : φR = -φL := by linarith
      rw [hsub, boundStateEnergy_neg]
      ring

/-! ### 4. Topological Point (`φ_L = φ_R = 0`) and Symmetries -/

/-- At the topological point `φ_L = φ_R = 0`, all four mid-gap states are degenerate at zero
relative energy, yielding 2-fold ground-state degeneracy in both even (`|0⟩_L, |0⟩_R`) and odd
(`|-1⟩, |+1⟩`) fermionic parity sectors. -/
theorem topologicalPoint_degeneracy (m u : ℝ) :
    (∀ s : MidGapState, s.relEnergy m u 0 0 = 0) ∧
    (MidGapState.ketZeroL ≠ MidGapState.ketZeroR ∧
      fermionicParity MidGapState.ketZeroL.charge = 1 ∧
      fermionicParity MidGapState.ketZeroR.charge = 1) ∧
    (MidGapState.ketNegOne ≠ MidGapState.ketPosOne ∧
      fermionicParity MidGapState.ketNegOne.charge = -1 ∧
      fermionicParity MidGapState.ketPosOne.charge = -1) := by
  refine ⟨fun s ↦ ?_, ⟨by decide, by decide, by decide⟩, ⟨by decide, by decide, by decide⟩⟩
  cases s <;> simp

/-- Under charge conjugation `(φ_L, φ_R) ↦ (-φ_L, -φ_R)` and `s ↦ s.conj`, the relative energy
shifts by `-E_{|+1⟩}` (corresponding to exchanging the reference state `|-1⟩ ↔ |+1⟩`). -/
theorem MidGapState.relEnergy_conj (s : MidGapState) (m u φL φR : ℝ) :
    s.conj.relEnergy m u (-φL) (-φR) =
      s.relEnergy m u φL φR - MidGapState.ketPosOne.relEnergy m u φL φR := by
  cases s <;>
    simp only [MidGapState.conj_ketNegOne, MidGapState.conj_ketZeroL, MidGapState.conj_ketZeroR,
      MidGapState.conj_ketPosOne, MidGapState.relEnergy_ketNegOne, MidGapState.relEnergy_ketZeroL,
      MidGapState.relEnergy_ketZeroR, MidGapState.relEnergy_ketPosOne, boundStateEnergy_neg] <;>
    ring

/-- Space parity swaps the left and right edges: `|0⟩_L ↔ |0⟩_R` and fixes `|-1⟩, |+1⟩`. -/
@[expose] def MidGapState.spaceParity : MidGapState → MidGapState
  | .ketNegOne => .ketNegOne
  | .ketZeroL => .ketZeroR
  | .ketZeroR => .ketZeroL
  | .ketPosOne => .ketPosOne

/-- Space parity on `MidGapState` is an involution. -/
@[simp]
theorem MidGapState.spaceParity_spaceParity (s : MidGapState) :
    s.spaceParity.spaceParity = s := by
  cases s <;> rfl

/-- Space parity `(φ_L, φ_R) ↦ (φ_R, φ_L)` preserves mid-gap energies; on the symmetry line
`φ_L = φ_R`, `|0⟩_L` and `|0⟩_R` are degenerate. -/
theorem MidGapState.relEnergy_spaceParity (s : MidGapState) (m u φL φR : ℝ) :
    s.spaceParity.relEnergy m u φR φL = s.relEnergy m u φL φR := by
  cases s with
  | ketNegOne | ketZeroL | ketZeroR => rfl
  | ketPosOne => exact add_comm _ _

/-- On the space-parity symmetry line `φ_L = φ_R`, the even-parity states `|0⟩_L` and `|0⟩_R`
have equal energy. -/
theorem MidGapState.ketZeroL_eq_ketZeroR_of_eq (m u φ : ℝ) :
    MidGapState.ketZeroL.relEnergy m u φ φ = MidGapState.ketZeroR.relEnergy m u φ φ :=
  rfl

/-- Combined `ℙ ∘ C` symmetry `(φ_L, φ_R) ↦ (-φ_R, -φ_L)`: on the anti-diagonal `φ_L + φ_R = 0`,
`|-1⟩` and `|+1⟩` are degenerate and `ℙ ∘ C` preserves all mid-gap relative energies. -/
theorem combined_PC_symmetry {φL φR : ℝ} (hsum : φL + φR = 0) (m u : ℝ) :
    MidGapState.ketNegOne.relEnergy m u φL φR = MidGapState.ketPosOne.relEnergy m u φL φR ∧
    ∀ s : MidGapState,
      s.spaceParity.conj.relEnergy m u (-φR) (-φL) = s.relEnergy m u φL φR := by
  have hsub : φR = -φL := by linarith
  refine ⟨?_, fun s ↦ ?_⟩
  · simp [hsub]
  · rw [MidGapState.relEnergy_conj, MidGapState.relEnergy_spaceParity]
    simp [hsub]

/-! ### 5. Phase Boundaries and Cylinder Phase Diagram (`sec:phaseboundaries`, `pd2.pdf`) -/

/-- The bound-state energy is continuous in the boundary field `φ`. -/
theorem continuous_boundStateEnergy (m u : ℝ) : Continuous (boundStateEnergy m u) :=
  continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))

/-- As `φ → u` (for `u ≠ 0`), the boundary bound-state energy approaches the soliton mass gap
`m`. -/
theorem tendsto_boundStateEnergy_right {m u : ℝ} (hu : u ≠ 0) :
    Filter.Tendsto (boundStateEnergy m u) (𝓝 u) (𝓝 m) := by
  have hval : boundStateEnergy m u u = m := by
    rw [boundStateEnergy_def, scalingGamma_def]
    have harg : π / (2 * u) * u = π / 2 := by field_simp [hu]
    rw [harg, Real.sin_pi_div_two, mul_one]
  conv_rhs => rw [← hval]
  exact (continuous_boundStateEnergy m u).tendsto u

/-- As `φ → -u` (for `u ≠ 0`), the boundary bound-state energy approaches `-m`. -/
theorem tendsto_boundStateEnergy_left {m u : ℝ} (hu : u ≠ 0) :
    Filter.Tendsto (boundStateEnergy m u) (𝓝 (-u)) (𝓝 (-m)) := by
  have hval : boundStateEnergy m u (-u) = -m := by
    rw [boundStateEnergy_neg, boundStateEnergy_def, scalingGamma_def]
    have harg : π / (2 * u) * u = π / 2 := by field_simp [hu]
    rw [harg, Real.sin_pi_div_two, mul_one]
  conv_rhs => rw [← hval]
  exact (continuous_boundStateEnergy m u).tendsto (-u)

/-- Critical boundary field `φ_C(g) = u(g)` separating close and wide boundary strings. -/
@[expose] def criticalBoundaryField (g : ℝ) : ℝ := renormalizedCoupling g

/-- Unfolding lemma for `criticalBoundaryField`. -/
theorem criticalBoundaryField_def (g : ℝ) :
    criticalBoundaryField g = renormalizedCoupling g := rfl

/-- `criticalBoundaryField` is strictly decreasing in the bulk interaction strength `g`. -/
theorem strictAnti_criticalBoundaryField : StrictAnti criticalBoundaryField :=
  strictAnti_renormalizedCoupling

/-- At the Luther–Emery free-fermion line `g = 0` (`β² = 4π`), `φ_C` attains `π / 2`. -/
@[simp]
theorem criticalBoundaryField_zero : criticalBoundaryField 0 = π / 2 :=
  renormalizedCoupling_zero

/-- For repulsive interactions `0 ≤ g`, `0 < φ_C(g) ≤ π / 2` with maximum at `g = 0`. -/
theorem criticalBoundaryField_bounds {g : ℝ} (hg : 0 ≤ g) :
    0 < criticalBoundaryField g ∧ criticalBoundaryField g ≤ π / 2 := by
  rw [criticalBoundaryField_def]
  exact ⟨(renormalizedCoupling_mem_Ioo g).1, by
    rw [← renormalizedCoupling_zero]
    exact strictAnti_renormalizedCoupling.antitone hg⟩

/-- In the weak-coupling limit `g → +∞` (`β² → 8π`), the critical boundary field collapses to
`0`. -/
theorem tendsto_criticalBoundaryField_atTop :
    Filter.Tendsto criticalBoundaryField Filter.atTop (𝓝 0) := by
  have hhalf : Filter.Tendsto (fun g : ℝ ↦ g / 2) Filter.atTop Filter.atTop :=
    Filter.tendsto_id.atTop_div_const zero_lt_two
  have harctan : Filter.Tendsto (fun g : ℝ ↦ Real.arctan (g / 2)) Filter.atTop (𝓝 (π / 2)) :=
    (Real.tendsto_arctan_atTop.comp hhalf).mono_right nhdsWithin_le_nhds
  have hsub := (tendsto_const_nhds (x := π / 2)).sub harctan
  rw [sub_self] at hsub
  rw [show criticalBoundaryField = fun g : ℝ ↦ π / 2 - Real.arctan (g / 2) from
    funext fun g ↦ (criticalBoundaryField_def g).trans (renormalizedCoupling_def g)]
  exact hsub

/-- Structure of the cylinder phase diagram (`pd2.pdf`): for `0 < u < π / 2`, Region I and Region II
are disjoint and separated by a non-empty wide-boundary-string intermediate sector containing
`φ = π / 2`; on the Luther–Emery line `u = π / 2`, Regions I and II cover `(-π, π) \ {±π / 2}`. -/
theorem regionI_regionII_partition :
    (∀ {u φ : ℝ}, 0 < u → u < π / 2 → ¬(InRegionI u φ ∧ InRegionII u φ)) ∧
    (∀ {u : ℝ}, 0 < u → u < π / 2 →
      ∃ φ : ℝ, -π < φ ∧ φ < π ∧ ¬InRegionI u φ ∧ ¬InRegionII u φ ∧ u < φ ∧ φ < π - u) ∧
    (∀ {φ : ℝ}, -π < φ → φ < π → φ ≠ π / 2 → φ ≠ -(π / 2) →
      InRegionI (π / 2) φ ∨ InRegionII (π / 2) φ) := by
  refine ⟨?_, ?_, ?_⟩
  · intro u φ _hu0 hu2 ⟨hI, hII⟩
    rw [inRegionI_iff] at hI
    rw [inRegionII_iff] at hII
    rcases hII with ⟨_, hlt⟩ | ⟨hgt, _⟩ <;> linarith
  · intro u hu0 hu2
    refine ⟨π / 2, by linarith [Real.pi_pos], by linarith [Real.pi_pos], ?_, ?_, hu2,
      by linarith⟩
    · rw [inRegionI_iff]
      rintro ⟨_, hlt⟩
      linarith
    · rw [inRegionII_iff]
      rintro (⟨_, hlt⟩ | ⟨hgt, _⟩) <;> linarith [Real.pi_pos]
  · intro φ h1 h2 hne1 hne2
    rw [inRegionI_iff, inRegionII_iff]
    rcases lt_trichotomy φ (-(π / 2)) with hlt | heq | hgt
    · right; left; exact ⟨h1, by linarith⟩
    · exact absurd heq hne2
    · rcases lt_trichotomy φ (π / 2) with hlt' | heq' | hgt'
      · left; exact ⟨hgt, hlt'⟩
      · exact absurd heq' hne1
      · right; right; exact ⟨by linarith, h2⟩

/-! ### 6. Non-Vacuity Joint-Hypothesis Witness -/

/-- Explicit witness `g = 1, m₀ = 1, Λ = 1, L = 10, φ_L = π / 6, φ_R = π / 4` inhabiting all
standing hypotheses of the regularized repulsive `A₁` regime simultaneously (`π / 3 < u < π / 2`,
`4π < β² < 8π`, `1 < γ < 3 / 2`, `0 < m`, and `InSubPhase u φ_L φ_R .A1`). -/
theorem nonvacuity_regularized_repulsive_A1 :
    ∃ g m₀ Λ L φL φR : ℝ,
      0 < g ∧ 0 < m₀ ∧ 0 ≤ Λ ∧ 0 < L ∧
      let u := renormalizedCoupling g
      π / 3 < u ∧ u < π / 2 ∧
      4 * π < luttingerBetaSq u ∧ luttingerBetaSq u < 8 * π ∧
      1 < scalingGamma u ∧ scalingGamma u < 3 / 2 ∧
      0 < solitonMass m₀ u Λ ∧
      InSubPhase u φL φR .A1 ∧
      MidGapState.ketNegOne.relEnergy (solitonMass m₀ u Λ) u φL φR <
        MidGapState.ketZeroL.relEnergy (solitonMass m₀ u Λ) u φL φR := by
  refine ⟨1, 1, 1, 10, π / 6, π / 4, one_pos, one_pos, zero_le_one, by norm_num, ?_⟩
  set u := renormalizedCoupling 1
  have hu2 : u < π / 2 := renormalizedCoupling_lt_pi_div_two one_pos
  have hu1 : π / 3 < u := by
    rw [show u = π / 2 - Real.arctan (1 / 2) from renormalizedCoupling_def 1]
    have hsqrt : Real.sqrt 3 < 2 := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
    have htan_lt : (1 / 2 : ℝ) < Real.tan (π / 6) := by
      rw [Real.tan_pi_div_six]
      exact (div_lt_div_iff₀ (by norm_num) (Real.sqrt_pos.mpr (by norm_num))).mpr (by linarith)
    have harctan : Real.arctan (1 / 2) < π / 6 := by
      calc Real.arctan (1 / 2) < Real.arctan (Real.tan (π / 6)) :=
            Real.arctan_strictMono htan_lt
        _ = π / 6 := Real.arctan_tan (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    linarith
  have hu0 : 0 < u := lt_trans (by positivity) hu1
  have hm : 0 < solitonMass 1 u 1 := solitonMass_pos one_ne_zero hu1 hu2
  have hA : InSubPhase u (π / 6) (π / 4) .A1 :=
    ⟨by positivity, by linarith, by positivity, by linarith⟩
  have hbeta := four_pi_lt_luttingerBetaSq hu0 hu2
  have hgamma := scalingGamma_mem_Ioo hu1 hu2
  exact ⟨hu1, hu2, hbeta.1, hbeta.2, hgamma.1, hgamma.2, hm, hA,
    (subPhase_A1_spectrum hm hu0 hA).1 .ketZeroL (by decide)⟩

end Papers.arxiv_2506_19771

end
