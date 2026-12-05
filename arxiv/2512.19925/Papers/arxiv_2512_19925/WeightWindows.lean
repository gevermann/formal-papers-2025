module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Caleb A. Shaw, Dmitriy Y. Anistratov,
   "Hybrid Weight Window Method for Global Time-Dependent Monte Carlo Particle Transport
   Calculations", arXiv:2512.19925v2, https://arxiv.org/abs/2512.19925v2, DOI:
   https://doi.org/10.1080/23324309.2026.2638248. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Papers.arxiv_2512_19925.Defs

/-!
# Weight Windows for Global Particle Transport

Formalization of the weight-window parameters, splitting and rouletting rules, unbiasedness,
and window-containment properties from Section 2 (`\label{sec:ww}`, lines 126–168) of Shaw and
Anistratov (`arXiv:2512.19925v2`), covering the standard Cooper–Larsen center (lines 134–136),
window bounds `\eqref{ww-c&f}` (lines 141–148), modified center `\eqref{ww-center}` (lines
162–165), and single-pass splitting/rouletting rules (lines 151–155).

## Main declarations

- Properties of `wwMaxFlux`, `wwCenterStandard`, `wwCenter`, `wwCeiling`, `wwFloor` (defined in
  `Defs`): range (`wwCenterStandard_mem_Icc_zero_one`, `wwCenter_mem_Icc`), boundary values
  (`wwCenterStandard_eq_one_of_eq_max`, `wwCenterStandard_eq_zero_of_zero`), monotonicity
  (`wwCenterStandard_mono`, `wwCenter_mono`), positive scaling invariance (`wwMaxFlux_smul`,
  `wwCenterStandard_smul`, `wwCenter_smul`), bridge identities (`wwCenter_zero_εMin`,
  `wwCenter_eq_affine_wwCenterStandard`, `wwCenterStandard_le_wwCenter`), shape preservation
  (`wwCenter_sub`, `wwCenter_shape_ratio`), and ordering lemmas.
- Properties of `splitCount`, `daughterWeight`, `rouletteSurvProb` (defined in `Defs`), together
  with `roulettePMF`, `wwTotalWeightPMF`, and `wwExpectedWeight_eq` proving exact weight
  unbiasedness.
- `split_below_floor_counterexample`: explicit counterexample at `\rho = 5/4` showing that a
  single split can place daughter weights strictly below the window floor.
- `daughterWeight_ge_wwFloor_of_goldenRatio`, `daughterWeight_ge_wwFloor_of_three_halves`,
  `daughterWeight_ge_wwFloor_iff`, and `singlePass_unbiased_and_in_window_of_three_halves`:
  sufficient and sharp width thresholds ensuring single-pass unbiasedness and window containment
  across all three branches.
- `splitThenRoulettePMF` and `splitThenRoulette_unbiased_and_in_window`: two-stage
  split-then-roulette formulation that is unbiased for all `\rho \ge 1` and keeps every surviving
  particle weight inside `[wwFloor, wwCeiling]`.

## Source correspondence

- `\label{sec:ww}` (lines 126–168): standard Cooper–Larsen center (lines 134–136:
  `wwCenterStandard`, `wwCenterStandard_mem_Icc_zero_one`, `wwCenterStandard_eq_one_of_eq_max`,
  `wwCenterStandard_eq_zero_of_zero`, `wwCenterStandard_mono`, `wwCenterStandard_smul`),
  `\eqref{ww-c&f}` / `\eqref{ww-ceiling}` / `\eqref{ww-floor}` (lines 141–148: `wwCeiling`,
  `wwFloor`), and `\eqref{ww-center}` (lines 162–165: `wwCenter`, `wwCenter_zero_εMin`,
  `wwCenter_eq_affine_wwCenterStandard`, `wwCenterStandard_le_wwCenter`, `wwCenter_smul`,
  `wwCenter_sub`).
- Splitting and rouletting rules (lines 151–155): `splitCount`, `daughterWeight`,
  `rouletteSurvProb`, `roulettePMF`, `wwTotalWeightPMF`, `wwExpectedWeight_eq`,
  `singlePass_unbiased_and_in_window_of_three_halves`.

## Formalization Notes

In Section 2 (lines 151–155) of `arXiv:2512.19925v2`, the single-pass split-or-roulette
description states that combining splitting above the ceiling (`N_d = \lceil w_P / ww_i^n \rceil`)
and rouletting below the floor keeps all resulting particle weights within
`[ww_i^{n,\mathrm{floor}}, ww_i^{n,\mathrm{ceiling}}]`. For `\rho < 3/2` (including `\rho = 1.25`
used in Section 5), splitting a particle just above the ceiling can yield daughter weights strictly
below the floor (`split_below_floor_counterexample`). We establish both the sharp threshold
`\rho \ge 3/2` (together with the golden-ratio bound) and the two-stage split-then-roulette
formulation (`splitThenRoulette_unbiased_and_in_window`), which guarantees unbiasedness and window
containment for all `\rho \ge 1`.
-/

public section

namespace Papers.arxiv_2512_19925

open scoped ENNReal

section WeightWindowParameters

@[simp]
theorem wwMaxFlux_const {I : ℕ} [NeZero I] (c : ℝ) :
    wwMaxFlux (fun _ : Fin I ↦ c) = c := by
  rw [wwMaxFlux_def]
  exact le_antisymm (Finset.sup'_le _ _ fun _ _ ↦ le_rfl)
    (Finset.le_sup' (fun _ : Fin I ↦ c) (Finset.mem_univ 0))

/-- Every cell flux is bounded above by `wwMaxFlux`. -/
theorem le_wwMaxFlux {I : ℕ} [NeZero I] (φ : Fin I → ℝ) (i : Fin I) :
    φ i ≤ wwMaxFlux φ :=
  Finset.le_sup' φ (Finset.mem_univ i)

theorem wwMaxFlux_le_iff {I : ℕ} [NeZero I] (φ : Fin I → ℝ) {M : ℝ} :
    wwMaxFlux φ ≤ M ↔ ∀ i, φ i ≤ M := by
  rw [wwMaxFlux_def, Finset.sup'_le_iff]
  simp

/-- Some spatial cell attains `wwMaxFlux`. -/
theorem exists_eq_wwMaxFlux {I : ℕ} [NeZero I] (φ : Fin I → ℝ) :
    ∃ i, φ i = wwMaxFlux φ := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty φ
  exact ⟨i, hi.symm⟩

/-- If all cell fluxes are nonnegative, `wwMaxFlux` is nonnegative. -/
theorem wwMaxFlux_nonneg {I : ℕ} [NeZero I] {φ : Fin I → ℝ} (hφ : ∀ i, 0 ≤ φ i) :
    0 ≤ wwMaxFlux φ :=
  (hφ 0).trans (le_wwMaxFlux φ 0)

/-- If some cell flux is strictly positive, `wwMaxFlux` is strictly positive. -/
theorem wwMaxFlux_pos {I : ℕ} [NeZero I] {φ : Fin I → ℝ} (hφ : ∃ i, 0 < φ i) :
    0 < wwMaxFlux φ := by
  obtain ⟨i, hi⟩ := hφ
  exact hi.trans_le (le_wwMaxFlux φ i)

@[simp, grind =]
theorem wwCenter_zero {I : ℕ} [NeZero I] (εMin : ℝ) (i : Fin I) :
    wwCenter (0 : Fin I → ℝ) εMin i = εMin := by
  simp [wwCenter_def]

@[simp, grind =]
theorem wwCenter_one_εMin {I : ℕ} [NeZero I] (φ : Fin I → ℝ) (i : Fin I) :
    wwCenter φ 1 i = 1 := by
  simp [wwCenter_def]

@[simp, grind =]
theorem wwCenter_zero_εMin {I : ℕ} [NeZero I] (φ : Fin I → ℝ) (i : Fin I) :
    wwCenter φ 0 i = wwCenterStandard φ i := by
  simp [wwCenter_def, wwCenterStandard_def]

@[simp, grind =]
theorem wwCeiling_one_right (w : ℝ) : wwCeiling w 1 = w :=
  mul_one w

@[simp, grind =]
theorem wwCeiling_zero_left (ρ : ℝ) : wwCeiling 0 ρ = 0 :=
  zero_mul ρ

@[simp, grind =]
theorem wwCeiling_zero_right (w : ℝ) : wwCeiling w 0 = 0 :=
  mul_zero w

@[simp, grind =]
theorem wwFloor_one_right (w : ℝ) : wwFloor w 1 = w :=
  div_one w

@[simp, grind =]
theorem wwFloor_zero_left (ρ : ℝ) : wwFloor 0 ρ = 0 :=
  zero_div ρ

/-- When cell fluxes are nonnegative with strictly positive maximum and `εMin ≤ 1`, every
weight window center lies in `[εMin, 1]`. -/
theorem wwCenter_mem_Icc {I : ℕ} [NeZero I] {φ : Fin I → ℝ} {εMin : ℝ}
    (hφ : ∀ j, 0 ≤ φ j) (hmax : 0 < wwMaxFlux φ) (hε : εMin ≤ 1) (i : Fin I) :
    wwCenter φ εMin i ∈ Set.Icc εMin 1 := by
  rw [Set.mem_Icc, wwCenter_def]
  have h0 : 0 ≤ φ i / wwMaxFlux φ := div_nonneg (hφ i) hmax.le
  have h1 : φ i / wwMaxFlux φ ≤ 1 := (div_le_one hmax).mpr (le_wwMaxFlux φ i)
  have hε0 : 0 ≤ 1 - εMin := sub_nonneg.mpr hε
  constructor
  · exact le_add_of_nonneg_left (mul_nonneg h0 hε0)
  · calc
      (φ i / wwMaxFlux φ) * (1 - εMin) + εMin
        ≤ 1 * (1 - εMin) + εMin := add_le_add (mul_le_mul_of_nonneg_right h1 hε0) le_rfl
      _ = 1 := by ring

/-- When `0 ≤ εMin ≤ 1`, every weight window center lies in `[0, 1]`. -/
theorem wwCenter_mem_Icc_zero_one {I : ℕ} [NeZero I] {φ : Fin I → ℝ} {εMin : ℝ}
    (hφ : ∀ j, 0 ≤ φ j) (hmax : 0 < wwMaxFlux φ) (hε0 : 0 ≤ εMin) (hε1 : εMin ≤ 1)
    (i : Fin I) : wwCenter φ εMin i ∈ Set.Icc 0 1 :=
  let hmem := wwCenter_mem_Icc hφ hmax hε1 i
  ⟨hε0.trans hmem.1, hmem.2⟩

/-- When `0 < εMin ≤ 1` and fluxes are nonnegative with positive maximum, every weight window
center is strictly positive. -/
theorem wwCenter_pos {I : ℕ} [NeZero I] {φ : Fin I → ℝ} {εMin : ℝ}
    (hφ : ∀ j, 0 ≤ φ j) (hmax : 0 < wwMaxFlux φ) (hε0 : 0 < εMin) (hε1 : εMin ≤ 1)
    (i : Fin I) : 0 < wwCenter φ εMin i :=
  hε0.trans_le (wwCenter_mem_Icc hφ hmax hε1 i).1

/-- A cell attaining the maximum flux (with strictly positive maximum) has weight window center
equal to `1`. -/
theorem wwCenter_eq_one_of_eq_max {I : ℕ} [NeZero I] {φ : Fin I → ℝ} {εMin : ℝ} {i : Fin I}
    (hmax : 0 < wwMaxFlux φ) (hφ : φ i = wwMaxFlux φ) :
    wwCenter φ εMin i = 1 := by
  rw [wwCenter_def, hφ, div_self hmax.ne', one_mul, sub_add_cancel]

/-- A cell with zero flux has weight window center equal to `εMin`. -/
theorem wwCenter_eq_εMin_of_zero {I : ℕ} [NeZero I] {φ : Fin I → ℝ} {εMin : ℝ} {i : Fin I}
    (hφ : φ i = 0) : wwCenter φ εMin i = εMin := by
  rw [wwCenter_def, hφ, zero_div, zero_mul, zero_add]

/-- Weight window centers are monotone with respect to cell flux when `εMin ≤ 1` and
`0 < wwMaxFlux φ`. -/
theorem wwCenter_mono {I : ℕ} [NeZero I] {φ : Fin I → ℝ} {εMin : ℝ} {i j : Fin I}
    (hmax : 0 < wwMaxFlux φ) (hε : εMin ≤ 1) (hij : φ i ≤ φ j) :
    wwCenter φ εMin i ≤ wwCenter φ εMin j := by
  rw [wwCenter_def, wwCenter_def]
  exact add_le_add
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hij hmax.le) (sub_nonneg.mpr hε))
    le_rfl

/-- Rescaling `wwCenter` above `εMin` recovers the exact normalized flux shape
`φ i / wwMaxFlux φ`. -/
theorem wwCenter_shape_ratio {I : ℕ} [NeZero I] {φ : Fin I → ℝ} {εMin : ℝ}
    (hε : εMin < 1) (hmax : 0 < wwMaxFlux φ) (i : Fin I) :
    (wwCenter φ εMin i - εMin) / (1 - εMin) = φ i / wwMaxFlux φ := by
  rw [wwCenter_def]
  have h1 : (1 : ℝ) - εMin ≠ 0 := sub_ne_zero.mpr hε.ne'
  have h2 : wwMaxFlux φ ≠ 0 := hmax.ne'
  field_simp [h1, h2]
  ring

/-- Nonnegative scalar homogeneity of `wwMaxFlux`. -/
theorem wwMaxFlux_smul {I : ℕ} [NeZero I] {c : ℝ} (hc : 0 ≤ c) (φ : Fin I → ℝ) :
    wwMaxFlux (c • φ) = c * wwMaxFlux φ := by
  refine le_antisymm ?_ ?_
  · rw [wwMaxFlux_le_iff]
    intro i
    exact mul_le_mul_of_nonneg_left (le_wwMaxFlux φ i) hc
  · obtain ⟨i₀, hi₀⟩ := exists_eq_wwMaxFlux φ
    calc
      c * wwMaxFlux φ = (c • φ) i₀ := by simp [hi₀]
      _ ≤ wwMaxFlux (c • φ) := le_wwMaxFlux (c • φ) i₀

/-- Nonnegative constant-multiple homogeneity of `wwMaxFlux`. -/
theorem wwMaxFlux_const_mul {I : ℕ} [NeZero I] {c : ℝ} (hc : 0 ≤ c) (φ : Fin I → ℝ) :
    wwMaxFlux (fun i ↦ c * φ i) = c * wwMaxFlux φ :=
  wwMaxFlux_smul hc φ

/-- Positive scaling invariance of weight window centers: multiplying the scalar flux field `φ`
by any `c > 0` leaves every weight window center `wwCenter φ εMin i` unchanged. -/
theorem wwCenter_smul {I : ℕ} [NeZero I] {c : ℝ} (hc : 0 < c) (φ : Fin I → ℝ)
    (εMin : ℝ) (i : Fin I) :
    wwCenter (c • φ) εMin i = wwCenter φ εMin i := by
  rw [wwCenter_def, wwCenter_def, wwMaxFlux_smul hc.le φ, Pi.smul_apply, smul_eq_mul,
    mul_div_mul_left (φ i) (wwMaxFlux φ) hc.ne']

/-- Positive constant-multiple invariance of weight window centers. -/
theorem wwCenter_const_mul {I : ℕ} [NeZero I] {c : ℝ} (hc : 0 < c) (φ : Fin I → ℝ)
    (εMin : ℝ) (i : Fin I) :
    wwCenter (fun j ↦ c * φ j) εMin i = wwCenter φ εMin i :=
  wwCenter_smul hc φ εMin i

/-- Pairwise differences of weight window centers preserve the relative flux profile
`(φ i - φ j) / wwMaxFlux φ` scaled by `1 - εMin`. -/
theorem wwCenter_sub {I : ℕ} [NeZero I] (φ : Fin I → ℝ) (εMin : ℝ) (i j : Fin I) :
    wwCenter φ εMin i - wwCenter φ εMin j = ((φ i - φ j) / wwMaxFlux φ) * (1 - εMin) := by
  rw [wwCenter_def, wwCenter_def]
  ring

/-- The modified weight window center is an affine rescaling of the standard Cooper–Larsen center
`wwCenterStandard`. -/
theorem wwCenter_eq_affine_wwCenterStandard {I : ℕ} [NeZero I] (φ : Fin I → ℝ) (εMin : ℝ)
    (i : Fin I) : wwCenter φ εMin i = wwCenterStandard φ i * (1 - εMin) + εMin := by
  rw [wwCenter_def, wwCenterStandard_def]

/-- When cell fluxes are nonnegative with strictly positive maximum, every standard Cooper–Larsen
weight window center lies in `[0, 1]`. -/
theorem wwCenterStandard_mem_Icc_zero_one {I : ℕ} [NeZero I] {φ : Fin I → ℝ}
    (hφ : ∀ j, 0 ≤ φ j) (hmax : 0 < wwMaxFlux φ) (i : Fin I) :
    wwCenterStandard φ i ∈ Set.Icc 0 1 := by
  rw [Set.mem_Icc, wwCenterStandard_def]
  exact ⟨div_nonneg (hφ i) hmax.le, (div_le_one hmax).mpr (le_wwMaxFlux φ i)⟩

/-- A cell attaining the maximum flux (with strictly positive maximum) has standard Cooper–Larsen
weight window center equal to `1`. -/
theorem wwCenterStandard_eq_one_of_eq_max {I : ℕ} [NeZero I] {φ : Fin I → ℝ} {i : Fin I}
    (hmax : 0 < wwMaxFlux φ) (hφ : φ i = wwMaxFlux φ) :
    wwCenterStandard φ i = 1 := by
  rw [wwCenterStandard_def, hφ, div_self hmax.ne']

/-- A cell with zero flux has standard Cooper–Larsen weight window center equal to `0`. -/
theorem wwCenterStandard_eq_zero_of_zero {I : ℕ} [NeZero I] {φ : Fin I → ℝ} {i : Fin I}
    (hφ : φ i = 0) : wwCenterStandard φ i = 0 := by
  rw [wwCenterStandard_def, hφ, zero_div]

/-- Standard Cooper–Larsen weight window centers are monotone with respect to cell flux when
`0 < wwMaxFlux φ`. -/
theorem wwCenterStandard_mono {I : ℕ} [NeZero I] {φ : Fin I → ℝ} {i j : Fin I}
    (hmax : 0 < wwMaxFlux φ) (hij : φ i ≤ φ j) :
    wwCenterStandard φ i ≤ wwCenterStandard φ j := by
  rw [wwCenterStandard_def, wwCenterStandard_def]
  exact div_le_div_of_nonneg_right hij hmax.le

/-- Positive scaling invariance of standard Cooper–Larsen weight window centers: multiplying the
scalar flux field `φ` by any `c > 0` leaves `wwCenterStandard φ i` unchanged. -/
theorem wwCenterStandard_smul {I : ℕ} [NeZero I] {c : ℝ} (hc : 0 < c) (φ : Fin I → ℝ)
    (i : Fin I) : wwCenterStandard (c • φ) i = wwCenterStandard φ i := by
  rw [wwCenterStandard_def, wwCenterStandard_def, wwMaxFlux_smul hc.le φ, Pi.smul_apply,
    smul_eq_mul, mul_div_mul_left (φ i) (wwMaxFlux φ) hc.ne']

/-- For nonnegative fluxes with positive maximum and `0 ≤ εMin`, the modified weight window center
is at least the standard Cooper–Larsen center. -/
theorem wwCenterStandard_le_wwCenter {I : ℕ} [NeZero I] {φ : Fin I → ℝ} {εMin : ℝ}
    (hφ : ∀ j, 0 ≤ φ j) (hmax : 0 < wwMaxFlux φ) (hε0 : 0 ≤ εMin) (i : Fin I) :
    wwCenterStandard φ i ≤ wwCenter φ εMin i := by
  have h1 : 0 ≤ 1 - wwCenterStandard φ i :=
    sub_nonneg.mpr (wwCenterStandard_mem_Icc_zero_one hφ hmax i).2
  rw [wwCenter_eq_affine_wwCenterStandard]
  linarith [mul_nonneg hε0 h1]

/-- The window floor is at most the window center when `0 ≤ w` and `1 ≤ ρ`. -/
theorem wwFloor_le_wwCenter {w ρ : ℝ} (hw : 0 ≤ w) (hρ : 1 ≤ ρ) :
    wwFloor w ρ ≤ w :=
  div_le_self hw hρ

/-- The window center is at most the window ceiling when `0 ≤ w` and `1 ≤ ρ`. -/
theorem wwCenter_le_wwCeiling {w ρ : ℝ} (hw : 0 ≤ w) (hρ : 1 ≤ ρ) :
    w ≤ wwCeiling w ρ :=
  le_mul_of_one_le_right hw hρ

/-- The window floor is at most the window ceiling when `0 ≤ w` and `1 ≤ ρ`. -/
theorem wwFloor_le_wwCeiling {w ρ : ℝ} (hw : 0 ≤ w) (hρ : 1 ≤ ρ) :
    wwFloor w ρ ≤ wwCeiling w ρ :=
  (wwFloor_le_wwCenter hw hρ).trans (wwCenter_le_wwCeiling hw hρ)

/-- For `0 < w` and `1 < ρ`, the window floor is strictly less than the window ceiling. -/
theorem wwFloor_lt_wwCeiling {w ρ : ℝ} (hw : 0 < w) (hρ : 1 < ρ) :
    wwFloor w ρ < wwCeiling w ρ :=
  (div_lt_self hw hρ).trans (lt_mul_of_one_lt_right hw hρ)

/-- For `0 < w` and `0 < ρ`, the window floor is strictly positive. -/
theorem wwFloor_pos {w ρ : ℝ} (hw : 0 < w) (hρ : 0 < ρ) :
    0 < wwFloor w ρ :=
  div_pos hw hρ

/-- For `0 < w` and `0 < ρ`, the window ceiling is strictly positive. -/
theorem wwCeiling_pos {w ρ : ℝ} (hw : 0 < w) (hρ : 0 < ρ) :
    0 < wwCeiling w ρ :=
  mul_pos hw hρ

end WeightWindowParameters

section SplittingAndRouletting

@[simp, grind =]
theorem splitCount_zero_left (wCenter : ℝ) : splitCount 0 wCenter = 0 := by
  simp [splitCount_def]

@[simp, grind =]
theorem splitCount_self {w : ℝ} (hw : w ≠ 0) : splitCount w w = 1 := by
  rw [splitCount_def, div_self hw, Nat.ceil_one]

/-- Splitting a unit-weight particle against window center `1 / N` (`0 < N`) produces `N`
daughter particles. -/
theorem splitCount_one_div {N : ℕ} (hN : 0 < N) :
    splitCount 1 (1 / (N : ℝ)) = N := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have h1 : (1 : ℝ) / (1 / (N : ℝ)) = N := by field_simp [hN_pos.ne']
  rw [splitCount_def, h1, Nat.ceil_natCast]

/-- Each daughter particle produced by splitting a unit-weight particle against `1 / N` (`0 < N`)
has weight `1 / N`. -/
theorem daughterWeight_one_div {N : ℕ} (hN : 0 < N) :
    daughterWeight 1 (1 / (N : ℝ)) = 1 / (N : ℝ) := by
  rw [daughterWeight_def, splitCount_one_div hN]

@[simp, grind =]
theorem daughterWeight_zero_left (wCenter : ℝ) : daughterWeight 0 wCenter = 0 := by
  simp [daughterWeight_def]

@[simp, grind =]
theorem rouletteSurvProb_zero_left (wCenter : ℝ) : rouletteSurvProb 0 wCenter = 0 := by
  simp [rouletteSurvProb_def]

@[simp, grind =]
theorem rouletteSurvProb_self {w : ℝ} (hw : w ≠ 0) : rouletteSurvProb w w = 1 := by
  simp [rouletteSurvProb_def, hw]

/-- A particle with positive weight split against a positive center yields at least one
daughter. -/
theorem splitCount_pos {wP wCenter : ℝ} (hw : 0 < wP) (hc : 0 < wCenter) :
    0 < splitCount wP wCenter :=
  Nat.ceil_pos.mpr (div_pos hw hc)

/-- A particle with weight above the ceiling splits into at least two daughter particles. -/
theorem splitCount_ge_two {wP wCenter ρ : ℝ} (hc : 0 < wCenter) (hρ : 1 ≤ ρ)
    (hw : wwCeiling wCenter ρ < wP) : 2 ≤ splitCount wP wCenter := by
  have h1 : (1 : ℝ) < wP / wCenter :=
    (one_lt_div hc).mpr ((wwCenter_le_wwCeiling hc.le hρ).trans_lt hw)
  exact Nat.lt_ceil.mpr (by simpa using h1)

/-- Splitting distributes the original particle weight across all daughter particles without loss
or creation of expected weight. -/
theorem split_preserves_total_weight {wP wCenter : ℝ} (hw : 0 ≤ wP) (hc : 0 < wCenter) :
    (splitCount wP wCenter : ℝ) * daughterWeight wP wCenter = wP := by
  rcases hw.eq_or_lt with rfl | hpos
  · simp
  · have hcnt : (splitCount wP wCenter : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (splitCount_pos hpos hc).ne'
    rw [daughterWeight_def, mul_div_cancel₀ _ hcnt]

/-- Every daughter particle produced by splitting has strictly positive weight when `0 < wP` and
`0 < wCenter`. -/
theorem daughterWeight_pos {wP wCenter : ℝ} (hw : 0 < wP) (hc : 0 < wCenter) :
    0 < daughterWeight wP wCenter :=
  div_pos hw (Nat.cast_pos.mpr (splitCount_pos hw hc))

/-- Each daughter particle weight never exceeds the window center. -/
theorem daughterWeight_le_wwCenter {wP wCenter : ℝ} (hw : 0 < wP) (hc : 0 < wCenter) :
    daughterWeight wP wCenter ≤ wCenter := by
  have hcnt : (0 : ℝ) < splitCount wP wCenter :=
    Nat.cast_pos.mpr (splitCount_pos hw hc)
  rw [daughterWeight_def, div_le_iff₀ hcnt]
  have hle : wP / wCenter ≤ (splitCount wP wCenter : ℝ) :=
    Nat.le_ceil (wP / wCenter)
  calc
    wP = (wP / wCenter) * wCenter := (div_mul_cancel₀ wP hc.ne').symm
    _ ≤ (splitCount wP wCenter : ℝ) * wCenter := mul_le_mul_of_nonneg_right hle hc.le
    _ = wCenter * (splitCount wP wCenter : ℝ) := mul_comm _ _

/-- Each daughter particle weight never exceeds the window ceiling when `1 ≤ ρ`. -/
theorem daughterWeight_le_wwCeiling {wP wCenter ρ : ℝ}
    (hw : 0 < wP) (hc : 0 < wCenter) (hρ : 1 ≤ ρ) :
    daughterWeight wP wCenter ≤ wwCeiling wCenter ρ :=
  (daughterWeight_le_wwCenter hw hc).trans (wwCenter_le_wwCeiling hc.le hρ)

/-- A nonnegative particle below the window floor has roulette survival probability in `[0, 1)`.
-/
theorem rouletteSurvProb_mem_Ico {wP wCenter ρ : ℝ}
    (hw0 : 0 ≤ wP) (hwf : wP < wwFloor wCenter ρ) (hc : 0 < wCenter) (hρ : 1 ≤ ρ) :
    rouletteSurvProb wP wCenter ∈ Set.Ico 0 1 := by
  rw [Set.mem_Ico, rouletteSurvProb_def]
  refine ⟨div_nonneg hw0 hc.le, (div_lt_one hc).mpr ?_⟩
  exact hwf.trans_le (wwFloor_le_wwCenter hc.le hρ)

/-- Bernoulli probability mass function for rouletting a particle of weight `0 ≤ wP ≤ wCenter`:
survives with probability `wP / wCenter` at weight `wCenter`, or is terminated (weight `0`) with
probability `1 - wP / wCenter`. -/
noncomputable def roulettePMF (wP wCenter : ℝ) (hw0 : 0 ≤ wP)
    (hwc : wP ≤ wCenter) (hc : 0 < wCenter) : PMF ℝ :=
  PMF.map (fun b : Bool ↦ if b then wCenter else 0)
    (PMF.ofFintype
      (fun b : Bool ↦
        if b then ENNReal.ofReal (rouletteSurvProb wP wCenter)
        else ENNReal.ofReal (1 - rouletteSurvProb wP wCenter))
      (by
        have hp0 : 0 ≤ rouletteSurvProb wP wCenter := div_nonneg hw0 hc.le
        have hp1 : rouletteSurvProb wP wCenter ≤ 1 := (div_le_one hc).mpr hwc
        rw [Fintype.sum_bool]
        simp only [ite_true, Bool.false_eq_true, ite_false]
        rw [← ENNReal.ofReal_add hp0 (sub_nonneg.mpr hp1), add_sub_cancel, ENNReal.ofReal_one]))

theorem roulettePMF_def (wP wCenter : ℝ) (hw0 : 0 ≤ wP)
    (hwc : wP ≤ wCenter) (hc : 0 < wCenter) :
    roulettePMF wP wCenter hw0 hwc hc =
      PMF.map (fun b : Bool ↦ if b then wCenter else 0)
        (PMF.ofFintype
          (fun b : Bool ↦
            if b then ENNReal.ofReal (rouletteSurvProb wP wCenter)
            else ENNReal.ofReal (1 - rouletteSurvProb wP wCenter))
          (by
            have hp0 : 0 ≤ rouletteSurvProb wP wCenter := div_nonneg hw0 hc.le
            have hp1 : rouletteSurvProb wP wCenter ≤ 1 := (div_le_one hc).mpr hwc
            rw [Fintype.sum_bool]
            simp only [ite_true, Bool.false_eq_true, ite_false]
            rw [← ENNReal.ofReal_add hp0 (sub_nonneg.mpr hp1), add_sub_cancel,
              ENNReal.ofReal_one])) := by rfl

@[simp, grind =]
theorem roulettePMF_apply (wP wCenter : ℝ) (hw0 : 0 ≤ wP)
    (hwc : wP ≤ wCenter) (hc : 0 < wCenter) (w : ℝ) :
    roulettePMF wP wCenter hw0 hwc hc w =
      if w = wCenter then ENNReal.ofReal (rouletteSurvProb wP wCenter)
      else if w = 0 then ENNReal.ofReal (1 - rouletteSurvProb wP wCenter)
      else 0 := by
  rw [roulettePMF_def, PMF.map_apply, tsum_fintype, Fintype.sum_bool]
  simp only [PMF.ofFintype_apply, ite_true, Bool.false_eq_true, ite_false]
  by_cases h1 : w = wCenter
  · rw [h1]
    simp [hc.ne']
  · by_cases h2 : w = 0
    · rw [h2]
      simp [hc.ne'.symm]
    · simp [h1, h2]

theorem roulettePMF_apply_center (wP wCenter : ℝ) (hw0 : 0 ≤ wP)
    (hwc : wP ≤ wCenter) (hc : 0 < wCenter) :
    roulettePMF wP wCenter hw0 hwc hc wCenter = ENNReal.ofReal (rouletteSurvProb wP wCenter) := by
  simp

theorem roulettePMF_apply_zero (wP wCenter : ℝ) (hw0 : 0 ≤ wP)
    (hwc : wP ≤ wCenter) (hc : 0 < wCenter) :
    roulettePMF wP wCenter hw0 hwc hc 0 = ENNReal.ofReal (1 - rouletteSurvProb wP wCenter) := by
  simp [hc.ne'.symm]

theorem roulettePMF_apply_of_ne (wP wCenter : ℝ) (hw0 : 0 ≤ wP)
    (hwc : wP ≤ wCenter) (hc : 0 < wCenter) {w : ℝ} (hw1 : w ≠ wCenter) (hw2 : w ≠ 0) :
    roulettePMF wP wCenter hw0 hwc hc w = 0 := by
  simp [hw1, hw2]

theorem mem_support_roulettePMF_iff (wP wCenter : ℝ) (hw0 : 0 ≤ wP)
    (hwc : wP ≤ wCenter) (hc : 0 < wCenter) (w : ℝ) :
    w ∈ (roulettePMF wP wCenter hw0 hwc hc).support ↔
      (w = wCenter ∧ 0 < wP) ∨ (w = 0 ∧ wP < wCenter) := by
  rw [PMF.mem_support_iff, roulettePMF_apply]
  by_cases h1 : w = wCenter
  · rw [h1]
    simp only [ite_true, ne_eq, ENNReal.ofReal_eq_zero, not_le, rouletteSurvProb_def,
      hc.ne', false_and, or_false, true_and]
    exact div_pos_iff_of_pos_right hc
  · by_cases h2 : w = 0
    · rw [h2]
      simp only [hc.ne'.symm, ite_false, ite_true, ne_eq, ENNReal.ofReal_eq_zero, not_le,
        rouletteSurvProb_def, sub_pos, false_and, false_or, true_and]
      exact div_lt_one hc
    · simp [h1, h2]

/-- Rouletting preserves expected particle weight: `𝔼[W] = wP`. -/
theorem roulettePMF_expectation (wP wCenter : ℝ) (hw0 : 0 ≤ wP)
    (hwc : wP ≤ wCenter) (hc : 0 < wCenter) :
    ∑' w, (roulettePMF wP wCenter hw0 hwc hc w).toReal * w = wP := by
  have hsingle :
      ∑' w, (roulettePMF wP wCenter hw0 hwc hc w).toReal * w =
        (roulettePMF wP wCenter hw0 hwc hc wCenter).toReal * wCenter := by
    refine tsum_eq_single wCenter fun w hw ↦ ?_
    by_cases hw0' : w = 0
    · simp [hw0']
    · simp [roulettePMF_apply_of_ne wP wCenter hw0 hwc hc hw hw0']
  rw [hsingle, roulettePMF_apply_center, rouletteSurvProb_def,
    ENNReal.toReal_ofReal (div_nonneg hw0 hc.le), div_mul_cancel₀ _ hc.ne']

/-- Total-weight distribution under the single-pass Section 2 split-or-roulette rule:
splits above the ceiling, roulettes below the floor, and leaves in-window weights unchanged. -/
noncomputable def wwTotalWeightPMF (wP wCenter ρ : ℝ) (hw0 : 0 ≤ wP)
    (hc : 0 < wCenter) (hρ : 1 ≤ ρ) : PMF ℝ :=
  if wwCeiling wCenter ρ < wP then
    PMF.pure ((splitCount wP wCenter : ℝ) * daughterWeight wP wCenter)
  else if hlt : wP < wwFloor wCenter ρ then
    roulettePMF wP wCenter hw0 (hlt.le.trans (wwFloor_le_wwCenter hc.le hρ)) hc
  else
    PMF.pure wP

theorem wwTotalWeightPMF_def (wP wCenter ρ : ℝ) (hw0 : 0 ≤ wP)
    (hc : 0 < wCenter) (hρ : 1 ≤ ρ) :
    wwTotalWeightPMF wP wCenter ρ hw0 hc hρ =
      if wwCeiling wCenter ρ < wP then
        PMF.pure ((splitCount wP wCenter : ℝ) * daughterWeight wP wCenter)
      else if hlt : wP < wwFloor wCenter ρ then
        roulettePMF wP wCenter hw0 (hlt.le.trans (wwFloor_le_wwCenter hc.le hρ)) hc
      else
        PMF.pure wP := by rfl

/-- Expected total weight under the single-pass split-or-roulette rule. -/
noncomputable def wwExpectedWeight (wP wCenter ρ : ℝ) (hw0 : 0 ≤ wP)
    (hc : 0 < wCenter) (hρ : 1 ≤ ρ) : ℝ :=
  ∑' w, (wwTotalWeightPMF wP wCenter ρ hw0 hc hρ w).toReal * w

theorem wwExpectedWeight_def (wP wCenter ρ : ℝ) (hw0 : 0 ≤ wP)
    (hc : 0 < wCenter) (hρ : 1 ≤ ρ) :
    wwExpectedWeight wP wCenter ρ hw0 hc hρ =
      ∑' w, (wwTotalWeightPMF wP wCenter ρ hw0 hc hρ w).toReal * w := by rfl

/-- The single-pass split-or-roulette rule is unbiased: its expected total weight equals `wP`
for every `0 ≤ wP`, `0 < wCenter`, and `1 ≤ ρ`. -/
theorem wwExpectedWeight_eq (wP wCenter ρ : ℝ) (hw0 : 0 ≤ wP)
    (hc : 0 < wCenter) (hρ : 1 ≤ ρ) :
    wwExpectedWeight wP wCenter ρ hw0 hc hρ = wP := by
  rw [wwExpectedWeight_def, wwTotalWeightPMF_def]
  split_ifs with hceil hfloor
  · have hsum :
        (splitCount wP wCenter : ℝ) * daughterWeight wP wCenter = wP :=
      split_preserves_total_weight hw0 hc
    rw [hsum]
    have hsingle :
        ∑' w, (PMF.pure wP w).toReal * w = (PMF.pure wP wP).toReal * wP := by
      refine tsum_eq_single wP fun w hw ↦ ?_
      simp [PMF.pure_apply_of_ne wP w hw]
    rw [hsingle, PMF.pure_apply_self, ENNReal.toReal_one, one_mul]
  · exact roulettePMF_expectation wP wCenter hw0 _ hc
  · have hsingle :
        ∑' w, (PMF.pure wP w).toReal * w = (PMF.pure wP wP).toReal * wP := by
      refine tsum_eq_single wP fun w hw ↦ ?_
      simp [PMF.pure_apply_of_ne wP w hw]
    rw [hsingle, PMF.pure_apply_self, ENNReal.toReal_one, one_mul]

end SplittingAndRouletting

section ErratumAndRepairs

/-- Counterexample at `ρ = 5/4` (used in the paper's numerical experiments), `wCenter = 1`, and
`wP = 13/10`: the particle exceeds the ceiling `5/4`, splits into `2` daughters, and each
daughter has weight `13/20 < 4/5 = wwFloor 1 (5/4)`. -/
theorem split_below_floor_counterexample :
    wwCeiling (1 : ℝ) (5 / 4) < 13 / 10 ∧
      splitCount (13 / 10) 1 = 2 ∧
      daughterWeight (13 / 10) 1 = 13 / 20 ∧
      daughterWeight (13 / 10) 1 < wwFloor 1 (5 / 4) := by
  have hceil : wwCeiling (1 : ℝ) (5 / 4) < 13 / 10 := by
    rw [wwCeiling_def]
    norm_num
  have hsplit : splitCount (13 / 10) 1 = 2 := by
    rw [splitCount_def, div_one, Nat.ceil_eq_iff (by norm_num)]
    norm_num
  have hd : daughterWeight (13 / 10) 1 = 13 / 20 := by
    rw [daughterWeight_def, hsplit]
    norm_num
  have hfloor : daughterWeight (13 / 10) 1 < wwFloor 1 (5 / 4) := by
    rw [hd, wwFloor_def]
    norm_num
  exact ⟨hceil, hsplit, hd, hfloor⟩

/-- Equivalence between `1 ≤ ρ ^ 2 - ρ` and the golden-ratio bound `(1 + √5) / 2 ≤ ρ` for
`1 ≤ ρ`. -/
theorem one_le_sq_sub_self_iff {ρ : ℝ} (hρ : 1 ≤ ρ) :
    1 ≤ ρ ^ 2 - ρ ↔ (1 + Real.sqrt 5) / 2 ≤ ρ := by
  have hpos1 : 0 ≤ ρ - 1 / 2 := by linarith
  have hpos2 : 0 ≤ Real.sqrt 5 / 2 := div_nonneg (Real.sqrt_nonneg 5) (by norm_num)
  have hsq : (Real.sqrt 5 / 2) ^ 2 = 5 / 4 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  constructor
  · intro h
    have h1 : (Real.sqrt 5 / 2) ^ 2 ≤ (ρ - 1 / 2) ^ 2 := by
      rw [hsq]
      linarith
    have h2 : Real.sqrt 5 / 2 ≤ ρ - 1 / 2 := (sq_le_sq₀ hpos2 hpos1).mp h1
    linarith
  · intro h
    have h2 : Real.sqrt 5 / 2 ≤ ρ - 1 / 2 := by linarith
    have h1 : (Real.sqrt 5 / 2) ^ 2 ≤ (ρ - 1 / 2) ^ 2 :=
      pow_le_pow_left₀ hpos2 h2 2
    rw [hsq] at h1
    linarith

/-- Sharp sufficient condition `3 / 2 ≤ ρ`: every particle split above the ceiling produces
daughter weights at or above the window floor. -/
theorem daughterWeight_ge_wwFloor_of_three_halves {wP wCenter ρ : ℝ}
    (hρ : 3 / 2 ≤ ρ) (hc : 0 < wCenter) (hw : wwCeiling wCenter ρ < wP) :
    wwFloor wCenter ρ ≤ daughterWeight wP wCenter := by
  have hρ_pos : 0 < ρ := by linarith
  have hw_pos : 0 < wP := (wwCeiling_pos hc hρ_pos).trans hw
  have hcnt_ge : 2 ≤ splitCount wP wCenter :=
    splitCount_ge_two hc (by linarith) hw
  have hcnt_pos : (0 : ℝ) < splitCount wP wCenter :=
    Nat.cast_pos.mpr (by omega)
  rw [wwFloor_def, daughterWeight_def, div_le_div_iff₀ hρ_pos hcnt_pos]
  by_cases h2 : splitCount wP wCenter = 2
  · rw [h2]
    have hceil_lt : wCenter * ρ < wP := by simpa [wwCeiling_def] using hw
    have hsq : (2 : ℝ) ≤ ρ ^ 2 := by nlinarith
    calc
      wCenter * ((2 : ℕ) : ℝ) = 2 * wCenter := by ring
      _ ≤ ρ ^ 2 * wCenter := mul_le_mul_of_nonneg_right hsq hc.le
      _ = (wCenter * ρ) * ρ := by ring
      _ ≤ wP * ρ := mul_le_mul_of_nonneg_right hceil_lt.le hρ_pos.le
  · have h3 : 3 ≤ splitCount wP wCenter := by omega
    have hpred_lt : ((splitCount wP wCenter - 1 : ℕ) : ℝ) < wP / wCenter := by
      have hlt : splitCount wP wCenter - 1 < splitCount wP wCenter :=
        Nat.sub_lt (by omega) zero_lt_one
      exact (Nat.lt_ceil).mp hlt
    have hw_gt : ((splitCount wP wCenter - 1 : ℕ) : ℝ) * wCenter < wP :=
      (lt_div_iff₀ hc).mp hpred_lt
    have hcast :
        ((splitCount wP wCenter - 1 : ℕ) : ℝ) = (splitCount wP wCenter : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [hcast] at hw_gt
    have hn3 : (3 : ℝ) ≤ splitCount wP wCenter := by exact_mod_cast h3
    have hkey : (splitCount wP wCenter : ℝ) ≤ ((splitCount wP wCenter : ℝ) - 1) * ρ := by
      nlinarith
    calc
      wCenter * (splitCount wP wCenter : ℝ)
        ≤ wCenter * (((splitCount wP wCenter : ℝ) - 1) * ρ) :=
          mul_le_mul_of_nonneg_left hkey hc.le
      _ = (((splitCount wP wCenter : ℝ) - 1) * wCenter) * ρ := by ring
      _ ≤ wP * ρ := mul_le_mul_of_nonneg_right hw_gt.le hρ_pos.le

/-- Golden-ratio sufficient condition `(1 + √5) / 2 ≤ ρ` (equivalently `1 ≤ ρ ^ 2 - ρ` with
`1 ≤ ρ`): every particle split above the ceiling produces daughter weights at or above the window
floor. -/
theorem daughterWeight_ge_wwFloor_of_goldenRatio {wP wCenter ρ : ℝ}
    (hρ : (1 + Real.sqrt 5) / 2 ≤ ρ) (hc : 0 < wCenter) (hw : wwCeiling wCenter ρ < wP) :
    wwFloor wCenter ρ ≤ daughterWeight wP wCenter := by
  have hsqrt5 : (2 : ℝ) ≤ Real.sqrt 5 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_le_sqrt (by norm_num)
  have h32 : 3 / 2 ≤ ρ := by linarith
  exact daughterWeight_ge_wwFloor_of_three_halves h32 hc hw

/-- Characterization of when splitting above the ceiling guarantees daughter weights remain at or
above the floor for all `0 < wCenter` and `wP > wwCeiling wCenter ρ`: this holds if and only if
`3 / 2 ≤ ρ`. -/
theorem daughterWeight_ge_wwFloor_iff {ρ : ℝ} (hρ : 1 ≤ ρ) :
    (∀ wCenter wP, 0 < wCenter → wwCeiling wCenter ρ < wP →
      wwFloor wCenter ρ ≤ daughterWeight wP wCenter) ↔ 3 / 2 ≤ ρ := by
  constructor
  · intro h
    by_contra hlt
    push Not at hlt
    have hρ_pos : 0 < ρ := by linarith
    let wP : ℝ := 1 + 3 / (2 * ρ)
    have hx_gt2 : 2 < wP := by
      have : 1 < 3 / (2 * ρ) := by
        rw [lt_div_iff₀ (by positivity)]
        linarith
      dsimp [wP]
      linarith
    have hx_lt3 : wP < 3 := by
      have : 3 / (2 * ρ) ≤ 3 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      dsimp [wP]
      linarith
    have hceil : wwCeiling 1 ρ < wP := by
      rw [wwCeiling_def, one_mul]
      linarith
    have hsplit : splitCount wP 1 = 3 := by
      rw [splitCount_def, div_one, Nat.ceil_eq_iff (by norm_num)]
      constructor
      · norm_num
        exact hx_gt2
      · norm_num
        exact hx_lt3.le
    have hle := h 1 wP one_pos hceil
    rw [wwFloor_def, daughterWeight_def, hsplit] at hle
    have hd_lt : wP / (3 : ℝ) < 1 / ρ := by
      have : 2 * ρ < 3 := by linarith
      dsimp [wP]
      rw [div_lt_div_iff₀ (by norm_num) hρ_pos]
      have hmul : (1 + 3 / (2 * ρ)) * ρ = ρ + 3 / 2 := by
        field_simp [hρ_pos.ne']
      linarith
    norm_num at hle
    rw [one_div] at hd_lt
    exact not_le_of_gt hd_lt hle
  · intro h32 wCenter wP hc hw
    exact daughterWeight_ge_wwFloor_of_three_halves h32 hc hw

/-- Sharp single-pass soundness theorem: when `3 / 2 ≤ ρ`, `0 < wCenter`, and `0 ≤ wP`, the
single-pass Section 2 split-or-roulette algorithm is unbiased (`wwExpectedWeight = wP`) and keeps
every surviving particle weight inside `[wwFloor wCenter ρ, wwCeiling wCenter ρ]` across all
three branches (splitting above the ceiling, rouletting below the floor, and keeping in-window
weights unchanged). -/
theorem singlePass_unbiased_and_in_window_of_three_halves {wP wCenter ρ : ℝ}
    (hρ : 3 / 2 ≤ ρ) (hc : 0 < wCenter) (hw0 : 0 ≤ wP) :
    wwExpectedWeight wP wCenter ρ hw0 hc (by linarith) = wP ∧
      (wwCeiling wCenter ρ < wP →
        daughterWeight wP wCenter ∈ Set.Icc (wwFloor wCenter ρ) (wwCeiling wCenter ρ)) ∧
      (∀ hlt : wP < wwFloor wCenter ρ,
        ∀ w ∈ (roulettePMF wP wCenter hw0
          (hlt.le.trans (wwFloor_le_wwCenter hc.le (by linarith))) hc).support,
          w ≠ 0 → w ∈ Set.Icc (wwFloor wCenter ρ) (wwCeiling wCenter ρ)) ∧
      (wwFloor wCenter ρ ≤ wP ∧ wP ≤ wwCeiling wCenter ρ →
        wP ∈ Set.Icc (wwFloor wCenter ρ) (wwCeiling wCenter ρ)) := by
  have hρ1 : 1 ≤ ρ := by linarith
  refine ⟨wwExpectedWeight_eq wP wCenter ρ hw0 hc hρ1, ?_, ?_, fun h ↦ h⟩
  · intro hceil
    have hw_pos : 0 < wP := (wwCeiling_pos hc (by linarith)).trans hceil
    exact ⟨daughterWeight_ge_wwFloor_of_three_halves hρ hc hceil,
      daughterWeight_le_wwCeiling hw_pos hc hρ1⟩
  · intro hlt w hw hne
    rcases (mem_support_roulettePMF_iff _ _ _ _ _ w).mp hw with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact ⟨wwFloor_le_wwCenter hc.le hρ1, wwCenter_le_wwCeiling hc.le hρ1⟩
    · exact absurd rfl hne

/-- Number of daughter particles produced by Stage 1 of the split-then-roulette rule. -/
noncomputable def splitStageCount (wP wCenter ρ : ℝ) : ℕ :=
  if wwCeiling wCenter ρ < wP then splitCount wP wCenter else 1

/-- Per-daughter weight produced by Stage 1 of the split-then-roulette rule before any Stage 2
rouletting. -/
noncomputable def splitStageWeight (wP wCenter ρ : ℝ) : ℝ :=
  if wwCeiling wCenter ρ < wP then daughterWeight wP wCenter else wP

theorem splitStageCount_def (wP wCenter ρ : ℝ) :
    splitStageCount wP wCenter ρ =
      if wwCeiling wCenter ρ < wP then splitCount wP wCenter else 1 := by rfl

theorem splitStageWeight_def (wP wCenter ρ : ℝ) :
    splitStageWeight wP wCenter ρ =
      if wwCeiling wCenter ρ < wP then daughterWeight wP wCenter else wP := by rfl

theorem splitStageWeight_nonneg {wP wCenter ρ : ℝ} (hw0 : 0 ≤ wP) :
    0 ≤ splitStageWeight wP wCenter ρ := by
  rw [splitStageWeight_def]
  split_ifs with hceil
  · exact div_nonneg hw0 (Nat.cast_nonneg _)
  · exact hw0

theorem splitStageWeight_le_wwCeiling {wP wCenter ρ : ℝ} (hc : 0 < wCenter) (hρ : 1 ≤ ρ) :
    splitStageWeight wP wCenter ρ ≤ wwCeiling wCenter ρ := by
  rw [splitStageWeight_def]
  split_ifs with hceil
  · have hw_pos : 0 < wP := (wwCeiling_pos hc (by linarith)).trans hceil
    exact daughterWeight_le_wwCeiling hw_pos hc hρ
  · exact le_of_not_gt hceil

theorem splitStage_preserves_total_weight {wP wCenter ρ : ℝ} (hw0 : 0 ≤ wP)
    (hc : 0 < wCenter) :
    (splitStageCount wP wCenter ρ : ℝ) * splitStageWeight wP wCenter ρ = wP := by
  rw [splitStageCount_def, splitStageWeight_def]
  split_ifs with hceil
  · exact split_preserves_total_weight hw0 hc
  · simp

/-- Per-daughter Stage 2 survival probability: `splitStageWeight / wCenter` when below the floor,
and `1` otherwise. -/
noncomputable def twoStageSurvProb (wP wCenter ρ : ℝ) : ℝ :=
  if splitStageWeight wP wCenter ρ < wwFloor wCenter ρ then
    rouletteSurvProb (splitStageWeight wP wCenter ρ) wCenter
  else 1

/-- Surviving daughter weight in Stage 2: `wCenter` when rouletted from below the floor, and
`splitStageWeight` otherwise. -/
noncomputable def twoStageSurvWeight (wP wCenter ρ : ℝ) : ℝ :=
  if splitStageWeight wP wCenter ρ < wwFloor wCenter ρ then
    wCenter
  else
    splitStageWeight wP wCenter ρ

theorem twoStageSurvProb_def (wP wCenter ρ : ℝ) :
    twoStageSurvProb wP wCenter ρ =
      if splitStageWeight wP wCenter ρ < wwFloor wCenter ρ then
        rouletteSurvProb (splitStageWeight wP wCenter ρ) wCenter
      else 1 := by rfl

theorem twoStageSurvWeight_def (wP wCenter ρ : ℝ) :
    twoStageSurvWeight wP wCenter ρ =
      if splitStageWeight wP wCenter ρ < wwFloor wCenter ρ then
        wCenter
      else
        splitStageWeight wP wCenter ρ := by rfl

theorem twoStageSurvProb_nonneg {wP wCenter ρ : ℝ} (hw0 : 0 ≤ wP) (hc : 0 < wCenter) :
    0 ≤ twoStageSurvProb wP wCenter ρ := by
  rw [twoStageSurvProb_def]
  split_ifs
  · exact div_nonneg (splitStageWeight_nonneg hw0) hc.le
  · norm_num

theorem twoStageSurvProb_le_one {wP wCenter ρ : ℝ} (hc : 0 < wCenter) (hρ : 1 ≤ ρ) :
    twoStageSurvProb wP wCenter ρ ≤ 1 := by
  rw [twoStageSurvProb_def]
  split_ifs with hlt
  · rw [rouletteSurvProb_def, div_le_one hc]
    exact hlt.le.trans (wwFloor_le_wwCenter hc.le hρ)
  · norm_num

theorem bernoulliTrials_sum_eq_one (n : ℕ) (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    ∑ b : Fin n → Bool,
      ∏ k, (if b k then ENNReal.ofReal q else ENNReal.ofReal (1 - q)) = 1 := by
  have hrow : ∀ _ : Fin n,
      ∑ x : Bool, (if x then ENNReal.ofReal q else ENNReal.ofReal (1 - q)) = 1 := by
    intro _
    rw [Fintype.sum_bool]
    simp only [ite_true, Bool.false_eq_true, ite_false]
    rw [← ENNReal.ofReal_add hq0 (sub_nonneg.mpr hq1), add_sub_cancel, ENNReal.ofReal_one]
  calc
    ∑ b : Fin n → Bool,
        ∏ k, (if b k then ENNReal.ofReal q else ENNReal.ofReal (1 - q))
      = ∏ k : Fin n,
          ∑ x : Bool, (if x then ENNReal.ofReal q else ENNReal.ofReal (1 - q)) :=
        (Fintype.prod_sum fun (_ : Fin n) (x : Bool) ↦
          if x then ENNReal.ofReal q else ENNReal.ofReal (1 - q)).symm
    _ = ∏ _ : Fin n, (1 : ℝ≥0∞) := Finset.prod_congr rfl fun k _ ↦ hrow k
    _ = 1 := Finset.prod_const_one

/-- Product Bernoulli probability mass function on `Fin n → Bool` with per-coordinate success
probability `q ∈ [0, 1]`. -/
noncomputable def bernoulliTrialsPMF (n : ℕ) (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    PMF (Fin n → Bool) :=
  PMF.ofFintype
    (fun b : Fin n → Bool ↦
      ∏ k, if b k then ENNReal.ofReal q else ENNReal.ofReal (1 - q))
    (bernoulliTrials_sum_eq_one n q hq0 hq1)

theorem bernoulliTrialsPMF_def (n : ℕ) (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    bernoulliTrialsPMF n q hq0 hq1 =
      PMF.ofFintype
        (fun b : Fin n → Bool ↦
          ∏ k, if b k then ENNReal.ofReal q else ENNReal.ofReal (1 - q))
        (bernoulliTrials_sum_eq_one n q hq0 hq1) := by rfl

@[simp, grind =]
theorem bernoulliTrialsPMF_apply (n : ℕ) (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (b : Fin n → Bool) :
    bernoulliTrialsPMF n q hq0 hq1 b =
      ∏ k, if b k then ENNReal.ofReal q else ENNReal.ofReal (1 - q) := by rfl

/-- Joint probability mass function over all `splitStageCount wP wCenter ρ` daughter particles
under the two-stage split-then-roulette rule:
1. If `wP > wwCeiling wCenter ρ`, split into `splitCount wP wCenter` daughters of weight
   `daughterWeight wP wCenter`; otherwise keep one particle of weight `wP`.
2. If the Stage 1 weight `w₁` lies below `wwFloor wCenter ρ`, roulette each daughter
   independently with survival probability `w₁ / wCenter` (surviving at `wCenter`, terminated at
   `0`); otherwise keep each daughter deterministically at `w₁`. -/
noncomputable def splitThenRoulettePMF (wP wCenter ρ : ℝ) (hw0 : 0 ≤ wP)
    (hc : 0 < wCenter) (hρ : 1 ≤ ρ) : PMF (Fin (splitStageCount wP wCenter ρ) → ℝ) :=
  PMF.map
    (fun (b : Fin (splitStageCount wP wCenter ρ) → Bool) k ↦
      if b k then twoStageSurvWeight wP wCenter ρ else 0)
    (bernoulliTrialsPMF (splitStageCount wP wCenter ρ) (twoStageSurvProb wP wCenter ρ)
      (twoStageSurvProb_nonneg hw0 hc) (twoStageSurvProb_le_one hc hρ))

theorem splitThenRoulettePMF_def (wP wCenter ρ : ℝ) (hw0 : 0 ≤ wP)
    (hc : 0 < wCenter) (hρ : 1 ≤ ρ) :
    splitThenRoulettePMF wP wCenter ρ hw0 hc hρ =
      PMF.map
        (fun (b : Fin (splitStageCount wP wCenter ρ) → Bool) k ↦
          if b k then twoStageSurvWeight wP wCenter ρ else 0)
        (bernoulliTrialsPMF (splitStageCount wP wCenter ρ) (twoStageSurvProb wP wCenter ρ)
          (twoStageSurvProb_nonneg hw0 hc) (twoStageSurvProb_le_one hc hρ)) := by rfl

/-- Expected total weight across all daughter particles under the two-stage split-then-roulette
rule. -/
noncomputable def splitThenRouletteExpectedWeight (wP wCenter ρ : ℝ) (hw0 : 0 ≤ wP)
    (hc : 0 < wCenter) (hρ : 1 ≤ ρ) : ℝ :=
  ∑' v, (splitThenRoulettePMF wP wCenter ρ hw0 hc hρ v).toReal * (∑ k, v k)

theorem splitThenRouletteExpectedWeight_def (wP wCenter ρ : ℝ) (hw0 : 0 ≤ wP)
    (hc : 0 < wCenter) (hρ : 1 ≤ ρ) :
    splitThenRouletteExpectedWeight wP wCenter ρ hw0 hc hρ =
      ∑' v, (splitThenRoulettePMF wP wCenter ρ hw0 hc hρ v).toReal * (∑ k, v k) := by rfl

/-- The two-stage split-then-roulette rule is unbiased for every `0 ≤ wP`, `0 < wCenter`, and
`1 ≤ ρ`: its expected total weight equals `wP`. -/
theorem splitThenRoulette_expectedWeight (wP wCenter ρ : ℝ) (hw0 : 0 ≤ wP)
    (hc : 0 < wCenter) (hρ : 1 ≤ ρ) :
    splitThenRouletteExpectedWeight wP wCenter ρ hw0 hc hρ = wP := by
  classical
  let n := splitStageCount wP wCenter ρ
  let q := twoStageSurvProb wP wCenter ρ
  let wSurv := twoStageSurvWeight wP wCenter ρ
  have hq0 : 0 ≤ q := twoStageSurvProb_nonneg hw0 hc
  have hq1 : q ≤ 1 := twoStageSurvProb_le_one hc hρ
  let g : (Fin n → Bool) → (Fin n → ℝ) := fun b k ↦ if b k then wSurv else 0
  let μ : PMF (Fin n → Bool) := bernoulliTrialsPMF n q hq0 hq1
  let pBool : Bool → ℝ≥0∞ := fun x ↦
    if x then ENNReal.ofReal q else ENNReal.ofReal (1 - q)
  have hPMF : splitThenRoulettePMF wP wCenter ρ hw0 hc hρ = μ.map g := by
    rw [splitThenRoulettePMF_def]
  let S : Finset (Fin n → ℝ) := Finset.univ.image g
  have hsupp : ∀ v ∉ S,
      (splitThenRoulettePMF wP wCenter ρ hw0 hc hρ v).toReal * (∑ k, v k) = 0 := by
    intro v hv
    have hzero : (μ.map g) v = 0 := by
      rw [PMF.map_apply]
      refine tsum_eq_zero_iff.mpr fun b ↦ ?_
      split_ifs with hveq
      · exact absurd (Finset.mem_image.mpr ⟨b, Finset.mem_univ b, hveq.symm⟩) hv
      · rfl
    rw [hPMF, hzero]
    simp
  rw [splitThenRouletteExpectedWeight_def, tsum_eq_sum hsupp]
  have hterm : ∀ v ∈ S,
      (splitThenRoulettePMF wP wCenter ρ hw0 hc hρ v).toReal * (∑ k, v k) =
        ∑ b ∈ Finset.univ.filter (fun b ↦ g b = v), (μ b).toReal * (∑ k, g b k) := by
    intro v _
    have hrewrite :
        (μ.map g) v = ∑ b ∈ Finset.univ.filter (fun b ↦ g b = v), μ b := by
      rw [PMF.map_apply, tsum_fintype, Finset.sum_filter]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      split_ifs with h1 h2 h3
      · rfl
      · exact absurd h1.symm h2
      · exact absurd h3.symm h1
      · rfl
    rw [hPMF, hrewrite, ENNReal.toReal_sum (fun b _ ↦ μ.apply_ne_top b), Finset.sum_mul]
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    rw [(Finset.mem_filter.mp hb).2]
  rw [Finset.sum_congr rfl hterm, Finset.sum_fiberwise_of_maps_to
    (fun b hb ↦ Finset.mem_image_of_mem g hb)]
  have hμ_toReal : ∀ b : Fin n → Bool,
      (μ b).toReal = ∏ k, (pBool (b k)).toReal := fun b ↦ by
    change (∏ k, pBool (b k)).toReal = _
    exact ENNReal.toReal_prod Finset.univ fun k ↦ pBool (b k)
  have hsum_b :
      ∑ b : Fin n → Bool, (μ b).toReal * (∑ k, g b k) =
        ∑ k : Fin n, ∑ b : Fin n → Bool,
          ∏ j : Fin n, if j = k then (if b j then (pBool true).toReal * wSurv else 0)
            else (pBool (b j)).toReal := by
    calc
      ∑ b : Fin n → Bool, (μ b).toReal * (∑ k, g b k)
        = ∑ b : Fin n → Bool, ∑ k : Fin n, (μ b).toReal * g b k := by
            refine Finset.sum_congr rfl fun b _ ↦ Finset.mul_sum _ _ _
      _ = ∑ k : Fin n, ∑ b : Fin n → Bool, (μ b).toReal * g b k := Finset.sum_comm
      _ = ∑ k : Fin n, ∑ b : Fin n → Bool,
            ∏ j : Fin n, if j = k then (if b j then (pBool true).toReal * wSurv else 0)
              else (pBool (b j)).toReal := by
            refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
            rw [hμ_toReal b]
            dsimp [g]
            by_cases hbk : b k = true
            · have hsplit :
                  (∏ j : Fin n, (pBool (b j)).toReal) * wSurv =
                    (∏ j ∈ Finset.univ.erase k, (pBool (b j)).toReal) *
                      ((pBool true).toReal * wSurv) := by
                rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ (pBool (b j)).toReal)
                  (Finset.mem_univ k), hbk]
                ring
              have hprod :
                  (∏ j : Fin n, if j = k then (if b j then (pBool true).toReal * wSurv else 0)
                    else (pBool (b j)).toReal) =
                    (∏ j ∈ Finset.univ.erase k, (pBool (b j)).toReal) *
                      ((pBool true).toReal * wSurv) := by
                rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
                simp only [ite_true, hbk, mul_comm]
                congr 1
                refine Finset.prod_congr rfl fun j hj ↦ ?_
                exact ite_eq_right_iff.mpr fun hjk ↦ absurd hjk (Finset.ne_of_mem_erase hj)
              simpa [hbk] using hsplit.trans hprod.symm
            · have hbkf : b k = false := Bool.eq_false_iff.mpr hbk
              have hprod0 :
                  (∏ j : Fin n, if j = k then (if b j then (pBool true).toReal * wSurv else 0)
                    else (pBool (b j)).toReal) = 0 := by
                refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
                simp [hbkf]
              rw [hprod0]
              simp [hbkf]
  rw [hsum_b]
  have hr_sum : (pBool true).toReal + (pBool false).toReal = 1 := by
    simp [pBool, ENNReal.toReal_ofReal hq0, ENNReal.toReal_ofReal (sub_nonneg.mpr hq1)]
  have hinner : ∀ k : Fin n,
      (∑ b : Fin n → Bool,
        ∏ j : Fin n, if j = k then (if b j then (pBool true).toReal * wSurv else 0)
          else (pBool (b j)).toReal) = (pBool true).toReal * wSurv := by
    intro k
    rw [← Fintype.prod_sum (fun j x ↦
      if j = k then (if x then (pBool true).toReal * wSurv else 0) else (pBool x).toReal)]
    refine (Finset.prod_eq_single k ?_ (fun hk ↦ absurd (Finset.mem_univ k) hk)).trans ?_
    · intro j _ hjk
      simp [hjk, hr_sum]
    · simp
  simp_rw [hinner, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have hq_real : (pBool true).toReal = q := by
    simp [pBool, ENNReal.toReal_ofReal hq0]
  rw [hq_real]
  have hqw : q * wSurv = splitStageWeight wP wCenter ρ := by
    dsimp [q, wSurv]
    rw [twoStageSurvProb_def, twoStageSurvWeight_def]
    split_ifs
    · rw [rouletteSurvProb_def, div_mul_cancel₀ _ hc.ne']
    · rw [one_mul]
  rw [hqw]
  exact splitStage_preserves_total_weight hw0 hc

/-- Every surviving daughter particle produced by the two-stage split-then-roulette rule has
weight in `[wwFloor wCenter ρ, wwCeiling wCenter ρ]`. -/
theorem splitThenRoulette_mem_window (wP wCenter ρ : ℝ) (hw0 : 0 ≤ wP)
    (hc : 0 < wCenter) (hρ : 1 ≤ ρ)
    {v : Fin (splitStageCount wP wCenter ρ) → ℝ}
    (hv : v ∈ (splitThenRoulettePMF wP wCenter ρ hw0 hc hρ).support)
    (k : Fin (splitStageCount wP wCenter ρ)) (hk : v k ≠ 0) :
    v k ∈ Set.Icc (wwFloor wCenter ρ) (wwCeiling wCenter ρ) := by
  rw [PMF.mem_support_iff, splitThenRoulettePMF_def, PMF.map_apply] at hv
  have hex : ∃ b : Fin (splitStageCount wP wCenter ρ) → Bool,
      v = (fun k ↦ if b k then twoStageSurvWeight wP wCenter ρ else 0) := by
    by_contra hnone
    push Not at hnone
    apply hv
    refine tsum_eq_zero_iff.mpr fun b ↦ ?_
    split_ifs with heq
    · exact absurd heq (hnone b)
    · rfl
  obtain ⟨b, rfl⟩ := hex
  have hbk : b k = true := by
    by_contra hbf
    have hfalse : b k = false := Bool.eq_false_iff.mpr hbf
    apply hk
    simp [hfalse]
  simp only [hbk, ↓reduceIte]
  rw [twoStageSurvWeight_def]
  split_ifs with hlt
  · exact ⟨wwFloor_le_wwCenter hc.le hρ, wwCenter_le_wwCeiling hc.le hρ⟩
  · exact ⟨le_of_not_gt hlt, splitStageWeight_le_wwCeiling hc hρ⟩

/-- Combined soundness theorem for the two-stage split-then-roulette repair: for all `0 ≤ wP`,
`0 < wCenter`, and `1 ≤ ρ`, expected total weight equals `wP` and every surviving daughter
weight lies inside `[wwFloor wCenter ρ, wwCeiling wCenter ρ]`. -/
theorem splitThenRoulette_unbiased_and_in_window (wP wCenter ρ : ℝ) (hw0 : 0 ≤ wP)
    (hc : 0 < wCenter) (hρ : 1 ≤ ρ) :
    splitThenRouletteExpectedWeight wP wCenter ρ hw0 hc hρ = wP ∧
      ∀ v ∈ (splitThenRoulettePMF wP wCenter ρ hw0 hc hρ).support,
        ∀ k : Fin (splitStageCount wP wCenter ρ),
          v k ≠ 0 → v k ∈ Set.Icc (wwFloor wCenter ρ) (wwCeiling wCenter ρ) :=
  ⟨splitThenRoulette_expectedWeight wP wCenter ρ hw0 hc hρ,
    fun _ hv k hk ↦ splitThenRoulette_mem_window wP wCenter ρ hw0 hc hρ hv k hk⟩

end ErratumAndRepairs

end Papers.arxiv_2512_19925
