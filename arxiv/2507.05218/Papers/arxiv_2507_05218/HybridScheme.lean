module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Moreno Pintore and Bruno Després,
"A 3D Machine Learning based Volume Of Fluid scheme without explicit interface reconstruction",
arXiv:2507.05218 (v1), https://arxiv.org/abs/2507.05218. Original paper copyright (c) 2025 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Data.Set.Card
public import Papers.arxiv_2507_05218.BenchmarkFields
public import Papers.arxiv_2507_05218.ProjectedScheme

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Reference Advection Schemes, Variable-Velocity Normalization, and Hybrid VOF-ML Scheme

Formalization of the reference advection schemes (upwind and limited downwind), the Section 4.3
variable-velocity two-fluid mass-conservation normalization wired to `vofmlFinalFluxANN` and
`test3Velocity`, and the Appendix B hybrid mixed-cell VOF-ML / Limited Downwind scheme from
Sections 4, 4.3, and Appendix B (`\label{sec:hybrid-vof}`) of Moreno Pintore and Bruno Després,
*A 3D Machine Learning based Volume Of Fluid scheme without explicit interface reconstruction*
(`arXiv:2507.05218v1`, `main.tex`), proved under standard Lean
axioms.

## Main declarations

- **Reference schemes (upwind and limited downwind)**: `upwindFlux`, `upwindFlux_def`,
  `sweepX_upwind_courant_one`, `sweepY_upwind_courant_one`, `sweepZ_upwind_courant_one`,
  `splitStep3D_upwind_courant_one`, `limitedDownwindFlux`, `limitedDownwindFlux_def`,
  `limitedDownwindFlux_mem_fluxBounds`, `limitedDownwindFlux_of_eq_zero`,
  `limitedDownwindFlux_of_eq_one`, `limitedDownwindFlux_one_sub`,
  `sweepX_limitedDownwind_mem_Icc`, `splitStep3D_limitedDownwind_mem_Icc`, `sharpStepProfile`,
  `sweepX_limitedDownwind_sharp_interface`, `sweepX_limitedDownwind_sharp_interface_mass_shift`,
  `sharpRiseProfile`, `sweepX_limitedDownwind_sharp_interface_rise`.
- **Variable-velocity two-fluid normalization (Section 4.3, Test 3)**: `varSweepX`, `varSweepA`,
  `varSweepB`, `normalizeTwoFluid`, `varSweepA_nonneg`, `varSweepB_nonneg`,
  `varSweepA_add_varSweepB`, `varSweep_sum_pos_of_lt_one`, `varSweep_sum_pos_of_le`,
  `normalizeTwoFluid_mem_Icc_and_sum_eq_one`, `normalizeTwoFluid_varSweep_bounds`,
  `normalizeTwoFluid_varSweep_of_eq`, `sum_varSweepA_of_conservative`,
  `exists_varSweep_sum_zero_at_courant_one`, `normalizeTwoFluid_varSweep_vofmlFinalFluxANN`,
  `normalizeTwoFluid_varSweep_test3Velocity_vofmlFinalFluxANN`.
- **Hybridization and mixed-cell metrics (Appendix B & Section 4)**: `IsMixedCell`, `IsPureCell`,
  `isMixedCell_complement_iff`, `isPureCell_zero`, `isPureCell_one`, `mixedCellCount`,
  `mixedCellCount_le_card_cube`, `mixedCellRatio`, `mixedCellRatio_nonneg`,
  `mixedCellRatio_le_one`, `mixedCellGrowthRatio`, `mixedCellGrowthRatio_self`, `downwindCell`,
  `hybridVofmlFluxBy`, `hybridVofmlFlux`, `hybridVofmlFinalFluxANN`,
  `hybridVofmlFlux_of_isPureCell`, `hybridVofmlFlux_of_eq_zero`, `hybridVofmlFlux_of_eq_one`,
  `hybridVofmlFluxBy_mem_fluxBounds`, `hybridVofmlFlux_mem_fluxBounds`,
  `hybridVofmlFinalFluxANN_add_complement`, `hybridVofmlSplitStep3D`,
  `hybridVofmlSplitStep3D_mem_Icc`, `iterate_hybridVofmlSplitStep3D_mem_Icc`,
  `sum_hybridVofmlSplitStep3D`, `hybridVofmlFinalSplitStep3D_witness`.

## Source correspondence

From `main.tex` (`arXiv:2507.05218v1`):

- Section 4 (lines 924–929, 1016–1043): `upwindFlux`, `splitStep3D_upwind_courant_one`,
  `limitedDownwindFlux`, `sweepX_limitedDownwind_sharp_interface`,
  `sweepX_limitedDownwind_sharp_interface_mass_shift`,
  `sweepX_limitedDownwind_sharp_interface_rise`, `mixedCellCount`, `mixedCellRatio`,
  `mixedCellGrowthRatio`.
- Section 4.3 (Test 3, lines 1151–1167): `varSweepX`, `varSweepA`, `varSweepB`,
  `normalizeTwoFluid`, `normalizeTwoFluid_varSweep_bounds`, `normalizeTwoFluid_varSweep_of_eq`,
  `sum_varSweepA_of_conservative`, `exists_varSweep_sum_zero_at_courant_one`,
  `normalizeTwoFluid_varSweep_vofmlFinalFluxANN`,
  `normalizeTwoFluid_varSweep_test3Velocity_vofmlFinalFluxANN`.
- Appendix B (`\label{sec:hybrid-vof}`, lines 1348–1361): `IsMixedCell`, `IsPureCell`,
  `hybridVofmlFluxBy`, `hybridVofmlFlux`, `hybridVofmlFinalFluxANN`,
  `hybridVofmlFinalFluxANN_add_complement`, `hybridVofmlSplitStep3D`,
  `hybridVofmlSplitStep3D_mem_Icc`, `iterate_hybridVofmlSplitStep3D_mem_Icc`,
  `sum_hybridVofmlSplitStep3D`, `hybridVofmlFinalSplitStep3D_witness`.
-/

public section

namespace Papers.arxiv_2507_05218

/-! ### 1. Reference Schemes (Upwind & Limited Downwind) and Exact Advection -/

section ReferenceSchemes

/-- First-order upwind numerical flux `f = α_up`. -/
def upwindFlux (α : ℝ) : ℝ := α
lemma upwindFlux_def (α : ℝ) : upwindFlux α = α := by rfl

section UpwindExactness
variable {I : Type*} [AddCommGroup I] [One I]

/-- Exact translation by one cell for `sweepX` with upwind flux at `βx = 1`. -/
theorem sweepX_upwind_courant_one (α : I → I → I → ℝ) (i j k : I) :
    sweepX 1 α (fun a b c ↦ upwindFlux (α a b c)) i j k = α (i - 1) j k := by
  simp only [sweepX_apply, upwindFlux_def]; ring

/-- Exact translation by one cell for `sweepY` with upwind flux at `βy = 1`. -/
theorem sweepY_upwind_courant_one (α : I → I → I → ℝ) (i j k : I) :
    sweepY 1 α (fun a b c ↦ upwindFlux (α a b c)) i j k = α i (j - 1) k := by
  simp only [sweepY_apply, upwindFlux_def]; ring

/-- Exact translation by one cell for `sweepZ` with upwind flux at `βz = 1`. -/
theorem sweepZ_upwind_courant_one (α : I → I → I → ℝ) (i j k : I) :
    sweepZ 1 α (fun a b c ↦ upwindFlux (α a b c)) i j k = α i j (k - 1) := by
  simp only [sweepZ_apply, upwindFlux_def]; ring

/-- Exact diagonal shift `(i, j, k) ↦ (i - 1, j - 1, k - 1)` for 3D upwind splitting at unit
Courant numbers `βx = βy = βz = 1`. -/
theorem splitStep3D_upwind_courant_one (α : I → I → I → ℝ) (i j k : I) :
    let αx := sweepX 1 α (fun a b c ↦ upwindFlux (α a b c))
    let αy := sweepY 1 αx (fun a b c ↦ upwindFlux (αx a b c))
    sweepZ 1 αy (fun a b c ↦ upwindFlux (αy a b c)) i j k = α (i - 1) (j - 1) (k - 1) := by
  dsimp only; rw [sweepZ_upwind_courant_one, sweepY_upwind_courant_one, sweepX_upwind_courant_one]

end UpwindExactness

/-- Limited downwind numerical flux clamping `αDown` to
`[fluxLowerBound β αUp, fluxUpperBound β αUp]`. -/
noncomputable def limitedDownwindFlux (β αUp αDown : ℝ) : ℝ :=
  clampIcc (fluxLowerBound β αUp) (fluxUpperBound β αUp) αDown

lemma limitedDownwindFlux_def (β αUp αDown : ℝ) :
    limitedDownwindFlux β αUp αDown =
      clampIcc (fluxLowerBound β αUp) (fluxUpperBound β αUp) αDown := by rfl

/-- Under `0 ≤ β ≤ 1` and `αUp ∈ [0, 1]`, `limitedDownwindFlux β αUp αDown` lies in
`[fluxLowerBound β αUp, fluxUpperBound β αUp]`. -/
theorem limitedDownwindFlux_mem_fluxBounds {β αUp : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hαUp : αUp ∈ Set.Icc 0 1) (αDown : ℝ) :
    limitedDownwindFlux β αUp αDown ∈
      Set.Icc (fluxLowerBound β αUp) (fluxUpperBound β αUp) :=
  clampIcc_mem_Icc (fluxLowerBound_le_fluxUpperBound hβ0 hβ1 hαUp.1 hαUp.2) αDown

/-- On an empty upwind cell (`αUp = 0`) with `0 < β ≤ 1`, `limitedDownwindFlux` evaluates to `0`. -/
theorem limitedDownwindFlux_of_eq_zero {β : ℝ} (hβ : 0 < β) (hβ1 : β ≤ 1) (αDown : ℝ) :
    limitedDownwindFlux β 0 αDown = 0 := by
  rw [limitedDownwindFlux_def, fluxLowerBound_zero_eq_zero hβ.le hβ1,
    fluxUpperBound_zero_eq_zero hβ, clampIcc_self]

/-- On a full upwind cell (`αUp = 1`) with `0 < β ≤ 1`, `limitedDownwindFlux` evaluates to `1`. -/
theorem limitedDownwindFlux_of_eq_one {β : ℝ} (hβ : 0 < β) (hβ1 : β ≤ 1) (αDown : ℝ) :
    limitedDownwindFlux β 1 αDown = 1 := by
  rw [limitedDownwindFlux_def, fluxLowerBound_one_eq_one hβ,
    fluxUpperBound_one_eq_one hβ.le hβ1, clampIcc_self]

/-- Fluid-switch additivity of the Limited Downwind flux under `0 ≤ β ≤ 1` and `αUp ∈ [0, 1]`. -/
theorem limitedDownwindFlux_one_sub {β αUp : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hαUp : αUp ∈ Set.Icc 0 1) (αDown : ℝ) :
    limitedDownwindFlux β (1 - αUp) (1 - αDown) = 1 - limitedDownwindFlux β αUp αDown := by
  rw [limitedDownwindFlux_def, limitedDownwindFlux_def, fluxLowerBound_one_sub,
    fluxUpperBound_one_sub,
    clampIcc_one_sub (fluxLowerBound_le_fluxUpperBound hβ0 hβ1 hαUp.1 hαUp.2)]

/-- Bound preservation on `[0, 1]` for a 1D `x`-sweep using `limitedDownwindFlux`. -/
theorem sweepX_limitedDownwind_mem_Icc {I : Type*} [AddCommGroup I] [One I]
    {βx : ℝ} (hβ0 : 0 ≤ βx) (hβ1 : βx ≤ 1) {α : I → I → I → ℝ}
    (hα : ∀ i j k, α i j k ∈ Set.Icc 0 1) (i j k : I) :
    sweepX βx α (fun a b c ↦ limitedDownwindFlux βx (α a b c) (α (a + 1) b c)) i j k ∈
      Set.Icc 0 1 :=
  sweepX_mem_Icc hβ0 hα
    (fun a b c ↦ limitedDownwindFlux_mem_fluxBounds hβ0 hβ1 (hα a b c) (α (a + 1) b c)) i j k

/-- Bound preservation on `[0, 1]` for full 3D splitting using `limitedDownwindFlux`. -/
theorem splitStep3D_limitedDownwind_mem_Icc {I : Type*} [AddCommGroup I] [One I]
    {βx βy βz : ℝ} (hx0 : 0 ≤ βx) (hx1 : βx ≤ 1)
    (hy0 : 0 ≤ βy) (hy1 : βy ≤ 1) (hz0 : 0 ≤ βz) (hz1 : βz ≤ 1)
    {α : I → I → I → ℝ} (hα : ∀ i j k, α i j k ∈ Set.Icc 0 1) (i j k : I) :
    let αx := sweepX βx α (fun a b c ↦ limitedDownwindFlux βx (α a b c) (α (a + 1) b c))
    let αy := sweepY βy αx (fun a b c ↦ limitedDownwindFlux βy (αx a b c) (αx a (b + 1) c))
    sweepZ βz αy (fun a b c ↦ limitedDownwindFlux βz (αy a b c) (αy a b (c + 1))) i j k ∈
      Set.Icc 0 1 := by
  let αx := sweepX βx α (fun a b c ↦ limitedDownwindFlux βx (α a b c) (α (a + 1) b c))
  have hx : ∀ a b c, αx a b c ∈ Set.Icc 0 1 := sweepX_limitedDownwind_mem_Icc hx0 hx1 hα
  have hy : ∀ a b c, sweepY βy αx
      (fun u v w ↦ limitedDownwindFlux βy (αx u v w) (αx u (v + 1) w)) a b c ∈ Set.Icc 0 1 :=
    sweepY_mem_Icc hy0 hx fun a b c ↦ limitedDownwindFlux_mem_fluxBounds hy0 hy1 (hx a b c) _
  exact sweepZ_mem_Icc hz0 hy
    (fun a b c ↦ limitedDownwindFlux_mem_fluxBounds hz0 hz1 (hy a b c) _) i j k

/-- 1D trailing sharp step interface profile on `ℤ`: `1` for `i < i₀`, `γ` at `i = i₀`, and
`0` for `i > i₀`. -/
def sharpStepProfile (i₀ : ℤ) (γ : ℝ) (i : ℤ) : ℝ :=
  if i < i₀ then 1 else if i = i₀ then γ else 0

lemma sharpStepProfile_def (i₀ : ℤ) (γ : ℝ) (i : ℤ) :
    sharpStepProfile i₀ γ i = if i < i₀ then 1 else if i = i₀ then γ else 0 := by rfl

private lemma limitedDownwindFlux_sharpStepProfile {i₀ : ℤ} {β γ : ℝ}
    (hβ : 0 < β) (hβ1 : β ≤ 1) (hγ : γ ∈ Set.Icc 0 1) (i : ℤ) :
    limitedDownwindFlux β (sharpStepProfile i₀ γ i) (sharpStepProfile i₀ γ (i + 1)) =
      if i < i₀ then 1 else if i = i₀ then fluxLowerBound β γ else 0 := by
  rw [limitedDownwindFlux_def]
  rcases lt_trichotomy i i₀ with hlt | heq | hgt
  · have hi : sharpStepProfile i₀ γ i = 1 := by rw [sharpStepProfile_def, ite_eq_left hlt]
    rw [ite_eq_left hlt, hi, fluxLowerBound_one_eq_one hβ,
      fluxUpperBound_one_eq_one hβ.le hβ1, clampIcc_self]
  · rw [heq]
    have hi : sharpStepProfile i₀ γ i₀ = γ := by simp [sharpStepProfile_def]
    have hi1 : sharpStepProfile i₀ γ (i₀ + 1) = 0 := by
      simp [sharpStepProfile_def, show ¬ (i₀ + 1 < i₀) by omega, show i₀ + 1 ≠ i₀ by omega]
    rw [ite_eq_right (lt_irrefl i₀), ite_eq_left rfl, hi, hi1]
    exact clampIcc_eq_lo (fluxLowerBound_le_fluxUpperBound hβ.le hβ1 hγ.1 hγ.2)
      (fluxLowerBound_nonneg β γ)
  · have hi : sharpStepProfile i₀ γ i = 0 := by
      simp [sharpStepProfile_def, show ¬ (i < i₀) by omega, show i ≠ i₀ by omega]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), hi,
      fluxLowerBound_zero_eq_zero hβ.le hβ1, fluxUpperBound_zero_eq_zero hβ, clampIcc_self]

/-- Exact advection of a 1D grid-aligned sharp step interface (`sharpStepProfile i₀ γ`) on `ℤ`
for every Courant number `β ∈ [0, 1]` and fractional cell fill `γ ∈ [0, 1]` using the limited
downwind scheme. -/
theorem sweepX_limitedDownwind_sharp_interface {i₀ : ℤ} {β γ : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hγ : γ ∈ Set.Icc 0 1)
    (α : ℤ → ℤ → ℤ → ℝ) (hα : ∀ i j k, α i j k = sharpStepProfile i₀ γ i) (i j k : ℤ) :
    sweepX β α (fun a b c ↦ limitedDownwindFlux β (α a b c) (α (a + 1) b c)) i j k =
      if γ + β ≤ 1 then (if i < i₀ then 1 else if i = i₀ then γ + β else 0)
      else (if i ≤ i₀ then 1 else if i = i₀ + 1 then γ + β - 1 else 0) := by
  rw [sweepX_apply]; simp_rw [hα]
  rcases eq_or_lt_of_le hβ0 with rfl | hβ
  · have hle : γ + 0 ≤ 1 := by simpa using hγ.2
    rw [ite_eq_left hle]; simp only [zero_mul, sub_zero, add_zero, sharpStepProfile_def]
  · have hf := limitedDownwindFlux_sharpStepProfile (i₀ := i₀) hβ hβ1 hγ
    rw [hf i, hf (i - 1)]
    rcases le_or_gt (γ + β) 1 with hle | hgt
    · rw [ite_eq_left hle]
      have hfl : fluxLowerBound β γ = 0 := by
        rw [fluxLowerBound_of_pos hβ, max_eq_left]; rw [sub_nonpos, le_div_iff₀ hβ]; linarith
      rw [hfl]
      rcases lt_trichotomy i i₀ with hlt | rfl | hlt
      · simp [sharpStepProfile_def, hlt, show i - 1 < i₀ by omega]
      · simp [sharpStepProfile_def, show i - 1 < i by omega]
      · by_cases h1 : i = i₀ + 1
        · subst h1; simp [sharpStepProfile_def, show ¬ (i₀ + 1 < i₀) by omega,
            show i₀ + 1 ≠ i₀ by omega, show i₀ + 1 - 1 = i₀ by omega]
        · simp [sharpStepProfile_def, show ¬ (i < i₀) by omega, show i ≠ i₀ by omega,
            show ¬ (i - 1 < i₀) by omega, show i - 1 ≠ i₀ by omega]
    · rw [ite_eq_right (not_le.mpr hgt)]
      have hfl : fluxLowerBound β γ = 1 - (1 - γ) / β := by
        rw [fluxLowerBound_of_pos hβ, max_eq_right]; rw [sub_nonneg, div_le_one hβ]; linarith
      have hmul : β * fluxLowerBound β γ = γ + β - 1 := by
        rw [hfl]; field_simp [hβ.ne']; ring
      rcases lt_trichotomy i i₀ with hlt | rfl | hlt
      · simp [sharpStepProfile_def, hlt, show i ≤ i₀ by omega, show i - 1 < i₀ by omega]
      · simp only [sharpStepProfile_def, lt_irrefl, ↓reduceIte, le_rfl, sub_lt_self_iff,
          zero_lt_one]
        rw [mul_sub, hmul]; ring
      · by_cases h1 : i = i₀ + 1
        · subst h1
          simp only [sharpStepProfile_def, show ¬ (i₀ + 1 < i₀) by omega,
            show i₀ + 1 ≠ i₀ by omega, show ¬ (i₀ + 1 ≤ i₀) by omega,
            show i₀ + 1 - 1 = i₀ by omega, ite_eq_right (lt_irrefl i₀), ↓reduceIte]
          rw [zero_sub, mul_sub, mul_zero, zero_sub, neg_neg, hmul]
        · simp [sharpStepProfile_def, show ¬ (i < i₀) by omega, show i ≠ i₀ by omega,
            show ¬ (i ≤ i₀) by omega, h1, show ¬ (i - 1 < i₀) by omega, show i - 1 ≠ i₀ by omega]

/-- Exact discrete mass shift `+β` across a finite interval `[a, b]` bracketing `i₀` and
`i₀ + 1` under one step of the limited downwind scheme. -/
theorem sweepX_limitedDownwind_sharp_interface_mass_shift {i₀ a b : ℤ} (ha : a < i₀)
    (hb : i₀ + 1 ≤ b) {β γ : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hγ : γ ∈ Set.Icc 0 1)
    (α : ℤ → ℤ → ℤ → ℝ) (hα : ∀ i j k, α i j k = sharpStepProfile i₀ γ i) (j k : ℤ) :
    ∑ i ∈ Finset.Icc a b,
      (sweepX β α (fun u v w ↦ limitedDownwindFlux β (α u v w) (α (u + 1) v w)) i j k - α i j k) =
      β := by
  have hstep := fun i ↦ sweepX_limitedDownwind_sharp_interface hβ0 hβ1 hγ α hα i j k
  simp_rw [hstep, hα _ j k]
  rcases le_or_gt (γ + β) 1 with hle | hgt
  · have hterm : ∀ i : ℤ,
        (if γ + β ≤ 1 then (if i < i₀ then (1 : ℝ) else if i = i₀ then γ + β else 0)
         else (if i ≤ i₀ then 1 else if i = i₀ + 1 then γ + β - 1 else 0)) -
          sharpStepProfile i₀ γ i = if i = i₀ then β else 0 := by
      intro i; rw [ite_eq_left hle, sharpStepProfile_def]
      rcases lt_trichotomy i i₀ with hlt | rfl | hgt'
      · simp [hlt, ne_of_lt hlt]
      · simp
      · simp [not_lt.mpr hgt'.le, hgt'.ne']
    simp_rw [hterm]
    exact (Finset.sum_eq_single i₀ (fun _ _ hne ↦ ite_eq_right hne)
      (fun hmem ↦ absurd (Finset.mem_Icc.mpr ⟨ha.le, by omega⟩) hmem)).trans (ite_eq_left rfl)
  · have hterm : ∀ i : ℤ,
        (if γ + β ≤ 1 then (if i < i₀ then (1 : ℝ) else if i = i₀ then γ + β else 0)
         else (if i ≤ i₀ then 1 else if i = i₀ + 1 then γ + β - 1 else 0)) -
          sharpStepProfile i₀ γ i =
        (if i = i₀ then 1 - γ else 0) + (if i = i₀ + 1 then γ + β - 1 else 0) := by
      intro i; rw [ite_eq_right (not_le.mpr hgt), sharpStepProfile_def]
      rcases lt_trichotomy i i₀ with hlt | rfl | hgt'
      · simp [hlt, hlt.le, hlt.ne, show i ≠ i₀ + 1 by omega]
      · simp [show i ≠ i + 1 by omega]
      · by_cases h1 : i = i₀ + 1
        · subst h1; simp [show ¬ (i₀ + 1 ≤ i₀) by omega, show ¬ (i₀ + 1 < i₀) by omega,
            show i₀ + 1 ≠ i₀ by omega]
        · simp [show ¬ (i ≤ i₀) by omega, show ¬ (i < i₀) by omega, hgt'.ne', h1]
    have hs1 : ∑ i ∈ Finset.Icc a b, (if i = i₀ then 1 - γ else 0) = 1 - γ :=
      (Finset.sum_eq_single i₀ (fun _ _ hne ↦ ite_eq_right hne)
        (fun hmem ↦ absurd (Finset.mem_Icc.mpr ⟨ha.le, by omega⟩) hmem)).trans (ite_eq_left rfl)
    have hs2 : ∑ i ∈ Finset.Icc a b, (if i = i₀ + 1 then γ + β - 1 else 0) = γ + β - 1 :=
      (Finset.sum_eq_single (i₀ + 1) (fun _ _ hne ↦ ite_eq_right hne)
        (fun hmem ↦ absurd (Finset.mem_Icc.mpr ⟨by omega, hb⟩) hmem)).trans (ite_eq_left rfl)
    simp_rw [hterm, Finset.sum_add_distrib, hs1, hs2]; ring

/-- 1D leading sharp rising interface profile on `ℤ`: `0` for `i < i₀`, `γ` at `i = i₀`, and
`1` for `i > i₀`. -/
def sharpRiseProfile (i₀ : ℤ) (γ : ℝ) (i : ℤ) : ℝ :=
  if i < i₀ then 0 else if i = i₀ then γ else 1

lemma sharpRiseProfile_def (i₀ : ℤ) (γ : ℝ) (i : ℤ) :
    sharpRiseProfile i₀ γ i = if i < i₀ then 0 else if i = i₀ then γ else 1 := by rfl

private lemma limitedDownwindFlux_sharpRiseProfile {i₀ : ℤ} {β γ : ℝ}
    (hβ : 0 < β) (hβ1 : β ≤ 1) (hγ : γ ∈ Set.Icc 0 1) (i : ℤ) :
    limitedDownwindFlux β (sharpRiseProfile i₀ γ i) (sharpRiseProfile i₀ γ (i + 1)) =
      if i < i₀ then 0 else if i = i₀ then fluxUpperBound β γ else 1 := by
  rw [limitedDownwindFlux_def]
  rcases lt_trichotomy i i₀ with hlt | heq | hgt
  · have hi : sharpRiseProfile i₀ γ i = 0 := by rw [sharpRiseProfile_def, ite_eq_left hlt]
    rw [ite_eq_left hlt, hi, fluxLowerBound_zero_eq_zero hβ.le hβ1,
      fluxUpperBound_zero_eq_zero hβ, clampIcc_self]
  · rw [heq]
    have hi : sharpRiseProfile i₀ γ i₀ = γ := by simp [sharpRiseProfile_def]
    have hi1 : sharpRiseProfile i₀ γ (i₀ + 1) = 1 := by
      simp [sharpRiseProfile_def, show ¬ (i₀ + 1 < i₀) by omega, show i₀ + 1 ≠ i₀ by omega]
    rw [ite_eq_right (lt_irrefl i₀), ite_eq_left rfl, hi, hi1]
    exact clampIcc_eq_hi (fluxLowerBound_le_fluxUpperBound hβ.le hβ1 hγ.1 hγ.2)
      (fluxUpperBound_le_one β γ)
  · have hi : sharpRiseProfile i₀ γ i = 1 := by
      simp [sharpRiseProfile_def, show ¬ (i < i₀) by omega, show i ≠ i₀ by omega]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), hi,
      fluxLowerBound_one_eq_one hβ, fluxUpperBound_one_eq_one hβ.le hβ1, clampIcc_self]

/-- Exact advection of a 1D grid-aligned sharp rising interface (`sharpRiseProfile i₀ γ`) on `ℤ`
for every Courant number `β ∈ [0, 1]` and fractional cell fill `γ ∈ [0, 1]` using the limited
downwind scheme. -/
theorem sweepX_limitedDownwind_sharp_interface_rise {i₀ : ℤ} {β γ : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hγ : γ ∈ Set.Icc 0 1)
    (α : ℤ → ℤ → ℤ → ℝ) (hα : ∀ i j k, α i j k = sharpRiseProfile i₀ γ i) (i j k : ℤ) :
    sweepX β α (fun a b c ↦ limitedDownwindFlux β (α a b c) (α (a + 1) b c)) i j k =
      if γ ≤ β then (if i ≤ i₀ then 0 else if i = i₀ + 1 then 1 - β + γ else 1)
      else (if i < i₀ then 0 else if i = i₀ then γ - β else 1) := by
  rw [sweepX_apply]; simp_rw [hα]
  rcases eq_or_lt_of_le hβ0 with rfl | hβ
  · rcases eq_or_lt_of_le hγ.1 with rfl | hγpos
    · simp only [zero_mul, sub_zero, le_rfl, ↓reduceIte, sharpRiseProfile_def]
      rcases lt_trichotomy i i₀ with hlt | rfl | hgt
      · simp [hlt, hlt.le]
      · simp
      · by_cases h1 : i = i₀ + 1
        · subst h1; simp [show ¬ (i₀ + 1 ≤ i₀) by omega, show ¬ (i₀ + 1 < i₀) by omega,
            show i₀ + 1 ≠ i₀ by omega]
        · simp [show ¬ (i ≤ i₀) by omega, show ¬ (i < i₀) by omega, hgt.ne', h1]
    · simp only [zero_mul, sub_zero, ite_eq_right (not_le.mpr hγpos), sharpRiseProfile_def]
  · have hf := limitedDownwindFlux_sharpRiseProfile (i₀ := i₀) hβ hβ1 hγ
    rw [hf i, hf (i - 1)]
    rcases le_or_gt γ β with hle | hgt
    · rw [ite_eq_left hle]
      have hfu : fluxUpperBound β γ = γ / β := by
        rw [fluxUpperBound_of_pos hβ, min_eq_right ((div_le_one hβ).mpr hle)]
      have hmul : β * fluxUpperBound β γ = γ := by rw [hfu, mul_div_cancel₀ _ hβ.ne']
      rcases lt_trichotomy i i₀ with hlt | rfl | hgt'
      · simp [sharpRiseProfile_def, hlt, hlt.le, show i - 1 < i₀ by omega]
      · simp [sharpRiseProfile_def, show i - 1 < i by omega, hmul]
      · by_cases h1 : i = i₀ + 1
        · subst h1
          simp only [sharpRiseProfile_def, show ¬ (i₀ + 1 < i₀) by omega,
            show i₀ + 1 ≠ i₀ by omega, show ¬ (i₀ + 1 ≤ i₀) by omega,
            show i₀ + 1 - 1 = i₀ by omega, ite_eq_right (lt_irrefl i₀), ↓reduceIte]
          rw [mul_sub, mul_one, hmul]; ring
        · simp [sharpRiseProfile_def, show ¬ (i < i₀) by omega, show i ≠ i₀ by omega,
            show ¬ (i ≤ i₀) by omega, h1, show ¬ (i - 1 < i₀) by omega, show i - 1 ≠ i₀ by omega]
    · rw [ite_eq_right (not_le.mpr hgt)]
      have hfu : fluxUpperBound β γ = 1 := by
        rw [fluxUpperBound_of_pos hβ, min_eq_left ((one_le_div hβ).mpr hgt.le)]
      rw [hfu]
      rcases lt_trichotomy i i₀ with hlt | rfl | hgt'
      · simp [sharpRiseProfile_def, hlt, show i - 1 < i₀ by omega]
      · simp [sharpRiseProfile_def, show i - 1 < i by omega]
      · by_cases h1 : i = i₀ + 1
        · subst h1; simp [sharpRiseProfile_def, show ¬ (i₀ + 1 < i₀) by omega,
            show i₀ + 1 ≠ i₀ by omega, show i₀ + 1 - 1 = i₀ by omega]
        · simp [sharpRiseProfile_def, show ¬ (i < i₀) by omega, show i ≠ i₀ by omega,
            show ¬ (i - 1 < i₀) by omega, show i - 1 ≠ i₀ by omega]

end ReferenceSchemes

/-! ### 2. Variable-Velocity Two-Fluid Normalization (Section 4.3, Test 3) -/

section VariableVelocityNormalization
variable {I : Type*} [AddCommGroup I] [One I]

/-- Variable-velocity conservative directional `x`-sweep with outgoing face Courant number
`βPlus i j k` and incoming face Courant number `βMinus i j k`. -/
def varSweepX (βPlus βMinus α flux : I → I → I → ℝ) (i j k : I) : ℝ :=
  α i j k - (βPlus i j k * flux i j k - βMinus i j k * flux (i - 1) j k)

lemma varSweepX_def (βPlus βMinus α flux : I → I → I → ℝ) (i j k : I) :
    varSweepX βPlus βMinus α flux i j k =
      α i j k - (βPlus i j k * flux i j k - βMinus i j k * flux (i - 1) j k) := by rfl

/-- Variable-velocity directional sweep for fluid A (`\widetilde{\alpha}_A`). -/
def varSweepA (βPlus βMinus α fluxA : I → I → I → ℝ) (i j k : I) : ℝ :=
  varSweepX βPlus βMinus α fluxA i j k

lemma varSweepA_def (βPlus βMinus α fluxA : I → I → I → ℝ) (i j k : I) :
    varSweepA βPlus βMinus α fluxA i j k = varSweepX βPlus βMinus α fluxA i j k := by rfl

/-- Variable-velocity directional sweep for complementary fluid B (`\widetilde{\alpha}_B`). -/
def varSweepB (βPlus βMinus α fluxB : I → I → I → ℝ) (i j k : I) : ℝ :=
  varSweepX βPlus βMinus (complementField α) fluxB i j k

lemma varSweepB_def (βPlus βMinus α fluxB : I → I → I → ℝ) (i j k : I) :
    varSweepB βPlus βMinus α fluxB i j k =
      varSweepX βPlus βMinus (complementField α) fluxB i j k := by rfl

/-- Coupled two-fluid mass-conservation normalization
`(αTildeA / (αTildeA + αTildeB), αTildeB / (αTildeA + αTildeB))`. -/
noncomputable def normalizeTwoFluid (αTildeA αTildeB : ℝ) : ℝ × ℝ :=
  (αTildeA / (αTildeA + αTildeB), αTildeB / (αTildeA + αTildeB))

lemma normalizeTwoFluid_def (αTildeA αTildeB : ℝ) :
    normalizeTwoFluid αTildeA αTildeB =
      (αTildeA / (αTildeA + αTildeB), αTildeB / (αTildeA + αTildeB)) := by rfl
@[simp, grind =] lemma normalizeTwoFluid_fst (αTildeA αTildeB : ℝ) :
    (normalizeTwoFluid αTildeA αTildeB).1 = αTildeA / (αTildeA + αTildeB) := by rfl
@[simp, grind =] lemma normalizeTwoFluid_snd (αTildeA αTildeB : ℝ) :
    (normalizeTwoFluid αTildeA αTildeB).2 = αTildeB / (αTildeA + αTildeB) := by rfl

/-- Non-negativity of `\widetilde{\alpha}_A` under projected `fluxA`, `0 ≤ βPlus`, `0 ≤ βMinus`,
and `α ∈ [0, 1]`. -/
theorem varSweepA_nonneg {βPlus βMinus α fluxA : I → I → I → ℝ}
    (hPlus0 : ∀ a b c, 0 ≤ βPlus a b c) (hMinus0 : ∀ a b c, 0 ≤ βMinus a b c)
    (hα : ∀ a b c, α a b c ∈ Set.Icc 0 1)
    (hflux : ∀ a b c, fluxA a b c ∈ Set.Icc (fluxLowerBound (βPlus a b c) (α a b c))
      (fluxUpperBound (βPlus a b c) (α a b c)))
    (i j k : I) : 0 ≤ varSweepA βPlus βMinus α fluxA i j k := by
  rw [varSweepA_def, varSweepX_def]
  have hfIn := fluxBounds_subset_Icc_zero_one _ _ (hflux (i - 1) j k)
  have h1 : βPlus i j k * fluxA i j k ≤ α i j k := by
    rcases eq_or_lt_of_le (hPlus0 i j k) with h0 | hpos
    · rw [← h0, zero_mul]; exact (hα i j k).1
    · have hnm := ((mem_fluxBounds_iff_nm4 hpos).mp (hflux i j k)).1.2
      have hmul := mul_le_mul_of_nonneg_left hnm hpos.le
      rwa [one_div, mul_inv_cancel_left₀ hpos.ne'] at hmul
  have h2 : 0 ≤ βMinus i j k * fluxA (i - 1) j k := mul_nonneg (hMinus0 i j k) hfIn.1
  linarith

/-- Non-negativity of `\widetilde{\alpha}_B` under projected `fluxA`, `fluxB = 1 - fluxA`,
`0 ≤ βPlus`, `0 ≤ βMinus`, and `α ∈ [0, 1]`. -/
theorem varSweepB_nonneg {βPlus βMinus α fluxA fluxB : I → I → I → ℝ}
    (hPlus0 : ∀ a b c, 0 ≤ βPlus a b c) (hMinus0 : ∀ a b c, 0 ≤ βMinus a b c)
    (hα : ∀ a b c, α a b c ∈ Set.Icc 0 1)
    (hflux : ∀ a b c, fluxA a b c ∈ Set.Icc (fluxLowerBound (βPlus a b c) (α a b c))
      (fluxUpperBound (βPlus a b c) (α a b c)))
    (hcomp : ∀ a b c, fluxB a b c = 1 - fluxA a b c)
    (i j k : I) : 0 ≤ varSweepB βPlus βMinus α fluxB i j k := by
  rw [varSweepB_def, varSweepX_def, complementField_apply, hcomp, hcomp]
  have hfIn := fluxBounds_subset_Icc_zero_one _ _ (hflux (i - 1) j k)
  have h1 : βPlus i j k * (1 - fluxA i j k) ≤ 1 - α i j k := by
    rcases eq_or_lt_of_le (hPlus0 i j k) with h0 | hpos
    · rw [← h0, zero_mul]; linarith [(hα i j k).2]
    · have hnm := ((mem_fluxBounds_iff_nm4 hpos).mp (hflux i j k)).2.2
      have hmul := mul_le_mul_of_nonneg_left hnm hpos.le
      rwa [one_div, mul_inv_cancel_left₀ hpos.ne'] at hmul
  have h2 : 0 ≤ βMinus i j k * (1 - fluxA (i - 1) j k) :=
    mul_nonneg (hMinus0 i j k) (sub_nonneg.mpr hfIn.2)
  linarith

/-- Exact sum identity `\widetilde{\alpha}_A + \widetilde{\alpha}_B = 1 - \beta^+ + \beta^-`. -/
theorem varSweepA_add_varSweepB (βPlus βMinus α fluxA fluxB : I → I → I → ℝ)
    (hcomp : ∀ a b c, fluxB a b c = 1 - fluxA a b c) (i j k : I) :
    varSweepA βPlus βMinus α fluxA i j k + varSweepB βPlus βMinus α fluxB i j k =
      1 - βPlus i j k + βMinus i j k := by
  simp only [varSweepA_def, varSweepB_def, varSweepX_def, complementField_apply, hcomp]; ring

/-- Strict positivity of `\widetilde{\alpha}_A + \widetilde{\alpha}_B` when
`βPlus i j k < 1` and `0 ≤ βMinus i j k`. -/
theorem varSweep_sum_pos_of_lt_one (βPlus βMinus α fluxA fluxB : I → I → I → ℝ)
    (hcomp : ∀ a b c, fluxB a b c = 1 - fluxA a b c) {i j k : I}
    (hPlus : βPlus i j k < 1) (hMinus : 0 ≤ βMinus i j k) :
    0 < varSweepA βPlus βMinus α fluxA i j k + varSweepB βPlus βMinus α fluxB i j k := by
  rw [varSweepA_add_varSweepB βPlus βMinus α fluxA fluxB hcomp]; linarith

/-- Strict positivity of `\widetilde{\alpha}_A + \widetilde{\alpha}_B` when
`βPlus i j k ≤ βMinus i j k`. -/
theorem varSweep_sum_pos_of_le (βPlus βMinus α fluxA fluxB : I → I → I → ℝ)
    (hcomp : ∀ a b c, fluxB a b c = 1 - fluxA a b c) {i j k : I}
    (hle : βPlus i j k ≤ βMinus i j k) :
    0 < varSweepA βPlus βMinus α fluxA i j k + varSweepB βPlus βMinus α fluxB i j k := by
  rw [varSweepA_add_varSweepB βPlus βMinus α fluxA fluxB hcomp]; linarith

/-- Normalization of two non-negative numbers with strictly positive sum yields `[0, 1]` fractions
summing to `1`. -/
theorem normalizeTwoFluid_mem_Icc_and_sum_eq_one {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hpos : 0 < a + b) :
    (normalizeTwoFluid a b).1 ∈ Set.Icc 0 1 ∧ (normalizeTwoFluid a b).2 ∈ Set.Icc 0 1 ∧
      (normalizeTwoFluid a b).1 + (normalizeTwoFluid a b).2 = 1 := by
  refine ⟨⟨div_nonneg ha hpos.le, (div_le_one hpos).mpr (le_add_of_nonneg_right hb)⟩,
    ⟨div_nonneg hb hpos.le, (div_le_one hpos).mpr (le_add_of_nonneg_left ha)⟩, ?_⟩
  rw [normalizeTwoFluid_fst, normalizeTwoFluid_snd, ← add_div, div_self hpos.ne']

/-- Full Test 3 mass-conservation normalization theorem: under projected `fluxA`,
`fluxB = 1 - fluxA`, `0 ≤ βPlus`, `0 ≤ βMinus`, `α ∈ [0, 1]`, and
`βPlus < 1 ∨ βPlus ≤ βMinus`, the normalized pair `(α_A^{n+1}, α_B^{n+1})` lies in `[0, 1]^2`
and sums to `1`. -/
theorem normalizeTwoFluid_varSweep_bounds {βPlus βMinus α fluxA fluxB : I → I → I → ℝ}
    (hPlus0 : ∀ a b c, 0 ≤ βPlus a b c) (hMinus0 : ∀ a b c, 0 ≤ βMinus a b c)
    (hα : ∀ a b c, α a b c ∈ Set.Icc 0 1)
    (hflux : ∀ a b c, fluxA a b c ∈ Set.Icc (fluxLowerBound (βPlus a b c) (α a b c))
      (fluxUpperBound (βPlus a b c) (α a b c)))
    (hcomp : ∀ a b c, fluxB a b c = 1 - fluxA a b c) {i j k : I}
    (hdiv : βPlus i j k < 1 ∨ βPlus i j k ≤ βMinus i j k) :
    let res := normalizeTwoFluid (varSweepA βPlus βMinus α fluxA i j k)
      (varSweepB βPlus βMinus α fluxB i j k)
    res.1 ∈ Set.Icc 0 1 ∧ res.2 ∈ Set.Icc 0 1 ∧ res.1 + res.2 = 1 := by
  have hA := varSweepA_nonneg hPlus0 hMinus0 hα hflux i j k
  have hB := varSweepB_nonneg hPlus0 hMinus0 hα hflux hcomp i j k
  have hpos : 0 < varSweepA βPlus βMinus α fluxA i j k +
      varSweepB βPlus βMinus α fluxB i j k := by
    rcases hdiv with hlt | hle
    · exact varSweep_sum_pos_of_lt_one βPlus βMinus α fluxA fluxB hcomp hlt (hMinus0 i j k)
    · exact varSweep_sum_pos_of_le βPlus βMinus α fluxA fluxB hcomp hle
  exact normalizeTwoFluid_mem_Icc_and_sum_eq_one hA hB hpos

/-- When `βPlus i j k = βMinus i j k`, `normalizeTwoFluid` reduces identically to
`(αTildeA, αTildeB)`. -/
theorem normalizeTwoFluid_varSweep_of_eq (βPlus βMinus α fluxA fluxB : I → I → I → ℝ)
    (hcomp : ∀ a b c, fluxB a b c = 1 - fluxA a b c) {i j k : I}
    (heq : βPlus i j k = βMinus i j k) :
    normalizeTwoFluid (varSweepA βPlus βMinus α fluxA i j k)
      (varSweepB βPlus βMinus α fluxB i j k) =
      (varSweepA βPlus βMinus α fluxA i j k, varSweepB βPlus βMinus α fluxB i j k) := by
  have hsum : varSweepA βPlus βMinus α fluxA i j k + varSweepB βPlus βMinus α fluxB i j k = 1 := by
    rw [varSweepA_add_varSweepB βPlus βMinus α fluxA fluxB hcomp, heq]; ring
  rw [normalizeTwoFluid_def, hsum, div_one, div_one]

/-- When face Courant numbers match across cell interfaces (`βMinus i j k = βPlus (i - 1) j k`),
`varSweepA` conserves total discrete mass on any finite periodic grid. -/
theorem sum_varSweepA_of_conservative [Fintype I] (βPlus βMinus α fluxA : I → I → I → ℝ)
    (hface : ∀ i j k, βMinus i j k = βPlus (i - 1) j k) :
    ∑ i : I, ∑ j : I, ∑ k : I, varSweepA βPlus βMinus α fluxA i j k =
      ∑ i : I, ∑ j : I, ∑ k : I, α i j k := by
  have hsub : ∀ i j k : I, varSweepA βPlus βMinus α fluxA i j k =
      sweepX 1 α (fun a b c ↦ βPlus a b c * fluxA a b c) i j k := by
    intro i j k; simp [varSweepA_def, varSweepX_def, sweepX_apply, hface]
  simp_rw [hsub]; exact sum_sweepX 1 α _

/-- Sharpness witness: when `βPlus = 1` and `βMinus = 0`, `αTildeA + αTildeB` vanishes. -/
theorem exists_varSweep_sum_zero_at_courant_one :
    ∃ (βPlus βMinus α fluxA fluxB : ℤ → ℤ → ℤ → ℝ),
      (∀ i j k, fluxB i j k = 1 - fluxA i j k) ∧ (∀ i j k, α i j k ∈ Set.Icc 0 1) ∧
      (∀ i j k, βPlus i j k ≤ 1 ∧ 0 ≤ βPlus i j k ∧ 0 ≤ βMinus i j k) ∧
      varSweepA βPlus βMinus α fluxA 0 0 0 + varSweepB βPlus βMinus α fluxB 0 0 0 = 0 := by
  refine ⟨fun _ _ _ ↦ 1, fun _ _ _ ↦ 0, fun _ _ _ ↦ 1, fun _ _ _ ↦ 1, fun _ _ _ ↦ 0,
    fun _ _ _ ↦ by norm_num, fun _ _ _ ↦ ⟨zero_le_one, le_rfl⟩,
    fun _ _ _ ↦ ⟨le_rfl, zero_le_one, le_rfl⟩, ?_⟩
  rw [varSweepA_add_varSweepB _ _ _ _ _ (fun _ _ _ ↦ by norm_num)]; norm_num

/-- End-to-end Test 3 normalization wired to `vofmlFinalFluxANN`: evaluating `vofmlFinalFluxANN` on
the complementary fluid `complementField α` agrees with `1 - fluxA`, and whenever
`0 ≤ βPlus a b c < 1` and `0 ≤ βMinus a b c`, the normalized two-fluid fractions lie in `[0, 1]`
and sum to `1`. -/
theorem normalizeTwoFluid_varSweep_vofmlFinalFluxANN (m : ℕ) (Φ : NeuralNetwork.ANN)
    (hin : Φ.inDim = (2 * m + 1) ^ 3 + 1) (hout : Φ.outDim = 1) (act : ℝ → ℝ)
    {βPlus βMinus α : I → I → I → ℝ}
    (hPlus0 : ∀ a b c, 0 ≤ βPlus a b c) (hPlus1 : ∀ a b c, βPlus a b c < 1)
    (hMinus0 : ∀ a b c, 0 ≤ βMinus a b c) (hα : ∀ a b c, α a b c ∈ Set.Icc 0 1) (i j k : I) :
    let fluxA : I → I → I → ℝ :=
      fun a b c ↦ vofmlFinalFluxANN m Φ hin hout act 0 true (βPlus a b c) α a b c
    let fluxB : I → I → I → ℝ :=
      fun a b c ↦ vofmlFinalFluxANN m Φ hin hout act 0 true (βPlus a b c) (complementField α) a b c
    let res := normalizeTwoFluid (varSweepA βPlus βMinus α fluxA i j k)
      (varSweepB βPlus βMinus α fluxB i j k)
    (∀ a b c, fluxB a b c = 1 - fluxA a b c) ∧
      res.1 ∈ Set.Icc 0 1 ∧ res.2 ∈ Set.Icc 0 1 ∧ res.1 + res.2 = 1 := by
  have hcomp : ∀ a b c,
      vofmlFinalFluxANN m Φ hin hout act 0 true (βPlus a b c) (complementField α) a b c =
        1 - vofmlFinalFluxANN m Φ hin hout act 0 true (βPlus a b c) α a b c := by
    intro a b c
    have hadd := vofmlFinalFluxANN_add_complement m Φ hin hout act 0 true
      (hPlus0 a b c) (hPlus1 a b c).le (hα a b c)
    linarith
  have hflux : ∀ a b c,
      vofmlFinalFluxANN m Φ hin hout act 0 true (βPlus a b c) α a b c ∈
        Set.Icc (fluxLowerBound (βPlus a b c) (α a b c))
          (fluxUpperBound (βPlus a b c) (α a b c)) := fun a b c ↦
    vofmlFinalFluxANN_mem_fluxBounds m Φ hin hout act 0 true (hPlus0 a b c) (hPlus1 a b c).le
      (hα a b c)
  exact ⟨hcomp, normalizeTwoFluid_varSweep_bounds hPlus0 hMinus0 hα hflux hcomp
    (Or.inl (hPlus1 i j k))⟩

/-- Specialization of `normalizeTwoFluid_varSweep_vofmlFinalFluxANN` to face Courant numbers
`β = |test3Velocity T t (facePos a b c) 0| * (0.1 * dx) / dx` from Section 4.3 Test 3
(`BenchmarkFields.test3Velocity`, `Δt = 0.1 Δx`), automatically satisfying `0 ≤ β < 1` via
`courant_test3Velocity_lt_one`. -/
theorem normalizeTwoFluid_varSweep_test3Velocity_vofmlFinalFluxANN (m : ℕ) (Φ : NeuralNetwork.ANN)
    (hin : Φ.inDim = (2 * m + 1) ^ 3 + 1) (hout : Φ.outDim = 1) (act : ℝ → ℝ)
    {dx : ℝ} (hdx : 0 < dx) (T t : ℝ) (facePlus faceMinus : I → I → I → Fin 3 → ℝ)
    {α : I → I → I → ℝ} (hα : ∀ a b c, α a b c ∈ Set.Icc 0 1) (i j k : I) :
    let βPlus : I → I → I → ℝ :=
      fun a b c ↦ |test3Velocity T t (facePlus a b c) 0| * (0.1 * dx) / dx
    let βMinus : I → I → I → ℝ :=
      fun a b c ↦ |test3Velocity T t (faceMinus a b c) 0| * (0.1 * dx) / dx
    let fluxA : I → I → I → ℝ :=
      fun a b c ↦ vofmlFinalFluxANN m Φ hin hout act 0 true (βPlus a b c) α a b c
    let fluxB : I → I → I → ℝ :=
      fun a b c ↦ vofmlFinalFluxANN m Φ hin hout act 0 true (βPlus a b c) (complementField α) a b c
    let res := normalizeTwoFluid (varSweepA βPlus βMinus α fluxA i j k)
      (varSweepB βPlus βMinus α fluxB i j k)
    res.1 ∈ Set.Icc 0 1 ∧ res.2 ∈ Set.Icc 0 1 ∧ res.1 + res.2 = 1 :=
  (normalizeTwoFluid_varSweep_vofmlFinalFluxANN m Φ hin hout act
    (fun a b c ↦ by positivity)
    (fun a b c ↦ (courant_test3Velocity_lt_one hdx T t (facePlus a b c) 0).2)
    (fun a b c ↦ by positivity) hα i j k).2

end VariableVelocityNormalization

/-! ### 3. Hybridization and Mixed-Cell Metrics (Appendix B & Section 4) -/

section Hybridization

/-- Mixed-cell predicate `ε ≤ α ∧ α ≤ 1 - ε` determining when VOF-ML flux is activated. -/
def IsMixedCell (ε α : ℝ) : Prop := ε ≤ α ∧ α ≤ 1 - ε
/-- Pure-cell predicate `¬ IsMixedCell ε α` determining when Limited Downwind flux is used. -/
def IsPureCell (ε α : ℝ) : Prop := ¬ IsMixedCell ε α
@[simp, grind =] lemma isMixedCell_iff (ε α : ℝ) : IsMixedCell ε α ↔ ε ≤ α ∧ α ≤ 1 - ε := Iff.rfl
@[simp, grind =] lemma isPureCell_iff (ε α : ℝ) : IsPureCell ε α ↔ ¬ (ε ≤ α ∧ α ≤ 1 - ε) := Iff.rfl

lemma isMixedCell_complement_iff (ε α : ℝ) : IsMixedCell ε (1 - α) ↔ IsMixedCell ε α := by
  simp only [isMixedCell_iff]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- Every empty cell (`α = 0`) is pure whenever `0 < ε`. -/
theorem isPureCell_zero {ε : ℝ} (hε : 0 < ε) : IsPureCell ε 0 := by
  rw [isPureCell_iff]; intro ⟨h1, _⟩; linarith

/-- Every full cell (`α = 1`) is pure whenever `0 < ε`. -/
theorem isPureCell_one {ε : ℝ} (hε : 0 < ε) : IsPureCell ε 1 := by
  rw [isPureCell_iff]; intro ⟨_, h2⟩; linarith

section MixedMetrics

/-- Number of mixed cells in a 3D grid field `α : I → I → I → ℝ` at threshold `ε`. -/
noncomputable def mixedCellCount {I : Type*} (ε : ℝ) (α : I → I → I → ℝ) : ℕ :=
  Set.ncard { p : I × I × I | IsMixedCell ε (α p.1 p.2.1 p.2.2) }
lemma mixedCellCount_def {I : Type*} (ε : ℝ) (α : I → I → I → ℝ) :
    mixedCellCount ε α = Set.ncard { p : I × I × I | IsMixedCell ε (α p.1 p.2.1 p.2.2) } := by rfl

variable {I : Type*} [Fintype I]

/-- Total mixed-cell count never exceeds `(Fintype.card I)^3`. -/
theorem mixedCellCount_le_card_cube (ε : ℝ) (α : I → I → I → ℝ) :
    mixedCellCount ε α ≤ (Fintype.card I) ^ 3 := by
  rw [mixedCellCount_def]
  calc Set.ncard { p : I × I × I | IsMixedCell ε (α p.1 p.2.1 p.2.2) }
      ≤ Set.ncard (Set.univ : Set (I × I × I)) := Set.ncard_le_ncard (Set.subset_univ _)
    _ = Fintype.card (I × I × I) := by rw [Set.ncard_univ, Nat.card_eq_fintype_card]
    _ = (Fintype.card I) ^ 3 := by simp [Fintype.card_prod]; ring

/-- Ratio `R_mix` of mixed cells over total cells in the 3D grid. -/
noncomputable def mixedCellRatio (ε : ℝ) (α : I → I → I → ℝ) : ℝ :=
  (mixedCellCount ε α : ℝ) / ((Fintype.card I : ℝ) ^ 3)
lemma mixedCellRatio_def (ε : ℝ) (α : I → I → I → ℝ) :
    mixedCellRatio ε α = (mixedCellCount ε α : ℝ) / ((Fintype.card I : ℝ) ^ 3) := by rfl
lemma mixedCellRatio_nonneg (ε : ℝ) (α : I → I → I → ℝ) : 0 ≤ mixedCellRatio ε α := by
  rw [mixedCellRatio_def]; positivity
theorem mixedCellRatio_le_one (ε : ℝ) (α : I → I → I → ℝ) : mixedCellRatio ε α ≤ 1 := by
  rw [mixedCellRatio_def]
  rcases eq_or_lt_of_le (Nat.zero_le (Fintype.card I)) with h0 | hpos
  · simp [← h0]
  · have hpow : (0 : ℝ) < (Fintype.card I : ℝ) ^ 3 := by positivity
    rw [div_le_one hpow]; exact_mod_cast mixedCellCount_le_card_cube ε α

/-- Mixed-cell growth ratio `R_mix^{T/0} = R_mix(α_T) / R_mix(α_0)`. -/
noncomputable def mixedCellGrowthRatio (ε : ℝ) (α₀ αT : I → I → I → ℝ) : ℝ :=
  mixedCellRatio ε αT / mixedCellRatio ε α₀
lemma mixedCellGrowthRatio_def (ε : ℝ) (α₀ αT : I → I → I → ℝ) :
    mixedCellGrowthRatio ε α₀ αT = mixedCellRatio ε αT / mixedCellRatio ε α₀ := by rfl
lemma mixedCellGrowthRatio_self [Nonempty I] {ε : ℝ} {α : I → I → I → ℝ}
    (hpos : 0 < mixedCellCount ε α) : mixedCellGrowthRatio ε α α = 1 := by
  rw [mixedCellGrowthRatio_def, div_self]
  rw [mixedCellRatio_def]; have hcard : 0 < Fintype.card I := Fintype.card_pos; positivity

end MixedMetrics

section HybridFluxAndScheme
variable {I : Type*} [AddCommGroup I] [One I]

/-- Downstream neighbor cell index along direction `dir` and flow sign `positive`. -/
def downwindCell (dir : Fin 3) (positive : Bool) (i j k : I) : I × I × I :=
  match dir with
  | 0 => if positive then (i + 1, j, k) else (i - 1, j, k)
  | 1 => if positive then (i, j + 1, k) else (i, j - 1, k)
  | 2 => if positive then (i, j, k + 1) else (i, j, k - 1)

lemma downwindCell_def (dir : Fin 3) (positive : Bool) (i j k : I) :
    downwindCell dir positive i j k = match dir with
      | 0 => if positive then (i + 1, j, k) else (i - 1, j, k)
      | 1 => if positive then (i, j + 1, k) else (i, j - 1, k)
      | 2 => if positive then (i, j, k + 1) else (i, j, k - 1) := by rfl

/-- Hybrid directional flux with an explicit cell-marking predicate `marked`. -/
noncomputable def hybridVofmlFluxBy (marked : I → I → I → Prop) (m : ℕ)
    (net : Stencil3D (2 * m + 1) → ℝ → ℝ) (dir : Fin 3) (positive : Bool) (β : ℝ)
    (α : I → I → I → ℝ) (i j k : I) : ℝ := by
  classical
  exact if marked i j k then vofmlProjectedFlux m net dir positive β α i j k
    else
      let d := downwindCell dir positive i j k
      limitedDownwindFlux β (α i j k) (α d.1 d.2.1 d.2.2)

/-- Per-sweep hybrid directional VOF-ML flux using `vofmlProjectedFlux` when
`IsMixedCell ε (α i j k)` and `limitedDownwindFlux` otherwise. -/
noncomputable def hybridVofmlFlux (m : ℕ) (net : Stencil3D (2 * m + 1) → ℝ → ℝ)
    (ε : ℝ) (dir : Fin 3) (positive : Bool) (β : ℝ) (α : I → I → I → ℝ) (i j k : I) : ℝ :=
  hybridVofmlFluxBy (fun a b c ↦ IsMixedCell ε (α a b c)) m net dir positive β α i j k

/-- Per-sweep hybrid directional VOF-ML flux driven by the concrete symmetrized+additive neural
network `combinedSymmANN Φ hin hout`. -/
noncomputable def hybridVofmlFinalFluxANN (m : ℕ) (Φ : NeuralNetwork.ANN)
    (hin : Φ.inDim = (2 * m + 1) ^ 3 + 1) (hout : Φ.outDim = 1) (act : ℝ → ℝ)
    (ε : ℝ) (dir : Fin 3) (positive : Bool) (β : ℝ) (α : I → I → I → ℝ) (i j k : I) : ℝ :=
  hybridVofmlFlux m
    (evalFluxANN m (combinedSymmANN Φ hin hout)
      (inDim_combinedSymmANN Φ hin hout) (outDim_combinedSymmANN Φ hin hout) act)
    ε dir positive β α i j k

/-- At any pure cell (`IsPureCell ε (α i j k)`), `hybridVofmlFlux` selects `limitedDownwindFlux`. -/
theorem hybridVofmlFlux_of_isPureCell (m : ℕ) (net : Stencil3D (2 * m + 1) → ℝ → ℝ)
    {ε : ℝ} (dir : Fin 3) (positive : Bool) (β : ℝ) (α : I → I → I → ℝ) {i j k : I}
    (hpure : IsPureCell ε (α i j k)) :
    hybridVofmlFlux m net ε dir positive β α i j k =
      let d := downwindCell dir positive i j k
      limitedDownwindFlux β (α i j k) (α d.1 d.2.1 d.2.2) := by
  classical
  dsimp only [hybridVofmlFlux, hybridVofmlFluxBy]
  exact ite_eq_right hpure

/-- At `α i j k = 0` with `0 < β ≤ 1`, `hybridVofmlFlux` evaluates to `0`. -/
theorem hybridVofmlFlux_of_eq_zero (m : ℕ) (net : Stencil3D (2 * m + 1) → ℝ → ℝ)
    (ε : ℝ) (dir : Fin 3) (positive : Bool) {β : ℝ} (hβ : 0 < β) (hβ1 : β ≤ 1)
    (α : I → I → I → ℝ) {i j k : I} (hα : α i j k = 0) :
    hybridVofmlFlux m net ε dir positive β α i j k = 0 := by
  classical
  dsimp only [hybridVofmlFlux, hybridVofmlFluxBy]; split_ifs
  · exact vofmlProjectedFlux_of_eq_zero m net dir positive hβ hβ1 hα
  · rw [hα]; exact limitedDownwindFlux_of_eq_zero hβ hβ1 _

/-- At `α i j k = 1` with `0 < β ≤ 1`, `hybridVofmlFlux` evaluates to `1`. -/
theorem hybridVofmlFlux_of_eq_one (m : ℕ) (net : Stencil3D (2 * m + 1) → ℝ → ℝ)
    (ε : ℝ) (dir : Fin 3) (positive : Bool) {β : ℝ} (hβ : 0 < β) (hβ1 : β ≤ 1)
    (α : I → I → I → ℝ) {i j k : I} (hα : α i j k = 1) :
    hybridVofmlFlux m net ε dir positive β α i j k = 1 := by
  classical
  dsimp only [hybridVofmlFlux, hybridVofmlFluxBy]; split_ifs
  · exact vofmlProjectedFlux_of_eq_one m net dir positive hβ hβ1 hα
  · rw [hα]; exact limitedDownwindFlux_of_eq_one hβ hβ1 _

/-- `hybridVofmlFluxBy` unconditionally lies inside `[fluxLowerBound β α, fluxUpperBound β α]`. -/
theorem hybridVofmlFluxBy_mem_fluxBounds (marked : I → I → I → Prop) (m : ℕ)
    (net : Stencil3D (2 * m + 1) → ℝ → ℝ) (dir : Fin 3) (positive : Bool)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) {α : I → I → I → ℝ} {i j k : I}
    (hα : α i j k ∈ Set.Icc 0 1) :
    hybridVofmlFluxBy marked m net dir positive β α i j k ∈
      Set.Icc (fluxLowerBound β (α i j k)) (fluxUpperBound β (α i j k)) := by
  classical
  dsimp only [hybridVofmlFluxBy]; split_ifs
  · exact vofmlProjectedFlux_mem_fluxBounds m net dir positive hβ0 hβ1 hα
  · exact limitedDownwindFlux_mem_fluxBounds hβ0 hβ1 hα _

/-- `hybridVofmlFlux` unconditionally lies inside `[fluxLowerBound β α, fluxUpperBound β α]`. -/
theorem hybridVofmlFlux_mem_fluxBounds (m : ℕ) (net : Stencil3D (2 * m + 1) → ℝ → ℝ)
    (ε : ℝ) (dir : Fin 3) (positive : Bool) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    {α : I → I → I → ℝ} {i j k : I} (hα : α i j k ∈ Set.Icc 0 1) :
    hybridVofmlFlux m net ε dir positive β α i j k ∈
      Set.Icc (fluxLowerBound β (α i j k)) (fluxUpperBound β (α i j k)) :=
  hybridVofmlFluxBy_mem_fluxBounds _ m net dir positive hβ0 hβ1 hα

/-- Fluid-switch additivity of the concrete hybrid VOF-ML / Limited Downwind flux
`hybridVofmlFinalFluxANN` under `0 ≤ β ≤ 1` and `α i j k ∈ [0, 1]`. -/
theorem hybridVofmlFinalFluxANN_add_complement (m : ℕ) (Φ : NeuralNetwork.ANN)
    (hin : Φ.inDim = (2 * m + 1) ^ 3 + 1) (hout : Φ.outDim = 1) (act : ℝ → ℝ)
    (ε : ℝ) (dir : Fin 3) (positive : Bool) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    {α : I → I → I → ℝ} {i j k : I} (hα : α i j k ∈ Set.Icc 0 1) :
    hybridVofmlFinalFluxANN m Φ hin hout act ε dir positive β α i j k +
      hybridVofmlFinalFluxANN m Φ hin hout act ε dir positive β (complementField α) i j k = 1 := by
  classical
  dsimp only [hybridVofmlFinalFluxANN, hybridVofmlFlux, hybridVofmlFluxBy]
  simp only [complementField_apply, isMixedCell_complement_iff]
  split_ifs
  · have hadd := vofmlFinalFluxANN_add_complement m Φ hin hout act dir positive hβ0 hβ1 hα
    rw [vofmlFinalFluxANN_def, vofmlFinalFluxANN_def, vofmlProjectedFluxANN_def,
      vofmlProjectedFluxANN_def] at hadd
    exact hadd
  · rw [limitedDownwindFlux_one_sub hβ0 hβ1 hα]; ring

/-- Full 3-sweep hybrid VOF-ML / Limited Downwind operator. -/
noncomputable def hybridVofmlSplitStep3D (m : ℕ) (net : Stencil3D (2 * m + 1) → ℝ → ℝ)
    (ε βx βy βz : ℝ) (α : I → I → I → ℝ) : I → I → I → ℝ :=
  let αx := sweepX βx α (hybridVofmlFlux m net ε 0 true βx α)
  let αy := sweepY βy αx (hybridVofmlFlux m net ε 1 true βy αx)
  sweepZ βz αy (hybridVofmlFlux m net ε 2 true βz αy)

lemma hybridVofmlSplitStep3D_def (m : ℕ) (net : Stencil3D (2 * m + 1) → ℝ → ℝ)
    (ε βx βy βz : ℝ) (α : I → I → I → ℝ) :
    hybridVofmlSplitStep3D m net ε βx βy βz α =
      let αx := sweepX βx α (hybridVofmlFlux m net ε 0 true βx α)
      let αy := sweepY βy αx (hybridVofmlFlux m net ε 1 true βy αx)
      sweepZ βz αy (hybridVofmlFlux m net ε 2 true βz αy) := by rfl

/-- Unconditional `[0, 1]` discrete maximum principle for `hybridVofmlSplitStep3D` under CFL
`0 ≤ βx, βy, βz ≤ 1`. -/
theorem hybridVofmlSplitStep3D_mem_Icc (m : ℕ) (net : Stencil3D (2 * m + 1) → ℝ → ℝ)
    (ε : ℝ) {βx βy βz : ℝ} (hx0 : 0 ≤ βx) (hx1 : βx ≤ 1)
    (hy0 : 0 ≤ βy) (hy1 : βy ≤ 1) (hz0 : 0 ≤ βz) (hz1 : βz ≤ 1)
    {α : I → I → I → ℝ} (hα : ∀ i j k, α i j k ∈ Set.Icc 0 1) (i j k : I) :
    hybridVofmlSplitStep3D m net ε βx βy βz α i j k ∈ Set.Icc 0 1 := by
  have hx := sweepX_mem_Icc hx0 hα fun a b c ↦
    hybridVofmlFlux_mem_fluxBounds m net ε 0 true hx0 hx1 (hα a b c)
  have hy := sweepY_mem_Icc hy0 hx fun a b c ↦
    hybridVofmlFlux_mem_fluxBounds m net ε 1 true hy0 hy1 (hx a b c)
  exact sweepZ_mem_Icc hz0 hy
    (fun a b c ↦ hybridVofmlFlux_mem_fluxBounds m net ε 2 true hz0 hz1 (hy a b c)) i j k

/-- Multi-step `[0, 1]` preservation across `n : ℕ` iterations of `hybridVofmlSplitStep3D`. -/
theorem iterate_hybridVofmlSplitStep3D_mem_Icc (m : ℕ) (net : Stencil3D (2 * m + 1) → ℝ → ℝ)
    (ε : ℝ) {βx βy βz : ℝ} (hx0 : 0 ≤ βx) (hx1 : βx ≤ 1)
    (hy0 : 0 ≤ βy) (hy1 : βy ≤ 1) (hz0 : 0 ≤ βz) (hz1 : βz ≤ 1)
    {α : I → I → I → ℝ} (hα : ∀ i j k, α i j k ∈ Set.Icc 0 1) (n : ℕ) (i j k : I) :
    ((hybridVofmlSplitStep3D m net ε βx βy βz)^[n] α) i j k ∈ Set.Icc 0 1 := by
  induction n generalizing α i j k with
  | zero => simpa using hα i j k
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact hybridVofmlSplitStep3D_mem_Icc m net ε hx0 hx1 hy0 hy1 hz0 hz1
      (fun a b c ↦ ih hα a b c) i j k

/-- Exact discrete volume conservation for `hybridVofmlSplitStep3D` on any finite periodic grid. -/
theorem sum_hybridVofmlSplitStep3D [Fintype I] (m : ℕ) (net : Stencil3D (2 * m + 1) → ℝ → ℝ)
    (ε βx βy βz : ℝ) (α : I → I → I → ℝ) :
    ∑ i : I, ∑ j : I, ∑ k : I, hybridVofmlSplitStep3D m net ε βx βy βz α i j k =
      ∑ i : I, ∑ j : I, ∑ k : I, α i j k := by
  rw [hybridVofmlSplitStep3D_def]; dsimp only; rw [sum_sweepZ, sum_sweepY, sum_sweepX]

/-- Concrete witness for the hybrid VOF-ML / Limited Downwind scheme at threshold `ε_mark = 0.01`
(`1 / 100`, Appendix B) using `sampleCombinedVofmlANN` on `ZMod 4 × ZMod 4 × ZMod 4` with Courant
numbers `(1/10, 1/5, 3/10)`. -/
theorem hybridVofmlFinalSplitStep3D_witness :
    ∃ (α : ZMod 4 → ZMod 4 → ZMod 4 → ℝ),
      (∀ i j k, α i j k ∈ Set.Icc 0 1) ∧
      IsMixedCell (1 / 100) (α 1 0 0) ∧ IsPureCell (1 / 100) (α 0 0 0) ∧
      (let net := evalFluxANN 1 sampleCombinedVofmlANN inDim_sampleCombinedVofmlANN
        outDim_sampleCombinedVofmlANN NeuralNetwork.relu
      (∀ i j k,
        hybridVofmlSplitStep3D 1 net (1 / 100) (1 / 10) (1 / 5) (3 / 10) α i j k ∈ Set.Icc 0 1) ∧
      ∑ i : ZMod 4, ∑ j : ZMod 4, ∑ k : ZMod 4,
        hybridVofmlSplitStep3D 1 net (1 / 100) (1 / 10) (1 / 5) (3 / 10) α i j k =
        ∑ i : ZMod 4, ∑ j : ZMod 4, ∑ k : ZMod 4, α i j k) := by
  let α : ZMod 4 → ZMod 4 → ZMod 4 → ℝ := fun i j k ↦
    if i = 0 ∧ j = 0 ∧ k = 0 then (1 : ℝ)
    else if i = 1 ∧ j = 0 ∧ k = 0 then 1 / 2 else 0
  have hα : ∀ i j k, α i j k ∈ Set.Icc 0 1 := by
    intro i j k
    by_cases h0 : i = 0 ∧ j = 0 ∧ k = 0
    · simp [α, h0]
    · by_cases h1 : i = 1 ∧ j = 0 ∧ k = 0
      · simp only [α, ite_eq_right h0, ite_eq_left h1]; norm_num
      · simp [α, h0, h1]
  refine ⟨α, hα, ?_, ?_, ?_, ?_⟩
  · have h10 : (1 : ZMod 4) ≠ 0 := by decide
    simp only [α, h10, false_and, ↓reduceIte, and_self, isMixedCell_iff]; norm_num
  · simp only [α, and_self, ↓reduceIte]; exact isPureCell_one (by norm_num)
  · exact hybridVofmlSplitStep3D_mem_Icc 1 _ (1 / 100) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hα
  · exact sum_hybridVofmlSplitStep3D 1 _ (1 / 100) (1 / 10) (1 / 5) (3 / 10) α

end HybridFluxAndScheme

end Hybridization

end Papers.arxiv_2507_05218
