module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wataru Nozawa, "Mean-Field Analysis and Optimal
   Control of a Dynamic Rating and Matchmaking System", arXiv:2512.22038,
   https://arxiv.org/abs/2512.22038. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement by
   the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Continuous

/-!
# Instantaneous Net Utility, Value Envelope, and Matchmaking Phase Transition

Formalization of the static matchmaking optimization problem, monotonicity of the accuracy value
envelope, and the barrier-cost phase transition from Wataru Nozawa, *Mean-Field Analysis and
Optimal Control of a Dynamic Rating and Matchmaking System* (`arXiv:2512.22038`,
`main_1225.tex`).

## Main declarations

- **Sorting cost & instantaneous value (`Papers.arxiv_2512_22038.MeanFieldRating`)**:
  - `IsAdmissibleSortingCost`, `isAdmissibleSortingCost_def`, `isAdmissibleSortingCost_iff`,
    `instNetUtility`, `instNetUtility_def`, `instNetUtility_neg`, `instNetUtility_zero_left`,
    `instNetUtility_zero_right`, `valueEnvelope`, `valueEnvelope_def`, `valueEnvelope_neg`.
  - Automatic continuity: `IsAdmissibleSortingCost.continuousWithinAt_zero`,
    `IsAdmissibleSortingCost.continuousOn`, `IsAdmissibleSortingCost.continuousOn_instNetUtility`.
  - Value envelope properties: `image_instNetUtility_nonempty`,
    `IsAdmissibleSortingCost.bddAbove_image_instNetUtility`,
    `IsAdmissibleSortingCost.exists_isMaxOn_instNetUtility`,
    `IsAdmissibleSortingCost.instNetUtility_le_valueEnvelope`,
    `IsAdmissibleSortingCost.valueEnvelope_nonneg`, `IsAdmissibleSortingCost.valueEnvelope_zero`,
    `IsAdmissibleSortingCost.monotoneOn_valueEnvelope_Ici`,
    `IsAdmissibleSortingCost.monotoneOn_valueEnvelope_Ioc`,
    `IsAdmissibleSortingCost.monotoneOn_valueEnvelope_Icc`.
- **Barrier cost & matchmaking phase transition (`Papers.arxiv_2512_22038.MeanFieldRating`)**:
  - `barrierCost`, `barrierCost_def`, `barrierCost_zero`, `barrierCost_zero_left`,
    `barrierCost_nonneg`, `strictMonoOn_barrierCost`, `strictConvexOn_barrierCost`,
    `tendsto_barrierCost_atTop`, `isAdmissibleSortingCost_barrierCost`.
  - Sharpness witness: `isAdmissibleSortingCost_barrierCost_two`,
    `valueEnvelope_barrierCost_two_eq_zero`.
  - Optimal policy & phase transition: `optimalMatchmaking`, `optimalMatchmaking_def`,
    `optimalMatchmaking_zero`, `optimalMatchmaking_of_le`, `optimalMatchmaking_of_lt`,
    `optimalMatchmaking_eq_max_of_pos`, `optimalMatchmaking_mem_Ico`,
    `isMaxOn_instNetUtility_barrierCost`, `eq_optimalMatchmaking_of_isMaxOn_barrierCost`,
    `isMaxOn_instNetUtility_barrierCost_iff`, `valueEnvelope_barrierCost_eq`,
    `valueEnvelope_barrierCost_eq_abs`, `optimalMatchmaking_eq_zero_of_mem_Icc`,
    `optimalMatchmaking_pos`, `strictMonoOn_optimalMatchmaking`,
    `tendsto_optimalMatchmaking_atTop`, `continuous_optimalMatchmaking`,
    `continuousOn_optimalMatchmaking_Ici`, `hasDerivWithinAt_optimalMatchmaking_Iic`,
    `hasDerivWithinAt_optimalMatchmaking_Ici`, `not_differentiableAt_optimalMatchmaking`.

## Source correspondence

Read against `main_1225.tex`:
- Sections 3.1.1–3.1.2 (lines 489–508): `IsAdmissibleSortingCost`, `instNetUtility`,
  `valueEnvelope`.
- Section 3.2 (`\label{lem:V_increasing}`, lines 718–741): automatic continuity of `C` on `[0, 1)`,
  existence of a maximizer, nonnegativity, monotonicity of `V`, and sharpness witness
  `valueEnvelope_barrierCost_two_eq_zero`.
- Section 3.4 (`\eqref{eq:barrier_cost}` and `\label{prop:phase_transition}`, lines 841–890):
  `barrierCost`, `optimalMatchmaking`, unique global optimality, explicit formula for
  `valueEnvelope (barrierCost κ)`, disordered/ordered phases, asymptotic limit `1`, and
  second-order phase transition at `r_c = √κ`.

## Formalization Notes

None in the formalized statements (`\label{lem:V_increasing}` and `\label{prop:phase_transition}`).
Note that `\label{lem:V_increasing}` asserts nondecreasing monotonicity (confirmed sharp by
`valueEnvelope_barrierCost_two_eq_zero`, where `valueEnvelope` vanishes identically on `[0, 1]`),
whereas the informal proof prose (line 736) and `\label{rem:why_needed_for_separation}`
informally speak of strict monotonicity.
-/

@[expose] public section

noncomputable section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2512_22038.MeanFieldRating

/-! ### Admissible sorting costs, instantaneous net utility, and value envelope -/

/-- Admissibility conditions for a queueing/sorting cost function `C : ℝ → ℝ` on `[0, 1)`:
convexity, monotonicity, nonnegativity, vanishing at `0`, and blow-up to `+∞` as `η → 1⁻`. -/
structure IsAdmissibleSortingCost (C : ℝ → ℝ) : Prop where
  /-- `C` is convex on `[0, 1)`. -/
  convexOn : ConvexOn ℝ (Ico 0 1) C
  /-- `C` is nondecreasing on `[0, 1)`. -/
  monotoneOn : MonotoneOn C (Ico 0 1)
  /-- `C` takes nonnegative values on `[0, 1)`. -/
  nonneg : ∀ η ∈ Ico (0 : ℝ) 1, 0 ≤ C η
  /-- `C` vanishes at random matching `η = 0`. -/
  zero_eq : C 0 = 0
  /-- `C` diverges to `+∞` as `η → 1⁻`. -/
  tendsto_atTop : Tendsto C (𝓝[<] (1 : ℝ)) atTop

/-- Definitional characterization of `IsAdmissibleSortingCost`. -/
theorem isAdmissibleSortingCost_def (C : ℝ → ℝ) :
    IsAdmissibleSortingCost C ↔
      ConvexOn ℝ (Ico 0 1) C ∧
      MonotoneOn C (Ico 0 1) ∧
      (∀ η ∈ Ico (0 : ℝ) 1, 0 ≤ C η) ∧
      C 0 = 0 ∧
      Tendsto C (𝓝[<] (1 : ℝ)) atTop :=
  ⟨fun h ↦ ⟨h.convexOn, h.monotoneOn, h.nonneg, h.zero_eq, h.tendsto_atTop⟩,
   fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, h3, h4, h5⟩⟩

/-- Equivalence characterization of `IsAdmissibleSortingCost`. -/
@[simp, grind =]
theorem isAdmissibleSortingCost_iff (C : ℝ → ℝ) :
    IsAdmissibleSortingCost C ↔
      ConvexOn ℝ (Ico 0 1) C ∧
      MonotoneOn C (Ico 0 1) ∧
      (∀ η ∈ Ico (0 : ℝ) 1, 0 ≤ C η) ∧
      C 0 = 0 ∧
      Tendsto C (𝓝[<] (1 : ℝ)) atTop :=
  isAdmissibleSortingCost_def C

/-- Instantaneous net utility `U(r, η) = η r^2 - C(η)` from match quality `η r^2` minus
sorting cost `C(η)`. -/
def instNetUtility (C : ℝ → ℝ) (r η : ℝ) : ℝ := η * r ^ 2 - C η

/-- Definitional unfolding of `instNetUtility`. -/
theorem instNetUtility_def (C : ℝ → ℝ) (r η : ℝ) :
    instNetUtility C r η = η * r ^ 2 - C η := rfl

/-- Instantaneous net utility is even in the accuracy variable `r`. -/
@[simp, grind =]
theorem instNetUtility_neg (C : ℝ → ℝ) (r η : ℝ) :
    instNetUtility C (-r) η = instNetUtility C r η := by
  simp [instNetUtility]

/-- At zero accuracy `r = 0`, instantaneous net utility reduces to `-C η`. -/
@[simp, grind =]
theorem instNetUtility_zero_left (C : ℝ → ℝ) (η : ℝ) :
    instNetUtility C 0 η = -C η := by
  simp [instNetUtility]

/-- At zero sorting intensity `η = 0`, instantaneous net utility reduces to `-C 0`. -/
@[simp, grind =]
theorem instNetUtility_zero_right (C : ℝ → ℝ) (r : ℝ) :
    instNetUtility C r 0 = -C 0 := by
  simp [instNetUtility]

/-- Value envelope `V(r) = sup_{η ∈ [0, 1)} U(r, η)` of instantaneous net utility. -/
def valueEnvelope (C : ℝ → ℝ) (r : ℝ) : ℝ :=
  sSup ((fun η ↦ instNetUtility C r η) '' Ico 0 1)

/-- Definitional unfolding of `valueEnvelope`. -/
theorem valueEnvelope_def (C : ℝ → ℝ) (r : ℝ) :
    valueEnvelope C r = sSup ((fun η ↦ instNetUtility C r η) '' Ico 0 1) := rfl

/-- The value envelope is even in `r`. -/
@[simp, grind =]
theorem valueEnvelope_neg (C : ℝ → ℝ) (r : ℝ) :
    valueEnvelope C (-r) = valueEnvelope C r := by
  simp only [valueEnvelope_def, instNetUtility_neg]

/-- An admissible sorting cost `C` is right-continuous at `0` within `[0, ∞)` by convexity,
nonnegativity, and `C 0 = 0`. -/
theorem IsAdmissibleSortingCost.continuousWithinAt_zero {C : ℝ → ℝ}
    (hC : IsAdmissibleSortingCost C) : ContinuousWithinAt C (Ici 0) 0 := by
  have hhalf : (1 / 2 : ℝ) ∈ Ico (0 : ℝ) 1 := by norm_num
  have hzero : (0 : ℝ) ∈ Ico (0 : ℝ) 1 := by norm_num
  have hupper : Tendsto (fun η : ℝ ↦ 2 * C (1 / 2) * η) (𝓝[Ici 0] 0) (𝓝 (C 0)) := by
    rw [hC.zero_eq]
    have hcont : Continuous fun η : ℝ ↦ 2 * C (1 / 2) * η := continuous_const.mul continuous_id
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by rw [hC.zero_eq]; exact tendsto_const_nhds)
    hupper ?_ ?_
  · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds one_pos)] with η hη0 hη1
    exact hC.nonneg η ⟨hη0, hη1⟩
  · filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with η hη0 hηhalf
    have hconv := hC.convexOn.2 hzero hhalf
      (show (0 : ℝ) ≤ 1 - 2 * η by linarith [mem_Iic.mp hηhalf])
      (show (0 : ℝ) ≤ 2 * η by linarith [mem_Ici.mp hη0])
      (by ring)
    have hpt : (1 - 2 * η) • (0 : ℝ) + (2 * η) • (1 / 2 : ℝ) = η := by
      simp only [smul_eq_mul]
      ring
    rw [hpt, hC.zero_eq] at hconv
    simp only [smul_eq_mul] at hconv
    linarith

/-- Any admissible sorting cost `C` is automatically continuous on the whole domain `[0, 1)`. -/
theorem IsAdmissibleSortingCost.continuousOn {C : ℝ → ℝ}
    (hC : IsAdmissibleSortingCost C) : ContinuousOn C (Ico 0 1) :=
  hC.convexOn.continuousOn_Ico hC.continuousWithinAt_zero

/-- For any admissible sorting cost `C` and accuracy `r`, `η ↦ U(r, η)` is continuous on
`[0, 1)`. -/
theorem IsAdmissibleSortingCost.continuousOn_instNetUtility {C : ℝ → ℝ}
    (hC : IsAdmissibleSortingCost C) (r : ℝ) : ContinuousOn (instNetUtility C r) (Ico 0 1) :=
  ((continuousOn_id.mul continuousOn_const).sub hC.continuousOn).congr
    fun η _ ↦ instNetUtility_def C r η

/-- The image of `[0, 1)` under `η ↦ instNetUtility C r η` is nonempty. -/
theorem image_instNetUtility_nonempty (C : ℝ → ℝ) (r : ℝ) :
    ((fun η ↦ instNetUtility C r η) '' Ico 0 1).Nonempty :=
  ⟨instNetUtility C r 0, 0, ⟨le_rfl, one_pos⟩, rfl⟩

/-- Under an admissible sorting cost, `η ↦ instNetUtility C r η` attains a global maximum on
`[0, 1)`, and `valueEnvelope C r` equals this maximum value. -/
theorem IsAdmissibleSortingCost.exists_isMaxOn_instNetUtility {C : ℝ → ℝ}
    (hC : IsAdmissibleSortingCost C) (r : ℝ) :
    ∃ ηStar ∈ Ico (0 : ℝ) 1,
      IsMaxOn (instNetUtility C r) (Ico 0 1) ηStar ∧
        valueEnvelope C r = instNetUtility C r ηStar := by
  have hev : ∀ᶠ η in 𝓝[<] (1 : ℝ), r ^ 2 < C η :=
    hC.tendsto_atTop.eventually (eventually_gt_atTop (r ^ 2))
  obtain ⟨a, ha1, ha_sub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hev
  let b : ℝ := max 0 ((a + 1) / 2)
  have hb0 : 0 ≤ b := le_max_left 0 _
  have hb1 : b < 1 := max_lt one_pos (by linarith [mem_Iio.mp ha1])
  have hab : a < b := lt_of_lt_of_le (by linarith [mem_Iio.mp ha1]) (le_max_right 0 _)
  have hIcc_sub : Icc (0 : ℝ) b ⊆ Ico 0 1 := fun η hη ↦ ⟨hη.1, hη.2.trans_lt hb1⟩
  have hcont_Icc : ContinuousOn (instNetUtility C r) (Icc 0 b) :=
    (hC.continuousOn_instNetUtility r).mono hIcc_sub
  obtain ⟨ηStar, hηStar_Icc, hmax_Icc⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨(0 : ℝ), le_rfl, hb0⟩ hcont_Icc
  have h0_mem : (0 : ℝ) ∈ Icc 0 b := ⟨le_rfl, hb0⟩
  have h0_le : 0 ≤ instNetUtility C r ηStar := by
    have hval0 : instNetUtility C r 0 = 0 := by simp [instNetUtility_zero_right, hC.zero_eq]
    simpa [hval0] using hmax_Icc h0_mem
  have hmax_Ico : IsMaxOn (instNetUtility C r) (Ico 0 1) ηStar := by
    intro η hη
    by_cases hηb : η ≤ b
    · exact hmax_Icc ⟨hη.1, hηb⟩
    · have hbη : b < η := lt_of_not_ge hηb
      have hC_gt : r ^ 2 < C η := ha_sub ⟨hab.trans hbη, hη.2⟩
      have hmul : η * r ^ 2 ≤ 1 * r ^ 2 := mul_le_mul_of_nonneg_right hη.2.le (sq_nonneg r)
      have hneg : instNetUtility C r η < 0 := by
        rw [instNetUtility_def]
        linarith
      exact hneg.le.trans h0_le
  have hbdd : BddAbove ((fun η ↦ instNetUtility C r η) '' Ico 0 1) :=
    ⟨instNetUtility C r ηStar, fun _ ⟨η, hη, hy⟩ ↦ hy ▸ hmax_Ico hη⟩
  have hsup : valueEnvelope C r = instNetUtility C r ηStar := by
    refine le_antisymm ?_ ?_
    · exact csSup_le (image_instNetUtility_nonempty C r) fun _ ⟨η, hη, hy⟩ ↦ hy ▸ hmax_Ico hη
    · exact le_csSup hbdd ⟨ηStar, hIcc_sub hηStar_Icc, rfl⟩
  exact ⟨ηStar, hIcc_sub hηStar_Icc, hmax_Ico, hsup⟩

/-- Under an admissible sorting cost, the set of utilities `{U(r, η) | η ∈ [0, 1)}` is bounded
above for every `r : ℝ`. -/
theorem IsAdmissibleSortingCost.bddAbove_image_instNetUtility {C : ℝ → ℝ}
    (hC : IsAdmissibleSortingCost C) (r : ℝ) :
    BddAbove ((fun η ↦ instNetUtility C r η) '' Ico 0 1) := by
  obtain ⟨ηStar, _, hmax, _⟩ := hC.exists_isMaxOn_instNetUtility r
  exact ⟨instNetUtility C r ηStar, fun _ ⟨η, hη, hy⟩ ↦ hy ▸ hmax hη⟩

/-- Pointwise upper bound `U(r, η) ≤ V(r)` for any `η ∈ [0, 1)`. -/
theorem IsAdmissibleSortingCost.instNetUtility_le_valueEnvelope {C : ℝ → ℝ}
    (hC : IsAdmissibleSortingCost C) (r : ℝ) {η : ℝ} (hη : η ∈ Ico (0 : ℝ) 1) :
    instNetUtility C r η ≤ valueEnvelope C r :=
  le_csSup (hC.bddAbove_image_instNetUtility r) ⟨η, hη, rfl⟩

/-- The value envelope `V(r)` is nonnegative for every `r : ℝ`. -/
theorem IsAdmissibleSortingCost.valueEnvelope_nonneg {C : ℝ → ℝ}
    (hC : IsAdmissibleSortingCost C) (r : ℝ) : 0 ≤ valueEnvelope C r := by
  have h0 : instNetUtility C r 0 = 0 := by simp [instNetUtility_zero_right, hC.zero_eq]
  rw [← h0]
  exact hC.instNetUtility_le_valueEnvelope r ⟨le_rfl, one_pos⟩

/-- At zero accuracy `r = 0`, the value envelope vanishes: `V(0) = 0`. -/
theorem IsAdmissibleSortingCost.valueEnvelope_zero {C : ℝ → ℝ}
    (hC : IsAdmissibleSortingCost C) : valueEnvelope C 0 = 0 := by
  refine le_antisymm ?_ (hC.valueEnvelope_nonneg 0)
  refine csSup_le (image_instNetUtility_nonempty C 0) ?_
  rintro _ ⟨η, hη, rfl⟩
  dsimp only
  rw [instNetUtility_zero_left]
  exact neg_nonpos.mpr (hC.nonneg η hη)

/-- The value envelope `V(r)` is nondecreasing on `[0, ∞)`. -/
theorem IsAdmissibleSortingCost.monotoneOn_valueEnvelope_Ici {C : ℝ → ℝ}
    (hC : IsAdmissibleSortingCost C) : MonotoneOn (valueEnvelope C) (Ici 0) := by
  intro r₁ hr₁ r₂ hr₂ hr₁₂
  obtain ⟨η₁, hη₁, _, hV₁⟩ := hC.exists_isMaxOn_instNetUtility r₁
  have hsq : r₁ ^ 2 ≤ r₂ ^ 2 := by nlinarith [mem_Ici.mp hr₁, mem_Ici.mp hr₂]
  have hU : instNetUtility C r₁ η₁ ≤ instNetUtility C r₂ η₁ := by
    rw [instNetUtility_def, instNetUtility_def]
    linarith [mul_le_mul_of_nonneg_left hsq hη₁.1]
  rw [hV₁]
  exact hU.trans (hC.instNetUtility_le_valueEnvelope r₂ hη₁)

/-- The value envelope `V(r)` is nondecreasing on `(0, 1]`. -/
theorem IsAdmissibleSortingCost.monotoneOn_valueEnvelope_Ioc {C : ℝ → ℝ}
    (hC : IsAdmissibleSortingCost C) : MonotoneOn (valueEnvelope C) (Ioc 0 1) :=
  hC.monotoneOn_valueEnvelope_Ici.mono fun _ hx ↦ hx.1.le

/-- The value envelope `V(r)` is nondecreasing on `[0, 1]`. -/
theorem IsAdmissibleSortingCost.monotoneOn_valueEnvelope_Icc {C : ℝ → ℝ}
    (hC : IsAdmissibleSortingCost C) : MonotoneOn (valueEnvelope C) (Icc 0 1) :=
  hC.monotoneOn_valueEnvelope_Ici.mono Icc_subset_Ici_self

/-! ### Queueing barrier cost and matchmaking phase transition -/

/-- Queueing-theoretic barrier sorting cost `C(η) = κ ((1 - η)⁻¹ - 1)`. -/
def barrierCost (κ η : ℝ) : ℝ := κ * ((1 - η)⁻¹ - 1)

/-- Definitional unfolding of `barrierCost`. -/
theorem barrierCost_def (κ η : ℝ) : barrierCost κ η = κ * ((1 - η)⁻¹ - 1) := rfl

/-- The barrier cost vanishes at `η = 0`. -/
@[simp, grind =]
theorem barrierCost_zero (κ : ℝ) : barrierCost κ 0 = 0 := by
  simp [barrierCost]

/-- The barrier cost vanishes identically when `κ = 0`. -/
@[simp, grind =]
theorem barrierCost_zero_left (η : ℝ) : barrierCost 0 η = 0 := by
  simp [barrierCost]

/-- For `0 ≤ κ` and `η ∈ [0, 1)`, `barrierCost κ η ≥ 0`. -/
theorem barrierCost_nonneg {κ : ℝ} (hκ : 0 ≤ κ) {η : ℝ} (hη : η ∈ Ico (0 : ℝ) 1) :
    0 ≤ barrierCost κ η := by
  have h1 : 0 < 1 - η := sub_pos.mpr hη.2
  have h2 : 1 - η ≤ 1 := sub_le_self 1 hη.1
  have hinv : 1 ≤ (1 - η)⁻¹ := (one_le_inv₀ h1).mpr h2
  rw [barrierCost_def]
  exact mul_nonneg hκ (sub_nonneg.mpr hinv)

/-- For `0 < κ`, `barrierCost κ` is strictly increasing on `[0, 1)`. -/
theorem strictMonoOn_barrierCost {κ : ℝ} (hκ : 0 < κ) :
    StrictMonoOn (barrierCost κ) (Ico 0 1) := by
  intro η₁ hη₁ η₂ hη₂ hlt
  have hpos₂ : 0 < 1 - η₂ := sub_pos.mpr hη₂.2
  have hsub : 1 - η₂ < 1 - η₁ := sub_lt_sub_left hlt 1
  have hinv : (1 - η₁)⁻¹ < (1 - η₂)⁻¹ := inv_strictAnti₀ hpos₂ hsub
  rw [barrierCost_def, barrierCost_def]
  exact mul_lt_mul_of_pos_left (sub_lt_sub_right hinv 1) hκ

/-- For `0 < κ`, `barrierCost κ` is strictly convex on `[0, 1)`. -/
theorem strictConvexOn_barrierCost {κ : ℝ} (hκ : 0 < κ) :
    StrictConvexOn ℝ (Ico 0 1) (barrierCost κ) := by
  refine ⟨convex_Ico 0 1, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, barrierCost_def]
  set u := 1 - x
  set v := 1 - y
  have hu : 0 < u := sub_pos.mpr hx.2
  have hv : 0 < v := sub_pos.mpr hy.2
  have huv : u ≠ v := fun h ↦ hxy (by linarith)
  have hlin : 1 - (a * x + b * y) = a * u + b * v := by
    calc
      1 - (a * x + b * y) = (a + b) - (a * x + b * y) := by rw [hab]
      _ = a * u + b * v := by dsimp [u, v]; ring
  have hden : 0 < a * u + b * v := add_pos (mul_pos ha hu) (mul_pos hb hv)
  have hid : (a * u + b * v) * (a * u⁻¹ + b * v⁻¹) - (a + b) ^ 2 =
      a * b * (u - v) ^ 2 / (u * v) := by
    field_simp
    ring
  have hpos_diff : 0 < a * b * (u - v) ^ 2 / (u * v) := by
    have hsq : 0 < (u - v) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr huv)
    positivity
  have hprod : 1 < (a * u + b * v) * (a * u⁻¹ + b * v⁻¹) := by
    rw [hab, one_pow] at hid
    linarith
  have hinv_lt : (a * u + b * v)⁻¹ < a * u⁻¹ + b * v⁻¹ :=
    (inv_lt_iff_one_lt_mul₀ hden).mpr (by rw [mul_comm]; exact hprod)
  rw [hlin]
  have hsub_lt : (a * u + b * v)⁻¹ - 1 < a * (u⁻¹ - 1) + b * (v⁻¹ - 1) := by
    have h1 : a * (u⁻¹ - 1) + b * (v⁻¹ - 1) = (a * u⁻¹ + b * v⁻¹) - (a + b) := by ring
    rw [h1, hab]
    linarith
  calc
    κ * ((a * u + b * v)⁻¹ - 1) < κ * (a * (u⁻¹ - 1) + b * (v⁻¹ - 1)) :=
      mul_lt_mul_of_pos_left hsub_lt hκ
    _ = a * (κ * (u⁻¹ - 1)) + b * (κ * (v⁻¹ - 1)) := by ring

/-- For `0 < κ`, `barrierCost κ` diverges to `+∞` as `η → 1⁻`. -/
theorem tendsto_barrierCost_atTop {κ : ℝ} (hκ : 0 < κ) :
    Tendsto (barrierCost κ) (𝓝[<] (1 : ℝ)) atTop := by
  have hsub : Tendsto (fun η : ℝ ↦ 1 - η) (𝓝[<] (1 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc : Continuous fun η : ℝ ↦ 1 - η := continuous_const.sub continuous_id
      simpa using (hc.tendsto (1 : ℝ)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with η hη
      exact sub_pos.mpr (mem_Iio.mp hη)
  have hinv : Tendsto (fun η : ℝ ↦ (1 - η)⁻¹) (𝓝[<] (1 : ℝ)) atTop :=
    tendsto_inv_nhdsGT_zero.comp hsub
  have hshift : Tendsto (fun η : ℝ ↦ (1 - η)⁻¹ - 1) (𝓝[<] (1 : ℝ)) atTop := by
    simpa [sub_eq_add_neg] using hinv.atTop_add tendsto_const_nhds
  exact (hshift.const_mul_atTop hκ).congr fun η ↦ (barrierCost_def κ η).symm

/-- For `0 < κ`, `barrierCost κ` satisfies `IsAdmissibleSortingCost`. -/
theorem isAdmissibleSortingCost_barrierCost {κ : ℝ} (hκ : 0 < κ) :
    IsAdmissibleSortingCost (barrierCost κ) where
  convexOn := (strictConvexOn_barrierCost hκ).convexOn
  monotoneOn := (strictMonoOn_barrierCost hκ).monotoneOn
  nonneg := fun _ hη ↦ barrierCost_nonneg hκ.le hη
  zero_eq := barrierCost_zero κ
  tendsto_atTop := tendsto_barrierCost_atTop hκ

/-- Closed-form optimal matchmaking intensity `η^*(r) = 0` for `r ≤ √κ` and
`η^*(r) = 1 - √κ / r` for `r > √κ`. -/
def optimalMatchmaking (κ r : ℝ) : ℝ :=
  if r ≤ Real.sqrt κ then 0 else 1 - Real.sqrt κ / r

/-- Definitional unfolding of `optimalMatchmaking`. -/
theorem optimalMatchmaking_def (κ r : ℝ) :
    optimalMatchmaking κ r = if r ≤ Real.sqrt κ then 0 else 1 - Real.sqrt κ / r := rfl

/-- At `r = 0`, `optimalMatchmaking κ 0 = 0`. -/
@[simp, grind =]
theorem optimalMatchmaking_zero (κ : ℝ) : optimalMatchmaking κ 0 = 0 := by
  simp [optimalMatchmaking_def, Real.sqrt_nonneg κ]

/-- In the disordered regime `r ≤ √κ`, `optimalMatchmaking κ r = 0`. -/
@[grind =]
theorem optimalMatchmaking_of_le {κ r : ℝ} (hr : r ≤ Real.sqrt κ) :
    optimalMatchmaking κ r = 0 := by
  simp [optimalMatchmaking_def, hr]

/-- In the ordered regime `√κ < r`, `optimalMatchmaking κ r = 1 - √κ / r`. -/
theorem optimalMatchmaking_of_lt {κ r : ℝ} (hr : Real.sqrt κ < r) :
    optimalMatchmaking κ r = 1 - Real.sqrt κ / r := by
  simp [optimalMatchmaking_def, not_le.mpr hr]

/-- On `r > 0`, `optimalMatchmaking κ r` coincides with `max 0 (1 - √κ / r)`. -/
theorem optimalMatchmaking_eq_max_of_pos (κ : ℝ) {r : ℝ} (hr : 0 < r) :
    optimalMatchmaking κ r = max 0 (1 - Real.sqrt κ / r) := by
  by_cases hle : r ≤ Real.sqrt κ
  · have hdiv : 1 ≤ Real.sqrt κ / r := (one_le_div hr).mpr hle
    rw [optimalMatchmaking_of_le hle, max_eq_left (sub_nonpos.mpr hdiv)]
  · have hlt : Real.sqrt κ < r := lt_of_not_ge hle
    have hdiv : Real.sqrt κ / r < 1 := (div_lt_one hr).mpr hlt
    rw [optimalMatchmaking_of_lt hlt, max_eq_right (sub_nonneg.mpr hdiv.le)]

/-- For `0 < κ`, `optimalMatchmaking κ r` lies in the admissible interval `[0, 1)`. -/
theorem optimalMatchmaking_mem_Ico {κ : ℝ} (hκ : 0 < κ) (r : ℝ) :
    optimalMatchmaking κ r ∈ Ico (0 : ℝ) 1 := by
  by_cases hle : r ≤ Real.sqrt κ
  · rw [optimalMatchmaking_of_le hle]
    exact ⟨le_rfl, one_pos⟩
  · have hlt : Real.sqrt κ < r := lt_of_not_ge hle
    have hsqrt_pos : 0 < Real.sqrt κ := Real.sqrt_pos.mpr hκ
    have hr_pos : 0 < r := hsqrt_pos.trans hlt
    have hdiv_pos : 0 < Real.sqrt κ / r := div_pos hsqrt_pos hr_pos
    have hdiv_lt : Real.sqrt κ / r < 1 := (div_lt_one hr_pos).mpr hlt
    rw [optimalMatchmaking_of_lt hlt]
    exact ⟨by linarith, by linarith⟩

/-- Algebraic upper bound in the disordered phase: when `0 < κ` and `0 ≤ r ≤ √κ`,
`instNetUtility (barrierCost κ) r η ≤ 0` on `[0, 1)`, with strict inequality for `0 < η`. -/
private lemma instNetUtility_barrierCost_neg_of_pos {κ r η : ℝ} (hκ : 0 < κ)
    (hr : 0 ≤ r) (hrc : r ≤ Real.sqrt κ) (hη : η ∈ Ico (0 : ℝ) 1) (hη0 : 0 < η) :
    instNetUtility (barrierCost κ) r η < 0 := by
  have h1 : 0 < 1 - η := sub_pos.mpr hη.2
  have hsq : r ^ 2 ≤ κ := by
    have h1' : r ^ 2 ≤ (Real.sqrt κ) ^ 2 := by nlinarith [Real.sqrt_nonneg κ]
    simpa [Real.sq_sqrt hκ.le] using h1'
  have hid : (1 - η) * instNetUtility (barrierCost κ) r η = -(η * (κ - r ^ 2 * (1 - η))) := by
    rw [instNetUtility_def, barrierCost_def]
    field_simp
    ring
  have hgap : 0 < κ - r ^ 2 * (1 - η) := by
    have hmul : r ^ 2 * (1 - η) ≤ κ * (1 - η) := mul_le_mul_of_nonneg_right hsq h1.le
    have hkη : 0 < κ * η := mul_pos hκ hη0
    linarith
  have hprod_neg : (1 - η) * instNetUtility (barrierCost κ) r η < 0 := by
    rw [hid]
    exact neg_lt_zero.mpr (mul_pos hη0 hgap)
  nlinarith

/-- Complete-the-square identity for the barrier-cost utility deficit:
`(r - √κ)^2 - U(r, η) = (r (1 - η) - √κ)^2 / (1 - η)`. -/
private lemma sub_instNetUtility_barrierCost_eq {κ r η : ℝ} (hκ : 0 < κ)
    (hη : η ∈ Ico (0 : ℝ) 1) :
    (r - Real.sqrt κ) ^ 2 - instNetUtility (barrierCost κ) r η =
      (r * (1 - η) - Real.sqrt κ) ^ 2 / (1 - η) := by
  have h1 : 1 - η ≠ 0 := (sub_pos.mpr hη.2).ne'
  set s := Real.sqrt κ
  have hsq : κ = s ^ 2 := (Real.sq_sqrt hκ.le).symm
  rw [instNetUtility_def, barrierCost_def, hsq]
  field_simp
  ring

/-- Value of `instNetUtility (barrierCost κ) r` at `optimalMatchmaking κ r` in the ordered
phase `√κ < r`. -/
private lemma instNetUtility_barrierCost_optimal_of_lt {κ r : ℝ} (hκ : 0 < κ)
    (hlt : Real.sqrt κ < r) :
    instNetUtility (barrierCost κ) r (optimalMatchmaking κ r) = (r - Real.sqrt κ) ^ 2 := by
  have hsqrt_pos : 0 < Real.sqrt κ := Real.sqrt_pos.mpr hκ
  have hr_pos : 0 < r := hsqrt_pos.trans hlt
  have hstar_mem : optimalMatchmaking κ r ∈ Ico (0 : ℝ) 1 := optimalMatchmaking_mem_Ico hκ r
  have hid := sub_instNetUtility_barrierCost_eq (r := r) hκ hstar_mem
  have hzero : r * (1 - optimalMatchmaking κ r) - Real.sqrt κ = 0 := by
    rw [optimalMatchmaking_of_lt hlt]
    field_simp
    ring
  rw [hzero, zero_pow two_ne_zero, zero_div, sub_eq_zero] at hid
  exact hid.symm

/-- For `0 < κ` and `0 ≤ r`, `optimalMatchmaking κ r` maximizes `instNetUtility (barrierCost κ) r`
on `[0, 1)`. -/
theorem isMaxOn_instNetUtility_barrierCost {κ r : ℝ} (hκ : 0 < κ) (hr : 0 ≤ r) :
    IsMaxOn (instNetUtility (barrierCost κ) r) (Ico 0 1) (optimalMatchmaking κ r) := by
  intro η hη
  by_cases hle : r ≤ Real.sqrt κ
  · rw [optimalMatchmaking_of_le hle, instNetUtility_zero_right, barrierCost_zero, neg_zero]
    rcases eq_or_lt_of_le hη.1 with rfl | hη0
    · simp [instNetUtility_zero_right]
    · exact (instNetUtility_barrierCost_neg_of_pos hκ hr hle hη hη0).le
  · have hlt : Real.sqrt κ < r := lt_of_not_ge hle
    have hval_star := instNetUtility_barrierCost_optimal_of_lt hκ hlt
    have hdiff : 0 ≤ (r - Real.sqrt κ) ^ 2 - instNetUtility (barrierCost κ) r η := by
      rw [sub_instNetUtility_barrierCost_eq hκ hη]
      exact div_nonneg (sq_nonneg _) (sub_pos.mpr hη.2).le
    rw [hval_star]
    exact sub_nonneg.mp hdiff

/-- For `0 < κ` and `0 ≤ r`, `optimalMatchmaking κ r` is the unique global maximizer of
`instNetUtility (barrierCost κ) r` on `[0, 1)`. -/
theorem eq_optimalMatchmaking_of_isMaxOn_barrierCost {κ r η : ℝ} (hκ : 0 < κ) (hr : 0 ≤ r)
    (hη : η ∈ Ico (0 : ℝ) 1) (hmax : IsMaxOn (instNetUtility (barrierCost κ) r) (Ico 0 1) η) :
    η = optimalMatchmaking κ r := by
  by_cases hle : r ≤ Real.sqrt κ
  · rw [optimalMatchmaking_of_le hle]
    by_contra hne
    have hη0 : 0 < η := lt_of_le_of_ne hη.1 (Ne.symm hne)
    have hlt := instNetUtility_barrierCost_neg_of_pos hκ hr hle hη hη0
    have h0 : 0 ≤ instNetUtility (barrierCost κ) r η := by
      have h0val : instNetUtility (barrierCost κ) r 0 = 0 := by
        simp [instNetUtility_zero_right]
      simpa [h0val] using hmax ⟨le_rfl, one_pos⟩
    linarith
  · have hlt : Real.sqrt κ < r := lt_of_not_ge hle
    have hstar_mem : optimalMatchmaking κ r ∈ Ico (0 : ℝ) 1 := optimalMatchmaking_mem_Ico hκ r
    have hsqrt_pos : 0 < Real.sqrt κ := Real.sqrt_pos.mpr hκ
    have hr_pos : 0 < r := hsqrt_pos.trans hlt
    have hle_star := hmax hstar_mem
    have hge_star := isMaxOn_instNetUtility_barrierCost hκ hr hη
    have heq_val : instNetUtility (barrierCost κ) r η =
        instNetUtility (barrierCost κ) r (optimalMatchmaking κ r) := le_antisymm hge_star hle_star
    have hval_star := instNetUtility_barrierCost_optimal_of_lt hκ hlt
    have hdiv0 : (r * (1 - η) - Real.sqrt κ) ^ 2 / (1 - η) = 0 := by
      rw [← sub_instNetUtility_barrierCost_eq hκ hη, heq_val, hval_star, sub_self]
    have h1 : 1 - η ≠ 0 := (sub_pos.mpr hη.2).ne'
    have hsq0 : (r * (1 - η) - Real.sqrt κ) ^ 2 = 0 := (div_eq_zero_iff.mp hdiv0).resolve_right h1
    have hlin0 : r * (1 - η) - Real.sqrt κ = 0 := sq_eq_zero_iff.mp hsq0
    rw [optimalMatchmaking_of_lt hlt]
    field_simp
    linarith

/-- Characterization of global maximizers of `instNetUtility (barrierCost κ) r` on `[0, 1)` for
`0 < κ` and `0 ≤ r`: `η` is a maximizer iff `η = optimalMatchmaking κ r`. -/
theorem isMaxOn_instNetUtility_barrierCost_iff {κ r η : ℝ} (hκ : 0 < κ) (hr : 0 ≤ r)
    (hη : η ∈ Ico (0 : ℝ) 1) :
    IsMaxOn (instNetUtility (barrierCost κ) r) (Ico 0 1) η ↔ η = optimalMatchmaking κ r :=
  ⟨eq_optimalMatchmaking_of_isMaxOn_barrierCost hκ hr hη,
   fun h ↦ h ▸ isMaxOn_instNetUtility_barrierCost hκ hr⟩

/-- Closed-form value envelope for `barrierCost κ` on `0 ≤ r`:
`V(r) = 0` for `r ≤ √κ` and `V(r) = (r - √κ)^2` for `r > √κ`. -/
theorem valueEnvelope_barrierCost_eq {κ r : ℝ} (hκ : 0 < κ) (hr : 0 ≤ r) :
    valueEnvelope (barrierCost κ) r = if r ≤ Real.sqrt κ then 0 else (r - Real.sqrt κ) ^ 2 := by
  have hC := isAdmissibleSortingCost_barrierCost hκ
  have hstar_mem := optimalMatchmaking_mem_Ico hκ r
  have hmax := isMaxOn_instNetUtility_barrierCost hκ hr
  have hsup : valueEnvelope (barrierCost κ) r =
      instNetUtility (barrierCost κ) r (optimalMatchmaking κ r) := by
    refine le_antisymm ?_ (hC.instNetUtility_le_valueEnvelope r hstar_mem)
    exact csSup_le (image_instNetUtility_nonempty _ r) fun _ ⟨η, hη, hy⟩ ↦ hy ▸ hmax hη
  rw [hsup]
  by_cases hle : r ≤ Real.sqrt κ
  · simp [hle, optimalMatchmaking_of_le hle]
  · have hlt : Real.sqrt κ < r := lt_of_not_ge hle
    simp [hle, instNetUtility_barrierCost_optimal_of_lt hκ hlt]

/-- Closed-form value envelope for `barrierCost κ` for all `r : ℝ`, expressed via `|r|`. -/
theorem valueEnvelope_barrierCost_eq_abs {κ : ℝ} (hκ : 0 < κ) (r : ℝ) :
    valueEnvelope (barrierCost κ) r =
      if |r| ≤ Real.sqrt κ then 0 else (|r| - Real.sqrt κ) ^ 2 := by
  rcases le_total 0 r with hr | hr
  · simpa [abs_of_nonneg hr] using valueEnvelope_barrierCost_eq hκ hr
  · have hneg : 0 ≤ -r := neg_nonneg.mpr hr
    rw [← valueEnvelope_neg (barrierCost κ) r, abs_of_nonpos hr]
    exact valueEnvelope_barrierCost_eq hκ hneg

/-- Sharpness witness for the monotonicity lemma: `barrierCost 2` is admissible. -/
theorem isAdmissibleSortingCost_barrierCost_two :
    IsAdmissibleSortingCost (barrierCost 2) :=
  isAdmissibleSortingCost_barrierCost (by norm_num)

/-- Sharpness witness: under `barrierCost 2`, the value envelope `V(r)` vanishes identically on
`[0, 1]`, showing that `V` need not be strictly increasing on `[0, 1]`. -/
theorem valueEnvelope_barrierCost_two_eq_zero {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    valueEnvelope (barrierCost 2) r = 0 := by
  have hκ : (0 : ℝ) < 2 := by norm_num
  have hle : r ≤ Real.sqrt 2 := by
    have h1 : (1 : ℝ) ≤ Real.sqrt 2 := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]
      norm_num
    exact hr.2.trans h1
  rw [valueEnvelope_barrierCost_eq hκ hr.1]
  simp [hle]

/-- Disordered phase: for `r ∈ [0, √κ]`, the optimal matchmaking policy is identically `0`. -/
theorem optimalMatchmaking_eq_zero_of_mem_Icc {κ r : ℝ} (hr : r ∈ Icc 0 (Real.sqrt κ)) :
    optimalMatchmaking κ r = 0 :=
  optimalMatchmaking_of_le hr.2

/-- Ordered phase positivity: for `0 < κ` and `r > √κ`, the optimal matchmaking intensity is
strictly positive. -/
theorem optimalMatchmaking_pos {κ r : ℝ} (hκ : 0 < κ) (hr : Real.sqrt κ < r) :
    0 < optimalMatchmaking κ r := by
  have hsqrt_pos : 0 < Real.sqrt κ := Real.sqrt_pos.mpr hκ
  have hr_pos : 0 < r := hsqrt_pos.trans hr
  rw [optimalMatchmaking_of_lt hr, sub_pos, div_lt_one hr_pos]
  exact hr

/-- Ordered phase monotonicity: for `0 < κ`, `optimalMatchmaking κ` is strictly increasing on
`[√κ, ∞)`. -/
theorem strictMonoOn_optimalMatchmaking {κ : ℝ} (hκ : 0 < κ) :
    StrictMonoOn (optimalMatchmaking κ) (Ici (Real.sqrt κ)) := by
  intro r₁ hr₁ r₂ hr₂ hlt
  have hsqrt_pos : 0 < Real.sqrt κ := Real.sqrt_pos.mpr hκ
  have hr₂_gt : Real.sqrt κ < r₂ := lt_of_le_of_lt (mem_Ici.mp hr₁) hlt
  rcases eq_or_lt_of_le (mem_Ici.mp hr₁) with rfl | hr₁_gt
  · rw [optimalMatchmaking_of_le le_rfl]
    exact optimalMatchmaking_pos hκ hr₂_gt
  · have hr₁_pos : 0 < r₁ := hsqrt_pos.trans hr₁_gt
    rw [optimalMatchmaking_of_lt hr₁_gt, optimalMatchmaking_of_lt hr₂_gt]
    exact sub_lt_sub_left (div_lt_div_of_pos_left hsqrt_pos hr₁_pos hlt) 1

/-- Asymptotic limit: as accuracy `r → +∞`, `optimalMatchmaking κ r → 1`. -/
theorem tendsto_optimalMatchmaking_atTop (κ : ℝ) :
    Tendsto (optimalMatchmaking κ) atTop (𝓝 1) := by
  have hdiv : Tendsto (fun r : ℝ ↦ 1 - Real.sqrt κ / r) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := Real.sqrt κ)).div_atTop tendsto_id)
  refine hdiv.congr' ?_
  filter_upwards [eventually_gt_atTop (Real.sqrt κ)] with r hr
  exact (optimalMatchmaking_of_lt hr).symm

/-- For `0 < κ`, `optimalMatchmaking κ` agrees with `r ↦ 1 - √κ / r` on `[√κ, ∞)`. -/
private lemma eqOn_optimalMatchmaking_Ici {κ : ℝ} (hκ : 0 < κ) :
    EqOn (optimalMatchmaking κ) (fun r ↦ 1 - Real.sqrt κ / r) (Ici (Real.sqrt κ)) := by
  intro r hr
  rcases eq_or_lt_of_le (mem_Ici.mp hr) with rfl | hlt
  · have hne : Real.sqrt κ ≠ 0 := (Real.sqrt_pos.mpr hκ).ne'
    dsimp only
    rw [optimalMatchmaking_of_le le_rfl, div_self hne, sub_self]
  · exact optimalMatchmaking_of_lt hlt

/-- For `0 < κ`, `optimalMatchmaking κ` is globally continuous on `ℝ`. -/
theorem continuous_optimalMatchmaking {κ : ℝ} (hκ : 0 < κ) :
    Continuous (optimalMatchmaking κ) := by
  have hleft : ContinuousOn (optimalMatchmaking κ) (Iic (Real.sqrt κ)) :=
    continuousOn_const.congr fun r hr ↦ optimalMatchmaking_of_le (mem_Iic.mp hr)
  have hright_expr : ContinuousOn (fun r : ℝ ↦ 1 - Real.sqrt κ / r) (Ici (Real.sqrt κ)) := by
    refine continuousOn_const.sub (continuousOn_const.div continuousOn_id fun r hr ↦ ?_)
    exact ((Real.sqrt_pos.mpr hκ).trans_le (mem_Ici.mp hr)).ne'
  have hright : ContinuousOn (optimalMatchmaking κ) (Ici (Real.sqrt κ)) :=
    hright_expr.congr (eqOn_optimalMatchmaking_Ici hκ)
  rw [← continuousOn_univ, ← Iic_union_Ici]
  exact hleft.union_of_isClosed hright isClosed_Iic isClosed_Ici

/-- For `0 < κ`, `optimalMatchmaking κ` is continuous on `[0, ∞)` across the critical threshold
`r_c = √κ`. -/
theorem continuousOn_optimalMatchmaking_Ici {κ : ℝ} (hκ : 0 < κ) :
    ContinuousOn (optimalMatchmaking κ) (Ici 0) :=
  (continuous_optimalMatchmaking hκ).continuousOn

/-- Left derivative at `r_c = √κ`: `optimalMatchmaking κ` has derivative `0` within `(-∞, √κ]`
at `r_c = √κ`. -/
theorem hasDerivWithinAt_optimalMatchmaking_Iic (κ : ℝ) :
    HasDerivWithinAt (optimalMatchmaking κ) 0 (Iic (Real.sqrt κ)) (Real.sqrt κ) := by
  refine (hasDerivWithinAt_const (Real.sqrt κ) (Iic (Real.sqrt κ)) (0 : ℝ)).congr ?_ ?_
  · intro r hr
    exact optimalMatchmaking_of_le (mem_Iic.mp hr)
  · exact optimalMatchmaking_of_le le_rfl

/-- Right derivative at `r_c = √κ`: for `0 < κ`, `optimalMatchmaking κ` has strictly positive
derivative `(√κ)⁻¹` within `[√κ, ∞)` at `r_c = √κ`. -/
theorem hasDerivWithinAt_optimalMatchmaking_Ici {κ : ℝ} (hκ : 0 < κ) :
    HasDerivWithinAt (optimalMatchmaking κ) (Real.sqrt κ)⁻¹ (Ici (Real.sqrt κ)) (Real.sqrt κ) := by
  have hsqrt_pos : 0 < Real.sqrt κ := Real.sqrt_pos.mpr hκ
  have hsqrt_ne : Real.sqrt κ ≠ 0 := hsqrt_pos.ne'
  have hinv : HasDerivAt (fun r : ℝ ↦ 1 - Real.sqrt κ * r⁻¹)
      (0 - Real.sqrt κ * (-((Real.sqrt κ) ^ 2)⁻¹)) (Real.sqrt κ) :=
    (hasDerivAt_const (Real.sqrt κ) 1).sub ((hasDerivAt_inv hsqrt_ne).const_mul (Real.sqrt κ))
  have hval : 0 - Real.sqrt κ * (-((Real.sqrt κ) ^ 2)⁻¹) = (Real.sqrt κ)⁻¹ := by
    field_simp
    ring
  rw [hval] at hinv
  refine hinv.hasDerivWithinAt.congr ?_ ?_
  · intro r hr
    simpa [div_eq_mul_inv] using eqOn_optimalMatchmaking_Ici hκ hr
  · simpa [div_eq_mul_inv] using eqOn_optimalMatchmaking_Ici hκ (mem_Ici.mpr le_rfl)

/-- Second-order phase transition: for `0 < κ`, `optimalMatchmaking κ` is not differentiable at
the critical threshold `r_c = √κ` because its left derivative is `0` while its right derivative is
`(√κ)⁻¹ > 0`. -/
theorem not_differentiableAt_optimalMatchmaking {κ : ℝ} (hκ : 0 < κ) :
    ¬ DifferentiableAt ℝ (optimalMatchmaking κ) (Real.sqrt κ) := by
  intro hdiff
  have hleft := hdiff.hasDerivAt.hasDerivWithinAt (s := Iic (Real.sqrt κ))
  have hright := hdiff.hasDerivAt.hasDerivWithinAt (s := Ici (Real.sqrt κ))
  have h0 : deriv (optimalMatchmaking κ) (Real.sqrt κ) = 0 :=
    (uniqueDiffWithinAt_Iic (Real.sqrt κ)).eq_deriv _ hleft
      (hasDerivWithinAt_optimalMatchmaking_Iic κ)
  have hpos : deriv (optimalMatchmaking κ) (Real.sqrt κ) = (Real.sqrt κ)⁻¹ :=
    (uniqueDiffWithinAt_Ici (Real.sqrt κ)).eq_deriv _ hright
      (hasDerivWithinAt_optimalMatchmaking_Ici hκ)
  have hinv_pos : (0 : ℝ) < (Real.sqrt κ)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr hκ)
  linarith

end Papers.arxiv_2512_22038.MeanFieldRating

end
