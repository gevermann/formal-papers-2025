module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Alexander Konrad, Robert Gaugl, Christoph Maier, and Sonja Wogrin, "Implementing Dynamic Power
   Feed-In Limitations of Photovoltaic Systems in Distribution Grids for Generation Expansion
   Planning", arXiv:2503.20619v1, https://arxiv.org/abs/2503.20619v1. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Static and Dynamic Active-Power Feed-In Limitations

Formalization of pointwise and multi-period active-power feed-in limitation rules for photovoltaic
(PV) systems in distribution grids, adapted from Alexander Konrad, Robert Gaugl, Christoph Maier,
and Sonja Wogrin, *Implementing Dynamic Power Feed-In Limitations of Photovoltaic Systems in
Distribution Grids for Generation Expansion Planning* (`arXiv:2503.20619v1`), in Lean with standard
Lean axioms.

Under a regulatory feed-in ratio `fl` applied to installed peak module capacity `pBar`, static
feed-in limitation caps total PV generation at `fl * pBar`, ignoring concurrent local load. Dynamic
feed-in limitation instead caps only net active power injected into the distribution grid
`pGen - demand ≤ fl * pBar`, raising permissible PV generation to `fl * pBar + demand` and
absorbing concurrent self-consumption before curtailing output. Over a multi-period horizon,
allowing dynamic curtailment of peak hours unlocks higher installable PV capacity and strictly
larger annual energy yield while bounding relative curtailment losses by `1 - fl`.

## Main declarations

- **Pointwise static and dynamic PV feed-in rules**:
  `Papers.arxiv_2503_20619.staticFeedInCap`, `Papers.arxiv_2503_20619.staticGeneration`,
  `Papers.arxiv_2503_20619.staticCurtailment`, `Papers.arxiv_2503_20619.dynamicMaxGen`,
  `Papers.arxiv_2503_20619.dynamicGeneration`, `Papers.arxiv_2503_20619.dynamicCurtailment`,
  `Papers.arxiv_2503_20619.netGridFeedIn`,
  `Papers.arxiv_2503_20619.staticGeneration_add_staticCurtailment`,
  `Papers.arxiv_2503_20619.dynamicGeneration_add_dynamicCurtailment`,
  `Papers.arxiv_2503_20619.staticGeneration_le_dynamicGeneration`,
  `Papers.arxiv_2503_20619.dynamicCurtailment_le_staticCurtailment`,
  `Papers.arxiv_2503_20619.dynamicGeneration_sub_staticGeneration`,
  `Papers.arxiv_2503_20619.staticGeneration_lt_dynamicGeneration`,
  `Papers.arxiv_2503_20619.dynamicCurtailment_lt_staticCurtailment`,
  `Papers.arxiv_2503_20619.netGridFeedIn_dynamicGeneration_le`,
  `Papers.arxiv_2503_20619.dynamicCurtailment_eq_zero_iff`,
  `Papers.arxiv_2503_20619.netGridFeedIn_dynamicGeneration_eq_cap_iff`,
  `Papers.arxiv_2503_20619.dynamicCurtailment_mul_cap_sub_netGridFeedIn`,
  `Papers.arxiv_2503_20619.dynamicGeneration_zero_demand`,
  `Papers.arxiv_2503_20619.dynamicGeneration_one_of_le`,
  `Papers.arxiv_2503_20619.dynamicGeneration_mul_left`,
  `Papers.arxiv_2503_20619.concaveOn_dynamicGeneration`,
  `Papers.arxiv_2503_20619.convexOn_dynamicCurtailment`,
  `Papers.arxiv_2503_20619.section2_1_benchmark`.
- **Multi-period horizon energy, curtailment loss bounds, and capacity-expansion gain**:
  `Papers.arxiv_2503_20619.horizonPotentialEnergy`,
  `Papers.arxiv_2503_20619.horizonGeneratedEnergy`,
  `Papers.arxiv_2503_20619.horizonCurtailedEnergy`,
  `Papers.arxiv_2503_20619.horizonStaticGeneratedEnergy`,
  `Papers.arxiv_2503_20619.horizonStaticCurtailedEnergy`,
  `Papers.arxiv_2503_20619.curtailmentLossRatio`,
  `Papers.arxiv_2503_20619.horizonGeneratedEnergy_add_horizonCurtailedEnergy`,
  `Papers.arxiv_2503_20619.horizonStaticGeneratedEnergy_le_horizonGeneratedEnergy`,
  `Papers.arxiv_2503_20619.horizonStaticGeneratedEnergy_lt_horizonGeneratedEnergy`,
  `Papers.arxiv_2503_20619.dynamicCurtailment_le_one_sub_fl_mul`,
  `Papers.arxiv_2503_20619.horizonCurtailedEnergy_le_one_sub_fl_mul`,
  `Papers.arxiv_2503_20619.curtailmentLossRatio_le_one_sub_fl`,
  `Papers.arxiv_2503_20619.dynamicGeneration_expansion_le`,
  `Papers.arxiv_2503_20619.horizonGeneratedEnergy_expansion_le`,
  `Papers.arxiv_2503_20619.horizonGeneratedEnergy_expansion_lt`,
  `Papers.arxiv_2503_20619.lv_annual_regime_witness`.

## Source correspondence

Corresponds to
`_Implementing_Dynamic_Power_Feed-In_Limitations-um.tex`
(`arXiv:2503.20619v1`):

- Section 2.1 and Figure 1: pointwise static vs. dynamic active-power feed-in limitation,
  self-consumption offset, saved generation identity, and the exact `7` kWp / `70%` / `1.4` kW
  numerical example (`section2_1_benchmark`).
- Section 2.2, Equations (2)–(7): pointwise generation bounds, generation-plus-curtailment
  conservation, net grid feed-in cap, and active/inactive curtailment regime characterizations.
- Sections 4.2.1–4.2.3, Figures 6–7: multi-period annual generated and curtailed energy, relative
  curtailment loss bound `1 - fl`, capacity-expansion annual energy gain theorems, and the
  `8760`-hour low-voltage expansion witness (`9.4` kWp at `100%` to `12.4` kWp at `70%`,
  `lv_annual_regime_witness`).
-/

@[expose] public section

namespace Papers.arxiv_2503_20619

/-! ### Pointwise static and dynamic PV feed-in definitions -/

/-- Maximum active grid feed-in power cap `fl * pBar` permitted for a PV unit of installed peak
capacity `pBar` under feed-in limitation ratio `fl`. -/
noncomputable def staticFeedInCap (fl pBar : ℝ) : ℝ := fl * pBar

/-- Definitional unfolding of `staticFeedInCap`. -/
theorem staticFeedInCap_def (fl pBar : ℝ) : staticFeedInCap fl pBar = fl * pBar := rfl

@[simp, grind =]
theorem staticFeedInCap_apply (fl pBar : ℝ) : staticFeedInCap fl pBar = fl * pBar := rfl

/-- Active PV generation `min pAvail (fl * pBar)` under static feed-in limitation, which caps
generator output directly at `fl * pBar` without accounting for concurrent local demand. -/
noncomputable def staticGeneration (fl pBar pAvail : ℝ) : ℝ := min pAvail (fl * pBar)

/-- Definitional unfolding of `staticGeneration`. -/
theorem staticGeneration_def (fl pBar pAvail : ℝ) :
    staticGeneration fl pBar pAvail = min pAvail (fl * pBar) := rfl

@[simp, grind =]
theorem staticGeneration_apply (fl pBar pAvail : ℝ) :
    staticGeneration fl pBar pAvail = min pAvail (fl * pBar) := rfl

/-- Active PV power curtailed `max 0 (pAvail - fl * pBar)` under static feed-in limitation. -/
noncomputable def staticCurtailment (fl pBar pAvail : ℝ) : ℝ := max 0 (pAvail - fl * pBar)

/-- Definitional unfolding of `staticCurtailment`. -/
theorem staticCurtailment_def (fl pBar pAvail : ℝ) :
    staticCurtailment fl pBar pAvail = max 0 (pAvail - fl * pBar) := rfl

@[simp, grind =]
theorem staticCurtailment_apply (fl pBar pAvail : ℝ) :
    staticCurtailment fl pBar pAvail = max 0 (pAvail - fl * pBar) := rfl

/-- Maximum permissible PV generation `fl * pBar + demand` under dynamic feed-in limitation when
concurrent local active-power demand equals `demand`. -/
noncomputable def dynamicMaxGen (fl pBar demand : ℝ) : ℝ := fl * pBar + demand

/-- Definitional unfolding of `dynamicMaxGen`. -/
theorem dynamicMaxGen_def (fl pBar demand : ℝ) :
    dynamicMaxGen fl pBar demand = fl * pBar + demand := rfl

@[simp, grind =]
theorem dynamicMaxGen_apply (fl pBar demand : ℝ) :
    dynamicMaxGen fl pBar demand = fl * pBar + demand := rfl

/-- Active PV generation `min pAvail (fl * pBar + demand)` under dynamic feed-in limitation. -/
noncomputable def dynamicGeneration (fl pBar demand pAvail : ℝ) : ℝ :=
  min pAvail (fl * pBar + demand)

/-- Definitional unfolding of `dynamicGeneration`. -/
theorem dynamicGeneration_def (fl pBar demand pAvail : ℝ) :
    dynamicGeneration fl pBar demand pAvail = min pAvail (fl * pBar + demand) := rfl

@[simp, grind =]
theorem dynamicGeneration_apply (fl pBar demand pAvail : ℝ) :
    dynamicGeneration fl pBar demand pAvail = min pAvail (fl * pBar + demand) := rfl

/-- Active PV power curtailed `max 0 (pAvail - demand - fl * pBar)` under dynamic feed-in
limitation. -/
noncomputable def dynamicCurtailment (fl pBar demand pAvail : ℝ) : ℝ :=
  max 0 (pAvail - demand - fl * pBar)

/-- Definitional unfolding of `dynamicCurtailment`. -/
theorem dynamicCurtailment_def (fl pBar demand pAvail : ℝ) :
    dynamicCurtailment fl pBar demand pAvail = max 0 (pAvail - demand - fl * pBar) := rfl

@[simp, grind =]
theorem dynamicCurtailment_apply (fl pBar demand pAvail : ℝ) :
    dynamicCurtailment fl pBar demand pAvail = max 0 (pAvail - demand - fl * pBar) := rfl

/-- Net active power `pGen - demand` injected into the distribution grid at a node with local PV
generation `pGen` and concurrent active-power consumption `demand`. -/
noncomputable def netGridFeedIn (pGen demand : ℝ) : ℝ := pGen - demand

/-- Definitional unfolding of `netGridFeedIn`. -/
theorem netGridFeedIn_def (pGen demand : ℝ) : netGridFeedIn pGen demand = pGen - demand := rfl

@[simp, grind =]
theorem netGridFeedIn_apply (pGen demand : ℝ) : netGridFeedIn pGen demand = pGen - demand := rfl

/-! ### Power conservation, nonnegativity, and pointwise bounds -/

/-- Under static feed-in limitation, active PV generation plus static curtailment equals available
solar power `pAvail` unconditionally. -/
theorem staticGeneration_add_staticCurtailment (fl pBar pAvail : ℝ) :
    staticGeneration fl pBar pAvail + staticCurtailment fl pBar pAvail = pAvail := by
  simp only [staticGeneration_apply, staticCurtailment_apply]
  rcases le_total pAvail (fl * pBar) with h | h
  · rw [min_eq_left h, max_eq_left (sub_nonpos.mpr h), add_zero]
  · rw [min_eq_right h, max_eq_right (sub_nonneg.mpr h)]; ring

/-- Under dynamic feed-in limitation, active PV generation plus dynamic curtailment equals
available solar power `pAvail` unconditionally. -/
theorem dynamicGeneration_add_dynamicCurtailment (fl pBar demand pAvail : ℝ) :
    dynamicGeneration fl pBar demand pAvail +
      dynamicCurtailment fl pBar demand pAvail = pAvail := by
  simp only [dynamicGeneration_apply, dynamicCurtailment_apply]
  rcases le_total pAvail (fl * pBar + demand) with h | h
  · have hsub : pAvail - demand - fl * pBar ≤ 0 := by linarith
    rw [min_eq_left h, max_eq_left hsub, add_zero]
  · have hsub : 0 ≤ pAvail - demand - fl * pBar := by linarith
    rw [min_eq_right h, max_eq_right hsub]; ring

/-- Static PV generation is nonnegative whenever `fl`, `pBar`, and `pAvail` are nonnegative. -/
theorem staticGeneration_nonneg {fl pBar pAvail : ℝ}
    (hfl : 0 ≤ fl) (hpBar : 0 ≤ pBar) (hpAvail : 0 ≤ pAvail) :
    0 ≤ staticGeneration fl pBar pAvail :=
  le_min hpAvail (mul_nonneg hfl hpBar)

/-- Dynamic PV generation is nonnegative whenever `fl`, `pBar`, `demand`, and `pAvail` are
nonnegative. -/
theorem dynamicGeneration_nonneg {fl pBar demand pAvail : ℝ}
    (hfl : 0 ≤ fl) (hpBar : 0 ≤ pBar) (hd : 0 ≤ demand) (hpAvail : 0 ≤ pAvail) :
    0 ≤ dynamicGeneration fl pBar demand pAvail :=
  le_min hpAvail (add_nonneg (mul_nonneg hfl hpBar) hd)

/-- Static PV generation never exceeds available solar power `pAvail`. -/
theorem staticGeneration_le_avail (fl pBar pAvail : ℝ) :
    staticGeneration fl pBar pAvail ≤ pAvail :=
  min_le_left pAvail (fl * pBar)

/-- Static PV generation never exceeds the static feed-in cap `fl * pBar`. -/
theorem staticGeneration_le_staticFeedInCap (fl pBar pAvail : ℝ) :
    staticGeneration fl pBar pAvail ≤ staticFeedInCap fl pBar :=
  min_le_right pAvail (fl * pBar)

/-- Dynamic PV generation never exceeds available solar power `pAvail`. -/
theorem dynamicGeneration_le_avail (fl pBar demand pAvail : ℝ) :
    dynamicGeneration fl pBar demand pAvail ≤ pAvail :=
  min_le_left pAvail (fl * pBar + demand)

/-- Dynamic PV generation never exceeds the dynamic cap `fl * pBar + demand`. -/
theorem dynamicGeneration_le_dynamicMaxGen (fl pBar demand pAvail : ℝ) :
    dynamicGeneration fl pBar demand pAvail ≤ dynamicMaxGen fl pBar demand :=
  min_le_right pAvail (fl * pBar + demand)

/-- Static PV curtailment is always nonnegative. -/
theorem staticCurtailment_nonneg (fl pBar pAvail : ℝ) :
    0 ≤ staticCurtailment fl pBar pAvail :=
  le_max_left 0 (pAvail - fl * pBar)

/-- Dynamic PV curtailment is always nonnegative. -/
theorem dynamicCurtailment_nonneg (fl pBar demand pAvail : ℝ) :
    0 ≤ dynamicCurtailment fl pBar demand pAvail :=
  le_max_left 0 (pAvail - demand - fl * pBar)

/-- Static PV curtailment never exceeds available solar power `pAvail` when `fl`, `pBar`, and
`pAvail` are nonnegative. -/
theorem staticCurtailment_le_avail {fl pBar pAvail : ℝ}
    (hfl : 0 ≤ fl) (hpBar : 0 ≤ pBar) (hpAvail : 0 ≤ pAvail) :
    staticCurtailment fl pBar pAvail ≤ pAvail :=
  max_le hpAvail (sub_le_self pAvail (mul_nonneg hfl hpBar))

/-- Dynamic PV curtailment never exceeds available solar power `pAvail` when `fl`, `pBar`,
`demand`, and `pAvail` are nonnegative. -/
theorem dynamicCurtailment_le_avail {fl pBar demand pAvail : ℝ}
    (hfl : 0 ≤ fl) (hpBar : 0 ≤ pBar) (hd : 0 ≤ demand) (hpAvail : 0 ≤ pAvail) :
    dynamicCurtailment fl pBar demand pAvail ≤ pAvail :=
  max_le hpAvail (by linarith [add_nonneg (mul_nonneg hfl hpBar) hd])

/-! ### Dominance of dynamic over static feed-in limitation and saved generation -/

/-- For nonnegative demand, dynamic feed-in limitation generates at least as much PV power as
static feed-in limitation. -/
theorem staticGeneration_le_dynamicGeneration {fl pBar demand pAvail : ℝ} (hd : 0 ≤ demand) :
    staticGeneration fl pBar pAvail ≤ dynamicGeneration fl pBar demand pAvail :=
  min_le_min_left pAvail (le_add_of_nonneg_right hd)

/-- For nonnegative demand, dynamic feed-in limitation curtails at most as much PV power as static
feed-in limitation. -/
theorem dynamicCurtailment_le_staticCurtailment {fl pBar demand pAvail : ℝ} (hd : 0 ≤ demand) :
    dynamicCurtailment fl pBar demand pAvail ≤ staticCurtailment fl pBar pAvail :=
  max_le_max_left 0 (by linarith)

/-- By power conservation, additional PV generation unlocked by dynamic over static feed-in
limitation equals the reduction in curtailed power unconditionally. -/
theorem dynamicGeneration_sub_staticGeneration_eq_sub_curtailment (fl pBar demand pAvail : ℝ) :
    dynamicGeneration fl pBar demand pAvail - staticGeneration fl pBar pAvail =
      staticCurtailment fl pBar pAvail - dynamicCurtailment fl pBar demand pAvail := by
  linarith [staticGeneration_add_staticCurtailment fl pBar pAvail,
    dynamicGeneration_add_dynamicCurtailment fl pBar demand pAvail]

/-- Exact saved generation identity: for nonnegative demand `0 ≤ demand`, the generation gained by
dynamic over static feed-in limitation equals `min demand (max 0 (pAvail - fl * pBar))`, absorbing
static curtailment up to `demand`. -/
theorem dynamicGeneration_sub_staticGeneration {fl pBar demand pAvail : ℝ} (hd : 0 ≤ demand) :
    dynamicGeneration fl pBar demand pAvail - staticGeneration fl pBar pAvail =
      min demand (max 0 (pAvail - fl * pBar)) := by
  simp only [dynamicGeneration_apply, staticGeneration_apply]
  rcases le_total pAvail (fl * pBar) with h₁ | h₁
  · have h₂ : pAvail ≤ fl * pBar + demand := by linarith
    rw [min_eq_left h₂, min_eq_left h₁, sub_self, max_eq_left (sub_nonpos.mpr h₁),
      min_eq_right hd]
  · rw [min_eq_right h₁, max_eq_right (sub_nonneg.mpr h₁)]
    rcases le_total pAvail (fl * pBar + demand) with h₂ | h₂
    · rw [min_eq_left h₂, min_eq_right (by linarith)]
    · rw [min_eq_right h₂, min_eq_left (by linarith)]; ring

/-- For nonnegative demand `0 ≤ demand`, the curtailment avoided by dynamic relative to static
feed-in limitation equals `min demand (max 0 (pAvail - fl * pBar))`. -/
theorem staticCurtailment_sub_dynamicCurtailment {fl pBar demand pAvail : ℝ} (hd : 0 ≤ demand) :
    staticCurtailment fl pBar pAvail - dynamicCurtailment fl pBar demand pAvail =
      min demand (max 0 (pAvail - fl * pBar)) := by
  rw [← dynamicGeneration_sub_staticGeneration_eq_sub_curtailment,
    dynamicGeneration_sub_staticGeneration hd]

/-- For nonnegative demand, additional PV generation from dynamic over static feed-in limitation is
at most concurrent demand `demand`. -/
theorem dynamicGeneration_sub_staticGeneration_le_demand {fl pBar demand pAvail : ℝ}
    (hd : 0 ≤ demand) :
    dynamicGeneration fl pBar demand pAvail - staticGeneration fl pBar pAvail ≤ demand := by
  rw [dynamicGeneration_sub_staticGeneration hd]
  exact min_le_left demand (max 0 (pAvail - fl * pBar))

/-- Strict generation gain theorem: whenever concurrent demand is strictly positive (`0 < demand`)
and available PV power strictly exceeds the static feed-in cap (`fl * pBar < pAvail`), dynamic
feed-in limitation strictly increases PV generation over static limitation. -/
theorem staticGeneration_lt_dynamicGeneration {fl pBar demand pAvail : ℝ}
    (hd : 0 < demand) (hcap : fl * pBar < pAvail) :
    staticGeneration fl pBar pAvail < dynamicGeneration fl pBar demand pAvail := by
  simp only [staticGeneration_apply, dynamicGeneration_apply, min_eq_right hcap.le]
  exact lt_min hcap (lt_add_of_pos_right (fl * pBar) hd)

/-- Necessary and sufficient condition for dynamic feed-in limitation to strictly exceed static
generation: `0 < demand` and `fl * pBar < pAvail`. -/
theorem staticGeneration_lt_dynamicGeneration_iff (fl pBar demand pAvail : ℝ) :
    staticGeneration fl pBar pAvail < dynamicGeneration fl pBar demand pAvail ↔
      0 < demand ∧ fl * pBar < pAvail := by
  refine ⟨fun hlt ↦ ?_, fun ⟨hd, hcap⟩ ↦ staticGeneration_lt_dynamicGeneration hd hcap⟩
  simp only [staticGeneration_apply, dynamicGeneration_apply] at hlt
  have hd : 0 < demand := by
    by_contra hnd; push Not at hnd
    linarith [min_le_min_left pAvail (show fl * pBar + demand ≤ fl * pBar by linarith)]
  have hcap : fl * pBar < pAvail := by
    by_contra hncap; push Not at hncap
    rw [min_eq_left hncap, min_eq_left (by linarith)] at hlt
    exact lt_irrefl pAvail hlt
  exact ⟨hd, hcap⟩

/-- Strict curtailment reduction theorem: whenever `0 < demand` and `fl * pBar < pAvail`, dynamic
feed-in limitation strictly reduces curtailment compared with static limitation. -/
theorem dynamicCurtailment_lt_staticCurtailment {fl pBar demand pAvail : ℝ}
    (hd : 0 < demand) (hcap : fl * pBar < pAvail) :
    dynamicCurtailment fl pBar demand pAvail < staticCurtailment fl pBar pAvail := by
  linarith [staticGeneration_lt_dynamicGeneration hd hcap,
    staticGeneration_add_staticCurtailment fl pBar pAvail,
    dynamicGeneration_add_dynamicCurtailment fl pBar demand pAvail]

/-- Necessary and sufficient condition for dynamic feed-in limitation to strictly reduce
curtailment below static curtailment: `0 < demand` and `fl * pBar < pAvail`. -/
theorem dynamicCurtailment_lt_staticCurtailment_iff (fl pBar demand pAvail : ℝ) :
    dynamicCurtailment fl pBar demand pAvail < staticCurtailment fl pBar pAvail ↔
      0 < demand ∧ fl * pBar < pAvail := by
  rw [← sub_pos, ← dynamicGeneration_sub_staticGeneration_eq_sub_curtailment, sub_pos,
    staticGeneration_lt_dynamicGeneration_iff]

/-! ### Net grid feed-in guarantee, regime split, and boundary specializations -/

/-- Net grid feed-in under dynamic feed-in limitation never exceeds the regulatory cap `fl * pBar`,
unconditionally for all real parameters. -/
theorem netGridFeedIn_dynamicGeneration_le (fl pBar demand pAvail : ℝ) :
    netGridFeedIn (dynamicGeneration fl pBar demand pAvail) demand ≤ fl * pBar := by
  simp only [netGridFeedIn_apply, dynamicGeneration_apply]
  linarith [min_le_right pAvail (fl * pBar + demand)]

/-- For nonnegative demand, net grid feed-in under static feed-in limitation also never exceeds
`fl * pBar`. -/
theorem netGridFeedIn_staticGeneration_le {fl pBar demand pAvail : ℝ} (hd : 0 ≤ demand) :
    netGridFeedIn (staticGeneration fl pBar pAvail) demand ≤ fl * pBar := by
  simp only [netGridFeedIn_apply, staticGeneration_apply]
  linarith [min_le_right pAvail (fl * pBar)]

/-- Static curtailment vanishes if and only if available PV power does not exceed `fl * pBar`. -/
theorem staticCurtailment_eq_zero_iff (fl pBar pAvail : ℝ) :
    staticCurtailment fl pBar pAvail = 0 ↔ pAvail ≤ fl * pBar := by
  simp only [staticCurtailment_apply]
  exact ⟨fun h ↦ by linarith [le_max_right 0 (pAvail - fl * pBar)],
    fun h ↦ max_eq_left (sub_nonpos.mpr h)⟩

/-- Dynamic curtailment vanishes if and only if available PV power does not exceed the dynamic cap
`fl * pBar + demand`. -/
theorem dynamicCurtailment_eq_zero_iff (fl pBar demand pAvail : ℝ) :
    dynamicCurtailment fl pBar demand pAvail = 0 ↔ pAvail ≤ fl * pBar + demand := by
  simp only [dynamicCurtailment_apply]
  exact ⟨fun h ↦ by linarith [le_max_right 0 (pAvail - demand - fl * pBar)],
    fun h ↦ max_eq_left (by linarith)⟩

/-- Dynamic curtailment is strictly positive if and only if `fl * pBar + demand < pAvail`. -/
theorem dynamicCurtailment_pos_iff (fl pBar demand pAvail : ℝ) :
    0 < dynamicCurtailment fl pBar demand pAvail ↔ fl * pBar + demand < pAvail := by
  simp only [dynamicCurtailment_apply, lt_max_iff, lt_irrefl, false_or]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Dynamic generation equals full available power `pAvail` if and only if
`pAvail ≤ fl * pBar + demand`. -/
theorem dynamicGeneration_eq_avail_iff (fl pBar demand pAvail : ℝ) :
    dynamicGeneration fl pBar demand pAvail = pAvail ↔ pAvail ≤ fl * pBar + demand := by
  simp only [dynamicGeneration_apply, min_eq_left_iff]

/-- Net grid feed-in under dynamic limitation saturates the regulatory cap `fl * pBar` if and only
if `fl * pBar + demand ≤ pAvail`. -/
theorem netGridFeedIn_dynamicGeneration_eq_cap_iff (fl pBar demand pAvail : ℝ) :
    netGridFeedIn (dynamicGeneration fl pBar demand pAvail) demand = fl * pBar ↔
      fl * pBar + demand ≤ pAvail := by
  simp only [netGridFeedIn_apply, dynamicGeneration_apply]
  exact ⟨fun h ↦ min_eq_right_iff.mp (by linarith), fun h ↦ by rw [min_eq_right h]; ring⟩

/-- Complementary slackness between dynamic curtailment and headroom below the grid feed-in cap:
either curtailment is zero or net grid injection saturates `fl * pBar`. -/
theorem dynamicCurtailment_mul_cap_sub_netGridFeedIn (fl pBar demand pAvail : ℝ) :
    dynamicCurtailment fl pBar demand pAvail *
      (fl * pBar - netGridFeedIn (dynamicGeneration fl pBar demand pAvail) demand) = 0 := by
  rcases le_total pAvail (fl * pBar + demand) with h | h
  · rw [(dynamicCurtailment_eq_zero_iff fl pBar demand pAvail).mpr h, zero_mul]
  · rw [(netGridFeedIn_dynamicGeneration_eq_cap_iff fl pBar demand pAvail).mpr h, sub_self,
      mul_zero]

/-- At zero concurrent demand (`demand = 0`), dynamic generation coincides with static
generation. -/
theorem dynamicGeneration_zero_demand (fl pBar pAvail : ℝ) :
    dynamicGeneration fl pBar 0 pAvail = staticGeneration fl pBar pAvail := by simp

/-- At zero concurrent demand (`demand = 0`), dynamic curtailment coincides with static
curtailment. -/
theorem dynamicCurtailment_zero_demand (fl pBar pAvail : ℝ) :
    dynamicCurtailment fl pBar 0 pAvail = staticCurtailment fl pBar pAvail := by simp

/-- Without feed-in limitation (`fl = 1`), dynamic generation equals full available power `pAvail`
whenever `0 ≤ demand` and `pAvail ≤ pBar`. -/
theorem dynamicGeneration_one_of_le {pBar demand pAvail : ℝ}
    (hd : 0 ≤ demand) (hp : pAvail ≤ pBar) :
    dynamicGeneration 1 pBar demand pAvail = pAvail := by
  rw [dynamicGeneration_eq_avail_iff, one_mul]; linarith

/-- Without feed-in limitation (`fl = 1`), dynamic curtailment vanishes whenever `0 ≤ demand` and
`pAvail ≤ pBar`. -/
theorem dynamicCurtailment_one_of_le {pBar demand pAvail : ℝ}
    (hd : 0 ≤ demand) (hp : pAvail ≤ pBar) :
    dynamicCurtailment 1 pBar demand pAvail = 0 := by
  rw [dynamicCurtailment_eq_zero_iff, one_mul]; linarith

/-! ### Monotonicity, positive homogeneity, concavity, convexity, and benchmark -/

/-- Dynamic generation is monotone in the feed-in ratio `fl` for `0 ≤ pBar`. -/
theorem dynamicGeneration_mono_fl {fl₁ fl₂ pBar demand pAvail : ℝ}
    (hpBar : 0 ≤ pBar) (hfl : fl₁ ≤ fl₂) :
    dynamicGeneration fl₁ pBar demand pAvail ≤ dynamicGeneration fl₂ pBar demand pAvail := by
  simp only [dynamicGeneration_apply]
  exact min_le_min_left pAvail (by linarith [mul_le_mul_of_nonneg_right hfl hpBar])

/-- Dynamic curtailment is antitone in the feed-in ratio `fl` for `0 ≤ pBar`. -/
theorem dynamicCurtailment_antitone_fl {fl₁ fl₂ pBar demand pAvail : ℝ}
    (hpBar : 0 ≤ pBar) (hfl : fl₁ ≤ fl₂) :
    dynamicCurtailment fl₂ pBar demand pAvail ≤ dynamicCurtailment fl₁ pBar demand pAvail := by
  simp only [dynamicCurtailment_apply]
  exact max_le_max_left 0 (by linarith [mul_le_mul_of_nonneg_right hfl hpBar])

/-- Dynamic generation is monotone in installed peak capacity `pBar` for `0 ≤ fl`. -/
theorem dynamicGeneration_mono_pBar {fl pBar₁ pBar₂ demand pAvail : ℝ}
    (hfl : 0 ≤ fl) (hp : pBar₁ ≤ pBar₂) :
    dynamicGeneration fl pBar₁ demand pAvail ≤ dynamicGeneration fl pBar₂ demand pAvail := by
  simp only [dynamicGeneration_apply]
  exact min_le_min_left pAvail (by linarith [mul_le_mul_of_nonneg_left hp hfl])

/-- Dynamic curtailment is antitone in installed peak capacity `pBar` for `0 ≤ fl`. -/
theorem dynamicCurtailment_antitone_pBar {fl pBar₁ pBar₂ demand pAvail : ℝ}
    (hfl : 0 ≤ fl) (hp : pBar₁ ≤ pBar₂) :
    dynamicCurtailment fl pBar₂ demand pAvail ≤ dynamicCurtailment fl pBar₁ demand pAvail := by
  simp only [dynamicCurtailment_apply]
  exact max_le_max_left 0 (by linarith [mul_le_mul_of_nonneg_left hp hfl])

/-- Dynamic generation is monotone in concurrent demand `demand`. -/
theorem dynamicGeneration_mono_demand {fl pBar d₁ d₂ pAvail : ℝ} (hd : d₁ ≤ d₂) :
    dynamicGeneration fl pBar d₁ pAvail ≤ dynamicGeneration fl pBar d₂ pAvail := by
  simp only [dynamicGeneration_apply]; exact min_le_min_left pAvail (by linarith)

/-- Dynamic curtailment is antitone in concurrent demand `demand`. -/
theorem dynamicCurtailment_antitone_demand {fl pBar d₁ d₂ pAvail : ℝ} (hd : d₁ ≤ d₂) :
    dynamicCurtailment fl pBar d₂ pAvail ≤ dynamicCurtailment fl pBar d₁ pAvail := by
  simp only [dynamicCurtailment_apply]; exact max_le_max_left 0 (by linarith)

/-- Dynamic generation is monotone in available PV power `pAvail`. -/
theorem dynamicGeneration_mono_avail {fl pBar demand p₁ p₂ : ℝ} (hp : p₁ ≤ p₂) :
    dynamicGeneration fl pBar demand p₁ ≤ dynamicGeneration fl pBar demand p₂ := by
  simp only [dynamicGeneration_apply]; exact min_le_min_right (fl * pBar + demand) hp

/-- Dynamic curtailment is monotone in available PV power `pAvail`. -/
theorem dynamicCurtailment_mono_avail {fl pBar demand p₁ p₂ : ℝ} (hp : p₁ ≤ p₂) :
    dynamicCurtailment fl pBar demand p₁ ≤ dynamicCurtailment fl pBar demand p₂ := by
  simp only [dynamicCurtailment_apply]; exact max_le_max_left 0 (by linarith)

/-- Dynamic generation is positively homogeneous of degree `1` in `(pBar, demand, pAvail)` for
`0 ≤ c`. -/
theorem dynamicGeneration_mul_left {c : ℝ} (hc : 0 ≤ c) (fl pBar demand pAvail : ℝ) :
    dynamicGeneration fl (c * pBar) (c * demand) (c * pAvail) =
      c * dynamicGeneration fl pBar demand pAvail := by
  simp only [dynamicGeneration_apply, mul_min_of_nonneg _ _ hc]; congr 1; ring

/-- Dynamic curtailment is positively homogeneous of degree `1` in `(pBar, demand, pAvail)` for
`0 ≤ c`. -/
theorem dynamicCurtailment_mul_left {c : ℝ} (hc : 0 ≤ c) (fl pBar demand pAvail : ℝ) :
    dynamicCurtailment fl (c * pBar) (c * demand) (c * pAvail) =
      c * dynamicCurtailment fl pBar demand pAvail := by
  simp only [dynamicCurtailment_apply, mul_max_of_nonneg _ _ hc, mul_zero]; congr 1; ring

/-- For fixed `fl : ℝ`, dynamic generation
`(pBar, demand, pAvail) ↦ dynamicGeneration fl pBar demand pAvail` is jointly concave on
`Set.univ`. -/
theorem concaveOn_dynamicGeneration (fl : ℝ) :
    ConcaveOn ℝ Set.univ (fun x : ℝ × ℝ × ℝ ↦ dynamicGeneration fl x.1 x.2.1 x.2.2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
  simp only [smul_eq_mul, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
    dynamicGeneration_apply, le_min_iff]
  exact ⟨by linarith [mul_le_mul_of_nonneg_left (min_le_left x.2.2 (fl * x.1 + x.2.1)) ha,
      mul_le_mul_of_nonneg_left (min_le_left y.2.2 (fl * y.1 + y.2.1)) hb],
    by linarith [mul_le_mul_of_nonneg_left (min_le_right x.2.2 (fl * x.1 + x.2.1)) ha,
      mul_le_mul_of_nonneg_left (min_le_right y.2.2 (fl * y.1 + y.2.1)) hb]⟩

/-- For fixed `fl : ℝ`, dynamic curtailment
`(pBar, demand, pAvail) ↦ dynamicCurtailment fl pBar demand pAvail` is jointly convex on
`Set.univ`. -/
theorem convexOn_dynamicCurtailment (fl : ℝ) :
    ConvexOn ℝ Set.univ (fun x : ℝ × ℝ × ℝ ↦ dynamicCurtailment fl x.1 x.2.1 x.2.2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
  simp only [smul_eq_mul, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
    dynamicCurtailment_apply, max_le_iff]
  exact ⟨add_nonneg (mul_nonneg ha (le_max_left 0 _)) (mul_nonneg hb (le_max_left 0 _)),
    by linarith [mul_le_mul_of_nonneg_left (le_max_right 0 (x.2.2 - x.2.1 - fl * x.1)) ha,
      mul_le_mul_of_nonneg_left (le_max_right 0 (y.2.2 - y.2.1 - fl * y.1)) hb]⟩

/-- Exact numerical benchmark for a `7` kWp PV system at full peak output (`pAvail = 7`) under a
`70%` feed-in limitation (`fl = 7 / 10`) and `1.4` kW concurrent self-consumption
(`demand = 7 / 5`): static limitation caps generation at `4.9` kW and curtails `2.1` kW, whereas
dynamic limitation generates `6.3` kW, curtails `0.7` kW, and injects `4.9` kW into the grid. -/
theorem section2_1_benchmark :
    staticFeedInCap (7 / 10) 7 = 49 / 10 ∧
      staticGeneration (7 / 10) 7 7 = 49 / 10 ∧
      staticCurtailment (7 / 10) 7 7 = 21 / 10 ∧
      dynamicGeneration (7 / 10) 7 (7 / 5) 7 = 63 / 10 ∧
      dynamicCurtailment (7 / 10) 7 (7 / 5) 7 = 7 / 10 ∧
      netGridFeedIn (dynamicGeneration (7 / 10) 7 (7 / 5) 7) (7 / 5) = 49 / 10 := by
  norm_num [staticFeedInCap, staticGeneration, staticCurtailment, dynamicGeneration,
    dynamicCurtailment, netGridFeedIn]

/-! ### Multi-period horizon energy, curtailment loss bounds, and expansion gain -/

/-- Pointwise dynamic curtailment upper bound: when `0 ≤ fl ≤ 1`, `0 ≤ pCap`, `0 ≤ d`, and
`0 ≤ cf ≤ 1`, dynamic curtailment at available solar output `pCap * cf` is at most
`(1 - fl) * (pCap * cf)`. -/
theorem dynamicCurtailment_le_one_sub_fl_mul {fl pCap d cf : ℝ}
    (hfl₀ : 0 ≤ fl) (hfl₁ : fl ≤ 1) (hpCap : 0 ≤ pCap)
    (hd : 0 ≤ d) (hcf₀ : 0 ≤ cf) (hcf₁ : cf ≤ 1) :
    dynamicCurtailment fl pCap d (pCap * cf) ≤ (1 - fl) * (pCap * cf) := by
  simp only [dynamicCurtailment_apply]
  exact max_le (mul_nonneg (sub_nonneg.mpr hfl₁) (mul_nonneg hpCap hcf₀))
    (by linarith [mul_nonneg (mul_nonneg hfl₀ hpCap) (sub_nonneg.mpr hcf₁)])

/-- Pointwise capacity-expansion generation dominance: when `pCap₁ ≤ pCap₂`, `pCap₁ ≤ fl * pCap₂`,
and `0 ≤ cf`, an expanded PV system of capacity `pCap₂` under dynamic feed-in limit `fl` generates
at least as much active power as an uncurtailed (`fl = 1`) system of capacity `pCap₁`. -/
theorem dynamicGeneration_expansion_le {fl pCap₁ pCap₂ d cf : ℝ}
    (hp₁₂ : pCap₁ ≤ pCap₂) (hcap : pCap₁ ≤ fl * pCap₂) (hcf : 0 ≤ cf) :
    dynamicGeneration 1 pCap₁ d (pCap₁ * cf) ≤
      dynamicGeneration fl pCap₂ d (pCap₂ * cf) := by
  simp only [dynamicGeneration_apply, one_mul]
  exact min_le_min (mul_le_mul_of_nonneg_right hp₁₂ hcf) (by linarith)

/-- Pointwise strict capacity-expansion generation gain: when `pCap₁ < pCap₂`, `0 < cf`, and
`pCap₁ * cf < fl * pCap₂ + d`, the expanded PV system under dynamic feed-in limit `fl` generates
strictly more active power than the baseline `pCap₁` system at `fl = 1`. -/
theorem dynamicGeneration_expansion_lt {fl pCap₁ pCap₂ d cf : ℝ}
    (hp₁₂ : pCap₁ < pCap₂) (hcf : 0 < cf) (hstrict : pCap₁ * cf < fl * pCap₂ + d) :
    dynamicGeneration 1 pCap₁ d (pCap₁ * cf) <
      dynamicGeneration fl pCap₂ d (pCap₂ * cf) := by
  simp only [dynamicGeneration_apply, one_mul]
  exact lt_of_le_of_lt (min_le_left (pCap₁ * cf) (pCap₁ + d))
    (lt_min (mul_lt_mul_of_pos_right hp₁₂ hcf) hstrict)

section MultiPeriod

variable {H : Type*} [Fintype H]

/-- Total uncurtailed potential solar energy `∑ h, dt h * (pCap * cf h)` over a finite horizon `H`
with step durations `dt`, installed peak capacity `pCap`, and capacity factor schedule `cf`. -/
noncomputable def horizonPotentialEnergy (dt : H → ℝ) (pCap : ℝ) (cf : H → ℝ) : ℝ :=
  ∑ h : H, dt h * (pCap * cf h)

/-- Definitional unfolding of `horizonPotentialEnergy`. -/
theorem horizonPotentialEnergy_def (dt : H → ℝ) (pCap : ℝ) (cf : H → ℝ) :
    horizonPotentialEnergy dt pCap cf = ∑ h : H, dt h * (pCap * cf h) := rfl

@[simp, grind =]
theorem horizonPotentialEnergy_apply (dt : H → ℝ) (pCap : ℝ) (cf : H → ℝ) :
    horizonPotentialEnergy dt pCap cf = ∑ h : H, dt h * (pCap * cf h) := rfl

/-- Total generated PV energy `∑ h, dt h * dynamicGeneration fl pCap (d h) (pCap * cf h)` over a
finite horizon `H` under dynamic feed-in limitation. -/
noncomputable def horizonGeneratedEnergy (dt : H → ℝ) (fl pCap : ℝ) (d cf : H → ℝ) : ℝ :=
  ∑ h : H, dt h * dynamicGeneration fl pCap (d h) (pCap * cf h)

/-- Definitional unfolding of `horizonGeneratedEnergy`. -/
theorem horizonGeneratedEnergy_def (dt : H → ℝ) (fl pCap : ℝ) (d cf : H → ℝ) :
    horizonGeneratedEnergy dt fl pCap d cf =
      ∑ h : H, dt h * dynamicGeneration fl pCap (d h) (pCap * cf h) := rfl

@[simp, grind =]
theorem horizonGeneratedEnergy_apply (dt : H → ℝ) (fl pCap : ℝ) (d cf : H → ℝ) :
    horizonGeneratedEnergy dt fl pCap d cf =
      ∑ h : H, dt h * dynamicGeneration fl pCap (d h) (pCap * cf h) := rfl

/-- Total curtailed PV energy `∑ h, dt h * dynamicCurtailment fl pCap (d h) (pCap * cf h)` over a
finite horizon `H` under dynamic feed-in limitation. -/
noncomputable def horizonCurtailedEnergy (dt : H → ℝ) (fl pCap : ℝ) (d cf : H → ℝ) : ℝ :=
  ∑ h : H, dt h * dynamicCurtailment fl pCap (d h) (pCap * cf h)

/-- Definitional unfolding of `horizonCurtailedEnergy`. -/
theorem horizonCurtailedEnergy_def (dt : H → ℝ) (fl pCap : ℝ) (d cf : H → ℝ) :
    horizonCurtailedEnergy dt fl pCap d cf =
      ∑ h : H, dt h * dynamicCurtailment fl pCap (d h) (pCap * cf h) := rfl

@[simp, grind =]
theorem horizonCurtailedEnergy_apply (dt : H → ℝ) (fl pCap : ℝ) (d cf : H → ℝ) :
    horizonCurtailedEnergy dt fl pCap d cf =
      ∑ h : H, dt h * dynamicCurtailment fl pCap (d h) (pCap * cf h) := rfl

/-- Total generated PV energy `∑ h, dt h * staticGeneration fl pCap (pCap * cf h)` over a finite
horizon `H` under static feed-in limitation. -/
noncomputable def horizonStaticGeneratedEnergy (dt : H → ℝ) (fl pCap : ℝ) (cf : H → ℝ) : ℝ :=
  ∑ h : H, dt h * staticGeneration fl pCap (pCap * cf h)

/-- Definitional unfolding of `horizonStaticGeneratedEnergy`. -/
theorem horizonStaticGeneratedEnergy_def (dt : H → ℝ) (fl pCap : ℝ) (cf : H → ℝ) :
    horizonStaticGeneratedEnergy dt fl pCap cf =
      ∑ h : H, dt h * staticGeneration fl pCap (pCap * cf h) := rfl

@[simp, grind =]
theorem horizonStaticGeneratedEnergy_apply (dt : H → ℝ) (fl pCap : ℝ) (cf : H → ℝ) :
    horizonStaticGeneratedEnergy dt fl pCap cf =
      ∑ h : H, dt h * staticGeneration fl pCap (pCap * cf h) := rfl

/-- Total curtailed PV energy `∑ h, dt h * staticCurtailment fl pCap (pCap * cf h)` over a finite
horizon `H` under static feed-in limitation. -/
noncomputable def horizonStaticCurtailedEnergy (dt : H → ℝ) (fl pCap : ℝ) (cf : H → ℝ) : ℝ :=
  ∑ h : H, dt h * staticCurtailment fl pCap (pCap * cf h)

/-- Definitional unfolding of `horizonStaticCurtailedEnergy`. -/
theorem horizonStaticCurtailedEnergy_def (dt : H → ℝ) (fl pCap : ℝ) (cf : H → ℝ) :
    horizonStaticCurtailedEnergy dt fl pCap cf =
      ∑ h : H, dt h * staticCurtailment fl pCap (pCap * cf h) := rfl

@[simp, grind =]
theorem horizonStaticCurtailedEnergy_apply (dt : H → ℝ) (fl pCap : ℝ) (cf : H → ℝ) :
    horizonStaticCurtailedEnergy dt fl pCap cf =
      ∑ h : H, dt h * staticCurtailment fl pCap (pCap * cf h) := rfl

/-- Ratio `horizonCurtailedEnergy / horizonPotentialEnergy` of curtailed PV energy to total
potential PV energy over the horizon `H`. -/
noncomputable def curtailmentLossRatio (dt : H → ℝ) (fl pCap : ℝ) (d cf : H → ℝ) : ℝ :=
  horizonCurtailedEnergy dt fl pCap d cf / horizonPotentialEnergy dt pCap cf

/-- Definitional unfolding of `curtailmentLossRatio`. -/
theorem curtailmentLossRatio_def (dt : H → ℝ) (fl pCap : ℝ) (d cf : H → ℝ) :
    curtailmentLossRatio dt fl pCap d cf =
      horizonCurtailedEnergy dt fl pCap d cf / horizonPotentialEnergy dt pCap cf := rfl

@[simp, grind =]
theorem curtailmentLossRatio_apply (dt : H → ℝ) (fl pCap : ℝ) (d cf : H → ℝ) :
    curtailmentLossRatio dt fl pCap d cf =
      horizonCurtailedEnergy dt fl pCap d cf / horizonPotentialEnergy dt pCap cf := rfl

/-- Multi-period energy conservation under dynamic feed-in limitation: generated energy plus
curtailed energy equals potential solar energy unconditionally. -/
theorem horizonGeneratedEnergy_add_horizonCurtailedEnergy
    (dt : H → ℝ) (fl pCap : ℝ) (d cf : H → ℝ) :
    horizonGeneratedEnergy dt fl pCap d cf + horizonCurtailedEnergy dt fl pCap d cf =
      horizonPotentialEnergy dt pCap cf := by
  rw [horizonGeneratedEnergy_def, horizonCurtailedEnergy_def, horizonPotentialEnergy_def,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun h _ ↦ by rw [← mul_add, dynamicGeneration_add_dynamicCurtailment]

/-- Multi-period energy conservation under static feed-in limitation: static generated energy plus
static curtailed energy equals potential solar energy unconditionally. -/
theorem horizonStaticGeneratedEnergy_add_horizonStaticCurtailedEnergy
    (dt : H → ℝ) (fl pCap : ℝ) (cf : H → ℝ) :
    horizonStaticGeneratedEnergy dt fl pCap cf + horizonStaticCurtailedEnergy dt fl pCap cf =
      horizonPotentialEnergy dt pCap cf := by
  rw [horizonStaticGeneratedEnergy_def, horizonStaticCurtailedEnergy_def,
    horizonPotentialEnergy_def, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun h _ ↦ by rw [← mul_add, staticGeneration_add_staticCurtailment]

/-- Horizon potential solar energy is nonnegative under nonnegative durations, capacity, and
capacity factors. -/
theorem horizonPotentialEnergy_nonneg {dt : H → ℝ} {pCap : ℝ} {cf : H → ℝ}
    (hdt : ∀ h, 0 ≤ dt h) (hpCap : 0 ≤ pCap) (hcf : ∀ h, 0 ≤ cf h) :
    0 ≤ horizonPotentialEnergy dt pCap cf :=
  Finset.sum_nonneg fun h _ ↦ mul_nonneg (hdt h) (mul_nonneg hpCap (hcf h))

/-- Horizon potential solar energy is strictly positive when `0 < pCap`, step durations and
capacity factors are nonnegative, and at least one period has `0 < dt h` and `0 < cf h`. -/
theorem horizonPotentialEnergy_pos_of_exists {dt : H → ℝ} {pCap : ℝ} {cf : H → ℝ}
    (hdt : ∀ h, 0 ≤ dt h) (hpCap : 0 < pCap) (hcf : ∀ h, 0 ≤ cf h)
    (hex : ∃ h, 0 < dt h ∧ 0 < cf h) :
    0 < horizonPotentialEnergy dt pCap cf := by
  rcases hex with ⟨h₀, hdt₀, hcf₀⟩
  exact Finset.sum_pos'
    (fun h _ ↦ mul_nonneg (hdt h) (mul_nonneg hpCap.le (hcf h)))
    ⟨h₀, Finset.mem_univ h₀, mul_pos hdt₀ (mul_pos hpCap hcf₀)⟩

/-- Horizon generated energy is nonnegative under nonnegative durations, feed-in ratio, capacity,
demand, and capacity factors. -/
theorem horizonGeneratedEnergy_nonneg {dt : H → ℝ} {fl pCap : ℝ} {d cf : H → ℝ}
    (hdt : ∀ h, 0 ≤ dt h) (hfl : 0 ≤ fl) (hpCap : 0 ≤ pCap)
    (hd : ∀ h, 0 ≤ d h) (hcf : ∀ h, 0 ≤ cf h) :
    0 ≤ horizonGeneratedEnergy dt fl pCap d cf :=
  Finset.sum_nonneg fun h _ ↦
    mul_nonneg (hdt h) (dynamicGeneration_nonneg hfl hpCap (hd h) (mul_nonneg hpCap (hcf h)))

/-- Horizon curtailed energy is nonnegative whenever step durations are nonnegative. -/
theorem horizonCurtailedEnergy_nonneg {dt : H → ℝ} (fl pCap : ℝ) (d cf : H → ℝ)
    (hdt : ∀ h, 0 ≤ dt h) :
    0 ≤ horizonCurtailedEnergy dt fl pCap d cf :=
  Finset.sum_nonneg fun h _ ↦ mul_nonneg (hdt h) (dynamicCurtailment_nonneg _ _ _ _)

/-- Horizon generated energy never exceeds horizon potential energy under nonnegative step
durations. -/
theorem horizonGeneratedEnergy_le_horizonPotentialEnergy {dt : H → ℝ}
    (fl pCap : ℝ) (d cf : H → ℝ) (hdt : ∀ h, 0 ≤ dt h) :
    horizonGeneratedEnergy dt fl pCap d cf ≤ horizonPotentialEnergy dt pCap cf := by
  linarith [horizonGeneratedEnergy_add_horizonCurtailedEnergy dt fl pCap d cf,
    horizonCurtailedEnergy_nonneg fl pCap d cf hdt]

/-- Without feed-in limitation (`fl = 1`), horizon generated energy equals full potential solar
energy whenever `0 ≤ pCap`, `0 ≤ d h`, and `cf h ≤ 1` for all `h`. -/
theorem horizonGeneratedEnergy_one_of_le {dt : H → ℝ} {pCap : ℝ} {d cf : H → ℝ}
    (hpCap : 0 ≤ pCap) (hd : ∀ h, 0 ≤ d h) (hcf : ∀ h, cf h ≤ 1) :
    horizonGeneratedEnergy dt 1 pCap d cf = horizonPotentialEnergy dt pCap cf := by
  rw [horizonGeneratedEnergy_def, horizonPotentialEnergy_def]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  have hp : pCap * cf h ≤ pCap := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (hcf h) hpCap
  rw [dynamicGeneration_one_of_le (hd h) hp]

/-- Without feed-in limitation (`fl = 1`), horizon curtailed energy is zero whenever `0 ≤ pCap`,
`0 ≤ d h`, and `cf h ≤ 1` for all `h`. -/
theorem horizonCurtailedEnergy_one_of_le {dt : H → ℝ} {pCap : ℝ} {d cf : H → ℝ}
    (hpCap : 0 ≤ pCap) (hd : ∀ h, 0 ≤ d h) (hcf : ∀ h, cf h ≤ 1) :
    horizonCurtailedEnergy dt 1 pCap d cf = 0 := by
  linarith [horizonGeneratedEnergy_add_horizonCurtailedEnergy dt 1 pCap d cf,
    horizonGeneratedEnergy_one_of_le (dt := dt) hpCap hd hcf]

/-- Over any horizon with nonnegative step durations and demands, dynamic feed-in limitation
generates at least as much total PV energy as static feed-in limitation. -/
theorem horizonStaticGeneratedEnergy_le_horizonGeneratedEnergy
    {dt : H → ℝ} {fl pCap : ℝ} {d cf : H → ℝ}
    (hdt : ∀ h, 0 ≤ dt h) (hd : ∀ h, 0 ≤ d h) :
    horizonStaticGeneratedEnergy dt fl pCap cf ≤
      horizonGeneratedEnergy dt fl pCap d cf := by
  rw [horizonStaticGeneratedEnergy_def, horizonGeneratedEnergy_def]
  exact Finset.sum_le_sum fun h _ ↦
    mul_le_mul_of_nonneg_left (staticGeneration_le_dynamicGeneration (hd h)) (hdt h)

/-- Over any horizon with nonnegative step durations and demands, dynamic feed-in limitation
curtails at most as much total PV energy as static feed-in limitation. -/
theorem horizonCurtailedEnergy_le_horizonStaticCurtailedEnergy
    {dt : H → ℝ} {fl pCap : ℝ} {d cf : H → ℝ}
    (hdt : ∀ h, 0 ≤ dt h) (hd : ∀ h, 0 ≤ d h) :
    horizonCurtailedEnergy dt fl pCap d cf ≤
      horizonStaticCurtailedEnergy dt fl pCap cf := by
  linarith [horizonGeneratedEnergy_add_horizonCurtailedEnergy dt fl pCap d cf,
    horizonStaticGeneratedEnergy_add_horizonStaticCurtailedEnergy dt fl pCap cf,
    horizonStaticGeneratedEnergy_le_horizonGeneratedEnergy (fl := fl) (pCap := pCap)
      (cf := cf) hdt hd]

/-- Strict multi-period generation gain over static limitation: if step durations and demands are
nonnegative and at least one period `h` has `0 < dt h`, `0 < d h`, and `fl * pCap < pCap * cf h`,
then dynamic feed-in limitation yields strictly greater total generated energy than static
limitation. -/
theorem horizonStaticGeneratedEnergy_lt_horizonGeneratedEnergy
    {dt : H → ℝ} {fl pCap : ℝ} {d cf : H → ℝ}
    (hdt : ∀ h, 0 ≤ dt h) (hd : ∀ h, 0 ≤ d h)
    (hex : ∃ h, 0 < dt h ∧ 0 < d h ∧ fl * pCap < pCap * cf h) :
    horizonStaticGeneratedEnergy dt fl pCap cf <
      horizonGeneratedEnergy dt fl pCap d cf := by
  rcases hex with ⟨h₀, hdt₀, hd₀, hcap₀⟩
  rw [horizonStaticGeneratedEnergy_def, horizonGeneratedEnergy_def]
  exact Finset.sum_lt_sum
    (fun h _ ↦ mul_le_mul_of_nonneg_left (staticGeneration_le_dynamicGeneration (hd h)) (hdt h))
    ⟨h₀, Finset.mem_univ h₀,
      mul_lt_mul_of_pos_left (staticGeneration_lt_dynamicGeneration hd₀ hcap₀) hdt₀⟩

/-- Strict multi-period curtailment reduction over static limitation when at least one positive-
duration period has strictly positive demand and available output above `fl * pCap`. -/
theorem horizonCurtailedEnergy_lt_horizonStaticCurtailedEnergy
    {dt : H → ℝ} {fl pCap : ℝ} {d cf : H → ℝ}
    (hdt : ∀ h, 0 ≤ dt h) (hd : ∀ h, 0 ≤ d h)
    (hex : ∃ h, 0 < dt h ∧ 0 < d h ∧ fl * pCap < pCap * cf h) :
    horizonCurtailedEnergy dt fl pCap d cf <
      horizonStaticCurtailedEnergy dt fl pCap cf := by
  linarith [horizonGeneratedEnergy_add_horizonCurtailedEnergy dt fl pCap d cf,
    horizonStaticGeneratedEnergy_add_horizonStaticCurtailedEnergy dt fl pCap cf,
    horizonStaticGeneratedEnergy_lt_horizonGeneratedEnergy hdt hd hex]

/-- Horizon generated energy is monotone in the feed-in ratio `fl` for nonnegative step durations
and nonnegative peak capacity. -/
theorem horizonGeneratedEnergy_mono_fl {dt : H → ℝ} {fl₁ fl₂ pCap : ℝ} {d cf : H → ℝ}
    (hdt : ∀ h, 0 ≤ dt h) (hpCap : 0 ≤ pCap) (hfl : fl₁ ≤ fl₂) :
    horizonGeneratedEnergy dt fl₁ pCap d cf ≤ horizonGeneratedEnergy dt fl₂ pCap d cf := by
  rw [horizonGeneratedEnergy_def, horizonGeneratedEnergy_def]
  exact Finset.sum_le_sum fun h _ ↦
    mul_le_mul_of_nonneg_left (dynamicGeneration_mono_fl hpCap hfl) (hdt h)

/-- Horizon curtailed energy is antitone in the feed-in ratio `fl` for nonnegative step durations
and nonnegative peak capacity. -/
theorem horizonCurtailedEnergy_antitone_fl {dt : H → ℝ} {fl₁ fl₂ pCap : ℝ} {d cf : H → ℝ}
    (hdt : ∀ h, 0 ≤ dt h) (hpCap : 0 ≤ pCap) (hfl : fl₁ ≤ fl₂) :
    horizonCurtailedEnergy dt fl₂ pCap d cf ≤ horizonCurtailedEnergy dt fl₁ pCap d cf := by
  rw [horizonCurtailedEnergy_def, horizonCurtailedEnergy_def]
  exact Finset.sum_le_sum fun h _ ↦
    mul_le_mul_of_nonneg_left (dynamicCurtailment_antitone_fl hpCap hfl) (hdt h)

/-- Horizon curtailment upper bound: when `0 ≤ dt h`, `0 ≤ fl ≤ 1`, `0 ≤ pCap`, `0 ≤ d h`, and
`0 ≤ cf h ≤ 1` for all `h`, total curtailed PV energy is at most `(1 - fl)` times total potential
solar energy. -/
theorem horizonCurtailedEnergy_le_one_sub_fl_mul {dt : H → ℝ} {fl pCap : ℝ} {d cf : H → ℝ}
    (hdt : ∀ h, 0 ≤ dt h) (hfl₀ : 0 ≤ fl) (hfl₁ : fl ≤ 1) (hpCap : 0 ≤ pCap)
    (hd : ∀ h, 0 ≤ d h) (hcf₀ : ∀ h, 0 ≤ cf h) (hcf₁ : ∀ h, cf h ≤ 1) :
    horizonCurtailedEnergy dt fl pCap d cf ≤ (1 - fl) * horizonPotentialEnergy dt pCap cf := by
  rw [horizonCurtailedEnergy_def, horizonPotentialEnergy_def, Finset.mul_sum]
  refine Finset.sum_le_sum fun h _ ↦ ?_
  have hcurt :=
    dynamicCurtailment_le_one_sub_fl_mul hfl₀ hfl₁ hpCap (hd h) (hcf₀ h) (hcf₁ h)
  calc
    dt h * dynamicCurtailment fl pCap (d h) (pCap * cf h)
        ≤ dt h * ((1 - fl) * (pCap * cf h)) := mul_le_mul_of_nonneg_left hcurt (hdt h)
    _ = (1 - fl) * (dt h * (pCap * cf h)) := by ring

/-- Horizon generated energy lower bound: under `0 ≤ dt h`, `0 ≤ fl ≤ 1`, `0 ≤ pCap`, `0 ≤ d h`,
and `0 ≤ cf h ≤ 1`, generated PV energy is at least `fl` times potential solar energy. -/
theorem fl_mul_le_horizonGeneratedEnergy {dt : H → ℝ} {fl pCap : ℝ} {d cf : H → ℝ}
    (hdt : ∀ h, 0 ≤ dt h) (hfl₀ : 0 ≤ fl) (hfl₁ : fl ≤ 1) (hpCap : 0 ≤ pCap)
    (hd : ∀ h, 0 ≤ d h) (hcf₀ : ∀ h, 0 ≤ cf h) (hcf₁ : ∀ h, cf h ≤ 1) :
    fl * horizonPotentialEnergy dt pCap cf ≤ horizonGeneratedEnergy dt fl pCap d cf := by
  linarith [horizonGeneratedEnergy_add_horizonCurtailedEnergy dt fl pCap d cf,
    horizonCurtailedEnergy_le_one_sub_fl_mul hdt hfl₀ hfl₁ hpCap hd hcf₀ hcf₁]

/-- Relative curtailment loss bound: when `0 < horizonPotentialEnergy dt pCap cf` and `0 ≤ dt h`,
`0 ≤ fl ≤ 1`, `0 ≤ pCap`, `0 ≤ d h`, `0 ≤ cf h ≤ 1`, the curtailment loss ratio lies in
`[0, 1 - fl]`. -/
theorem curtailmentLossRatio_le_one_sub_fl {dt : H → ℝ} {fl pCap : ℝ} {d cf : H → ℝ}
    (hdt : ∀ h, 0 ≤ dt h) (hfl₀ : 0 ≤ fl) (hfl₁ : fl ≤ 1) (hpCap : 0 ≤ pCap)
    (hd : ∀ h, 0 ≤ d h) (hcf₀ : ∀ h, 0 ≤ cf h) (hcf₁ : ∀ h, cf h ≤ 1)
    (hpot : 0 < horizonPotentialEnergy dt pCap cf) :
    0 ≤ curtailmentLossRatio dt fl pCap d cf ∧
      curtailmentLossRatio dt fl pCap d cf ≤ 1 - fl := by
  rw [curtailmentLossRatio_def]
  exact ⟨div_nonneg (horizonCurtailedEnergy_nonneg fl pCap d cf hdt) hpot.le,
    (div_le_iff₀ hpot).mpr
      (horizonCurtailedEnergy_le_one_sub_fl_mul hdt hfl₀ hfl₁ hpCap hd hcf₀ hcf₁)⟩

/-- Multi-period capacity-expansion energy dominance: when `0 ≤ dt h`, `pCap₁ ≤ pCap₂`,
`pCap₁ ≤ fl * pCap₂`, and `0 ≤ cf h`, an expanded PV fleet `pCap₂` under dynamic feed-in limit
`fl` generates at least as much horizon energy as a baseline `pCap₁` fleet at `fl = 1`. -/
theorem horizonGeneratedEnergy_expansion_le {dt : H → ℝ} {fl pCap₁ pCap₂ : ℝ} {d cf : H → ℝ}
    (hdt : ∀ h, 0 ≤ dt h) (hp₁₂ : pCap₁ ≤ pCap₂) (hcap : pCap₁ ≤ fl * pCap₂)
    (hcf : ∀ h, 0 ≤ cf h) :
    horizonGeneratedEnergy dt 1 pCap₁ d cf ≤
      horizonGeneratedEnergy dt fl pCap₂ d cf := by
  rw [horizonGeneratedEnergy_def, horizonGeneratedEnergy_def]
  exact Finset.sum_le_sum fun h _ ↦
    mul_le_mul_of_nonneg_left (dynamicGeneration_expansion_le hp₁₂ hcap (hcf h)) (hdt h)

/-- Multi-period strict capacity-expansion energy gain theorem: when `0 ≤ dt h`, `pCap₁ < pCap₂`,
`pCap₁ ≤ fl * pCap₂`, `0 ≤ cf h`, and there exists a period `h₀` with `0 < dt h₀`, `0 < cf h₀`,
and `pCap₁ * cf h₀ < fl * pCap₂ + d h₀`, the expanded PV fleet `pCap₂` under dynamic feed-in limit
`fl` generates strictly more horizon energy than the baseline `pCap₁` fleet at `fl = 1`. -/
theorem horizonGeneratedEnergy_expansion_lt {dt : H → ℝ} {fl pCap₁ pCap₂ : ℝ} {d cf : H → ℝ}
    (hdt : ∀ h, 0 ≤ dt h) (hp₁₂ : pCap₁ < pCap₂) (hcap : pCap₁ ≤ fl * pCap₂)
    (hcf : ∀ h, 0 ≤ cf h)
    (hex : ∃ h₀, 0 < dt h₀ ∧ 0 < cf h₀ ∧ pCap₁ * cf h₀ < fl * pCap₂ + d h₀) :
    horizonGeneratedEnergy dt 1 pCap₁ d cf <
      horizonGeneratedEnergy dt fl pCap₂ d cf := by
  rcases hex with ⟨h₀, hdt₀, hcf₀, hstrict₀⟩
  rw [horizonGeneratedEnergy_def, horizonGeneratedEnergy_def]
  exact Finset.sum_lt_sum
    (fun h _ ↦
      mul_le_mul_of_nonneg_left (dynamicGeneration_expansion_le hp₁₂.le hcap (hcf h)) (hdt h))
    ⟨h₀, Finset.mem_univ h₀,
      mul_lt_mul_of_pos_left (dynamicGeneration_expansion_lt hp₁₂ hcf₀ hstrict₀) hdt₀⟩

end MultiPeriod

/-! ### Four-regime annual low-voltage expansion witness (`8760` hours) -/

/-- Step durations (in hours) of the four weighted annual regimes — night (`4380` h), off-peak
solar (`3300` h), sunny shoulder (`830` h), and peak noon (`250` h) — summing to `8760` hours. -/
noncomputable def lvBenchmarkDuration : Fin 4 → ℝ
  | ⟨0, _⟩ => 4380
  | ⟨1, _⟩ => 3300
  | ⟨2, _⟩ => 830
  | ⟨3, _⟩ => 250

/-- Per-unit PV capacity factor schedule across the four weighted annual regimes (`0`, `1/10`,
`3/4`, and `9/10`). -/
noncomputable def lvBenchmarkCapFactor : Fin 4 → ℝ
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 1 / 10
  | ⟨2, _⟩ => 3 / 4
  | ⟨3, _⟩ => 9 / 10

/-- Concurrent local active-power demand schedule (in kW) across the four weighted annual regimes
(`1/2`, `3/5`, `1`, and `7/5`). -/
noncomputable def lvBenchmarkDemand : Fin 4 → ℝ
  | ⟨0, _⟩ => 1 / 2
  | ⟨1, _⟩ => 3 / 5
  | ⟨2, _⟩ => 1
  | ⟨3, _⟩ => 7 / 5

/-- The four regime durations in `lvBenchmarkDuration` sum to a full `8760`-hour year. -/
theorem sum_lvBenchmarkDuration : ∑ h : Fin 4, lvBenchmarkDuration h = 8760 := by
  rw [Fin.sum_univ_four]; norm_num [lvBenchmarkDuration]

/-- Concrete `Fin 4` annual (`8760`-hour) low-voltage expansion witness comparing an uncurtailed
baseline PV installation (`pCap₁ = 94 / 10` kWp at `fl = 1`) against an expanded PV installation
(`pCap₂ = 124 / 10` kWp under dynamic feed-in limitation `fl = 7 / 10`):
1. The four regime durations are strictly positive and sum to `8760` hours, with `0 ≤ cf h ≤ 1`
   and `0 < d h` in every regime.
2. Installed peak capacity increases by more than `31%` (`(pCap₂ - pCap₁) / pCap₁ > 31 / 100`).
3. Annual generated PV energy increases by more than `25%`
   (`(E_gen₂ - E_gen₁) / E_gen₁ > 25 / 100`).
4. Annual dynamic curtailment loss ratio is strictly positive yet strictly below `2%` of maximum
   potential annual generation (`0 < curtailmentLossRatio ∧ curtailmentLossRatio < 2 / 100`), and
   dynamic generation strictly exceeds static `70%` generation. -/
theorem lv_annual_regime_witness :
    let pCap₁ : ℝ := 94 / 10
    let pCap₂ : ℝ := 124 / 10
    let fl : ℝ := 7 / 10
    let eGen₁ :=
      horizonGeneratedEnergy lvBenchmarkDuration 1 pCap₁ lvBenchmarkDemand lvBenchmarkCapFactor
    let eGen₂ :=
      horizonGeneratedEnergy lvBenchmarkDuration fl pCap₂ lvBenchmarkDemand lvBenchmarkCapFactor
    let lossRatio :=
      curtailmentLossRatio lvBenchmarkDuration fl pCap₂ lvBenchmarkDemand lvBenchmarkCapFactor
    ∑ h : Fin 4, lvBenchmarkDuration h = 8760 ∧
      (∀ h : Fin 4, 0 < lvBenchmarkDuration h ∧ 0 ≤ lvBenchmarkCapFactor h ∧
        lvBenchmarkCapFactor h ≤ 1 ∧ 0 < lvBenchmarkDemand h) ∧
      (pCap₂ - pCap₁) / pCap₁ > 31 / 100 ∧
      (eGen₂ - eGen₁) / eGen₁ > 25 / 100 ∧
      (0 < lossRatio ∧ lossRatio < 2 / 100) ∧
      horizonStaticGeneratedEnergy lvBenchmarkDuration fl pCap₂ lvBenchmarkCapFactor < eGen₂ := by
  refine ⟨sum_lvBenchmarkDuration, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    fin_cases h <;> norm_num [lvBenchmarkDuration, lvBenchmarkCapFactor, lvBenchmarkDemand]
  · norm_num
  · norm_num [horizonGeneratedEnergy, Fin.sum_univ_four, dynamicGeneration,
      lvBenchmarkDuration, lvBenchmarkCapFactor, lvBenchmarkDemand]
  · norm_num [curtailmentLossRatio, horizonCurtailedEnergy, horizonPotentialEnergy,
      Fin.sum_univ_four, dynamicCurtailment, lvBenchmarkDuration, lvBenchmarkCapFactor,
      lvBenchmarkDemand]
  · norm_num [horizonStaticGeneratedEnergy, horizonGeneratedEnergy, Fin.sum_univ_four,
      staticGeneration, dynamicGeneration, lvBenchmarkDuration, lvBenchmarkCapFactor,
      lvBenchmarkDemand]

end Papers.arxiv_2503_20619
