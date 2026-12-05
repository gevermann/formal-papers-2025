module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elishan C. Braun, Gabriella Bretti, Melania
   Di Fazio, Laura Medeghini, Mario Pezzella, "Data-Informed Mathematical Characterization of
   Absorption Properties in Artificial and Natural Porous Materials", arXiv:2506.07656,
   https://arxiv.org/abs/2506.07656, DOI: https://doi.org/10.1016/j.amc.2026.130132. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Compactness.Compact

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Convex.Function
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Capillary Water Absorption Data, Porosity Ranges, and Cubic Hermite Potential

Formalization under standard Lean axioms of Section 2 and the constitutive absorption law of
Section 3 of Elishan C. Braun, Gabriella Bretti, Melania Di Fazio, Laura Medeghini, and Mario
Pezzella, *Data-Informed Mathematical Characterization of Absorption Properties in Artificial and
Natural Porous Materials* (`arXiv:2506.07656v1`).

## Main declarations

- **Experimental absorption data and material porosity ranges**:
  `Papers.arxiv_2506_07656.absorbedWaterData`,
  `Papers.arxiv_2506_07656.absorbedWaterData_pos`,
  `Papers.arxiv_2506_07656.monotone_absorbedWaterData_mi`,
  `Papers.arxiv_2506_07656.absorbedWaterData_avg_eq`,
  `Papers.arxiv_2506_07656.carraraMarblePorosityRange`,
  `Papers.arxiv_2506_07656.tivoliTravertinePorosityRange`,
  `Papers.arxiv_2506_07656.wackestonePorosityRange`,
  `Papers.arxiv_2506_07656.aerialMortarPorosityRange`,
  `Papers.arxiv_2506_07656.hydraulicMortarPorosityRange`,
  `Papers.arxiv_2506_07656.measured_hydraulicMortar_porosities_mem`.
- **Fluid saturation, Darcy volumetric flux, and cubic Hermite absorption law**:
  `Papers.arxiv_2506_07656.fluidSaturation`,
  `Papers.arxiv_2506_07656.darcyVolumetricFlux`,
  `Papers.arxiv_2506_07656.darcyVolumetricFlux_eq_deriv_absorption_of_grav_zero`,
  `Papers.arxiv_2506_07656.richards_of_mass_conservation`,
  `Papers.arxiv_2506_07656.absorptionDeriv`,
  `Papers.arxiv_2506_07656.absorptionDeriv_midpoint`,
  `Papers.arxiv_2506_07656.sSup_image_abs_absorptionDeriv_Icc`,
  `Papers.arxiv_2506_07656.support_absorptionDeriv`,
  `Papers.arxiv_2506_07656.tsupport_absorptionDeriv`,
  `Papers.arxiv_2506_07656.strictConcaveOn_absorptionDeriv`,
  `Papers.arxiv_2506_07656.cubicAbsorption`,
  `Papers.arxiv_2506_07656.cubicAbsorption_midpoint_sub_add`,
  `Papers.arxiv_2506_07656.reference_parameter_curves_values`.

## Source correspondence

- `BBDMP.tex` (`arXiv:2506.07656v1`), Section 2 (lines 111--196): Table 1 and capillary
  imbibition data formula (Equation (1)).
- `BBDMP.tex` (`arXiv:2506.07656v1`), Section 3 (lines 200--239): Darcy volumetric flux
  (Equation (2)), capillary absorption potential (Equation (3)), parabolic diffusivity
  (Equation (4)), cubic Hermite absorption function (Equation (5)), and reference parameter
  curves (Figure 3).
-/

public section

namespace Papers.arxiv_2506_07656

/-! ### Section 2: Experimental Absorption Data and Material Porosity Ranges -/

/-- Mass of water absorbed per unit immersed cross-sectional area `(mi - md) / area`. -/
noncomputable def absorbedWaterData (md mi area : ℝ) : ℝ := (mi - md) / area

theorem absorbedWaterData_def (md mi area : ℝ) :
    absorbedWaterData md mi area = (mi - md) / area := by unfold absorbedWaterData; rfl

@[simp, grind =]
theorem absorbedWaterData_self (m area : ℝ) : absorbedWaterData m m area = 0 := by
  simp [absorbedWaterData]

/-- Absorbed water per unit area is nonnegative when `md ≤ mi` and `0 < area`. -/
theorem absorbedWaterData_nonneg {md mi area : ℝ} (hm : md ≤ mi) (ha : 0 < area) :
    0 ≤ absorbedWaterData md mi area := div_nonneg (sub_nonneg.mpr hm) ha.le

/-- Absorbed water per unit area is strictly positive when `md < mi` and `0 < area`. -/
theorem absorbedWaterData_pos {md mi area : ℝ} (hm : md < mi) (ha : 0 < area) :
    0 < absorbedWaterData md mi area := div_pos (sub_pos.mpr hm) ha

/-- For fixed dry mass and positive immersed area, `absorbedWaterData` is monotone in `mi`. -/
theorem monotone_absorbedWaterData_mi {md area : ℝ} (ha : 0 < area) :
    Monotone (fun mi ↦ absorbedWaterData md mi area) :=
  fun _ _ hm ↦ div_le_div_of_nonneg_right (sub_le_sub_right hm md) ha.le

/-- For fixed dry mass and positive immersed area, `absorbedWaterData` is strictly increasing
in `mi`. -/
theorem strictMono_absorbedWaterData_mi {md area : ℝ} (ha : 0 < area) :
    StrictMono (fun mi ↦ absorbedWaterData md mi area) :=
  fun _ _ hm ↦ div_lt_div_of_pos_right (sub_lt_sub_right hm md) ha

/-- Across a nonempty finite family of specimens sharing uniform immersed face area `area`,
the arithmetic mean of `absorbedWaterData` equals `absorbedWaterData` of the mean masses. -/
theorem absorbedWaterData_avg_eq {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    (md mi : ι → ℝ) (area : ℝ) :
    (∑ k ∈ s, absorbedWaterData (md k) (mi k) area) / (s.card : ℝ) =
      absorbedWaterData ((∑ k ∈ s, md k) / (s.card : ℝ))
        ((∑ k ∈ s, mi k) / (s.card : ℝ)) area := by
  have hcard : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.card_ne_zero
  simp only [absorbedWaterData, ← Finset.sum_div, Finset.sum_sub_distrib]
  rw [div_eq_iff hcard, ← sub_div, div_right_comm, div_mul_cancel₀ _ hcard]

/-- Literature porosity interval `[5/1000, 4/100]` (`0.50%` to `4.00%`) for Carrara marble. -/
noncomputable def carraraMarblePorosityRange : Set ℝ := Set.Icc (5 / 1000) (4 / 100)

/-- Literature porosity interval `[27/10000, 1667/10000]` (`0.27%` to `16.67%`) for Tivoli
travertine. -/
noncomputable def tivoliTravertinePorosityRange : Set ℝ := Set.Icc (27 / 10000) (1667 / 10000)

/-- Porosity interval `[5/10000, 25/10000]` (`0.05%` to `0.25%`) for wackestone specimens. -/
noncomputable def wackestonePorosityRange : Set ℝ := Set.Icc (5 / 10000) (25 / 10000)

/-- Literature porosity interval `[13/100, 45/100]` (`13.00%` to `45.00%`) for aerial mortars. -/
noncomputable def aerialMortarPorosityRange : Set ℝ := Set.Icc (13 / 100) (45 / 100)

/-- Producer porosity interval `[335/1000, 443/1000]` (`33.50%` to `44.30%`) for hydraulic
mortars (`OT1`--`OT4`). -/
noncomputable def hydraulicMortarPorosityRange : Set ℝ := Set.Icc (335 / 1000) (443 / 1000)

theorem carraraMarblePorosityRange_def :
    carraraMarblePorosityRange = Set.Icc (5 / 1000) (4 / 100) := by
  unfold carraraMarblePorosityRange; rfl
theorem tivoliTravertinePorosityRange_def :
    tivoliTravertinePorosityRange = Set.Icc (27 / 10000) (1667 / 10000) := by
  unfold tivoliTravertinePorosityRange; rfl
theorem wackestonePorosityRange_def :
    wackestonePorosityRange = Set.Icc (5 / 10000) (25 / 10000) := by
  unfold wackestonePorosityRange; rfl
theorem aerialMortarPorosityRange_def :
    aerialMortarPorosityRange = Set.Icc (13 / 100) (45 / 100) := by
  unfold aerialMortarPorosityRange; rfl
theorem hydraulicMortarPorosityRange_def :
    hydraulicMortarPorosityRange = Set.Icc (335 / 1000) (443 / 1000) := by
  unfold hydraulicMortarPorosityRange; rfl

@[simp, grind =] theorem mem_carraraMarblePorosityRange_iff {n0 : ℝ} :
    n0 ∈ carraraMarblePorosityRange ↔ 5 / 1000 ≤ n0 ∧ n0 ≤ 4 / 100 := by
  rw [carraraMarblePorosityRange_def]; exact Iff.rfl
@[simp, grind =] theorem mem_tivoliTravertinePorosityRange_iff {n0 : ℝ} :
    n0 ∈ tivoliTravertinePorosityRange ↔ 27 / 10000 ≤ n0 ∧ n0 ≤ 1667 / 10000 := by
  rw [tivoliTravertinePorosityRange_def]; exact Iff.rfl
@[simp, grind =] theorem mem_wackestonePorosityRange_iff {n0 : ℝ} :
    n0 ∈ wackestonePorosityRange ↔ 5 / 10000 ≤ n0 ∧ n0 ≤ 25 / 10000 := by
  rw [wackestonePorosityRange_def]; exact Iff.rfl
@[simp, grind =] theorem mem_aerialMortarPorosityRange_iff {n0 : ℝ} :
    n0 ∈ aerialMortarPorosityRange ↔ 13 / 100 ≤ n0 ∧ n0 ≤ 45 / 100 := by
  rw [aerialMortarPorosityRange_def]; exact Iff.rfl
@[simp, grind =] theorem mem_hydraulicMortarPorosityRange_iff {n0 : ℝ} :
    n0 ∈ hydraulicMortarPorosityRange ↔ 335 / 1000 ≤ n0 ∧ n0 ≤ 443 / 1000 := by
  rw [hydraulicMortarPorosityRange_def]; exact Iff.rfl

private lemma icc_subset_ioo_zero_one {a b : ℝ} (ha : 0 < a) (hb : b < 1) :
    Set.Icc a b ⊆ Set.Ioo 0 1 := fun _ hx ↦ ⟨lt_of_lt_of_le ha hx.1, lt_of_le_of_lt hx.2 hb⟩

/-- The Carrara marble porosity range is compact. -/
theorem isCompact_carraraMarblePorosityRange : IsCompact carraraMarblePorosityRange := isCompact_Icc
/-- The Carrara marble porosity range is nonempty. -/
theorem carraraMarblePorosityRange_nonempty : carraraMarblePorosityRange.Nonempty :=
  Set.nonempty_Icc.mpr (by norm_num)
/-- The Carrara marble porosity range is convex. -/
theorem convex_carraraMarblePorosityRange : Convex ℝ carraraMarblePorosityRange := convex_Icc _ _
/-- Every porosity in the Carrara marble range lies strictly between `0` and `1`. -/
theorem carraraMarblePorosityRange_subset_Ioo : carraraMarblePorosityRange ⊆ Set.Ioo 0 1 :=
  icc_subset_ioo_zero_one (by norm_num) (by norm_num)

/-- The Tivoli travertine porosity range is compact. -/
theorem isCompact_tivoliTravertinePorosityRange : IsCompact tivoliTravertinePorosityRange :=
  isCompact_Icc
/-- The Tivoli travertine porosity range is nonempty. -/
theorem tivoliTravertinePorosityRange_nonempty : tivoliTravertinePorosityRange.Nonempty :=
  Set.nonempty_Icc.mpr (by norm_num)
/-- The Tivoli travertine porosity range is convex. -/
theorem convex_tivoliTravertinePorosityRange : Convex ℝ tivoliTravertinePorosityRange :=
  convex_Icc _ _
/-- Every porosity in the Tivoli travertine range lies strictly between `0` and `1`. -/
theorem tivoliTravertinePorosityRange_subset_Ioo : tivoliTravertinePorosityRange ⊆ Set.Ioo 0 1 :=
  icc_subset_ioo_zero_one (by norm_num) (by norm_num)

/-- The wackestone porosity range is compact. -/
theorem isCompact_wackestonePorosityRange : IsCompact wackestonePorosityRange := isCompact_Icc
/-- The wackestone porosity range is nonempty. -/
theorem wackestonePorosityRange_nonempty : wackestonePorosityRange.Nonempty :=
  Set.nonempty_Icc.mpr (by norm_num)
/-- The wackestone porosity range is convex. -/
theorem convex_wackestonePorosityRange : Convex ℝ wackestonePorosityRange := convex_Icc _ _
/-- Every porosity in the wackestone range lies strictly between `0` and `1`. -/
theorem wackestonePorosityRange_subset_Ioo : wackestonePorosityRange ⊆ Set.Ioo 0 1 :=
  icc_subset_ioo_zero_one (by norm_num) (by norm_num)

/-- The aerial mortar porosity range is compact. -/
theorem isCompact_aerialMortarPorosityRange : IsCompact aerialMortarPorosityRange := isCompact_Icc
/-- The aerial mortar porosity range is nonempty. -/
theorem aerialMortarPorosityRange_nonempty : aerialMortarPorosityRange.Nonempty :=
  Set.nonempty_Icc.mpr (by norm_num)
/-- The aerial mortar porosity range is convex. -/
theorem convex_aerialMortarPorosityRange : Convex ℝ aerialMortarPorosityRange := convex_Icc _ _
/-- Every porosity in the aerial mortar range lies strictly between `0` and `1`. -/
theorem aerialMortarPorosityRange_subset_Ioo : aerialMortarPorosityRange ⊆ Set.Ioo 0 1 :=
  icc_subset_ioo_zero_one (by norm_num) (by norm_num)

/-- The hydraulic mortar porosity range is compact. -/
theorem isCompact_hydraulicMortarPorosityRange : IsCompact hydraulicMortarPorosityRange :=
  isCompact_Icc
/-- The hydraulic mortar porosity range is nonempty. -/
theorem hydraulicMortarPorosityRange_nonempty : hydraulicMortarPorosityRange.Nonempty :=
  Set.nonempty_Icc.mpr (by norm_num)
/-- The hydraulic mortar porosity range is convex. -/
theorem convex_hydraulicMortarPorosityRange : Convex ℝ hydraulicMortarPorosityRange :=
  convex_Icc _ _
/-- Every porosity in the hydraulic mortar range lies strictly between `0` and `1`. -/
theorem hydraulicMortarPorosityRange_subset_Ioo : hydraulicMortarPorosityRange ⊆ Set.Ioo 0 1 :=
  icc_subset_ioo_zero_one (by norm_num) (by norm_num)

/-- All four mercury-intrusion porosities (`33.5%`, `38.8%`, `40.2%`, `44.3%`) of `OT1`--`OT4`
belong to `hydraulicMortarPorosityRange`. -/
theorem measured_hydraulicMortar_porosities_mem :
    (335 / 1000 : ℝ) ∈ hydraulicMortarPorosityRange ∧
      (388 / 1000 : ℝ) ∈ hydraulicMortarPorosityRange ∧
      (402 / 1000 : ℝ) ∈ hydraulicMortarPorosityRange ∧
      (443 / 1000 : ℝ) ∈ hydraulicMortarPorosityRange := by
  simp only [mem_hydraulicMortarPorosityRange_iff]; norm_num

/-! ### Section 3.1: Fluid Saturation, Darcy's Law, and Cubic Hermite Absorption Law -/

/-- Dimensionless fluid saturation `theta / n0` in a porous matrix of porosity `n0`. -/
noncomputable def fluidSaturation (n0 theta : ℝ) : ℝ := theta / n0

theorem fluidSaturation_def (n0 theta : ℝ) : fluidSaturation n0 theta = theta / n0 := by
  unfold fluidSaturation; rfl

@[simp, grind =] theorem fluidSaturation_zero (n0 : ℝ) : fluidSaturation n0 0 = 0 := zero_div n0

@[simp] theorem fluidSaturation_self {n0 : ℝ} (hn0 : n0 ≠ 0) : fluidSaturation n0 n0 = 1 :=
  div_self hn0

/-- For `0 < n0`, `fluidSaturation n0 theta ∈ [0, 1]` iff `theta ∈ [0, n0]`. -/
theorem fluidSaturation_mem_Icc_iff {n0 theta : ℝ} (hn0 : 0 < n0) :
    fluidSaturation n0 theta ∈ Set.Icc 0 1 ↔ theta ∈ Set.Icc 0 n0 := by
  simp only [Set.mem_Icc, fluidSaturation]
  refine ⟨fun ⟨h0, h1⟩ ↦ ⟨?_, (div_le_one hn0).mp h1⟩,
    fun ⟨h0, h1⟩ ↦ ⟨div_nonneg h0 hn0.le, (div_le_one hn0).mpr h1⟩⟩
  have hmul := mul_nonneg h0 hn0.le
  rwa [div_mul_cancel₀ _ hn0.ne'] at hmul

/-- One-dimensional Darcy volumetric liquid flux
`-(k(theta(z,t)/n0) / muL) * (∂_z P_c(theta(z,t)/n0) - rhoL * grav)`. -/
noncomputable def darcyVolumetricFlux (perm capPress : ℝ → ℝ) (n0 muL rhoL grav : ℝ)
    (theta : ℝ → ℝ → ℝ) (z t : ℝ) : ℝ :=
  -(perm (fluidSaturation n0 (theta z t)) / muL) *
    (deriv (fun y ↦ capPress (fluidSaturation n0 (theta y t))) z - rhoL * grav)

theorem darcyVolumetricFlux_def (perm capPress : ℝ → ℝ) (n0 muL rhoL grav : ℝ)
    (theta : ℝ → ℝ → ℝ) (z t : ℝ) :
    darcyVolumetricFlux perm capPress n0 muL rhoL grav theta z t =
      -(perm (fluidSaturation n0 (theta z t)) / muL) *
        (deriv (fun y ↦ capPress (fluidSaturation n0 (theta y t))) z - rhoL * grav) := by
  unfold darcyVolumetricFlux; rfl

@[simp, grind =]
theorem darcyVolumetricFlux_zero_grav (perm capPress : ℝ → ℝ) (n0 muL rhoL : ℝ)
    (theta : ℝ → ℝ → ℝ) (z t : ℝ) :
    darcyVolumetricFlux perm capPress n0 muL rhoL 0 theta z t =
      -(perm (fluidSaturation n0 (theta z t)) / muL) *
        deriv (fun y ↦ capPress (fluidSaturation n0 (theta y t))) z := by
  simp [darcyVolumetricFlux]

/-- When `grav = 0` and `B` satisfies the capillary absorption relation, the Darcy volumetric flux
equals `∂_z B(s(theta(z, t)))`. -/
theorem darcyVolumetricFlux_eq_deriv_absorption_of_grav_zero
    (perm capPress B : ℝ → ℝ) (n0 muL rhoL : ℝ) (theta : ℝ → ℝ → ℝ) (z t : ℝ)
    (hB : deriv (fun y ↦ B (fluidSaturation n0 (theta y t))) z =
      -(perm (fluidSaturation n0 (theta z t)) / muL) *
        deriv (fun y ↦ capPress (fluidSaturation n0 (theta y t))) z) :
    darcyVolumetricFlux perm capPress n0 muL rhoL 0 theta z t =
      deriv (fun y ↦ B (fluidSaturation n0 (theta y t))) z := by
  rw [darcyVolumetricFlux_zero_grav, hB]

/-- Combining mass conservation `∂_t theta(z, t) = ∂_z q(z, t)` with the gravity-free capillary
absorption law on `[0, height]` yields `∂_t theta(z, t) = ∂_z^2 B(s(theta(z, t)))` on
`(0, height)`. -/
theorem richards_of_mass_conservation
    {perm capPress B : ℝ → ℝ} {n0 muL rhoL height z t : ℝ} {theta : ℝ → ℝ → ℝ}
    (hz : z ∈ Set.Ioo 0 height)
    (hMass : deriv (fun tau ↦ theta z tau) t =
      deriv (fun y ↦ darcyVolumetricFlux perm capPress n0 muL rhoL 0 theta y t) z)
    (hB : ∀ y ∈ Set.Icc 0 height,
      deriv (fun w ↦ B (fluidSaturation n0 (theta w t))) y =
        -(perm (fluidSaturation n0 (theta y t)) / muL) *
          deriv (fun w ↦ capPress (fluidSaturation n0 (theta w t))) y) :
    deriv (fun tau ↦ theta z tau) t =
      deriv (fun y ↦ deriv (fun w ↦ B (fluidSaturation n0 (theta w t))) y) z := by
  rw [hMass]
  refine Filter.EventuallyEq.deriv_eq ?_
  filter_upwards [Icc_mem_nhds hz.1 hz.2] with y hy
  exact darcyVolumetricFlux_eq_deriv_absorption_of_grav_zero
    perm capPress B n0 muL rhoL theta y t (hB y hy)

/-- Compactly supported parabolic absorption derivative `B'(s)`. -/
noncomputable def absorptionDeriv (sR sS diffRate s : ℝ) : ℝ :=
  if sS ≤ sR then 0 else max 0 (-(4 * diffRate * (sR - s) * (sS - s)) / (sR - sS) ^ 2)

theorem absorptionDeriv_def (sR sS diffRate s : ℝ) :
    absorptionDeriv sR sS diffRate s =
      if sS ≤ sR then 0 else max 0 (-(4 * diffRate * (sR - s) * (sS - s)) / (sR - sS) ^ 2) := by
  unfold absorptionDeriv; rfl

/-- For `sR < sS`, `absorptionDeriv` equals `max 0 (-(4 * diffRate * (sR - s) * (sS - s)) /
(sR - sS) ^ 2)`. -/
theorem absorptionDeriv_of_lt {sR sS diffRate s : ℝ} (hlt : sR < sS) :
    absorptionDeriv sR sS diffRate s =
      max 0 (-(4 * diffRate * (sR - s) * (sS - s)) / (sR - sS) ^ 2) :=
  ite_eq_right (not_le.mpr hlt)

/-- Below residual saturation (`s ≤ sR`), `absorptionDeriv` vanishes for `0 ≤ diffRate`. -/
theorem absorptionDeriv_of_le_left {sR sS diffRate s : ℝ} (hs : s ≤ sR) (hD : 0 ≤ diffRate) :
    absorptionDeriv sR sS diffRate s = 0 := by
  unfold absorptionDeriv; split_ifs with hle
  · rfl
  · have h1 : 0 ≤ sR - s := sub_nonneg.mpr hs
    have h2 : 0 ≤ sS - s := sub_nonneg.mpr (hs.trans (not_le.mp hle).le)
    refine max_eq_left (div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _))
    exact neg_nonpos.mpr (by positivity)

/-- On `[sR, sS]` (`sR < sS`, `0 ≤ diffRate`), `absorptionDeriv` equals the untruncated concave
parabola `-(4 * diffRate * (sR - s) * (sS - s)) / (sR - sS) ^ 2`. -/
theorem absorptionDeriv_of_mem_Icc {sR sS diffRate s : ℝ}
    (hs : s ∈ Set.Icc sR sS) (hlt : sR < sS) (hD : 0 ≤ diffRate) :
    absorptionDeriv sR sS diffRate s =
      -(4 * diffRate * (sR - s) * (sS - s)) / (sR - sS) ^ 2 := by
  rw [absorptionDeriv_of_lt hlt]
  refine max_eq_right (div_nonneg ?_ (sq_nonneg _))
  have h1 : 0 ≤ s - sR := sub_nonneg.mpr hs.1
  have h2 : 0 ≤ sS - s := sub_nonneg.mpr hs.2
  have heq : -(4 * diffRate * (sR - s) * (sS - s)) = 4 * diffRate * (s - sR) * (sS - s) := by ring
  rw [heq]; positivity

/-- Above maximum saturation (`sS ≤ s`), `absorptionDeriv` vanishes for `0 ≤ diffRate`. -/
theorem absorptionDeriv_of_le_right {sR sS diffRate s : ℝ} (hs : sS ≤ s) (hD : 0 ≤ diffRate) :
    absorptionDeriv sR sS diffRate s = 0 := by
  unfold absorptionDeriv; split_ifs with hle
  · rfl
  · have h1 : 0 ≤ s - sR := sub_nonneg.mpr ((not_le.mp hle).le.trans hs)
    have h2 : 0 ≤ s - sS := sub_nonneg.mpr hs
    have heq : -(4 * diffRate * (sR - s) * (sS - s)) = -(4 * diffRate * (s - sR) * (s - sS)) := by
      ring
    refine max_eq_left (div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _))
    rw [heq]; exact neg_nonpos.mpr (by positivity)

/-- At the midpoint `(sR + sS) / 2` (`sR < sS`, `0 ≤ diffRate`), `absorptionDeriv` equals
`diffRate`. -/
@[simp]
theorem absorptionDeriv_midpoint {sR sS diffRate : ℝ} (hlt : sR < sS) (hD : 0 ≤ diffRate) :
    absorptionDeriv sR sS diffRate ((sR + sS) / 2) = diffRate := by
  rw [absorptionDeriv_of_mem_Icc ⟨by linarith, by linarith⟩ hlt hD]
  have hne : sR - sS ≠ 0 := sub_ne_zero.mpr hlt.ne
  field_simp [hne]; ring

/-- The absorption derivative `absorptionDeriv` is everywhere nonnegative. -/
theorem absorptionDeriv_nonneg (sR sS diffRate s : ℝ) : 0 ≤ absorptionDeriv sR sS diffRate s := by
  unfold absorptionDeriv; split_ifs
  · exact le_rfl
  · exact le_max_left 0 _

/-- For `0 ≤ diffRate`, `absorptionDeriv` is globally bounded above by `diffRate`. -/
theorem absorptionDeriv_le {sR sS diffRate s : ℝ} (hD : 0 ≤ diffRate) :
    absorptionDeriv sR sS diffRate s ≤ diffRate := by
  unfold absorptionDeriv; split_ifs with hle
  · exact hD
  · refine max_le hD ?_
    rw [div_le_iff₀ (sq_pos_of_ne_zero (sub_ne_zero.mpr (not_le.mp hle).ne))]
    have hid : diffRate * (sR - sS) ^ 2 - -(4 * diffRate * (sR - s) * (sS - s)) =
        diffRate * (sR + sS - 2 * s) ^ 2 := by ring
    linarith [mul_nonneg hD (sq_nonneg (sR + sS - 2 * s))]

/-- When `0 ≤ sR < sS ≤ 1` and `0 ≤ diffRate`, `sSup (|B'| '' [0, 1]) = diffRate`. -/
theorem sSup_image_abs_absorptionDeriv_Icc {sR sS diffRate : ℝ}
    (hsR : 0 ≤ sR) (hlt : sR < sS) (hsS : sS ≤ 1) (hD : 0 ≤ diffRate) :
    sSup ((fun s ↦ |absorptionDeriv sR sS diffRate s|) '' Set.Icc 0 1) = diffRate := by
  refine IsGreatest.csSup_eq ⟨⟨(sR + sS) / 2, ⟨by linarith, by linarith⟩, ?_⟩, ?_⟩
  · dsimp only; rw [absorptionDeriv_midpoint hlt hD, abs_of_nonneg hD]
  · rintro _ ⟨s, _, rfl⟩
    dsimp only; rw [abs_of_nonneg (absorptionDeriv_nonneg sR sS diffRate s)]
    exact absorptionDeriv_le hD

/-- For `sR < sS` and `0 < diffRate`, the open support `{s | B'(s) ≠ 0}` is `(sR, sS)`. -/
theorem support_absorptionDeriv {sR sS diffRate : ℝ} (hlt : sR < sS) (hD : 0 < diffRate) :
    Function.support (absorptionDeriv sR sS diffRate) = Set.Ioo sR sS := by
  ext s; simp only [Function.mem_support, Set.mem_Ioo]; constructor
  · intro hne; by_contra hnot
    rcases le_or_gt s sR with hleft | hgt
    · exact hne (absorptionDeriv_of_le_left hleft hD.le)
    · exact hne (absorptionDeriv_of_le_right (le_of_not_gt fun hltS ↦ hnot ⟨hgt, hltS⟩) hD.le)
  · rintro ⟨h1, h2⟩
    rw [absorptionDeriv_of_mem_Icc ⟨h1.le, h2.le⟩ hlt hD.le]
    have ha : 0 < s - sR := sub_pos.mpr h1
    have hb : 0 < sS - s := sub_pos.mpr h2
    have hnum : 0 < -(4 * diffRate * (sR - s) * (sS - s)) := by
      have heq : -(4 * diffRate * (sR - s) * (sS - s)) = 4 * diffRate * (s - sR) * (sS - s) := by
        ring
      rw [heq]; positivity
    exact (div_pos hnum (sq_pos_of_ne_zero (sub_ne_zero.mpr hlt.ne))).ne'

/-- For `sR < sS` and `0 < diffRate`, the topological support `tsupport B'` is `[sR, sS]`. -/
theorem tsupport_absorptionDeriv {sR sS diffRate : ℝ} (hlt : sR < sS) (hD : 0 < diffRate) :
    tsupport (absorptionDeriv sR sS diffRate) = Set.Icc sR sS := by
  rw [tsupport, support_absorptionDeriv hlt hD, closure_Ioo hlt.ne]

/-- For `sR < sS` and `0 < diffRate`, `absorptionDeriv` is strictly concave on `[sR, sS]`. -/
theorem strictConcaveOn_absorptionDeriv {sR sS diffRate : ℝ}
    (hlt : sR < sS) (hD : 0 < diffRate) :
    StrictConcaveOn ℝ (Set.Icc sR sS) (absorptionDeriv sR sS diffRate) := by
  refine ⟨convex_Icc sR sS, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  have hmem : a • x + b • y ∈ Set.Icc sR sS := (convex_Icc sR sS) hx hy ha.le hb.le hab
  simp only [smul_eq_mul] at hmem ⊢
  rw [absorptionDeriv_of_mem_Icc hx hlt hD.le, absorptionDeriv_of_mem_Icc hy hlt hD.le,
    absorptionDeriv_of_mem_Icc hmem hlt hD.le]
  have hden : 0 < (sR - sS) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hlt.ne)
  have hdiff :
      -(4 * diffRate * (sR - (a * x + b * y)) * (sS - (a * x + b * y))) / (sR - sS) ^ 2 -
        (a * (-(4 * diffRate * (sR - x) * (sS - x)) / (sR - sS) ^ 2) +
          b * (-(4 * diffRate * (sR - y) * (sS - y)) / (sR - sS) ^ 2)) =
        (4 * diffRate * a * b * (x - y) ^ 2) / (sR - sS) ^ 2 := by
    have hb_eq : b = 1 - a := by linarith
    subst hb_eq; field_simp [hden.ne']; ring
  have hsq : 0 < (x - y) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hxy)
  have hpos : 0 < (4 * diffRate * a * b * (x - y) ^ 2) / (sR - sS) ^ 2 := by positivity
  linarith

/-- For fixed parameters `(sR, sS, diffRate)`, `absorptionDeriv sR sS diffRate` is continuous. -/
theorem continuous_absorptionDeriv (sR sS diffRate : ℝ) :
    Continuous (absorptionDeriv sR sS diffRate) := by
  unfold absorptionDeriv; split_ifs
  · exact continuous_const
  · exact continuous_const.max ((((continuous_const.mul (continuous_const.sub continuous_id)).mul
      (continuous_const.sub continuous_id)).neg).div_const _)

/-- Piecewise cubic Hermite absorption function `B(s)` obtained by integrating `absorptionDeriv`
from `0` to `s`. -/
noncomputable def cubicAbsorption (sR sS diffRate s : ℝ) : ℝ :=
  if sS ≤ sR ∨ s ≤ sR then 0
  else if s < sS then
    (2 * diffRate / 3) * ((sR - s) ^ 2 * (-sR + 3 * sS - 2 * s) / (sR - sS) ^ 2)
  else (2 * diffRate / 3) * (sS - sR)

theorem cubicAbsorption_def (sR sS diffRate s : ℝ) :
    cubicAbsorption sR sS diffRate s =
      if sS ≤ sR ∨ s ≤ sR then 0
      else if s < sS then
        (2 * diffRate / 3) * ((sR - s) ^ 2 * (-sR + 3 * sS - 2 * s) / (sR - sS) ^ 2)
      else (2 * diffRate / 3) * (sS - sR) := by
  unfold cubicAbsorption; rfl

/-- Below residual saturation (`s ≤ sR`), `cubicAbsorption` vanishes. -/
theorem cubicAbsorption_of_le_left {sR sS diffRate s : ℝ} (hs : s ≤ sR) :
    cubicAbsorption sR sS diffRate s = 0 := by
  unfold cubicAbsorption; exact ite_eq_left (Or.inr hs)

/-- On `[sR, sS]` (`sR < sS`), `cubicAbsorption` agrees with its cubic Hermite polynomial. -/
theorem cubicAbsorption_of_mem_Icc {sR sS diffRate s : ℝ}
    (hlt : sR < sS) (hs : s ∈ Set.Icc sR sS) :
    cubicAbsorption sR sS diffRate s =
      (2 * diffRate / 3) * ((sR - s) ^ 2 * (-sR + 3 * sS - 2 * s) / (sR - sS) ^ 2) := by
  unfold cubicAbsorption
  rcases eq_or_lt_of_le hs.1 with rfl | hgt
  · rw [ite_eq_left (Or.inr le_rfl)]; simp
  · rw [ite_eq_right (by push Not; exact ⟨hlt, hgt⟩)]
    rcases eq_or_lt_of_le hs.2 with rfl | hltS
    · rw [ite_eq_right (lt_irrefl s)]
      have hne : sR - s ≠ 0 := sub_ne_zero.mpr hgt.ne
      field_simp [hne]; ring
    · exact ite_eq_left hltS

/-- Above maximum saturation (`sS ≤ s`) with `sR < sS`, `cubicAbsorption` equals the plateau
`(2 * diffRate / 3) * (sS - sR)`. -/
theorem cubicAbsorption_of_le_right {sR sS diffRate s : ℝ} (hlt : sR < sS) (hs : sS ≤ s) :
    cubicAbsorption sR sS diffRate s = (2 * diffRate / 3) * (sS - sR) := by
  unfold cubicAbsorption
  rw [ite_eq_right (by push Not; exact ⟨hlt, hlt.trans_le hs⟩), ite_eq_right (not_lt.mpr hs)]

/-- At the midpoint `(sR + sS) / 2` (`sR < sS`), `cubicAbsorption` equals
`(diffRate / 3) * (sS - sR)`. -/
theorem cubicAbsorption_midpoint {sR sS diffRate : ℝ} (hlt : sR < sS) :
    cubicAbsorption sR sS diffRate ((sR + sS) / 2) = (diffRate / 3) * (sS - sR) := by
  rw [cubicAbsorption_of_mem_Icc hlt ⟨by linarith, by linarith⟩]
  have hne : sR - sS ≠ 0 := sub_ne_zero.mpr hlt.ne
  field_simp [hne]; ring

private lemma cubicAbsorption_midpoint_symm_nonneg {sR sS diffRate delta : ℝ}
    (hlt : sR < sS) (hd : 0 ≤ delta) :
    cubicAbsorption sR sS diffRate ((sR + sS) / 2 - delta) +
      cubicAbsorption sR sS diffRate ((sR + sS) / 2 + delta) =
      2 * cubicAbsorption sR sS diffRate ((sR + sS) / 2) := by
  rw [cubicAbsorption_midpoint hlt]
  rcases le_or_gt delta ((sS - sR) / 2) with hmid | hout
  · rw [cubicAbsorption_of_mem_Icc hlt ⟨by linarith, by linarith⟩,
      cubicAbsorption_of_mem_Icc hlt ⟨by linarith, by linarith⟩]
    have hne : sR - sS ≠ 0 := sub_ne_zero.mpr hlt.ne
    field_simp [hne]; ring
  · rw [cubicAbsorption_of_le_left (by linarith), cubicAbsorption_of_le_right hlt (by linarith)]
    ring

/-- Odd inflection symmetry of `cubicAbsorption` around `(sR + sS) / 2` for all `delta : ℝ`. -/
theorem cubicAbsorption_midpoint_sub_add {sR sS diffRate : ℝ} (hlt : sR < sS) (delta : ℝ) :
    cubicAbsorption sR sS diffRate ((sR + sS) / 2 - delta) +
      cubicAbsorption sR sS diffRate ((sR + sS) / 2 + delta) =
      2 * cubicAbsorption sR sS diffRate ((sR + sS) / 2) := by
  rcases le_or_gt 0 delta with hd | hd
  · exact cubicAbsorption_midpoint_symm_nonneg hlt hd
  · have hneg : 0 ≤ -delta := by linarith
    have heq := cubicAbsorption_midpoint_symm_nonneg (diffRate := diffRate) hlt hneg
    have h1 : (sR + sS) / 2 - -delta = (sR + sS) / 2 + delta := by ring
    have h2 : (sR + sS) / 2 + -delta = (sR + sS) / 2 - delta := by ring
    rw [h1, h2, add_comm] at heq; exact heq

/-- Exact peak derivatives and plateau values for the three reference parameter triples
`(0.03, 0.70, 1.00)`, `(0.20, 0.80, 0.50)`, and `(0.60, 0.90, 1.50)`. -/
theorem reference_parameter_curves_values :
    absorptionDeriv (3 / 100) (7 / 10) 1 ((3 / 100 + 7 / 10) / 2) = 1 ∧
      cubicAbsorption (3 / 100) (7 / 10) 1 1 = 67 / 150 ∧
      absorptionDeriv (2 / 10) (8 / 10) (1 / 2) ((2 / 10 + 8 / 10) / 2) = 1 / 2 ∧
      cubicAbsorption (2 / 10) (8 / 10) (1 / 2) 1 = 1 / 5 ∧
      absorptionDeriv (6 / 10) (9 / 10) (3 / 2) ((6 / 10 + 9 / 10) / 2) = 3 / 2 ∧
      cubicAbsorption (6 / 10) (9 / 10) (3 / 2) 1 = 3 / 10 := by
  refine ⟨absorptionDeriv_midpoint (by norm_num) (by norm_num), ?_,
    absorptionDeriv_midpoint (by norm_num) (by norm_num), ?_,
    absorptionDeriv_midpoint (by norm_num) (by norm_num), ?_⟩
  · rw [cubicAbsorption_of_le_right (by norm_num) (by norm_num)]; norm_num
  · rw [cubicAbsorption_of_le_right (by norm_num) (by norm_num)]; norm_num
  · rw [cubicAbsorption_of_le_right (by norm_num) (by norm_num)]; norm_num

end Papers.arxiv_2506_07656
