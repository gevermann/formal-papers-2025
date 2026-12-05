module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stanisław M. S. Halkiewicz, "Compatibility
   and Exclusivity of Loss Functions under Statistical Optimality", arXiv:2507.12447v5,
   https://arxiv.org/abs/2507.12447. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Classification.MarginLoss
public import Papers.arxiv_2507_12447.ClassificationExclusivity
public import Papers.arxiv_2507_12447.Exclusivity
public import Papers.arxiv_2507_12447.Setup
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Margin Collapse, Probability Decoding, and Classifier Readout

Section 5.1 (`\label{subsec:margin-collapse}`, Proposition 6 `\label{prop:readouts}`, lines
649–701) of Halkiewicz (`arXiv:2507.12447v5`,
`metrika-manuscript.tex`), under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. Loss-indexed probability decoding $d_\phi(t) := H_\phi(t) / (1 + H_\phi(t))$ (`probDecode`)
   and its induced operator $\mathcal{O}_{\mathrm{prob}}$ (`probDecodeOptimality`), showing
   collapse of the regular margin space $\mathscr{L}_{\mathrm{m}}$ to $\{\eta\}$.
2. Convex classification-calibrated margin losses $\mathscr{L}_{\mathrm{cal}}$
   (`IsClassificationCalibrated`, `IsConvexCalibratedMarginLoss`, `CalibratedMarginLossSpace`),
   with a complete proof of the Bartlett–Jordan–McAuliffe derivative characterization
   (`isClassificationCalibrated_iff_deriv_neg`) and Fisher consistency bridge.
3. Coercivity of $C_\eta$ and Borel-measurable minimizer selection
   (`calibratedBayesScoreFn`, `calibratedBayesScoreRule`).
4. Sign readout $\mathcal{O}_{\mathrm{class}} := \mathrm{sign} \circ \mathcal{O}_{\mathrm{score}}$
   modulo $P_X$-a.e. agreement off the tie set $\{\eta = 1/2\}$ (`signReadoutMeasure`,
   `signReadout`, `classBayesOptimality`).
5. Proposition 6 (`prop_margin_readouts`) and unconditional witness
   (`exists_margin_readout_collapse_witness`) on `volume.restrict (Set.Ioo (0 : ℝ) 1)` with
   hinge, logistic, exponential, and squared margin losses.
-/

public section

open MeasureTheory Set Filter Topology PaperLib
open scoped ENNReal

namespace Papers.arxiv_2507_12447

/-! ### Probability decoding and $\mathcal{O}_{\mathrm{prob}}$ (`\label{subsec:margin-collapse}`) -/

/-- Loss-indexed probability decoding map $d_\phi(t) := H_\phi(t) / (1 + H_\phi(t))$
(`\label{subsec:margin-collapse}`, line 654). -/
noncomputable def probDecode (φ : ℝ → ℝ) (t : ℝ) : ℝ :=
  marginInvariant φ t / (1 + marginInvariant φ t)

theorem probDecode_def (φ : ℝ → ℝ) (t : ℝ) :
    probDecode φ t = marginInvariant φ t / (1 + marginInvariant φ t) := by
  unfold probDecode; rfl

theorem probDecode_eq_of_marginInvariant_eq {φ₁ φ₂ : ℝ → ℝ}
    (hEq : marginInvariant φ₁ = marginInvariant φ₂) : probDecode φ₁ = probDecode φ₂ := by
  ext t; simp only [probDecode_def, hEq]

@[simp]
theorem probDecode_bayesScoreFn {φ : ℝ → ℝ} (hφ : IsRegularMarginLoss φ) {η : ℝ}
    (hη : η ∈ Set.Ioo (0 : ℝ) 1) :
    probDecode φ (bayesScoreFn φ (η / (1 - η))) = η := by
  have hr : 0 < η / (1 - η) := div_pos hη.1 (sub_pos.mpr hη.2)
  have h1 : 1 - η ≠ 0 := (sub_pos.mpr hη.2).ne'
  rw [probDecode_def, marginInvariant_bayesScoreFn hφ hr]
  field_simp [h1]
  ring

theorem IsRegularMarginLoss.continuous_probDecode {φ : ℝ → ℝ} (hφ : IsRegularMarginLoss φ) :
    Continuous (probDecode φ) := by
  rw [show probDecode φ = fun t ↦ marginInvariant φ t / (1 + marginInvariant φ t) from
    funext (probDecode_def φ)]
  exact hφ.continuous_marginInvariant.div (continuous_const.add hφ.continuous_marginInvariant)
    fun t ↦ (add_pos zero_lt_one (hφ.marginInvariant_pos t)).ne'

theorem continuous_probDecode {φ : ℝ → ℝ} (hφ : IsRegularMarginLoss φ) :
    Continuous (probDecode φ) :=
  hφ.continuous_probDecode

/-- Probability-level optimality operator $\mathcal{O}_{\mathrm{prob}}(L_\phi) :=
\{d_\phi \circ f : f \in \mathcal{O}_{\mathrm{score}}(L_\phi)\}$ on regular margin losses
(`\label{subsec:margin-collapse}`, line 662). -/
noncomputable def probDecodeOptimality {𝒳 : Type*} [MeasurableSpace 𝒳]
    (P_X : Measure 𝒳) (η : 𝒳 → ℝ) :
    OptimalityOperator (Loss BinaryLabel ℝ) (DecisionRuleAE P_X ℝ) := by
  classical
  exact fun L ↦
    if h : IsRegularMarginLoss (fun t ↦ L .pos t) then
      {d' | ∃ d ∈ scoreBayesOptimality P_X η L,
        d' = DecisionRuleAE.comp (probDecode (fun t ↦ L .pos t))
          h.continuous_probDecode.measurable d}
    else ∅

@[simp]
theorem probDecodeOptimality_mem_regular {𝒳 : Type*} [MeasurableSpace 𝒳]
    (P_X : Measure 𝒳) (η : 𝒳 → ℝ) {L : Loss BinaryLabel ℝ}
    (hL : IsRegularMarginLoss (fun t ↦ L .pos t)) (d' : DecisionRuleAE P_X ℝ) :
    d' ∈ probDecodeOptimality P_X η L ↔
      ∃ d ∈ scoreBayesOptimality P_X η L,
        d' = DecisionRuleAE.comp (probDecode (fun t ↦ L .pos t))
          hL.continuous_probDecode.measurable d := by
  classical
  unfold probDecodeOptimality
  split_ifs
  rfl

/-! ### Convex classification-calibrated margin losses (`\label{subsec:margin-collapse}`) -/

/-- Classification calibration of a margin loss $\phi$ (Bartlett–Jordan–McAuliffe 2006): for
every $\eta \in [0, 1] \setminus \{1/2\}$, $\inf_{t \in \mathbb{R}} C_\eta(t) <
\inf_{(2\eta - 1)t \le 0} C_\eta(t)$. -/
def IsClassificationCalibrated (φ : ℝ → ℝ) : Prop :=
  ∀ η ∈ Set.Icc (0 : ℝ) 1, η ≠ 1 / 2 →
    sInf (Set.range (condMarginRisk φ η)) <
      sInf (condMarginRisk φ η '' {t : ℝ | (2 * η - 1) * t ≤ 0})

theorem isClassificationCalibrated_def (φ : ℝ → ℝ) :
    IsClassificationCalibrated φ ↔
      ∀ η ∈ Set.Icc (0 : ℝ) 1, η ≠ 1 / 2 →
        sInf (Set.range (condMarginRisk φ η)) <
          sInf (condMarginRisk φ η '' {t : ℝ | (2 * η - 1) * t ≤ 0}) := by
  unfold IsClassificationCalibrated; rfl

theorem isClassificationCalibrated_iff {φ : ℝ → ℝ} :
    IsClassificationCalibrated φ ↔
      ∀ η ∈ Set.Icc (0 : ℝ) 1, η ≠ 1 / 2 →
        sInf (Set.range (condMarginRisk φ η)) <
          sInf (condMarginRisk φ η '' {t : ℝ | (2 * η - 1) * t ≤ 0}) := by
  unfold IsClassificationCalibrated; rfl

private theorem convex_tangent_lower_bound {φ : ℝ → ℝ} (hcvx : ConvexOn ℝ Set.univ φ)
    {x : ℝ} (hxd : DifferentiableAt ℝ φ x) (y : ℝ) :
    φ x + deriv φ x * (y - x) ≤ φ y := by
  rcases lt_trichotomy x y with hlt | rfl | hgt
  · have hs := hcvx.deriv_le_slope (Set.mem_univ x) (Set.mem_univ y) hlt hxd
    rw [slope_def_field] at hs
    have hpos : 0 < y - x := sub_pos.mpr hlt
    have := (le_div_iff₀ hpos).mp hs
    linarith
  · simp
  · have hs := hcvx.slope_le_deriv (Set.mem_univ y) (Set.mem_univ x) hgt hxd
    rw [slope_def_field] at hs
    have hpos : 0 < x - y := sub_pos.mpr hgt
    have := (div_le_iff₀ hpos).mp hs
    linarith

private theorem convex_left_right_tangent {φ : ℝ → ℝ} (hcvx : ConvexOn ℝ Set.univ φ) :
    let l := derivWithin φ (Set.Iio 0) 0
    let r := derivWithin φ (Set.Ioi 0) 0
    l ≤ r ∧ (∀ t : ℝ, 0 ≤ t → φ 0 + r * t ≤ φ t) ∧ (∀ t : ℝ, t ≤ 0 → φ 0 + l * t ≤ φ t) := by
  intro l r
  have h0 : (0 : ℝ) ∈ interior (Set.univ : Set ℝ) := by simp
  refine ⟨hcvx.leftDeriv_le_rightDeriv_of_mem_interior h0, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · rcases eq_or_lt_of_le ht with rfl | hpos
    · simp
    · have hs := hcvx.rightDeriv_le_slope_of_mem_interior h0 (Set.mem_univ t) hpos
      rw [slope_def_field, sub_zero] at hs
      have := (le_div_iff₀ hpos).mp hs
      linarith
  · rcases eq_or_lt_of_le ht with rfl | hneg
    · simp
    · have hs := hcvx.slope_le_leftDeriv_of_mem_interior (Set.mem_univ t) h0 hneg
      rw [slope_def_field, zero_sub] at hs
      have := (div_le_iff₀ (neg_pos.mpr hneg)).mp hs
      linarith

private theorem hasDerivAt_condMarginRisk_zero {φ : ℝ → ℝ} (hd : DifferentiableAt ℝ φ 0)
    (η : ℝ) :
    HasDerivAt (condMarginRisk φ η) ((2 * η - 1) * deriv φ 0) 0 := by
  rw [show condMarginRisk φ η = fun u ↦ η * φ u + (1 - η) * φ (-u) from
    funext (condMarginRisk_def φ η)]
  have h1 : HasDerivAt (fun u ↦ η * φ u) (η * deriv φ 0) 0 := hd.hasDerivAt.const_mul η
  have h2 : HasDerivAt (fun u ↦ (1 - η) * φ (-u)) ((1 - η) * (deriv φ 0 * (-1))) 0 := by
    have hcomp :=
      (show HasDerivAt φ (deriv φ 0) (-0) by simpa using hd.hasDerivAt).comp 0 (hasDerivAt_neg 0)
    exact hcomp.const_mul (1 - η)
  exact (h1.add h2).congr_deriv (by ring)

private theorem calibrated_of_deriv_neg {φ : ℝ → ℝ} (hnn : ∀ t : ℝ, 0 ≤ φ t)
    (hcvx : ConvexOn ℝ Set.univ φ) (hd : DifferentiableAt ℝ φ 0) (hneg : deriv φ 0 < 0) :
    IsClassificationCalibrated φ := by
  have hgt : ∀ η ∈ Set.Ioc (1 / 2 : ℝ) 1,
      sInf (Set.range (condMarginRisk φ η)) <
        sInf (condMarginRisk φ η '' {t : ℝ | (2 * η - 1) * t ≤ 0}) := by
    intro η hη
    have h2η : 0 < 2 * η - 1 := by linarith [hη.1]
    have hbd_range : BddBelow (Set.range (condMarginRisk φ η)) :=
      ⟨0, by rintro _ ⟨t, rfl⟩; exact condMarginRisk_nonneg hnn (by linarith [hη.1]) hη.2 t⟩
    have hset : {t : ℝ | (2 * η - 1) * t ≤ 0} = {t : ℝ | t ≤ 0} := by
      ext t; simp only [Set.mem_ofPred_eq]
      exact ⟨fun h ↦ nonpos_of_mul_nonpos_right h h2η,
        fun h ↦ mul_nonpos_of_nonneg_of_nonpos h2η.le h⟩
    have h0_mem : (0 : ℝ) ∈ {t : ℝ | (2 * η - 1) * t ≤ 0} := by simp
    have hC0_le : ∀ t ≤ (0 : ℝ), condMarginRisk φ η 0 ≤ condMarginRisk φ η t := by
      intro t ht
      have h1 : φ 0 + deriv φ 0 * t ≤ φ t := by
        simpa using convex_tangent_lower_bound hcvx hd t
      have h2 : φ 0 + deriv φ 0 * (-t) ≤ φ (-t) := by
        simpa using convex_tangent_lower_bound hcvx hd (-t)
      rw [condMarginRisk_def, condMarginRisk_def, neg_zero]
      have hlin : (2 * η - 1) * deriv φ 0 * t ≥ 0 :=
        mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonneg_of_nonpos h2η.le hneg.le) ht
      have heta0 : 0 ≤ η := by linarith [hη.1]
      have heta1 : 0 ≤ 1 - η := sub_nonneg.mpr hη.2
      nlinarith
    have hle_sInf : condMarginRisk φ η 0 ≤
        sInf (condMarginRisk φ η '' {t : ℝ | (2 * η - 1) * t ≤ 0}) := by
      refine le_csInf ⟨condMarginRisk φ η 0, 0, h0_mem, rfl⟩ ?_
      rintro _ ⟨t, ht, rfl⟩
      rw [hset] at ht
      exact hC0_le t ht
    have hderiv_neg : (2 * η - 1) * deriv φ 0 < 0 := mul_neg_of_pos_of_neg h2η hneg
    have hslope := (hasDerivAt_condMarginRisk_zero hd η).hasDerivWithinAt (s := Set.Ioi 0)
    rw [hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi] at hslope
    have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), slope (condMarginRisk φ η) 0 t < 0 :=
      (tendsto_order.1 hslope).2 0 hderiv_neg
    obtain ⟨t₁, ht₁_neg, ht₁_pos⟩ := (hev.and self_mem_nhdsWithin).exists
    rw [slope_def_field, sub_zero] at ht₁_neg
    have hCt₁ : condMarginRisk φ η t₁ < condMarginRisk φ η 0 := by
      have h := (div_neg_iff.mp ht₁_neg).resolve_left (fun h ↦ by linarith [h.2, ht₁_pos])
      linarith [h.1]
    exact lt_of_le_of_lt (csInf_le hbd_range ⟨t₁, rfl⟩) (lt_of_lt_of_le hCt₁ hle_sInf)
  intro η hη hne
  rcases lt_or_gt_of_ne hne with hlt | hgt'
  · have hη' : 1 - η ∈ Set.Ioc (1 / 2 : ℝ) 1 := ⟨by linarith, by linarith [hη.1]⟩
    have hsym : ∀ u : ℝ, condMarginRisk φ η u = condMarginRisk φ (1 - η) (-u) := fun u ↦ by
      simp only [condMarginRisk_def]; ring
    have hrange : Set.range (condMarginRisk φ η) = Set.range (condMarginRisk φ (1 - η)) := by
      ext y; constructor
      · rintro ⟨t, rfl⟩; exact ⟨-t, (hsym t).symm⟩
      · rintro ⟨t, rfl⟩; exact ⟨-t, by rw [hsym (-t), neg_neg]⟩
    have himg : condMarginRisk φ η '' {t : ℝ | (2 * η - 1) * t ≤ 0} =
        condMarginRisk φ (1 - η) '' {t : ℝ | (2 * (1 - η) - 1) * t ≤ 0} := by
      ext y; constructor
      · rintro ⟨t, ht, rfl⟩
        refine ⟨-t, ?_, (hsym t).symm⟩
        simpa only [Set.mem_ofPred_eq, show (2 * (1 - η) - 1) * (-t) = (2 * η - 1) * t by ring]
          using ht
      · rintro ⟨t, ht, rfl⟩
        refine ⟨-t, ?_, by rw [hsym (-t), neg_neg]⟩
        simpa only [Set.mem_ofPred_eq, show (2 * η - 1) * (-t) = (2 * (1 - η) - 1) * t by ring]
          using ht
    rw [hrange, himg]
    exact hgt (1 - η) hη'
  · exact hgt η ⟨hgt', hη.2⟩

private theorem exists_calibrated_eta_between {l r : ℝ} (hlr : l < r) :
    ∃ η ∈ Set.Icc (0 : ℝ) 1, η ≠ 1 / 2 ∧ l ≤ η * (l + r) ∧ η * (l + r) ≤ r := by
  rcases lt_trichotomy (l + r) 0 with hneg | hzero | hpos
  · let η : ℝ := (1 / 2 + min 1 (l / (l + r))) / 2
    have hlt : 1 / 2 < l / (l + r) := by rw [lt_div_iff_of_neg hneg]; linarith
    have hmin1 : 1 / 2 < min (1 : ℝ) (l / (l + r)) := lt_min (by norm_num) hlt
    have hmin2 : min (1 : ℝ) (l / (l + r)) ≤ 1 := min_le_left _ _
    have hη_gt : 1 / 2 < η := by dsimp only [η]; linarith
    have hη_le : η ≤ min 1 (l / (l + r)) := by dsimp only [η]; linarith
    have hη_le1 : η ≤ 1 := hη_le.trans hmin2
    refine ⟨η, ⟨by linarith, hη_le1⟩, by linarith, ?_, ?_⟩
    · have hle : η ≤ l / (l + r) := hη_le.trans (min_le_right _ _)
      have := mul_le_mul_of_nonpos_right hle hneg.le
      rwa [div_mul_cancel₀ _ hneg.ne] at this
    · have := mul_lt_mul_of_neg_right hη_gt hneg
      linarith
  · refine ⟨1, ⟨zero_le_one, le_rfl⟩, by norm_num, by linarith, by linarith⟩
  · let η : ℝ := (1 / 2 + min 1 (r / (l + r))) / 2
    have hlt : 1 / 2 < r / (l + r) := by rw [lt_div_iff₀ hpos]; linarith
    have hmin1 : 1 / 2 < min (1 : ℝ) (r / (l + r)) := lt_min (by norm_num) hlt
    have hmin2 : min (1 : ℝ) (r / (l + r)) ≤ 1 := min_le_left _ _
    have hη_gt : 1 / 2 < η := by dsimp only [η]; linarith
    have hη_le : η ≤ min 1 (r / (l + r)) := by dsimp only [η]; linarith
    have hη_le1 : η ≤ 1 := hη_le.trans hmin2
    refine ⟨η, ⟨by linarith, hη_le1⟩, by linarith, ?_, ?_⟩
    · have := mul_lt_mul_of_pos_right hη_gt hpos
      linarith
    · have hle : η ≤ r / (l + r) := hη_le.trans (min_le_right _ _)
      have := mul_le_mul_of_nonneg_right hle hpos.le
      rwa [div_mul_cancel₀ _ hpos.ne'] at this

/-- **Bartlett–Jordan–McAuliffe (2006) Theorem 6**: a nonnegative convex margin loss $\phi$ is
classification-calibrated iff $\phi$ is differentiable at $0$ and $\phi'(0) < 0$
(`\label{subsec:margin-collapse}`, line 680). -/
theorem isClassificationCalibrated_iff_deriv_neg {φ : ℝ → ℝ} (hnn : ∀ t : ℝ, 0 ≤ φ t)
    (hcvx : ConvexOn ℝ Set.univ φ) :
    IsClassificationCalibrated φ ↔ DifferentiableAt ℝ φ 0 ∧ deriv φ 0 < 0 := by
  refine ⟨fun hcal ↦ ?_, fun ⟨hd, hneg⟩ ↦ calibrated_of_deriv_neg hnn hcvx hd hneg⟩
  obtain ⟨hlr, hright, hleft⟩ := convex_left_right_tangent hcvx
  set l := derivWithin φ (Set.Iio 0) 0
  set r := derivWithin φ (Set.Ioi 0) 0
  have hlr_eq : l = r := by
    by_contra hne
    obtain ⟨η, hη, hη_ne, hlo, hhi⟩ := exists_calibrated_eta_between (lt_of_le_of_ne hlr hne)
    have hmin0 : ∀ t : ℝ, condMarginRisk φ η 0 ≤ condMarginRisk φ η t := by
      intro t
      rw [condMarginRisk_def, condMarginRisk_def, neg_zero]
      rcases le_total 0 t with ht | ht
      · have h1 := hright t ht
        have h2 := hleft (-t) (neg_nonpos.mpr ht)
        have hd_pos : 0 ≤ η * r - (1 - η) * l := by linarith
        nlinarith [hη.1, hη.2]
      · have h1 := hleft t ht
        have h2 := hright (-t) (neg_nonneg.mpr ht)
        have hd_neg : η * l - (1 - η) * r ≤ 0 := by linarith
        nlinarith [hη.1, hη.2]
    have hrange_eq : sInf (Set.range (condMarginRisk φ η)) = condMarginRisk φ η 0 :=
      le_antisymm (csInf_le ⟨0, by rintro _ ⟨t, rfl⟩; exact condMarginRisk_nonneg hnn hη.1 hη.2 t⟩
        ⟨0, rfl⟩) (le_csInf ⟨_, 0, rfl⟩ (by rintro _ ⟨t, rfl⟩; exact hmin0 t))
    have himg_eq : sInf (condMarginRisk φ η '' {t : ℝ | (2 * η - 1) * t ≤ 0}) =
        condMarginRisk φ η 0 := by
      have hbd : BddBelow (condMarginRisk φ η '' {t : ℝ | (2 * η - 1) * t ≤ 0}) :=
        ⟨0, by rintro _ ⟨t, _, rfl⟩; exact condMarginRisk_nonneg hnn hη.1 hη.2 t⟩
      exact le_antisymm (csInf_le hbd ⟨0, by simp, rfl⟩)
        (le_csInf ⟨_, 0, by simp, rfl⟩ (by rintro _ ⟨t, _, rfl⟩; exact hmin0 t))
    have hlt := hcal η hη hη_ne
    linarith
  have h0 : (0 : ℝ) ∈ interior (Set.univ : Set ℝ) := by simp
  have hdL : HasDerivWithinAt φ r (Set.Iic 0) 0 :=
    hasDerivWithinAt_Iio_iff_Iic.mp (hlr_eq ▸ hcvx.hasDerivWithinAt_leftDeriv_of_mem_interior h0)
  have hdR : HasDerivWithinAt φ r (Set.Ici 0) 0 :=
    hasDerivWithinAt_Ioi_iff_Ici.mp (hcvx.hasDerivWithinAt_rightDeriv_of_mem_interior h0)
  have huni : Set.Iic (0 : ℝ) ∪ Set.Ici 0 = Set.univ := by
    ext x; simp only [Set.mem_union, Set.mem_Iic, Set.mem_Ici, Set.mem_univ, iff_true]
    exact le_total x 0
  have hd0 : HasDerivAt φ r 0 := by
    rw [← hasDerivWithinAt_univ, ← huni]
    exact hdL.union hdR
  refine ⟨hd0.differentiableAt, ?_⟩
  by_contra hge
  push Not at hge
  have hC1 : ∀ u : ℝ, condMarginRisk φ 1 u = φ u := fun u ↦ by rw [condMarginRisk_def]; ring
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have h1ne : (1 : ℝ) ≠ 1 / 2 := by norm_num
  let S : Set ℝ := {t : ℝ | (2 * (1 : ℝ) - 1) * t ≤ 0}
  have h0S : (0 : ℝ) ∈ S := by simp [S]
  have hbdS : BddBelow (condMarginRisk φ 1 '' S) :=
    ⟨0, by rintro _ ⟨t, _, rfl⟩; rw [hC1]; exact hnn t⟩
  have hle_all : ∀ t : ℝ, sInf (condMarginRisk φ 1 '' S) ≤ condMarginRisk φ 1 t := by
    intro t
    rw [hC1]
    rcases le_total t 0 with ht | ht
    · refine csInf_le hbdS ⟨t, ?_, hC1 t⟩
      simp only [S, Set.mem_ofPred_eq]; linarith
    · have htan : φ 0 + deriv φ 0 * t ≤ φ t := by
        simpa using convex_tangent_lower_bound hcvx hd0.differentiableAt t
      have h0le : φ 0 ≤ φ t := by nlinarith
      have hs : sInf (condMarginRisk φ 1 '' S) ≤ φ 0 := by
        simpa [hC1] using csInf_le hbdS ⟨0, h0S, rfl⟩
      exact hs.trans h0le
  have hle_inf : sInf (condMarginRisk φ 1 '' S) ≤ sInf (Set.range (condMarginRisk φ 1)) :=
    le_csInf ⟨_, 0, rfl⟩ (by rintro _ ⟨t, rfl⟩; exact hle_all t)
  exact not_lt_of_ge hle_inf (hcal 1 h1 h1ne)

/-- Convex classification-calibrated margin loss predicate (`\label{subsec:margin-collapse}`,
line 656). -/
def IsConvexCalibratedMarginLoss (φ : ℝ → ℝ) : Prop :=
  (∀ t : ℝ, 0 ≤ φ t) ∧ ConvexOn ℝ Set.univ φ ∧ IsClassificationCalibrated φ

theorem isConvexCalibratedMarginLoss_def (φ : ℝ → ℝ) :
    IsConvexCalibratedMarginLoss φ ↔
      (∀ t : ℝ, 0 ≤ φ t) ∧ ConvexOn ℝ Set.univ φ ∧ IsClassificationCalibrated φ := by
  unfold IsConvexCalibratedMarginLoss; rfl

theorem isConvexCalibratedMarginLoss_iff {φ : ℝ → ℝ} :
    IsConvexCalibratedMarginLoss φ ↔
      (∀ t : ℝ, 0 ≤ φ t) ∧ ConvexOn ℝ Set.univ φ ∧ IsClassificationCalibrated φ := by
  unfold IsConvexCalibratedMarginLoss; rfl

namespace IsConvexCalibratedMarginLoss

variable {φ : ℝ → ℝ} (hφ : IsConvexCalibratedMarginLoss φ)
include hφ

theorem nonneg (t : ℝ) : 0 ≤ φ t := (isConvexCalibratedMarginLoss_iff.mp hφ).1 t
theorem convexOn : ConvexOn ℝ Set.univ φ := (isConvexCalibratedMarginLoss_iff.mp hφ).2.1
theorem calibrated : IsClassificationCalibrated φ := (isConvexCalibratedMarginLoss_iff.mp hφ).2.2

theorem continuous : Continuous φ :=
  continuousOn_univ.mp (ConvexOn.continuousOn isOpen_univ hφ.convexOn)

theorem differentiableAt_zero : DifferentiableAt ℝ φ 0 :=
  ((isClassificationCalibrated_iff_deriv_neg hφ.nonneg hφ.convexOn).mp hφ.calibrated).1

theorem deriv_zero_neg : deriv φ 0 < 0 :=
  ((isClassificationCalibrated_iff_deriv_neg hφ.nonneg hφ.convexOn).mp hφ.calibrated).2

end IsConvexCalibratedMarginLoss

/-- Every classification-calibrated margin loss is Fisher-consistent
(`Statistics.IsFisherConsistent`). -/
theorem IsClassificationCalibrated.isFisherConsistent {φ : ℝ → ℝ}
    (hcal : IsClassificationCalibrated φ) : Statistics.IsFisherConsistent φ := by
  refine Statistics.isFisherConsistent_of_gt_half fun p hp ↦ ?_
  have hp_cc : p ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hp.1], hp.2⟩
  have hp_ne : p ≠ 1 / 2 := ne_of_gt hp.1
  have hlt := hcal p hp_cc hp_ne
  let S : Set ℝ := {t : ℝ | (2 * p - 1) * t ≤ 0}
  have hS_sub : ∀ u : ℝ, u ≤ 0 → u ∈ S := fun u hu ↦ by
    simp only [S, Set.mem_ofPred_eq]
    exact mul_nonpos_of_nonneg_of_nonpos (by linarith [hp.1]) hu
  by_cases hbdS : BddBelow (condMarginRisk φ p '' S)
  · have hex : ∃ u₁ : ℝ, condMarginRisk φ p u₁ < sInf (condMarginRisk φ p '' S) := by
      by_cases hbdR : BddBelow (Set.range (condMarginRisk φ p))
      · obtain ⟨_, ⟨u₁, rfl⟩, hy⟩ :=
          (csInf_lt_iff hbdR (Set.range_nonempty _)).mp hlt
        exact ⟨u₁, hy⟩
      · obtain ⟨_, ⟨u₁, rfl⟩, hy⟩ := not_bddBelow_iff.mp hbdR (sInf (condMarginRisk φ p '' S))
        exact ⟨u₁, hy⟩
    obtain ⟨u₁, hu₁⟩ := hex
    refine ⟨u₁, sInf (condMarginRisk φ p '' S) - condMarginRisk φ p u₁, sub_pos.mpr hu₁,
      fun u hu ↦ ?_⟩
    have hle : sInf (condMarginRisk φ p '' S) ≤ condMarginRisk φ p u :=
      csInf_le hbdS ⟨u, hS_sub u hu, rfl⟩
    change condMarginRisk φ p u₁ +
      (sInf (condMarginRisk φ p '' S) - condMarginRisk φ p u₁) ≤ condMarginRisk φ p u
    linarith
  · have hbdR : ¬ BddBelow (Set.range (condMarginRisk φ p)) := fun h ↦
      hbdS (h.mono (Set.image_subset_range _ _))
    rw [Real.sInf_of_not_bddBelow hbdR, Real.sInf_of_not_bddBelow hbdS] at hlt
    exact absurd hlt (lt_irrefl 0)

theorem IsConvexCalibratedMarginLoss.isFisherConsistent {φ : ℝ → ℝ}
    (hφ : IsConvexCalibratedMarginLoss φ) : Statistics.IsFisherConsistent φ :=
  hφ.calibrated.isFisherConsistent

theorem IsRegularMarginLoss.isConvexCalibratedMarginLoss {φ : ℝ → ℝ}
    (hφ : IsRegularMarginLoss φ) : IsConvexCalibratedMarginLoss φ :=
  isConvexCalibratedMarginLoss_iff.mpr ⟨hφ.nonneg, hφ.convexOn,
    (isClassificationCalibrated_iff_deriv_neg hφ.nonneg hφ.convexOn).mpr
      ⟨hφ.differentiable 0, hφ.deriv_neg 0⟩⟩

/-- Space $\mathscr{L}_{\mathrm{cal}}$ of convex classification-calibrated margin losses
(`Loss BinaryLabel ℝ`, `\label{subsec:margin-collapse}`, line 656). -/
def CalibratedMarginLossSpace : Set (Loss BinaryLabel ℝ) :=
  {L | IsConvexCalibratedMarginLoss (fun t ↦ L .pos t) ∧ ∀ t : ℝ, L .neg t = L .pos (-t)}

theorem mem_calibratedMarginLossSpace_iff {L : Loss BinaryLabel ℝ} :
    L ∈ CalibratedMarginLossSpace ↔
      IsConvexCalibratedMarginLoss (fun t ↦ L .pos t) ∧ ∀ t : ℝ, L .neg t = L .pos (-t) := by
  unfold CalibratedMarginLossSpace; rfl

theorem IsConvexCalibratedMarginLoss.of_mem {L : Loss BinaryLabel ℝ}
    (hL : L ∈ CalibratedMarginLossSpace) :
    IsConvexCalibratedMarginLoss (fun t ↦ L .pos t) := (mem_calibratedMarginLossSpace_iff.mp hL).1

theorem CalibratedMarginLossSpace.neg_eq {L : Loss BinaryLabel ℝ}
    (hL : L ∈ CalibratedMarginLossSpace) (t : ℝ) :
    L .neg t = L .pos (-t) := (mem_calibratedMarginLossSpace_iff.mp hL).2 t

theorem marginLoss_mem_calibratedMarginLossSpace {φ : ℝ → ℝ}
    (hφ : IsConvexCalibratedMarginLoss φ) :
    marginLoss φ hφ.continuous hφ.nonneg ∈ CalibratedMarginLossSpace :=
  mem_calibratedMarginLossSpace_iff.mpr ⟨by simpa only [marginLoss_pos] using hφ, fun _ ↦ by simp⟩

theorem eq_marginLoss_of_mem_calibratedMarginLossSpace {L : Loss BinaryLabel ℝ}
    (hL : L ∈ CalibratedMarginLossSpace) :
    L = marginLoss (fun t ↦ L .pos t) (IsConvexCalibratedMarginLoss.of_mem hL).continuous
      (IsConvexCalibratedMarginLoss.of_mem hL).nonneg := by
  ext y t; cases y <;> simp [CalibratedMarginLossSpace.neg_eq hL t]

theorem regularMarginLossSpace_subset_calibratedMarginLossSpace :
    RegularMarginLossSpace ⊆ CalibratedMarginLossSpace := fun _ hL ↦
  mem_calibratedMarginLossSpace_iff.mpr
    ⟨(IsRegularMarginLoss.of_mem hL).isConvexCalibratedMarginLoss,
      RegularMarginLossSpace.neg_eq hL⟩

/-! ### Coercivity and measurable minimizer selection (`\label{subsec:margin-collapse}`,
lines 680–685) -/

section Coercivity

variable {φ : ℝ → ℝ} (hφ : IsConvexCalibratedMarginLoss φ)
include hφ

theorem tendsto_atTop_of_isConvexCalibratedMarginLoss :
    Tendsto φ atBot atTop := by
  refine tendsto_atTop.mpr fun M ↦ eventually_atBot.mpr
    ⟨(M - φ 0) / deriv φ 0, fun t ht ↦ ?_⟩
  have htan : φ 0 + deriv φ 0 * t ≤ φ t := by
    simpa using convex_tangent_lower_bound hφ.convexOn hφ.differentiableAt_zero t
  have hmul : M - φ 0 ≤ deriv φ 0 * t := by
    have := mul_le_mul_of_nonpos_left ht hφ.deriv_zero_neg.le
    rwa [mul_div_cancel₀ _ hφ.deriv_zero_neg.ne] at this
  linarith

private theorem condMarginRisk_linear_lower_bound {η : ℝ} (hη₀ : 0 ≤ η) (hη₁ : η ≤ 1) (t : ℝ) :
    min η (1 - η) * (-deriv φ 0) * |t| ≤ condMarginRisk φ η t := by
  have htan : ∀ u : ℝ, φ 0 + deriv φ 0 * u ≤ φ u := fun u ↦ by
    simpa using convex_tangent_lower_bound hφ.convexOn hφ.differentiableAt_zero u
  have hneg : 0 < -deriv φ 0 := neg_pos.mpr hφ.deriv_zero_neg
  rw [condMarginRisk_def]
  rcases le_total t 0 with ht | ht
  · have hφt : (-deriv φ 0) * |t| ≤ φ t := by
      rw [abs_of_nonpos ht]
      linarith [hφ.nonneg 0, htan t]
    have h1 : min η (1 - η) * (-deriv φ 0) * |t| ≤ η * φ t := by
      have hmin : min η (1 - η) * ((-deriv φ 0) * |t|) ≤ η * φ t :=
        mul_le_mul (min_le_left _ _) hφt (mul_nonneg hneg.le (abs_nonneg t)) hη₀
      linarith
    linarith [mul_nonneg (sub_nonneg.mpr hη₁) (hφ.nonneg (-t))]
  · have hφnt : (-deriv φ 0) * |t| ≤ φ (-t) := by
      rw [abs_of_nonneg ht]
      linarith [hφ.nonneg 0, htan (-t)]
    have h2 : min η (1 - η) * (-deriv φ 0) * |t| ≤ (1 - η) * φ (-t) := by
      have hmin : min η (1 - η) * ((-deriv φ 0) * |t|) ≤ (1 - η) * φ (-t) :=
        mul_le_mul (min_le_right _ _) hφnt (mul_nonneg hneg.le (abs_nonneg t))
          (sub_nonneg.mpr hη₁)
      linarith
    linarith [mul_nonneg hη₀ (hφ.nonneg t)]

theorem continuous_condMarginRisk (η : ℝ) : Continuous (condMarginRisk φ η) := by
  rw [show condMarginRisk φ η = fun u ↦ η * φ u + (1 - η) * φ (-u) from
    funext (condMarginRisk_def φ η)]
  exact (continuous_const.mul hφ.continuous).add
    (continuous_const.mul (hφ.continuous.comp continuous_neg))

theorem convexOn_condMarginRisk {η : ℝ} (hη₀ : 0 ≤ η) (hη₁ : η ≤ 1) :
    ConvexOn ℝ Set.univ (condMarginRisk φ η) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, condMarginRisk_def]
  have hx := hφ.convexOn.2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
  have hy := hφ.convexOn.2 (Set.mem_univ (-x)) (Set.mem_univ (-y)) ha hb hab
  have hneg : a • (-x) + b • (-y) = -(a * x + b * y) := by simp only [smul_eq_mul]; ring
  rw [hneg] at hy
  simp only [smul_eq_mul] at hx hy
  have h1 : 0 ≤ 1 - η := sub_nonneg.mpr hη₁
  calc η * φ (a * x + b * y) + (1 - η) * φ (-(a * x + b * y))
      ≤ η * (a * φ x + b * φ y) + (1 - η) * (a * φ (-x) + b * φ (-y)) := by gcongr
    _ = a * (η * φ x + (1 - η) * φ (-x)) + b * (η * φ y + (1 - η) * φ (-y)) := by ring

theorem condMarginRisk_coercive {η : ℝ} (hη : η ∈ Set.Ioo (0 : ℝ) 1) :
    ∀ M : ℝ, ∃ R : ℝ, ∀ t : ℝ, R ≤ |t| → M ≤ condMarginRisk φ η t := by
  intro M
  have hc : 0 < min η (1 - η) * (-deriv φ 0) :=
    mul_pos (lt_min hη.1 (sub_pos.mpr hη.2)) (neg_pos.mpr hφ.deriv_zero_neg)
  refine ⟨max 0 M / (min η (1 - η) * (-deriv φ 0)), fun t ht ↦ ?_⟩
  have h1 : max 0 M ≤ min η (1 - η) * (-deriv φ 0) * |t| := by
    have := mul_le_mul_of_nonneg_left ht hc.le
    rwa [mul_div_cancel₀ _ hc.ne'] at this
  exact (le_max_right 0 M).trans (h1.trans (condMarginRisk_linear_lower_bound hφ hη.1.le hη.2.le t))

theorem nonempty_isMinOn_condMarginRisk {η : ℝ} (hη : η ∈ Set.Ioo (0 : ℝ) 1) :
    {t : ℝ | IsMinOn (condMarginRisk φ η) Set.univ t}.Nonempty := by
  obtain ⟨R₀, hR₀⟩ := condMarginRisk_coercive hφ hη (condMarginRisk φ η 0 + 1)
  let R := max R₀ 0
  have h0_mem : (0 : ℝ) ∈ Set.Icc (-R) R :=
    ⟨neg_nonpos.mpr (le_max_right R₀ 0), le_max_right R₀ 0⟩
  obtain ⟨tStar, _, htStar_min⟩ :=
    isCompact_Icc.exists_isMinOn ⟨0, h0_mem⟩ (continuous_condMarginRisk hφ η).continuousOn
  refine ⟨tStar, fun t _ ↦ ?_⟩
  by_cases ht : |t| ≤ R
  · exact htStar_min (abs_le.mp ht)
  · have hlt : R₀ ≤ |t| := (le_max_left R₀ 0).trans (not_le.mp ht).le
    exact (htStar_min h0_mem).trans (by linarith [hR₀ t hlt])

theorem isClosed_isMinOn_condMarginRisk (η : ℝ) :
    IsClosed {t : ℝ | IsMinOn (condMarginRisk φ η) Set.univ t} := by
  have heq : {t : ℝ | IsMinOn (condMarginRisk φ η) Set.univ t} =
      ⋂ u : ℝ, {t : ℝ | condMarginRisk φ η t ≤ condMarginRisk φ η u} := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    exact ⟨fun h u ↦ h (Set.mem_univ u), fun h u _ ↦ h u⟩
  rw [heq]
  exact isClosed_iInter fun u ↦ isClosed_le (continuous_condMarginRisk hφ η) continuous_const

theorem bddBelow_isMinOn_condMarginRisk {η : ℝ} (hη : η ∈ Set.Ioo (0 : ℝ) 1) :
    BddBelow {t : ℝ | IsMinOn (condMarginRisk φ η) Set.univ t} := by
  obtain ⟨R, hR⟩ := condMarginRisk_coercive hφ hη (condMarginRisk φ η 0 + 1)
  refine ⟨-R, fun t ht ↦ ?_⟩
  by_contra hlt
  have ht_lt : t < -R := not_le.mp hlt
  have hR_le : R ≤ |t| := by linarith [neg_abs_le t]
  have ht0 : condMarginRisk φ η t ≤ condMarginRisk φ η 0 := ht (Set.mem_univ 0)
  linarith [hR t hR_le]

end Coercivity

/-- Canonical Borel-measurable minimizer selection $\eta \mapsto \inf \{t \in \mathbb{R} :
C_\eta(t) = \inf C_\eta\}$ on $(0, 1)$ for a convex classification-calibrated margin loss $\phi$
(`\label{subsec:margin-collapse}`, line 683). -/
noncomputable def calibratedBayesScoreFn (φ : ℝ → ℝ) (η : ℝ) : ℝ := by
  classical
  exact if IsConvexCalibratedMarginLoss φ ∧ η ∈ Set.Ioo (0 : ℝ) 1 then
    sInf {t : ℝ | IsMinOn (condMarginRisk φ η) Set.univ t}
  else 0

theorem calibratedBayesScoreFn_of_not_mem (φ : ℝ → ℝ) {η : ℝ}
    (h : ¬ (IsConvexCalibratedMarginLoss φ ∧ η ∈ Set.Ioo (0 : ℝ) 1)) :
    calibratedBayesScoreFn φ η = 0 := by
  classical
  unfold calibratedBayesScoreFn
  split_ifs
  rfl

theorem isMinOn_condMarginRisk_calibratedBayesScoreFn {φ : ℝ → ℝ}
    (hφ : IsConvexCalibratedMarginLoss φ) {η : ℝ} (hη : η ∈ Set.Ioo (0 : ℝ) 1) :
    IsMinOn (condMarginRisk φ η) Set.univ (calibratedBayesScoreFn φ η) := by
  classical
  unfold calibratedBayesScoreFn
  split_ifs with hc
  · exact (isClosed_isMinOn_condMarginRisk hφ η).csInf_mem
      (nonempty_isMinOn_condMarginRisk hφ hη) (bddBelow_isMinOn_condMarginRisk hφ hη)
  · exact absurd ⟨hφ, hη⟩ hc

theorem isMinOn_condMarginRisk_sign_off_half {φ : ℝ → ℝ}
    (hφ : IsConvexCalibratedMarginLoss φ) {η t : ℝ} (hη : η ∈ Set.Ioo (0 : ℝ) 1)
    (hmin : IsMinOn (condMarginRisk φ η) Set.univ t) :
    ((1 / 2 : ℝ) < η → 0 < t) ∧ (η < (1 / 2 : ℝ) → t < 0) := by
  have hfc := hφ.isFisherConsistent
  refine ⟨fun hgt ↦ hfc.pos_of_gt_half ⟨hgt, hη.2.le⟩ fun u ↦ hmin (Set.mem_univ u),
    fun hlt ↦ hfc.neg_of_lt_half ⟨hη.1.le, hlt⟩ fun u ↦ hmin (Set.mem_univ u)⟩

theorem calibratedBayesScoreFn_sign_off_half {φ : ℝ → ℝ}
    (hφ : IsConvexCalibratedMarginLoss φ) {η : ℝ} (hη : η ∈ Set.Ioo (0 : ℝ) 1) :
    ((1 / 2 : ℝ) < η → 0 < calibratedBayesScoreFn φ η) ∧
      (η < (1 / 2 : ℝ) → calibratedBayesScoreFn φ η < 0) :=
  isMinOn_condMarginRisk_sign_off_half hφ hη
    (isMinOn_condMarginRisk_calibratedBayesScoreFn hφ hη)

/-- Borel measurability of `calibratedBayesScoreFn φ` (`\label{subsec:margin-collapse}`,
line 684), proved directly via uniform coercivity on compact subintervals of $(0, 1)$ and the
closed graph of the minimizer correspondence. -/
theorem measurable_calibratedBayesScoreFn (φ : ℝ → ℝ) :
    Measurable (calibratedBayesScoreFn φ) := by
  by_cases hφ : IsConvexCalibratedMarginLoss φ
  · refine measurable_of_Iic fun c ↦ ?_
    let A : Set ℝ := {η ∈ Set.Ioo (0 : ℝ) 1 | calibratedBayesScoreFn φ η ≤ c}
    have hsplit : calibratedBayesScoreFn φ ⁻¹' Set.Iic c =
        A ∪ {η : ℝ | η ∉ Set.Ioo (0 : ℝ) 1 ∧ (0 : ℝ) ≤ c} := by
      ext η
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_union, A, Set.mem_ofPred_eq]
      by_cases hη : η ∈ Set.Ioo (0 : ℝ) 1
      · simp [hη]
      · simp [hη, calibratedBayesScoreFn_of_not_mem φ fun h ↦ hη h.2]
    rw [hsplit]
    refine MeasurableSet.union ?_ ?_
    · have hA_eq : A = Set.Ioo (0 : ℝ) 1 ∩ closure A := by
        refine Subset.antisymm (fun η hη ↦ ⟨hη.1, subset_closure hη⟩) ?_
        rintro η₀ ⟨hη₀, hclos⟩
        refine ⟨hη₀, ?_⟩
        obtain ⟨ηseq, hηseq_mem, hηseq_tend⟩ := mem_closure_iff_seq_limit.mp hclos
        let a := η₀ / 2
        let b := (η₀ + 1) / 2
        have ha : 0 < a := half_pos hη₀.1
        have ha_lt : a < η₀ := half_lt_self hη₀.1
        have hb_gt : η₀ < b := by dsimp only [b]; linarith [hη₀.2]
        have hb : b < 1 := by dsimp only [b]; linarith [hη₀.2]
        have hev : ∀ᶠ n in atTop, ηseq n ∈ Set.Ioo a b :=
          hηseq_tend.eventually (isOpen_Ioo.mem_nhds ⟨ha_lt, hb_gt⟩)
        obtain ⟨N, hN⟩ := eventually_atTop.mp hev
        let coef := min a (1 - b) * (-deriv φ 0)
        have hcoef : 0 < coef :=
          mul_pos (lt_min ha (sub_pos.mpr hb)) (neg_pos.mpr hφ.deriv_zero_neg)
        let R := φ 0 / coef
        have hbound : ∀ k : ℕ, calibratedBayesScoreFn φ (ηseq (N + k)) ∈ Set.Icc (-R) R := by
          intro k
          have hIoo := hN (N + k) (Nat.le_add_right N k)
          have hIoo01 : ηseq (N + k) ∈ Set.Ioo (0 : ℝ) 1 := ⟨ha.trans hIoo.1, hIoo.2.trans hb⟩
          have hmin := isMinOn_condMarginRisk_calibratedBayesScoreFn hφ hIoo01 (Set.mem_univ 0)
          have hlow := condMarginRisk_linear_lower_bound hφ hIoo01.1.le hIoo01.2.le
            (calibratedBayesScoreFn φ (ηseq (N + k)))
          have hC0 : condMarginRisk φ (ηseq (N + k)) 0 = φ 0 := by
            rw [condMarginRisk_def, neg_zero]; ring
          have hmin_coef : min a (1 - b) ≤ min (ηseq (N + k)) (1 - ηseq (N + k)) :=
            le_min ((min_le_left _ _).trans hIoo.1.le)
              ((min_le_right _ _).trans (by linarith [hIoo.2]))
          have hneg : 0 ≤ -deriv φ 0 := (neg_pos.mpr hφ.deriv_zero_neg).le
          have hcoef_le : coef * |calibratedBayesScoreFn φ (ηseq (N + k))| ≤ φ 0 := by
            have h1 := mul_le_mul_of_nonneg_right hmin_coef hneg
            have h2 := mul_le_mul_of_nonneg_right h1
              (abs_nonneg (calibratedBayesScoreFn φ (ηseq (N + k))))
            exact h2.trans (hlow.trans (hmin.trans_eq hC0))
          exact abs_le.mp ((le_div_iff₀' hcoef).mpr hcoef_le)
        obtain ⟨tStar, _, ψ, hψ_mono, hψ_tend⟩ := isCompact_Icc.tendsto_subseq hbound
        have htStar_le : tStar ≤ c :=
          le_of_tendsto hψ_tend (Eventually.of_forall fun k ↦ (hηseq_mem (N + ψ k)).2)
        have hadd : Tendsto (fun k ↦ N + ψ k) atTop atTop := by
          rw [show (fun k ↦ N + ψ k) = (fun k ↦ ψ k + N) from funext fun k ↦ Nat.add_comm N _]
          exact (tendsto_add_atTop_nat N).comp hψ_mono.tendsto_atTop
        have hη_sub : Tendsto (fun k ↦ ηseq (N + ψ k)) atTop (𝓝 η₀) := hηseq_tend.comp hadd
        have htStar_min : IsMinOn (condMarginRisk φ η₀) Set.univ tStar := by
          intro u _
          have hlhs : Tendsto (fun k ↦
              condMarginRisk φ (ηseq (N + ψ k)) (calibratedBayesScoreFn φ (ηseq (N + ψ k))))
              atTop (𝓝 (condMarginRisk φ η₀ tStar)) := by
            simp only [condMarginRisk_def]
            exact (hη_sub.mul (hφ.continuous.tendsto tStar |>.comp hψ_tend)).add
              ((tendsto_const_nhds.sub hη_sub).mul
                (hφ.continuous.tendsto (-tStar) |>.comp hψ_tend.neg))
          have hrhs : Tendsto (fun k ↦ condMarginRisk φ (ηseq (N + ψ k)) u)
              atTop (𝓝 (condMarginRisk φ η₀ u)) := by
            simp only [condMarginRisk_def]
            exact (hη_sub.mul tendsto_const_nhds).add
              ((tendsto_const_nhds.sub hη_sub).mul tendsto_const_nhds)
          refine le_of_tendsto_of_tendsto' hlhs hrhs fun k ↦ ?_
          exact isMinOn_condMarginRisk_calibratedBayesScoreFn hφ (hηseq_mem (N + ψ k)).1
            (Set.mem_univ u)
        have hsInf_le : calibratedBayesScoreFn φ η₀ ≤ tStar := by
          classical
          unfold calibratedBayesScoreFn
          split_ifs with hc
          · exact csInf_le (bddBelow_isMinOn_condMarginRisk hφ hη₀) htStar_min
          · exact absurd ⟨hφ, hη₀⟩ hc
        exact hsInf_le.trans htStar_le
      rw [hA_eq]
      exact measurableSet_Ioo.inter isClosed_closure.measurableSet
    · by_cases hc : (0 : ℝ) ≤ c
      · have hsub : {η : ℝ | η ∉ Set.Ioo (0 : ℝ) 1 ∧ (0 : ℝ) ≤ c} = (Set.Ioo (0 : ℝ) 1)ᶜ := by
          ext η; simp [hc]
        rw [hsub]
        exact measurableSet_Ioo.compl
      · have hsub : {η : ℝ | η ∉ Set.Ioo (0 : ℝ) 1 ∧ (0 : ℝ) ≤ c} = ∅ := by
          ext η; simp [hc]
        rw [hsub]
        exact MeasurableSet.empty
  · have hconst : calibratedBayesScoreFn φ = fun _ ↦ 0 :=
      funext fun η ↦ calibratedBayesScoreFn_of_not_mem φ fun h ↦ hφ h.1
    rw [hconst]
    exact measurable_const

/-- Measurable Bayes score rule $x \mapsto f_\phi^*(\eta(x))$ for any convex
classification-calibrated margin loss $\phi$ (`\label{subsec:margin-collapse}`, line 684). -/
noncomputable def calibratedBayesScoreRule {𝒳 : Type*} [MeasurableSpace 𝒳]
    (φ : ℝ → ℝ) (η : 𝒳 → ℝ) (hη : Measurable η) : DecisionRule 𝒳 ℝ where
  toFun x := calibratedBayesScoreFn φ (η x)
  measurable_toFun := (measurable_calibratedBayesScoreFn φ).comp hη

@[simp]
theorem calibratedBayesScoreRule_apply {𝒳 : Type*} [MeasurableSpace 𝒳]
    (φ : ℝ → ℝ) (η : 𝒳 → ℝ) (hη : Measurable η) (x : 𝒳) :
    calibratedBayesScoreRule φ η hη x = calibratedBayesScoreFn φ (η x) := by
  unfold calibratedBayesScoreRule; rfl

theorem calibratedBayesScoreRule_mem_scoreBayesOptimality {𝒳 : Type*} [MeasurableSpace 𝒳]
    {P_X : Measure 𝒳} {η : 𝒳 → ℝ} (hηm : Measurable η)
    (hη : ∀ᵐ x ∂P_X, η x ∈ Set.Ioo (0 : ℝ) 1)
    {φ : ℝ → ℝ} (hφ : IsConvexCalibratedMarginLoss φ) :
    (calibratedBayesScoreRule φ η hηm).toAE P_X ∈
      scoreBayesOptimality P_X η (marginLoss φ hφ.continuous hφ.nonneg) := by
  rw [toAE_mem_scoreBayesOptimality_marginLoss_iff hη hφ.continuous hφ.nonneg]
  filter_upwards [hη] with x hx
  rw [calibratedBayesScoreRule_apply]
  exact isMinOn_condMarginRisk_calibratedBayesScoreFn hφ hx

/-! ### Classifier readout $\mathcal{O}_{\mathrm{class}}$ and Proposition 6
(`\label{subsec:margin-collapse}`, `\label{prop:readouts}`) -/

/-- Measure $P_X|_{\{\eta \neq 1/2\}}$ identifying sign classifiers that agree $P_X$-a.s. off
the tie set $T = \{\eta = 1/2\}$ (`\label{subsec:margin-collapse}`, line 660). -/
noncomputable def signReadoutMeasure {𝒳 : Type*} [MeasurableSpace 𝒳]
    (P_X : Measure 𝒳) (η : 𝒳 → ℝ) : Measure 𝒳 :=
  P_X.restrict {x : 𝒳 | η x ≠ 1 / 2}

theorem signReadoutMeasure_def {𝒳 : Type*} [MeasurableSpace 𝒳]
    (P_X : Measure 𝒳) (η : 𝒳 → ℝ) :
    signReadoutMeasure P_X η = P_X.restrict {x : 𝒳 | η x ≠ 1 / 2} := by
  unfold signReadoutMeasure; rfl

theorem signReadoutMeasure_le {𝒳 : Type*} [MeasurableSpace 𝒳]
    (P_X : Measure 𝒳) (η : 𝒳 → ℝ) : signReadoutMeasure P_X η ≤ P_X := by
  rw [signReadoutMeasure_def]; exact Measure.restrict_le_self

/-- Sign map $\mathrm{sign}(t) \in \{-1, +1\}$ sending $t \ge 0$ to $+1$ and $t < 0$ to $-1$. -/
noncomputable def signMap (t : ℝ) : BinaryLabel :=
  if 0 ≤ t then .pos else .neg

theorem signMap_def (t : ℝ) : signMap t = if 0 ≤ t then .pos else .neg := by
  unfold signMap; rfl

theorem measurable_signMap : Measurable signMap :=
  Measurable.ite measurableSet_Ici measurable_const measurable_const

/-- Fixed sign readout $\mathrm{sign} : \mathscr{D}_{\mathrm{score}} \to
\mathscr{D}_{\mathrm{class}}$ lifting $f \mapsto \mathrm{sign}(f)$ modulo $P_X|_{\{\eta \neq
1/2\}}$-a.e. equality (`\label{subsec:margin-collapse}`, line 659). -/
noncomputable def signReadout {𝒳 : Type*} [MeasurableSpace 𝒳] (P_X : Measure 𝒳) (η : 𝒳 → ℝ) :
    DecisionRuleAE P_X ℝ → DecisionRuleAE (signReadoutMeasure P_X η) BinaryLabel :=
  fun d ↦ Quotient.liftOn d
    (fun f ↦ (f.comp signMap measurable_signMap).toAE (signReadoutMeasure P_X η))
    fun f₁ f₂ h ↦ by
      rw [DecisionRule.toAE_eq_iff]
      have hae : (f₁ : 𝒳 → ℝ) =ᵐ[signReadoutMeasure P_X η] f₂ :=
        (DecisionRule.aeSetoid_iff.mp h).filter_mono
          (MeasureTheory.ae_mono (signReadoutMeasure_le P_X η))
      filter_upwards [hae] with x hx; simp [hx]

@[simp]
theorem signReadout_toAE {𝒳 : Type*} [MeasurableSpace 𝒳]
    (P_X : Measure 𝒳) (η : 𝒳 → ℝ) (f : DecisionRule 𝒳 ℝ) :
    signReadout P_X η (f.toAE P_X) =
      (f.comp signMap measurable_signMap).toAE (signReadoutMeasure P_X η) := by
  rw [DecisionRule.toAE_def]
  unfold signReadout
  rfl

/-- Classifier-level optimality operator $\mathcal{O}_{\mathrm{class}} := \mathrm{sign} \circ
\mathcal{O}_{\mathrm{score}}$ (`\label{subsec:margin-collapse}`, line 659). -/
noncomputable def classBayesOptimality {𝒳 : Type*} [MeasurableSpace 𝒳]
    (P_X : Measure 𝒳) (η : 𝒳 → ℝ) :
    OptimalityOperator (Loss BinaryLabel ℝ)
      (DecisionRuleAE (signReadoutMeasure P_X η) BinaryLabel) :=
  readoutOp (signReadout P_X η) (scoreBayesOptimality P_X η)

theorem classBayesOptimality_def {𝒳 : Type*} [MeasurableSpace 𝒳]
    (P_X : Measure 𝒳) (η : 𝒳 → ℝ) :
    classBayesOptimality P_X η = readoutOp (signReadout P_X η) (scoreBayesOptimality P_X η) := by
  unfold classBayesOptimality; rfl

@[simp]
theorem classBayesOptimality_apply {𝒳 : Type*} [MeasurableSpace 𝒳]
    (P_X : Measure 𝒳) (η : 𝒳 → ℝ) (L : Loss BinaryLabel ℝ) :
    classBayesOptimality P_X η L = signReadout P_X η '' scoreBayesOptimality P_X η L := by
  rw [classBayesOptimality_def, readoutOp_apply]

/-- The Bayes binary classifier $\mathrm{sign}(\eta(x) - 1/2)$ (`\label{prop:readouts}`). -/
noncomputable def bayesClassifierRule {𝒳 : Type*} [MeasurableSpace 𝒳]
    (η : 𝒳 → ℝ) (hη : Measurable η) : DecisionRule 𝒳 BinaryLabel where
  toFun x := if 1 / 2 ≤ η x then .pos else .neg
  measurable_toFun :=
    Measurable.ite (measurableSet_Ici.preimage hη) measurable_const measurable_const

@[simp]
theorem bayesClassifierRule_apply {𝒳 : Type*} [MeasurableSpace 𝒳]
    (η : 𝒳 → ℝ) (hη : Measurable η) (x : 𝒳) :
    bayesClassifierRule η hη x = if 1 / 2 ≤ η x then .pos else .neg := by
  unfold bayesClassifierRule; rfl

section Proposition6

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P_X : Measure 𝒳} {η : 𝒳 → ℝ}

theorem probDecodeOptimality_eq_singleton (hηm : Measurable η)
    (hη : ∀ᵐ x ∂P_X, η x ∈ Set.Ioo (0 : ℝ) 1)
    {L : Loss BinaryLabel ℝ} (hL : L ∈ RegularMarginLossSpace) :
    probDecodeOptimality P_X η L = {(⟨η, hηm⟩ : DecisionRule 𝒳 ℝ).toAE P_X} := by
  have hφ := IsRegularMarginLoss.of_mem hL
  ext d'
  rw [probDecodeOptimality_mem_regular P_X η hφ, Set.mem_singleton_iff,
    scoreBayesOptimality_eq_singleton_of_mem hηm hη hL]
  constructor
  · rintro ⟨d, hd, rfl⟩
    rw [Set.mem_singleton_iff.mp hd, DecisionRuleAE.comp_toAE, DecisionRule.toAE_eq_iff]
    filter_upwards [hη] with x hx
    simp [probDecode_bayesScoreFn hφ hx]
  · rintro rfl
    refine ⟨(bayesScoreRule (fun t ↦ L .pos t) hφ η hηm).toAE P_X, Set.mem_singleton _, ?_⟩
    rw [DecisionRuleAE.comp_toAE, DecisionRule.toAE_eq_iff]
    filter_upwards [hη] with x hx
    simp [probDecode_bayesScoreFn hφ hx]

theorem classBayesOptimality_eq_singleton (hηm : Measurable η)
    (hη : ∀ᵐ x ∂P_X, η x ∈ Set.Ioo (0 : ℝ) 1)
    {L : Loss BinaryLabel ℝ} (hL : L ∈ CalibratedMarginLossSpace) :
    classBayesOptimality P_X η L =
      {(bayesClassifierRule η hηm).toAE (signReadoutMeasure P_X η)} := by
  have hφ := IsConvexCalibratedMarginLoss.of_mem hL
  have hL_eq := eq_marginLoss_of_mem_calibratedMarginLossSpace hL
  ext d'
  rw [classBayesOptimality_apply, Set.mem_singleton_iff]
  constructor
  · rintro ⟨d, hd, rfl⟩
    induction d using DecisionRuleAE.inductionOn with
    | _ f =>
      rw [hL_eq, toAE_mem_scoreBayesOptimality_marginLoss_iff hη hφ.continuous hφ.nonneg] at hd
      rw [signReadout_toAE, DecisionRule.toAE_eq_iff, signReadoutMeasure_def]
      have hm_ne : MeasurableSet {x : 𝒳 | η x ≠ 1 / 2} :=
        (hηm (measurableSet_singleton (1 / 2 : ℝ))).compl
      rw [Filter.EventuallyEq, ae_restrict_iff' hm_ne]
      filter_upwards [hη, hd] with x hx hmin hx_ne
      simp only [DecisionRule.comp_apply, bayesClassifierRule_apply, signMap_def]
      rcases lt_or_gt_of_ne hx_ne with hlt | hgt
      · have hf : f x < 0 := (isMinOn_condMarginRisk_sign_off_half hφ hx hmin).2 hlt
        split_ifs <;> first | rfl | exfalso; linarith
      · have hf : 0 < f x := (isMinOn_condMarginRisk_sign_off_half hφ hx hmin).1 hgt
        split_ifs <;> first | rfl | exfalso; linarith
  · rintro rfl
    refine ⟨(calibratedBayesScoreRule (fun t ↦ L .pos t) η hηm).toAE P_X, ?_, ?_⟩
    · have hmem := calibratedBayesScoreRule_mem_scoreBayesOptimality hηm hη hφ
      rwa [← hL_eq] at hmem
    · rw [signReadout_toAE, DecisionRule.toAE_eq_iff, signReadoutMeasure_def]
      have hm_ne : MeasurableSet {x : 𝒳 | η x ≠ 1 / 2} :=
        (hηm (measurableSet_singleton (1 / 2 : ℝ))).compl
      rw [Filter.EventuallyEq, ae_restrict_iff' hm_ne]
      filter_upwards [hη] with x hx hx_ne
      simp only [DecisionRule.comp_apply, calibratedBayesScoreRule_apply,
        bayesClassifierRule_apply, signMap_def]
      rcases lt_or_gt_of_ne hx_ne with hlt | hgt
      · have hf := (calibratedBayesScoreFn_sign_off_half hφ hx).2 hlt
        split_ifs <;> first | rfl | exfalso; linarith
      · have hf := (calibratedBayesScoreFn_sign_off_half hφ hx).1 hgt
        split_ifs <;> first | rfl | exfalso; linarith

/-- **Proposition 6 (Score, probability and classifier, `\label{prop:readouts}`)**:
assuming $\eta(X) \in (0, 1)$ $P_X$-a.s.,
(i) under Assumption 2 (`IsRichClassProb`), $\mathscr{L}_{\mathrm{m}}$ is partitioned by $H_\phi$
under $\mathcal{O}_{\mathrm{score}}$ (`thm_margin_invariants`);
(ii) $\mathcal{O}_{\mathrm{prob}}(L_\phi) = \{\eta\}$ for every $L_\phi \in
\mathscr{L}_{\mathrm{m}}$,
collapsing $\mathscr{L}_{\mathrm{m}}$ to a single compatibility component; and
(iii) $\mathcal{O}_{\mathrm{class}}(L_\phi) = \{\mathrm{sign}(\eta - 1/2)\}$ for every
$L_\phi \in \mathscr{L}_{\mathrm{cal}}$, collapsing $\mathscr{L}_{\mathrm{cal}}$ to a single
compatibility component into which every score-level component of $\mathscr{L}_{\mathrm{m}}$
merges by Proposition 5(ii) (`componentSet_subset_readout`). -/
theorem prop_margin_readouts (hηm : Measurable η)
    (hη : ∀ᵐ x ∂P_X, η x ∈ Set.Ioo (0 : ℝ) 1) :
    (IsRichClassProb P_X η →
      IsTotalExclusivityPartition (scoreBayesOptimality P_X η) RegularMarginLossSpace
        (fun lam : lossMarginInvariant '' RegularMarginLossSpace ↦ MarginEquivClass lam.1) ∧
      IsRealizableExclusivityPartition (scoreBayesOptimality P_X η) RegularMarginLossSpace
        (fun lam : lossMarginInvariant '' RegularMarginLossSpace ↦ MarginEquivClass lam.1)) ∧
    ((∀ L ∈ RegularMarginLossSpace,
        probDecodeOptimality P_X η L = {(⟨η, hηm⟩ : DecisionRule 𝒳 ℝ).toAE P_X}) ∧
      Subsingleton (compatibilityGraph (probDecodeOptimality P_X η)
        RegularMarginLossSpace).ConnectedComponent) ∧
    ((∀ L ∈ CalibratedMarginLossSpace,
        classBayesOptimality P_X η L =
          {(bayesClassifierRule η hηm).toAE (signReadoutMeasure P_X η)}) ∧
      Subsingleton (compatibilityGraph (classBayesOptimality P_X η)
        CalibratedMarginLossSpace).ConnectedComponent ∧
      (∀ c₁ : (compatibilityGraph (scoreBayesOptimality P_X η)
          RegularMarginLossSpace).ConnectedComponent,
        ∃ c₂ : (compatibilityGraph (classBayesOptimality P_X η)
          RegularMarginLossSpace).ConnectedComponent,
          componentSet (scoreBayesOptimality P_X η) RegularMarginLossSpace c₁ ⊆
            componentSet (classBayesOptimality P_X η) RegularMarginLossSpace c₂) ∧
      Subsingleton (compatibilityGraph (classBayesOptimality P_X η)
        RegularMarginLossSpace).ConnectedComponent) := by
  have hprob_sing : ∀ L ∈ RegularMarginLossSpace,
      probDecodeOptimality P_X η L = {(⟨η, hηm⟩ : DecisionRule 𝒳 ℝ).toAE P_X} :=
    fun _ hL ↦ probDecodeOptimality_eq_singleton hηm hη hL
  have hclass_sing : ∀ L ∈ CalibratedMarginLossSpace,
      classBayesOptimality P_X η L =
        {(bayesClassifierRule η hηm).toAE (signReadoutMeasure P_X η)} :=
    fun _ hL ↦ classBayesOptimality_eq_singleton hηm hη hL
  have hprob_reach := (compatibilityComponents_eq_fibres_of_singleton
    (fun L hL ↦ ⟨_, hprob_sing L hL⟩)).1
  have hclass_reach := (compatibilityComponents_eq_fibres_of_singleton
    (fun L hL ↦ ⟨_, hclass_sing L hL⟩)).1
  have hreg_reach := (compatibilityComponents_eq_fibres_of_singleton
    (fun L hL ↦ ⟨_, hclass_sing L
      (regularMarginLossSpace_subset_calibratedMarginLossSpace hL)⟩)).1
  refine ⟨fun hRich ↦ ⟨(thm_margin_invariants hRich).2.2.1, (thm_margin_invariants hRich).2.2.2.1⟩,
    ⟨hprob_sing, ⟨fun c₁ c₂ ↦ ?_⟩⟩,
    ⟨hclass_sing, ⟨fun c₁ c₂ ↦ ?_⟩,
      fun c₁ ↦ componentSet_subset_readout (signReadout P_X η)
        (scoreBayesOptimality P_X η) RegularMarginLossSpace c₁,
      ⟨fun c₁ c₂ ↦ ?_⟩⟩⟩
  · induction c₁ using SimpleGraph.ConnectedComponent.ind with
    | _ u =>
      induction c₂ using SimpleGraph.ConnectedComponent.ind with
      | _ v =>
        exact SimpleGraph.ConnectedComponent.sound
          ((hprob_reach u v).mpr (by rw [hprob_sing u.1 u.2, hprob_sing v.1 v.2]))
  · induction c₁ using SimpleGraph.ConnectedComponent.ind with
    | _ u =>
      induction c₂ using SimpleGraph.ConnectedComponent.ind with
      | _ v =>
        exact SimpleGraph.ConnectedComponent.sound
          ((hclass_reach u v).mpr (by rw [hclass_sing u.1 u.2, hclass_sing v.1 v.2]))
  · induction c₁ using SimpleGraph.ConnectedComponent.ind with
    | _ u =>
      induction c₂ using SimpleGraph.ConnectedComponent.ind with
      | _ v =>
        exact SimpleGraph.ConnectedComponent.sound ((hreg_reach u v).mpr (by
          rw [hclass_sing u.1 (regularMarginLossSpace_subset_calibratedMarginLossSpace u.2),
            hclass_sing v.1 (regularMarginLossSpace_subset_calibratedMarginLossSpace v.2)]))

end Proposition6

/-! ### Standard calibrated margin losses and unconditional witness
(`\label{subsec:margin-collapse}`, lines 657, 698) -/

/-- Hinge loss `Optimization.hingeLoss` is convex and classification-calibrated. -/
theorem isConvexCalibratedMarginLoss_hingeLoss :
    IsConvexCalibratedMarginLoss Optimization.hingeLoss := by
  have hderiv0 : HasDerivAt Optimization.hingeLoss (-1) 0 := by
    have hlin : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) 0 :=
      (hasDerivAt_id' (0 : ℝ)).const_sub 1
    refine hlin.congr_of_eventuallyEq ?_
    filter_upwards [eventually_lt_nhds (zero_lt_one' ℝ)] with t ht
    exact Optimization.hingeLoss_of_le_one ht.le
  exact isConvexCalibratedMarginLoss_iff.mpr
    ⟨Optimization.hingeLoss_nonneg, Optimization.convexOn_hingeLoss,
      (isClassificationCalibrated_iff_deriv_neg Optimization.hingeLoss_nonneg
        Optimization.convexOn_hingeLoss).mpr ⟨hderiv0.differentiableAt, by
          rw [hderiv0.deriv]; norm_num⟩⟩

/-- Hinge margin loss $L_{\mathrm{hinge}}(y, t) = \max(0, 1 - yt)$ in
$\mathscr{L}_{\mathrm{cal}}$. -/
noncomputable def hingeMarginLoss : Loss BinaryLabel ℝ :=
  marginLoss Optimization.hingeLoss Optimization.continuous_hingeLoss
    Optimization.hingeLoss_nonneg

theorem hingeMarginLoss_mem_calibratedMarginLossSpace :
    hingeMarginLoss ∈ CalibratedMarginLossSpace :=
  marginLoss_mem_calibratedMarginLossSpace isConvexCalibratedMarginLoss_hingeLoss

/-- Logistic margin loss $\phi_\lambda(t) = \log(1 + e^{-\lambda t})$ ($\lambda > 0$) is convex
and classification-calibrated. -/
theorem isConvexCalibratedMarginLoss_logisticLoss {lam : ℝ} (hlam : 0 < lam) :
    IsConvexCalibratedMarginLoss (logisticLoss lam) :=
  (isRegularMarginLoss_logisticLoss hlam).isConvexCalibratedMarginLoss

theorem logisticMarginLoss_mem_calibratedMarginLossSpace {lam : ℝ} (hlam : 0 < lam) :
    logisticMarginLoss lam hlam ∈ CalibratedMarginLossSpace :=
  regularMarginLossSpace_subset_calibratedMarginLossSpace
    (logisticMarginLoss_mem_regularMarginLossSpace hlam)

/-- Exponential margin loss $t \mapsto e^{-\lambda t}$ ($\lambda > 0$) is convex and
classification-calibrated. -/
theorem isConvexCalibratedMarginLoss_exp {lam : ℝ} (hlam : 0 < lam) :
    IsConvexCalibratedMarginLoss (fun t : ℝ ↦ Real.exp (-lam * t)) := by
  let φ : ℝ → ℝ := fun t ↦ Real.exp (-lam * t)
  have hnn : ∀ t : ℝ, 0 ≤ φ t := fun t ↦ Real.exp_nonneg _
  have hcvx : ConvexOn ℝ Set.univ φ := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    have harg : -lam * (a • x + b • y) = a • (-lam * x) + b • (-lam * y) := by
      simp only [smul_eq_mul]; ring
    change Real.exp (-lam * (a • x + b • y)) ≤ a • Real.exp (-lam * x) + b • Real.exp (-lam * y)
    rw [harg]
    exact convexOn_exp.2 trivial trivial ha hb hab
  have hd : HasDerivAt φ (-lam) 0 := by
    have hlin : HasDerivAt (fun t : ℝ ↦ -lam * t) (-lam) 0 := by
      simpa only [mul_one] using (hasDerivAt_id' (0 : ℝ)).const_mul (-lam)
    simpa [φ] using hlin.exp.congr_deriv (by simp)
  exact isConvexCalibratedMarginLoss_iff.mpr ⟨hnn, hcvx,
    (isClassificationCalibrated_iff_deriv_neg hnn hcvx).mpr ⟨hd.differentiableAt, by
      rw [hd.deriv]; exact neg_lt_zero.mpr hlam⟩⟩

/-- Exponential margin loss $L_{\exp,\lambda}(y, t) = e^{-\lambda y t}$ ($\lambda > 0$) in
$\mathscr{L}_{\mathrm{cal}}$. -/
noncomputable def expMarginLoss (lam : ℝ) : Loss BinaryLabel ℝ :=
  marginLoss (fun t : ℝ ↦ Real.exp (-lam * t))
    (Real.continuous_exp.comp (continuous_const.mul continuous_id))
    (fun _ ↦ Real.exp_nonneg _)

theorem expMarginLoss_mem_calibratedMarginLossSpace {lam : ℝ} (hlam : 0 < lam) :
    expMarginLoss lam ∈ CalibratedMarginLossSpace :=
  marginLoss_mem_calibratedMarginLossSpace (isConvexCalibratedMarginLoss_exp hlam)

/-- Squared margin loss $t \mapsto (1 - t)^2$ is convex and classification-calibrated. -/
theorem isConvexCalibratedMarginLoss_sq :
    IsConvexCalibratedMarginLoss (fun t : ℝ ↦ (1 - t) ^ 2) := by
  let φ : ℝ → ℝ := fun t ↦ (1 - t) ^ 2
  have hnn : ∀ t : ℝ, 0 ≤ φ t := fun t ↦ sq_nonneg _
  have hcvx : ConvexOn ℝ Set.univ φ := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    have harg : 1 - (a • x + b • y) = a • (1 - x) + b • (1 - y) := by
      simp only [smul_eq_mul] at *; linear_combination -hab
    change (1 - (a • x + b • y)) ^ 2 ≤ a • (1 - x) ^ 2 + b • (1 - y) ^ 2
    rw [harg]
    exact (Even.convexOn_pow (by decide : Even 2)).2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab
  have hd : HasDerivAt φ (-2) 0 := by
    have hlin : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) 0 :=
      (hasDerivAt_id' (0 : ℝ)).const_sub 1
    simpa [φ] using (hlin.fun_pow 2).congr_deriv (by ring)
  exact isConvexCalibratedMarginLoss_iff.mpr ⟨hnn, hcvx,
    (isClassificationCalibrated_iff_deriv_neg hnn hcvx).mpr ⟨hd.differentiableAt, by
      rw [hd.deriv]; norm_num⟩⟩

/-- Squared margin loss $L_{\mathrm{sq}}(y, t) = (1 - y t)^2$ in $\mathscr{L}_{\mathrm{cal}}$. -/
noncomputable def sqMarginLoss : Loss BinaryLabel ℝ :=
  marginLoss (fun t : ℝ ↦ (1 - t) ^ 2)
    ((continuous_const.sub continuous_id).pow 2) (fun _ ↦ sq_nonneg _)

theorem sqMarginLoss_mem_calibratedMarginLossSpace :
    sqMarginLoss ∈ CalibratedMarginLossSpace :=
  marginLoss_mem_calibratedMarginLossSpace isConvexCalibratedMarginLoss_sq

/-- Unconditional non-vacuity witness for Proposition 6 (`prop_margin_readouts`) on
`volume.restrict (Set.Ioo (0 : ℝ) 1)` with $\eta = \mathrm{id}$: `logisticMarginLoss 1` and
`logisticMarginLoss 2` separate under `scoreBayesOptimality`, collapse to $\{\eta\}$ under
`probDecodeOptimality`, and collapse along with `hingeMarginLoss`, `expMarginLoss 1`, and
`sqMarginLoss` to $\{\mathrm{sign}(\eta - 1/2)\}$ under `classBayesOptimality`. -/
theorem exists_margin_readout_collapse_witness :
    ∃ (P_X : Measure ℝ) (η : ℝ → ℝ) (L₁ L₂ : Loss BinaryLabel ℝ),
      IsProbabilityMeasure P_X ∧ IsRichClassProb P_X η ∧
      L₁ ∈ RegularMarginLossSpace ∧ L₂ ∈ RegularMarginLossSpace ∧
      Disjoint (scoreBayesOptimality P_X η L₁) (scoreBayesOptimality P_X η L₂) ∧
      probDecodeOptimality P_X η L₁ = probDecodeOptimality P_X η L₂ ∧
      IsCompatible (probDecodeOptimality P_X η) L₁ L₂ ∧
      Subsingleton (compatibilityGraph (probDecodeOptimality P_X η)
        RegularMarginLossSpace).ConnectedComponent ∧
      hingeMarginLoss ∈ CalibratedMarginLossSpace ∧
      expMarginLoss 1 ∈ CalibratedMarginLossSpace ∧
      sqMarginLoss ∈ CalibratedMarginLossSpace ∧
      classBayesOptimality P_X η L₁ = classBayesOptimality P_X η L₂ ∧
      classBayesOptimality P_X η L₁ = classBayesOptimality P_X η hingeMarginLoss ∧
      classBayesOptimality P_X η L₁ = classBayesOptimality P_X η (expMarginLoss 1) ∧
      classBayesOptimality P_X η L₁ = classBayesOptimality P_X η sqMarginLoss ∧
      IsCompatible (classBayesOptimality P_X η) L₁ hingeMarginLoss ∧
      IsCompatible (classBayesOptimality P_X η) L₁ (expMarginLoss 1) ∧
      IsCompatible (classBayesOptimality P_X η) L₁ sqMarginLoss ∧
      Subsingleton (compatibilityGraph (classBayesOptimality P_X η)
        CalibratedMarginLossSpace).ConnectedComponent := by
  let P_X : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)
  let L₁ := logisticMarginLoss 1 zero_lt_one
  let L₂ := logisticMarginLoss 2 two_pos
  have hL₁ : L₁ ∈ RegularMarginLossSpace :=
    logisticMarginLoss_mem_regularMarginLossSpace zero_lt_one
  have hL₂ : L₂ ∈ RegularMarginLossSpace := logisticMarginLoss_mem_regularMarginLossSpace two_pos
  have hRich : IsRichClassProb P_X id := isRichClassProb_volume_Ioo
  have hne : lossMarginInvariant L₁ ≠ lossMarginInvariant L₂ :=
    (constant_eta_margin_collapse_counterexample P_X).2.2.2.2.1
  have hProp := prop_margin_readouts hRich.measurable hRich.ae_mem_Ioo
  have hprob12 : probDecodeOptimality P_X id L₁ = probDecodeOptimality P_X id L₂ := by
    rw [hProp.2.1.1 L₁ hL₁, hProp.2.1.1 L₂ hL₂]
  have hprob_comp : IsCompatible (probDecodeOptimality P_X id) L₁ L₂ := by
    rw [isCompatible_iff, hprob12, hProp.2.1.1 L₂ hL₂, Set.inter_self]
    exact Set.singleton_nonempty _
  have hL₁_cal : L₁ ∈ CalibratedMarginLossSpace :=
    regularMarginLossSpace_subset_calibratedMarginLossSpace hL₁
  have hL₂_cal : L₂ ∈ CalibratedMarginLossSpace :=
    regularMarginLossSpace_subset_calibratedMarginLossSpace hL₂
  have hexp_cal : expMarginLoss 1 ∈ CalibratedMarginLossSpace :=
    expMarginLoss_mem_calibratedMarginLossSpace zero_lt_one
  have hclass12 : classBayesOptimality P_X id L₁ = classBayesOptimality P_X id L₂ := by
    rw [hProp.2.2.1 L₁ hL₁_cal, hProp.2.2.1 L₂ hL₂_cal]
  have hclass1h : classBayesOptimality P_X id L₁ = classBayesOptimality P_X id hingeMarginLoss := by
    rw [hProp.2.2.1 L₁ hL₁_cal, hProp.2.2.1 _ hingeMarginLoss_mem_calibratedMarginLossSpace]
  have hclass1e : classBayesOptimality P_X id L₁ =
    classBayesOptimality P_X id (expMarginLoss 1) := by
    rw [hProp.2.2.1 L₁ hL₁_cal, hProp.2.2.1 _ hexp_cal]
  have hclass1s : classBayesOptimality P_X id L₁ = classBayesOptimality P_X id sqMarginLoss := by
    rw [hProp.2.2.1 L₁ hL₁_cal, hProp.2.2.1 _ sqMarginLoss_mem_calibratedMarginLossSpace]
  have hcomp1h : IsCompatible (classBayesOptimality P_X id) L₁ hingeMarginLoss := by
    rw [isCompatible_iff, hclass1h, hProp.2.2.1 _ hingeMarginLoss_mem_calibratedMarginLossSpace,
      Set.inter_self]
    exact Set.singleton_nonempty _
  have hcomp1e : IsCompatible (classBayesOptimality P_X id) L₁ (expMarginLoss 1) := by
    rw [isCompatible_iff, hclass1e, hProp.2.2.1 _ hexp_cal, Set.inter_self]
    exact Set.singleton_nonempty _
  have hcomp1s : IsCompatible (classBayesOptimality P_X id) L₁ sqMarginLoss := by
    rw [isCompatible_iff, hclass1s, hProp.2.2.1 _ sqMarginLoss_mem_calibratedMarginLossSpace,
      Set.inter_self]
    exact Set.singleton_nonempty _
  exact ⟨P_X, id, L₁, L₂, isProbabilityMeasure_volume_Ioo, hRich, hL₁, hL₂,
    (thm_margin_invariants hRich).2.1 L₁ hL₁ L₂ hL₂ hne,
    hprob12, hprob_comp, hProp.2.1.2,
    hingeMarginLoss_mem_calibratedMarginLossSpace, hexp_cal,
    sqMarginLoss_mem_calibratedMarginLossSpace,
    hclass12, hclass1h, hclass1e, hclass1s, hcomp1h, hcomp1e, hcomp1s, hProp.2.2.2.1⟩

end Papers.arxiv_2507_12447
