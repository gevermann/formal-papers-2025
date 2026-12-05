/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria P. Fernando, S. M. Mallikarjunaiah,
   "An \textsf{AT1} phase-field framework for quasi-static anti-plane shear fracture: Unifying
   $\xi$-based adaptivity and nonlinear strain energy density function", arXiv:2506.23249 (v1),
   https://arxiv.org/abs/2506.23249. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_23249.QuasiStaticEvolution
public import TauCeti.Analysis.Sobolev.W1p.ChainRule

import Mathlib.Analysis.Convex.Deriv

/-!
# Maximum Principle, Elastic Threshold, and Crack Irreversibility

Formalization of the phase-field truncation bounds and maximum principle (Proposition
`\label{eq:max_principle}`, lines 417–426), the `AT1` elastic threshold theorem (Section 4,
line 559), and the crack-irreversibility formulations (`\eqref{crack-irr-1}`–`\eqref{crack-irr-2}`,
lines 428–444) of Fernando and Mallikarjunaiah (`arXiv:2506.23249v1`,
`P2-MPF-SMM.tex`).

## Main declarations

- **Truncation, elastic threshold & maximum principle (`\label{eq:max_principle}`, line 559)**:
  `constXiTotalEnergyEN_posPart_le`, `constXiTotalEnergyEN_posPart_lt_of_neg_measure`,
  `constXiTotalEnergyEN_posPart_lt_of_beta_pos`, `minOne`, `value_minOne_ae`,
  `gradient_minOne_ae`, `degrad_min_one_le`, `constXiTotalEnergyEN_minOne_le`,
  `constXiTotalEnergyEN_const_one_le_of_grad_bound`, `isFormulation1Step_nonneg_ae`,
  `formulation1_maximum_principle`.
- **Crack irreversibility & non-vacuity (`\eqref{crack-irr-1}`–`\eqref{crack-irr-2}`)**:
  `crackThresholdSet`, `crackThresholdSet_const_one_null`, `crackThresholdSet_ae_mono`,
  `formulation1_ae_antitone`, `antitone_of_time_deriv_nonpos`, `IsThresholdIrreversible`,
  `IsThresholdIrreversible.crackThresholdSet_ae_mono`,
  `not_isThresholdIrreversible_of_ae_antitone_unitSquareOpen`,
  `exists_formulation1Sequence_zero_unitSquareOpen`,
  `exists_nonconst_formulation1InitStep_unitSquareOpen`,
  `exists_nonconst_formulation1Sequence_unitSquareOpen`.

## Source correspondence

Read against `P2-MPF-SMM.tex`:
- `\label{eq:max_principle}` (lines 417–423): `constXiTotalEnergyEN_posPart_le`,
  `constXiTotalEnergyEN_posPart_lt_of_neg_measure`, `constXiTotalEnergyEN_posPart_lt_of_beta_pos`,
  `minOne`, `constXiTotalEnergyEN_minOne_le`, `isFormulation1Step_nonneg_ae`,
  `formulation1_maximum_principle`.
- Section 4 elastic-limit property of `AT1` (line 559):
  `constXiTotalEnergyEN_const_one_le_of_grad_bound` and the multi-step non-constant evolution
  witness `exists_nonconst_formulation1Sequence_unitSquareOpen`.
- `\eqref{crack-irr-1}`–`\eqref{crack-irr-2}` (lines 428–443): `crackThresholdSet`,
  `crackThresholdSet_const_one_null`, `crackThresholdSet_ae_mono`, `formulation1_ae_antitone`,
  `antitone_of_time_deriv_nonpos`, `IsThresholdIrreversible`,
  `IsThresholdIrreversible.crackThresholdSet_ae_mono`,
  `not_isThresholdIrreversible_of_ae_antitone_unitSquareOpen`.
-/

namespace Papers.arxiv_2506_23249

@[expose] public section

open MeasureTheory Set TopologicalSpace Filter
open scoped Distributions ENNReal InnerProductSpace NNReal Topology

/-- The open unit square has finite Lebesgue measure. -/
local instance instIsFiniteMeasureUnitSquareOpenMaxPrinciple :
    IsFiniteMeasure (volume.restrict (unitSquareOpen : Set PlanarE2)) :=
  ⟨by rw [Measure.restrict_apply_univ, volume_unitSquareOpen_eq_one]; exact ENNReal.one_lt_top⟩

private lemma value_const_ae {Ω : Opens PlanarE2}
    [IsFiniteMeasure (volume.restrict (Ω : Set PlanarE2))] (c : ℝ) :
    (TauCeti.W1p.value (TauCeti.W1p.const c : H1Space Ω) : PlanarE2 → ℝ) =ᵐ[volume.restrict
      (Ω : Set PlanarE2)] fun _ ↦ c := by
  rw [TauCeti.W1p.value_const]; exact Lp.coeFn_const 2 _ c

private lemma ae_unitSquareOpen_neBot :
    (ae (volume.restrict (unitSquareOpen : Set PlanarE2))).NeBot :=
  ae_neBot.2 fun h0 ↦ by
    have h1 : volume.restrict (unitSquareOpen : Set PlanarE2) Set.univ = 0 := by rw [h0]; rfl
    rw [Measure.restrict_apply_univ, volume_unitSquareOpen_eq_one] at h1
    exact one_ne_zero h1

/-! ### Truncation, Elastic Threshold, and the Maximum Principle -/

section MaximumPrinciple

private lemma regElasticEnergyEN_posPart_le {Ω : Opens PlanarE2} {μ α β κ : ℝ} (hμ : 0 ≤ μ)
    (hα : 0 < α) (hβ : 0 ≤ β) (hκ₀ : 0 ≤ κ) (hκ₁ : κ ≤ 1) (Φ φ : H1Space Ω) :
    regElasticEnergyEN μ α β κ Φ (TauCeti.W1p.posPart (p := 2) ENNReal.ofNat_ne_top φ) ≤
      regElasticEnergyEN μ α β κ Φ φ := by
  rw [regElasticEnergyEN_def, regElasticEnergyEN_def]
  refine lintegral_mono_ae ?_
  filter_upwards [Lp.coeFn_posPart (TauCeti.W1p.value φ)] with x hx
  rw [TauCeti.W1p.value_posPart, hx]
  exact ENNReal.ofReal_le_ofReal (regElasticIntegrand_max_zero_le hμ hα hβ hκ₀ hκ₁ _ _)

private lemma at1SurfaceEnergyEN_posPart_ae_le {Ω : Opens PlanarE2} {cw xi : ℝ} (hcw : 0 < cw)
    (hxi : 0 < xi) (φ : H1Space Ω) :
    (fun x ↦ ENNReal.ofReal ((1 / cw) *
      ((1 - TauCeti.W1p.value (TauCeti.W1p.posPart (p := 2) ENNReal.ofNat_ne_top φ) x) / xi +
        xi * ‖TauCeti.W1p.gradient
          (TauCeti.W1p.posPart (p := 2) ENNReal.ofNat_ne_top φ) x‖ ^ 2))) ≤ᵐ[
      volume.restrict (Ω : Set PlanarE2)]
    fun x ↦ ENNReal.ofReal ((1 / cw) *
      ((1 - TauCeti.W1p.value φ x) / xi + xi * ‖TauCeti.W1p.gradient φ x‖ ^ 2)) := by
  filter_upwards [Lp.coeFn_posPart (TauCeti.W1p.value φ),
    TauCeti.W1p.gradient_posPart_ae (p := 2) ENNReal.ofNat_ne_top φ] with x hx hg
  rw [TauCeti.W1p.value_posPart, hx, hg]
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (by positivity))
  by_cases hpos : 0 < TauCeti.W1p.value φ x
  · rw [max_eq_left hpos.le, Set.indicator_of_mem hpos]
  · rw [max_eq_right (not_lt.1 hpos), Set.indicator_of_notMem hpos, norm_zero,
      zero_pow two_ne_zero, mul_zero, add_zero, sub_zero]
    exact le_add_of_le_of_nonneg (div_le_div_of_nonneg_right (by linarith [not_lt.1 hpos]) hxi.le)
      (mul_nonneg hxi.le (sq_nonneg _))

/-- Positive-part truncation `φ⁺` never increases `constXiTotalEnergyEN`. -/
theorem constXiTotalEnergyEN_posPart_le {Ω : Opens PlanarE2} {μ α β κ : ℝ} (Gc : ℝ) {cw xi : ℝ}
    (hμ : 0 ≤ μ) (hα : 0 < α) (hβ : 0 ≤ β) (hκ₀ : 0 ≤ κ) (hκ₁ : κ ≤ 1)
    (hcw : 0 < cw) (hxi : 0 < xi) (Φ φ : H1Space Ω) :
    constXiTotalEnergyEN μ α β κ Gc cw xi Φ
        (TauCeti.W1p.posPart (p := 2) ENNReal.ofNat_ne_top φ) ≤
      constXiTotalEnergyEN μ α β κ Gc cw xi Φ φ := by
  rw [constXiTotalEnergyEN_def, constXiTotalEnergyEN_def]
  refine add_le_add (regElasticEnergyEN_posPart_le hμ hα hβ hκ₀ hκ₁ Φ φ)
    (mul_le_mul_of_nonneg_left ?_ zero_le)
  rw [at1SurfaceEnergyEN_def, at1SurfaceEnergyEN_def]
  exact lintegral_mono_ae (at1SurfaceEnergyEN_posPart_ae_le hcw hxi φ)

private lemma aemeasurable_at1SurfaceEN {Ω : Opens PlanarE2} (cw xi : ℝ) (φ : H1Space Ω) :
    AEMeasurable (fun x ↦ ENNReal.ofReal ((1 / cw) *
      ((1 - TauCeti.W1p.value φ x) / xi + xi * ‖TauCeti.W1p.gradient φ x‖ ^ 2)))
      (volume.restrict (Ω : Set PlanarE2)) := by
  have h1 := (Lp.aestronglyMeasurable (TauCeti.W1p.value φ)).aemeasurable
  have h2 := (Lp.aestronglyMeasurable (TauCeti.W1p.gradient φ)).aemeasurable.norm
  exact ENNReal.continuous_ofReal.measurable.comp_aemeasurable
    (aemeasurable_const.mul (((aemeasurable_const.sub h1).div_const xi).add
      (aemeasurable_const.mul (h2.pow_const 2))))

/-- Whenever `constXiTotalEnergyEN` is finite, `Gc > 0`, `cw > 0`, `xi > 0`, and `φ < 0` on a set
of positive measure in `Ω`, replacing `φ` by `φ⁺` strictly decreases `constXiTotalEnergyEN`. -/
theorem constXiTotalEnergyEN_posPart_lt_of_neg_measure {Ω : Opens PlanarE2}
    {μ α β κ Gc cw xi : ℝ} (hμ : 0 ≤ μ) (hα : 0 < α) (hβ : 0 ≤ β) (hκ₀ : 0 ≤ κ) (hκ₁ : κ ≤ 1)
    (hGc : 0 < Gc) (hcw : 0 < cw) (hxi : 0 < xi) {Φ φ : H1Space Ω}
    (hfin : constXiTotalEnergyEN μ α β κ Gc cw xi Φ φ ≠ ⊤)
    (hneg : volume.restrict (Ω : Set PlanarE2) {x | TauCeti.W1p.value φ x < 0} ≠ 0) :
    constXiTotalEnergyEN μ α β κ Gc cw xi Φ
        (TauCeti.W1p.posPart (p := 2) ENNReal.ofNat_ne_top φ) <
      constXiTotalEnergyEN μ α β κ Gc cw xi Φ φ := by
  let μΩ := volume.restrict (Ω : Set PlanarE2)
  let φPos := TauCeti.W1p.posPart (p := 2) ENNReal.ofNat_ne_top φ
  let h : PlanarE2 → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (max (-TauCeti.W1p.value φ x) 0 / (cw * xi))
  have hh_meas : AEMeasurable h μΩ :=
    (ENNReal.continuous_ofReal.comp
      ((continuous_neg.max continuous_const).div_const (cw * xi))).measurable.comp_aemeasurable
      (Lp.aestronglyMeasurable (TauCeti.W1p.value φ)).aemeasurable
  have hle_ae : (fun x ↦ ENNReal.ofReal ((1 / cw) * ((1 - TauCeti.W1p.value φPos x) / xi +
      xi * ‖TauCeti.W1p.gradient φPos x‖ ^ 2)) + h x) ≤ᵐ[μΩ]
      fun x ↦ ENNReal.ofReal ((1 / cw) *
        ((1 - TauCeti.W1p.value φ x) / xi + xi * ‖TauCeti.W1p.gradient φ x‖ ^ 2)) := by
    filter_upwards [Lp.coeFn_posPart (TauCeti.W1p.value φ),
      TauCeti.W1p.gradient_posPart_ae (p := 2) ENNReal.ofNat_ne_top φ,
      at1SurfaceEnergyEN_posPart_ae_le (Ω := Ω) hcw hxi φ] with x hx hg hfg
    rcases le_or_gt 0 (TauCeti.W1p.value φ x) with h0 | h0
    · have hh0 : h x = 0 := by
        dsimp only [h]; rw [max_eq_right (by linarith), zero_div, ENNReal.ofReal_zero]
      rw [hh0, add_zero]; exact hfg
    · have hfx : ENNReal.ofReal ((1 / cw) * ((1 - TauCeti.W1p.value φPos x) / xi +
          xi * ‖TauCeti.W1p.gradient φPos x‖ ^ 2)) = ENNReal.ofReal (1 / (cw * xi)) := by
        dsimp only [φPos]
        rw [TauCeti.W1p.value_posPart, hx, hg, max_eq_right h0.le,
          Set.indicator_of_notMem (not_lt.2 h0.le), norm_zero, zero_pow two_ne_zero, mul_zero,
          add_zero, sub_zero]
        congr 1; ring
      have hhx : h x = ENNReal.ofReal (-TauCeti.W1p.value φ x / (cw * xi)) := by
        dsimp only [h]; rw [max_eq_left (by linarith)]
      rw [hfx, hhx, ← ENNReal.ofReal_add (by positivity) (div_nonneg (by linarith) (by positivity))]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [show 1 / (cw * xi) + -TauCeti.W1p.value φ x / (cw * xi) =
        (1 / cw) * ((1 - TauCeti.W1p.value φ x) / xi) by ring]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (mul_nonneg hxi.le (sq_nonneg _)))
        (by positivity)
  have hh_pos : 0 < ∫⁻ x in (Ω : Set PlanarE2), h x := by
    refine pos_iff_ne_zero.2 fun h0 ↦ hneg ?_
    have hnn : ∀ᵐ x ∂μΩ, 0 ≤ TauCeti.W1p.value φ x := by
      filter_upwards [(lintegral_eq_zero_iff' hh_meas).1 h0] with x hx
      dsimp only [h] at hx; rw [Pi.zero_apply, ENNReal.ofReal_eq_zero] at hx
      by_contra hlt
      exact absurd hx (not_le_of_gt (div_pos (lt_max_iff.2 (Or.inl (by linarith)))
        (mul_pos hcw hxi)))
    exact measure_mono_null (fun x hx ↦ not_le.2 hx) (ae_iff.1 hnn)
  have hsum_le : at1SurfaceEnergyEN cw xi φPos + ∫⁻ x in (Ω : Set PlanarE2), h x ≤
      at1SurfaceEnergyEN cw xi φ := by
    rw [at1SurfaceEnergyEN_def, at1SurfaceEnergyEN_def,
      ← lintegral_add_left' (aemeasurable_at1SurfaceEN cw xi φPos)]
    exact lintegral_mono_ae hle_ae
  have hreg_ne : regElasticEnergyEN μ α β κ Φ φ ≠ ⊤ := by
    rw [constXiTotalEnergyEN_def] at hfin; exact (ENNReal.add_ne_top.1 hfin).1
  have hmul_ne : ENNReal.ofReal Gc * at1SurfaceEnergyEN cw xi φ ≠ ⊤ := by
    rw [constXiTotalEnergyEN_def] at hfin; exact (ENNReal.add_ne_top.1 hfin).2
  have hsurf_ne : at1SurfaceEnergyEN cw xi φ ≠ ⊤ := fun htop ↦
    hmul_ne (by rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.2 hGc).ne'])
  have hsurf_lt : at1SurfaceEnergyEN cw xi φPos < at1SurfaceEnergyEN cw xi φ :=
    (ENNReal.lt_add_right (ne_top_of_le_ne_top hsurf_ne (le_trans le_self_add hsum_le))
      hh_pos.ne').trans_le hsum_le
  have hfinal := ENNReal.add_lt_add_left hreg_ne
    (ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.2 hGc).ne' ENNReal.ofReal_ne_top hsurf_lt)
  rw [constXiTotalEnergyEN_def, constXiTotalEnergyEN_def]
  exact (add_le_add_left (regElasticEnergyEN_posPart_le hμ hα hβ hκ₀ hκ₁ Φ φ) _).trans_lt hfinal

/-- Strict energy decrease under positive-part truncation when `β > 0`, `volume Ω ≠ ⊤`, `φ ≤ 1`
a.e., and `φ < 0` on a set of positive measure in `Ω`. -/
theorem constXiTotalEnergyEN_posPart_lt_of_beta_pos {Ω : Opens PlanarE2}
    (hΩ : volume (Ω : Set PlanarE2) ≠ ⊤) {μ α β κ Gc cw xi : ℝ} (hμ : 0 ≤ μ) (hα : 0 < α)
    (hβ : 0 < β) (hκ₀ : 0 ≤ κ) (hκ₁ : κ ≤ 1) (hGc : 0 < Gc) (hcw : 0 < cw) (hxi : 0 < xi)
    {Φ φ : H1Space Ω}
    (hφ : ∀ᵐ x ∂volume.restrict (Ω : Set PlanarE2), TauCeti.W1p.value φ x ≤ 1)
    (hneg : volume.restrict (Ω : Set PlanarE2) {x | TauCeti.W1p.value φ x < 0} ≠ 0) :
    constXiTotalEnergyEN μ α β κ Gc cw xi Φ
        (TauCeti.W1p.posPart (p := 2) ENNReal.ofNat_ne_top φ) <
      constXiTotalEnergyEN μ α β κ Gc cw xi Φ φ := by
  have hfin : constXiTotalEnergyEN μ α β κ Gc cw xi Φ φ ≠ ⊤ := by
    rw [constXiTotalEnergyEN_eq_ofReal_of_beta_pos hΩ hμ hα hβ hκ₀ hκ₁ hGc.le hcw hxi hφ]
    exact ENNReal.ofReal_ne_top
  exact constXiTotalEnergyEN_posPart_lt_of_neg_measure hμ hα hβ.le hκ₀ hκ₁ hGc hcw hxi hfin hneg

/-- Upper Sobolev truncation `min(φ, 1) = const 1 - (const 1 - φ)⁺` in `H¹(Ω)`. -/
noncomputable def minOne (Ω : Opens PlanarE2)
    [IsFiniteMeasure (volume.restrict (Ω : Set PlanarE2))] (φ : H1Space Ω) : H1Space Ω :=
  TauCeti.W1p.const 1 -
    TauCeti.W1p.posPart (p := 2) ENNReal.ofNat_ne_top (TauCeti.W1p.const 1 - φ)

/-- Defining formula for `minOne`. -/
theorem minOne_def (Ω : Opens PlanarE2) [IsFiniteMeasure (volume.restrict (Ω : Set PlanarE2))]
    (φ : H1Space Ω) : minOne Ω φ = TauCeti.W1p.const 1 -
      TauCeti.W1p.posPart (p := 2) ENNReal.ofNat_ne_top (TauCeti.W1p.const 1 - φ) := rfl

/-- The value of `minOne Ω φ` agrees a.e. on `Ω` with `fun x ↦ min (TauCeti.W1p.value φ x) 1`. -/
theorem value_minOne_ae (Ω : Opens PlanarE2)
    [IsFiniteMeasure (volume.restrict (Ω : Set PlanarE2))] (φ : H1Space Ω) :
    (TauCeti.W1p.value (minOne Ω φ) : PlanarE2 → ℝ) =ᵐ[volume.restrict (Ω : Set PlanarE2)]
      fun x ↦ min (TauCeti.W1p.value φ x) 1 := by
  rw [minOne_def]
  filter_upwards [TauCeti.W1p.value_sub_ae (TauCeti.W1p.const 1)
      (TauCeti.W1p.posPart (p := 2) ENNReal.ofNat_ne_top (TauCeti.W1p.const 1 - φ)),
    value_const_ae (Ω := Ω) 1, TauCeti.W1p.value_sub_ae (TauCeti.W1p.const 1) φ,
    Lp.coeFn_posPart (TauCeti.W1p.value (TauCeti.W1p.const 1 - φ))] with x hsub h1 hsub2 hpos
  rw [hsub, Pi.sub_apply, h1, TauCeti.W1p.value_posPart, hpos, hsub2, Pi.sub_apply, h1]
  rcases le_or_gt (TauCeti.W1p.value φ x) 1 with h | h
  · rw [max_eq_left (sub_nonneg.2 h), min_eq_left h]; ring
  · rw [max_eq_right (sub_nonpos.2 h.le), min_eq_right h.le]; ring

/-- The weak gradient of `minOne Ω φ` agrees a.e. on `Ω` with
`{x | TauCeti.W1p.value φ x < 1}.indicator (TauCeti.W1p.gradient φ)`. -/
theorem gradient_minOne_ae (Ω : Opens PlanarE2)
    [IsFiniteMeasure (volume.restrict (Ω : Set PlanarE2))] (φ : H1Space Ω) :
    (TauCeti.W1p.gradient (minOne Ω φ) : PlanarE2 → PlanarE2) =ᵐ[volume.restrict
      (Ω : Set PlanarE2)] {x | TauCeti.W1p.value φ x < 1}.indicator
      ⇑(TauCeti.W1p.gradient φ) := by
  rw [minOne_def]
  have hsub : (TauCeti.W1p.gradient (TauCeti.W1p.const 1 -
      TauCeti.W1p.posPart (p := 2) ENNReal.ofNat_ne_top (TauCeti.W1p.const 1 - φ)) :
        PlanarE2 → PlanarE2) =ᵐ[volume.restrict (Ω : Set PlanarE2)]
      -⇑(TauCeti.W1p.gradient
        (TauCeti.W1p.posPart (p := 2) ENNReal.ofNat_ne_top (TauCeti.W1p.const 1 - φ))) := by
    rw [TauCeti.W1p.gradient_sub, TauCeti.W1p.gradient_const, zero_sub]; exact Lp.coeFn_neg _
  have hsub2 : (TauCeti.W1p.gradient (TauCeti.W1p.const 1 - φ) : PlanarE2 → PlanarE2) =ᵐ[
      volume.restrict (Ω : Set PlanarE2)] -⇑(TauCeti.W1p.gradient φ) := by
    rw [TauCeti.W1p.gradient_sub, TauCeti.W1p.gradient_const, zero_sub]; exact Lp.coeFn_neg _
  filter_upwards [hsub,
    TauCeti.W1p.gradient_posPart_ae (p := 2) ENNReal.ofNat_ne_top (TauCeti.W1p.const 1 - φ),
    TauCeti.W1p.value_sub_ae (TauCeti.W1p.const 1) φ, value_const_ae (Ω := Ω) 1, hsub2] with
    x hx hg hv1 h1 hg2
  rw [hx, Pi.neg_apply, hg]
  have hcond : (0 < TauCeti.W1p.value (TauCeti.W1p.const 1 - φ) x) ↔
      TauCeti.W1p.value φ x < 1 := by rw [hv1, Pi.sub_apply, h1, sub_pos]
  by_cases hlt : TauCeti.W1p.value φ x < 1
  · rw [Set.indicator_of_mem (hcond.2 hlt), Set.indicator_of_mem hlt, hg2, Pi.neg_apply, neg_neg]
  · rw [Set.indicator_of_notMem (mt hcond.1 hlt), Set.indicator_of_notMem hlt, neg_zero]

/-- Truncating `v` above at `1` does not increase `degrad κ` for `κ ≤ 1`. -/
theorem degrad_min_one_le {κ : ℝ} (hκ₁ : κ ≤ 1) (v : ℝ) : degrad κ (min v 1) ≤ degrad κ v := by
  rcases le_total v 1 with hv | hv
  · rw [min_eq_left hv]
  · rw [min_eq_right hv, degrad_one, degrad_def]
    nlinarith [sub_nonneg.mpr hκ₁, show 1 ≤ v ^ 2 by nlinarith]

/-- Upper truncation `minOne Ω φ` never increases `constXiTotalEnergyEN` for `μ ≥ 0`, `α > 0`,
`β ≥ 0`, and `0 ≤ κ ≤ 1`. -/
theorem constXiTotalEnergyEN_minOne_le (Ω : Opens PlanarE2)
    [IsFiniteMeasure (volume.restrict (Ω : Set PlanarE2))] {μ α β κ : ℝ} (Gc cw xi : ℝ)
    (hμ : 0 ≤ μ) (hα : 0 < α) (hβ : 0 ≤ β) (hκ₀ : 0 ≤ κ) (hκ₁ : κ ≤ 1) (Φ φ : H1Space Ω) :
    constXiTotalEnergyEN μ α β κ Gc cw xi Φ (minOne Ω φ) ≤
      constXiTotalEnergyEN μ α β κ Gc cw xi Φ φ := by
  rw [constXiTotalEnergyEN_def, constXiTotalEnergyEN_def]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_left ?_ zero_le)
  · rw [regElasticEnergyEN_def, regElasticEnergyEN_def]
    refine lintegral_mono_ae ((value_minOne_ae Ω φ).mono fun x hx ↦ ?_)
    rw [hx]
    exact ENNReal.ofReal_le_ofReal (regElasticIntegrand_mono_degrad hμ hα hβ
      (degrad_nonneg hκ₀ hκ₁ _) (degrad_min_one_le hκ₁ _))
  · rw [at1SurfaceEnergyEN_def, at1SurfaceEnergyEN_def]
    refine lintegral_mono_ae ?_
    filter_upwards [value_minOne_ae Ω φ, gradient_minOne_ae Ω φ] with x hx hg
    rw [hx, hg]
    by_cases hlt : TauCeti.W1p.value φ x < 1
    · rw [min_eq_left hlt.le, Set.indicator_of_mem hlt]
    · rw [min_eq_right (not_lt.1 hlt), Set.indicator_of_notMem hlt, sub_self, zero_div, zero_add,
        norm_zero, zero_pow two_ne_zero, mul_zero, mul_zero, ENNReal.ofReal_zero]
      exact zero_le

private lemma sharpStrainDensity_le_regStrainDensity_of_mem_Icc {α β κ u : ℝ} (hα : 0 < α)
    (hβ : 0 ≤ β) (hκ₀ : 0 ≤ κ) (hκ₁ : κ ≤ 1) (hu : u ∈ Set.Icc 0 1) (p : PlanarE2) :
    sharpStrainDensity α β p ≤ regStrainDensity α β κ p u := by
  rw [sharpStrainDensity_def, regStrainDensity_def]
  have hdeg0 : 0 ≤ degrad κ u := degrad_nonneg hκ₀ hκ₁ u
  have hdeg1 : degrad κ u ≤ 1 :=
    degrad_le_one hκ₁ (abs_le.2 ⟨by linarith [hu.1], hu.2⟩)
  have hpow : (degrad κ u) ^ α ≤ 1 := by
    calc (degrad κ u) ^ α ≤ (1 : ℝ) ^ α := Real.rpow_le_rpow hdeg0 hdeg1 hα.le
      _ = 1 := Real.one_rpow α
  have hbp : 0 ≤ β ^ α * ‖p‖ ^ (2 * α) :=
    mul_nonneg (Real.rpow_nonneg hβ α) (Real.rpow_nonneg (norm_nonneg p) (2 * α))
  have hDu_pos : 0 < 1 + β ^ α * (degrad κ u) ^ α * ‖p‖ ^ (2 * α) := by
    linarith [mul_nonneg (mul_nonneg (Real.rpow_nonneg hβ α) (Real.rpow_nonneg hdeg0 α))
      (Real.rpow_nonneg (norm_nonneg p) (2 * α))]
  have hD_le : 1 + β ^ α * (degrad κ u) ^ α * ‖p‖ ^ (2 * α) ≤ 1 + β ^ α * ‖p‖ ^ (2 * α) := by
    have hmul : β ^ α * (degrad κ u) ^ α * ‖p‖ ^ (2 * α) ≤ β ^ α * 1 * ‖p‖ ^ (2 * α) := by
      calc β ^ α * (degrad κ u) ^ α * ‖p‖ ^ (2 * α)
          = (degrad κ u) ^ α * (β ^ α * ‖p‖ ^ (2 * α)) := by ring
        _ ≤ 1 * (β ^ α * ‖p‖ ^ (2 * α)) := mul_le_mul_of_nonneg_right hpow hbp
        _ = β ^ α * 1 * ‖p‖ ^ (2 * α) := by ring
    linarith
  exact div_le_div_of_nonneg_left (sq_nonneg _) (Real.rpow_pos_of_pos hDu_pos _)
    (Real.rpow_le_rpow hDu_pos.le hD_le (by positivity))

private lemma elastic_threshold_pointwise_le {μ α β κ Gc cw ξ u : ℝ} (hμ : 0 ≤ μ) (hα : 0 < α)
    (hβ : 0 ≤ β) (hκ₀ : 0 ≤ κ) (hκ₁ : κ ≤ 1) (hGc : 0 ≤ Gc) (hcw : 0 < cw) (hξ : 0 < ξ)
    (hu : u ∈ Set.Icc 0 1) {p : PlanarE2} (hp : μ * ‖p‖ ^ 2 ≤ Gc / (cw * ξ)) (g : PlanarE2) :
    (μ / 2) * sharpStrainDensity α β p ≤
      regElasticIntegrand μ α β κ p u + Gc * ((1 / cw) * ((1 - u) / ξ + ξ * ‖g‖ ^ 2)) := by
  have hS_nn : 0 ≤ sharpStrainDensity α β p := sharpStrainDensity_nonneg hβ p
  have hS_le_reg : (μ / 2) * degrad κ u * sharpStrainDensity α β p ≤
      regElasticIntegrand μ α β κ p u := by
    rw [regElasticIntegrand_def]
    exact mul_le_mul_of_nonneg_left
      (sharpStrainDensity_le_regStrainDensity_of_mem_Icc hα hβ hκ₀ hκ₁ hu p)
      (mul_nonneg (by positivity) (degrad_nonneg hκ₀ hκ₁ u))
  have hdiff : (μ / 2) * sharpStrainDensity α β p -
      (μ / 2) * degrad κ u * sharpStrainDensity α β p =
      (1 - u) * ((μ / 2) * (1 - κ) * (1 + u) * sharpStrainDensity α β p) := by
    rw [degrad_def]; ring
  have hprod_le_two : (1 - κ) * (1 + u) ≤ 2 := by
    nlinarith [sub_nonneg.2 hκ₁, hκ₀, hu.1, hu.2]
  have hcoef_le : (μ / 2) * (1 - κ) * (1 + u) * sharpStrainDensity α β p ≤ Gc / (cw * ξ) := by
    calc (μ / 2) * (1 - κ) * (1 + u) * sharpStrainDensity α β p
        = (μ / 2) * ((1 - κ) * (1 + u)) * sharpStrainDensity α β p := by ring
      _ ≤ (μ / 2) * 2 * sharpStrainDensity α β p :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hprod_le_two (by positivity)) hS_nn
      _ = μ * sharpStrainDensity α β p := by ring
      _ ≤ μ * ‖p‖ ^ 2 := mul_le_mul_of_nonneg_left (sharpStrainDensity_le_norm_sq hα hβ p) hμ
      _ ≤ Gc / (cw * ξ) := hp
  have hrem_le : (1 - u) * ((μ / 2) * (1 - κ) * (1 + u) * sharpStrainDensity α β p) ≤
      Gc * ((1 / cw) * ((1 - u) / ξ + ξ * ‖g‖ ^ 2)) := by
    have hdiv_eq : (1 - u) * (Gc / (cw * ξ)) = Gc * ((1 / cw) * ((1 - u) / ξ)) := by
      have hcw_ne : cw ≠ 0 := hcw.ne'
      have hξ_ne : ξ ≠ 0 := hξ.ne'
      field_simp [hcw_ne, hξ_ne]
    calc (1 - u) * ((μ / 2) * (1 - κ) * (1 + u) * sharpStrainDensity α β p)
        ≤ (1 - u) * (Gc / (cw * ξ)) :=
          mul_le_mul_of_nonneg_left hcoef_le (sub_nonneg.2 hu.2)
      _ = Gc * ((1 / cw) * ((1 - u) / ξ)) := hdiv_eq
      _ ≤ Gc * ((1 / cw) * ((1 - u) / ξ)) + Gc * ((1 / cw) * (ξ * ‖g‖ ^ 2)) :=
          le_add_of_nonneg_right (by positivity)
      _ = Gc * ((1 / cw) * ((1 - u) / ξ + ξ * ‖g‖ ^ 2)) := by ring
  linarith

/-- `AT1` elastic threshold bound: on a finite-measure domain `Ω`, if
`μ * ‖∇Φ‖ ^ 2 ≤ Gc / (cw * ξ)` a.e. and `φ ≤ 1` a.e. on `Ω`, then the undamaged phase field
`TauCeti.W1p.const 1` minimizes `constXiTotalEnergyEN` against `φ` at fixed `Φ`. -/
theorem constXiTotalEnergyEN_const_one_le_of_grad_bound (Ω : Opens PlanarE2)
    [IsFiniteMeasure (volume.restrict (Ω : Set PlanarE2))] {μ α β κ Gc cw ξ : ℝ}
    (hμ : 0 ≤ μ) (hα : 0 < α) (hβ : 0 ≤ β) (hκ₀ : 0 ≤ κ) (hκ₁ : κ ≤ 1) (hGc : 0 ≤ Gc)
    (hcw : 0 < cw) (hξ : 0 < ξ) {Φ φ : H1Space Ω}
    (hgrad : ∀ᵐ x ∂volume.restrict (Ω : Set PlanarE2),
      μ * ‖TauCeti.W1p.gradient Φ x‖ ^ 2 ≤ Gc / (cw * ξ))
    (hφ : ∀ᵐ x ∂volume.restrict (Ω : Set PlanarE2), TauCeti.W1p.value φ x ≤ 1) :
    constXiTotalEnergyEN μ α β κ Gc cw ξ Φ (TauCeti.W1p.const 1) ≤
      constXiTotalEnergyEN μ α β κ Gc cw ξ Φ φ := by
  have hΩ : volume (Ω : Set PlanarE2) ≠ ⊤ := by
    simpa [Measure.restrict_apply_univ] using
      measure_ne_top (volume.restrict (Ω : Set PlanarE2)) univ
  let φPos : H1Space Ω := TauCeti.W1p.posPart (p := 2) ENNReal.ofNat_ne_top φ
  have h1_icc : ∀ᵐ x ∂volume.restrict (Ω : Set PlanarE2),
      TauCeti.W1p.value (TauCeti.W1p.const 1 : H1Space Ω) x ∈ Set.Icc 0 1 :=
    (value_const_ae (Ω := Ω) 1).mono fun _ hx ↦ by rw [hx]; exact ⟨zero_le_one, le_rfl⟩
  have hφPos_icc : ∀ᵐ x ∂volume.restrict (Ω : Set PlanarE2),
      TauCeti.W1p.value φPos x ∈ Set.Icc 0 1 := by
    filter_upwards [Lp.coeFn_posPart (TauCeti.W1p.value φ), hφ] with x hx hx1
    dsimp only [φPos]
    rw [TauCeti.W1p.value_posPart, hx]
    exact ⟨le_max_right _ _, max_le hx1 zero_le_one⟩
  refine le_trans ?_ (constXiTotalEnergyEN_posPart_le Gc hμ hα hβ hκ₀ hκ₁ hcw hξ Φ φ)
  rw [constXiTotalEnergyEN_eq_ofReal hΩ hμ hα hβ hκ₀ hκ₁ hGc hcw hξ h1_icc,
    constXiTotalEnergyEN_eq_ofReal hΩ hμ hα hβ hκ₀ hκ₁ hGc hcw hξ hφPos_icc]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [constXiTotalEnergy_def, at1SurfaceEnergy_const_one, mul_zero, add_zero,
    constXiTotalEnergy_def, at1SurfaceEnergy_def, ← mul_assoc, mul_one_div,
    ← integral_const_mul]
  have hI1 := integrable_regElasticIntegrand_of_ae_mem_Icc hμ hα hβ hκ₀ hκ₁ Φ
    (TauCeti.W1p.const 1) h1_icc
  have hI2 := integrable_regElasticIntegrand_of_ae_mem_Icc hμ hα hβ hκ₀ hκ₁ Φ φPos hφPos_icc
  have hI3 : Integrable (fun x ↦ (Gc / cw) * ((1 - TauCeti.W1p.value φPos x) / ξ +
      ξ * ‖TauCeti.W1p.gradient φPos x‖ ^ 2)) (volume.restrict (Ω : Set PlanarE2)) := by
    simpa only [← mul_assoc, mul_one_div] using (integrable_at1Surface hΩ cw ξ φPos).const_mul Gc
  rw [regElasticEnergy_def, regElasticEnergy_def, ← integral_add hI2 hI3]
  refine integral_mono_ae hI1 (hI2.add hI3) ?_
  filter_upwards [value_const_ae (Ω := Ω) 1, hφPos_icc, hgrad] with x hx1 hxu hxp
  rw [hx1, regElasticIntegrand_one_eq, show (Gc / cw) * ((1 - TauCeti.W1p.value φPos x) / ξ +
      ξ * ‖TauCeti.W1p.gradient φPos x‖ ^ 2) =
    Gc * ((1 / cw) * ((1 - TauCeti.W1p.value φPos x) / ξ +
      ξ * ‖TauCeti.W1p.gradient φPos x‖ ^ 2)) by ring]
  exact elastic_threshold_pointwise_le hμ hα hβ hκ₀ hκ₁ hGc hcw hξ hxu hxp _

/-- Single-step maximum principle: if `(Φ_k, φ_k)` satisfies `IsFormulation1Step` with finite
energy and `0 ≤ φ_prev` a.e., then `0 ≤ φ_k` a.e. on `Ω`. -/
theorem isFormulation1Step_nonneg_ae {Ω Ω_D : Opens PlanarE2} {μ α β κ Gc cw xi : ℝ}
    (hμ : 0 ≤ μ) (hα : 0 < α) (hβ : 0 ≤ β) (hκ₀ : 0 ≤ κ) (hκ₁ : κ ≤ 1) (hGc : 0 < Gc)
    (hcw : 0 < cw) (hxi : 0 < xi) {g_k φ_prev Φ_k φ_k : H1Space Ω}
    (hstep : IsFormulation1Step Ω Ω_D μ α β κ Gc cw xi g_k φ_prev Φ_k φ_k)
    (hprev : ∀ᵐ x ∂volume.restrict (Ω : Set PlanarE2), 0 ≤ TauCeti.W1p.value φ_prev x)
    (hfin : constXiTotalEnergyEN μ α β κ Gc cw xi Φ_k φ_k ≠ ⊤) :
    0 ≤ᵐ[volume.restrict (Ω : Set PlanarE2)] TauCeti.W1p.value φ_k := by
  by_contra hnot
  have hneg : volume.restrict (Ω : Set PlanarE2) {x | TauCeti.W1p.value φ_k x < 0} ≠ 0 := by
    intro h0; apply hnot
    exact ae_iff.2 (by simpa only [not_le, Pi.zero_apply] using h0)
  have hlt := constXiTotalEnergyEN_posPart_lt_of_neg_measure hμ hα hβ hκ₀ hκ₁ hGc hcw hxi hfin hneg
  have hcomp_le : ∀ᵐ x ∂volume.restrict (Ω : Set PlanarE2),
      TauCeti.W1p.value (TauCeti.W1p.posPart (p := 2) ENNReal.ofNat_ne_top φ_k) x ≤
        TauCeti.W1p.value φ_prev x := by
    filter_upwards [Lp.coeFn_posPart (TauCeti.W1p.value φ_k), hstep.2.1, hprev] with x hp h1 h2
    rw [TauCeti.W1p.value_posPart, hp]; exact max_le h1 h2
  exact not_lt.2 (hstep.2.2 Φ_k (TauCeti.W1p.posPart (p := 2) ENNReal.ofNat_ne_top φ_k)
    hstep.1 hcomp_le) hlt

/-- Maximum principle along any `IsFormulation1Sequence` on a finite-measure domain `Ω`: for
`Gc > 0`, `cw > 0`, and `xi > 0`, we have `0 ≤ φ k ≤ 1` a.e. on `Ω` for all `k ≤ m`, and
`0 ≤ φ (k + 1) ≤ φ k ≤ 1` a.e. for all `k + 1 ≤ m`. -/
theorem formulation1_maximum_principle (Ω Ω_D : Opens PlanarE2)
    [IsFiniteMeasure (volume.restrict (Ω : Set PlanarE2))] {μ α β κ Gc cw xi : ℝ}
    (hμ : 0 ≤ μ) (hα : 0 < α) (hβ : 0 ≤ β) (hκ₀ : 0 ≤ κ) (hκ₁ : κ ≤ 1) (hGc : 0 < Gc)
    (hcw : 0 < cw) (hxi : 0 < xi) {m : ℕ} {g Φ φ : ℕ → H1Space Ω}
    (hseq : IsFormulation1Sequence Ω Ω_D μ α β κ Gc cw xi m g Φ φ) :
    (∀ k ≤ m, 0 ≤ᵐ[volume.restrict (Ω : Set PlanarE2)] TauCeti.W1p.value (φ k) ∧
        ∀ᵐ x ∂volume.restrict (Ω : Set PlanarE2), TauCeti.W1p.value (φ k) x ≤ 1) ∧
      ∀ k, k + 1 ≤ m → ∀ᵐ x ∂volume.restrict (Ω : Set PlanarE2),
        0 ≤ TauCeti.W1p.value (φ (k + 1)) x ∧
        TauCeti.W1p.value (φ (k + 1)) x ≤ TauCeti.W1p.value (φ k) x ∧
        TauCeti.W1p.value (φ k) x ≤ 1 := by
  have hΩ : volume (Ω : Set PlanarE2) ≠ ⊤ := by
    simpa [Measure.restrict_apply_univ] using
      measure_ne_top (volume.restrict (Ω : Set PlanarE2)) univ
  have hbounds : ∀ k ≤ m,
      0 ≤ᵐ[volume.restrict (Ω : Set PlanarE2)] TauCeti.W1p.value (φ k) ∧
        ∀ᵐ x ∂volume.restrict (Ω : Set PlanarE2), TauCeti.W1p.value (φ k) x ≤ 1 := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨?_, IsFormulation1Sequence.varphi_le_one_ae Ω Ω_D hseq 0 hk⟩
      rw [hseq.1]; exact (value_const_ae (Ω := Ω) 1).mono fun _ hx ↦ by rw [hx]; exact zero_le_one
    | succ k ih =>
      obtain ⟨hprev_nn, hprev_le1⟩ := ih (Nat.le_of_succ_le hk)
      have hstep := hseq.2.2 k (Nat.lt_of_succ_le hk)
      have hprev_icc : ∀ᵐ x ∂volume.restrict (Ω : Set PlanarE2),
          TauCeti.W1p.value (φ k) x ∈ Set.Icc 0 1 := by
        filter_upwards [hprev_nn, hprev_le1] with x h1 h2; exact ⟨h1, h2⟩
      have hcomp_fin : constXiTotalEnergyEN μ α β κ Gc cw xi (g (k + 1)) (φ k) ≠ ⊤ := by
        rw [constXiTotalEnergyEN_eq_ofReal hΩ hμ hα hβ hκ₀ hκ₁ hGc.le hcw hxi hprev_icc]
        exact ENNReal.ofReal_ne_top
      have hstep_fin : constXiTotalEnergyEN μ α β κ Gc cw xi (Φ (k + 1)) (φ (k + 1)) ≠ ⊤ :=
        ne_top_of_le_ne_top hcomp_fin (hstep.2.2 (g (k + 1)) (φ k)
          (self_mem_admissibleH1Phi Ω Ω_D _) (ae_of_all _ fun _ ↦ le_rfl))
      exact ⟨isFormulation1Step_nonneg_ae hμ hα hβ hκ₀ hκ₁ hGc hcw hxi hstep hprev_nn hstep_fin,
        IsFormulation1Sequence.varphi_le_one_ae Ω Ω_D hseq (k + 1) hk⟩
  refine ⟨hbounds, fun k hk ↦ ?_⟩
  filter_upwards [(hbounds (k + 1) hk).1, (hseq.2.2 k (Nat.lt_of_succ_le hk)).2.1,
    (hbounds k (Nat.le_of_succ_le hk)).2] with x h1 h2 h3
  exact ⟨h1, h2, h3⟩

end MaximumPrinciple

/-! ### Crack Irreversibility and Intended-Domain Witnesses -/

section CrackIrreversibility

/-- Phase-field sublevel crack set `{x ∈ Ω | φ(x) < varkappa}`. -/
def crackThresholdSet (Ω : Opens PlanarE2) (varkappa : ℝ) (φ : H1Space Ω) : Set PlanarE2 :=
  {x ∈ (Ω : Set PlanarE2) | TauCeti.W1p.value φ x < varkappa}

/-- Defining formula for `crackThresholdSet`. -/
theorem crackThresholdSet_def (Ω : Opens PlanarE2) (varkappa : ℝ) (φ : H1Space Ω) :
    crackThresholdSet Ω varkappa φ =
      {x ∈ (Ω : Set PlanarE2) | TauCeti.W1p.value φ x < varkappa} := rfl

/-- Membership characterization for `crackThresholdSet`. -/
@[simp, grind =] theorem mem_crackThresholdSet_iff {Ω : Opens PlanarE2} {varkappa : ℝ}
    {φ : H1Space Ω} {x : PlanarE2} :
    x ∈ crackThresholdSet Ω varkappa φ ↔
      x ∈ (Ω : Set PlanarE2) ∧ TauCeti.W1p.value φ x < varkappa := Iff.rfl

/-- At the undamaged state `φ = const 1`, `crackThresholdSet Ω varkappa (const 1)` has measure zero
whenever `varkappa ≤ 1`. -/
theorem crackThresholdSet_const_one_null (Ω : Opens PlanarE2)
    [IsFiniteMeasure (volume.restrict (Ω : Set PlanarE2))] {varkappa : ℝ} (hk : varkappa ≤ 1) :
    volume.restrict (Ω : Set PlanarE2)
      (crackThresholdSet Ω varkappa (TauCeti.W1p.const 1)) = 0 := by
  rw [measure_eq_zero_iff_ae_notMem]
  filter_upwards [value_const_ae (Ω := Ω) 1] with x hx hmem
  rw [mem_crackThresholdSet_iff, hx] at hmem; linarith [hmem.2]

/-- If `φ₂ ≤ φ₁` a.e. on `Ω`, then
`crackThresholdSet Ω varkappa φ₁ \ crackThresholdSet Ω varkappa φ₂` has measure zero. -/
theorem crackThresholdSet_ae_mono {Ω : Opens PlanarE2} (varkappa : ℝ) {φ₁ φ₂ : H1Space Ω}
    (hle : ∀ᵐ x ∂volume.restrict (Ω : Set PlanarE2),
      TauCeti.W1p.value φ₂ x ≤ TauCeti.W1p.value φ₁ x) :
    volume.restrict (Ω : Set PlanarE2)
      (crackThresholdSet Ω varkappa φ₁ \ crackThresholdSet Ω varkappa φ₂) = 0 := by
  rw [measure_eq_zero_iff_ae_notMem]
  filter_upwards [hle] with x hx hdiff
  rw [Set.mem_sdiff, mem_crackThresholdSet_iff, mem_crackThresholdSet_iff] at hdiff
  exact hdiff.2 ⟨hdiff.1.1, lt_of_le_of_lt hx hdiff.1.2⟩

/-- Along any `IsFormulation1Sequence`, `φ i ≤ φ k` a.e. on `Ω` whenever `k ≤ i ≤ m`. -/
theorem formulation1_ae_antitone (Ω Ω_D : Opens PlanarE2)
    [IsFiniteMeasure (volume.restrict (Ω : Set PlanarE2))] {μ α β κ Gc cw xi : ℝ} {m : ℕ}
    {g Φ φ : ℕ → H1Space Ω} (hseq : IsFormulation1Sequence Ω Ω_D μ α β κ Gc cw xi m g Φ φ)
    {k i : ℕ} (hki : k ≤ i) (him : i ≤ m) :
    ∀ᵐ x ∂volume.restrict (Ω : Set PlanarE2),
      TauCeti.W1p.value (φ i) x ≤ TauCeti.W1p.value (φ k) x := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hki
  induction d with
  | zero => exact ae_of_all _ fun _ ↦ le_rfl
  | succ d ih =>
    filter_upwards [(hseq.2.2 (k + d) (by omega)).2.1, ih (by omega) (by omega)] with x h1 h2
    exact h1.trans h2

/-- Pointwise continuous-time irreversibility: if `t ↦ φ t x` is continuous on `[0, T]` and has
nonpositive derivative on `(0, T)` for all `x ∈ Ω`, then `φ t₂ x ≤ φ t₁ x` and
`{x ∈ Ω | φ t₁ x < varkappa} ⊆ {x ∈ Ω | φ t₂ x < varkappa}` whenever `0 ≤ t₁ ≤ t₂ ≤ T`. -/
theorem antitone_of_time_deriv_nonpos {Ω : Opens PlanarE2} {T : ℝ} (φ : ℝ → PlanarE2 → ℝ)
    (hcont : ∀ x ∈ (Ω : Set PlanarE2), ContinuousOn (fun t ↦ φ t x) (Set.Icc 0 T))
    (hdiff : ∀ x ∈ (Ω : Set PlanarE2), DifferentiableOn ℝ (fun t ↦ φ t x) (Set.Ioo 0 T))
    (hnonpos : ∀ x ∈ (Ω : Set PlanarE2), ∀ t ∈ Set.Ioo 0 T, deriv (fun s ↦ φ s x) t ≤ 0)
    (varkappa : ℝ) {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Set.Icc 0 T) (ht₂ : t₂ ∈ Set.Icc 0 T)
    (hle : t₁ ≤ t₂) :
    (∀ x ∈ (Ω : Set PlanarE2), φ t₂ x ≤ φ t₁ x) ∧
      {x ∈ (Ω : Set PlanarE2) | φ t₁ x < varkappa} ⊆
        {x ∈ (Ω : Set PlanarE2) | φ t₂ x < varkappa} := by
  have hpt : ∀ x ∈ (Ω : Set PlanarE2), φ t₂ x ≤ φ t₁ x := fun x hx ↦
    antitoneOn_of_deriv_nonpos (convex_Icc 0 T) (hcont x hx)
      (by simpa [interior_Icc] using hdiff x hx)
      (by simpa [interior_Icc] using hnonpos x hx) ht₁ ht₂ hle
  exact ⟨hpt, fun x hx ↦ ⟨hx.1, lt_of_le_of_lt (hpt x hx.1) hx.2⟩⟩

/-- Threshold-clamping crack irreversibility requiring `φ i = 0` a.e. on
`crackThresholdSet Ω varkappa (φ (k - 1))` for all `1 ≤ k ≤ i ≤ m`. -/
def IsThresholdIrreversible (Ω : Opens PlanarE2) (varkappa : ℝ) (m : ℕ) (φ : ℕ → H1Space Ω) :
    Prop :=
  ∀ k, 1 ≤ k → k ≤ m → ∀ i, k ≤ i → i ≤ m →
    ∀ᵐ x ∂volume.restrict (Ω : Set PlanarE2),
      x ∈ crackThresholdSet Ω varkappa (φ (k - 1)) → TauCeti.W1p.value (φ i) x = 0

/-- Defining formula for `IsThresholdIrreversible`. -/
theorem isThresholdIrreversible_def (Ω : Opens PlanarE2) (varkappa : ℝ) (m : ℕ)
    (φ : ℕ → H1Space Ω) :
    IsThresholdIrreversible Ω varkappa m φ =
      (∀ k, 1 ≤ k → k ≤ m → ∀ i, k ≤ i → i ≤ m →
        ∀ᵐ x ∂volume.restrict (Ω : Set PlanarE2),
          x ∈ crackThresholdSet Ω varkappa (φ (k - 1)) → TauCeti.W1p.value (φ i) x = 0) := rfl

/-- Unfolding characterization of `IsThresholdIrreversible`. -/
@[simp, grind =] theorem isThresholdIrreversible_iff {Ω : Opens PlanarE2} {varkappa : ℝ} {m : ℕ}
    {φ : ℕ → H1Space Ω} :
    IsThresholdIrreversible Ω varkappa m φ ↔
      ∀ k, 1 ≤ k → k ≤ m → ∀ i, k ≤ i → i ≤ m →
        ∀ᵐ x ∂volume.restrict (Ω : Set PlanarE2),
          x ∈ crackThresholdSet Ω varkappa (φ (k - 1)) →
            TauCeti.W1p.value (φ i) x = 0 := Iff.rfl

/-- Under `IsThresholdIrreversible` with `varkappa > 0`, every threshold crack set from step
`k - 1` remains a.e. contained in the crack threshold set at every later step `i ∈ [k, m]`. -/
theorem IsThresholdIrreversible.crackThresholdSet_ae_mono {Ω : Opens PlanarE2} {varkappa : ℝ}
    (hv : 0 < varkappa) {m : ℕ} {φ : ℕ → H1Space Ω}
    (hirr : IsThresholdIrreversible Ω varkappa m φ) {k i : ℕ} (hk1 : 1 ≤ k) (hki : k ≤ i)
    (him : i ≤ m) :
    volume.restrict (Ω : Set PlanarE2)
      (crackThresholdSet Ω varkappa (φ (k - 1)) \ crackThresholdSet Ω varkappa (φ i)) = 0 := by
  rw [measure_eq_zero_iff_ae_notMem]
  filter_upwards [hirr k hk1 (hki.trans him) i hki him] with x hx hdiff
  rw [Set.mem_sdiff, mem_crackThresholdSet_iff, mem_crackThresholdSet_iff] at hdiff
  exact hdiff.2 ⟨hdiff.1.1, by rw [hx hdiff.1]; exact hv⟩

/-- Concrete two-step phase-field evolution on `unitSquareOpen` with `0 < varkappa < 1`,
`0 ≤ φ 1 ≤ φ 0 ≤ 1` a.e., and positive-measure initial threshold set
`crackThresholdSet unitSquareOpen varkappa (φ 0)` that violates `IsThresholdIrreversible`. -/
theorem not_isThresholdIrreversible_of_ae_antitone_unitSquareOpen :
    ∃ (varkappa : ℝ) (φ : ℕ → H1Space unitSquareOpen),
      0 < varkappa ∧ varkappa < 1 ∧
      (∀ k i, k ≤ i → i ≤ 1 → ∀ᵐ x ∂volume.restrict (unitSquareOpen : Set PlanarE2),
        0 ≤ TauCeti.W1p.value (φ i) x ∧
        TauCeti.W1p.value (φ i) x ≤ TauCeti.W1p.value (φ k) x ∧
        TauCeti.W1p.value (φ k) x ≤ 1) ∧
      volume.restrict (unitSquareOpen : Set PlanarE2)
        (crackThresholdSet unitSquareOpen varkappa (φ 0) \
          crackThresholdSet unitSquareOpen varkappa (φ 1)) = 0 ∧
      volume.restrict (unitSquareOpen : Set PlanarE2)
        (crackThresholdSet unitSquareOpen varkappa (φ 0)) ≠ 0 ∧
      ¬ IsThresholdIrreversible unitSquareOpen varkappa 1 φ := by
  let μΩ := volume.restrict (unitSquareOpen : Set PlanarE2)
  have _ : (ae μΩ).NeBot := ae_unitSquareOpen_neBot
  let φ : ℕ → H1Space unitSquareOpen := fun k ↦
    if k = 0 then TauCeti.W1p.const (1 / 4) else TauCeti.W1p.const (1 / 8)
  have h0 : (TauCeti.W1p.value (φ 0) : PlanarE2 → ℝ) =ᵐ[μΩ] fun _ ↦ (1 / 4 : ℝ) :=
    value_const_ae (Ω := unitSquareOpen) (1 / 4)
  have h1 : (TauCeti.W1p.value (φ 1) : PlanarE2 → ℝ) =ᵐ[μΩ] fun _ ↦ (1 / 8 : ℝ) :=
    value_const_ae (Ω := unitSquareOpen) (1 / 8)
  have hmem : ∀ᵐ x ∂μΩ, x ∈ (unitSquareOpen : Set PlanarE2) :=
    ae_restrict_mem unitSquareOpen.isOpen.measurableSet
  have h10 : ∀ᵐ x ∂μΩ, TauCeti.W1p.value (φ 1) x ≤ TauCeti.W1p.value (φ 0) x := by
    filter_upwards [h0, h1] with x hx0 hx1; rw [hx0, hx1]; norm_num
  refine ⟨1 / 2, φ, by norm_num, by norm_num, ?_,
    crackThresholdSet_ae_mono (1 / 2) h10, ?_, ?_⟩
  · intro k i hki hi1
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hi1 with rfl | rfl
    · obtain rfl : k = 0 := Nat.le_zero.1 hki
      filter_upwards [h0] with x hx0; rw [hx0]; norm_num
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hki with rfl | rfl
      · filter_upwards [h0, h1] with x hx0 hx1; rw [hx0, hx1]; norm_num
      · filter_upwards [h1] with x hx1; rw [hx1]; norm_num
  · intro hnull
    have hae : ∀ᵐ _ ∂μΩ, False := by
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull, hmem, h0] with x hnot hx hx0
      exact hnot ⟨hx, by rw [hx0]; norm_num⟩
    obtain ⟨_, hf⟩ := hae.exists
    exact hf
  · intro hirr
    have hae : ∀ᵐ _ ∂μΩ, False := by
      filter_upwards [hirr 1 le_rfl le_rfl 1 le_rfl le_rfl, hmem, h0, h1] with x hxirr hx hx0 hx1
      have hzero := hxirr ⟨hx, by rw [hx0]; norm_num⟩
      rw [hx1] at hzero; norm_num at hzero
    obtain ⟨_, hf⟩ := hae.exists
    exact hf

/-- Zero-load witness on `unitSquareOpen`: for any boundary domain `Ω_D`, model parameters, and
horizon `m : ℕ`, the undamaged evolution `Φ = 0`, `φ = const 1` satisfies
`IsFormulation1Sequence`. -/
theorem exists_formulation1Sequence_zero_unitSquareOpen (Ω_D : Opens PlanarE2)
    (μ α β κ Gc cw xi : ℝ) (m : ℕ) :
    ∃ Φ φ : ℕ → H1Space unitSquareOpen,
      IsFormulation1Sequence unitSquareOpen Ω_D μ α β κ Gc cw xi m 0 Φ φ := by
  have hE0 : constXiTotalEnergyEN μ α β κ Gc cw xi
      (0 : H1Space unitSquareOpen) (TauCeti.W1p.const 1) = 0 := by
    have h0g : (TauCeti.W1p.gradient (0 : H1Space unitSquareOpen) : PlanarE2 → PlanarE2) =ᵐ[
        volume.restrict (unitSquareOpen : Set PlanarE2)] fun _ ↦ 0 := by
      rw [← TauCeti.W1p.gradientL_apply, map_zero]; exact Lp.coeFn_zero PlanarE2 2 _
    have hreg0 : regElasticEnergyEN μ α β κ (0 : H1Space unitSquareOpen)
        (TauCeti.W1p.const 1) = 0 := by
      rw [regElasticEnergyEN_def, lintegral_congr_ae (h0g.mono fun x hx ↦
        show ENNReal.ofReal (regElasticIntegrand μ α β κ (TauCeti.W1p.gradient 0 x)
          (TauCeti.W1p.value (TauCeti.W1p.const 1 : H1Space unitSquareOpen) x)) = 0 by
          rw [hx, regElasticIntegrand_def, regStrainDensity_def, norm_zero, zero_pow two_ne_zero,
            zero_div, mul_zero, ENNReal.ofReal_zero]), lintegral_zero]
    rw [constXiTotalEnergyEN_def, hreg0, at1SurfaceEnergyEN_const_one, mul_zero, add_zero]
  refine ⟨0, fun _ ↦ TauCeti.W1p.const 1, rfl,
    ⟨self_mem_admissibleH1Phi _ _ _, fun Φ _ ↦ by simp [hE0]⟩,
    fun k _ ↦ ⟨self_mem_admissibleH1Phi _ _ _, ae_of_all _ fun _ ↦ le_rfl,
      fun Φ _ _ _ ↦ by simp [hE0]⟩⟩

/-- Non-constant affine witness on `unitSquareOpen` with `∇Φ₀ ≠ 0` satisfying
`IsFormulation1InitStep` with positive bulk energy `(μ / 2) / (1 + β ^ α) ^ (1 / α)`. -/
theorem exists_nonconst_formulation1InitStep_unitSquareOpen {μ α β κ : ℝ} (hμ : 0 ≤ μ)
    (hβ : 0 ≤ β) (hκ₀ : 0 ≤ κ) (hκ₁ : κ ≤ 1) (Gc cw xi : ℝ) :
    ∃ Φ₀ : H1Space unitSquareOpen, TauCeti.W1p.gradient Φ₀ ≠ 0 ∧
      IsFormulation1InitStep unitSquareOpen unitSquareOpen μ α β κ Gc cw xi Φ₀ Φ₀ ∧
      constXiTotalEnergy μ α β κ Gc cw xi Φ₀ (TauCeti.W1p.const 1) =
        (μ / 2) / (1 + β ^ α) ^ (1 / α) := by
  obtain ⟨Φa, hΦa⟩ := exists_affine_undamaged_energy_unitSquareOpen
  refine ⟨Φa, ?_, ⟨self_mem_admissibleH1Phi _ _ _, fun Φ hΦ ↦ ?_⟩,
    (hΦa (eta := 0) (delta := 0) hμ hβ hκ₀ hκ₁).1⟩
  · intro h0
    have hbulk := (hΦa (μ := 1) (α := 1) (β := 0) (κ := 0) (Gc := 1) (cw := 1) (ξ := 1)
      (eta := 0) (delta := 0) zero_le_one le_rfl le_rfl zero_le_one).2.2.2
    have hae : (TauCeti.W1p.gradient Φa : PlanarE2 → PlanarE2) =ᵐ[volume.restrict
        (unitSquareOpen : Set PlanarE2)] fun _ ↦ 0 := by
      rw [h0]; exact Lp.coeFn_zero PlanarE2 2 _
    have h0b : sharpBulkEnergy unitSquareOpen 1 0 (TauCeti.W1p.value Φa) = 0 := by
      rw [sharpBulkEnergy_eq_of_h1, integral_congr_ae (hae.mono fun x hx ↦
        show sharpStrainDensity 1 0 (TauCeti.W1p.gradient Φa x) = 0 by
          rw [hx, sharpStrainDensity_zero]), integral_zero]
    rw [h0b, Real.zero_rpow one_ne_zero, add_zero, Real.one_rpow, div_one] at hbulk
    linarith
  · rw [admissibleH1Phi_eq_singleton_of_le le_rfl Φa, Set.mem_singleton_iff] at hΦ; rw [hΦ]

/-- Multi-step non-constant affine witness on `unitSquareOpen`: for any horizon `N : ℕ`, there
exist `g Φ φ : ℕ → H1Space unitSquareOpen` with `∇(Φ k) ≠ 0` for all `k ≤ N` and
`Φ k ≠ Φ (k + 1)` for all `k < N` satisfying `IsFormulation1Sequence` at positive model
parameters `μ = 1`, `α = 1`, `β = 1`, `κ = 1 / 2`, `Gc = 4`, `cw = 1`, `ξ = 1`. -/
theorem exists_nonconst_formulation1Sequence_unitSquareOpen (N : ℕ) :
    ∃ g Φ φ : ℕ → H1Space unitSquareOpen,
      (∀ k ≤ N, TauCeti.W1p.gradient (Φ k) ≠ 0) ∧
      (∀ k < N, Φ k ≠ Φ (k + 1)) ∧
      IsFormulation1Sequence unitSquareOpen unitSquareOpen 1 1 1 (1 / 2) 4 1 1 N g Φ φ := by
  let μΩ := volume.restrict (unitSquareOpen : Set PlanarE2)
  have _ : (ae μΩ).NeBot := ae_unitSquareOpen_neBot
  let v₀ : PlanarE2 := PiLp.single 2 0 (1 : ℝ)
  let ℓ : StrongDual ℝ PlanarE2 := innerSL ℝ v₀
  obtain ⟨x₀, _, hgrad₀⟩ := TauCeti.W1p.exists_value_gradient_ae_eq_continuousLinearMap
    (mu := volume) (p := 2) isBounded_unitSquareOpen ℓ
  have hdual : (InnerProductSpace.toDual ℝ PlanarE2).symm ℓ = v₀ :=
    (InnerProductSpace.toDual ℝ PlanarE2).symm_apply_eq.mpr (by ext w; simp [ℓ])
  rw [hdual] at hgrad₀
  have hv₀_norm : ‖v₀‖ = 1 := by simp [v₀, PiLp.norm_single]
  let c : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1) / ((N : ℝ) + 1)
  let Φ : ℕ → H1Space unitSquareOpen := fun k ↦ c k • x₀
  let φ : ℕ → H1Space unitSquareOpen := fun _ ↦ TauCeti.W1p.const 1
  have hc_pos (k : ℕ) : 0 < c k := by dsimp only [c]; positivity
  have hgrad_k (k : ℕ) : (TauCeti.W1p.gradient (Φ k) : PlanarE2 → PlanarE2) =ᵐ[μΩ]
      fun _ ↦ c k • v₀ := by
    have hlin : TauCeti.W1p.gradient (Φ k) = c k • TauCeti.W1p.gradient x₀ := by
      dsimp only [Φ]
      rw [← TauCeti.W1p.gradientL_apply, map_smul, TauCeti.W1p.gradientL_apply]
    rw [hlin]
    filter_upwards [Lp.coeFn_smul (c k) (TauCeti.W1p.gradient x₀), hgrad₀] with x hs hg
    rw [hs, Pi.smul_apply, hg]
  refine ⟨Φ, Φ, φ, ?_, ?_, rfl, ⟨self_mem_admissibleH1Phi _ _ _, fun Ψ hΨ ↦ ?_⟩, fun k hk ↦ ?_⟩
  · intro k _ h0
    have hz : (TauCeti.W1p.gradient (Φ k) : PlanarE2 → PlanarE2) =ᵐ[μΩ] fun _ ↦ 0 := by
      rw [h0]; exact Lp.coeFn_zero PlanarE2 2 _
    obtain ⟨_, hcv⟩ := ((hgrad_k k).symm.trans hz).exists
    dsimp only at hcv
    have hn : ‖c k • v₀‖ = 0 := by rw [hcv, norm_zero]
    rw [norm_smul, Real.norm_of_nonneg (hc_pos k).le, hv₀_norm, mul_one] at hn
    exact (hc_pos k).ne' hn
  · intro k _ heq
    have hae : (fun _ : PlanarE2 ↦ c k • v₀) =ᵐ[μΩ] fun _ ↦ c (k + 1) • v₀ := by
      refine (hgrad_k k).symm.trans ?_
      rw [heq]; exact hgrad_k (k + 1)
    obtain ⟨_, hcv⟩ := hae.exists
    dsimp only at hcv
    have hdiff_zero : ‖(c (k + 1) - c k) • v₀‖ = 0 := by rw [sub_smul, hcv, sub_self, norm_zero]
    have hlt : c k < c (k + 1) := by
      dsimp only [c]
      exact div_lt_div_of_pos_right (by push_cast; linarith) (by positivity)
    rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.2 hlt.le), hv₀_norm, mul_one] at hdiff_zero
    linarith
  · rw [admissibleH1Phi_eq_singleton_of_le le_rfl (Φ 0), Set.mem_singleton_iff] at hΨ
    rw [hΨ]
  · refine ⟨self_mem_admissibleH1Phi _ _ _, ae_of_all _ fun _ ↦ le_rfl, fun Ψ ψ hΨ hψ ↦ ?_⟩
    rw [admissibleH1Phi_eq_singleton_of_le le_rfl (Φ (k + 1)), Set.mem_singleton_iff] at hΨ
    rw [hΨ]
    have hψ1 : ∀ᵐ x ∂μΩ, TauCeti.W1p.value ψ x ≤ 1 := by
      filter_upwards [hψ, value_const_ae (Ω := unitSquareOpen) 1] with x h1 h2
      exact h1.trans h2.le
    have hc_le1 : c (k + 1) ≤ 1 := by
      dsimp only [c]
      refine (div_le_one (by positivity)).2 ?_
      have hkN : (k + 1 : ℕ) ≤ N := hk
      exact_mod_cast Nat.add_le_add_right hkN 1
    have hgb : ∀ᵐ x ∂μΩ,
        (1 : ℝ) * ‖TauCeti.W1p.gradient (Φ (k + 1)) x‖ ^ 2 ≤ 4 / (1 * 1) := by
      filter_upwards [hgrad_k (k + 1)] with x hxg
      rw [hxg, norm_smul, Real.norm_of_nonneg (hc_pos (k + 1)).le, hv₀_norm, mul_one]
      nlinarith [hc_pos (k + 1)]
    exact constXiTotalEnergyEN_const_one_le_of_grad_bound unitSquareOpen zero_le_one zero_lt_one
      zero_le_one (by norm_num) (by norm_num) (by norm_num) zero_lt_one zero_lt_one hgb hψ1

end CrackIrreversibility

end

end Papers.arxiv_2506_23249
