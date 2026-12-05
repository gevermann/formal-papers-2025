module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martina Alutto, Leonardo Cianfanelli,
   Giacomo Como, Fabio Fagnani, Francesca Parise, "Behavioral-feedback SIR epidemic model:
   analysis and control", arXiv:2509.12257 (v1), https://arxiv.org/abs/2509.12257v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2509_12257.ControlledODE
public import Papers.arxiv_2509_12257.WellPosedness

import PaperLib.Analysis.ODE.PeanoDissipative
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Finset.Sort
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Analysis.ODE.ScalarComparison

/-!
# Controlled Behavioral-Feedback SIR ODE: Well-Posedness and Control Cost

Global existence, partition-independent uniqueness, canonical trajectory selection, and the
infinite-horizon `L¹` control cost functional for Section 4 (`sec:opt`) and the Appendix
(`sec:proof-well-posedness-control`) of Martina Alutto, Leonardo Cianfanelli, Giacomo Como,
Fabio Fagnani, and Francesca Parise, *Behavioral-feedback SIR epidemic model: analysis and
control* (`arXiv:2509.12257v1`), proved under standard Lean axioms.

## Main declarations

* **Global well-posedness (Lemma 7 / Appendix)**: `exists_piecewiseC1ControlledSol`,
  `piecewiseC1ControlledSol_eqOn`, `existsUnique_piecewiseC1ControlledSol`,
  `controlledBFSIRTraj`, `controlledBFSIRTraj_spec`,
  `eq_controlledBFSIRTraj_of_isPiecewiseC1ControlledSol`,
  `controlledBFSIRTraj_const_zero`, `controlledBFSIRTraj_const_one`.
* **Infinite-horizon control cost**: `controlCost`, `controlCost_def`, `controlCost_zero`,
  `controlCost_const_zero`, `controlCost_mono`, `controlCost_congr`,
  `controlCost_congr_of_countable`, `controlCost_const_pos`,
  `controlCost_eq_of_intervalIntegrable`, `controlCost_eq_of_continuousOn`,
  `controlCost_eq_of_eq_on_Icc`, `controlCost_lt_top_of_eq_zero_Ioi`.

## Source correspondence

* Source file: `CDC_bfSIR_revision.tex` (`arXiv:2509.12257v1`),
  Section 4 (`sec:opt`), Lemma 7, and Appendix
  (`sec:proof-well-posedness-control`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal

namespace Papers.arxiv_2509_12257

/-! ### 1. Well-Posedness of the Controlled BF-SIR System -/

section WellPosedness

private def c01 (r : ℝ) : ℝ := max 0 (min 1 r)

private lemma c01_mem_Icc (r : ℝ) : c01 r ∈ Icc 0 1 :=
  ⟨le_max_left 0 (min 1 r), max_le zero_le_one (min_le_left 1 r)⟩

private lemma c01_eq_self {r : ℝ} (hr : r ∈ Icc 0 1) : c01 r = r := by
  simp only [c01, min_eq_right hr.2, max_eq_right hr.1]

private lemma c01_eq_zero_of_nonpos {r : ℝ} (hr : r ≤ 0) : c01 r = 0 := by
  simp only [c01, min_eq_right (hr.trans zero_le_one), max_eq_left hr]

private lemma continuous_c01 : Continuous c01 :=
  continuous_const.max (continuous_const.min continuous_id)

private lemma hasDerivAt_sq_min_zero (r : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (min s 0) ^ 2) (2 * min r 0) r := by
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · have hev : (fun s : ℝ ↦ (min s 0) ^ 2) =ᶠ[𝓝 r] (fun s ↦ s ^ 2) := by
      filter_upwards [Iio_mem_nhds hr] with s hs; simp only [min_eq_left hs.le]
    rw [min_eq_left hr.le]
    exact ((hasDerivAt_pow 2 r).congr_deriv (by ring)).congr_of_eventuallyEq hev
  · rw [min_self, mul_zero, hasDerivAt_iff_tendsto_slope_zero]
    have h0 : Tendsto (fun h : ℝ ↦ |h|) (𝓝 (0 : ℝ)) (𝓝 |(0 : ℝ)|) :=
      continuous_abs.continuousAt.tendsto
    rw [abs_zero] at h0
    refine squeeze_zero_norm' (a := fun h : ℝ ↦ |h|) ?_ (h0.mono_left nhdsWithin_le_nhds)
    filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
    have hmin_le : |min h 0| ≤ |h| := (le_total h 0).elim (fun h0 ↦ by rw [min_eq_left h0])
      (fun h0 ↦ by rw [min_eq_right h0, abs_zero]; exact abs_nonneg h)
    simp only [zero_add, min_self, sq, mul_zero, sub_zero, smul_eq_mul, norm_mul, norm_inv,
      Real.norm_eq_abs]
    calc |h|⁻¹ * (|min h 0| * |min h 0|) ≤ |h|⁻¹ * (|h| * |h|) := by gcongr
      _ = |h| := by rw [← mul_assoc, inv_mul_cancel₀ (abs_ne_zero.mpr hh), one_mul]
  · have hev : (fun s : ℝ ↦ (min s 0) ^ 2) =ᶠ[𝓝 r] (fun _ ↦ (0 : ℝ)) := by
      filter_upwards [Ioi_mem_nhds hr] with s hs
      simp only [min_eq_right hs.le, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    rw [min_eq_right hr.le, mul_zero]
    exact (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq hev

private lemma hasDerivAt_sq_max_zero (r : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (max s 0) ^ 2) (2 * max r 0) r := by
  have hmax_eq : ∀ s : ℝ, max s 0 = -min (-s) 0 := fun s ↦ by
    rcases le_total s 0 with h | h <;> simp [h]
  have heq : (fun s : ℝ ↦ (max s 0) ^ 2) = (fun s : ℝ ↦ (min (-s) 0) ^ 2) := by
    ext s; rw [hmax_eq s]; ring
  rw [heq]; exact ((hasDerivAt_sq_min_zero (-r)).comp r (hasDerivAt_id' r).neg).congr_deriv
    (by rw [hmax_eq r]; ring)

private def clampedControlledField (b : ℝ → ℝ) (a γ uVal : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  controlledBFSIRField b a γ (c01 uVal) (c01 p.1, c01 p.2)

private lemma clampedControlledField_eq_of_mem {b : ℝ → ℝ} {a γ uVal : ℝ} {p : ℝ × ℝ}
    (hu : uVal ∈ Icc 0 1) (hp : p ∈ stateSetS) :
    clampedControlledField b a γ uVal p = controlledBFSIRField b a γ uVal p := by
  have hm := mem_Icc_of_mem_stateSetS hp
  simp only [clampedControlledField, c01_eq_self hu, c01_eq_self hm.1, c01_eq_self hm.2]

private def trapEnergy (p : ℝ × ℝ) : ℝ :=
  (min p.1 0) ^ 2 + (min p.2 0) ^ 2 + (max (p.1 + p.2 - 1) 0) ^ 2

private lemma continuous_trapEnergy : Continuous trapEnergy :=
  (((continuous_fst.min continuous_const).pow 2).add
    ((continuous_snd.min continuous_const).pow 2)).add
    ((((continuous_fst.add continuous_snd).sub continuous_const).max continuous_const).pow 2)

private lemma trapEnergy_nonneg (p : ℝ × ℝ) : 0 ≤ trapEnergy p := by dsimp [trapEnergy]; positivity

private lemma trapEnergy_le_zero_iff {p : ℝ × ℝ} : trapEnergy p ≤ 0 ↔ p ∈ stateSetS := by
  have h1 : 0 ≤ (min p.1 0) ^ 2 := sq_nonneg _; have h2 : 0 ≤ (min p.2 0) ^ 2 := sq_nonneg _
  have h3 : 0 ≤ (max (p.1 + p.2 - 1) 0) ^ 2 := sq_nonneg _
  constructor
  · intro hle
    dsimp only [trapEnergy] at hle
    have e1 : (min p.1 0) ^ 2 = 0 := by linarith
    have e2 : (min p.2 0) ^ 2 = 0 := by linarith
    have e3 : (max (p.1 + p.2 - 1) 0) ^ 2 = 0 := by linarith
    rw [sq_eq_zero_iff] at e1 e2 e3; rw [mem_stateSetS_iff]
    exact ⟨by linarith [min_le_left p.1 0], by linarith [min_le_left p.2 0],
      by linarith [le_max_left (p.1 + p.2 - 1) 0]⟩
  · intro hp
    rw [mem_stateSetS_iff] at hp
    have m3 : max (p.1 + p.2 - 1) 0 = 0 := max_eq_right (by linarith [hp.2.2])
    simp [trapEnergy, min_eq_right hp.1, min_eq_right hp.2.1, m3]

private noncomputable def trapEnergyDeriv (p : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ :=
  (2 * min p.1 0) • ContinuousLinearMap.fst ℝ ℝ ℝ +
    (2 * min p.2 0) • ContinuousLinearMap.snd ℝ ℝ ℝ +
    (2 * max (p.1 + p.2 - 1) 0) •
      (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ)

private lemma hasFDerivAt_trapEnergy (p : ℝ × ℝ) :
    HasFDerivAt trapEnergy (trapEnergyDeriv p) p := by
  have h1 : HasFDerivAt (fun q : ℝ × ℝ ↦ (min q.1 0) ^ 2)
      ((2 * min p.1 0) • ContinuousLinearMap.fst ℝ ℝ ℝ) p := by
    have hd := (hasDerivAt_sq_min_zero p.1).hasFDerivAt.comp p
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
    refine hd.congr_fderiv ?_; ext <;> simp
  have h2 : HasFDerivAt (fun q : ℝ × ℝ ↦ (min q.2 0) ^ 2)
      ((2 * min p.2 0) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    have hd := (hasDerivAt_sq_min_zero p.2).hasFDerivAt.comp p
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
    refine hd.congr_fderiv ?_; ext <;> simp
  have hsum : HasFDerivAt (fun q : ℝ × ℝ ↦ q.1 + q.2 - 1)
      (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.add
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt).sub_const 1
  have h3 : HasFDerivAt (fun q : ℝ × ℝ ↦ (max (q.1 + q.2 - 1) 0) ^ 2)
      ((2 * max (p.1 + p.2 - 1) 0) •
        (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ)) p := by
    have hd := (hasDerivAt_sq_max_zero (p.1 + p.2 - 1)).hasFDerivAt.comp p hsum
    refine hd.congr_fderiv ?_; ext <;> simp
  exact (h1.add h2).add h3

private lemma trapEnergyDeriv_clampedControlledField_nonpos {b : ℝ → ℝ} {a γ uVal : ℝ}
    (hγ : 0 < γ) (p : ℝ × ℝ) :
    trapEnergyDeriv p (clampedControlledField b a γ uVal p) ≤ 0 := by
  simp only [trapEnergyDeriv, clampedControlledField, controlledBFSIRField_apply,
    add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    smul_eq_mul]
  have t1 : (2 * min p.1 0) *
      (-(1 - c01 uVal) * (b (c01 p.1) / (1 + a * c01 p.2)) * c01 p.1 * c01 p.2) = 0 :=
    (le_or_gt p.1 0).elim (fun hp1 ↦ by simp [c01_eq_zero_of_nonpos hp1])
      (fun hp1 ↦ by rw [min_eq_right hp1.le, mul_zero, zero_mul])
  have t2 : (2 * min p.2 0) *
      ((1 - c01 uVal) * (b (c01 p.1) / (1 + a * c01 p.2)) * c01 p.1 * c01 p.2 -
        γ * c01 p.2) = 0 :=
    (le_or_gt p.2 0).elim (fun hp2 ↦ by simp [c01_eq_zero_of_nonpos hp2])
      (fun hp2 ↦ by rw [min_eq_right hp2.le, mul_zero, zero_mul])
  have hsum : -(1 - c01 uVal) * (b (c01 p.1) / (1 + a * c01 p.2)) * c01 p.1 * c01 p.2 +
      ((1 - c01 uVal) * (b (c01 p.1) / (1 + a * c01 p.2)) * c01 p.1 * c01 p.2 -
        γ * c01 p.2) = -(γ * c01 p.2) := by ring
  rw [t1, t2, zero_add, zero_add, hsum]
  nlinarith [mul_nonneg zero_le_two (le_max_right (p.1 + p.2 - 1) 0),
    mul_nonneg hγ.le (c01_mem_Icc p.2).1]

private lemma exists_localControlledPiece {b : ℝ → ℝ} {a γ : ℝ} (ha : 0 ≤ a) (hγ : 0 < γ)
    (hb_cont : ContinuousOn b (Icc 0 1)) {t₀ t₁ : ℝ} (ht : t₀ < t₁) {v : ℝ → ℝ}
    (hv_cont : ContinuousOn v (Icc t₀ t₁)) (hv_mem : ∀ t ∈ Icc t₀ t₁, v t ∈ Icc 0 1)
    {q₀ : ℝ × ℝ} (hq₀ : q₀ ∈ stateSetS) :
    ∃ α : ℝ → ℝ × ℝ, Continuous α ∧ α t₀ = q₀ ∧ (∀ t ∈ Icc t₀ t₁, α t ∈ stateSetS) ∧
      ∀ t ∈ Icc t₀ t₁,
        HasDerivWithinAt α (controlledBFSIRField b a γ (v t) (α t)) (Icc t₀ t₁) t := by
  let vtilde : ℝ → ℝ := fun t ↦ v (projIcc t₀ t₁ ht.le t)
  have hvtilde_cont : Continuous vtilde :=
    (continuousOn_iff_continuous_domRestrict.mp hv_cont).comp continuous_projIcc
  let f : ℝ → (ℝ × ℝ) → (ℝ × ℝ) := fun t p ↦ clampedControlledField b a γ (vtilde t) p
  have hf_cont_all : Continuous (Function.uncurry f) := by
    let xC : ℝ × (ℝ × ℝ) → ℝ := fun z ↦ c01 z.2.1
    let yC : ℝ × (ℝ × ℝ) → ℝ := fun z ↦ c01 z.2.2
    have hxC : Continuous xC := continuous_c01.comp (continuous_fst.comp continuous_snd)
    have hyC : Continuous yC := continuous_c01.comp (continuous_snd.comp continuous_snd)
    have hmain : Continuous (fun z : ℝ × (ℝ × ℝ) ↦
        (1 - c01 (vtilde z.1)) * (b (xC z) / (1 + a * yC z)) * xC z * yC z) :=
      ((((continuous_const.sub (continuous_c01.comp (hvtilde_cont.comp continuous_fst))).mul
        ((hb_cont.comp_continuous hxC fun _ ↦ c01_mem_Icc _).div
          (continuous_const.add (continuous_const.mul hyC)) fun z ↦ by
            dsimp; linarith [mul_nonneg ha (c01_mem_Icc z.2.2).1])).mul hxC).mul hyC)
    have hsnd : Continuous (fun z : ℝ × (ℝ × ℝ) ↦
        (1 - c01 (vtilde z.1)) * (b (xC z) / (1 + a * yC z)) * xC z * yC z - γ * yC z) :=
      hmain.sub (continuous_const.mul hyC)
    exact (hmain.neg.prodMk hsnd).congr fun z ↦ by
      simp only [Function.uncurry, f, clampedControlledField, controlledBFSIRField_apply, xC, yC,
        Pi.neg_apply]
      exact Prod.ext (by dsimp; ring) rfl
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hb_cont
  let B₀ : ℝ := max B 0
  have hB₀_nn : 0 ≤ B₀ := le_max_right B 0
  let M : ℝ := 2 * B₀ + γ + 1
  have hf_bound : ∀ t : ℝ, ∀ p : ℝ × ℝ, ‖f t p‖ ≤ M := by
    intro t p
    have hc_mem := c01_mem_Icc (vtilde t)
    have h1_mem := c01_mem_Icc p.1
    have h2_mem := c01_mem_Icc p.2
    let m : ℝ := (1 - c01 (vtilde t)) * (b (c01 p.1) / (1 + a * c01 p.2)) * c01 p.1 * c01 p.2
    have hc_abs : |1 - c01 (vtilde t)| ≤ 1 := by
      rw [abs_of_nonneg (by linarith [hc_mem.2])]; linarith [hc_mem.1]
    have hfrac_abs : |b (c01 p.1) / (1 + a * c01 p.2)| ≤ B₀ := by
      rw [abs_div, abs_of_pos (by linarith [mul_nonneg ha h2_mem.1] : 0 < 1 + a * c01 p.2)]
      exact (div_le_self (abs_nonneg _) (by linarith [mul_nonneg ha h2_mem.1])).trans
        ((by simpa only [Real.norm_eq_abs] using hB _ h1_mem : |b (c01 p.1)| ≤ B).trans
          (le_max_left B 0))
    have h1_abs : |c01 p.1| ≤ 1 := by rw [abs_of_nonneg h1_mem.1]; exact h1_mem.2
    have h2_abs : |c01 p.2| ≤ 1 := by rw [abs_of_nonneg h2_mem.1]; exact h2_mem.2
    have hm_abs : |m| ≤ B₀ := by
      have h12 := mul_le_mul hc_abs hfrac_abs (abs_nonneg _) zero_le_one
      have h34 := mul_le_mul h1_abs h2_abs (abs_nonneg _) zero_le_one
      simpa only [m, abs_mul, mul_assoc, one_mul, mul_one] using
        mul_le_mul h12 h34 (by positivity) (by positivity)
    have hγ_abs : |γ * c01 p.2| ≤ γ := by rw [abs_mul, abs_of_pos hγ]; nlinarith
    have hfst_abs : |-m| ≤ M := by rw [abs_neg]; dsimp [M]; linarith
    have hsnd_abs : |m - γ * c01 p.2| ≤ M := (abs_sub _ _).trans (by dsimp [M]; linarith)
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    simp only [f, clampedControlledField, controlledBFSIRField_apply]
    exact max_le (by simpa only [m, neg_mul] using hfst_abs) hsnd_abs
  have ht_sub : 0 ≤ t₁ - t₀ := sub_nonneg.mpr ht.le
  obtain ⟨α, hα_cont, hα_t₀, _, hα_deriv⟩ :=
    ODE.exists_eq_forall_mem_Icc_hasDerivWithinAt_of_continuousOn
      (f := f) (tmin := t₀) (tmax := t₁) (t₀ := t₀) (a := M * (t₁ - t₀) + 1) (L := M)
      ⟨le_rfl, ht.le⟩ (by positivity) (by positivity)
      (by rw [sub_self, max_eq_left ht_sub]; linarith)
      hf_cont_all.continuousOn fun t _ p _ ↦ hf_bound t p
  have hα_mem : ∀ t ∈ Icc t₀ t₁, α t ∈ stateSetS := by
    let E : ℝ → ℝ := fun t ↦ trapEnergy (α t)
    have hE_cont : ContinuousOn E (Icc t₀ t₁) := (continuous_trapEnergy.comp hα_cont).continuousOn
    have hE0 : E t₀ = 0 := by
      dsimp only [E]; rw [hα_t₀]
      exact le_antisymm (trapEnergy_le_zero_iff.mpr hq₀) (trapEnergy_nonneg q₀)
    have hEd : ∀ t ∈ Ioo t₀ t₁, HasDerivAt E (trapEnergyDeriv (α t) (f t (α t))) t := fun t htIoo ↦
      (hasFDerivAt_trapEnergy (α t)).comp_hasDerivAt t
        ((hα_deriv t (Ioo_subset_Icc_self htIoo)).hasDerivAt (Icc_mem_nhds htIoo.1 htIoo.2))
    have hzero := TauCeti.eq_zero_on_interval_of_deriv_le_mul (C := 0) hE_cont
      (fun t htIoo ↦ (hEd t htIoo).differentiableAt) hE0
      (fun t _ ↦ trapEnergy_nonneg (α t)) fun t htIoo ↦ by
        rw [(hEd t htIoo).deriv, zero_mul]
        exact trapEnergyDeriv_clampedControlledField_nonpos hγ (α t)
    exact fun t htIcc ↦ trapEnergy_le_zero_iff.mp (hzero htIcc).le
  refine ⟨α, hα_cont, hα_t₀, hα_mem, fun t htIcc ↦ ?_⟩
  have hf_eq : f t (α t) = controlledBFSIRField b a γ (v t) (α t) := by
    dsimp [f, vtilde]; rw [projIcc_of_mem ht.le htIcc]
    exact clampedControlledField_eq_of_mem (hv_mem t htIcc) (hα_mem t htIcc)
  rw [← hf_eq]; exact hα_deriv t htIcc

private lemma exists_partition_index {τ : ℕ → ℝ} (hτ0 : τ 0 = 0)
    (hτ_tend : Tendsto τ atTop atTop) {t : ℝ} (ht : 0 ≤ t) :
    ∃ k : ℕ, τ k ≤ t ∧ t < τ (k + 1) := by
  classical
  have hex : ∃ n : ℕ, t < τ n := by
    obtain ⟨N, hN⟩ := (tendsto_atTop_atTop.mp hτ_tend) (t + 1)
    exact ⟨N, by linarith [hN N le_rfl]⟩
  let m : ℕ := Nat.find hex
  have hm_spec : t < τ m := Nat.find_spec hex
  have hm_pos : 0 < m := by
    by_contra hm0
    rw [Nat.eq_zero_of_not_pos hm0, hτ0] at hm_spec; linarith
  refine ⟨m - 1, not_lt.mp (Nat.find_min hex (Nat.sub_lt hm_pos Nat.zero_lt_one)), ?_⟩
  rwa [Nat.sub_add_cancel hm_pos]

/-- Global existence of a piecewise-`C¹` solution for any piecewise continuous control `u` and
initial state `p₀ ∈ stateSetS`, assuming only continuity of `b` on `[0, 1]`. -/
theorem exists_piecewiseC1ControlledSol {b : ℝ → ℝ} {a γ : ℝ} (ha : 0 ≤ a) (hγ : 0 < γ)
    (hb_cont : ContinuousOn b (Icc 0 1)) {u : ℝ → ℝ} (hu : IsPiecewiseContinuousControl u)
    {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ stateSetS) :
    ∃ sol : ℝ → ℝ × ℝ, IsPiecewiseC1ControlledSol b a γ u p₀ sol := by
  classical
  obtain ⟨_, τ, hτ0, hτ_mono, hτ_tend, hu_pieces⟩ := hu
  let pieceSpec (k : ℕ) (q : {p : ℝ × ℝ // p ∈ stateSetS}) :=
    exists_localControlledPiece ha hγ hb_cont (hτ_mono (Nat.lt_succ_self k))
      (hu_pieces k).choose_spec.1 (hu_pieces k).choose_spec.2.1 q.2
  let stepFn (k : ℕ) (q : {p : ℝ × ℝ // p ∈ stateSetS}) :
      {p : ℝ × ℝ // p ∈ stateSetS} × (ℝ → ℝ × ℝ) :=
    let α := (pieceSpec k q).choose
    (⟨α (τ (k + 1)), (pieceSpec k q).choose_spec.2.2.1 (τ (k + 1))
      ⟨(hτ_mono (Nat.lt_succ_self k)).le, le_rfl⟩⟩, α)
  let stateSeq : ℕ → {p : ℝ × ℝ // p ∈ stateSetS} :=
    Nat.rec ⟨p₀, hp₀⟩ (fun k q ↦ (stepFn k q).1)
  let seg : ℕ → ℝ → ℝ × ℝ := fun k ↦ (stepFn k (stateSeq k)).2
  have hseg_cont : ∀ k, Continuous (seg k) := fun k ↦ (pieceSpec k (stateSeq k)).choose_spec.1
  have hseg_glue : ∀ k, seg (k + 1) (τ (k + 1)) = seg k (τ (k + 1)) := fun k ↦
    ((pieceSpec (k + 1) (stateSeq (k + 1))).choose_spec.2.1).trans rfl
  have hseg_mem : ∀ k, ∀ t ∈ Icc (τ k) (τ (k + 1)), seg k t ∈ stateSetS := fun k ↦
    (pieceSpec k (stateSeq k)).choose_spec.2.2.1
  have hseg_deriv : ∀ k, ∀ t ∈ Icc (τ k) (τ (k + 1)),
      HasDerivWithinAt (seg k)
        (controlledBFSIRField b a γ ((hu_pieces k).choose t) (seg k t))
        (Icc (τ k) (τ (k + 1))) t := fun k ↦
    (pieceSpec k (stateSeq k)).choose_spec.2.2.2
  let idx : ℝ → ℕ := fun t ↦
    if ht : 0 ≤ t then (exists_partition_index hτ0 hτ_tend ht).choose else 0
  have hidx_bounds : ∀ {t : ℝ} (ht : 0 ≤ t), τ (idx t) ≤ t ∧ t < τ (idx t + 1) := fun ht ↦ by
    simpa only [idx, dite_eq_left ht] using (exists_partition_index hτ0 hτ_tend ht).choose_spec
  let sol : ℝ → ℝ × ℝ := fun t ↦ seg (idx t) t
  have hsol_on_Icc : ∀ k : ℕ, EqOn sol (seg k) (Icc (τ k) (τ (k + 1))) := by
    intro k t ht
    obtain ⟨hlo, hhi⟩ := hidx_bounds ((hτ0 ▸ hτ_mono.monotone (Nat.zero_le k)).trans ht.1)
    rcases eq_or_lt_of_le ht.2 with rfl | hlt
    · have h1 := hτ_mono.le_iff_le.mp hlo; have h2 := hτ_mono.lt_iff_lt.mp hhi
      have heq : idx (τ (k + 1)) = k + 1 := by omega
      simp only [sol, heq]; exact hseg_glue k
    · have h1 := hτ_mono.lt_iff_lt.mp (hlo.trans_lt hlt)
      have h2 := hτ_mono.lt_iff_lt.mp (ht.1.trans_lt hhi)
      have heq : idx t = k := by omega
      simp only [sol, heq]
  have hsol0 : sol 0 = p₀ := by
    have h0_mem : (0 : ℝ) ∈ Icc (τ 0) (τ 1) := ⟨hτ0.le, hτ0 ▸ (hτ_mono Nat.zero_lt_one).le⟩
    calc sol 0 = seg 0 0 := hsol_on_Icc 0 h0_mem
      _ = seg 0 (τ 0) := by rw [hτ0]
      _ = p₀ := (pieceSpec 0 (stateSeq 0)).choose_spec.2.1
  have hsol_mem : ∀ t ∈ Ici (0 : ℝ), sol t ∈ stateSetS := fun t ht ↦ by
    obtain ⟨hlo, hhi⟩ := hidx_bounds ht
    rw [hsol_on_Icc (idx t) ⟨hlo, hhi.le⟩]; exact hseg_mem (idx t) t ⟨hlo, hhi.le⟩
  have hsol_cont : ContinuousOn sol (Ici 0) := by
    intro t ht
    obtain ⟨hlo, hhi⟩ := hidx_bounds ht
    generalize hk_idx : idx t = k at hlo hhi
    have ht_Icc : t ∈ Icc (τ k) (τ (k + 1)) := ⟨hlo, hhi.le⟩
    have hside : ∀ {j : ℕ} {s : Set ℝ}, t ∈ Icc (τ j) (τ (j + 1)) →
        Icc (τ j) (τ (j + 1)) ∈ 𝓝[s] t → ContinuousWithinAt sol s t := fun hj hs ↦
      ((hseg_cont _).continuousWithinAt.congr_of_eventuallyEq
        (eventually_nhdsWithin_of_forall fun r hr ↦ hsol_on_Icc _ hr)
        (hsol_on_Icc _ hj)).mono_left (nhdsWithin_le_of_mem hs)
    rcases eq_or_lt_of_le hlo with hk_eq | hlt
    · rcases k with _ | m
      · have hnhds : Icc (τ 0) (τ 1) ∈ 𝓝[Ici (0 : ℝ)] t := by
          rw [hτ0]
          exact mem_of_superset (inter_mem_nhdsWithin (Ici 0) (Iio_mem_nhds hhi))
            fun r hr ↦ ⟨hr.1, hr.2.le⟩
        exact hside ht_Icc hnhds
      · have htm_Icc : t ∈ Icc (τ m) (τ (m + 1)) :=
          ⟨(hτ_mono (Nat.lt_succ_self m)).le.trans hk_eq.le, hk_eq.ge⟩
        have hleft := hside htm_Icc (mem_of_superset (inter_mem_nhdsWithin (Iic t)
          (Ioi_mem_nhds (hk_eq ▸ hτ_mono (Nat.lt_succ_self m))))
          fun r hr ↦ ⟨hr.2.le, hr.1.trans hk_eq.ge⟩)
        have hright := hside ht_Icc (mem_of_superset
          (inter_mem_nhdsWithin (Ici t) (Iio_mem_nhds hhi))
          fun r hr ↦ ⟨hk_eq.le.trans hr.1, hr.2.le⟩)
        have hunion := hleft.union hright
        rw [Iic_union_Ici, continuousWithinAt_univ] at hunion
        exact hunion.continuousWithinAt
    · exact (((hseg_cont k).continuousWithinAt.congr_of_eventuallyEq
        (eventually_nhdsWithin_of_forall fun r hr ↦ hsol_on_Icc k hr)
        (hsol_on_Icc k ht_Icc)).continuousAt (Icc_mem_nhds hlt hhi)).continuousWithinAt
  refine ⟨sol, isPiecewiseC1ControlledSol_of_hasDerivWithinAt_pieces ha hb_cont hsol0
    hsol_cont hsol_mem τ hτ0 hτ_mono hτ_tend fun k ↦
      ⟨(hu_pieces k).choose, (hu_pieces k).choose_spec.1, (hu_pieces k).choose_spec.2.2,
        fun t ht ↦ ?_⟩⟩
  have hderiv_seg := hseg_deriv k t ht
  rw [← hsol_on_Icc k ht] at hderiv_seg
  exact hderiv_seg.congr (fun s hs ↦ hsol_on_Icc k hs) (hsol_on_Icc k ht)

private lemma eq_zero_on_Icc_of_finite_exceptions {b C : ℝ} {E : ℝ → ℝ} (F : Finset ℝ) :
    ∀ (n : ℕ) (a : ℝ), a ≤ b → (F.filter (fun z ↦ a < z ∧ z < b)).card = n →
      E a = 0 → ContinuousOn E (Icc a b) → (∀ t ∈ Icc a b, 0 ≤ E t) →
      (∀ t ∈ Ioo a b, t ∉ F → DifferentiableAt ℝ E t ∧ deriv E t ≤ C * E t) →
      EqOn E (fun _ ↦ 0) (Icc a b) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro a hab hcard hEa hE_cont hEn hEd
    let S : Finset ℝ := F.filter (fun z ↦ a < z ∧ z < b)
    rcases n with _ | m
    · have hS_empty : S = ∅ := Finset.card_eq_zero.mp hcard
      have hnotF : ∀ t ∈ Ioo a b, t ∉ F := fun t ht htF ↦ by
        have hmem : t ∈ S := Finset.mem_filter.mpr ⟨htF, ht⟩
        rw [hS_empty] at hmem; exact Finset.notMem_empty t hmem
      exact TauCeti.eq_zero_on_interval_of_deriv_le_mul (C := C) hE_cont
        (fun t ht ↦ (hEd t ht (hnotF t ht)).1) hEa hEn
        (fun t ht ↦ (hEd t ht (hnotF t ht)).2)
    · have hS_ne : S.Nonempty := Finset.card_pos.mp (by dsimp [S]; rw [hcard]; exact Nat.succ_pos m)
      let c : ℝ := S.min' hS_ne
      have hc_mem : c ∈ S := Finset.min'_mem S hS_ne
      have hc_bounds : a < c ∧ c < b := (Finset.mem_filter.mp hc_mem).2
      have hS_ac_empty : ∀ t ∈ Ioo a c, t ∉ F := fun t ht htF ↦ by
        have hle := Finset.min'_le S t (Finset.mem_filter.mpr ⟨htF, ht.1, ht.2.trans hc_bounds.2⟩)
        linarith [ht.2]
      have hzero_ac : EqOn E (fun _ ↦ 0) (Icc a c) :=
        TauCeti.eq_zero_on_interval_of_deriv_le_mul (C := C)
          (hE_cont.mono (Icc_subset_Icc_right hc_bounds.2.le))
          (fun t ht ↦ (hEd t ⟨ht.1, ht.2.trans hc_bounds.2⟩ (hS_ac_empty t ht)).1)
          hEa (fun t ht ↦ hEn t ⟨ht.1, ht.2.trans hc_bounds.2.le⟩)
          (fun t ht ↦ (hEd t ⟨ht.1, ht.2.trans hc_bounds.2⟩ (hS_ac_empty t ht)).2)
      let S' : Finset ℝ := F.filter (fun z ↦ c < z ∧ z < b)
      have hS'_sub : S' ⊆ S.erase c := fun z hz ↦ by
        obtain ⟨hzF, hcz, hzb⟩ := Finset.mem_filter.mp hz
        exact Finset.mem_erase.mpr ⟨ne_of_gt hcz,
          Finset.mem_filter.mpr ⟨hzF, hc_bounds.1.trans hcz, hzb⟩⟩
      have hS'_lt : S'.card < m + 1 := by
        have h1 := Finset.card_le_card hS'_sub
        have h2 := Finset.card_erase_of_mem hc_mem
        have h3 : S.card = m + 1 := hcard; omega
      have hzero_cb : EqOn E (fun _ ↦ 0) (Icc c b) :=
        ih S'.card hS'_lt c hc_bounds.2.le rfl (hzero_ac ⟨hc_bounds.1.le, le_rfl⟩)
          (hE_cont.mono (Icc_subset_Icc_left hc_bounds.1.le))
          (fun t ht ↦ hEn t ⟨hc_bounds.1.le.trans ht.1, ht.2⟩)
          (fun t ht htF ↦ hEd t ⟨hc_bounds.1.trans ht.1, ht.2⟩ htF)
      exact fun t ht ↦ (le_total t c).elim (fun htc ↦ hzero_ac ⟨ht.1, htc⟩)
        (fun hct ↦ hzero_cb ⟨hct, ht.2⟩)

private lemma controlledBFSIR_gronwall_bound {a γ uVal x₁ y₁ x₂ y₂ b₁ b₂ bMax : ℝ}
    (ha : 0 ≤ a) (hγ : 0 ≤ γ) (hu : uVal ∈ Icc 0 1)
    (hx₂_nn : 0 ≤ x₂) (hx₂_le : x₂ ≤ 1)
    (hy₁_nn : 0 ≤ y₁) (hy₂_nn : 0 ≤ y₂)
    (hb₂_nn : 0 ≤ b₂) (hb₂_le : b₂ ≤ bMax) (hbMax_nn : 0 ≤ bMax)
    (hdx : 0 ≤ (x₁ - x₂) * (x₁ * b₁ - x₂ * b₂)) :
    2 * (x₁ - x₂) * (-(1 - uVal) * (b₁ / (1 + a * y₁)) * x₁ * y₁ -
        (-(1 - uVal) * (b₂ / (1 + a * y₂)) * x₂ * y₂)) +
      2 * ((x₁ + y₁) - (x₂ + y₂)) * (-γ * (y₁ - y₂)) ≤
      4 * (bMax + γ) * ((x₁ - x₂) ^ 2 + ((x₁ + y₁) - (x₂ + y₂)) ^ 2) := by
  let c : ℝ := 1 - uVal
  have hc_nn : 0 ≤ c := sub_nonneg.mpr hu.2
  have hc_le : c ≤ 1 := by linarith [hu.1]
  have hd₁_ge : 1 ≤ 1 + a * y₁ := by linarith [mul_nonneg ha hy₁_nn]
  have hd₂_ge : 1 ≤ 1 + a * y₂ := by linarith [mul_nonneg ha hy₂_nn]
  have hd₁_pos : 0 < 1 + a * y₁ := by linarith
  have hd₂_pos : 0 < 1 + a * y₂ := by linarith
  have hg_diff : |y₁ / (1 + a * y₁) - y₂ / (1 + a * y₂)| ≤ |y₁ - y₂| := by
    have hdiff_eq : y₁ / (1 + a * y₁) - y₂ / (1 + a * y₂) =
        (y₁ - y₂) / ((1 + a * y₁) * (1 + a * y₂)) := by
      rw [div_sub_div _ _ hd₁_pos.ne' hd₂_pos.ne']; congr 1; ring
    rw [hdiff_eq, abs_div, abs_of_pos (mul_pos hd₁_pos hd₂_pos)]
    exact div_le_self (abs_nonneg _) (by nlinarith)
  have hfx₂_nn : 0 ≤ x₂ * b₂ := mul_nonneg hx₂_nn hb₂_nn
  have hfx₂_le : x₂ * b₂ ≤ bMax :=
    (mul_le_mul_of_nonneg_right hx₂_le hb₂_nn).trans (by simpa only [one_mul] using hb₂_le)
  let dx : ℝ := x₁ - x₂
  let du : ℝ := (x₁ + y₁) - (x₂ + y₂)
  have htermA : c * (2 * dx * (-((x₁ * b₁ - x₂ * b₂) * (y₁ / (1 + a * y₁))))) ≤ 0 := by
    refine mul_nonpos_of_nonneg_of_nonpos hc_nn ?_
    rw [show 2 * dx * (-((x₁ * b₁ - x₂ * b₂) * (y₁ / (1 + a * y₁)))) =
        -(2 * (dx * (x₁ * b₁ - x₂ * b₂)) * (y₁ / (1 + a * y₁))) by ring, neg_nonpos]
    exact mul_nonneg (mul_nonneg zero_le_two hdx) (div_nonneg hy₁_nn hd₁_pos.le)
  have htermB : c * (2 * dx * (-(x₂ * b₂) * (y₁ / (1 + a * y₁) - y₂ / (1 + a * y₂)))) ≤
      3 * bMax * (dx ^ 2 + du ^ 2) := by
    have hbd : |2 * dx * (-(x₂ * b₂) * (y₁ / (1 + a * y₁) - y₂ / (1 + a * y₂)))| =
        2 * |dx| * (x₂ * b₂) * |y₁ / (1 + a * y₁) - y₂ / (1 + a * y₂)| := by
      simp only [abs_mul, abs_neg, abs_of_pos (zero_lt_two : (0 : ℝ) < 2),
        abs_of_nonneg hfx₂_nn]; ring
    have hdy : |y₁ - y₂| ≤ |du| + |dx| := by
      rw [show y₁ - y₂ = du - dx by dsimp [du, dx]; ring]; exact abs_sub _ _
    have h1 : 2 * |dx| * (x₂ * b₂) * |y₁ / (1 + a * y₁) - y₂ / (1 + a * y₂)| ≤
        2 * bMax * |dx| * (|du| + |dx|) := by
      have hmul1 := mul_le_mul_of_nonneg_left hfx₂_le (mul_nonneg zero_le_two (abs_nonneg dx))
      calc _ ≤ (2 * |dx| * bMax) * (|du| + |dx|) := mul_le_mul hmul1 (hg_diff.trans hdy)
              (abs_nonneg _) (mul_nonneg (mul_nonneg zero_le_two (abs_nonneg _)) hbMax_nn)
        _ = 2 * bMax * |dx| * (|du| + |dx|) := by ring
    have hsq_id : 2 * |dx| * (|du| + |dx|) ≤ 3 * (dx ^ 2 + du ^ 2) := by
      nlinarith [sq_nonneg (|dx| - |du|), sq_abs dx, sq_abs du]
    have hinner : 2 * dx * (-(x₂ * b₂) * (y₁ / (1 + a * y₁) - y₂ / (1 + a * y₂))) ≤
        3 * bMax * (dx ^ 2 + du ^ 2) :=
      (le_abs_self _).trans (hbd.symm ▸ h1.trans (by
        linarith [mul_le_mul_of_nonneg_left hsq_id hbMax_nn]))
    calc c * (2 * dx * (-(x₂ * b₂) * (y₁ / (1 + a * y₁) - y₂ / (1 + a * y₂))))
        ≤ c * (3 * bMax * (dx ^ 2 + du ^ 2)) := mul_le_mul_of_nonneg_left hinner hc_nn
      _ ≤ 1 * (3 * bMax * (dx ^ 2 + du ^ 2)) :=
          mul_le_mul_of_nonneg_right hc_le (by positivity)
      _ = 3 * bMax * (dx ^ 2 + du ^ 2) := one_mul _
  have htermC : 2 * du * (-γ * (y₁ - y₂)) ≤ γ * (dx ^ 2 + du ^ 2) := by
    rw [show y₁ - y₂ = du - dx by dsimp [du, dx]; ring,
      show 2 * du * (-γ * (du - dx)) = γ * (-(2 * du ^ 2) + 2 * du * dx) by ring]
    exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (dx - du)]) hγ
  have hfull : 2 * dx * (-(1 - uVal) * (b₁ / (1 + a * y₁)) * x₁ * y₁ -
      (-(1 - uVal) * (b₂ / (1 + a * y₂)) * x₂ * y₂)) + 2 * du * (-γ * (y₁ - y₂)) =
      c * (2 * dx * (-((x₁ * b₁ - x₂ * b₂) * (y₁ / (1 + a * y₁))))) +
        c * (2 * dx * (-(x₂ * b₂) * (y₁ / (1 + a * y₁) - y₂ / (1 + a * y₂)))) +
        2 * du * (-γ * (y₁ - y₂)) := by
    change 2 * dx * (-c * (b₁ / (1 + a * y₁)) * x₁ * y₁ -
      (-c * (b₂ / (1 + a * y₂)) * x₂ * y₂)) + 2 * du * (-γ * (y₁ - y₂)) = _
    ring
  have hE_nn : 0 ≤ dx ^ 2 + du ^ 2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
  change 2 * dx * (-(1 - uVal) * (b₁ / (1 + a * y₁)) * x₁ * y₁ -
      (-(1 - uVal) * (b₂ / (1 + a * y₂)) * x₂ * y₂)) + 2 * du * (-γ * (y₁ - y₂)) ≤
    4 * (bMax + γ) * (dx ^ 2 + du ^ 2)
  rw [hfull]
  linarith [htermA, htermB, htermC, mul_nonneg hbMax_nn hE_nn, mul_nonneg hγ hE_nn]

/-- Partition-independent uniqueness: any two piecewise-`C¹` controlled solutions starting from
the same initial state under the same `[0, 1]`-valued control `u` coincide on `[0, ∞)`. -/
theorem piecewiseC1ControlledSol_eqOn {b : ℝ → ℝ} {a γ : ℝ} (ha : 0 ≤ a) (hγ : 0 < γ)
    (hb_pos : ∀ x ∈ Icc 0 1, 0 < b x) (hb_mono : MonotoneOn b (Icc 0 1))
    {u : ℝ → ℝ} (hu_mem : ∀ t ∈ Ici (0 : ℝ), u t ∈ Icc 0 1)
    {p₀ : ℝ × ℝ} {sol₁ sol₂ : ℝ → ℝ × ℝ}
    (hsol₁ : IsPiecewiseC1ControlledSol b a γ u p₀ sol₁)
    (hsol₂ : IsPiecewiseC1ControlledSol b a γ u p₀ sol₂) :
    EqOn sol₁ sol₂ (Ici 0) := by
  classical
  intro t ht
  let T : ℝ := t + 1
  have hT_pos : 0 < T := by dsimp [T]; linarith [show 0 ≤ t from ht]
  obtain ⟨h0₁, hcont₁, hmem₁, τ₁, hτ₁0, _, hτ₁_tend, hderiv₁⟩ := hsol₁
  obtain ⟨h0₂, hcont₂, hmem₂, τ₂, hτ₂0, _, hτ₂_tend, hderiv₂⟩ := hsol₂
  obtain ⟨N₁, hN₁⟩ := (tendsto_atTop_atTop.mp hτ₁_tend) T
  obtain ⟨N₂, hN₂⟩ := (tendsto_atTop_atTop.mp hτ₂_tend) T
  let F : Finset ℝ := (Finset.range N₁).image τ₁ ∪ (Finset.range N₂).image τ₂
  let x₁ : ℝ → ℝ := fun s ↦ (sol₁ s).1
  let y₁ : ℝ → ℝ := fun s ↦ (sol₁ s).2
  let x₂ : ℝ → ℝ := fun s ↦ (sol₂ s).1
  let y₂ : ℝ → ℝ := fun s ↦ (sol₂ s).2
  let E : ℝ → ℝ := fun s ↦ (x₁ s - x₂ s) ^ 2 + ((x₁ s + y₁ s) - (x₂ s + y₂ s)) ^ 2
  have hE_cont : ContinuousOn E (Icc 0 T) := by
    have hx₁ : ContinuousOn x₁ (Icc 0 T) :=
      (continuous_fst.comp_continuousOn hcont₁).mono Icc_subset_Ici_self
    have hy₁ : ContinuousOn y₁ (Icc 0 T) :=
      (continuous_snd.comp_continuousOn hcont₁).mono Icc_subset_Ici_self
    have hx₂ : ContinuousOn x₂ (Icc 0 T) :=
      (continuous_fst.comp_continuousOn hcont₂).mono Icc_subset_Ici_self
    have hy₂ : ContinuousOn y₂ (Icc 0 T) :=
      (continuous_snd.comp_continuousOn hcont₂).mono Icc_subset_Ici_self
    exact ((hx₁.sub hx₂).pow 2).add (((hx₁.add hy₁).sub (hx₂.add hy₂)).pow 2)
  have hE0 : E 0 = 0 := by
    simp only [E, x₁, y₁, x₂, y₂, h0₁, h0₂, sub_self, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, add_zero]
  have hEn : ∀ s ∈ Icc 0 T, 0 ≤ E s := fun _ _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hEd : ∀ s ∈ Ioo 0 T, s ∉ F →
      DifferentiableAt ℝ E s ∧ deriv E s ≤ 4 * (b 1 + γ) * E s := by
    intro s hs hsF
    have hopen : ∀ {τ : ℕ → ℝ} {N : ℕ}, τ 0 = 0 → Tendsto τ atTop atTop →
        (∀ n ≥ N, T ≤ τ n) → (Finset.range N).image τ ⊆ F →
        ∃ k, s ∈ Ioo (τ k) (τ (k + 1)) := by
      intro τ N hτ0 hτ_tend hN hsubF
      obtain ⟨k, hk_le, hk_lt⟩ := exists_partition_index hτ0 hτ_tend hs.1.le
      rcases eq_or_lt_of_le hk_le with rfl | hgt
      · exfalso
        have hk_lt_N : k < N := by
          by_contra hle; linarith [hN k (not_lt.mp hle), hs.2]
        exact hsF (hsubF (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk_lt_N, rfl⟩))
      · exact ⟨k, hgt, hk_lt⟩
    obtain ⟨k₁, hk₁⟩ := hopen hτ₁0 hτ₁_tend hN₁ Finset.subset_union_left
    obtain ⟨k₂, hk₂⟩ := hopen hτ₂0 hτ₂_tend hN₂ Finset.subset_union_right
    have hcomp : ∀ {sol : ℝ → ℝ × ℝ},
        HasDerivAt sol (controlledBFSIRField b a γ (u s) (sol s)) s →
        HasDerivAt (fun r ↦ (sol r).1)
          (-(1 - u s) * (b (sol s).1 / (1 + a * (sol s).2)) * (sol s).1 * (sol s).2) s ∧
        HasDerivAt (fun r ↦ (sol r).2)
          ((1 - u s) * (b (sol s).1 / (1 + a * (sol s).2)) * (sol s).1 * (sol s).2 -
            γ * (sol s).2) s := fun h ↦
      ⟨((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s h).congr_deriv
          (by rw [controlledBFSIRField_def]; rfl),
       ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s h).congr_deriv
          (by rw [controlledBFSIRField_def]; rfl)⟩
    obtain ⟨hx₁', hy₁'⟩ := hcomp ((hderiv₁ k₁).2 s hk₁)
    obtain ⟨hx₂', hy₂'⟩ := hcomp ((hderiv₂ k₂).2 s hk₂)
    have hsum₁ : HasDerivAt (fun r ↦ x₁ r + y₁ r) (-γ * y₁ s) s :=
      (hx₁'.add hy₁').congr_deriv (by ring)
    have hsum₂ : HasDerivAt (fun r ↦ x₂ r + y₂ r) (-γ * y₂ s) s :=
      (hx₂'.add hy₂').congr_deriv (by ring)
    have hE_at : HasDerivAt E
        (2 * (x₁ s - x₂ s) *
            (-(1 - u s) * (b (x₁ s) / (1 + a * y₁ s)) * x₁ s * y₁ s -
              (-(1 - u s) * (b (x₂ s) / (1 + a * y₂ s)) * x₂ s * y₂ s)) +
          2 * ((x₁ s + y₁ s) - (x₂ s + y₂ s)) * (-γ * (y₁ s - y₂ s))) s :=
      (((hx₁'.fun_sub hx₂').fun_pow 2).congr_deriv (by ring)).add
        (((hsum₁.fun_sub hsum₂).fun_pow 2).congr_deriv (by ring))
    refine ⟨hE_at.differentiableAt, ?_⟩
    rw [hE_at.deriv]
    have hm₁ := mem_Icc_of_mem_stateSetS (hmem₁ s hs.1.le)
    have hm₂ := mem_Icc_of_mem_stateSetS (hmem₂ s hs.1.le)
    have hdx : 0 ≤ (x₁ s - x₂ s) * (x₁ s * b (x₁ s) - x₂ s * b (x₂ s)) := by
      rcases le_total (x₂ s) (x₁ s) with hle | hle
      · exact mul_nonneg (sub_nonneg.mpr hle) (sub_nonneg.mpr
          (mul_le_mul hle (hb_mono hm₂.1 hm₁.1 hle) (hb_pos _ hm₂.1).le hm₁.1.1))
      · rw [show (x₁ s - x₂ s) * (x₁ s * b (x₁ s) - x₂ s * b (x₂ s)) =
          (x₂ s - x₁ s) * (x₂ s * b (x₂ s) - x₁ s * b (x₁ s)) by ring]
        exact mul_nonneg (sub_nonneg.mpr hle) (sub_nonneg.mpr
          (mul_le_mul hle (hb_mono hm₁.1 hm₂.1 hle) (hb_pos _ hm₁.1).le hm₂.1.1))
    exact controlledBFSIR_gronwall_bound ha hγ.le (hu_mem s hs.1.le) hm₂.1.1 hm₂.1.2
      hm₁.2.1 hm₂.2.1 (hb_pos _ hm₂.1).le (hb_mono hm₂.1 ⟨zero_le_one, le_rfl⟩ hm₂.1.2)
      (hb_pos 1 ⟨zero_le_one, le_rfl⟩).le hdx
  have hzero := eq_zero_on_Icc_of_finite_exceptions (b := T) (C := 4 * (b 1 + γ))
    F (F.filter (fun z ↦ 0 < z ∧ z < T)).card 0 hT_pos.le rfl hE0 hE_cont hEn hEd
  have hEt : E t = 0 := hzero ⟨ht, by dsimp [T]; linarith⟩
  have hsq0 : ∀ u v : ℝ, u ^ 2 + v ^ 2 = 0 → u = 0 ∧ v = 0 := fun u v h ↦
    ⟨sq_eq_zero_iff.mp (by nlinarith [sq_nonneg u, sq_nonneg v]),
     sq_eq_zero_iff.mp (by nlinarith [sq_nonneg u, sq_nonneg v])⟩
  obtain ⟨hx_eq, hu_eq⟩ := hsq0 _ _ hEt
  ext
  · exact sub_eq_zero.mp hx_eq
  · dsimp only [x₁, y₁, x₂, y₂] at hx_eq hu_eq ⊢; linarith

/-- Global well-posedness of the controlled BF-SIR ODE: for every initial state `p₀ ∈ stateSetS`
and every piecewise continuous control `u`, there exists a unique piecewise-`C¹` solution on
`[0, ∞)` remaining in `stateSetS`. -/
theorem existsUnique_piecewiseC1ControlledSol {b : ℝ → ℝ} {a γ : ℝ} (ha : 0 ≤ a) (hγ : 0 < γ)
    (hb_pos : ∀ x ∈ Icc 0 1, 0 < b x) (hb_mono : MonotoneOn b (Icc 0 1))
    (hb_cont : ContinuousOn b (Icc 0 1)) {u : ℝ → ℝ} (hu : IsPiecewiseContinuousControl u)
    {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ stateSetS) :
    ∃ sol : ℝ → ℝ × ℝ, IsPiecewiseC1ControlledSol b a γ u p₀ sol ∧
      ∀ sol', IsPiecewiseC1ControlledSol b a γ u p₀ sol' → EqOn sol' sol (Ici 0) := by
  obtain ⟨sol, hsol⟩ := exists_piecewiseC1ControlledSol ha hγ hb_cont hu hp₀
  exact ⟨sol, hsol,
    fun _ hsol' ↦ piecewiseC1ControlledSol_eqOn ha hγ hb_pos hb_mono hu.1 hsol' hsol⟩

/-- Canonical piecewise-`C¹` controlled trajectory starting from `p₀ ∈ stateSetS` under `u`. -/
noncomputable def controlledBFSIRTraj (b : ℝ → ℝ) (a γ : ℝ) (u : ℝ → ℝ) (p₀ : ℝ × ℝ) :
    ℝ → ℝ × ℝ :=
  let _ := Classical.propDecidable
  if h : ∃ sol : ℝ → ℝ × ℝ, IsPiecewiseC1ControlledSol b a γ u p₀ sol
  then h.choose
  else fun _ ↦ p₀

/-- The canonical trajectory `controlledBFSIRTraj` satisfies `IsPiecewiseC1ControlledSol` on
`[0, ∞)`. -/
theorem controlledBFSIRTraj_spec {b : ℝ → ℝ} {a γ : ℝ} (ha : 0 ≤ a) (hγ : 0 < γ)
    (hb_cont : ContinuousOn b (Icc 0 1)) {u : ℝ → ℝ} (hu : IsPiecewiseContinuousControl u)
    {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ stateSetS) :
    IsPiecewiseC1ControlledSol b a γ u p₀ (controlledBFSIRTraj b a γ u p₀) := by
  classical
  have hex := exists_piecewiseC1ControlledSol ha hγ hb_cont hu hp₀
  simpa only [controlledBFSIRTraj, dite_eq_left hex] using hex.choose_spec

/-- Any piecewise-`C¹` controlled solution agrees with `controlledBFSIRTraj` on `[0, ∞)`. -/
theorem eq_controlledBFSIRTraj_of_isPiecewiseC1ControlledSol {b : ℝ → ℝ} {a γ : ℝ}
    (ha : 0 ≤ a) (hγ : 0 < γ) (hb_pos : ∀ x ∈ Icc 0 1, 0 < b x) (hb_mono : MonotoneOn b (Icc 0 1))
    (hb_cont : ContinuousOn b (Icc 0 1)) {u : ℝ → ℝ} (hu : IsPiecewiseContinuousControl u)
    {p₀ : ℝ × ℝ} {sol : ℝ → ℝ × ℝ} (hsol : IsPiecewiseC1ControlledSol b a γ u p₀ sol) :
    EqOn sol (controlledBFSIRTraj b a γ u p₀) (Ici 0) :=
  piecewiseC1ControlledSol_eqOn ha hγ hb_pos hb_mono hu.1 hsol
    (controlledBFSIRTraj_spec ha hγ hb_cont hu (hsol.apply_zero ▸ hsol.mem_domain le_rfl))

/-- Under the zero control `u ≡ 0`, `controlledBFSIRTraj` coincides with `bfSirTraj` on
`[0, ∞)`. -/
theorem controlledBFSIRTraj_const_zero {b : ℝ → ℝ} {a γ : ℝ} (ha : 0 ≤ a) (hγ : 0 < γ)
    (hb_pos : ∀ x ∈ Icc 0 1, 0 < b x) (hb_mono : MonotoneOn b (Icc 0 1))
    (hb_cont : ContinuousOn b (Icc 0 1)) {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ stateSetS) :
    EqOn (controlledBFSIRTraj b a γ 0 p₀) (bfSirTraj b a γ p₀) (Ici 0) :=
  (eq_controlledBFSIRTraj_of_isPiecewiseC1ControlledSol ha hγ hb_pos hb_mono hb_cont
    isPiecewiseContinuousControl_zero
    (isPiecewiseC1ControlledSol_of_isBFSIRSol ha hb_cont
      (bfSirTraj_spec ha hγ hb_cont hp₀))).symm

/-- Under the full-lockdown control `u ≡ 1`, `controlledBFSIRTraj` is `(p₀.1, p₀.2 * exp (-γ t))`
on `[0, ∞)`. -/
theorem controlledBFSIRTraj_const_one {b : ℝ → ℝ} {a γ : ℝ} (ha : 0 ≤ a) (hγ : 0 < γ)
    (hb_pos : ∀ x ∈ Icc 0 1, 0 < b x) (hb_mono : MonotoneOn b (Icc 0 1))
    (hb_cont : ContinuousOn b (Icc 0 1)) {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ stateSetS) :
    EqOn (controlledBFSIRTraj b a γ 1 p₀) (fun t ↦ (p₀.1, p₀.2 * Real.exp (-γ * t))) (Ici 0) := by
  let sol : ℝ → ℝ × ℝ := fun t ↦ (p₀.1, p₀.2 * Real.exp (-γ * t))
  have hcont : ContinuousOn sol (Ici 0) :=
    (continuous_const.prodMk (continuous_const.mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)))).continuousOn
  have hmem : ∀ t ∈ Ici (0 : ℝ), sol t ∈ stateSetS := fun t ht ↦ by
    rw [mem_stateSetS_iff]
    have ht0 : 0 ≤ t := ht
    have hexp_le : Real.exp (-γ * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have hp₀_S := mem_stateSetS_iff.mp hp₀
    exact ⟨hp₀_S.1, mul_nonneg hp₀_S.2.1 (Real.exp_pos _).le,
      by nlinarith [mul_le_of_le_one_right hp₀_S.2.1 hexp_le, hp₀_S.2.2]⟩
  have hsol : IsPiecewiseC1ControlledSol b a γ 1 p₀ sol := by
    refine isPiecewiseC1ControlledSol_of_hasDerivAt_pieces ha hb_cont (by simp [sol]) hcont hmem
      (fun k : ℕ ↦ (k : ℝ)) Nat.cast_zero Nat.strictMono_cast tendsto_natCast_atTop_atTop
      fun _ ↦ ⟨1, continuousOn_const, fun _ _ ↦ rfl, fun t _ ↦ ?_⟩
    have hexp' := (((hasDerivAt_id' t).const_mul (-γ)).exp).const_mul p₀.2
    have hpair : HasDerivAt sol (0, -γ * (p₀.2 * Real.exp (-γ * t))) t :=
      (hasDerivAt_const t p₀.1).prodMk (hexp'.congr_deriv (by ring))
    simpa only [Pi.one_apply, controlledBFSIRField_one_control, sol] using hpair
  exact (eq_controlledBFSIRTraj_of_isPiecewiseC1ControlledSol ha hγ hb_pos hb_mono hb_cont
    isPiecewiseContinuousControl_one hsol).symm

end WellPosedness

/-! ### 2. Infinite-Horizon Control Cost Functional -/

section ControlCost

/-- Infinite-horizon control cost `J(u) = ∫_0^{+∞} u(t) dt` taking values in `[0, +∞]`. -/
def controlCost (u : ℝ → ℝ) : ℝ≥0∞ := ∫⁻ t in Ici (0 : ℝ), ENNReal.ofReal (u t)

/-- Defining equality for `controlCost`. -/
theorem controlCost_def (u : ℝ → ℝ) : controlCost u = ∫⁻ t in Ici (0 : ℝ), ENNReal.ofReal (u t) :=
    rfl

/-- The zero control has zero cost. -/
@[simp] theorem controlCost_zero : controlCost (0 : ℝ → ℝ) = 0 := by simp [controlCost_def]

/-- The constant-zero control function has zero cost. -/
@[simp] theorem controlCost_const_zero : controlCost (fun _ : ℝ ↦ (0 : ℝ)) = 0 := controlCost_zero

/-- Monotonicity of `controlCost` under pointwise comparison on `[0, ∞)`. -/
theorem controlCost_mono {u v : ℝ → ℝ} (huv : ∀ t ∈ Ici (0 : ℝ), u t ≤ v t) :
    controlCost u ≤ controlCost v :=
  setLIntegral_mono' measurableSet_Ici fun _ ht ↦ ENNReal.ofReal_le_ofReal (huv _ ht)

/-- Congruence of `controlCost` for controls agreeing on `[0, ∞)`. -/
theorem controlCost_congr {u v : ℝ → ℝ} (huv : EqOn u v (Ici 0)) : controlCost u = controlCost v :=
  setLIntegral_congr_fun measurableSet_Ici fun _ ht ↦ congrArg ENNReal.ofReal (huv ht)

/-- Congruence of `controlCost` for controls agreeing outside a countable set on `[0, ∞)`. -/
theorem controlCost_congr_of_countable {u v : ℝ → ℝ} {S : Set ℝ} (hS : S.Countable)
    (huv : ∀ t ∈ Ici (0 : ℝ) \ S, u t = v t) : controlCost u = controlCost v :=
  setLIntegral_congr_fun_ae measurableSet_Ici
    ((hS.ae_notMem volume).mono fun _ htS ht ↦ congrArg ENNReal.ofReal (huv _ ⟨ht, htS⟩))

/-- A strictly positive constant control has infinite cost. -/
theorem controlCost_const_pos {c : ℝ} (hc : 0 < c) : controlCost (fun _ ↦ c) = ⊤ := by
  rw [controlCost_def, setLIntegral_const, Real.volume_Ici,
    ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc).ne']

/-- When `u` is nonnegative and interval integrable on `[0, T]` (`0 ≤ T`) and vanishes on
`(T, ∞)`, `controlCost u` equals `ENNReal.ofReal (∫ t in 0..T, u t)`. -/
theorem controlCost_eq_of_intervalIntegrable {u : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hu_nn : ∀ t ∈ Icc 0 T, 0 ≤ u t) (hzero : ∀ t ∈ Ioi T, u t = 0)
    (hint : IntervalIntegrable u volume 0 T) :
    controlCost u = ENNReal.ofReal (∫ t in (0 : ℝ)..T, u t) := by
  have hsplit : Ici (0 : ℝ) = Icc 0 T ∪ Ioi T := Set.ext fun t ↦ by
    simp only [mem_Ici, mem_union, mem_Icc, mem_Ioi]
    exact ⟨fun ht ↦ (le_or_gt t T).imp (fun hle ↦ ⟨ht, hle⟩) id,
      fun h ↦ h.elim (fun h1 ↦ h1.1) (fun h2 ↦ hT.trans h2.le)⟩
  have hdisj : Disjoint (Icc (0 : ℝ) T) (Ioi T) :=
    disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1.2 h2
  have hIoi_zero : ∫⁻ t in Ioi T, ENNReal.ofReal (u t) = 0 := by
    rw [setLIntegral_congr_fun measurableSet_Ioi (g := fun _ ↦ (0 : ℝ≥0∞))
      fun t ht ↦ by simp [hzero t ht], lintegral_zero]
  rw [controlCost_def, hsplit, lintegral_union measurableSet_Ioi hdisj, hIoi_zero, add_zero,
    Measure.restrict_congr_set Ioc_ae_eq_Icc.symm,
    ← ofReal_integral_eq_lintegral_ofReal
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT).1 hint)
      (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
          exact hu_nn t ⟨ht.1.le, ht.2⟩),
    intervalIntegral.integral_of_le hT]

/-- When `u` is nonnegative and continuous on `[0, T]` (`0 ≤ T`) and vanishes on `(T, ∞)`,
`controlCost u` equals `ENNReal.ofReal (∫ t in 0..T, u t)`. -/
theorem controlCost_eq_of_continuousOn {u : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hu_nn : ∀ t ∈ Icc 0 T, 0 ≤ u t) (hzero : ∀ t ∈ Ioi T, u t = 0)
    (hu_cont : ContinuousOn u (Icc 0 T)) :
    controlCost u = ENNReal.ofReal (∫ t in (0 : ℝ)..T, u t) :=
  controlCost_eq_of_intervalIntegrable hT hu_nn hzero (hu_cont.intervalIntegrable_of_Icc hT)

/-- When a piecewise continuous control `u` vanishes on `(T, ∞)` (`0 ≤ T`), its cost equals
`ENNReal.ofReal (∫ t in 0..T, u t)`. -/
theorem controlCost_eq_of_eq_on_Icc {u : ℝ → ℝ} {T : ℝ} (hu : IsPiecewiseContinuousControl u)
    (hT : 0 ≤ T) (hzero : ∀ t ∈ Ioi T, u t = 0) :
    controlCost u = ENNReal.ofReal (∫ t in (0 : ℝ)..T, u t) :=
  controlCost_eq_of_intervalIntegrable hT (fun _ ht ↦ (hu.mem_Icc ht.1).1) hzero
    (hu.intervalIntegrable le_rfl hT)

/-- A piecewise continuous control vanishing on `(T, ∞)` (`0 ≤ T`) has finite cost. -/
theorem controlCost_lt_top_of_eq_zero_Ioi {u : ℝ → ℝ} {T : ℝ}
    (hu : IsPiecewiseContinuousControl u) (hT : 0 ≤ T) (hzero : ∀ t ∈ Ioi T, u t = 0) :
    controlCost u < ⊤ :=
  (controlCost_eq_of_eq_on_Icc hu hT hzero).trans_lt ENNReal.ofReal_lt_top

end ControlCost

end Papers.arxiv_2509_12257
