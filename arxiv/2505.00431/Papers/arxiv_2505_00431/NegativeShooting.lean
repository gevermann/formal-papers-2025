module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julián López-Gómez, Eduardo
   Muñoz-Hernández, Fabio Zanolin, "Global multiplicity results in a Moore–Nehari type problem
   with a spectral parameter", arXiv:2505.00431, https://arxiv.org/abs/2505.00431, DOI:
   https://doi.org/10.1016/j.jde.2025.113628. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_00431.NegativeLinearFlow

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Papers.arxiv_2505_00431.SymmetricUnique
import TauCeti.Topology.Order.ProjIcc

/-!
# Asymmetric Positive Multiplicity for Negative Spectral Parameters (`LGMHZ_25`, Section 4)

Formalizes the first-quadrant linear-flow shooting connection
(`exists_firstQuadrant_connecting_pair`), the three-piece asymmetric shooting constructor
`negAsymmShootingSol`, Theorem `\ref{th4.1}` (`exists_asymm_pos_multiplicity_of_neg_lam`),
Finding `(F2)` (`finding_F2_neg_multiplicity`), and a concrete non-vacuity witness at `p = 2`,
`h = 1 / 2` under standard Lean axioms.

## Main declarations

* `exists_firstQuadrant_connecting_pair`: Poincaré–Miranda connection of forward and backward
  shooting curves in the open first quadrant via `linearNegFlow lam h`.
* `negAsymmShootingSol`, `isAsymmPosMooreNehariSol_negAsymmShootingSol`: three-piece asymmetric
  positive shooting solution for `lam < 0`.
* `exists_asymm_pos_multiplicity_fn_of_neg_lam`, `exists_asymm_pos_multiplicity_of_neg_lam`:
  Theorem `\ref{th4.1}` (at least two distinct asymmetric positive solutions for `lam ≤ lamTilde`).
* `finding_F2_neg_multiplicity`: Finding `(F2)` (at least three pairwise distinct positive
  solutions for `lam ≤ lamTilde < π²`).
* `exists_neg_multiplicity_witness`: concrete non-vacuity witness at `p = 2`, `h = 1 / 2`.

## Source correspondence

Source: `LGMHZ_25.tex` (`arXiv:2505.00431`):
- Section 4 (`\label{th4.1}`, lines 1339–1446) and Section 1 Finding `(F2)` (lines 223–224):
  `negAsymmShootingSol`, `isAsymmPosMooreNehariSol_negAsymmShootingSol`,
  `exists_asymm_pos_multiplicity_fn_of_neg_lam`, `exists_asymm_pos_multiplicity_of_neg_lam`,
  `finding_F2_neg_multiplicity`.

## Formalization Notes

None (the Section 4 typographical slips in lines 1321 and 1334 are documented in
`Papers.arxiv_2505_00431.NegativeShootingCurve`).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Real Set Topology
open scoped ContDiff intervalIntegral

namespace Papers.arxiv_2505_00431

/-! ### 1. Existence of First-Quadrant Connecting Pair -/

/-- For every `1 < p`, `h ∈ (0, 1)`, and `lam ≤ lamStar`, there exist initial and terminal
shooting velocities `v ∈ (0, halfTurnVel p lam h)` and
`vTilde ∈ (halfTurnVel p lam h, fullTurnVel p lam h)` whose forward and backward shooting
states in the open first quadrant are connected in exact time `h` by `linearNegFlow lam h`. -/
theorem exists_firstQuadrant_connecting_pair {p h : ℝ} (hp : 1 < p)
    (hh : h ∈ Ioo (0 : ℝ) 1) :
    ∃ lamStar < (0 : ℝ), ∀ lam ≤ lamStar,
      ∃ v ∈ Ioo (0 : ℝ) (halfTurnVel p lam h),
      ∃ vTilde ∈ Ioo (halfTurnVel p lam h) (fullTurnVel p lam h),
        linearNegFlow lam h (forwardShootingMap p lam ((1 - h) / 2) v) =
          backwardShootingMap p lam ((1 + h) / 2) (-vTilde) := by
  obtain ⟨lamStar, hlamStar_neg, hthresh⟩ := exists_threshold_neg_lam_linearTime_lt hp hh
  refine ⟨lamStar, hlamStar_neg, fun lam hlam_le ↦ ?_⟩
  have hlam : lam < 0 := hlam_le.trans_lt hlamStar_neg
  have hnl : 0 < -lam := neg_pos.mpr hlam
  set μ := Real.sqrt (-lam)
  have hμ_pos : 0 < μ := Real.sqrt_pos.mpr hnl
  set a := (1 - h) / 2
  have ha_pos : 0 < a := by dsimp [a]; linarith [hh.2]
  set u₁ := halfTurnPeak p lam h
  set v₁ := halfTurnVel p lam h
  set v₀ := fullTurnVel p lam h
  have hu₁_pos : 0 < u₁ := halfTurnPeak_pos hp hlam hh
  have hv₁_pos : 0 < v₁ := (halfTurnVel_spec hp hlam hh).1
  have hv₀_pos : 0 < v₀ := (fullTurnVel_spec hp hlam hh).1
  have hv₁_lt_v₀ : v₁ < v₀ := halfTurnVel_lt_fullTurnVel hp hlam hh
  obtain ⟨_, hQ1, hv₁_eq, hQ4, hv₀_eq⟩ := forwardShootingMap_quadrants hp hlam hh
  let uFwd : ℝ → ℝ := fun v ↦ (forwardShootingMap p lam a v).1
  let wFwd : ℝ → ℝ := fun v ↦ (forwardShootingMap p lam a v).2
  let ξPlus : ℝ → ℝ := fun v ↦ wFwd v + μ * uFwd v
  let ηPlus : ℝ → ℝ := fun v ↦ wFwd v - μ * uFwd v
  let ξMinus : ℝ → ℝ := fun vTilde ↦ -wFwd vTilde + μ * uFwd vTilde
  let ηMinus : ℝ → ℝ := fun vTilde ↦ -wFwd vTilde - μ * uFwd vTilde
  have hmap_cont : ContinuousOn (forwardShootingMap p lam a) (Icc 0 v₀) :=
    continuousOn_forwardShootingMap hp hlam hh ha_pos.le
  have hu_cont : ContinuousOn uFwd (Icc 0 v₀) := continuous_fst.comp_continuousOn hmap_cont
  have hw_cont : ContinuousOn wFwd (Icc 0 v₀) := continuous_snd.comp_continuousOn hmap_cont
  have hξPlus_cont : ContinuousOn ξPlus (Icc 0 v₀) :=
    hw_cont.add (continuousOn_const.mul hu_cont)
  have hηPlus_cont : ContinuousOn ηPlus (Icc 0 v₀) :=
    hw_cont.sub (continuousOn_const.mul hu_cont)
  have hξMinus_cont : ContinuousOn ξMinus (Icc 0 v₀) :=
    hw_cont.neg.add (continuousOn_const.mul hu_cont)
  have hηMinus_cont : ContinuousOn ηMinus (Icc 0 v₀) :=
    hw_cont.neg.sub (continuousOn_const.mul hu_cont)
  have hξPlus_pos : ∀ v ∈ Ioc 0 v₁, 0 < ξPlus v := by
    intro v hv
    rcases lt_or_eq_of_le hv.2 with hlt | rfl
    · obtain ⟨hu_p, hw_p⟩ := hQ1 v ⟨hv.1, hlt⟩
      dsimp [ξPlus]; linarith [mul_pos hμ_pos hu_p]
    · dsimp [ξPlus, uFwd, wFwd]; rw [hv₁_eq]
      change 0 < 0 + μ * u₁; linarith [mul_pos hμ_pos hu₁_pos]
  have hratioPlus_bounds : ∀ v ∈ Ioc 0 v₁,
      -1 ≤ ηPlus v / ξPlus v ∧ ηPlus v / ξPlus v ≤ 1 := by
    intro v hv
    have hξp := hξPlus_pos v hv
    have hu_nn : 0 ≤ uFwd v := by
      rcases lt_or_eq_of_le hv.2 with hlt | rfl
      · exact (hQ1 v ⟨hv.1, hlt⟩).1.le
      · dsimp [uFwd]; rw [hv₁_eq]; exact hu₁_pos.le
    have hw_nn : 0 ≤ wFwd v := by
      rcases lt_or_eq_of_le hv.2 with hlt | rfl
      · exact (hQ1 v ⟨hv.1, hlt⟩).2.le
      · dsimp [wFwd]; rw [hv₁_eq]
    rw [le_div_iff₀ hξp, div_le_iff₀ hξp]
    dsimp [ξPlus, ηPlus]
    exact ⟨by linarith, by linarith [mul_nonneg hμ_pos.le hu_nn]⟩
  have hξMinus_pos : ∀ vTilde ∈ Icc v₁ v₀, 0 < ξMinus vTilde := by
    intro vTilde hvT
    rcases eq_or_lt_of_le hvT.1 with rfl | hgt
    · dsimp [ξMinus, uFwd, wFwd]; rw [hv₁_eq]
      change 0 < -0 + μ * u₁; linarith [mul_pos hμ_pos hu₁_pos]
    · rcases eq_or_lt_of_le hvT.2 with rfl | hlt
      · dsimp [ξMinus, uFwd, wFwd]; rw [hv₀_eq]
        change 0 < -(-v₀) + μ * 0; linarith
      · obtain ⟨hu_p, hw_n⟩ := hQ4 vTilde ⟨hgt, hlt⟩
        dsimp [ξMinus]; linarith [mul_pos hμ_pos hu_p]
  have hsub_v1_v0 : Icc v₁ v₀ ⊆ Icc 0 v₀ := Icc_subset_Icc_left hv₁_pos.le
  obtain ⟨vMinIdx, hvMinIdx_mem, hvMinIdx_min⟩ :=
    isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hv₁_lt_v₀.le)
      (hξMinus_cont.mono hsub_v1_v0)
  set c₀ := ξMinus vMinIdx
  have hc₀_pos : 0 < c₀ := hξMinus_pos vMinIdx hvMinIdx_mem
  have hξPlus_0 : ξPlus 0 = 0 := by
    dsimp [ξPlus, uFwd, wFwd]; rw [forwardShootingMap_of_nonpos le_rfl]; simp
  have hex_vMin : ∃ vMin ∈ Ioo 0 v₁, Real.exp (μ * h) * ξPlus vMin < c₀ := by
    have hcont0 : ContinuousWithinAt (fun v ↦ Real.exp (μ * h) * ξPlus v) (Icc 0 v₀) 0 :=
      (continuousOn_const.mul hξPlus_cont).continuousWithinAt ⟨le_rfl, hv₀_pos.le⟩
    rw [Metric.continuousWithinAt_iff] at hcont0
    obtain ⟨δ, hδ_pos, hδ_bound⟩ := hcont0 c₀ hc₀_pos
    let vMin := min (v₁ / 2) (δ / 2)
    have hvMin_pos : 0 < vMin := lt_min (half_pos hv₁_pos) (half_pos hδ_pos)
    have hvMin_lt_v1 : vMin < v₁ := (min_le_left _ _).trans_lt (half_lt_self hv₁_pos)
    have hvMin_mem : vMin ∈ Icc 0 v₀ := ⟨hvMin_pos.le, hvMin_lt_v1.le.trans hv₁_lt_v₀.le⟩
    have hvMin_dist : dist vMin 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hvMin_pos]
      exact (min_le_right _ _).trans_lt (half_lt_self hδ_pos)
    have hval := hδ_bound hvMin_mem hvMin_dist
    have hpos_val := mul_pos (Real.exp_pos (μ * h)) (hξPlus_pos vMin ⟨hvMin_pos, hvMin_lt_v1.le⟩)
    rw [hξPlus_0, mul_zero, Real.dist_eq, sub_zero, abs_of_pos hpos_val] at hval
    exact ⟨vMin, ⟨hvMin_pos, hvMin_lt_v1⟩, hval⟩
  obtain ⟨vMin, hvMin_ioo, hvMin_small⟩ := hex_vMin
  let R : Set (ℝ × ℝ) := Icc vMin v₁ ×ˢ Icc v₁ v₀
  let F : ℝ × ℝ → ℝ := fun q ↦ Real.exp (μ * h) * ξPlus q.1 - ξMinus q.2
  let G : ℝ × ℝ → ℝ := fun q ↦
    Real.exp (-(2 * μ * h)) * (ηPlus q.1 / ξPlus q.1) - ηMinus q.2 / ξMinus q.2
  have hsub_left : Icc vMin v₁ ⊆ Icc 0 v₀ :=
    Icc_subset_Icc hvMin_ioo.1.le hv₁_lt_v₀.le
  have hfst_R : ContinuousOn (fun q : ℝ × ℝ ↦ q.1) R := continuousOn_fst
  have hsnd_R : ContinuousOn (fun q : ℝ × ℝ ↦ q.2) R := continuousOn_snd
  have hF_cont : ContinuousOn F R := by
    have h1 : ContinuousOn (fun q : ℝ × ℝ ↦ Real.exp (μ * h) * ξPlus q.1) R :=
      continuousOn_const.mul
        ((hξPlus_cont.mono hsub_left).comp hfst_R fun _ hq ↦ hq.1)
    have h2 : ContinuousOn (fun q : ℝ × ℝ ↦ ξMinus q.2) R :=
      (hξMinus_cont.mono hsub_v1_v0).comp hsnd_R fun _ hq ↦ hq.2
    exact h1.sub h2
  have hG_cont : ContinuousOn G R := by
    have hq1_cont : ContinuousOn (fun q : ℝ × ℝ ↦ ηPlus q.1 / ξPlus q.1) R :=
      ((hηPlus_cont.mono hsub_left).comp hfst_R fun _ hq ↦ hq.1).div
        ((hξPlus_cont.mono hsub_left).comp hfst_R fun _ hq ↦ hq.1)
        fun q hq ↦ (hξPlus_pos q.1 ⟨hvMin_ioo.1.trans_le hq.1.1, hq.1.2⟩).ne'
    have hq2_cont : ContinuousOn (fun q : ℝ × ℝ ↦ ηMinus q.2 / ξMinus q.2) R :=
      ((hηMinus_cont.mono hsub_v1_v0).comp hsnd_R fun _ hq ↦ hq.2).div
        ((hξMinus_cont.mono hsub_v1_v0).comp hsnd_R fun _ hq ↦ hq.2)
        fun q hq ↦ (hξMinus_pos q.2 hq.2).ne'
    exact (continuousOn_const.mul hq1_cont).sub hq2_cont
  have hF_left : ∀ vTilde ∈ Icc v₁ v₀, F (vMin, vTilde) < 0 := fun vTilde hvT ↦ by
    dsimp [F]
    have hmin_le : c₀ ≤ ξMinus vTilde := hvMinIdx_min hvT
    linarith
  have hF_right : ∀ vTilde ∈ Icc v₁ v₀, 0 < F (v₁, vTilde) := fun vTilde hvT ↦ by
    dsimp [F]
    have hξ1 : ξPlus v₁ = μ * u₁ := by
      dsimp [ξPlus, uFwd, wFwd]; rw [hv₁_eq]; change 0 + μ * u₁ = μ * u₁; ring
    rw [hξ1]
    have hbound := (hthresh lam hlam_le).2 vTilde hvT
    dsimp only at hbound
    change -wFwd vTilde + μ * uFwd vTilde < Real.exp (μ * h) * (μ * u₁) at hbound
    dsimp [ξMinus]
    linarith
  have hexp_lt1 : Real.exp (-(2 * μ * h)) < 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (by nlinarith [mul_pos hμ_pos hh.1])
  have hG_bot : ∀ v ∈ Icc vMin v₁, 0 < G (v, v₁) := fun v hv ↦ by
    dsimp [G]
    have hr1 : ηMinus v₁ / ξMinus v₁ = -1 := by
      dsimp [ηMinus, ξMinus, uFwd, wFwd]
      rw [hv₁_eq]
      change (-0 - μ * u₁) / (-0 + μ * u₁) = -1
      have hne : -0 + μ * u₁ ≠ 0 := by linarith [mul_pos hμ_pos hu₁_pos]
      field_simp [hne]; ring
    rw [hr1]
    have hlb := (hratioPlus_bounds v ⟨hvMin_ioo.1.trans_le hv.1, hv.2⟩).1
    have hm := mul_le_mul_of_nonneg_left hlb (Real.exp_pos (-(2 * μ * h))).le
    linarith
  have hG_top : ∀ v ∈ Icc vMin v₁, G (v, v₀) < 0 := fun v hv ↦ by
    dsimp [G]
    have hr0 : ηMinus v₀ / ξMinus v₀ = 1 := by
      dsimp [ηMinus, ξMinus, uFwd, wFwd]
      rw [hv₀_eq]
      change (-(-v₀) - μ * 0) / (-(-v₀) + μ * 0) = 1
      field_simp [hv₀_pos.ne']; ring
    rw [hr0]
    have hub := (hratioPlus_bounds v ⟨hvMin_ioo.1.trans_le hv.1, hv.2⟩).2
    have hm := mul_le_mul_of_nonneg_left hub (Real.exp_pos (-(2 * μ * h))).le
    linarith
  obtain ⟨⟨v, vTilde⟩, hmem_R, hF0, hnegG0⟩ :=
    exists_zero_of_poincare_miranda_rect hvMin_ioo.2.le hv₁_lt_v₀.le hF_cont hG_cont.neg
      (fun y hy ↦ (hF_left y hy).le) (fun y hy ↦ (hF_right y hy).le)
      (fun x hx ↦ neg_nonpos.mpr (hG_bot x hx).le)
      (fun x hx ↦ neg_nonneg.mpr (hG_top x hx).le)
  have hG0 : G (v, vTilde) = 0 := neg_eq_zero.mp hnegG0
  have hv_ioo : v ∈ Ioo 0 v₁ := by
    refine ⟨hvMin_ioo.1.trans_le hmem_R.1.1, lt_of_le_of_ne hmem_R.1.2 ?_⟩
    rintro rfl; linarith [hF_right vTilde hmem_R.2, hF0]
  have hvTilde_ioo : vTilde ∈ Ioo v₁ v₀ := by
    refine ⟨lt_of_le_of_ne hmem_R.2.1 ?_, lt_of_le_of_ne hmem_R.2.2 ?_⟩
    · rintro rfl; linarith [hG_bot v hmem_R.1, hG0]
    · rintro rfl; linarith [hG_top v hmem_R.1, hG0]
  refine ⟨v, hv_ioo, vTilde, hvTilde_ioo, ?_⟩
  have hadd_eq : Real.exp (μ * h) * ξPlus v = ξMinus vTilde := sub_eq_zero.mp hF0
  have hsub_eq : Real.exp (-(μ * h)) * ηPlus v = ηMinus vTilde := by
    have hdiv_eq : Real.exp (-(2 * μ * h)) * (ηPlus v / ξPlus v) =
        ηMinus vTilde / ξMinus vTilde := sub_eq_zero.mp hG0
    have hξp_ne : ξPlus v ≠ 0 := (hξPlus_pos v ⟨hv_ioo.1, hv_ioo.2.le⟩).ne'
    have hξm_ne : ξMinus vTilde ≠ 0 := (hξMinus_pos vTilde hmem_R.2).ne'
    have hmul := congrArg (· * ξMinus vTilde) hdiv_eq
    rw [div_mul_cancel₀ _ hξm_ne, ← hadd_eq] at hmul
    have hexp_id : Real.exp (-(2 * μ * h)) * Real.exp (μ * h) = Real.exp (-(μ * h)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hexp_combine : Real.exp (-(2 * μ * h)) * (ηPlus v / ξPlus v) *
        (Real.exp (μ * h) * ξPlus v) = Real.exp (-(μ * h)) * ηPlus v := by
      calc Real.exp (-(2 * μ * h)) * (ηPlus v / ξPlus v) * (Real.exp (μ * h) * ξPlus v)
          = (Real.exp (-(2 * μ * h)) * Real.exp (μ * h)) * (ηPlus v / ξPlus v * ξPlus v) := by
              ring
        _ = Real.exp (-(μ * h)) * ηPlus v := by rw [hexp_id, div_mul_cancel₀ _ hξp_ne]
    rwa [hexp_combine] at hmul
  have hlc_add := linearNegFlow_lightCone_add (t := h) hlam (forwardShootingMap p lam a v)
  have hlc_sub := linearNegFlow_lightCone_sub (t := h) hlam (forwardShootingMap p lam a v)
  dsimp only at hlc_add hlc_sub
  set qFlow := linearNegFlow lam h (forwardShootingMap p lam a v)
  have h1 : qFlow.2 + μ * qFlow.1 = -wFwd vTilde + μ * uFwd vTilde := by
    rw [hlc_add]; exact hadd_eq
  have h2 : qFlow.2 - μ * qFlow.1 = -wFwd vTilde - μ * uFwd vTilde := by
    rw [hlc_sub]; exact hsub_eq
  have hvTilde_pos : 0 < vTilde := hv₁_pos.trans hvTilde_ioo.1
  have hback :
      backwardShootingMap p lam ((1 + h) / 2) (-vTilde) = (uFwd vTilde, -wFwd vTilde) := by
    rw [backwardShootingMap_of_neg (neg_lt_zero.mpr hvTilde_pos), neg_neg]
    have htime : 1 - (1 + h) / 2 = a := by dsimp [a]; ring
    rw [htime]
  rw [hback]
  ext
  · have hdiff : 2 * μ * qFlow.1 = 2 * μ * uFwd vTilde := by linarith
    exact mul_left_cancel₀ (mul_ne_zero two_ne_zero hμ_pos.ne') hdiff
  · linarith

/-! ### 2. Three-Piece Asymmetric Shooting, Theorem `\ref{th4.1}`, and Finding `(F2)` -/

/-- Three-piece asymmetric positive shooting candidate for `lam < 0` built from a left
nonlinear segment on `[0, (1 - h) / 2]`, a hyperbolic linear segment on
`[(1 - h) / 2, (1 + h) / 2]`, and a right nonlinear segment on `[(1 + h) / 2, 1]`. -/
def negAsymmShootingSol (p lam h v vTilde : ℝ) : ℝ → ℝ :=
  let uPkL := peakOfEnergy p lam (v ^ 2 / 2)
  let uPkR := peakOfEnergy p lam (vTilde ^ 2 / 2)
  let qL := forwardShootingMap p lam ((1 - h) / 2) v
  let μ := Real.sqrt (-lam)
  let uL : ℝ → ℝ := fun x ↦ nonlinearOrbitByPeak p lam uPkL x
  let uM : ℝ → ℝ := fun x ↦
    qL.1 * Real.cosh (μ * (x - (1 - h) / 2)) +
      qL.2 / μ * Real.sinh (μ * (x - (1 - h) / 2))
  let uR : ℝ → ℝ := fun x ↦ nonlinearOrbitByPeak p lam uPkR (1 - x)
  ODE.glueThreePiece ((1 - h) / 2) ((1 + h) / 2) uL uM uR

/-- Under the first-quadrant linear-flow matching condition, `negAsymmShootingSol p lam h v vTilde`
is an asymmetric positive solution of `(1.1)` (`IsAsymmPosMooreNehariSol`), with strictly
larger value at `(1 + h) / 2` than at `(1 - h) / 2`. -/
theorem isAsymmPosMooreNehariSol_negAsymmShootingSol {p lam h v vTilde : ℝ} (hp : 1 < p)
    (hlam : lam < 0) (hh : h ∈ Ioo (0 : ℝ) 1)
    (hv : v ∈ Ioo (0 : ℝ) (halfTurnVel p lam h))
    (hvTilde : vTilde ∈ Ioo (halfTurnVel p lam h) (fullTurnVel p lam h))
    (hmatch : linearNegFlow lam h (forwardShootingMap p lam ((1 - h) / 2) v) =
      backwardShootingMap p lam ((1 + h) / 2) (-vTilde)) :
    IsAsymmPosMooreNehariSol p lam h (negAsymmShootingSol p lam h v vTilde) ∧
      negAsymmShootingSol p lam h v vTilde ((1 - h) / 2) <
        negAsymmShootingSol p lam h v vTilde ((1 + h) / 2) := by
  have hnl : 0 < -lam := neg_pos.mpr hlam
  set μ := Real.sqrt (-lam)
  have hμ_pos : 0 < μ := Real.sqrt_pos.mpr hnl
  set a := (1 - h) / 2
  set b := (1 + h) / 2
  have ha_pos : 0 < a := by dsimp [a]; linarith [hh.2]
  have hab : a ≤ b := by dsimp [a, b]; linarith [hh.1]
  have hb1 : b ≤ 1 := by dsimp [b]; linarith [hh.2]
  set u₁ := halfTurnPeak p lam h
  set u₀ := fullTurnPeak p lam h
  set v₁ := halfTurnVel p lam h
  set v₀ := fullTurnVel p lam h
  have hu₁_pos : 0 < u₁ := halfTurnPeak_pos hp hlam hh
  have hu₀_pos : 0 < u₀ := fullTurnPeak_pos hp hlam hh
  have hv₁_pos : 0 < v₁ := (halfTurnVel_spec hp hlam hh).1
  have hv₀_pos : 0 < v₀ := (fullTurnVel_spec hp hlam hh).1
  obtain ⟨hu₁_ho, ht₁⟩ := halfTurnPeak_spec hp hlam hh
  obtain ⟨hu₀_ho, ht₀⟩ := fullTurnPeak_spec hp hlam hh
  obtain ⟨_, hQ1, _, hQ4, _⟩ := forwardShootingMap_quadrants hp hlam hh
  have hv_pos : 0 < v := hv.1
  have hvTilde_pos : 0 < vTilde := hv₁_pos.trans hvTilde.1
  set uPkL := peakOfEnergy p lam (v ^ 2 / 2)
  set uPkR := peakOfEnergy p lam (vTilde ^ 2 / 2)
  have huPkL_ho : homoclinicPeak p lam < uPkL :=
    peakOfEnergy_gt_of_pos hp hlam (by positivity)
  have huPkR_ho : homoclinicPeak p lam < uPkR :=
    peakOfEnergy_gt_of_pos hp hlam (by positivity)
  have huPkL_pos : 0 < uPkL := (homoclinicPeak_pos hp hlam).trans huPkL_ho
  have huPkR_pos : 0 < uPkR := (homoclinicPeak_pos hp hlam).trans huPkR_ho
  have huPkL_lt_u₁ : uPkL < u₁ := by
    change uPkL < halfTurnPeak p lam h
    rw [← peakOfEnergy_halfTurnVel hp hlam hh]
    exact strictMonoOn_peakOfEnergy hp hlam
      (show (0 : ℝ) ≤ v ^ 2 / 2 by positivity)
      (show (0 : ℝ) ≤ v₁ ^ 2 / 2 by positivity)
      (div_lt_div_of_pos_right ((sq_lt_sq₀ hv_pos.le hv₁_pos.le).mpr hv.2) zero_lt_two)
  have huPkR_lt_u₀ : uPkR < u₀ := by
    change uPkR < fullTurnPeak p lam h
    rw [← peakOfEnergy_fullTurnVel hp hlam hh]
    exact strictMonoOn_peakOfEnergy hp hlam
      (show (0 : ℝ) ≤ vTilde ^ 2 / 2 by positivity)
      (show (0 : ℝ) ≤ v₀ ^ 2 / 2 by positivity)
      (div_lt_div_of_pos_right ((sq_lt_sq₀ hvTilde_pos.le hv₀_pos.le).mpr hvTilde.2)
        zero_lt_two)
  have ha_lt_TL : a < nonlinearHalfTime p lam uPkL := by
    rw [show a = nonlinearHalfTime p lam u₁ from ht₁.symm]
    exact strictAntiOn_nonlinearHalfTime hp ⟨huPkL_pos, Or.inr huPkL_ho⟩
      ⟨hu₁_pos, Or.inr hu₁_ho⟩ huPkL_lt_u₁
  have ha_lt_2TR : a < 2 * nonlinearHalfTime p lam uPkR := by
    have hlt := strictAntiOn_nonlinearHalfTime hp ⟨huPkR_pos, Or.inr huPkR_ho⟩
      ⟨hu₀_pos, Or.inr hu₀_ho⟩ huPkR_lt_u₀
    dsimp [a]; linarith [ht₀]
  obtain ⟨hodeL, _, huL0, _, _, _, hposL_oo, _⟩ :=
    nonlinearOrbitByPeak_properties hp huPkL_pos (Or.inr huPkL_ho)
  obtain ⟨hodeR, _, huR0, _, _, _, hposR_oo, _⟩ :=
    nonlinearOrbitByPeak_properties hp huPkR_pos (Or.inr huPkR_ho)
  set qL := forwardShootingMap p lam a v
  have hqL_eq : qL =
      (nonlinearOrbitByPeak p lam uPkL a, nonlinearOrbitByPeakDeriv p lam uPkL a) := by
    dsimp [qL]; rw [forwardShootingMap_of_pos hv_pos]
  have hqL1_pos : 0 < qL.1 := (hQ1 v hv).1
  have hqL2_pos : 0 < qL.2 := (hQ1 v hv).2
  have hback_eq : backwardShootingMap p lam b (-vTilde) =
      (nonlinearOrbitByPeak p lam uPkR a, -nonlinearOrbitByPeakDeriv p lam uPkR a) := by
    rw [backwardShootingMap_of_neg (neg_lt_zero.mpr hvTilde_pos), neg_neg]
    have h1b : 1 - b = a := by dsimp [a, b]; ring
    rw [h1b, forwardShootingMap_of_pos hvTilde_pos]
  let uL : ℝ → ℝ := fun x ↦ nonlinearOrbitByPeak p lam uPkL x
  let uM : ℝ → ℝ := fun x ↦
    qL.1 * Real.cosh (μ * (x - a)) + qL.2 / μ * Real.sinh (μ * (x - a))
  let uR : ℝ → ℝ := fun x ↦ nonlinearOrbitByPeak p lam uPkR (1 - x)
  have hL_c1 : ContDiff ℝ 1 uL :=
    contDiff_one_iff_deriv.mpr
      ⟨fun x ↦ (hodeL x).1.differentiableAt,
        by
          have heq : deriv uL = nonlinearOrbitByPeakDeriv p lam uPkL :=
            funext fun x ↦ (hodeL x).1.deriv
          rw [heq]
          exact continuous_iff_continuousAt.mpr fun x ↦ (hodeL x).2.continuousAt⟩
  have hR_base_c1 : ContDiff ℝ 1 (nonlinearOrbitByPeak p lam uPkR) :=
    contDiff_one_iff_deriv.mpr
      ⟨fun x ↦ (hodeR x).1.differentiableAt,
        by
          have heq : deriv (nonlinearOrbitByPeak p lam uPkR) =
              nonlinearOrbitByPeakDeriv p lam uPkR := funext fun x ↦ (hodeR x).1.deriv
          rw [heq]
          exact continuous_iff_continuousAt.mpr fun x ↦ (hodeR x).2.continuousAt⟩
  have hR_c1 : ContDiff ℝ 1 uR := hR_base_c1.comp (contDiff_const.sub contDiff_id)
  have huM_deriv : ∀ x : ℝ, HasDerivAt uM
      (qL.1 * μ * Real.sinh (μ * (x - a)) + qL.2 * Real.cosh (μ * (x - a))) x := fun x ↦ by
    have harg : HasDerivAt (fun t : ℝ ↦ μ * (t - a)) μ x := by
      simpa using ((hasDerivAt_id x).sub_const a).const_mul μ
    have h1 := ((Real.hasDerivAt_cosh (μ * (x - a))).comp x harg).const_mul qL.1
    have h2 := ((Real.hasDerivAt_sinh (μ * (x - a))).comp x harg).const_mul (qL.2 / μ)
    refine (h1.add h2).congr_deriv ?_
    have hmul : qL.2 / μ * (Real.cosh (μ * (x - a)) * μ) = qL.2 * Real.cosh (μ * (x - a)) := by
      field_simp [hμ_pos.ne']
    linarith [show qL.1 * (Real.sinh (μ * (x - a)) * μ) =
      qL.1 * μ * Real.sinh (μ * (x - a)) by ring]
  have hM_c1 : ContDiff ℝ 1 uM :=
    contDiff_one_iff_deriv.mpr
      ⟨fun x ↦ (huM_deriv x).differentiableAt,
        by
          have heq : deriv uM = fun x ↦
              qL.1 * μ * Real.sinh (μ * (x - a)) + qL.2 * Real.cosh (μ * (x - a)) :=
            funext fun x ↦ (huM_deriv x).deriv
          rw [heq]
          exact ((continuous_const.mul (Real.continuous_sinh.comp
            (continuous_const.mul (continuous_id.sub continuous_const)))).add
            (continuous_const.mul (Real.continuous_cosh.comp
              (continuous_const.mul (continuous_id.sub continuous_const)))))⟩
  have hM_ode : ∀ x ∈ Ioo a b, HasDerivAt (deriv uM) (-(lam * uM x)) x := fun x _ ↦ by
    have heq : deriv uM = fun t ↦
        qL.1 * μ * Real.sinh (μ * (t - a)) + qL.2 * Real.cosh (μ * (t - a)) :=
      funext fun t ↦ (huM_deriv t).deriv
    rw [heq]
    have harg : HasDerivAt (fun t : ℝ ↦ μ * (t - a)) μ x := by
      simpa using ((hasDerivAt_id x).sub_const a).const_mul μ
    have h1 := ((Real.hasDerivAt_sinh (μ * (x - a))).comp x harg).const_mul (qL.1 * μ)
    have h2 := ((Real.hasDerivAt_cosh (μ * (x - a))).comp x harg).const_mul qL.2
    refine (h1.add h2).congr_deriv ?_
    have hμ_sq : μ * μ = -lam := by rw [← sq, Real.sq_sqrt hnl.le]
    have hmul1 : qL.1 * μ * (Real.cosh (μ * (x - a)) * μ) =
        (-lam) * (qL.1 * Real.cosh (μ * (x - a))) := by
      calc qL.1 * μ * (Real.cosh (μ * (x - a)) * μ)
          = (μ * μ) * (qL.1 * Real.cosh (μ * (x - a))) := by ring
        _ = (-lam) * (qL.1 * Real.cosh (μ * (x - a))) := by rw [hμ_sq]
    have hmul2 : qL.2 * (Real.sinh (μ * (x - a)) * μ) =
        (-lam) * (qL.2 / μ * Real.sinh (μ * (x - a))) := by
      calc qL.2 * (Real.sinh (μ * (x - a)) * μ)
          = (μ * μ) * (qL.2 / μ * Real.sinh (μ * (x - a))) := by field_simp [hμ_pos.ne']
        _ = (-lam) * (qL.2 / μ * Real.sinh (μ * (x - a))) := by rw [hμ_sq]
    dsimp [uM]
    linarith
  have ha_val : uL a = uM a := by
    dsimp [uL, uM]
    rw [sub_self, mul_zero, Real.cosh_zero, Real.sinh_zero, mul_one, mul_zero, add_zero, hqL_eq]
  have hda_val : deriv uL a = deriv uM a := by
    dsimp [uL]
    rw [(hodeL a).1.deriv, (huM_deriv a).deriv, sub_self, mul_zero, Real.sinh_zero,
      Real.cosh_zero, mul_zero, mul_one, zero_add, hqL_eq]
  have hb_ba : b - a = h := by dsimp [a, b]; ring
  have h1b_eq : 1 - b = a := by dsimp [a, b]; ring
  have hb_val : uM b = uR b := by
    dsimp [uM, uR]
    rw [hb_ba, h1b_eq]
    have h1 := congrArg Prod.fst hmatch
    rw [linearNegFlow_def, hback_eq] at h1
    exact h1
  have hdb_val : deriv uM b = deriv uR b := by
    have hcomp : HasDerivAt uR (-nonlinearOrbitByPeakDeriv p lam uPkR (1 - b)) b :=
      ((hodeR (1 - b)).1.comp b ((hasDerivAt_id b).const_sub 1)).congr_deriv (by ring)
    rw [(huM_deriv b).deriv, hcomp.deriv, hb_ba, h1b_eq]
    have h2 := congrArg Prod.snd hmatch
    rw [linearNegFlow_def, hback_eq] at h2
    exact h2
  have hsol : IsMooreNehariSol p lam h (ODE.glueThreePiece a b uL uM uR) := by
    refine isMooreNehariSol_glueThreePiece hp ⟨hh.1.le, hh.2.le⟩ hL_c1 hM_c1 hR_c1 huL0
      (by simp [uR, huR0]) ha_val hb_val hda_val hdb_val ?_ hM_ode ?_
    · intro x hx
      have hev : deriv uL = nonlinearOrbitByPeakDeriv p lam uPkL :=
        funext fun t ↦ (hodeL t).1.deriv
      rw [hev]
      have hpos_x : 0 ≤ uL x :=
        (hposL_oo x ⟨hx.1, hx.2.trans (by linarith [ha_pos, ha_lt_TL])⟩).le
      have hd := (hodeL x).2
      rw [nonlinearForce_apply, superlinearPow_of_nonneg hp hpos_x] at hd
      simpa [uL, superlinearPow_of_nonneg hp hpos_x] using hd
    · intro x hx
      have hev : deriv uR = fun t ↦ -nonlinearOrbitByPeakDeriv p lam uPkR (1 - t) :=
        funext fun t ↦
          (((hodeR (1 - t)).1.comp t ((hasDerivAt_id t).const_sub 1)).congr_deriv (by ring)).deriv
      rw [hev]
      have hd2 : HasDerivAt (fun t ↦ -nonlinearOrbitByPeakDeriv p lam uPkR (1 - t))
          (nonlinearForce p lam (nonlinearOrbitByPeak p lam uPkR (1 - x))) x :=
        (((hodeR (1 - x)).2.comp x ((hasDerivAt_id x).const_sub 1)).neg).congr_deriv (by ring)
      have hpos_x : 0 ≤ nonlinearOrbitByPeak p lam uPkR (1 - x) :=
        (hposR_oo (1 - x) ⟨by linarith [hx.2], by linarith [hx.1, ha_lt_2TR]⟩).le
      rw [nonlinearForce_apply, superlinearPow_of_nonneg hp hpos_x] at hd2
      simpa [uR, superlinearPow_of_nonneg hp hpos_x] using hd2
  let u := ODE.glueThreePiece a b uL uM uR
  have hu_nn : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ u x := fun x hx ↦ by
    rcases le_or_gt x a with hxL | hxL
    · rw [show u x = uL x from ODE.glueThreePiece_of_le_left hab ha_val hxL]
      rcases eq_or_lt_of_le hx.1 with rfl | hx0
      · simp [uL, huL0]
      · exact (hposL_oo x ⟨hx0, hxL.trans_lt (by linarith [ha_pos, ha_lt_TL])⟩).le
    · rcases le_or_gt x b with hxM | hxR
      · change ODE.glueThreePiece a b uL uM uR x ≥ 0
        rw [ODE.glueThreePiece_of_mem_Icc ⟨hxL.le, hxM⟩]
        dsimp [uM]
        have hch_pos : 0 < Real.cosh (μ * (x - a)) := Real.cosh_pos _
        have hsh_nn : 0 ≤ Real.sinh (μ * (x - a)) :=
          Real.sinh_nonneg_iff.mpr (mul_nonneg hμ_pos.le (by linarith))
        positivity
      · change ODE.glueThreePiece a b uL uM uR x ≥ 0
        rw [ODE.glueThreePiece_of_gt_right hab hxR]
        rcases eq_or_lt_of_le hx.2 with rfl | hx1
        · simp [uR, huR0]
        · exact (hposR_oo (1 - x) ⟨by linarith, by linarith [ha_lt_2TR]⟩).le
  have hu_pos : ∃ x ∈ Icc (0 : ℝ) 1, 0 < u x := by
    refine ⟨a, ⟨ha_pos.le, by dsimp [a]; linarith [hh.1]⟩, ?_⟩
    change 0 < ODE.glueThreePiece a b uL uM uR a
    rw [ODE.glueThreePiece_of_le_left hab ha_val le_rfl]
    have h1 : uL a = qL.1 := (congrArg Prod.fst hqL_eq).symm
    rwa [h1]
  have hu_lt : u a < u b := by
    change ODE.glueThreePiece a b uL uM uR a < ODE.glueThreePiece a b uL uM uR b
    rw [ODE.glueThreePiece_of_le_left hab ha_val le_rfl,
      ODE.glueThreePiece_of_mem_Icc ⟨hab, le_rfl⟩, ha_val]
    dsimp [uM]
    rw [hb_ba, sub_self, mul_zero, Real.cosh_zero, Real.sinh_zero, mul_one, mul_zero, add_zero]
    have hμh_pos : 0 < μ * h := mul_pos hμ_pos hh.1
    have hcosh_gt1 : 1 < Real.cosh (μ * h) := by
      rw [← Real.cosh_zero]
      exact Real.cosh_strictMonoOn le_rfl hμh_pos.le hμh_pos
    have hsinh_pos : 0 < Real.sinh (μ * h) := Real.sinh_pos_iff.mpr hμh_pos
    have h1 : qL.1 < qL.1 * Real.cosh (μ * h) := lt_mul_of_one_lt_right hqL1_pos hcosh_gt1
    have h2 : 0 < qL.2 / μ * Real.sinh (μ * h) := by positivity
    linarith
  have hu_not_symm : ¬IsSymmetricIcc01 u := by
    intro hsym
    have hb_mem : b ∈ Icc (0 : ℝ) 1 := ⟨ha_pos.le.trans hab, hb1⟩
    have heq := hsym b hb_mem
    have h1b : 1 - b = a := by dsimp [a, b]; ring
    rw [h1b] at heq
    linarith
  exact ⟨⟨⟨hsol, hu_nn, hu_pos⟩, hu_not_symm⟩, hu_lt⟩

private lemma isMooreNehariSol_congr_Icc {p lam h : ℝ} {u₁ u₂ : ℝ → ℝ}
    (heq : EqOn u₁ u₂ (Icc 0 1)) :
    IsMooreNehariSol p lam h u₁ ↔ IsMooreNehariSol p lam h u₂ := by
  suffices himp : ∀ {v₁ v₂ : ℝ → ℝ}, EqOn v₁ v₂ (Icc 0 1) →
      IsMooreNehariSol p lam h v₁ → IsMooreNehariSol p lam h v₂ from
    ⟨himp heq, himp heq.symm⟩
  intro v₁ v₂ hv hu
  have hc1 : ContDiffOn ℝ 1 v₂ (Icc 0 1) := hu.contDiffOn.congr hv.symm
  have hv0 : v₂ 0 = 0 := (hv zero_mem_Icc01).symm.trans hu.eq_zero_left
  have hv1 : v₂ 1 = 0 := (hv ⟨zero_le_one, le_rfl⟩).symm.trans hu.eq_zero_right
  refine ⟨hc1, hv0, hv1, fun x hx ↦ ?_⟩
  have hdu : ∀ z ∈ Icc (0 : ℝ) 1,
      derivWithin v₂ (Icc 0 1) z = derivWithin v₁ (Icc 0 1) z :=
    fun z hz ↦ derivWithin_congr hv.symm (hv hz).symm
  rw [hdu x hx, hdu 0 zero_mem_Icc01]
  have hint : ∫ t in (0 : ℝ)..x, (lam * v₂ t + mooreNehariWeight h t * superlinearPow p (v₂ t)) =
      ∫ t in (0 : ℝ)..x, (lam * v₁ t + mooreNehariWeight h t * superlinearPow p (v₁ t)) :=
    intervalIntegral.integral_congr fun t ht ↦ by
      rw [uIcc_of_le hx.1] at ht
      simp [hv ⟨ht.1, ht.2.trans hx.2⟩]
  rw [hint]
  exact hu.derivWithin_sub hx

private lemma isPosMooreNehariSol_congr_Icc {p lam h : ℝ} {u₁ u₂ : ℝ → ℝ}
    (heq : EqOn u₁ u₂ (Icc 0 1)) :
    IsPosMooreNehariSol p lam h u₁ ↔ IsPosMooreNehariSol p lam h u₂ :=
  ⟨fun ⟨hs, hnn, x, hx, hpos⟩ ↦ ⟨(isMooreNehariSol_congr_Icc heq).mp hs,
      fun y hy ↦ heq hy ▸ hnn y hy, ⟨x, hx, heq hx ▸ hpos⟩⟩,
    fun ⟨hs, hnn, x, hx, hpos⟩ ↦ ⟨(isMooreNehariSol_congr_Icc heq).mpr hs,
      fun y hy ↦ (heq hy).symm ▸ hnn y hy, ⟨x, hx, (heq hx).symm ▸ hpos⟩⟩⟩

private lemma toC0_of_isPosMooreNehariSol_negShoot {p lam h : ℝ} {u : ℝ → ℝ}
    (hu : IsPosMooreNehariSol p lam h u) :
    ∃ uC0 : C(Icc (0 : ℝ) 1, ℝ),
      IsPosMooreNehariSolC0 p lam h uC0 ∧ ∀ x : Icc (0 : ℝ) 1, uC0 x = u x.1 := by
  let uC0 : C(Icc (0 : ℝ) 1, ℝ) :=
    ⟨fun x ↦ u x.1, hu.isSol.contDiffOn.continuousOn.comp_continuous continuous_subtype_val
      fun x ↦ x.2⟩
  refine ⟨uC0, ?_, fun _ ↦ rfl⟩
  rw [isPosMooreNehariSolC0_def]
  exact (isPosMooreNehariSol_congr_Icc
    (fun x hx ↦ by simp [uC0, Set.projIcc_of_mem zero_le_one hx])).mp hu

/-- **Theorem 4.1** (function-level): for every `1 < p` and `h ∈ (0, 1)`, there
exists `lamTilde < 0` such that for every `lam ≤ lamTilde`, the Moore–Nehari problem `(1.1)`
admits at least two distinct asymmetric positive solutions `u₁, u₂ : ℝ → ℝ` (reflections of each
other across `1 / 2`). -/
theorem exists_asymm_pos_multiplicity_fn_of_neg_lam {p h : ℝ} (hp : 1 < p)
    (hh : h ∈ Ioo (0 : ℝ) 1) :
    ∃ lamTilde < (0 : ℝ), ∀ lam ≤ lamTilde,
      ∃ u₁ u₂ : ℝ → ℝ,
        IsAsymmPosMooreNehariSol p lam h u₁ ∧
        IsAsymmPosMooreNehariSol p lam h u₂ ∧
        (∀ x : ℝ, u₂ x = u₁ (1 - x)) ∧
        ∃ x ∈ Icc (0 : ℝ) 1, u₁ x ≠ u₂ x := by
  obtain ⟨lamTilde, hlamTilde_neg, hconn⟩ := exists_firstQuadrant_connecting_pair hp hh
  refine ⟨lamTilde, hlamTilde_neg, fun lam hlam_le ↦ ?_⟩
  have hlam : lam < 0 := hlam_le.trans_lt hlamTilde_neg
  obtain ⟨v, hv, vTilde, hvTilde, hmatch⟩ := hconn lam hlam_le
  obtain ⟨hu₁_asymm, hu₁_lt⟩ :=
    isAsymmPosMooreNehariSol_negAsymmShootingSol hp hlam hh hv hvTilde hmatch
  let u₁ := negAsymmShootingSol p lam h v vTilde
  let u₂ : ℝ → ℝ := fun x ↦ u₁ (1 - x)
  have hu₂_pos : IsPosMooreNehariSol p lam h u₂ := by
    refine ⟨(isMooreNehariSol_comp_one_sub hp.le).mpr hu₁_asymm.1.isSol, fun x hx ↦ ?_, ?_⟩
    · exact hu₁_asymm.1.nonneg ⟨by linarith [hx.2], by linarith [hx.1]⟩
    · obtain ⟨x₀, hx₀, hx₀_pos⟩ := hu₁_asymm.1.exists_pos
      refine ⟨1 - x₀, ⟨by linarith [hx₀.2], by linarith [hx₀.1]⟩, ?_⟩
      dsimp [u₂]; rwa [sub_sub_cancel]
  have hu₂_not_symm : ¬IsSymmetricIcc01 u₂ := by
    intro hsym
    apply hu₁_asymm.2
    intro x hx
    have h1x : 1 - x ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
    simpa [u₂, sub_sub_cancel] using hsym (1 - x) h1x
  have ha_mem : (1 - h) / 2 ∈ Icc (0 : ℝ) 1 :=
    ⟨by linarith [hh.2], by linarith [hh.1]⟩
  have hu₁_ne_u₂ : u₁ ((1 - h) / 2) ≠ u₂ ((1 - h) / 2) := by
    dsimp [u₂]
    rw [show 1 - (1 - h) / 2 = (1 + h) / 2 by ring]
    exact hu₁_lt.ne
  exact ⟨u₁, u₂, hu₁_asymm, ⟨hu₂_pos, hu₂_not_symm⟩, fun _ ↦ rfl,
    (1 - h) / 2, ha_mem, hu₁_ne_u₂⟩

/-- **Theorem 4.1** (`C([0, 1], ℝ)` bundle-level): for every `1 < p` and
`h ∈ (0, 1)`, there exists `lamTilde < 0` such that for every `lam ≤ lamTilde`, the Moore–Nehari
problem `(1.1)` admits at least two distinct asymmetric positive solutions
`u₁, u₂ : C([0, 1], ℝ)`, reflections of each other across `1 / 2`. -/
theorem exists_asymm_pos_multiplicity_of_neg_lam {p h : ℝ} (hp : 1 < p)
    (hh : h ∈ Ioo (0 : ℝ) 1) :
    ∃ lamTilde < (0 : ℝ), ∀ lam ≤ lamTilde,
      ∃ u₁ u₂ : C(Icc (0 : ℝ) 1, ℝ),
        u₁ ≠ u₂ ∧
        IsPosMooreNehariSolC0 p lam h u₁ ∧
        IsPosMooreNehariSolC0 p lam h u₂ ∧
        IsAsymmPosMooreNehariSol p lam h
          (fun x ↦ u₁ (Set.projIcc 0 1 zero_le_one x)) ∧
        IsAsymmPosMooreNehariSol p lam h
          (fun x ↦ u₂ (Set.projIcc 0 1 zero_le_one x)) ∧
        ∀ x : Icc (0 : ℝ) 1,
          u₂ x = u₁ ⟨1 - x.1, ⟨by linarith [x.2.2], by linarith [x.2.1]⟩⟩ := by
  obtain ⟨lamTilde, hlamTilde_neg, hfn⟩ := exists_asymm_pos_multiplicity_fn_of_neg_lam hp hh
  refine ⟨lamTilde, hlamTilde_neg, fun lam hlam_le ↦ ?_⟩
  obtain ⟨f₁, f₂, hf₁_asymm, hf₂_asymm, hf_ref, x₀, hx₀, hne_x₀⟩ := hfn lam hlam_le
  obtain ⟨u₁, hu₁_c0, hu₁_eval⟩ := toC0_of_isPosMooreNehariSol_negShoot hf₁_asymm.1
  let u₂ : C(Icc (0 : ℝ) 1, ℝ) :=
    ⟨fun x ↦ u₁ ⟨1 - x.1, ⟨by linarith [x.2.2], by linarith [x.2.1]⟩⟩,
      u₁.continuous.comp ((continuous_const.sub continuous_subtype_val).subtype_mk _)⟩
  have hu₂_eval : ∀ x : Icc (0 : ℝ) 1, u₂ x = f₂ x.1 := fun x ↦ by
    dsimp [u₂]; rw [hu₁_eval, hf_ref]
  have heq₁ : EqOn f₁ (fun x ↦ u₁ (Set.projIcc 0 1 zero_le_one x)) (Icc 0 1) := fun x hx ↦ by
    dsimp only; rw [Set.projIcc_of_mem zero_le_one hx, hu₁_eval]
  have heq₂ : EqOn f₂ (fun x ↦ u₂ (Set.projIcc 0 1 zero_le_one x)) (Icc 0 1) := fun x hx ↦ by
    dsimp only; rw [Set.projIcc_of_mem zero_le_one hx, hu₂_eval]
  have hu₂_c0 : IsPosMooreNehariSolC0 p lam h u₂ := by
    rw [isPosMooreNehariSolC0_def]
    exact (isPosMooreNehariSol_congr_Icc heq₂).mp hf₂_asymm.1
  have hu₁_asymm : IsAsymmPosMooreNehariSol p lam h
      (fun x ↦ u₁ (Set.projIcc 0 1 zero_le_one x)) := by
    refine ⟨hu₁_c0, fun hsym ↦ hf₁_asymm.2 fun x hx ↦ ?_⟩
    have h1x : 1 - x ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
    rw [heq₁ h1x, heq₁ hx]; exact hsym x hx
  have hu₂_asymm : IsAsymmPosMooreNehariSol p lam h
      (fun x ↦ u₂ (Set.projIcc 0 1 zero_le_one x)) := by
    refine ⟨hu₂_c0, fun hsym ↦ hf₂_asymm.2 fun x hx ↦ ?_⟩
    have h1x : 1 - x ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
    rw [heq₂ h1x, heq₂ hx]; exact hsym x hx
  have hu_ne : u₁ ≠ u₂ := fun heq ↦ by
    have hpt := congrArg (fun g : C(Icc (0 : ℝ) 1, ℝ) ↦ g ⟨x₀, hx₀⟩) heq
    rw [hu₁_eval, hu₂_eval] at hpt
    exact hne_x₀ hpt
  exact ⟨u₁, u₂, hu_ne, hu₁_c0, hu₂_c0, hu₁_asymm, hu₂_asymm, fun _ ↦ rfl⟩

/-- **Finding `(F2)`**: for every `1 < p` and `h ∈ (0, 1)`, there exists `lamTilde < π²`
(specifically `lamTilde < 0`) such that for every `lam ≤ lamTilde`, the Moore–Nehari problem
`(1.1)` admits at least three pairwise distinct positive solutions in `C([0, 1], ℝ)`: two
asymmetric positive solutions `u₁, u₂` and the unique symmetric positive solution
`symmPosSol p lam h`. -/
theorem finding_F2_neg_multiplicity {p h : ℝ} (hp : 1 < p) (hh : h ∈ Ioo (0 : ℝ) 1) :
    ∃ lamTilde < Real.pi ^ 2, ∀ lam ≤ lamTilde,
      ∃ u₁ u₂ u₃ : C(Icc (0 : ℝ) 1, ℝ),
        u₁ ≠ u₂ ∧ u₁ ≠ u₃ ∧ u₂ ≠ u₃ ∧
        IsPosMooreNehariSolC0 p lam h u₁ ∧
        IsPosMooreNehariSolC0 p lam h u₂ ∧
        IsSymmPosMooreNehariSolC0 p lam h u₃ ∧
        IsAsymmPosMooreNehariSol p lam h
          (fun x ↦ u₁ (Set.projIcc 0 1 zero_le_one x)) ∧
        IsAsymmPosMooreNehariSol p lam h
          (fun x ↦ u₂ (Set.projIcc 0 1 zero_le_one x)) := by
  obtain ⟨lamTilde, hlamTilde_neg, hasymm⟩ := exists_asymm_pos_multiplicity_of_neg_lam hp hh
  refine ⟨lamTilde, hlamTilde_neg.trans (by positivity), fun lam hlam_le ↦ ?_⟩
  obtain ⟨u₁, u₂, hu12, hp1, hp2, ha1, ha2, _⟩ := hasymm lam hlam_le
  have hlam_lt : lam < Real.pi ^ 2 := (hlam_le.trans_lt hlamTilde_neg).trans (by positivity)
  have hs3 : IsSymmPosMooreNehariSolC0 p lam h (symmPosSol p lam h) :=
    isSymmPosMooreNehariSolC0_symmPosSol hp ⟨hh.1.le, hh.2⟩ hlam_lt
  have hu13 : u₁ ≠ symmPosSol p lam h := fun heq ↦ ha1.2 (heq ▸ hs3.2)
  have hu23 : u₂ ≠ symmPosSol p lam h := fun heq ↦ ha2.2 (heq ▸ hs3.2)
  exact ⟨u₁, u₂, symmPosSol p lam h, hu12, hu13, hu23, hp1, hp2, hs3, ha1, ha2⟩

/-- Concrete intended-domain non-vacuity witness for negative-parameter multiplicity at `p = 2`
and `h = 1 / 2`: there exists `lam < 0` with three pairwise distinct positive Moore–Nehari
solutions in `C([0, 1], ℝ)`. -/
theorem exists_neg_multiplicity_witness :
    ∃ lam < (0 : ℝ), ∃ u₁ u₂ u₃ : C(Icc (0 : ℝ) 1, ℝ),
      u₁ ≠ u₂ ∧ u₁ ≠ u₃ ∧ u₂ ≠ u₃ ∧
      IsPosMooreNehariSolC0 2 lam (1 / 2) u₁ ∧
      IsPosMooreNehariSolC0 2 lam (1 / 2) u₂ ∧
      IsSymmPosMooreNehariSolC0 2 lam (1 / 2) u₃ := by
  have hp : (1 : ℝ) < 2 := by norm_num
  have hh : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  obtain ⟨lamTilde, hlamTilde_neg, hasymm⟩ := exists_asymm_pos_multiplicity_of_neg_lam hp hh
  obtain ⟨u₁, u₂, hu12, hp1, hp2, ha1, ha2, _⟩ := hasymm lamTilde le_rfl
  have hs3 : IsSymmPosMooreNehariSolC0 2 lamTilde (1 / 2) (symmPosSol 2 lamTilde (1 / 2)) :=
    isSymmPosMooreNehariSolC0_symmPosSol hp ⟨hh.1.le, hh.2⟩
      (hlamTilde_neg.trans (by positivity))
  exact ⟨lamTilde, hlamTilde_neg, u₁, u₂, symmPosSol 2 lamTilde (1 / 2),
    hu12, fun heq ↦ ha1.2 (heq ▸ hs3.2), fun heq ↦ ha2.2 (heq ▸ hs3.2), hp1, hp2, hs3⟩

end Papers.arxiv_2505_00431

end
