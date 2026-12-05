module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yanyan Dong and Zhibing Zhang, "Some remarks on
Liouville type theorems for the 3D steady tropical climate model", arXiv:2504.17285 (v1),
https://arxiv.org/abs/2504.17285. Original paper copyright (c) 2025 Yanyan Dong and Zhibing Zhang,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2504_17285.Remark31Stage1

import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stage-2 Vanishing Helpers and Unified Endpoint Assembly for Remark 3.1

In Lean with standard axioms, this module provides the unified Stage-2 asymptotic vanishing bounds
for `J₁`–`J₅` and the unified endpoint Liouville theorem `r31_liouville_of_seq` used by Remark 3.1
(`\label{Rem3.1}`, lines 746–769 of `main.tex`) of Dong–Zhang (`arXiv:2504.17285v1`).

## Main declarations

* `Papers.«arxiv-2504.17285».r31_liouville_of_seq`: unified endpoint Liouville assembly valid
  for all `3 / 2 < p ≤ 9 / 2`.

## Source correspondence

* `main.tex` (`arXiv:2504.17285v1`), Section 3, Remark 3.1
  (`\label{Rem3.1}`, lines 746–769).

## Formalization notes
None.
-/

public section

noncomputable section

namespace Papers.arxiv_2504_17285

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Gradient NNReal

private abbrev Euc3 := EuclideanSpace ℝ (Fin 3)

/-! ## 1. Unified Stage-2 Vanishing Helpers for Remark 3.1 -/

private lemma r31_J1_tendsto_zero
    {u v : Euc3 → Euc3} {θ : Euc3 → ℝ}
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v) (hθ : ContDiff ℝ 1 θ)
    {R : ℕ → ℝ} (hR_pos : ∀ j, 0 < R j)
    (hR_top : Filter.Tendsto R Filter.atTop Filter.atTop)
    (hu_lim : Filter.Tendsto
      (fun r : ℝ ↦ lpNorm u 6 (volume.restrict (annulusSet r (2 * r)))) Filter.atTop (nhds 0))
    (hv_lim : Filter.Tendsto
      (fun r : ℝ ↦ lpNorm v 6 (volume.restrict (annulusSet r (2 * r)))) Filter.atTop (nhds 0))
    (hgθ_lim : Filter.Tendsto
      (fun r : ℝ ↦ lpNorm (gradient θ) 2 (volume.restrict (annulusSet r (2 * r))))
      Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun j ↦ termJ1 (R j) (3 * R j / 2) (2 * R j) u v θ) Filter.atTop (nhds 0) := by
  obtain ⟨C₁, _, hJ1⟩ := exists_termJ1_le_l6
  let C_PS : ℝ := poincareSobolevShell3Const 2
  have hPS_pos : 0 < C_PS := poincareSobolevShell3Const_pos 2
  let B : ℕ → ℝ := fun j ↦
    (4 * C₁) *
      (lpNorm u 6 (volume.restrict (annulusSet (R j) (2 * R j))) ^ 2 +
        lpNorm v 6 (volume.restrict (annulusSet (R j) (2 * R j))) ^ 2 +
        (C_PS * lpNorm (gradient θ) 2 (volume.restrict (annulusSet (R j) (2 * R j)))) ^ 2)
  have hB_lim : Filter.Tendsto B Filter.atTop (nhds 0) := by
    have hu2 := (hu_lim.comp hR_top).pow 2
    have hv2 := (hv_lim.comp hR_top).pow 2
    have hg2 := ((hgθ_lim.comp hR_top).const_mul C_PS).pow 2
    simpa [B] using ((hu2.add hv2).add hg2).const_mul (4 * C₁)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hB_lim
    (fun j ↦ ?_) (fun j ↦ ?_)
  · rw [termJ1_def]
    have hRj := hR_pos j
    have hts : 0 < 2 * R j - 3 * R j / 2 := by linarith
    exact mul_nonneg (by positivity)
      (setIntegral_nonneg (measurableSet_annulusSet _ _) fun x _ ↦ by positivity)
  · have hRj := hR_pos j
    have hbase := hJ1 hRj le_rfl (by linarith) le_rfl hu.continuous hv.continuous hθ.continuous
    have hθ_sq : lpNorm (fun x ↦ θ x - thetaMean (R j) θ) 6
        (volume.restrict (annulusSet (R j) (2 * R j))) ^ 2 ≤
        (C_PS * lpNorm (gradient θ) 2 (volume.restrict (annulusSet (R j) (2 * R j)))) ^ 2 :=
      pow_le_pow_left₀ lpNorm_nonneg (lpNorm_sub_thetaMean_annulusSet_le hRj hθ) 2
    have hcoef : C₁ * R j ^ 2 / (2 * R j - 3 * R j / 2) ^ 2 = 4 * C₁ := by
      have : 2 * R j - 3 * R j / 2 = R j / 2 := by ring
      rw [this]; field_simp; ring
    rw [hcoef] at hbase
    dsimp [B]
    exact hbase.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))

private lemma r31_J2_tendsto_zero
    {u : Euc3 → Euc3} (hu : Continuous u) {p α : ℝ}
    (hp1 : 3 / 2 < p) (hp2 : p ≤ 9 / 2)
    (hα2 : 3 ≤ p → α ≤ 3 / p - 2 / 3) (hα3 : p < 3 → α ≤ 2 / p - 1 / 3)
    {R : ℕ → ℝ} (hR_pos : ∀ j, 0 < R j)
    (hR_top : Filter.Tendsto R Filter.atTop Filter.atTop)
    {M_X : ℝ} (_hMX_nn : 0 ≤ M_X)
    (hX_bdd : ∀ j, annularX α p (R j) u ≤ M_X)
    (hX_lim_if : 3 ≤ p → Filter.Tendsto (fun j ↦ annularX α p (R j) u) Filter.atTop (nhds 0))
    (hu6_lim : Filter.Tendsto
      (fun r : ℝ ↦ lpNorm u 6 (volume.restrict (annulusSet r (2 * r)))) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun j ↦ termJ2 (R j) (3 * R j / 2) (2 * R j) u) Filter.atTop (nhds 0) := by
  have hnonneg : ∀ j, 0 ≤ termJ2 (R j) (3 * R j / 2) (2 * R j) u := fun j ↦ by
    rw [termJ2_def]
    have hRj := hR_pos j
    have hts : 0 < 2 * R j - 3 * R j / 2 := by linarith
    exact mul_nonneg (by positivity)
      (setIntegral_nonneg (measurableSet_annulusSet _ _) fun x _ ↦ by positivity)
  rcases le_or_gt 3 p with hp3 | hp3
  · have hX := hX_lim_if hp3
    obtain ⟨C₂, _, hJ2⟩ := exists_termJ2_le_of_three_le hp3
    have hexp_le : 2 - 9 / p + 3 * α ≤ 0 := by
      have := hα2 hp3
      linarith [show 3 * (3 / p - 2 / 3) = 9 / p - 2 by ring]
    obtain ⟨C_R, _, hCR⟩ := exists_rpow_le_const_of_nonpos hR_top hexp_le
    let B : ℕ → ℝ := fun j ↦ (2 * C₂ * C_R) * annularX α p (R j) u ^ 3
    have hB_lim : Filter.Tendsto B Filter.atTop (nhds 0) := by
      simpa [B] using (hX.pow 3).const_mul (2 * C₂ * C_R)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hB_lim hnonneg fun j ↦ ?_
    have hRj := hR_pos j
    have hbase := hJ2 hRj le_rfl (by linarith) le_rfl hu
    have hsub : 2 * R j - 3 * R j / 2 = R j / 2 := by ring
    rw [hsub, div_half_eq_two_mul_rpow_neg_one hRj, lpNorm_u_eq_rpow_annularX (α := α) hRj,
      mul_pow, ← Real.rpow_natCast (R j ^ α) 3, ← Real.rpow_mul hRj.le] at hbase
    have hrew : (2 * C₂) * R j ^ (-(1 : ℝ)) * R j ^ (3 - 9 / p) *
        (R j ^ (α * (3 : ℕ)) * annularX α p (R j) u ^ 3) =
        (2 * C₂) * R j ^ (2 - 9 / p + 3 * α) * annularX α p (R j) u ^ 3 := by
      calc _ = (2 * C₂) * (R j ^ (-(1 : ℝ)) * R j ^ (3 - 9 / p) * R j ^ (α * (3 : ℕ))) *
              annularX α p (R j) u ^ 3 := by ring
        _ = _ := by rw [rpow_three_mul hRj]; congr 3; push_cast; ring
    rw [hrew] at hbase
    dsimp [B]
    have hX3 : 0 ≤ annularX α p (R j) u ^ 3 := pow_nonneg (annularX_nonneg hRj.le u) 3
    calc termJ2 (R j) (3 * R j / 2) (2 * R j) u
        ≤ (2 * C₂) * R j ^ (2 - 9 / p + 3 * α) * annularX α p (R j) u ^ 3 := hbase
      _ ≤ (2 * C₂ * C_R) * annularX α p (R j) u ^ 3 := by
          have : (2 * C₂ * C_R) * annularX α p (R j) u ^ 3 =
              (2 * C₂) * C_R * annularX α p (R j) u ^ 3 := by ring
          rw [this]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hCR j) (by positivity)) hX3
  · have hp0 : 0 < p := by linarith
    have h6p : 0 < 6 - p := by linarith
    have h18_6p : 0 < (18 - 6 * p) / (6 - p) := div_pos (by linarith) h6p
    have hexp_le : -1 + (3 * p / (6 - p)) * α ≤ 0 := by
      have hmul : 3 * p * α ≤ 6 - p := by
        have h1 := mul_le_mul_of_nonneg_left (hα3 hp3) (by positivity : 0 ≤ 3 * p)
        have h2 : 3 * p * (2 / p - 1 / 3) = 6 - p := by field_simp [hp0.ne']; ring
        linarith
      have hdiv : (3 * p / (6 - p)) * α ≤ 1 := by
        rw [div_mul_eq_mul_div, div_le_one h6p]; exact hmul
      linarith
    obtain ⟨C_R, _, hCR⟩ := exists_rpow_le_const_of_nonpos hR_top hexp_le
    let e_u : ℝ := 3 * p / (6 - p)
    let e_6 : ℝ := (18 - 6 * p) / (6 - p)
    let B : ℕ → ℝ := fun j ↦
      (2 * C_R * M_X ^ e_u) *
        lpNorm u 6 (volume.restrict (annulusSet (R j) (2 * R j))) ^ e_6
    have hB_lim : Filter.Tendsto B Filter.atTop (nhds 0) := by
      have h6p_seq : Filter.Tendsto
          (fun j ↦ lpNorm u 6 (volume.restrict (annulusSet (R j) (2 * R j))) ^ e_6)
          Filter.atTop (nhds 0) := by
        have hcont : ContinuousAt (fun x : ℝ ↦ x ^ e_6) 0 :=
          Real.continuousAt_rpow_const 0 e_6 (Or.inr h18_6p.le)
        have hcomp := hcont.tendsto.comp (hu6_lim.comp hR_top)
        have hz : (0 : ℝ) ^ e_6 = 0 := Real.zero_rpow (show e_6 ≠ 0 from h18_6p.ne')
        simpa [Function.comp_def, hz] using hcomp
      simpa [B] using h6p_seq.const_mul (2 * C_R * M_X ^ e_u)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hB_lim hnonneg fun j ↦ ?_
    have hRj := hR_pos j
    have hbase := termJ2_le_of_lt_three (by linarith) hp3 hRj le_rfl (by linarith) le_rfl hu
    have hsub : 2 * R j - 3 * R j / 2 = R j / 2 := by ring
    rw [hsub, show 1 / (R j / 2) = 2 * R j ^ (-(1 : ℝ)) by
        rw [Real.rpow_neg hRj.le, Real.rpow_one]; field_simp [hRj.ne'],
      lpNorm_u_rpow_eq (α := α) hRj u] at hbase
    have hrew : 2 * R j ^ (-(1 : ℝ)) * (R j ^ (α * e_u) * annularX α p (R j) u ^ e_u) *
        lpNorm u 6 (volume.restrict (annulusSet (R j) (2 * R j))) ^ e_6 =
        (2 * R j ^ (-1 + e_u * α) * annularX α p (R j) u ^ e_u) *
          lpNorm u 6 (volume.restrict (annulusSet (R j) (2 * R j))) ^ e_6 := by
      calc _ = 2 * (R j ^ (-(1 : ℝ)) * R j ^ (α * e_u)) * annularX α p (R j) u ^ e_u *
              lpNorm u 6 (volume.restrict (annulusSet (R j) (2 * R j))) ^ e_6 := by ring
        _ = _ := by rw [← Real.rpow_add hRj]; congr 3; ring
    have he_u_nn : 0 ≤ e_u := by dsimp [e_u]; positivity
    have hcoef : 2 * R j ^ (-1 + e_u * α) * annularX α p (R j) u ^ e_u ≤ 2 * C_R * M_X ^ e_u := by
      have h1 : 2 * R j ^ (-1 + e_u * α) ≤ 2 * C_R := mul_le_mul_of_nonneg_left (hCR j) zero_le_two
      have h2 : annularX α p (R j) u ^ e_u ≤ M_X ^ e_u :=
        Real.rpow_le_rpow (annularX_nonneg hRj.le u) (hX_bdd j) he_u_nn
      exact mul_le_mul h1 h2 (Real.rpow_nonneg (annularX_nonneg hRj.le u) _) (by positivity)
    dsimp [e_u, e_6, B] at hrew hbase hcoef ⊢
    rw [hrew] at hbase
    exact hbase.trans (mul_le_mul_of_nonneg_right hcoef (Real.rpow_nonneg lpNorm_nonneg _))

private lemma r31_J3_tendsto_zero
    {u v : Euc3 → Euc3} (hu : Continuous u) (hv : Continuous v)
    {p q α β C_bog : ℝ}
    (hp1 : 3 / 2 < p) (hp2 : p ≤ 9 / 2) (hq : q ∈ Set.Icc (1 : ℝ) 6) (hCbog : 0 < C_bog)
    {R : ℕ → ℝ} (hR_pos : ∀ j, 0 < R j) (hR_top : Filter.Tendsto R Filter.atTop Filter.atTop)
    {M_X M_Y : ℝ} (_hMX_nn : 0 ≤ M_X) (_hMY_nn : 0 ≤ M_Y)
    (hX_bdd : ∀ j, annularX α p (R j) u ≤ M_X) (hY_bdd : ∀ j, annularY β q (R j) v ≤ M_Y)
    (hv_lim : Filter.Tendsto
      (fun r : ℝ ↦ lpNorm v 6 (volume.restrict (annulusSet r (2 * r)))) Filter.atTop (nhds 0))
    (hq_branch :
      (q < 2 * conjExp p ∧ α + ((4 * p - 6) * q / ((6 - q) * p)) * β ≤ 1) ∨
      (2 * conjExp p ≤ q ∧ α + 2 * β < 3 / p + 6 / q - 2) ∨
      (2 * conjExp p ≤ q ∧ α + 2 * β = 3 / p + 6 / q - 2 ∧
        (Filter.Tendsto (fun j ↦ annularX α p (R j) u) Filter.atTop (nhds 0) ∨
         Filter.Tendsto (fun j ↦ annularY β q (R j) v) Filter.atTop (nhds 0))))
    {w : ℕ → Euc3 → Euc3} (hw_cd : ∀ j, ContDiff ℝ 1 (w j))
    (hw_bd : ∀ j, lpNorm (fderiv ℝ (w j)) (ENNReal.ofReal p)
        (volume.restrict (annulusSet (2 * (2 * R j) / 3) (2 * R j))) ≤
      (C_bog / (2 * R j - 3 * R j / 2)) *
        lpNorm u (ENNReal.ofReal p) (volume.restrict (annulusSet (3 * R j / 2) (2 * R j)))) :
    Filter.Tendsto (fun j ↦ termJ3 (3 * R j / 2) (2 * R j) u v (w j)) Filter.atTop (nhds 0) := by
  have hnonneg : ∀ j, 0 ≤ termJ3 (3 * R j / 2) (2 * R j) u v (w j) := fun j ↦ by
    rw [termJ3_def]
    have hRj := hR_pos j
    have hts : 0 < 2 * R j - 3 * R j / 2 := by linarith
    refine add_nonneg
      (setIntegral_nonneg (measurableSet_annulusSet _ _) fun x _ ↦ by positivity)
      (mul_nonneg (by positivity)
        (setIntegral_nonneg (measurableSet_annulusSet _ _) fun x _ ↦ by positivity))
  have hp_pos : 0 < p := by linarith
  have hp1_pos : 0 < p - 1 := by linarith
  have h2p3_pos : 0 < 2 * p - 3 := by linarith
  have hq_pos : 0 < q := by linarith [hq.1]
  rcases hq_branch with ⟨hq_lt, hcond⟩ | hge_case
  · have h3p'_eq : 3 - conjExp p = (2 * p - 3) / (p - 1) := by
      rw [conjExp_def]; field_simp; ring
    have h3p' : 0 < 3 - conjExp p := by rw [h3p'_eq]; positivity
    have hp'0 : 0 < conjExp p := by rw [conjExp_def]; positivity
    have h6q_pos : 0 < 6 - q := by
      have hp'3 : conjExp p < 3 := by
        rw [conjExp_def, div_lt_iff₀ hp1_pos]; linarith
      linarith
    obtain ⟨C, hC, hJ3⟩ := exists_termJ3_le_interp hp1 hp2 hq.1 hq_lt hCbog
    let b : ℝ := 2 * (3 - conjExp p) * q / ((6 - q) * conjExp p)
    let c : ℝ := (12 * conjExp p - 6 * q) / ((6 - q) * conjExp p)
    have hb_nn : 0 ≤ b := by dsimp [b]; positivity
    have hc_pos : 0 < c := by dsimp [c]; exact div_pos (by linarith) (by positivity)
    have h2b_eq : b = (4 * p - 6) * q / ((6 - q) * p) := by
      dsimp [b]; rw [h3p'_eq, conjExp_def]; field_simp; ring
    have hexp_le : -1 + α + b * β ≤ 0 := by rw [h2b_eq]; linarith
    obtain ⟨C_R, _, hCR⟩ := exists_rpow_le_const_of_nonpos hR_top hexp_le
    let B : ℕ → ℝ := fun j ↦
      (2 * C * C_R * M_X * M_Y ^ b) *
        lpNorm v 6 (volume.restrict (annulusSet (R j) (2 * R j))) ^ c
    have hB_lim : Filter.Tendsto B Filter.atTop (nhds 0) := by
      have hv_seq : Filter.Tendsto
          (fun j ↦ lpNorm v 6 (volume.restrict (annulusSet (R j) (2 * R j))) ^ c)
          Filter.atTop (nhds 0) := by
        have hcont : ContinuousAt (fun x : ℝ ↦ x ^ c) 0 :=
          Real.continuousAt_rpow_const 0 c (Or.inr hc_pos.le)
        have hz : (0 : ℝ) ^ c = 0 := Real.zero_rpow hc_pos.ne'
        simpa [Function.comp_def, hz] using hcont.tendsto.comp (hv_lim.comp hR_top)
      simpa [B] using hv_seq.const_mul (2 * C * C_R * M_X * M_Y ^ b)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hB_lim hnonneg fun j ↦ ?_
    have hRj := hR_pos j
    have hbase := hJ3 hRj le_rfl (by linarith) le_rfl hu hv (hw_cd j) (hw_bd j)
    have hsub : 2 * R j - 3 * R j / 2 = R j / 2 := by ring
    rw [hsub, div_half_eq_two_mul_rpow_neg_one hRj, lpNorm_u_eq_rpow_annularX (α := α) hRj u,
      lpNorm_v_rpow_eq (β := β) hRj v] at hbase
    have hrew : (2 * C) * R j ^ (-(1 : ℝ)) * (R j ^ α * annularX α p (R j) u) *
        (R j ^ (β * b) * annularY β q (R j) v ^ b) *
        lpNorm v 6 (volume.restrict (annulusSet (R j) (2 * R j))) ^ c =
        (2 * C) * R j ^ (-1 + α + b * β) * annularX α p (R j) u * annularY β q (R j) v ^ b *
          lpNorm v 6 (volume.restrict (annulusSet (R j) (2 * R j))) ^ c := by
      calc _ = (2 * C) * (R j ^ (-(1 : ℝ)) * R j ^ α * R j ^ (β * b)) *
              annularX α p (R j) u * annularY β q (R j) v ^ b *
              lpNorm v 6 (volume.restrict (annulusSet (R j) (2 * R j))) ^ c := by ring
        _ = _ := by rw [rpow_three_mul hRj]; congr 5; ring
    have hcoef := mul_four_le_of_nonneg (a₁ := 2 * C) (by positivity) (Real.rpow_nonneg hRj.le _)
      (annularX_nonneg hRj.le u) (Real.rpow_nonneg (annularY_nonneg hRj.le v) _)
      le_rfl (hCR j) (hX_bdd j) (Real.rpow_le_rpow (annularY_nonneg hRj.le v) (hY_bdd j) hb_nn)
    dsimp [b, c, B] at hrew hbase hcoef ⊢
    rw [hrew] at hbase
    exact hbase.trans (mul_le_mul_of_nonneg_right hcoef (Real.rpow_nonneg lpNorm_nonneg _))
  · have hq_ge : 2 * conjExp p ≤ q := hge_case.elim (fun h ↦ h.1) (fun h ↦ h.1)
    obtain ⟨C_ge, _, hJ3⟩ := exists_termJ3_le_of_ge_two_conjExp hp1 hp2 hq_ge hCbog
    let e : ℝ := 2 - 3 / p - 6 / q + α + 2 * β
    have hexp_le : e ≤ 0 := by
      dsimp [e]; rcases hge_case with ⟨_, hlt⟩ | ⟨_, heq, _⟩ <;> linarith
    have hseq : Filter.Tendsto
        (fun j ↦ R j ^ e * annularY β q (R j) v ^ 2 * annularX α p (R j) u)
        Filter.atTop (nhds 0) := by
      rcases hge_case with ⟨_, hlt⟩ | ⟨_, heq, hlim⟩
      · have he_neg : e < 0 := by dsimp [e]; linarith
        have hpow0 := tendsto_rpow_neg_atTop hR_pos hR_top he_neg
        have hB : Filter.Tendsto (fun j ↦ (M_Y ^ 2 * M_X) * R j ^ e) Filter.atTop (nhds 0) := by
          simpa using hpow0.const_mul (M_Y ^ 2 * M_X)
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hB
          (fun j ↦ mul_nonneg (mul_nonneg (Real.rpow_nonneg (hR_pos j).le _) (sq_nonneg _))
            (annularX_nonneg (hR_pos j).le u))
          fun j ↦ ?_
        have hRj := hR_pos j
        have h1 := mul_le_mul (pow_le_pow_left₀ (annularY_nonneg hRj.le v) (hY_bdd j) 2)
          (hX_bdd j) (annularX_nonneg hRj.le u) (sq_nonneg _)
        calc R j ^ e * annularY β q (R j) v ^ 2 * annularX α p (R j) u
            ≤ R j ^ e * (M_Y ^ 2 * M_X) := by
              rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hRj.le _)
          _ = (M_Y ^ 2 * M_X) * R j ^ e := by ring
      · have he_zero : e = 0 := by dsimp [e]; linarith
        have heq_fn : (fun j ↦ R j ^ e * annularY β q (R j) v ^ 2 * annularX α p (R j) u) =
            fun j ↦ annularY β q (R j) v ^ 2 * annularX α p (R j) u := by
          ext j; rw [he_zero, Real.rpow_zero, one_mul]
        rw [heq_fn]
        rcases hlim with hX_lim | hY_lim
        · have hB : Filter.Tendsto (fun j ↦ M_Y ^ 2 * annularX α p (R j) u) Filter.atTop (nhds 0) :=
            by simpa using hX_lim.const_mul (M_Y ^ 2)
          refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hB
            (fun j ↦ mul_nonneg (sq_nonneg _) (annularX_nonneg (hR_pos j).le u)) fun j ↦ ?_
          exact mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (annularY_nonneg (hR_pos j).le v) (hY_bdd j) 2)
            (annularX_nonneg (hR_pos j).le u)
        · have hB : Filter.Tendsto (fun j ↦ annularY β q (R j) v ^ 2 * M_X) Filter.atTop (nhds 0) :=
            by simpa using (hY_lim.pow 2).mul_const M_X
          refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hB
            (fun j ↦ mul_nonneg (sq_nonneg _) (annularX_nonneg (hR_pos j).le u)) fun j ↦ ?_
          exact mul_le_mul_of_nonneg_left (hX_bdd j) (sq_nonneg _)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hseq.const_mul (2 * C_ge)) hnonneg fun j ↦ ?_
    have hRj := hR_pos j
    have hbase := hJ3 hRj le_rfl (by linarith) le_rfl hu hv (hw_cd j) (hw_bd j)
    have hsub : 2 * R j - 3 * R j / 2 = R j / 2 := by ring
    rw [hsub, div_half_eq_two_mul_rpow_neg_one hRj, lpNorm_u_eq_rpow_annularX (α := α) hRj u,
      lpNorm_v_sq_eq (β := β) hRj v] at hbase
    have hrew : (2 * C_ge) * R j ^ (-(1 : ℝ)) * R j ^ (3 - 3 / p - 6 / q) *
        (R j ^ (β * 2) * annularY β q (R j) v ^ 2) * (R j ^ α * annularX α p (R j) u) =
        (2 * C_ge) * (R j ^ e * annularY β q (R j) v ^ 2 * annularX α p (R j) u) := by
      calc _ = (2 * C_ge) *
              ((R j ^ (-(1 : ℝ)) * R j ^ (3 - 3 / p - 6 / q) * R j ^ (β * 2) * R j ^ α) *
                annularY β q (R j) v ^ 2 * annularX α p (R j) u) := by ring
        _ = _ := by rw [rpow_four_mul hRj]; congr 4; dsimp [e]; ring
    linarith

private lemma r31_J4_tendsto_zero
    {u : Euc3 → Euc3} {θ : Euc3 → ℝ} (hu : Continuous u) (hθ : ContDiff ℝ 1 θ)
    {p r α γ : ℝ} (hp1 : 3 / 2 < p) (hp2 : p ≤ 9 / 2) (hr : r ∈ Set.Icc (1 : ℝ) 6)
    {R : ℕ → ℝ} (hR_pos : ∀ j, 0 < R j) (hR_top : Filter.Tendsto R Filter.atTop Filter.atTop)
    {M_X M_Z : ℝ} (_hMX_nn : 0 ≤ M_X) (_hMZ_nn : 0 ≤ M_Z)
    (hX_bdd : ∀ j, annularX α p (R j) u ≤ M_X) (hZ_bdd : ∀ j, annularZBar γ r (R j) θ ≤ M_Z)
    (hgθ_lim : Filter.Tendsto
      (fun r : ℝ ↦ lpNorm (gradient θ) 2 (volume.restrict (annulusSet r (2 * r))))
      Filter.atTop (nhds 0))
    (hr_branch :
      (r < 2 * conjExp p ∧ α + ((4 * p - 6) * r / ((6 - r) * p)) * γ ≤ 1) ∨
      (2 * conjExp p ≤ r ∧ α + 2 * γ < 3 / p + 6 / r - 2) ∨
      (2 * conjExp p ≤ r ∧ α + 2 * γ = 3 / p + 6 / r - 2 ∧
        (Filter.Tendsto (fun j ↦ annularX α p (R j) u) Filter.atTop (nhds 0) ∨
         Filter.Tendsto (fun j ↦ annularZBar γ r (R j) θ) Filter.atTop (nhds 0)))) :
    Filter.Tendsto (fun j ↦ termJ4 (R j) (3 * R j / 2) (2 * R j) u θ) Filter.atTop (nhds 0) := by
  have hnonneg : ∀ j, 0 ≤ termJ4 (R j) (3 * R j / 2) (2 * R j) u θ := fun j ↦ by
    rw [termJ4_def]
    have hRj := hR_pos j
    have hts : 0 < 2 * R j - 3 * R j / 2 := by linarith
    exact mul_nonneg (by positivity)
      (setIntegral_nonneg (measurableSet_annulusSet _ _) fun x _ ↦ by positivity)
  have hp_pos : 0 < p := by linarith
  have hp1_pos : 0 < p - 1 := by linarith
  have h2p3_pos : 0 < 2 * p - 3 := by linarith
  have hr_pos : 0 < r := by linarith [hr.1]
  let C_PS : ℝ := poincareSobolevShell3Const 2
  have hPS_pos : 0 < C_PS := poincareSobolevShell3Const_pos 2
  rcases hr_branch with ⟨hr_lt, hcond⟩ | hge_case
  · have h3p'_eq : 3 - conjExp p = (2 * p - 3) / (p - 1) := by
      rw [conjExp_def]; field_simp; ring
    have h3p' : 0 < 3 - conjExp p := by rw [h3p'_eq]; positivity
    have hp'0 : 0 < conjExp p := by rw [conjExp_def]; positivity
    have h6r_pos : 0 < 6 - r := by
      have hp'3 : conjExp p < 3 := by
        rw [conjExp_def, div_lt_iff₀ hp1_pos]; linarith
      linarith
    let b : ℝ := 2 * (3 - conjExp p) * r / ((6 - r) * conjExp p)
    let c : ℝ := (12 * conjExp p - 6 * r) / ((6 - r) * conjExp p)
    have hb_nn : 0 ≤ b := by dsimp [b]; positivity
    have hc_pos : 0 < c := by dsimp [c]; exact div_pos (by linarith) (by positivity)
    have h2b_eq : b = (4 * p - 6) * r / ((6 - r) * p) := by
      dsimp [b]; rw [h3p'_eq, conjExp_def]; field_simp; ring
    have hexp_le : -1 + α + b * γ ≤ 0 := by rw [h2b_eq]; linarith
    obtain ⟨C_R, _, hCR⟩ := exists_rpow_le_const_of_nonpos hR_top hexp_le
    let B : ℕ → ℝ := fun j ↦
      (2 * C_R * M_X * M_Z ^ b * C_PS ^ c) *
        lpNorm (gradient θ) 2 (volume.restrict (annulusSet (R j) (2 * R j))) ^ c
    have hB_lim : Filter.Tendsto B Filter.atTop (nhds 0) := by
      have hg_seq : Filter.Tendsto
          (fun j ↦ lpNorm (gradient θ) 2 (volume.restrict (annulusSet (R j) (2 * R j))) ^ c)
          Filter.atTop (nhds 0) := by
        have hcont : ContinuousAt (fun x : ℝ ↦ x ^ c) 0 :=
          Real.continuousAt_rpow_const 0 c (Or.inr hc_pos.le)
        have hz : (0 : ℝ) ^ c = 0 := Real.zero_rpow hc_pos.ne'
        simpa [Function.comp_def, hz] using hcont.tendsto.comp (hgθ_lim.comp hR_top)
      simpa [B] using hg_seq.const_mul (2 * C_R * M_X * M_Z ^ b * C_PS ^ c)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hB_lim hnonneg fun j ↦ ?_
    have hRj := hR_pos j
    have hbase :=
      termJ4_le_interp hp1 hp2 hr.1 hr_lt hRj le_rfl (by linarith) le_rfl hu hθ.continuous
    have hps_pow : lpNorm (fun x ↦ θ x - thetaMean (R j) θ) 6
        (volume.restrict (annulusSet (R j) (2 * R j))) ^ c ≤
        (C_PS * lpNorm (gradient θ) 2 (volume.restrict (annulusSet (R j) (2 * R j)))) ^ c :=
      Real.rpow_le_rpow lpNorm_nonneg (lpNorm_sub_thetaMean_annulusSet_le hRj hθ) hc_pos.le
    rw [Real.mul_rpow hPS_pos.le lpNorm_nonneg] at hps_pow
    have hsub : 2 * R j - 3 * R j / 2 = R j / 2 := by ring
    rw [hsub, show 1 / (R j / 2) = 2 * R j ^ (-(1 : ℝ)) by
        rw [Real.rpow_neg hRj.le, Real.rpow_one]; field_simp [hRj.ne'],
      lpNorm_u_eq_rpow_annularX (α := α) hRj u,
      lpNorm_theta_sub_rpow_eq (γ := γ) hRj θ] at hbase
    have hrew : 2 * R j ^ (-(1 : ℝ)) * (R j ^ α * annularX α p (R j) u) *
        (R j ^ (γ * b) * annularZBar γ r (R j) θ ^ b) *
        lpNorm (fun x ↦ θ x - thetaMean (R j) θ) 6
          (volume.restrict (annulusSet (R j) (2 * R j))) ^ c =
        (2 * R j ^ (-1 + α + b * γ) * annularX α p (R j) u * annularZBar γ r (R j) θ ^ b) *
          lpNorm (fun x ↦ θ x - thetaMean (R j) θ) 6
            (volume.restrict (annulusSet (R j) (2 * R j))) ^ c := by
      calc _ = 2 * (R j ^ (-(1 : ℝ)) * R j ^ α * R j ^ (γ * b)) *
              annularX α p (R j) u * annularZBar γ r (R j) θ ^ b *
              lpNorm (fun x ↦ θ x - thetaMean (R j) θ) 6
                (volume.restrict (annulusSet (R j) (2 * R j))) ^ c := by ring
        _ = _ := by rw [rpow_three_mul hRj]; congr 5; ring
    have hcoef := mul_four_le_of_nonneg zero_le_two (Real.rpow_nonneg hRj.le _)
      (annularX_nonneg hRj.le u) (Real.rpow_nonneg (annularZBar_nonneg hRj.le θ) _)
      le_rfl (hCR j) (hX_bdd j)
      (Real.rpow_le_rpow (annularZBar_nonneg hRj.le θ) (hZ_bdd j) hb_nn)
    dsimp [b, c, B] at hrew hbase hps_pow hcoef ⊢
    rw [hrew] at hbase
    have hcomb := hbase.trans (mul_le_mul hcoef hps_pow (Real.rpow_nonneg lpNorm_nonneg _)
      (by positivity))
    calc termJ4 (R j) (3 * R j / 2) (2 * R j) u θ
        ≤ 2 * C_R * M_X * M_Z ^ b *
            (C_PS ^ c * lpNorm (gradient θ) 2 (volume.restrict (annulusSet (R j) (2 * R j))) ^ c) :=
          hcomb
      _ = 2 * C_R * M_X * M_Z ^ b * C_PS ^ c *
            lpNorm (gradient θ) 2 (volume.restrict (annulusSet (R j) (2 * R j))) ^ c := by ring
  · have hr_ge : 2 * conjExp p ≤ r := hge_case.elim (fun h ↦ h.1) (fun h ↦ h.1)
    obtain ⟨C_ge, _, hJ4⟩ := exists_termJ4_le_of_ge_two_conjExp hp1 hp2 hr_ge
    let e : ℝ := 2 - 3 / p - 6 / r + α + 2 * γ
    have hseq : Filter.Tendsto
        (fun j ↦ R j ^ e * annularZBar γ r (R j) θ ^ 2 * annularX α p (R j) u)
        Filter.atTop (nhds 0) := by
      rcases hge_case with ⟨_, hlt⟩ | ⟨_, heq, hlim⟩
      · have he_neg : e < 0 := by dsimp [e]; linarith
        have hpow0 := tendsto_rpow_neg_atTop hR_pos hR_top he_neg
        have hB : Filter.Tendsto (fun j ↦ (M_Z ^ 2 * M_X) * R j ^ e) Filter.atTop (nhds 0) := by
          simpa using hpow0.const_mul (M_Z ^ 2 * M_X)
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hB
          (fun j ↦ mul_nonneg (mul_nonneg (Real.rpow_nonneg (hR_pos j).le _) (sq_nonneg _))
            (annularX_nonneg (hR_pos j).le u))
          fun j ↦ ?_
        have hRj := hR_pos j
        have h1 := mul_le_mul (pow_le_pow_left₀ (annularZBar_nonneg hRj.le θ) (hZ_bdd j) 2)
          (hX_bdd j) (annularX_nonneg hRj.le u) (sq_nonneg _)
        calc R j ^ e * annularZBar γ r (R j) θ ^ 2 * annularX α p (R j) u
            ≤ R j ^ e * (M_Z ^ 2 * M_X) := by
              rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hRj.le _)
          _ = (M_Z ^ 2 * M_X) * R j ^ e := by ring
      · have he_zero : e = 0 := by dsimp [e]; linarith
        have heq_fn : (fun j ↦ R j ^ e * annularZBar γ r (R j) θ ^ 2 * annularX α p (R j) u) =
            fun j ↦ annularZBar γ r (R j) θ ^ 2 * annularX α p (R j) u := by
          ext j; rw [he_zero, Real.rpow_zero, one_mul]
        rw [heq_fn]
        rcases hlim with hX_lim | hZ_lim
        · have hB : Filter.Tendsto (fun j ↦ M_Z ^ 2 * annularX α p (R j) u) Filter.atTop (nhds 0) :=
            by simpa using hX_lim.const_mul (M_Z ^ 2)
          refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hB
            (fun j ↦ mul_nonneg (sq_nonneg _) (annularX_nonneg (hR_pos j).le u)) fun j ↦ ?_
          exact mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (annularZBar_nonneg (hR_pos j).le θ) (hZ_bdd j) 2)
            (annularX_nonneg (hR_pos j).le u)
        · have hB : Filter.Tendsto (fun j ↦ annularZBar γ r (R j) θ ^ 2 * M_X)
              Filter.atTop (nhds 0) := by
            simpa using (hZ_lim.pow 2).mul_const M_X
          refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hB
            (fun j ↦ mul_nonneg (sq_nonneg _) (annularX_nonneg (hR_pos j).le u)) fun j ↦ ?_
          exact mul_le_mul_of_nonneg_left (hX_bdd j) (sq_nonneg _)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hseq.const_mul (2 * C_ge)) hnonneg fun j ↦ ?_
    have hRj := hR_pos j
    have hbase := hJ4 hRj le_rfl (by linarith) le_rfl hu hθ.continuous
    have hsub : 2 * R j - 3 * R j / 2 = R j / 2 := by ring
    rw [hsub, div_half_eq_two_mul_rpow_neg_one hRj, lpNorm_u_eq_rpow_annularX (α := α) hRj u,
      lpNorm_theta_sub_sq_eq (γ := γ) hRj θ] at hbase
    have hrew : (2 * C_ge) * R j ^ (-(1 : ℝ)) * R j ^ (3 - 3 / p - 6 / r) *
        (R j ^ (γ * 2) * annularZBar γ r (R j) θ ^ 2) * (R j ^ α * annularX α p (R j) u) =
        (2 * C_ge) * (R j ^ e * annularZBar γ r (R j) θ ^ 2 * annularX α p (R j) u) := by
      calc _ = (2 * C_ge) *
              ((R j ^ (-(1 : ℝ)) * R j ^ (3 - 3 / p - 6 / r) * R j ^ (γ * 2) * R j ^ α) *
                annularZBar γ r (R j) θ ^ 2 * annularX α p (R j) u) := by ring
        _ = _ := by rw [rpow_four_mul hRj]; congr 4; dsimp [e]; ring
    linarith

private lemma r31_J5_tendsto_zero
    {v : Euc3 → Euc3} {θ : Euc3 → ℝ} (hv : Continuous v) (hθ : ContDiff ℝ 1 θ)
    {q r β γ : ℝ} (hq : q ∈ Set.Icc (1 : ℝ) 6) (hr : r ∈ Set.Icc (1 : ℝ) 6)
    {R : ℕ → ℝ} (hR_pos : ∀ j, 0 < R j) (hR_top : Filter.Tendsto R Filter.atTop Filter.atTop)
    {M_Y M_Z : ℝ} (_hMY_nn : 0 ≤ M_Y) (_hMZ_nn : 0 ≤ M_Z)
    (hY_bdd : ∀ j, annularY β q (R j) v ≤ M_Y) (hZ_bdd : ∀ j, annularZBar γ r (R j) θ ≤ M_Z)
    (hv_lim : Filter.Tendsto
      (fun r : ℝ ↦ lpNorm v 6 (volume.restrict (annulusSet r (2 * r)))) Filter.atTop (nhds 0))
    (hgθ_lim : Filter.Tendsto
      (fun r : ℝ ↦ lpNorm (gradient θ) 2 (volume.restrict (annulusSet r (2 * r))))
      Filter.atTop (nhds 0))
    (hqr_stage2 :
      (q < 2 ∧ r < 2 ∧ (2 * q / (6 - q)) * β + (2 * r / (6 - r)) * γ ≤ 1) ∨
      (q < 2 ∧ 2 ≤ r ∧ (2 * q / (6 - q)) * β + γ ≤ (6 - r) / (2 * r)) ∨
      (2 ≤ q ∧ r < 2 ∧ β + (2 * r / (6 - r)) * γ ≤ (6 - q) / (2 * q)) ∨
      (2 ≤ q ∧ 2 ≤ r ∧ β + γ < 3 / q + 3 / r - 2) ∨
      (2 ≤ q ∧ 2 ≤ r ∧ β + γ = 3 / q + 3 / r - 2 ∧
        (Filter.Tendsto (fun j ↦ annularY β q (R j) v) Filter.atTop (nhds 0) ∨
         Filter.Tendsto (fun j ↦ annularZBar γ r (R j) θ) Filter.atTop (nhds 0)))) :
    Filter.Tendsto (fun j ↦ termJ5 (R j) (3 * R j / 2) (2 * R j) v θ) Filter.atTop (nhds 0) := by
  have hnonneg : ∀ j, 0 ≤ termJ5 (R j) (3 * R j / 2) (2 * R j) v θ := fun j ↦ by
    rw [termJ5_def]
    have hRj := hR_pos j
    have hts : 0 < 2 * R j - 3 * R j / 2 := by linarith
    exact mul_nonneg (by positivity)
      (setIntegral_nonneg (measurableSet_annulusSet _ _) fun x _ ↦ by positivity)
  have hq_pos : 0 < q := by linarith [hq.1]
  have hr_pos : 0 < r := by linarith [hr.1]
  let C_PS : ℝ := poincareSobolevShell3Const 2
  have hPS_pos : 0 < C_PS := poincareSobolevShell3Const_pos 2
  rcases hqr_stage2 with ⟨hq2, hr2, hcond⟩ | ⟨hq2, hr2, hcond⟩ |
      ⟨hq2, hr2, hcond⟩ | ⟨hq2, hr2, hlt⟩ | ⟨hq2, hr2, heq, hlim⟩
  · have h6q_pos : 0 < 6 - q := by linarith
    have h6r_pos : 0 < 6 - r := by linarith
    let py : ℝ := 2 * q / (6 - q)
    let pz : ℝ := 2 * r / (6 - r)
    let q6 : ℝ := 3 * (2 - q) / (6 - q)
    let r6 : ℝ := 3 * (2 - r) / (6 - r)
    have hpy : 0 < py := by dsimp [py]; positivity
    have hpz : 0 < pz := by dsimp [pz]; positivity
    have hq6 : 0 < q6 := by dsimp [q6]; exact div_pos (by linarith) h6q_pos
    have hr6 : 0 < r6 := by dsimp [r6]; exact div_pos (by linarith) h6r_pos
    have hexp_le : -1 + py * β + pz * γ ≤ 0 := by dsimp only [py, pz]; linarith
    obtain ⟨C_R, _, hCR⟩ := exists_rpow_le_const_of_nonpos hR_top hexp_le
    let B : ℕ → ℝ := fun j ↦
      (2 * C_R * M_Y ^ py * M_Z ^ pz) *
        (lpNorm v 6 (volume.restrict (annulusSet (R j) (2 * R j))) ^ q6 *
          (C_PS * lpNorm (gradient θ) 2 (volume.restrict (annulusSet (R j) (2 * R j)))) ^ r6)
    have hB_lim : Filter.Tendsto B Filter.atTop (nhds 0) := by
      have hv_pow : Filter.Tendsto
          (fun j ↦ lpNorm v 6 (volume.restrict (annulusSet (R j) (2 * R j))) ^ q6)
          Filter.atTop (nhds 0) := by
        have hcont : ContinuousAt (fun x : ℝ ↦ x ^ q6) 0 :=
          Real.continuousAt_rpow_const 0 q6 (Or.inr hq6.le)
        have hz : (0 : ℝ) ^ q6 = 0 := Real.zero_rpow hq6.ne'
        simpa [Function.comp_def, hz] using hcont.tendsto.comp (hv_lim.comp hR_top)
      have hg_pow : Filter.Tendsto
          (fun j ↦ (C_PS * lpNorm (gradient θ) 2
            (volume.restrict (annulusSet (R j) (2 * R j)))) ^ r6) Filter.atTop (nhds 0) := by
        have h1 : Filter.Tendsto
            (fun j ↦ C_PS * lpNorm (gradient θ) 2 (volume.restrict (annulusSet (R j) (2 * R j))))
            Filter.atTop (nhds 0) := by
          simpa [mul_zero] using (hgθ_lim.comp hR_top).const_mul C_PS
        have hcont : ContinuousAt (fun x : ℝ ↦ x ^ r6) 0 :=
          Real.continuousAt_rpow_const 0 r6 (Or.inr hr6.le)
        have hz : (0 : ℝ) ^ r6 = 0 := Real.zero_rpow hr6.ne'
        simpa [Function.comp_def, hz] using hcont.tendsto.comp h1
      simpa [B] using (hv_pow.mul hg_pow).const_mul (2 * C_R * M_Y ^ py * M_Z ^ pz)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hB_lim hnonneg fun j ↦ ?_
    have hRj := hR_pos j
    have hbase := termJ5_le_interp_lt_two hq.1 hq2 hr.1 hr2 (s := 3 * R j / 2) (t := 2 * R j)
      hRj le_rfl (by linarith) hv hθ.continuous
    have hsub : 2 * R j - 3 * R j / 2 = R j / 2 := by ring
    rw [hsub, div_half_eq_two_mul_rpow_neg_one hRj, lpNorm_v_rpow_eq (β := β) hRj,
      lpNorm_theta_sub_rpow_eq (γ := γ) hRj] at hbase
    have hrew : (2 * (1 : ℝ)) * R j ^ (-(1 : ℝ)) * (R j ^ (β * py) * annularY β q (R j) v ^ py) *
        (R j ^ (γ * pz) * annularZBar γ r (R j) θ ^ pz) *
        lpNorm v 6 (volume.restrict (annulusSet (R j) (2 * R j))) ^ q6 *
        lpNorm (fun x ↦ θ x - thetaMean (R j) θ) 6
          (volume.restrict (annulusSet (R j) (2 * R j))) ^ r6 =
        2 * R j ^ (-1 + py * β + pz * γ) * annularY β q (R j) v ^ py *
          annularZBar γ r (R j) θ ^ pz *
          (lpNorm v 6 (volume.restrict (annulusSet (R j) (2 * R j))) ^ q6 *
            lpNorm (fun x ↦ θ x - thetaMean (R j) θ) 6
              (volume.restrict (annulusSet (R j) (2 * R j))) ^ r6) := by
      calc _ = 2 * (R j ^ (-(1 : ℝ)) * R j ^ (β * py) * R j ^ (γ * pz)) *
              annularY β q (R j) v ^ py * annularZBar γ r (R j) θ ^ pz *
              (lpNorm v 6 (volume.restrict (annulusSet (R j) (2 * R j))) ^ q6 *
                lpNorm (fun x ↦ θ x - thetaMean (R j) θ) 6
                  (volume.restrict (annulusSet (R j) (2 * R j))) ^ r6) := by ring
        _ = _ := by rw [rpow_three_mul hRj]; congr 5; ring
    have hθ_pow : lpNorm (fun x ↦ θ x - thetaMean (R j) θ) 6
        (volume.restrict (annulusSet (R j) (2 * R j))) ^ r6 ≤
        (C_PS * lpNorm (gradient θ) 2 (volume.restrict (annulusSet (R j) (2 * R j)))) ^ r6 :=
      Real.rpow_le_rpow lpNorm_nonneg (lpNorm_sub_thetaMean_annulusSet_le hRj hθ) hr6.le
    have hprod_le : lpNorm v 6 (volume.restrict (annulusSet (R j) (2 * R j))) ^ q6 *
          lpNorm (fun x ↦ θ x - thetaMean (R j) θ) 6
            (volume.restrict (annulusSet (R j) (2 * R j))) ^ r6 ≤
        lpNorm v 6 (volume.restrict (annulusSet (R j) (2 * R j))) ^ q6 *
          (C_PS * lpNorm (gradient θ) 2 (volume.restrict (annulusSet (R j) (2 * R j)))) ^ r6 :=
      mul_le_mul_of_nonneg_left hθ_pow (Real.rpow_nonneg lpNorm_nonneg _)
    have hcoef := mul_four_le_of_nonneg zero_le_two (Real.rpow_nonneg hRj.le _)
      (Real.rpow_nonneg (annularY_nonneg hRj.le v) _)
      (Real.rpow_nonneg (annularZBar_nonneg hRj.le θ) _) le_rfl (hCR j)
      (Real.rpow_le_rpow (annularY_nonneg hRj.le v) (hY_bdd j) hpy.le)
      (Real.rpow_le_rpow (annularZBar_nonneg hRj.le θ) (hZ_bdd j) hpz.le)
    dsimp [py, pz, q6, r6, B] at hrew hbase hcoef ⊢
    rw [hrew] at hbase
    exact hbase.trans (mul_le_mul hcoef hprod_le
      (mul_nonneg (Real.rpow_nonneg lpNorm_nonneg _) (Real.rpow_nonneg lpNorm_nonneg _))
      (by positivity))
  · have h6q_pos : 0 < 6 - q := by linarith
    obtain ⟨C₅, _, hJ5⟩ := exists_termJ5_le_interp_left hq.1 hq2 hr2 hr.2
    let py : ℝ := 2 * q / (6 - q)
    let q6 : ℝ := 3 * (2 - q) / (6 - q)
    have hpy : 0 < py := by dsimp [py]; positivity
    have hq6 : 0 < q6 := by dsimp [q6]; exact div_pos (by linarith) h6q_pos
    have hr_id : -1 + 3 * (1 / 2 - 1 / r) = -((6 - r) / (2 * r)) := by field_simp; ring
    have hexp_le : -1 + 3 * (1 / 2 - 1 / r) + py * β + γ ≤ 0 := by
      dsimp only [py]; linarith [hcond, hr_id]
    obtain ⟨C_R, _, hCR⟩ := exists_rpow_le_const_of_nonpos hR_top hexp_le
    let B : ℕ → ℝ := fun j ↦
      (2 * C₅ * C_R * M_Y ^ py * M_Z) *
        lpNorm v 6 (volume.restrict (annulusSet (R j) (2 * R j))) ^ q6
    have hB_lim : Filter.Tendsto B Filter.atTop (nhds 0) := by
      have hv_pow : Filter.Tendsto
          (fun j ↦ lpNorm v 6 (volume.restrict (annulusSet (R j) (2 * R j))) ^ q6)
          Filter.atTop (nhds 0) := by
        have hcont : ContinuousAt (fun x : ℝ ↦ x ^ q6) 0 :=
          Real.continuousAt_rpow_const 0 q6 (Or.inr hq6.le)
        have hz : (0 : ℝ) ^ q6 = 0 := Real.zero_rpow hq6.ne'
        simpa [Function.comp_def, hz] using hcont.tendsto.comp (hv_lim.comp hR_top)
      simpa [B] using hv_pow.const_mul (2 * C₅ * C_R * M_Y ^ py * M_Z)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hB_lim hnonneg fun j ↦ ?_
    have hRj := hR_pos j
    have hbase := hJ5 hRj le_rfl (by linarith) le_rfl hv hθ.continuous
    have hsub : 2 * R j - 3 * R j / 2 = R j / 2 := by ring
    rw [hsub, div_half_eq_two_mul_rpow_neg_one hRj, lpNorm_v_rpow_eq (β := β) hRj,
      lpNorm_theta_sub_eq_rpow_annularZBar (γ := γ) hRj] at hbase
    have hrew : (2 * C₅) * R j ^ (-(1 : ℝ)) * R j ^ (3 * (1 / 2 - 1 / r)) *
        (R j ^ (β * py) * annularY β q (R j) v ^ py) * (R j ^ γ * annularZBar γ r (R j) θ) *
        lpNorm v 6 (volume.restrict (annulusSet (R j) (2 * R j))) ^ q6 =
        (2 * C₅) * R j ^ (-1 + 3 * (1 / 2 - 1 / r) + py * β + γ) *
          annularY β q (R j) v ^ py * annularZBar γ r (R j) θ *
          lpNorm v 6 (volume.restrict (annulusSet (R j) (2 * R j))) ^ q6 := by
      calc _ = (2 * C₅) *
              (R j ^ (-(1 : ℝ)) * R j ^ (3 * (1 / 2 - 1 / r)) * R j ^ (β * py) * R j ^ γ) *
              annularY β q (R j) v ^ py * annularZBar γ r (R j) θ *
              lpNorm v 6 (volume.restrict (annulusSet (R j) (2 * R j))) ^ q6 := by ring
        _ = _ := by rw [rpow_four_mul hRj]; congr 5; ring
    have hcoef := mul_four_le_of_nonneg (a₁ := 2 * C₅) (by positivity) (Real.rpow_nonneg hRj.le _)
      (Real.rpow_nonneg (annularY_nonneg hRj.le v) _) (annularZBar_nonneg hRj.le θ)
      le_rfl (hCR j) (Real.rpow_le_rpow (annularY_nonneg hRj.le v) (hY_bdd j) hpy.le) (hZ_bdd j)
    dsimp [py, q6, B] at hrew hbase hcoef ⊢
    rw [hrew] at hbase
    exact hbase.trans (mul_le_mul_of_nonneg_right hcoef (Real.rpow_nonneg lpNorm_nonneg _))
  · have h6r_pos : 0 < 6 - r := by linarith
    obtain ⟨C₅, _, hJ5⟩ := exists_termJ5_le_interp_right hq2 hq.2 hr.1 hr2
    let pz : ℝ := 2 * r / (6 - r)
    let r6 : ℝ := 3 * (2 - r) / (6 - r)
    have hpz : 0 < pz := by dsimp [pz]; positivity
    have hr6 : 0 < r6 := by dsimp [r6]; exact div_pos (by linarith) h6r_pos
    have hq_id : -1 + 3 * (1 / 2 - 1 / q) = -((6 - q) / (2 * q)) := by field_simp; ring
    have hexp_le : -1 + 3 * (1 / 2 - 1 / q) + β + pz * γ ≤ 0 := by
      dsimp only [pz]; linarith [hcond, hq_id]
    obtain ⟨C_R, _, hCR⟩ := exists_rpow_le_const_of_nonpos hR_top hexp_le
    let B : ℕ → ℝ := fun j ↦
      (2 * C₅ * C_R * M_Y * M_Z ^ pz) *
        (C_PS * lpNorm (gradient θ) 2 (volume.restrict (annulusSet (R j) (2 * R j)))) ^ r6
    have hB_lim : Filter.Tendsto B Filter.atTop (nhds 0) := by
      have hg_pow : Filter.Tendsto
          (fun j ↦ (C_PS * lpNorm (gradient θ) 2
            (volume.restrict (annulusSet (R j) (2 * R j)))) ^ r6) Filter.atTop (nhds 0) := by
        have h1 : Filter.Tendsto
            (fun j ↦ C_PS * lpNorm (gradient θ) 2 (volume.restrict (annulusSet (R j) (2 * R j))))
            Filter.atTop (nhds 0) := by
          simpa [mul_zero] using (hgθ_lim.comp hR_top).const_mul C_PS
        have hcont : ContinuousAt (fun x : ℝ ↦ x ^ r6) 0 :=
          Real.continuousAt_rpow_const 0 r6 (Or.inr hr6.le)
        have hz : (0 : ℝ) ^ r6 = 0 := Real.zero_rpow hr6.ne'
        simpa [Function.comp_def, hz] using hcont.tendsto.comp h1
      simpa [B] using hg_pow.const_mul (2 * C₅ * C_R * M_Y * M_Z ^ pz)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hB_lim hnonneg fun j ↦ ?_
    have hRj := hR_pos j
    have hbase := hJ5 hRj le_rfl (by linarith) le_rfl hv hθ.continuous
    have hsub : 2 * R j - 3 * R j / 2 = R j / 2 := by ring
    rw [hsub, div_half_eq_two_mul_rpow_neg_one hRj, lpNorm_v_eq_rpow_annularY (β := β) hRj,
      lpNorm_theta_sub_rpow_eq (γ := γ) hRj] at hbase
    have hrew : (2 * C₅) * R j ^ (-(1 : ℝ)) * R j ^ (3 * (1 / 2 - 1 / q)) *
        (R j ^ β * annularY β q (R j) v) * (R j ^ (γ * pz) * annularZBar γ r (R j) θ ^ pz) *
        lpNorm (fun x ↦ θ x - thetaMean (R j) θ) 6
          (volume.restrict (annulusSet (R j) (2 * R j))) ^ r6 =
        (2 * C₅) * R j ^ (-1 + 3 * (1 / 2 - 1 / q) + β + pz * γ) *
          annularY β q (R j) v * annularZBar γ r (R j) θ ^ pz *
          lpNorm (fun x ↦ θ x - thetaMean (R j) θ) 6
            (volume.restrict (annulusSet (R j) (2 * R j))) ^ r6 := by
      calc _ = (2 * C₅) *
              (R j ^ (-(1 : ℝ)) * R j ^ (3 * (1 / 2 - 1 / q)) * R j ^ β * R j ^ (γ * pz)) *
              annularY β q (R j) v * annularZBar γ r (R j) θ ^ pz *
              lpNorm (fun x ↦ θ x - thetaMean (R j) θ) 6
                (volume.restrict (annulusSet (R j) (2 * R j))) ^ r6 := by ring
        _ = _ := by rw [rpow_four_mul hRj]; congr 5; ring
    have hθ_pow : lpNorm (fun x ↦ θ x - thetaMean (R j) θ) 6
        (volume.restrict (annulusSet (R j) (2 * R j))) ^ r6 ≤
        (C_PS * lpNorm (gradient θ) 2 (volume.restrict (annulusSet (R j) (2 * R j)))) ^ r6 :=
      Real.rpow_le_rpow lpNorm_nonneg (lpNorm_sub_thetaMean_annulusSet_le hRj hθ) hr6.le
    have hcoef := mul_four_le_of_nonneg (a₁ := 2 * C₅) (by positivity) (Real.rpow_nonneg hRj.le _)
      (annularY_nonneg hRj.le v) (Real.rpow_nonneg (annularZBar_nonneg hRj.le θ) _)
      le_rfl (hCR j) (hY_bdd j)
      (Real.rpow_le_rpow (annularZBar_nonneg hRj.le θ) (hZ_bdd j) hpz.le)
    dsimp [pz, r6, B] at hrew hbase hcoef ⊢
    rw [hrew] at hbase
    exact hbase.trans (mul_le_mul hcoef hθ_pow (Real.rpow_nonneg lpNorm_nonneg _) (by positivity))
  · obtain ⟨C₅, _, hJ5⟩ := exists_termJ5_le_of_ge_two hq2 hq.2 hr2 hr.2
    let e : ℝ := -(1 : ℝ) + 3 * (1 - 1 / q - 1 / r) + β + γ
    have he_id : -(1 : ℝ) + 3 * (1 - 1 / q - 1 / r) = -(3 / q + 3 / r - 2) := by ring
    have he_neg : e < 0 := by dsimp [e]; linarith [hlt, he_id]
    let B : ℕ → ℝ := fun j ↦ (2 * C₅ * M_Y * M_Z) * R j ^ e
    have hB_lim : Filter.Tendsto B Filter.atTop (nhds 0) := by
      simpa [B] using (tendsto_rpow_neg_atTop hR_pos hR_top he_neg).const_mul (2 * C₅ * M_Y * M_Z)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hB_lim hnonneg fun j ↦ ?_
    have hRj := hR_pos j
    have hbase := hJ5 hRj le_rfl (by linarith) le_rfl hv hθ.continuous
    have hsub : 2 * R j - 3 * R j / 2 = R j / 2 := by ring
    rw [hsub, div_half_eq_two_mul_rpow_neg_one hRj, lpNorm_v_eq_rpow_annularY (β := β) hRj,
      lpNorm_theta_sub_eq_rpow_annularZBar (γ := γ) hRj] at hbase
    have hrew : (2 * C₅) * R j ^ (-(1 : ℝ)) * R j ^ (3 * (1 - 1 / q - 1 / r)) *
        (R j ^ β * annularY β q (R j) v) * (R j ^ γ * annularZBar γ r (R j) θ) =
        (2 * C₅) * R j ^ e * annularY β q (R j) v * annularZBar γ r (R j) θ := by
      calc _ = (2 * C₅) * (R j ^ (-(1 : ℝ)) * R j ^ (3 * (1 - 1 / q - 1 / r)) * R j ^ β * R j ^ γ) *
              annularY β q (R j) v * annularZBar γ r (R j) θ := by ring
        _ = _ := by rw [rpow_four_mul hRj]
    rw [hrew] at hbase
    dsimp [B]
    have h1 := mul_four_le_of_nonneg (a₁ := 2 * C₅) (b₁ := 2 * C₅)
      (a₂ := R j ^ e) (b₂ := R j ^ e) (by positivity) (Real.rpow_nonneg hRj.le _)
      (annularY_nonneg hRj.le v) (annularZBar_nonneg hRj.le θ)
      le_rfl le_rfl (hY_bdd j) (hZ_bdd j)
    linarith
  · obtain ⟨C₅, _, hJ5⟩ := exists_termJ5_le_of_ge_two hq2 hq.2 hr2 hr.2
    have he_id : -(1 : ℝ) + 3 * (1 - 1 / q - 1 / r) = -(3 / q + 3 / r - 2) := by ring
    have he_zero : -(1 : ℝ) + 3 * (1 - 1 / q - 1 / r) + β + γ = 0 := by linarith [heq, he_id]
    have hseq : Filter.Tendsto (fun j ↦ annularY β q (R j) v * annularZBar γ r (R j) θ)
        Filter.atTop (nhds 0) := by
      rcases hlim with hY_lim | hZ_lim
      · have hB : Filter.Tendsto (fun j ↦ annularY β q (R j) v * M_Z) Filter.atTop (nhds 0) := by
          simpa using hY_lim.mul_const M_Z
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hB
          (fun j ↦ mul_nonneg (annularY_nonneg (hR_pos j).le v)
            (annularZBar_nonneg (hR_pos j).le θ))
          fun j ↦ mul_le_mul_of_nonneg_left (hZ_bdd j) (annularY_nonneg (hR_pos j).le v)
      · have hB : Filter.Tendsto (fun j ↦ M_Y * annularZBar γ r (R j) θ) Filter.atTop (nhds 0) := by
          simpa using hZ_lim.const_mul M_Y
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hB
          (fun j ↦ mul_nonneg (annularY_nonneg (hR_pos j).le v)
            (annularZBar_nonneg (hR_pos j).le θ))
          fun j ↦ mul_le_mul_of_nonneg_right (hY_bdd j) (annularZBar_nonneg (hR_pos j).le θ)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hseq.const_mul (2 * C₅)) hnonneg fun j ↦ ?_
    have hRj := hR_pos j
    have hbase := hJ5 hRj le_rfl (by linarith) le_rfl hv hθ.continuous
    have hsub : 2 * R j - 3 * R j / 2 = R j / 2 := by ring
    rw [hsub, div_half_eq_two_mul_rpow_neg_one hRj, lpNorm_v_eq_rpow_annularY (β := β) hRj,
      lpNorm_theta_sub_eq_rpow_annularZBar (γ := γ) hRj] at hbase
    have hrew : (2 * C₅) * R j ^ (-(1 : ℝ)) * R j ^ (3 * (1 - 1 / q - 1 / r)) *
        (R j ^ β * annularY β q (R j) v) * (R j ^ γ * annularZBar γ r (R j) θ) =
        (2 * C₅) * (annularY β q (R j) v * annularZBar γ r (R j) θ) := by
      calc _ = (2 * C₅) *
              ((R j ^ (-(1 : ℝ)) * R j ^ (3 * (1 - 1 / q - 1 / r)) * R j ^ β * R j ^ γ) *
                (annularY β q (R j) v * annularZBar γ r (R j) θ)) := by ring
        _ = _ := by rw [rpow_four_mul hRj, he_zero, Real.rpow_zero, one_mul]
    linarith

/-! ## 2. Unified Endpoint Liouville Assembly (`Remark 3.1`) -/

/-- Unified two-stage Liouville assembly along an unbounded sequence `R_j → +∞`, supporting
equality at one endpoint inequality when a compensating factor vanishes (`3 / 2 < p ≤ 9 / 2`). -/
lemma r31_liouville_of_seq
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {pr : EuclideanSpace ℝ (Fin 3) → ℝ}
    {v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {θ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hsol : IsSteadyTropicalClimateSolution u pr v θ)
    {p q r α β γ M_X M_Y M_Z : ℝ}
    (hp1 : 3 / 2 < p) (hp2 : p ≤ 9 / 2)
    (hq : q ∈ Set.Icc (1 : ℝ) 6) (hr : r ∈ Set.Icc (1 : ℝ) 6)
    (hα1 : α ≤ 3 / p - 1 / 2) (hα2 : 3 ≤ p → α ≤ 3 / p - 2 / 3)
    (hα3 : p < 3 → α ≤ 2 / p - 1 / 3)
    (hβ : β ≤ 3 / q - 1 / 2) (hγ : γ ≤ 3 / r - 1 / 2)
    {R : ℕ → ℝ} (hR_pos : ∀ j, 0 < R j)
    (hR_top : Filter.Tendsto R Filter.atTop Filter.atTop)
    (hMX : 0 ≤ M_X) (hMY : 0 ≤ M_Y) (hMZ : 0 ≤ M_Z)
    (hX_bdd : ∀ j, annularX α p (R j) u ≤ M_X)
    (hY_bdd : ∀ j, annularY β q (R j) v ≤ M_Y)
    (hZ_bdd : ∀ j, annularZBar γ r (R j) θ ≤ M_Z)
    (hX_lim_if : 3 ≤ p → Filter.Tendsto (fun j ↦ annularX α p (R j) u) Filter.atTop (nhds 0))
    (hq_branch :
      (q < 2 * conjExp p ∧ α + ((4 * p - 6) * q / ((6 - q) * p)) * β ≤ 1) ∨
      (2 * conjExp p ≤ q ∧ α + 2 * β < 3 / p + 6 / q - 2) ∨
      (2 * conjExp p ≤ q ∧ α + 2 * β = 3 / p + 6 / q - 2 ∧
        (Filter.Tendsto (fun j ↦ annularX α p (R j) u) Filter.atTop (nhds 0) ∨
         Filter.Tendsto (fun j ↦ annularY β q (R j) v) Filter.atTop (nhds 0))))
    (hr_branch :
      (r < 2 * conjExp p ∧ α + ((4 * p - 6) * r / ((6 - r) * p)) * γ ≤ 1) ∨
      (2 * conjExp p ≤ r ∧ α + 2 * γ < 3 / p + 6 / r - 2) ∨
      (2 * conjExp p ≤ r ∧ α + 2 * γ = 3 / p + 6 / r - 2 ∧
        (Filter.Tendsto (fun j ↦ annularX α p (R j) u) Filter.atTop (nhds 0) ∨
         Filter.Tendsto (fun j ↦ annularZBar γ r (R j) θ) Filter.atTop (nhds 0))))
    (hqr_branch :
      (q < 2 ∧ r < 2 ∧ (2 * q / (6 - q)) * β + (2 * r / (6 - r)) * γ ≤ 1) ∨
      (q < 2 ∧ 2 ≤ r ∧ (2 * q / (6 - q)) * β + γ ≤ (6 - r) / (2 * r)) ∨
      (2 ≤ q ∧ r < 2 ∧ β + (2 * r / (6 - r)) * γ ≤ (6 - q) / (2 * q)) ∨
      (2 ≤ q ∧ 2 ≤ r ∧ β + γ < 3 / q + 3 / r - 2) ∨
      (2 ≤ q ∧ 2 ≤ r ∧ β + γ = 3 / q + 3 / r - 2 ∧
        (Filter.Tendsto (fun j ↦ annularY β q (R j) v) Filter.atTop (nhds 0) ∨
         Filter.Tendsto (fun j ↦ annularZBar γ r (R j) θ) Filter.atTop (nhds 0)))) :
    u = 0 ∧ v = 0 ∧ ∃ c : ℝ, θ = fun _ ↦ c := by
  have hu1 : ContDiff ℝ 1 u := hsol.1.of_le (by simp)
  have hv1 : ContDiff ℝ 1 v := hsol.2.2.1.of_le (by simp)
  have hθ1 : ContDiff ℝ 1 θ := hsol.2.2.2.1.of_le (by simp)
  have hq1 : (q < 2 * conjExp p ∧ α + ((4 * p - 6) * q / ((6 - q) * p)) * β ≤ 1) ∨
      (2 * conjExp p ≤ q ∧ α + 2 * β ≤ 3 / p + 6 / q - 2) := by
    rcases hq_branch with h | ⟨h1, h2⟩ | ⟨h1, h2, _⟩
    · exact Or.inl h
    · exact Or.inr ⟨h1, h2.le⟩
    · exact Or.inr ⟨h1, h2.le⟩
  have hr1 : (r < 2 * conjExp p ∧ α + ((4 * p - 6) * r / ((6 - r) * p)) * γ ≤ 1) ∨
      (2 * conjExp p ≤ r ∧ α + 2 * γ ≤ 3 / p + 6 / r - 2) := by
    rcases hr_branch with h | ⟨h1, h2⟩ | ⟨h1, h2, _⟩
    · exact Or.inl h
    · exact Or.inr ⟨h1, h2.le⟩
    · exact Or.inr ⟨h1, h2.le⟩
  have hqr1 :
      (q < 2 ∧ r < 2 ∧ (2 * q / (6 - q)) * β + (2 * r / (6 - r)) * γ ≤ 1) ∨
      (q < 2 ∧ 2 ≤ r ∧ (2 * q / (6 - q)) * β + γ ≤ (6 - r) / (2 * r)) ∨
      (2 ≤ q ∧ r < 2 ∧ β + (2 * r / (6 - r)) * γ ≤ (6 - q) / (2 * q)) ∨
      (2 ≤ q ∧ 2 ≤ r ∧ β + γ ≤ 3 / q + 3 / r - 2) := by
    rcases hqr_branch with h | h | h | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, _⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr ⟨h1, h2, h3.le⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h1, h2, h3.le⟩))
  obtain ⟨M_E, hME⟩ := r31_energyBall_bdd hsol hp1 hp2 hq hr hα1 hα2 hα3 hβ hγ hR_pos hR_top
    hMX hMY hMZ hX_bdd hY_bdd hZ_bdd hq1 hr1 hqr1
  obtain ⟨_, _, _, _, _, hu_lim, hv_lim, hfu_lim, _, hgθ_lim⟩ :=
    memLp_and_tendsto_annulus_of_energyBall_bdd hu1 hv1 hθ1 hR_pos hR_top hME
  obtain ⟨C, C_bog, hC_pos, hCbog_pos, hstep⟩ := exists_energyBall_step_bound
  have hp_gt1 : 1 < p := by linarith
  have hCbog_p : 0 < C_bog p := hCbog_pos hp_gt1
  have hw_seq : ∀ j : ℕ, ∃ w : Euc3 → Euc3,
      ContDiff ℝ 1 w ∧
      lpNorm (fderiv ℝ w) (ENNReal.ofReal p)
          (volume.restrict (annulusSet (2 * (2 * R j) / 3) (2 * R j))) ≤
        (C_bog p / (2 * R j - 3 * R j / 2)) *
          lpNorm u (ENNReal.ofReal p) (volume.restrict (annulusSet (3 * R j / 2) (2 * R j))) ∧
      energyBall (R j) (3 * R j / 2) u v θ ≤
        (1 / 2 : ℝ) * lpNorm (fderiv ℝ u) 2 (volume.restrict (annulusSet (R j) (2 * R j))) ^ 2 +
        C * (termJ1 (R j) (3 * R j / 2) (2 * R j) u v θ +
          termJ2 (R j) (3 * R j / 2) (2 * R j) u +
          termJ3 (3 * R j / 2) (2 * R j) u v w +
          termJ4 (R j) (3 * R j / 2) (2 * R j) u θ +
          termJ5 (R j) (3 * R j / 2) (2 * R j) v θ) := fun j ↦ by
    obtain ⟨w, hw_cd, hw_bd, hraw⟩ := hstep hsol (hR_pos j) le_rfl (by linarith [hR_pos j]) le_rfl
    exact ⟨w, hw_cd.of_le (by simp), hw_bd hp_gt1, hraw⟩
  choose w hw_cd hw_bd hraw_seq using hw_seq
  have hJ1_lim := r31_J1_tendsto_zero hu1 hv1 hθ1 hR_pos hR_top hu_lim hv_lim hgθ_lim
  have hJ2_lim := r31_J2_tendsto_zero hu1.continuous hp1 hp2 hα2 hα3 hR_pos hR_top
    hMX hX_bdd hX_lim_if hu_lim
  have hJ3_lim := r31_J3_tendsto_zero hu1.continuous hv1.continuous hp1 hp2 hq hCbog_p
    hR_pos hR_top hMX hMY hX_bdd hY_bdd hv_lim hq_branch hw_cd hw_bd
  have hJ4_lim := r31_J4_tendsto_zero hu1.continuous hθ1 hp1 hp2 hr
    hR_pos hR_top hMX hMZ hX_bdd hZ_bdd hgθ_lim hr_branch
  have hJ5_lim := r31_J5_tendsto_zero hv1.continuous hθ1 hq hr
    hR_pos hR_top hMY hMZ hY_bdd hZ_bdd hv_lim hgθ_lim hqr_branch
  have hrhs_lim : Filter.Tendsto
      (fun j ↦ (1 / 2 : ℝ) *
          lpNorm (fderiv ℝ u) 2 (volume.restrict (annulusSet (R j) (2 * R j))) ^ 2 +
        C * (termJ1 (R j) (3 * R j / 2) (2 * R j) u v θ +
          termJ2 (R j) (3 * R j / 2) (2 * R j) u +
          termJ3 (3 * R j / 2) (2 * R j) u v (w j) +
          termJ4 (R j) (3 * R j / 2) (2 * R j) u θ +
          termJ5 (R j) (3 * R j / 2) (2 * R j) v θ)) Filter.atTop (nhds 0) := by
    have hgrad_lim := ((hfu_lim.comp hR_top).pow 2).const_mul (1 / 2 : ℝ)
    have hj_sum := (((((hJ1_lim.add hJ2_lim).add hJ3_lim).add hJ4_lim).add hJ5_lim).const_mul C)
    simpa using hgrad_lim.add hj_sum
  have hE_lim : Filter.Tendsto (fun j ↦ energyBall (R j) (R j) u v θ) Filter.atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs_lim
      (fun j ↦ energyBall_nonneg (R j) (R j) u v θ) (fun j ↦ ?_)
    have hRj := hR_pos j
    have hmono := (monotoneOn_energyBall hRj hu1 hv1 hθ1)
      (a := R j) (b := 3 * R j / 2) ⟨le_rfl, by linarith⟩ ⟨by linarith, by linarith⟩
      (by linarith)
    exact hmono.trans (hraw_seq j)
  exact eq_zero_and_const_of_tendsto_energyBall_zero hu1 hv1 hθ1 hR_pos hR_top hE_lim

end Papers.arxiv_2504_17285

end
end
