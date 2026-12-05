module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yanyan Dong and Zhibing Zhang, "Some remarks on
Liouville type theorems for the 3D steady tropical climate model", arXiv:2504.17285 (v1),
https://arxiv.org/abs/2504.17285. Original paper copyright (c) 2025 Yanyan Dong and Zhibing Zhang,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2504_17285.EnergyInequality
public import Papers.arxiv_2504_17285.EnergyLimits
public import Papers.arxiv_2504_17285.Iteration

import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Liouville-Type Theorem for $3 \le p \le \frac{9}{2}$ (Theorem 1.1)

In Lean with standard axioms, this module formalizes Theorem 1.1 (`\label{main1}`, lines 201–207
and 624–694) of Dong–Zhang (`arXiv:2504.17285v1`) across all nine parameter regimes
`(A1)`–`(A9)`:

1. **Global $L^6$/$L^2$ integrability and annular decay** (re-exported from `EnergyLimits`):
   `memLp_and_tendsto_annulus_of_energyBall_bdd` and `eq_zero_and_const_of_tendsto_energyBall_zero`.
2. **Stage-2 asymptotic vanishing across `(A1)`–`(A9)`**:
   combining `\eqref{ine3.8}` annular decay with $L^q$–$L^6$ interpolation and the 3D
   Poincaré–Sobolev shell inequality proves `J₁, J₂, J₃, J₄, J₅ → 0` on `B(0, 2R_j) \ B(0, 3R_j/2)`.
3. **Two-stage radial absorption (`liouville_theorem_main1`)**:
   iterating `exists_energyBall_step_bound` (`\eqref{ine3.7}`) yields uniform energy boundedness
   (Stage 1) and asymptotic vanishing (Stage 2) for every regime `(A1)`–`(A9)`.

## Main declarations

* `Papers.«arxiv-2504.17285».liouville_theorem_main1`: unconditional Liouville-type theorem
  (`\label{main1}`) for $3 \le p \le \frac{9}{2}$ under all nine regimes `(A1)`–`(A9)`.

## Source correspondence

* `main.tex` (`arXiv:2504.17285v1`), Section 1 (`\label{main1}`,
  lines 201–207) and Section 3 (`\eqref{ine3.8}` and Proof of Theorem 1.1, lines 624–694), with
  explicit proofs supplied for all nine cases `(A1)`–`(A9)`.

## Formalization notes
None.
-/

public section

noncomputable section

namespace Papers.arxiv_2504_17285

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Gradient InnerProductSpace NNReal

private abbrev Euc3 := EuclideanSpace ℝ (Fin 3)

/-! ## 1. Stage 2 Asymptotic Vanishing Across Regimes `(A1)`–`(A9)` -/

section Stage2Bounds

private lemma stage2_J1_tendsto_zero
    {u v : Euc3 → Euc3} {θ : Euc3 → ℝ}
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v) (hθ : ContDiff ℝ 1 θ)
    {R : ℕ → ℝ} (hR_pos : ∀ j, 0 < R j)
    (hR_top : Filter.Tendsto R Filter.atTop Filter.atTop)
    (hu_lim : Filter.Tendsto
      (fun r : ℝ ↦ MeasureTheory.lpNorm u 6 (volume.restrict (annulusSet r (2 * r))))
      Filter.atTop (nhds 0))
    (hv_lim : Filter.Tendsto
      (fun r : ℝ ↦ MeasureTheory.lpNorm v 6 (volume.restrict (annulusSet r (2 * r))))
      Filter.atTop (nhds 0))
    (hgθ_lim : Filter.Tendsto
      (fun r : ℝ ↦ MeasureTheory.lpNorm (gradient θ) 2 (volume.restrict (annulusSet r (2 * r))))
      Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun j ↦ termJ1 (R j) (3 * R j / 2) (2 * R j) u v θ) Filter.atTop (nhds 0) := by
  obtain ⟨C₁, hC₁, hJ1⟩ := exists_termJ1_le_l6
  let C_PS : ℝ := poincareSobolevShell3Const 2
  have hPS_pos : 0 < C_PS := poincareSobolevShell3Const_pos 2
  let B : ℕ → ℝ := fun j ↦
    (4 * C₁) *
      (MeasureTheory.lpNorm u 6 (volume.restrict (annulusSet (R j) (2 * R j))) ^ 2 +
        MeasureTheory.lpNorm v 6 (volume.restrict (annulusSet (R j) (2 * R j))) ^ 2 +
        (C_PS * MeasureTheory.lpNorm (gradient θ) 2
          (volume.restrict (annulusSet (R j) (2 * R j)))) ^ 2)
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
    refine mul_nonneg (by positivity)
      (setIntegral_nonneg (measurableSet_annulusSet _ _) fun x _ ↦ ?_)
    positivity
  · have hRj := hR_pos j
    have hbase := hJ1 hRj le_rfl (by linarith) le_rfl hu.continuous hv.continuous hθ.continuous
    have hθ_ps := lpNorm_sub_thetaMean_annulusSet_le hRj hθ
    have hθ_sq : MeasureTheory.lpNorm (fun x ↦ θ x - thetaMean (R j) θ) 6
        (volume.restrict (annulusSet (R j) (2 * R j))) ^ 2 ≤
        (C_PS * MeasureTheory.lpNorm (gradient θ) 2
          (volume.restrict (annulusSet (R j) (2 * R j)))) ^ 2 :=
      pow_le_pow_left₀ MeasureTheory.lpNorm_nonneg hθ_ps 2
    have hcoef : C₁ * R j ^ 2 / (2 * R j - 3 * R j / 2) ^ 2 = 4 * C₁ := by
      have : 2 * R j - 3 * R j / 2 = R j / 2 := by ring
      rw [this]
      field_simp
      ring
    rw [hcoef] at hbase
    dsimp [B]
    exact hbase.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))

private lemma stage2_J2_tendsto_zero
    {u : Euc3 → Euc3} (hu : Continuous u)
    {p α : ℝ} (hp : p ∈ Set.Icc (3 : ℝ) (9 / 2)) (hα : α ∈ Set.Icc (0 : ℝ) (3 / p - 2 / 3))
    {R : ℕ → ℝ} (hR_pos : ∀ j, 0 < R j)
    (hR_top : Filter.Tendsto R Filter.atTop Filter.atTop)
    (hX : Filter.Tendsto (fun j ↦ annularX α p (R j) u) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun j ↦ termJ2 (R j) (3 * R j / 2) (2 * R j) u) Filter.atTop (nhds 0) := by
  obtain ⟨C₂, hC₂, hJ2⟩ := exists_termJ2_le_of_three_le hp.1
  have hexp_id : 2 - 9 / p + 3 * α = 3 * (α - (3 / p - 2 / 3)) := by ring
  have hexp_le : 2 - 9 / p + 3 * α ≤ 0 := by linarith [hα.2, hexp_id]
  obtain ⟨C_R, _, hCR⟩ := exists_rpow_le_const_of_nonpos hR_top hexp_le
  let B : ℕ → ℝ := fun j ↦ (2 * C₂ * C_R) * annularX α p (R j) u ^ 3
  have hB_lim : Filter.Tendsto B Filter.atTop (nhds 0) := by
    simpa [B] using (hX.pow 3).const_mul (2 * C₂ * C_R)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hB_lim
    (fun j ↦ ?_) (fun j ↦ ?_)
  · rw [termJ2_def]
    have hRj := hR_pos j
    have hts : 0 < 2 * R j - 3 * R j / 2 := by linarith
    refine mul_nonneg (by positivity)
      (setIntegral_nonneg (measurableSet_annulusSet _ _) fun x _ ↦ by positivity)
  · have hRj := hR_pos j
    have hbase := hJ2 hRj le_rfl (by linarith) le_rfl hu
    have hsub : 2 * R j - 3 * R j / 2 = R j / 2 := by ring
    rw [hsub, div_half_eq_two_mul_rpow_neg_one hRj, lpNorm_u_eq_rpow_annularX (α := α) hRj,
      mul_pow, ← Real.rpow_natCast (R j ^ α) 3, ← Real.rpow_mul hRj.le] at hbase
    have hrew : (2 * C₂) * R j ^ (-(1 : ℝ)) * R j ^ (3 - 9 / p) *
        (R j ^ (α * (3 : ℕ)) * annularX α p (R j) u ^ 3) =
        (2 * C₂) * R j ^ (2 - 9 / p + 3 * α) * annularX α p (R j) u ^ 3 := by
      calc (2 * C₂) * R j ^ (-(1 : ℝ)) * R j ^ (3 - 9 / p) *
            (R j ^ (α * (3 : ℕ)) * annularX α p (R j) u ^ 3)
          = (2 * C₂) * (R j ^ (-(1 : ℝ)) * R j ^ (3 - 9 / p) * R j ^ (α * (3 : ℕ))) *
              annularX α p (R j) u ^ 3 := by ring
        _ = (2 * C₂) * R j ^ (2 - 9 / p + 3 * α) * annularX α p (R j) u ^ 3 := by
            rw [rpow_three_mul hRj]
            congr 3; push_cast; ring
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

private lemma stage2_J3_tendsto_zero
    {u v : Euc3 → Euc3} (hu : Continuous u) (hv : Continuous v)
    {p q α β C_bog : ℝ}
    (hp : p ∈ Set.Icc (3 : ℝ) (9 / 2)) (hq : q ∈ Set.Icc (1 : ℝ) 6)
    (hCbog : 0 < C_bog)
    {R : ℕ → ℝ} (hR_pos : ∀ j, 0 < R j)
    (hR_top : Filter.Tendsto R Filter.atTop Filter.atTop)
    {M_Y : ℝ} (_hMY_nn : 0 ≤ M_Y)
    (hX : Filter.Tendsto (fun j ↦ annularX α p (R j) u) Filter.atTop (nhds 0))
    (hY_bdd : ∀ j, annularY β q (R j) v ≤ M_Y)
    (hv_lim : Filter.Tendsto
      (fun r : ℝ ↦ MeasureTheory.lpNorm v 6 (volume.restrict (annulusSet r (2 * r))))
      Filter.atTop (nhds 0))
    (hq_branch :
      (q < 2 * conjExp p ∧ α + ((4 * p - 6) * q / ((6 - q) * p)) * β ≤ 1) ∨
      (2 * conjExp p ≤ q ∧ α + 2 * β ≤ 3 / p + 6 / q - 2))
    {w : ℕ → Euc3 → Euc3} (hw_cd : ∀ j, ContDiff ℝ 1 (w j))
    (hw_bd : ∀ j, MeasureTheory.lpNorm (fderiv ℝ (w j)) (ENNReal.ofReal p)
        (volume.restrict (annulusSet (2 * (2 * R j) / 3) (2 * R j))) ≤
      (C_bog / (2 * R j - 3 * R j / 2)) *
        MeasureTheory.lpNorm u (ENNReal.ofReal p)
          (volume.restrict (annulusSet (3 * R j / 2) (2 * R j)))) :
    Filter.Tendsto (fun j ↦ termJ3 (3 * R j / 2) (2 * R j) u v (w j)) Filter.atTop (nhds 0) := by
  have hnonneg : ∀ j, 0 ≤ termJ3 (3 * R j / 2) (2 * R j) u v (w j) := fun j ↦ by
    rw [termJ3_def]
    have hRj := hR_pos j
    have hts : 0 < 2 * R j - 3 * R j / 2 := by linarith
    refine add_nonneg
      (setIntegral_nonneg (measurableSet_annulusSet _ _) fun x _ ↦ by positivity)
      (mul_nonneg (by positivity)
        (setIntegral_nonneg (measurableSet_annulusSet _ _) fun x _ ↦ by positivity))
  have hp1 : 3 / 2 < p := by linarith [hp.1]
  have hp2 : p ≤ 9 / 2 := hp.2
  have hp_pos : 0 < p := by linarith [hp.1]
  have hp1_pos : 0 < p - 1 := by linarith [hp.1]
  have h2p3_pos : 0 < 2 * p - 3 := by linarith [hp.1]
  have hq_pos : 0 < q := by linarith [hq.1]
  rcases hq_branch with ⟨hq_lt, hcond⟩ | ⟨hq_ge, hcond⟩
  · have hq_lt3 : q < 3 := lt_of_lt_of_le hq_lt (two_mul_conjExp_le_three hp.1)
    have h6q_pos : 0 < 6 - q := by linarith
    obtain ⟨C_δ, hC_δ, hJ3⟩ := exists_termJ3_le_young hp1 hp2 hq.1 hq_lt hCbog zero_lt_one
    let a : ℝ := (6 - q) * conjExp p / ((3 - conjExp p) * q)
    have h3p'_eq : 3 - conjExp p = (2 * p - 3) / (p - 1) := by
      rw [conjExp_def]; field_simp; ring
    have h3p' : 0 < 3 - conjExp p := by rw [h3p'_eq]; positivity
    have ha_pos : 0 < a := by
      dsimp [a]
      have hp'0 : 0 < conjExp p := by rw [conjExp_def]; positivity
      positivity
    have ha_val : a = (6 - q) * p / ((2 * p - 3) * q) := by
      dsimp [a]; rw [h3p'_eq, conjExp_def]; field_simp
    have h2a : 2 / a = (4 * p - 6) * q / ((6 - q) * p) := by
      rw [ha_val]
      field_simp
      ring
    have hexp_eq : -a + a * α + 2 * β =
        a * (-1 + α + ((4 * p - 6) * q / ((6 - q) * p)) * β) := by
      rw [← h2a]
      field_simp [ha_pos.ne']
    have hexp_le : -a + a * α + 2 * β ≤ 0 := by
      rw [hexp_eq]
      exact mul_nonpos_of_nonneg_of_nonpos ha_pos.le (by linarith)
    obtain ⟨C_R, _, hCR⟩ := exists_rpow_le_const_of_nonpos hR_top hexp_le
    let B : ℕ → ℝ := fun j ↦
      MeasureTheory.lpNorm v 6 (volume.restrict (annulusSet (R j) (2 * R j))) ^ 2 +
      (C_δ * 2 ^ a * C_R * M_Y ^ 2) * annularX α p (R j) u ^ a
    have hB_lim : Filter.Tendsto B Filter.atTop (nhds 0) := by
      have hv2 := (hv_lim.comp hR_top).pow 2
      have hXa : Filter.Tendsto (fun j ↦ annularX α p (R j) u ^ a) Filter.atTop (nhds 0) := by
        simpa [Function.comp_def, Real.zero_rpow ha_pos.ne'] using
          ((continuous_id.rpow_const (fun _ ↦ Or.inr ha_pos.le)).continuousAt.tendsto.comp hX)
      simpa [B] using hv2.add (hXa.const_mul (C_δ * 2 ^ a * C_R * M_Y ^ 2))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hB_lim hnonneg fun j ↦ ?_
    have hRj := hR_pos j
    have hbase := hJ3 hRj le_rfl (by linarith) le_rfl hu hv (hw_cd j) (hw_bd j)
    have hsub : 2 * R j - 3 * R j / 2 = R j / 2 := by ring
    have hdiv_pow : C_δ / (R j / 2) ^ a = (C_δ * 2 ^ a) * R j ^ (-a) := by
      rw [Real.div_rpow hRj.le zero_le_two, Real.rpow_neg hRj.le]
      field_simp
    rw [hsub] at hbase
    dsimp [a] at hdiv_pow
    rw [hdiv_pow, lpNorm_u_rpow_eq (u := u) (α := α) hRj,
      lpNorm_v_sq_eq (v := v) (β := β) hRj] at hbase
    have hrew : 1 * MeasureTheory.lpNorm v 6 (volume.restrict (annulusSet (R j) (2 * R j))) ^ 2 +
        (C_δ * 2 ^ a) * R j ^ (-a) * (R j ^ (α * a) * annularX α p (R j) u ^ a) *
          (R j ^ (β * 2) * annularY β q (R j) v ^ 2) =
        MeasureTheory.lpNorm v 6 (volume.restrict (annulusSet (R j) (2 * R j))) ^ 2 +
        (C_δ * 2 ^ a) * R j ^ (-a + a * α + 2 * β) *
          annularY β q (R j) v ^ 2 * annularX α p (R j) u ^ a := by
      rw [one_mul]
      congr 1
      calc (C_δ * 2 ^ a) * R j ^ (-a) * (R j ^ (α * a) * annularX α p (R j) u ^ a) *
            (R j ^ (β * 2) * annularY β q (R j) v ^ 2)
          = (C_δ * 2 ^ a) * (R j ^ (-a) * R j ^ (α * a) * R j ^ (β * 2)) *
              annularY β q (R j) v ^ 2 * annularX α p (R j) u ^ a := by ring
        _ = (C_δ * 2 ^ a) * R j ^ (-a + a * α + 2 * β) *
              annularY β q (R j) v ^ 2 * annularX α p (R j) u ^ a := by
            rw [rpow_three_mul hRj]
            congr 4; ring
    dsimp [a] at hrew
    rw [hrew] at hbase
    have h1 := mul_four_le_of_nonneg (by positivity)
      (Real.rpow_nonneg hRj.le _) (sq_nonneg _)
      (Real.rpow_nonneg (annularX_nonneg hRj.le u) _)
      (le_rfl : C_δ * 2 ^ a ≤ C_δ * 2 ^ a) (hCR j)
      (pow_le_pow_left₀ (annularY_nonneg hRj.le v) (hY_bdd j) 2)
      (le_rfl : annularX α p (R j) u ^ a ≤ annularX α p (R j) u ^ a)
    dsimp [B, a] at hbase h1 ⊢
    linarith
  · obtain ⟨C_ge, hC_ge, hJ3⟩ := exists_termJ3_le_of_ge_two_conjExp hp1 hp2 hq_ge hCbog
    have hexp_le : 2 - 3 / p - 6 / q + α + 2 * β ≤ 0 := by linarith
    obtain ⟨C_R, _, hCR⟩ := exists_rpow_le_const_of_nonpos hR_top hexp_le
    let B : ℕ → ℝ := fun j ↦ (2 * C_ge * C_R * M_Y ^ 2) * annularX α p (R j) u
    have hB_lim : Filter.Tendsto B Filter.atTop (nhds 0) := by
      simpa [B] using hX.const_mul (2 * C_ge * C_R * M_Y ^ 2)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hB_lim hnonneg fun j ↦ ?_
    have hRj := hR_pos j
    have hbase := hJ3 hRj le_rfl (by linarith) le_rfl hu hv (hw_cd j) (hw_bd j)
    have hsub : 2 * R j - 3 * R j / 2 = R j / 2 := by ring
    rw [hsub, div_half_eq_two_mul_rpow_neg_one hRj,
      lpNorm_u_eq_rpow_annularX (u := u) (α := α) hRj,
      lpNorm_v_sq_eq (v := v) (β := β) hRj] at hbase
    have hrew : (2 * C_ge) * R j ^ (-(1 : ℝ)) * R j ^ (3 - 3 / p - 6 / q) *
        (R j ^ (β * 2) * annularY β q (R j) v ^ 2) * (R j ^ α * annularX α p (R j) u) =
        (2 * C_ge) * R j ^ (2 - 3 / p - 6 / q + α + 2 * β) *
          annularY β q (R j) v ^ 2 * annularX α p (R j) u := by
      calc (2 * C_ge) * R j ^ (-(1 : ℝ)) * R j ^ (3 - 3 / p - 6 / q) *
            (R j ^ (β * 2) * annularY β q (R j) v ^ 2) * (R j ^ α * annularX α p (R j) u)
          = (2 * C_ge) *
              (R j ^ (-(1 : ℝ)) * R j ^ (3 - 3 / p - 6 / q) * R j ^ (β * 2) * R j ^ α) *
              annularY β q (R j) v ^ 2 * annularX α p (R j) u := by ring
        _ = (2 * C_ge) * R j ^ (2 - 3 / p - 6 / q + α + 2 * β) *
              annularY β q (R j) v ^ 2 * annularX α p (R j) u := by
            rw [rpow_four_mul hRj]
            congr 4; ring
    rw [hrew] at hbase
    dsimp [B]
    have h1 := mul_four_le_of_nonneg (by positivity) (Real.rpow_nonneg hRj.le _) (sq_nonneg _)
      (annularX_nonneg hRj.le u)
      (le_rfl : 2 * C_ge ≤ 2 * C_ge) (hCR j)
      (pow_le_pow_left₀ (annularY_nonneg hRj.le v) (hY_bdd j) 2)
      (le_rfl : annularX α p (R j) u ≤ annularX α p (R j) u)
    linarith

private lemma stage2_J4_tendsto_zero
    {u : Euc3 → Euc3} {θ : Euc3 → ℝ} (hu : Continuous u) (hθ : ContDiff ℝ 1 θ)
    {p r α γ : ℝ}
    (hp : p ∈ Set.Icc (3 : ℝ) (9 / 2)) (hr : r ∈ Set.Icc (1 : ℝ) 6)
    {R : ℕ → ℝ} (hR_pos : ∀ j, 0 < R j)
    (hR_top : Filter.Tendsto R Filter.atTop Filter.atTop)
    {M_Z : ℝ} (_hMZ_nn : 0 ≤ M_Z)
    (hX : Filter.Tendsto (fun j ↦ annularX α p (R j) u) Filter.atTop (nhds 0))
    (hZ_bdd : ∀ j, annularZBar γ r (R j) θ ≤ M_Z)
    (hgθ_lim : Filter.Tendsto
      (fun r : ℝ ↦ MeasureTheory.lpNorm (gradient θ) 2 (volume.restrict (annulusSet r (2 * r))))
      Filter.atTop (nhds 0))
    (hr_branch :
      (r < 2 * conjExp p ∧ α + ((4 * p - 6) * r / ((6 - r) * p)) * γ ≤ 1) ∨
      (2 * conjExp p ≤ r ∧ α + 2 * γ ≤ 3 / p + 6 / r - 2)) :
    Filter.Tendsto (fun j ↦ termJ4 (R j) (3 * R j / 2) (2 * R j) u θ) Filter.atTop (nhds 0) := by
  have hnonneg : ∀ j, 0 ≤ termJ4 (R j) (3 * R j / 2) (2 * R j) u θ := fun j ↦ by
    rw [termJ4_def]
    have hRj := hR_pos j
    have hts : 0 < 2 * R j - 3 * R j / 2 := by linarith
    refine mul_nonneg (by positivity)
      (setIntegral_nonneg (measurableSet_annulusSet _ _) fun x _ ↦ by positivity)
  have hp1 : 3 / 2 < p := by linarith [hp.1]
  have hp2 : p ≤ 9 / 2 := hp.2
  have hp_pos : 0 < p := by linarith [hp.1]
  have hp1_pos : 0 < p - 1 := by linarith [hp.1]
  have h2p3_pos : 0 < 2 * p - 3 := by linarith [hp.1]
  have hr_pos : 0 < r := by linarith [hr.1]
  let C_PS : ℝ := poincareSobolevShell3Const 2
  have hPS_pos : 0 < C_PS := poincareSobolevShell3Const_pos 2
  rcases hr_branch with ⟨hr_lt, hcond⟩ | ⟨hr_ge, hcond⟩
  · have hr_lt3 : r < 3 := lt_of_lt_of_le hr_lt (two_mul_conjExp_le_three hp.1)
    have h6r_pos : 0 < 6 - r := by linarith
    obtain ⟨C_δ, hC_δ, hJ4⟩ := exists_termJ4_le_young hp1 hp2 hr.1 hr_lt zero_lt_one
    let b : ℝ := (6 - r) * conjExp p / ((3 - conjExp p) * r)
    have h3p'_eq : 3 - conjExp p = (2 * p - 3) / (p - 1) := by
      rw [conjExp_def]; field_simp; ring
    have h3p' : 0 < 3 - conjExp p := by rw [h3p'_eq]; positivity
    have hb_pos : 0 < b := by
      dsimp [b]
      have hp'0 : 0 < conjExp p := by rw [conjExp_def]; positivity
      positivity
    have hb_val : b = (6 - r) * p / ((2 * p - 3) * r) := by
      dsimp [b]; rw [h3p'_eq, conjExp_def]; field_simp
    have h2b : 2 / b = (4 * p - 6) * r / ((6 - r) * p) := by
      rw [hb_val]
      field_simp
      ring
    have hexp_eq : -b + b * α + 2 * γ =
        b * (-1 + α + ((4 * p - 6) * r / ((6 - r) * p)) * γ) := by
      rw [← h2b]
      field_simp [hb_pos.ne']
    have hexp_le : -b + b * α + 2 * γ ≤ 0 := by
      rw [hexp_eq]
      exact mul_nonpos_of_nonneg_of_nonpos hb_pos.le (by linarith)
    obtain ⟨C_R, _, hCR⟩ := exists_rpow_le_const_of_nonpos hR_top hexp_le
    let B : ℕ → ℝ := fun j ↦
      (C_PS * MeasureTheory.lpNorm (gradient θ) 2
        (volume.restrict (annulusSet (R j) (2 * R j)))) ^ 2 +
      (C_δ * 2 ^ b * C_R * M_Z ^ 2) * annularX α p (R j) u ^ b
    have hB_lim : Filter.Tendsto B Filter.atTop (nhds 0) := by
      have hg2 := ((hgθ_lim.comp hR_top).const_mul C_PS).pow 2
      have hXb : Filter.Tendsto (fun j ↦ annularX α p (R j) u ^ b) Filter.atTop (nhds 0) := by
        simpa [Function.comp_def, Real.zero_rpow hb_pos.ne'] using
          ((continuous_id.rpow_const (fun _ ↦ Or.inr hb_pos.le)).continuousAt.tendsto.comp hX)
      simpa [B] using hg2.add (hXb.const_mul (C_δ * 2 ^ b * C_R * M_Z ^ 2))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hB_lim hnonneg fun j ↦ ?_
    have hRj := hR_pos j
    have hbase := hJ4 hRj le_rfl (by linarith) le_rfl hu hθ.continuous
    have hsub : 2 * R j - 3 * R j / 2 = R j / 2 := by ring
    have hdiv_pow : C_δ / (R j / 2) ^ b = (C_δ * 2 ^ b) * R j ^ (-b) := by
      rw [Real.div_rpow hRj.le zero_le_two, Real.rpow_neg hRj.le]
      field_simp
    rw [hsub] at hbase
    dsimp [b] at hdiv_pow
    rw [hdiv_pow, lpNorm_u_rpow_eq (u := u) (α := α) hRj,
      lpNorm_theta_sub_sq_eq (θ := θ) (γ := γ) hRj] at hbase
    have hrew : 1 * MeasureTheory.lpNorm (fun x ↦ θ x - thetaMean (R j) θ) 6
          (volume.restrict (annulusSet (R j) (2 * R j))) ^ 2 +
        (C_δ * 2 ^ b) * R j ^ (-b) * (R j ^ (α * b) * annularX α p (R j) u ^ b) *
          (R j ^ (γ * 2) * annularZBar γ r (R j) θ ^ 2) =
        MeasureTheory.lpNorm (fun x ↦ θ x - thetaMean (R j) θ) 6
          (volume.restrict (annulusSet (R j) (2 * R j))) ^ 2 +
        (C_δ * 2 ^ b) * R j ^ (-b + b * α + 2 * γ) *
          annularZBar γ r (R j) θ ^ 2 * annularX α p (R j) u ^ b := by
      rw [one_mul]
      congr 1
      calc (C_δ * 2 ^ b) * R j ^ (-b) * (R j ^ (α * b) * annularX α p (R j) u ^ b) *
            (R j ^ (γ * 2) * annularZBar γ r (R j) θ ^ 2)
          = (C_δ * 2 ^ b) * (R j ^ (-b) * R j ^ (α * b) * R j ^ (γ * 2)) *
              annularZBar γ r (R j) θ ^ 2 * annularX α p (R j) u ^ b := by ring
        _ = (C_δ * 2 ^ b) * R j ^ (-b + b * α + 2 * γ) *
              annularZBar γ r (R j) θ ^ 2 * annularX α p (R j) u ^ b := by
            rw [rpow_three_mul hRj]
            congr 4; ring
    dsimp [b] at hrew
    rw [hrew] at hbase
    have hθ_sq : MeasureTheory.lpNorm (fun x ↦ θ x - thetaMean (R j) θ) 6
        (volume.restrict (annulusSet (R j) (2 * R j))) ^ 2 ≤
        (C_PS * MeasureTheory.lpNorm (gradient θ) 2
          (volume.restrict (annulusSet (R j) (2 * R j)))) ^ 2 :=
      pow_le_pow_left₀ MeasureTheory.lpNorm_nonneg (lpNorm_sub_thetaMean_annulusSet_le hRj hθ) 2
    have h1 := mul_four_le_of_nonneg (by positivity) (Real.rpow_nonneg hRj.le _) (sq_nonneg _)
      (Real.rpow_nonneg (annularX_nonneg hRj.le u) _)
      (le_rfl : C_δ * 2 ^ b ≤ C_δ * 2 ^ b) (hCR j)
      (pow_le_pow_left₀ (annularZBar_nonneg hRj.le θ) (hZ_bdd j) 2)
      (le_rfl : annularX α p (R j) u ^ b ≤ annularX α p (R j) u ^ b)
    dsimp [B, b] at hbase h1 ⊢
    linarith
  · obtain ⟨C_ge, hC_ge, hJ4⟩ := exists_termJ4_le_of_ge_two_conjExp hp1 hp2 hr_ge
    have hexp_le : 2 - 3 / p - 6 / r + α + 2 * γ ≤ 0 := by linarith
    obtain ⟨C_R, _, hCR⟩ := exists_rpow_le_const_of_nonpos hR_top hexp_le
    let B : ℕ → ℝ := fun j ↦ (2 * C_ge * C_R * M_Z ^ 2) * annularX α p (R j) u
    have hB_lim : Filter.Tendsto B Filter.atTop (nhds 0) := by
      simpa [B] using hX.const_mul (2 * C_ge * C_R * M_Z ^ 2)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hB_lim hnonneg fun j ↦ ?_
    have hRj := hR_pos j
    have hbase := hJ4 hRj le_rfl (by linarith) le_rfl hu hθ.continuous
    have hsub : 2 * R j - 3 * R j / 2 = R j / 2 := by ring
    rw [hsub, div_half_eq_two_mul_rpow_neg_one hRj,
      lpNorm_u_eq_rpow_annularX (u := u) (α := α) hRj,
      lpNorm_theta_sub_sq_eq (θ := θ) (γ := γ) hRj] at hbase
    have hrew : (2 * C_ge) * R j ^ (-(1 : ℝ)) * R j ^ (3 - 3 / p - 6 / r) *
        (R j ^ (γ * 2) * annularZBar γ r (R j) θ ^ 2) * (R j ^ α * annularX α p (R j) u) =
        (2 * C_ge) * R j ^ (2 - 3 / p - 6 / r + α + 2 * γ) *
          annularZBar γ r (R j) θ ^ 2 * annularX α p (R j) u := by
      calc (2 * C_ge) * R j ^ (-(1 : ℝ)) * R j ^ (3 - 3 / p - 6 / r) *
            (R j ^ (γ * 2) * annularZBar γ r (R j) θ ^ 2) * (R j ^ α * annularX α p (R j) u)
          = (2 * C_ge) *
              (R j ^ (-(1 : ℝ)) * R j ^ (3 - 3 / p - 6 / r) * R j ^ (γ * 2) * R j ^ α) *
              annularZBar γ r (R j) θ ^ 2 * annularX α p (R j) u := by ring
        _ = (2 * C_ge) * R j ^ (2 - 3 / p - 6 / r + α + 2 * γ) *
              annularZBar γ r (R j) θ ^ 2 * annularX α p (R j) u := by
            rw [rpow_four_mul hRj]
            congr 4; ring
    rw [hrew] at hbase
    dsimp [B]
    have h1 := mul_four_le_of_nonneg (by positivity) (Real.rpow_nonneg hRj.le _) (sq_nonneg _)
      (annularX_nonneg hRj.le u)
      (le_rfl : 2 * C_ge ≤ 2 * C_ge) (hCR j)
      (pow_le_pow_left₀ (annularZBar_nonneg hRj.le θ) (hZ_bdd j) 2)
      (le_rfl : annularX α p (R j) u ≤ annularX α p (R j) u)
    linarith

private lemma stage2_J5_tendsto_zero
    {v : Euc3 → Euc3} {θ : Euc3 → ℝ} (hv : Continuous v) (hθ : ContDiff ℝ 1 θ)
    {q r β γ : ℝ} (hq : q ∈ Set.Icc (1 : ℝ) 6) (hr : r ∈ Set.Icc (1 : ℝ) 6)
    {R : ℕ → ℝ} (hR_pos : ∀ j, 0 < R j)
    (hR_top : Filter.Tendsto R Filter.atTop Filter.atTop)
    {M_Y M_Z : ℝ} (_hMY_nn : 0 ≤ M_Y) (_hMZ_nn : 0 ≤ M_Z)
    (hY_bdd : ∀ j, annularY β q (R j) v ≤ M_Y)
    (hZ_bdd : ∀ j, annularZBar γ r (R j) θ ≤ M_Z)
    (hv_lim : Filter.Tendsto
      (fun r : ℝ ↦ MeasureTheory.lpNorm v 6 (volume.restrict (annulusSet r (2 * r))))
      Filter.atTop (nhds 0))
    (hgθ_lim : Filter.Tendsto
      (fun r : ℝ ↦ MeasureTheory.lpNorm (gradient θ) 2 (volume.restrict (annulusSet r (2 * r))))
      Filter.atTop (nhds 0))
    (hqr_stage2 :
      (q < 2 ∧ r < 2 ∧ (2 * q / (6 - q)) * β + (2 * r / (6 - r)) * γ ≤ 1) ∨
      (q < 2 ∧ 2 ≤ r ∧ (2 * q / (6 - q)) * β + γ ≤ (6 - r) / (2 * r)) ∨
      (2 ≤ q ∧ r < 2 ∧ β + (2 * r / (6 - r)) * γ ≤ (6 - q) / (2 * q)) ∨
      (2 ≤ q ∧ 2 ≤ r ∧ β + γ < 3 / q + 3 / r - 2)) :
    Filter.Tendsto (fun j ↦ termJ5 (R j) (3 * R j / 2) (2 * R j) v θ) Filter.atTop (nhds 0) := by
  have hnonneg : ∀ j, 0 ≤ termJ5 (R j) (3 * R j / 2) (2 * R j) v θ := fun j ↦ by
    rw [termJ5_def]
    have hRj := hR_pos j
    have hts : 0 < 2 * R j - 3 * R j / 2 := by linarith
    refine mul_nonneg (by positivity)
      (setIntegral_nonneg (measurableSet_annulusSet _ _) fun x _ ↦ by positivity)
  have hq_pos : 0 < q := by linarith [hq.1]
  have hr_pos : 0 < r := by linarith [hr.1]
  let C_PS : ℝ := poincareSobolevShell3Const 2
  have hPS_pos : 0 < C_PS := poincareSobolevShell3Const_pos 2
  rcases hqr_stage2 with ⟨hq2, hr2, hcond⟩ | ⟨hq2, hr2, hcond⟩ |
      ⟨hq2, hr2, hcond⟩ | ⟨hq2, hr2, hcond⟩
  · have h6q_pos : 0 < 6 - q := by linarith
    have h6r_pos : 0 < 6 - r := by linarith
    let py : ℝ := 2 * q / (6 - q)
    let pz : ℝ := 2 * r / (6 - r)
    let q6 : ℝ := 3 * (2 - q) / (6 - q)
    let r6 : ℝ := 3 * (2 - r) / (6 - r)
    have h2q : 0 < 2 - q := by linarith
    have h2r : 0 < 2 - r := by linarith
    have hpy : 0 < py := by dsimp [py]; positivity
    have hpz : 0 < pz := by dsimp [pz]; positivity
    have hq6 : 0 < q6 := by dsimp [q6]; positivity
    have hr6 : 0 < r6 := by dsimp [r6]; positivity
    have hexp_le : -1 + py * β + pz * γ ≤ 0 := by dsimp [py, pz]; linarith
    obtain ⟨C_R, _, hCR⟩ := exists_rpow_le_const_of_nonpos hR_top hexp_le
    let B : ℕ → ℝ := fun j ↦
      (2 * C_R * M_Y ^ py * M_Z ^ pz) *
        (MeasureTheory.lpNorm v 6 (volume.restrict (annulusSet (R j) (2 * R j))) ^ q6 *
          (C_PS * MeasureTheory.lpNorm (gradient θ) 2
            (volume.restrict (annulusSet (R j) (2 * R j)))) ^ r6)
    have hB_lim : Filter.Tendsto B Filter.atTop (nhds 0) := by
      have hv_pow : Filter.Tendsto
          (fun j ↦ MeasureTheory.lpNorm v 6 (volume.restrict (annulusSet (R j) (2 * R j))) ^ q6)
          Filter.atTop (nhds 0) := by
        simpa [Function.comp_def, Real.zero_rpow hq6.ne'] using
          ((continuous_id.rpow_const (fun _ ↦ Or.inr hq6.le)).continuousAt.tendsto.comp
            (hv_lim.comp hR_top))
      have hg_pow : Filter.Tendsto
          (fun j ↦ (C_PS * MeasureTheory.lpNorm (gradient θ) 2
            (volume.restrict (annulusSet (R j) (2 * R j)))) ^ r6)
          Filter.atTop (nhds 0) := by
        have h1 : Filter.Tendsto
            (fun j ↦ C_PS * MeasureTheory.lpNorm (gradient θ) 2
              (volume.restrict (annulusSet (R j) (2 * R j))))
            Filter.atTop (nhds 0) := by
          simpa [mul_zero] using (hgθ_lim.comp hR_top).const_mul C_PS
        simpa [Function.comp_def, Real.zero_rpow hr6.ne'] using
          ((continuous_id.rpow_const (fun _ ↦ Or.inr hr6.le)).continuousAt.tendsto.comp h1)
      simpa [B] using (hv_pow.mul hg_pow).const_mul (2 * C_R * M_Y ^ py * M_Z ^ pz)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hB_lim hnonneg fun j ↦ ?_
    have hRj := hR_pos j
    have hbase := termJ5_le_interp_lt_two (R := R j) (s := 3 * R j / 2) (t := 2 * R j)
      hq.1 hq2 hr.1 hr2 hRj le_rfl (by linarith) hv hθ.continuous
    have hsub : 2 * R j - 3 * R j / 2 = R j / 2 := by ring
    rw [hsub, div_half_eq_two_mul_rpow_neg_one hRj, lpNorm_v_rpow_eq (β := β) hRj,
      lpNorm_theta_sub_rpow_eq (γ := γ) hRj] at hbase
    have hrew : (2 * (1 : ℝ)) * R j ^ (-(1 : ℝ)) * (R j ^ (β * py) * annularY β q (R j) v ^ py) *
        (R j ^ (γ * pz) * annularZBar γ r (R j) θ ^ pz) *
        MeasureTheory.lpNorm v 6 (volume.restrict (annulusSet (R j) (2 * R j))) ^ q6 *
        MeasureTheory.lpNorm (fun x ↦ θ x - thetaMean (R j) θ) 6
          (volume.restrict (annulusSet (R j) (2 * R j))) ^ r6 =
        2 * R j ^ (-1 + py * β + pz * γ) * annularY β q (R j) v ^ py *
          annularZBar γ r (R j) θ ^ pz *
          (MeasureTheory.lpNorm v 6 (volume.restrict (annulusSet (R j) (2 * R j))) ^ q6 *
            MeasureTheory.lpNorm (fun x ↦ θ x - thetaMean (R j) θ) 6
              (volume.restrict (annulusSet (R j) (2 * R j))) ^ r6) := by
      calc (2 * (1 : ℝ)) * R j ^ (-(1 : ℝ)) * (R j ^ (β * py) * annularY β q (R j) v ^ py) *
            (R j ^ (γ * pz) * annularZBar γ r (R j) θ ^ pz) *
            MeasureTheory.lpNorm v 6 (volume.restrict (annulusSet (R j) (2 * R j))) ^ q6 *
            MeasureTheory.lpNorm (fun x ↦ θ x - thetaMean (R j) θ) 6
              (volume.restrict (annulusSet (R j) (2 * R j))) ^ r6
          = 2 * (R j ^ (-(1 : ℝ)) * R j ^ (β * py) * R j ^ (γ * pz)) *
              annularY β q (R j) v ^ py * annularZBar γ r (R j) θ ^ pz *
              (MeasureTheory.lpNorm v 6 (volume.restrict (annulusSet (R j) (2 * R j))) ^ q6 *
                MeasureTheory.lpNorm (fun x ↦ θ x - thetaMean (R j) θ) 6
                  (volume.restrict (annulusSet (R j) (2 * R j))) ^ r6) := by ring
        _ = 2 * R j ^ (-1 + py * β + pz * γ) * annularY β q (R j) v ^ py *
              annularZBar γ r (R j) θ ^ pz *
              (MeasureTheory.lpNorm v 6 (volume.restrict (annulusSet (R j) (2 * R j))) ^ q6 *
                MeasureTheory.lpNorm (fun x ↦ θ x - thetaMean (R j) θ) 6
                  (volume.restrict (annulusSet (R j) (2 * R j))) ^ r6) := by
            rw [rpow_three_mul hRj]
            congr 5; ring
    dsimp [py, pz, q6, r6] at hrew
    rw [hrew] at hbase
    have hθ_pow : MeasureTheory.lpNorm (fun x ↦ θ x - thetaMean (R j) θ) 6
        (volume.restrict (annulusSet (R j) (2 * R j))) ^ r6 ≤
        (C_PS * MeasureTheory.lpNorm (gradient θ) 2
          (volume.restrict (annulusSet (R j) (2 * R j)))) ^ r6 :=
      Real.rpow_le_rpow MeasureTheory.lpNorm_nonneg
        (lpNorm_sub_thetaMean_annulusSet_le hRj hθ) hr6.le
    have hprod_le :
        MeasureTheory.lpNorm v 6 (volume.restrict (annulusSet (R j) (2 * R j))) ^ q6 *
          MeasureTheory.lpNorm (fun x ↦ θ x - thetaMean (R j) θ) 6
            (volume.restrict (annulusSet (R j) (2 * R j))) ^ r6 ≤
        MeasureTheory.lpNorm v 6 (volume.restrict (annulusSet (R j) (2 * R j))) ^ q6 *
          (C_PS * MeasureTheory.lpNorm (gradient θ) 2
            (volume.restrict (annulusSet (R j) (2 * R j)))) ^ r6 :=
      mul_le_mul_of_nonneg_left hθ_pow (Real.rpow_nonneg MeasureTheory.lpNorm_nonneg _)
    have hcoef_le := mul_four_le_of_nonneg zero_le_two (Real.rpow_nonneg hRj.le _)
      (Real.rpow_nonneg (annularY_nonneg hRj.le v) _)
      (Real.rpow_nonneg (annularZBar_nonneg hRj.le θ) _) le_rfl (hCR j)
      (Real.rpow_le_rpow (annularY_nonneg hRj.le v) (hY_bdd j) hpy.le)
      (Real.rpow_le_rpow (annularZBar_nonneg hRj.le θ) (hZ_bdd j) hpz.le)
    dsimp [B, py, pz, q6, r6] at hbase hcoef_le ⊢
    exact hbase.trans (mul_le_mul hcoef_le hprod_le
      (mul_nonneg (Real.rpow_nonneg MeasureTheory.lpNorm_nonneg _)
        (Real.rpow_nonneg MeasureTheory.lpNorm_nonneg _))
      (by positivity))
  · have h6q_pos : 0 < 6 - q := by linarith
    obtain ⟨C₅, hC₅, hJ5⟩ := exists_termJ5_le_interp_left hq.1 hq2 hr2 hr.2
    let py : ℝ := 2 * q / (6 - q)
    let q6 : ℝ := 3 * (2 - q) / (6 - q)
    have h2q : 0 < 2 - q := by linarith
    have hpy : 0 < py := by dsimp [py]; positivity
    have hq6 : 0 < q6 := by dsimp [q6]; positivity
    have hr_id : -1 + 3 * (1 / 2 - 1 / r) = -((6 - r) / (2 * r)) := by
      field_simp
      ring
    have hexp_le : -1 + 3 * (1 / 2 - 1 / r) + py * β + γ ≤ 0 := by
      dsimp [py]
      linarith [hcond, hr_id]
    obtain ⟨C_R, _, hCR⟩ := exists_rpow_le_const_of_nonpos hR_top hexp_le
    let B : ℕ → ℝ := fun j ↦
      (2 * C₅ * C_R * M_Y ^ py * M_Z) *
        MeasureTheory.lpNorm v 6 (volume.restrict (annulusSet (R j) (2 * R j))) ^ q6
    have hB_lim : Filter.Tendsto B Filter.atTop (nhds 0) := by
      have hv_pow : Filter.Tendsto
          (fun j ↦ MeasureTheory.lpNorm v 6 (volume.restrict (annulusSet (R j) (2 * R j))) ^ q6)
          Filter.atTop (nhds 0) := by
        simpa [Function.comp_def, Real.zero_rpow hq6.ne'] using
          ((continuous_id.rpow_const (fun _ ↦ Or.inr hq6.le)).continuousAt.tendsto.comp
            (hv_lim.comp hR_top))
      simpa [B] using hv_pow.const_mul (2 * C₅ * C_R * M_Y ^ py * M_Z)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hB_lim hnonneg fun j ↦ ?_
    have hRj := hR_pos j
    have hbase := hJ5 hRj le_rfl (by linarith) le_rfl hv hθ.continuous
    have hsub : 2 * R j - 3 * R j / 2 = R j / 2 := by ring
    rw [hsub, div_half_eq_two_mul_rpow_neg_one hRj, lpNorm_v_rpow_eq (β := β) hRj,
      lpNorm_theta_sub_eq_rpow_annularZBar (γ := γ) hRj] at hbase
    have hrew : (2 * C₅) * R j ^ (-(1 : ℝ)) * R j ^ (3 * (1 / 2 - 1 / r)) *
        (R j ^ (β * py) * annularY β q (R j) v ^ py) * (R j ^ γ * annularZBar γ r (R j) θ) *
        MeasureTheory.lpNorm v 6 (volume.restrict (annulusSet (R j) (2 * R j))) ^ q6 =
        (2 * C₅) * R j ^ (-1 + 3 * (1 / 2 - 1 / r) + py * β + γ) *
          annularY β q (R j) v ^ py * annularZBar γ r (R j) θ *
          MeasureTheory.lpNorm v 6 (volume.restrict (annulusSet (R j) (2 * R j))) ^ q6 := by
      calc (2 * C₅) * R j ^ (-(1 : ℝ)) * R j ^ (3 * (1 / 2 - 1 / r)) *
            (R j ^ (β * py) * annularY β q (R j) v ^ py) *
            (R j ^ γ * annularZBar γ r (R j) θ) *
            MeasureTheory.lpNorm v 6 (volume.restrict (annulusSet (R j) (2 * R j))) ^ q6
          = (2 * C₅) *
              (R j ^ (-(1 : ℝ)) * R j ^ (3 * (1 / 2 - 1 / r)) * R j ^ (β * py) * R j ^ γ) *
              annularY β q (R j) v ^ py * annularZBar γ r (R j) θ *
              MeasureTheory.lpNorm v 6 (volume.restrict (annulusSet (R j) (2 * R j))) ^ q6 := by
            ring
        _ = (2 * C₅) * R j ^ (-1 + 3 * (1 / 2 - 1 / r) + py * β + γ) *
              annularY β q (R j) v ^ py * annularZBar γ r (R j) θ *
              MeasureTheory.lpNorm v 6 (volume.restrict (annulusSet (R j) (2 * R j))) ^ q6 := by
            rw [rpow_four_mul hRj]
            congr 5; ring
    dsimp [py, q6] at hrew
    rw [hrew] at hbase
    have hcoef_le := mul_four_le_of_nonneg (a₁ := 2 * C₅) (by positivity)
      (Real.rpow_nonneg hRj.le _) (Real.rpow_nonneg (annularY_nonneg hRj.le v) _)
      (annularZBar_nonneg hRj.le θ) le_rfl (hCR j)
      (Real.rpow_le_rpow (annularY_nonneg hRj.le v) (hY_bdd j) hpy.le) (hZ_bdd j)
    dsimp [B, py, q6] at hbase hcoef_le ⊢
    exact hbase.trans (mul_le_mul_of_nonneg_right hcoef_le
      (Real.rpow_nonneg MeasureTheory.lpNorm_nonneg _))
  · have h6r_pos : 0 < 6 - r := by linarith
    obtain ⟨C₅, hC₅, hJ5⟩ := exists_termJ5_le_interp_right hq2 hq.2 hr.1 hr2
    let pz : ℝ := 2 * r / (6 - r)
    let r6 : ℝ := 3 * (2 - r) / (6 - r)
    have h2r : 0 < 2 - r := by linarith
    have hpz : 0 < pz := by dsimp [pz]; positivity
    have hr6 : 0 < r6 := by dsimp [r6]; positivity
    have hq_id : -1 + 3 * (1 / 2 - 1 / q) = -((6 - q) / (2 * q)) := by
      field_simp
      ring
    have hexp_le : -1 + 3 * (1 / 2 - 1 / q) + β + pz * γ ≤ 0 := by
      dsimp [pz]
      linarith [hcond, hq_id]
    obtain ⟨C_R, _, hCR⟩ := exists_rpow_le_const_of_nonpos hR_top hexp_le
    let B : ℕ → ℝ := fun j ↦
      (2 * C₅ * C_R * M_Y * M_Z ^ pz) *
        (C_PS * MeasureTheory.lpNorm (gradient θ) 2
          (volume.restrict (annulusSet (R j) (2 * R j)))) ^ r6
    have hB_lim : Filter.Tendsto B Filter.atTop (nhds 0) := by
      have hg_pow : Filter.Tendsto
          (fun j ↦ (C_PS * MeasureTheory.lpNorm (gradient θ) 2
            (volume.restrict (annulusSet (R j) (2 * R j)))) ^ r6)
          Filter.atTop (nhds 0) := by
        have h1 : Filter.Tendsto
            (fun j ↦ C_PS * MeasureTheory.lpNorm (gradient θ) 2
              (volume.restrict (annulusSet (R j) (2 * R j))))
            Filter.atTop (nhds 0) := by
          simpa [mul_zero] using (hgθ_lim.comp hR_top).const_mul C_PS
        simpa [Function.comp_def, Real.zero_rpow hr6.ne'] using
          ((continuous_id.rpow_const (fun _ ↦ Or.inr hr6.le)).continuousAt.tendsto.comp h1)
      simpa [B] using hg_pow.const_mul (2 * C₅ * C_R * M_Y * M_Z ^ pz)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hB_lim hnonneg fun j ↦ ?_
    have hRj := hR_pos j
    have hbase := hJ5 hRj le_rfl (by linarith) le_rfl hv hθ.continuous
    have hsub : 2 * R j - 3 * R j / 2 = R j / 2 := by ring
    rw [hsub, div_half_eq_two_mul_rpow_neg_one hRj, lpNorm_v_eq_rpow_annularY (β := β) hRj,
      lpNorm_theta_sub_rpow_eq (γ := γ) hRj] at hbase
    have hrew : (2 * C₅) * R j ^ (-(1 : ℝ)) * R j ^ (3 * (1 / 2 - 1 / q)) *
        (R j ^ β * annularY β q (R j) v) * (R j ^ (γ * pz) * annularZBar γ r (R j) θ ^ pz) *
        MeasureTheory.lpNorm (fun x ↦ θ x - thetaMean (R j) θ) 6
          (volume.restrict (annulusSet (R j) (2 * R j))) ^ r6 =
        (2 * C₅) * R j ^ (-1 + 3 * (1 / 2 - 1 / q) + β + pz * γ) *
          annularY β q (R j) v * annularZBar γ r (R j) θ ^ pz *
          MeasureTheory.lpNorm (fun x ↦ θ x - thetaMean (R j) θ) 6
            (volume.restrict (annulusSet (R j) (2 * R j))) ^ r6 := by
      calc (2 * C₅) * R j ^ (-(1 : ℝ)) * R j ^ (3 * (1 / 2 - 1 / q)) *
            (R j ^ β * annularY β q (R j) v) *
            (R j ^ (γ * pz) * annularZBar γ r (R j) θ ^ pz) *
            MeasureTheory.lpNorm (fun x ↦ θ x - thetaMean (R j) θ) 6
              (volume.restrict (annulusSet (R j) (2 * R j))) ^ r6
          = (2 * C₅) *
              (R j ^ (-(1 : ℝ)) * R j ^ (3 * (1 / 2 - 1 / q)) * R j ^ β * R j ^ (γ * pz)) *
              annularY β q (R j) v * annularZBar γ r (R j) θ ^ pz *
              MeasureTheory.lpNorm (fun x ↦ θ x - thetaMean (R j) θ) 6
                (volume.restrict (annulusSet (R j) (2 * R j))) ^ r6 := by ring
        _ = (2 * C₅) * R j ^ (-1 + 3 * (1 / 2 - 1 / q) + β + pz * γ) *
              annularY β q (R j) v * annularZBar γ r (R j) θ ^ pz *
              MeasureTheory.lpNorm (fun x ↦ θ x - thetaMean (R j) θ) 6
                (volume.restrict (annulusSet (R j) (2 * R j))) ^ r6 := by
            rw [rpow_four_mul hRj]
            congr 5; ring
    dsimp [pz, r6] at hrew
    rw [hrew] at hbase
    have hθ_pow : MeasureTheory.lpNorm (fun x ↦ θ x - thetaMean (R j) θ) 6
        (volume.restrict (annulusSet (R j) (2 * R j))) ^ r6 ≤
        (C_PS * MeasureTheory.lpNorm (gradient θ) 2
          (volume.restrict (annulusSet (R j) (2 * R j)))) ^ r6 :=
      Real.rpow_le_rpow MeasureTheory.lpNorm_nonneg
        (lpNorm_sub_thetaMean_annulusSet_le hRj hθ) hr6.le
    have hcoef_le := mul_four_le_of_nonneg (a₁ := 2 * C₅) (by positivity)
      (Real.rpow_nonneg hRj.le _) (annularY_nonneg hRj.le v)
      (Real.rpow_nonneg (annularZBar_nonneg hRj.le θ) _) le_rfl (hCR j) (hY_bdd j)
      (Real.rpow_le_rpow (annularZBar_nonneg hRj.le θ) (hZ_bdd j) hpz.le)
    dsimp [B, pz, r6] at hbase hcoef_le ⊢
    exact hbase.trans (mul_le_mul hcoef_le hθ_pow (Real.rpow_nonneg MeasureTheory.lpNorm_nonneg _)
      (by positivity))
  · obtain ⟨C₅, hC₅, hJ5⟩ := exists_termJ5_le_of_ge_two hq2 hq.2 hr2 hr.2
    let e : ℝ := -(1 : ℝ) + 3 * (1 - 1 / q - 1 / r) + β + γ
    have he_id : -(1 : ℝ) + 3 * (1 - 1 / q - 1 / r) = -(3 / q + 3 / r - 2) := by ring
    have he_neg : e < 0 := by
      dsimp [e]
      linarith [hcond, he_id]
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
      calc (2 * C₅) * R j ^ (-(1 : ℝ)) * R j ^ (3 * (1 - 1 / q - 1 / r)) *
            (R j ^ β * annularY β q (R j) v) * (R j ^ γ * annularZBar γ r (R j) θ)
          = (2 * C₅) *
              (R j ^ (-(1 : ℝ)) * R j ^ (3 * (1 - 1 / q - 1 / r)) * R j ^ β * R j ^ γ) *
              annularY β q (R j) v * annularZBar γ r (R j) θ := by ring
        _ = (2 * C₅) * R j ^ e * annularY β q (R j) v * annularZBar γ r (R j) θ := by
            rw [rpow_four_mul hRj]
    rw [hrew] at hbase
    dsimp [B]
    have h1 := mul_four_le_of_nonneg (by positivity) (Real.rpow_nonneg hRj.le _)
      (annularY_nonneg hRj.le v) (annularZBar_nonneg hRj.le θ)
      (le_rfl : 2 * C₅ ≤ 2 * C₅) (le_rfl : R j ^ e ≤ R j ^ e) (hY_bdd j) (hZ_bdd j)
    linarith

private lemma regimeA1To9_stage2_qr {p q r α β γ : ℝ} (hA : IsRegimeA1To9 p q r α β γ) :
    (q < 2 ∧ r < 2 ∧ (2 * q / (6 - q)) * β + (2 * r / (6 - r)) * γ ≤ 1) ∨
    (q < 2 ∧ 2 ≤ r ∧ (2 * q / (6 - q)) * β + γ ≤ (6 - r) / (2 * r)) ∨
    (2 ≤ q ∧ r < 2 ∧ β + (2 * r / (6 - r)) * γ ≤ (6 - q) / (2 * q)) ∨
    (2 ≤ q ∧ 2 ≤ r ∧ β + γ < 3 / q + 3 / r - 2) := by
  rcases hA with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9
  · exact Or.inl ⟨h1.2.1.2, h1.2.2.1.2, h1.2.2.2.2.2⟩
  · exact Or.inr (Or.inl ⟨h2.2.1.2, h2.2.2.1.1, h2.2.2.2.2.2⟩)
  · exact Or.inr (Or.inl ⟨h3.2.1.2,
      (two_le_two_mul_conjExp (by linarith [h3.1.1])).trans h3.2.2.1.1, h3.2.2.2.2.2⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h4.2.1.1, h4.2.2.1.2, h4.2.2.2.2.2⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨h5.2.1.1, h5.2.2.1.1, h5.2.2.2.2.2⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨h6.2.1.1,
      (two_le_two_mul_conjExp (by linarith [h6.1.1])).trans h6.2.2.1.1, h6.2.2.2.2.2⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨(two_le_two_mul_conjExp (by linarith [h7.1.1])).trans h7.2.1.1,
      h7.2.2.1.2, h7.2.2.2.2.2⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨(two_le_two_mul_conjExp (by linarith [h8.1.1])).trans h8.2.1.1,
      h8.2.2.1.1, h8.2.2.2.2.2⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨(two_le_two_mul_conjExp (by linarith [h9.1.1])).trans h9.2.1.1,
      (two_le_two_mul_conjExp (by linarith [h9.1.1])).trans h9.2.2.1.1, h9.2.2.2.2.2⟩))

end Stage2Bounds

/-! ## 2. Theorem 1.1 (`\label{main1}`) Across All Nine Regimes `(A1)`–`(A9)` -/

/-- **Theorem 1.1 (`\label{main1}`, lines 201–207 and 624–694 of `main.tex`):** if `(u, pr, v, θ)`
is a smooth solution of the 3D steady tropical climate system, `(p, q, r, α, β, γ)` belongs to any
of the nine regimes `(A1)`–`(A9)` with `0 ≤ α ≤ 3 / p - 2 / 3`, `0 ≤ β ≤ 3 / q - 1 / 2`,
`0 ≤ γ ≤ 3 / r - 1 / 2`, and along `0 < R₁ < R₂ < ⋯ < R_j → +∞` we have `X(R_j) → 0` while
`Y(R_j)` and `Z̄(R_j)` converge to finite limits, then `u = 0`, `v = 0`, and `θ` is constant. -/
theorem liouville_theorem_main1
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {pr : EuclideanSpace ℝ (Fin 3) → ℝ}
    {v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {θ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hsol : IsSteadyTropicalClimateSolution u pr v θ)
    {p q r α β γ : ℝ}
    (hp : p ∈ Set.Icc (3 : ℝ) (9 / 2))
    (hq : q ∈ Set.Icc (1 : ℝ) 6)
    (hr : r ∈ Set.Icc (1 : ℝ) 6)
    (hα : α ∈ Set.Icc (0 : ℝ) (3 / p - 2 / 3))
    (hβ : β ∈ Set.Icc (0 : ℝ) (3 / q - 1 / 2))
    (hγ : γ ∈ Set.Icc (0 : ℝ) (3 / r - 1 / 2))
    {R : ℕ → ℝ} (hR_pos : ∀ j, 0 < R j) (_hR_mono : StrictMono R)
    (hR_top : Filter.Tendsto R Filter.atTop Filter.atTop)
    (hX : Filter.Tendsto (fun j ↦ annularX α p (R j) u) Filter.atTop (nhds 0))
    (hY : ∃ L_y : ℝ, Filter.Tendsto (fun j ↦ annularY β q (R j) v) Filter.atTop (nhds L_y))
    (hZ : ∃ L_z : ℝ, Filter.Tendsto (fun j ↦ annularZBar γ r (R j) θ) Filter.atTop (nhds L_z))
    (hA : IsRegimeA1To9 p q r α β γ) :
    u = 0 ∧ v = 0 ∧ ∃ c : ℝ, θ = fun _ ↦ c := by
  rcases hsol with ⟨hu_inf, hpr_inf, hv_inf, hθ_inf, h_eq1, h_eq2, h_eq3, h_eq4⟩
  have hsol' : IsSteadyTropicalClimateSolution u pr v θ :=
    ⟨hu_inf, hpr_inf, hv_inf, hθ_inf, h_eq1, h_eq2, h_eq3, h_eq4⟩
  have hu1 : ContDiff ℝ 1 u := hu_inf.of_le (by simp)
  have hv1 : ContDiff ℝ 1 v := hv_inf.of_le (by simp)
  have hθ1 : ContDiff ℝ 1 θ := hθ_inf.of_le (by simp)
  obtain ⟨L_y, hY_lim⟩ := hY
  obtain ⟨L_z, hZ_lim⟩ := hZ
  obtain ⟨M_X, hMX_nn, hX_bdd⟩ := exists_nonneg_bound_of_tendsto hX
  obtain ⟨M_Y, hMY_nn, hY_bdd⟩ := exists_nonneg_bound_of_tendsto hY_lim
  obtain ⟨M_Z, hMZ_nn, hZ_bdd⟩ := exists_nonneg_bound_of_tendsto hZ_lim
  obtain ⟨C, C_bog, hC_pos, hCbog_pos, hstep⟩ := exists_energyBall_step_bound
  have hp_gt1 : 1 < p := by linarith [hp.1]
  have hCbog_p : 0 < C_bog p := hCbog_pos hp_gt1
  let δ : ℝ := 1 / (12 * C)
  have hδ_pos : 0 < δ := by positivity
  obtain ⟨hq_br, hr_br, hqr_br⟩ := regimeA1To9_branches hA
  obtain ⟨C_u1, C_v1, C_θ1, C_1, hCu1, hCv1, hCθ1, hC1, hJ1⟩ :=
    exists_termJ1_le_young (p := p) (by linarith [hp.1]) hq.1 hr.1 hδ_pos hδ_pos hδ_pos
  obtain ⟨C_2, hC2, hJ2⟩ := exists_termJ2_le_of_three_le hp.1
  obtain ⟨e₃, M₃, he₃_nn, hM₃_nn, A₃, hA₃_nn, hA₃_bdd, hJ3⟩ :=
    stage1_J3_step hu1.continuous hv1.continuous hp hq hCbog_p hδ_pos hR_pos hR_top
      hMX_nn hMY_nn hX_bdd hY_bdd hq_br
  obtain ⟨e₄, M₄, he₄_nn, hM₄_nn, A₄, hA₄_nn, hA₄_bdd, hJ4⟩ :=
    stage1_J4_step hu1.continuous hθ1.continuous hp hr hδ_pos hR_pos hR_top
      hMX_nn hMZ_nn hX_bdd hZ_bdd hr_br
  obtain ⟨e₅, M₅, he₅_nn, hM₅_nn, A₅, hA₅_nn, hA₅_bdd, hJ5⟩ :=
    stage1_J5_step hv1.continuous hθ1.continuous hq hr hδ_pos hR_pos hR_top
      hMY_nn hMZ_nn hY_bdd hZ_bdd hqr_br
  let α_vec : Fin 10 → ℝ := ![6 / p - 1, 2, 6 / q - 1, 2, 6 / r - 1, 2, 1, e₃, e₄, e₅]
  have hα_vec_nn : ∀ i : Fin 10, 0 ≤ α_vec i := by
    intro i
    fin_cases i <;> dsimp [α_vec]
    · have : 6 / (9 / 2 : ℝ) ≤ 6 / p :=
        div_le_div_of_nonneg_left (by norm_num) (by linarith [hp.1]) hp.2
      linarith
    · norm_num
    · have : 6 / (6 : ℝ) ≤ 6 / q :=
        div_le_div_of_nonneg_left (by norm_num) (by linarith [hq.1]) hq.2
      linarith
    · norm_num
    · have : 6 / (6 : ℝ) ≤ 6 / r :=
        div_le_div_of_nonneg_left (by norm_num) (by linarith [hr.1]) hr.2
      linarith
    · norm_num
    · norm_num
    · exact he₃_nn
    · exact he₄_nn
    · exact he₅_nn
  let A_vec : ℕ → Fin 10 → ℝ := fun j ↦
    ![C * C_u1 * MeasureTheory.lpNorm u (ENNReal.ofReal p)
        (volume.restrict (annulusSet (R j) (2 * R j))) ^ 2,
      C * C_1 * R j ^ (3 - 6 / p) * MeasureTheory.lpNorm u (ENNReal.ofReal p)
        (volume.restrict (annulusSet (R j) (2 * R j))) ^ 2,
      C * C_v1 * MeasureTheory.lpNorm v (ENNReal.ofReal q)
        (volume.restrict (annulusSet (R j) (2 * R j))) ^ 2,
      C * C_1 * R j ^ (3 - 6 / q) * MeasureTheory.lpNorm v (ENNReal.ofReal q)
        (volume.restrict (annulusSet (R j) (2 * R j))) ^ 2,
      C * C_θ1 * MeasureTheory.lpNorm (fun x ↦ θ x - thetaMean (R j) θ) (ENNReal.ofReal r)
        (volume.restrict (annulusSet (R j) (2 * R j))) ^ 2,
      C * C_1 * R j ^ (3 - 6 / r) *
        MeasureTheory.lpNorm (fun x ↦ θ x - thetaMean (R j) θ) (ENNReal.ofReal r)
          (volume.restrict (annulusSet (R j) (2 * R j))) ^ 2,
      C * C_2 * R j ^ (3 - 9 / p) * MeasureTheory.lpNorm u (ENNReal.ofReal p)
        (volume.restrict (annulusSet (R j) (2 * R j))) ^ 3,
      C * A₃ j,
      C * A₄ j,
      C * A₅ j]
  have hA_vec_nn : ∀ (j : ℕ) (i : Fin 10), 0 ≤ A_vec j i := by
    intro j i
    have hRj := hR_pos j
    fin_cases i <;> dsimp [A_vec]
    · positivity
    · exact mul_nonneg (mul_nonneg (mul_nonneg hC_pos.le hC1.le) (Real.rpow_nonneg hRj.le _))
        (sq_nonneg _)
    · positivity
    · exact mul_nonneg (mul_nonneg (mul_nonneg hC_pos.le hC1.le) (Real.rpow_nonneg hRj.le _))
        (sq_nonneg _)
    · positivity
    · exact mul_nonneg (mul_nonneg (mul_nonneg hC_pos.le hC1.le) (Real.rpow_nonneg hRj.le _))
        (sq_nonneg _)
    · exact mul_nonneg (mul_nonneg (mul_nonneg hC_pos.le hC2.le) (Real.rpow_nonneg hRj.le _))
        (pow_nonneg MeasureTheory.lpNorm_nonneg 3)
    · exact mul_nonneg hC_pos.le (hA₃_nn j)
    · exact mul_nonneg hC_pos.le (hA₄_nn j)
    · exact mul_nonneg hC_pos.le (hA₅_nn j)
  have hstep_iter : ∀ (j : ℕ) (s t : ℝ),
      3 * R j / 2 ≤ s → s < t → t ≤ 2 * R j →
      energyBall (R j) s u v θ ≤
        (1 / 2 : ℝ) * energyBall (R j) t u v θ +
          ∑ i : Fin 10, A_vec j i / (t - s) ^ α_vec i := by
    intro j s t hs hst ht
    have hRj := hR_pos j
    obtain ⟨w, hw_cd, hw_bd, hraw⟩ := hstep hsol' hRj hs hst ht
    have hw1 : ContDiff ℝ 1 w := hw_cd.of_le (by simp)
    have b1 := hJ1 hRj hs hst ht hu1.continuous hv1.continuous hθ1.continuous
    have b2 := hJ2 hRj hs hst ht hu1.continuous
    have b3 := hJ3 j hs hst ht hw1 (hw_bd hp_gt1)
    have b4 := hJ4 j hs hst ht
    have b5 := hJ5 j hs hst ht
    have hsum_terms :
        C * (termJ1 (R j) s t u v θ + termJ2 (R j) s t u + termJ3 s t u v w +
          termJ4 (R j) s t u θ + termJ5 (R j) s t v θ) ≤
        (C * δ) * MeasureTheory.lpNorm u 6 (volume.restrict (annulusSet (R j) t)) ^ 2 +
        (3 * (C * δ)) * MeasureTheory.lpNorm v 6 (volume.restrict (annulusSet (R j) t)) ^ 2 +
        (3 * (C * δ)) *
          MeasureTheory.lpNorm (fun x ↦ θ x - thetaMean (R j) θ) 6
            (volume.restrict (annulusSet (R j) t)) ^ 2 +
        ∑ i : Fin 10, A_vec j i / (t - s) ^ α_vec i := by
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
        Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
        Fin.sum_univ_succ, Fin.sum_univ_one]
      dsimp [A_vec, α_vec]
      rw [Real.rpow_one]
      set n_u6 := MeasureTheory.lpNorm u 6 (volume.restrict (annulusSet (R j) t)) ^ 2
      set n_v6 := MeasureTheory.lpNorm v 6 (volume.restrict (annulusSet (R j) t)) ^ 2
      set n_θ6 := MeasureTheory.lpNorm (fun x ↦ θ x - thetaMean (R j) θ) 6
        (volume.restrict (annulusSet (R j) t)) ^ 2
      set n_up := MeasureTheory.lpNorm u (ENNReal.ofReal p)
        (volume.restrict (annulusSet (R j) (2 * R j)))
      set n_vq := MeasureTheory.lpNorm v (ENNReal.ofReal q)
        (volume.restrict (annulusSet (R j) (2 * R j)))
      set n_θr := MeasureTheory.lpNorm (fun x ↦ θ x - thetaMean (R j) θ) (ENNReal.ofReal r)
        (volume.restrict (annulusSet (R j) (2 * R j)))
      set d1 := (t - s) ^ (6 / p - 1)
      set d2 := (t - s) ^ 2
      set d3 := (t - s) ^ (6 / q - 1)
      set d4 := (t - s) ^ (6 / r - 1)
      set d5 := t - s
      set d6 := (t - s) ^ e₃
      set d7 := (t - s) ^ e₄
      set d8 := (t - s) ^ e₅
      have hmul := mul_le_mul_of_nonneg_left
        (add_le_add (add_le_add (add_le_add (add_le_add b1 b2) b3) b4) b5) hC_pos.le
      simp only [div_eq_mul_inv, mul_add, ← mul_assoc] at hmul
      simp only [div_eq_mul_inv, mul_add]
      have hd2 : d2 = d5 ^ (2 : ℝ) := by dsimp [d2, d5]; norm_cast
      rw [hd2] at hmul
      exact hmul.trans_eq (by ring)
    have hCδ : C * δ = 1 / 12 := by
      dsimp [δ]
      field_simp
    have habs_energy :
        (1 / 2 : ℝ) *
          MeasureTheory.lpNorm (fderiv ℝ u) 2 (volume.restrict (annulusSet (R j) t)) ^ 2 +
        (C * δ) * MeasureTheory.lpNorm u 6 (volume.restrict (annulusSet (R j) t)) ^ 2 +
        (3 * (C * δ)) * MeasureTheory.lpNorm v 6 (volume.restrict (annulusSet (R j) t)) ^ 2 +
        (3 * (C * δ)) *
          MeasureTheory.lpNorm (fun x ↦ θ x - thetaMean (R j) θ) 6
            (volume.restrict (annulusSet (R j) t)) ^ 2 ≤
        (1 / 2 : ℝ) * energyBall (R j) t u v θ := by
      rw [hCδ, energyBall_def]
      have hRt : R j ≤ t := by linarith
      have hu_b := lpNorm_sq_annulusSet_le_ball hu1.continuous 6 hRt
      have hv_b := lpNorm_sq_annulusSet_le_ball hv1.continuous 6 hRt
      have hθ_b : MeasureTheory.lpNorm (fun x ↦ θ x - thetaMean (R j) θ) 6
            (volume.restrict (annulusSet (R j) t)) ^ 2 ≤
          MeasureTheory.lpNorm (fun x ↦ θ x - thetaMean (R j) θ) 6
            (volume.restrict (Metric.ball 0 t)) ^ 2 :=
        lpNorm_sq_annulusSet_le_ball
          (hθ1.continuous.sub (continuous_const (y := thetaMean (R j) θ))) 6 hRt
      have hfu_b := lpNorm_sq_annulusSet_le_ball (contDiff_one_iff_fderiv.mp hu1).2 2 hRt
      have hfu_le := mul_le_mul_of_nonneg_left hfu_b (by norm_num : (0 : ℝ) ≤ 1 / 2)
      have hu_le := mul_le_mul (by norm_num : (1 / 12 : ℝ) ≤ 1 / 2) hu_b
        (sq_nonneg _) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      have hv_le := mul_le_mul (by norm_num : 3 * (1 / 12 : ℝ) ≤ 1 / 2) hv_b
        (sq_nonneg _) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      have hθ_le := mul_le_mul (by norm_num : 3 * (1 / 12 : ℝ) ≤ 1 / 2) hθ_b
        (sq_nonneg _) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      have hfv_nn : 0 ≤ (1 / 2 : ℝ) *
          MeasureTheory.lpNorm (fderiv ℝ v) 2 (volume.restrict (Metric.ball 0 t)) ^ 2 := by
        positivity
      have hgθ_nn : 0 ≤ (1 / 2 : ℝ) *
          MeasureTheory.lpNorm (gradient θ) 2 (volume.restrict (Metric.ball 0 t)) ^ 2 := by
        positivity
      calc _ = (1 / 2 : ℝ) *
              MeasureTheory.lpNorm (fderiv ℝ u) 2 (volume.restrict (annulusSet (R j) t)) ^ 2 +
            (1 / 12 : ℝ) * MeasureTheory.lpNorm u 6 (volume.restrict (annulusSet (R j) t)) ^ 2 +
            (3 * (1 / 12 : ℝ)) *
              MeasureTheory.lpNorm v 6 (volume.restrict (annulusSet (R j) t)) ^ 2 +
            (3 * (1 / 12 : ℝ)) *
              MeasureTheory.lpNorm (fun x ↦ θ x - thetaMean (R j) θ) 6
                (volume.restrict (annulusSet (R j) t)) ^ 2 + 0 := by ring
        _ ≤ (1 / 2 : ℝ) *
              MeasureTheory.lpNorm (fderiv ℝ u) 2 (volume.restrict (Metric.ball 0 t)) ^ 2 +
            (1 / 2 : ℝ) * MeasureTheory.lpNorm u 6 (volume.restrict (Metric.ball 0 t)) ^ 2 +
            (1 / 2 : ℝ) * MeasureTheory.lpNorm v 6 (volume.restrict (Metric.ball 0 t)) ^ 2 +
            (1 / 2 : ℝ) *
              MeasureTheory.lpNorm (fun x ↦ θ x - thetaMean (R j) θ) 6
                (volume.restrict (Metric.ball 0 t)) ^ 2 +
            ((1 / 2 : ℝ) *
              MeasureTheory.lpNorm (fderiv ℝ v) 2 (volume.restrict (Metric.ball 0 t)) ^ 2 +
            (1 / 2 : ℝ) *
              MeasureTheory.lpNorm (gradient θ) 2 (volume.restrict (Metric.ball 0 t)) ^ 2) :=
          add_le_add
            (add_le_add (add_le_add (add_le_add hfu_le hu_le) hv_le) hθ_le)
            (add_nonneg hfv_nn hgθ_nn)
        _ = (1 / 2 : ℝ) *
              (MeasureTheory.lpNorm u 6 (volume.restrict (Metric.ball 0 t)) ^ 2 +
                MeasureTheory.lpNorm v 6 (volume.restrict (Metric.ball 0 t)) ^ 2 +
                MeasureTheory.lpNorm (fun x ↦ θ x - thetaMean (R j) θ) 6
                  (volume.restrict (Metric.ball 0 t)) ^ 2 +
                MeasureTheory.lpNorm (fderiv ℝ u) 2 (volume.restrict (Metric.ball 0 t)) ^ 2 +
                MeasureTheory.lpNorm (fderiv ℝ v) 2 (volume.restrict (Metric.ball 0 t)) ^ 2 +
                MeasureTheory.lpNorm (gradient θ) 2 (volume.restrict (Metric.ball 0 t)) ^ 2) := by
          ring
    have hstep_raw := hraw.trans (add_le_add_right hsum_terms _)
    simp only [← add_assoc] at hstep_raw ⊢
    exact hstep_raw.trans (add_le_add_left habs_energy _)
  have h1_id : -(6 / p - 1) + 2 * α = 2 * (α - (3 / p - 2 / 3)) - 1 / 3 := by ring
  have h2_id : -(6 / q - 1) + 2 * β = 2 * (β - (3 / q - 1 / 2)) := by ring
  have h3_id : -(6 / r - 1) + 2 * γ = 2 * (γ - (3 / r - 1 / 2)) := by ring
  have hJ2_id : 2 - 9 / p + 3 * α = 3 * (α - (3 / p - 2 / 3)) := by ring
  have h1_exp : -(6 / p - 1) + 2 * α ≤ 0 := by linarith [hα.2, h1_id]
  have h2_exp : -(6 / q - 1) + 2 * β ≤ 0 := by linarith [hβ.2, h2_id]
  have h3_exp : -(6 / r - 1) + 2 * γ ≤ 0 := by linarith [hγ.2, h3_id]
  have hJ2_exp : 2 - 9 / p + 3 * α ≤ 0 := by linarith [hα.2, hJ2_id]
  obtain ⟨CR1, _, hCR1⟩ := exists_rpow_le_const_of_nonpos hR_top h1_exp
  obtain ⟨CR2, _, hCR2⟩ := exists_rpow_le_const_of_nonpos hR_top h2_exp
  obtain ⟨CR3, _, hCR3⟩ := exists_rpow_le_const_of_nonpos hR_top h3_exp
  obtain ⟨CRJ2, _, hCRJ2⟩ := exists_rpow_le_const_of_nonpos hR_top hJ2_exp
  let M_iter : ℝ := iterationConst α_vec (1 / 2 : ℝ) *
    (C * C_u1 * 2 ^ (6 / p - 1) * CR1 * M_X ^ 2 +
      C * C_1 * 2 ^ (2 : ℝ) * CR1 * M_X ^ 2 +
      C * C_v1 * 2 ^ (6 / q - 1) * CR2 * M_Y ^ 2 +
      C * C_1 * 2 ^ (2 : ℝ) * CR2 * M_Y ^ 2 +
      C * C_θ1 * 2 ^ (6 / r - 1) * CR3 * M_Z ^ 2 +
      C * C_1 * 2 ^ (2 : ℝ) * CR3 * M_Z ^ 2 +
      C * C_2 * 2 * CRJ2 * M_X ^ 3 +
      C * M₃ + C * M₄ + C * M₅)
  have hM_iter_bdd : ∀ j : ℕ, energyBall (R j) (R j) u v θ ≤ M_iter := by
    intro j
    have hRj := hR_pos j
    have hiter := le_of_monotoneOn_iteration_three_halves_two_zero hRj hα_vec_nn
      (by norm_num) (by norm_num) (hA_vec_nn j)
      (monotoneOn_energyBall hRj hu1 hv1 hθ1) (hstep_iter j)
    refine hiter.trans (mul_le_mul_of_nonneg_left ?_
      (iterationConst_nonneg hα_vec_nn (by norm_num) (by norm_num)))
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.sum_univ_one]
    dsimp [A_vec, α_vec]
    have t0 : C * C_u1 * MeasureTheory.lpNorm u (ENNReal.ofReal p)
          (volume.restrict (annulusSet (R j) (2 * R j))) ^ 2 *
        2 ^ (6 / p - 1) * R j ^ (-(6 / p - 1)) ≤
        C * C_u1 * 2 ^ (6 / p - 1) * CR1 * M_X ^ 2 := by
      rw [lpNorm_u_sq_eq (α := α) hRj]
      have hrew : C * C_u1 * (R j ^ (α * 2) * annularX α p (R j) u ^ 2) *
          2 ^ (6 / p - 1) * R j ^ (-(6 / p - 1)) =
          (C * C_u1 * 2 ^ (6 / p - 1)) * R j ^ (-(6 / p - 1) + 2 * α) *
            annularX α p (R j) u ^ 2 := by
        calc C * C_u1 * (R j ^ (α * 2) * annularX α p (R j) u ^ 2) *
              2 ^ (6 / p - 1) * R j ^ (-(6 / p - 1))
            = (C * C_u1 * 2 ^ (6 / p - 1)) * (R j ^ (α * 2) * R j ^ (-(6 / p - 1))) *
                annularX α p (R j) u ^ 2 := by ring
          _ = (C * C_u1 * 2 ^ (6 / p - 1)) * R j ^ (-(6 / p - 1) + 2 * α) *
                annularX α p (R j) u ^ 2 := by
              rw [← Real.rpow_add hRj]
              congr 3; ring
      rw [hrew]
      have hX2 : annularX α p (R j) u ^ 2 ≤ M_X ^ 2 :=
        pow_le_pow_left₀ (annularX_nonneg hRj.le u) (hX_bdd j) 2
      gcongr
      exact hCR1 j
    have t1 : C * C_1 * R j ^ (3 - 6 / p) * MeasureTheory.lpNorm u (ENNReal.ofReal p)
          (volume.restrict (annulusSet (R j) (2 * R j))) ^ 2 *
        (2 : ℝ) ^ (2 : ℝ) * R j ^ (-(2 : ℝ)) ≤
        C * C_1 * 2 ^ (2 : ℝ) * CR1 * M_X ^ 2 := by
      rw [lpNorm_u_sq_eq (α := α) hRj]
      have hrew : C * C_1 * R j ^ (3 - 6 / p) * (R j ^ (α * 2) * annularX α p (R j) u ^ 2) *
          (2 : ℝ) ^ (2 : ℝ) * R j ^ (-(2 : ℝ)) =
          (C * C_1 * 2 ^ (2 : ℝ)) * R j ^ (-(6 / p - 1) + 2 * α) *
            annularX α p (R j) u ^ 2 := by
        calc C * C_1 * R j ^ (3 - 6 / p) * (R j ^ (α * 2) * annularX α p (R j) u ^ 2) *
              (2 : ℝ) ^ (2 : ℝ) * R j ^ (-(2 : ℝ))
            = (C * C_1 * 2 ^ (2 : ℝ)) *
                (R j ^ (3 - 6 / p) * R j ^ (α * 2) * R j ^ (-(2 : ℝ))) *
                annularX α p (R j) u ^ 2 := by ring
          _ = (C * C_1 * 2 ^ (2 : ℝ)) * R j ^ (-(6 / p - 1) + 2 * α) *
                annularX α p (R j) u ^ 2 := by
              rw [rpow_three_mul hRj]
              congr 3; ring
      rw [hrew]
      have hX2 : annularX α p (R j) u ^ 2 ≤ M_X ^ 2 :=
        pow_le_pow_left₀ (annularX_nonneg hRj.le u) (hX_bdd j) 2
      gcongr
      exact hCR1 j
    have t2 : C * C_v1 * MeasureTheory.lpNorm v (ENNReal.ofReal q)
          (volume.restrict (annulusSet (R j) (2 * R j))) ^ 2 *
        2 ^ (6 / q - 1) * R j ^ (-(6 / q - 1)) ≤
        C * C_v1 * 2 ^ (6 / q - 1) * CR2 * M_Y ^ 2 := by
      rw [lpNorm_v_sq_eq (β := β) hRj]
      have hrew : C * C_v1 * (R j ^ (β * 2) * annularY β q (R j) v ^ 2) *
          2 ^ (6 / q - 1) * R j ^ (-(6 / q - 1)) =
          (C * C_v1 * 2 ^ (6 / q - 1)) * R j ^ (-(6 / q - 1) + 2 * β) *
            annularY β q (R j) v ^ 2 := by
        calc C * C_v1 * (R j ^ (β * 2) * annularY β q (R j) v ^ 2) *
              2 ^ (6 / q - 1) * R j ^ (-(6 / q - 1))
            = (C * C_v1 * 2 ^ (6 / q - 1)) * (R j ^ (β * 2) * R j ^ (-(6 / q - 1))) *
                annularY β q (R j) v ^ 2 := by ring
          _ = (C * C_v1 * 2 ^ (6 / q - 1)) * R j ^ (-(6 / q - 1) + 2 * β) *
                annularY β q (R j) v ^ 2 := by
              rw [← Real.rpow_add hRj]
              congr 3; ring
      rw [hrew]
      have hY2 : annularY β q (R j) v ^ 2 ≤ M_Y ^ 2 :=
        pow_le_pow_left₀ (annularY_nonneg hRj.le v) (hY_bdd j) 2
      gcongr
      exact hCR2 j
    have t3 : C * C_1 * R j ^ (3 - 6 / q) * MeasureTheory.lpNorm v (ENNReal.ofReal q)
          (volume.restrict (annulusSet (R j) (2 * R j))) ^ 2 *
        (2 : ℝ) ^ (2 : ℝ) * R j ^ (-(2 : ℝ)) ≤
        C * C_1 * 2 ^ (2 : ℝ) * CR2 * M_Y ^ 2 := by
      rw [lpNorm_v_sq_eq (β := β) hRj]
      have hrew : C * C_1 * R j ^ (3 - 6 / q) * (R j ^ (β * 2) * annularY β q (R j) v ^ 2) *
          (2 : ℝ) ^ (2 : ℝ) * R j ^ (-(2 : ℝ)) =
          (C * C_1 * 2 ^ (2 : ℝ)) * R j ^ (-(6 / q - 1) + 2 * β) *
            annularY β q (R j) v ^ 2 := by
        calc C * C_1 * R j ^ (3 - 6 / q) * (R j ^ (β * 2) * annularY β q (R j) v ^ 2) *
              (2 : ℝ) ^ (2 : ℝ) * R j ^ (-(2 : ℝ))
            = (C * C_1 * 2 ^ (2 : ℝ)) *
                (R j ^ (3 - 6 / q) * R j ^ (β * 2) * R j ^ (-(2 : ℝ))) *
                annularY β q (R j) v ^ 2 := by ring
          _ = (C * C_1 * 2 ^ (2 : ℝ)) * R j ^ (-(6 / q - 1) + 2 * β) *
                annularY β q (R j) v ^ 2 := by
              rw [rpow_three_mul hRj]
              congr 3; ring
      rw [hrew]
      have hY2 : annularY β q (R j) v ^ 2 ≤ M_Y ^ 2 :=
        pow_le_pow_left₀ (annularY_nonneg hRj.le v) (hY_bdd j) 2
      gcongr
      exact hCR2 j
    have t4 : C * C_θ1 *
          MeasureTheory.lpNorm (fun x ↦ θ x - thetaMean (R j) θ) (ENNReal.ofReal r)
            (volume.restrict (annulusSet (R j) (2 * R j))) ^ 2 *
        2 ^ (6 / r - 1) * R j ^ (-(6 / r - 1)) ≤
        C * C_θ1 * 2 ^ (6 / r - 1) * CR3 * M_Z ^ 2 := by
      rw [lpNorm_theta_sub_sq_eq (γ := γ) hRj]
      have hrew : C * C_θ1 * (R j ^ (γ * 2) * annularZBar γ r (R j) θ ^ 2) *
          2 ^ (6 / r - 1) * R j ^ (-(6 / r - 1)) =
          (C * C_θ1 * 2 ^ (6 / r - 1)) * R j ^ (-(6 / r - 1) + 2 * γ) *
            annularZBar γ r (R j) θ ^ 2 := by
        calc C * C_θ1 * (R j ^ (γ * 2) * annularZBar γ r (R j) θ ^ 2) *
              2 ^ (6 / r - 1) * R j ^ (-(6 / r - 1))
            = (C * C_θ1 * 2 ^ (6 / r - 1)) * (R j ^ (γ * 2) * R j ^ (-(6 / r - 1))) *
                annularZBar γ r (R j) θ ^ 2 := by ring
          _ = (C * C_θ1 * 2 ^ (6 / r - 1)) * R j ^ (-(6 / r - 1) + 2 * γ) *
                annularZBar γ r (R j) θ ^ 2 := by
              rw [← Real.rpow_add hRj]
              congr 3; ring
      rw [hrew]
      have hZ2 : annularZBar γ r (R j) θ ^ 2 ≤ M_Z ^ 2 :=
        pow_le_pow_left₀ (annularZBar_nonneg hRj.le θ) (hZ_bdd j) 2
      gcongr
      exact hCR3 j
    have t5 : C * C_1 * R j ^ (3 - 6 / r) *
          MeasureTheory.lpNorm (fun x ↦ θ x - thetaMean (R j) θ) (ENNReal.ofReal r)
            (volume.restrict (annulusSet (R j) (2 * R j))) ^ 2 *
        (2 : ℝ) ^ (2 : ℝ) * R j ^ (-(2 : ℝ)) ≤
        C * C_1 * 2 ^ (2 : ℝ) * CR3 * M_Z ^ 2 := by
      rw [lpNorm_theta_sub_sq_eq (γ := γ) hRj]
      have hrew : C * C_1 * R j ^ (3 - 6 / r) * (R j ^ (γ * 2) * annularZBar γ r (R j) θ ^ 2) *
          (2 : ℝ) ^ (2 : ℝ) * R j ^ (-(2 : ℝ)) =
          (C * C_1 * 2 ^ (2 : ℝ)) * R j ^ (-(6 / r - 1) + 2 * γ) *
            annularZBar γ r (R j) θ ^ 2 := by
        calc C * C_1 * R j ^ (3 - 6 / r) * (R j ^ (γ * 2) * annularZBar γ r (R j) θ ^ 2) *
              (2 : ℝ) ^ (2 : ℝ) * R j ^ (-(2 : ℝ))
            = (C * C_1 * 2 ^ (2 : ℝ)) *
                (R j ^ (3 - 6 / r) * R j ^ (γ * 2) * R j ^ (-(2 : ℝ))) *
                annularZBar γ r (R j) θ ^ 2 := by ring
          _ = (C * C_1 * 2 ^ (2 : ℝ)) * R j ^ (-(6 / r - 1) + 2 * γ) *
                annularZBar γ r (R j) θ ^ 2 := by
              rw [rpow_three_mul hRj]
              congr 3; ring
      rw [hrew]
      have hZ2 : annularZBar γ r (R j) θ ^ 2 ≤ M_Z ^ 2 :=
        pow_le_pow_left₀ (annularZBar_nonneg hRj.le θ) (hZ_bdd j) 2
      gcongr
      exact hCR3 j
    have t6 : C * C_2 * R j ^ (3 - 9 / p) * MeasureTheory.lpNorm u (ENNReal.ofReal p)
          (volume.restrict (annulusSet (R j) (2 * R j))) ^ 3 *
        (2 : ℝ) ^ (1 : ℝ) * R j ^ (-(1 : ℝ)) ≤
        C * C_2 * 2 * CRJ2 * M_X ^ 3 := by
      rw [lpNorm_u_eq_rpow_annularX (α := α) hRj, mul_pow, ← Real.rpow_natCast (R j ^ α) 3,
        ← Real.rpow_mul hRj.le, Real.rpow_one]
      have hrew : C * C_2 * R j ^ (3 - 9 / p) *
            (R j ^ (α * (3 : ℕ)) * annularX α p (R j) u ^ 3) * 2 * R j ^ (-(1 : ℝ)) =
          (C * C_2 * 2) * R j ^ (2 - 9 / p + 3 * α) * annularX α p (R j) u ^ 3 := by
        calc C * C_2 * R j ^ (3 - 9 / p) *
              (R j ^ (α * (3 : ℕ)) * annularX α p (R j) u ^ 3) * 2 * R j ^ (-(1 : ℝ))
            = (C * C_2 * 2) * (R j ^ (3 - 9 / p) * R j ^ (α * (3 : ℕ)) * R j ^ (-(1 : ℝ))) *
                annularX α p (R j) u ^ 3 := by ring
          _ = (C * C_2 * 2) * R j ^ (2 - 9 / p + 3 * α) * annularX α p (R j) u ^ 3 := by
              rw [rpow_three_mul hRj]
              congr 3; push_cast; ring
      rw [hrew]
      have hX3 : annularX α p (R j) u ^ 3 ≤ M_X ^ 3 :=
        pow_le_pow_left₀ (annularX_nonneg hRj.le u) (hX_bdd j) 3
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hCRJ2 j) (by positivity)) hX3
        (pow_nonneg (annularX_nonneg hRj.le u) 3) (by positivity)
    have t7 : C * A₃ j * 2 ^ e₃ * R j ^ (-e₃) ≤ C * M₃ := by
      calc C * A₃ j * 2 ^ e₃ * R j ^ (-e₃) = C * (A₃ j * 2 ^ e₃ * R j ^ (-e₃)) := by ring
        _ ≤ C * M₃ := mul_le_mul_of_nonneg_left (hA₃_bdd j) hC_pos.le
    have t8 : C * A₄ j * 2 ^ e₄ * R j ^ (-e₄) ≤ C * M₄ := by
      calc C * A₄ j * 2 ^ e₄ * R j ^ (-e₄) = C * (A₄ j * 2 ^ e₄ * R j ^ (-e₄)) := by ring
        _ ≤ C * M₄ := mul_le_mul_of_nonneg_left (hA₄_bdd j) hC_pos.le
    have t9 : C * A₅ j * 2 ^ e₅ * R j ^ (-e₅) ≤ C * M₅ := by
      calc C * A₅ j * 2 ^ e₅ * R j ^ (-e₅) = C * (A₅ j * 2 ^ e₅ * R j ^ (-e₅)) := by ring
        _ ≤ C * M₅ := mul_le_mul_of_nonneg_left (hA₅_bdd j) hC_pos.le
    linarith
  obtain ⟨_, _, _, _, _, hu_lim, hv_lim, hfu_lim, _, hgθ_lim⟩ :=
    memLp_and_tendsto_annulus_of_energyBall_bdd hu1 hv1 hθ1 hR_pos hR_top hM_iter_bdd
  have hw_seq : ∀ j : ℕ, ∃ w : Euc3 → Euc3,
      ContDiff ℝ 1 w ∧
      MeasureTheory.lpNorm (fderiv ℝ w) (ENNReal.ofReal p)
          (volume.restrict (annulusSet (2 * (2 * R j) / 3) (2 * R j))) ≤
        (C_bog p / (2 * R j - 3 * R j / 2)) *
          MeasureTheory.lpNorm u (ENNReal.ofReal p)
            (volume.restrict (annulusSet (3 * R j / 2) (2 * R j))) ∧
      energyBall (R j) (3 * R j / 2) u v θ ≤
        (1 / 2 : ℝ) *
          MeasureTheory.lpNorm (fderiv ℝ u) 2
            (volume.restrict (annulusSet (R j) (2 * R j))) ^ 2 +
        C * (termJ1 (R j) (3 * R j / 2) (2 * R j) u v θ +
          termJ2 (R j) (3 * R j / 2) (2 * R j) u +
          termJ3 (3 * R j / 2) (2 * R j) u v w +
          termJ4 (R j) (3 * R j / 2) (2 * R j) u θ +
          termJ5 (R j) (3 * R j / 2) (2 * R j) v θ) := by
    intro j
    have hRj := hR_pos j
    obtain ⟨w, hw_cd, hw_bd, hraw⟩ := hstep hsol' hRj le_rfl (by linarith) le_rfl
    exact ⟨w, hw_cd.of_le (by simp), hw_bd hp_gt1, hraw⟩
  choose w hw_cd hw_bd hraw_seq using hw_seq
  have hJ1_lim := stage2_J1_tendsto_zero hu1 hv1 hθ1 hR_pos hR_top hu_lim hv_lim hgθ_lim
  have hJ2_lim := stage2_J2_tendsto_zero hu1.continuous hp hα hR_pos hR_top hX
  have hJ3_lim := stage2_J3_tendsto_zero hu1.continuous hv1.continuous hp hq hCbog_p hR_pos hR_top
    hMY_nn hX hY_bdd hv_lim hq_br hw_cd hw_bd
  have hJ4_lim := stage2_J4_tendsto_zero hu1.continuous hθ1 hp hr hR_pos hR_top
    hMZ_nn hX hZ_bdd hgθ_lim hr_br
  have hJ5_lim := stage2_J5_tendsto_zero hv1.continuous hθ1 hq hr hR_pos hR_top
    hMY_nn hMZ_nn hY_bdd hZ_bdd hv_lim hgθ_lim (regimeA1To9_stage2_qr hA)
  have hrhs_lim : Filter.Tendsto
      (fun j ↦ (1 / 2 : ℝ) *
          MeasureTheory.lpNorm (fderiv ℝ u) 2
            (volume.restrict (annulusSet (R j) (2 * R j))) ^ 2 +
        C * (termJ1 (R j) (3 * R j / 2) (2 * R j) u v θ +
          termJ2 (R j) (3 * R j / 2) (2 * R j) u +
          termJ3 (3 * R j / 2) (2 * R j) u v (w j) +
          termJ4 (R j) (3 * R j / 2) (2 * R j) u θ +
          termJ5 (R j) (3 * R j / 2) (2 * R j) v θ))
      Filter.atTop (nhds 0) := by
    have hgrad_lim := (((hfu_lim.comp hR_top).pow 2).const_mul (1 / 2 : ℝ))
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
