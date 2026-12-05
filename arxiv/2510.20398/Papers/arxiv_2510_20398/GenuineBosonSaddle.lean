module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Delporte, Giacomo La Scala, Naoki
   Sasakura, Reiko Toriumi, "Real eigenvalue/vector distributions of random real antisymmetric
   tensors", arXiv:2510.20398 (v1), https://arxiv.org/abs/2510.20398v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Topology.MetricSpace.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Regularized Bosonic Saddle Branches (`eq:QBbelow`–`eq:QBabove`)

This module formalizes the regularized bosonic Schwinger–Dyson saddle branches
`(bosonQB1Reg, bosonQB2Reg, bosonQB3Reg)` from Section 8.3.4 of Delporte, La Scala, Sasakura,
and Toriumi (`arXiv:2510.20398v1`) under the standard Lean axioms, including existence and
uniqueness of the auxiliary parameter `u(ξ, ε)` via monotonicity and the intermediate value
theorem, the exact stationary equations and slit-plane membership of `Q^B_1 Q^B_3 - (Q^B_2)^2`,
the subcritical (`0 < ξ < 1 / 4`) and supercritical (`ξ > 1 / 4`) asymptotic limits, and
convergence of the bosonic part `tendsto_bosonPart` of the effective action.

## Main declarations

* `Papers.arxiv_2510_20398.bosonQB1Reg`, `Papers.arxiv_2510_20398.bosonQB2Reg`,
  `Papers.arxiv_2510_20398.bosonQB3Reg`: regularized bosonic saddle components.
* `Papers.arxiv_2510_20398.bosonSaddleReg_stationary`: slit-plane membership and exact
  bosonic stationary equations for `ξ > 0, ε > 0`.
* `Papers.arxiv_2510_20398.tendsto_bosonSaddleReg_subcritical`: subcritical `ε → 0⁺`
  limits (`0 < ξ < 1 / 4`).
* `Papers.arxiv_2510_20398.tendsto_bosonSaddleReg_supercritical`: supercritical `ε → 0⁺`
  scaling limits (`1 / 4 < ξ`).
* `Papers.arxiv_2510_20398.tendsto_bosonPart`: `ε → 0⁺` limit of the bosonic contribution
  to the effective action for all `ξ > 0`.

## Source correspondence

* `arXiv:2510.20398v1`, Section 8.3.4–8.3.5 (`eq:QBbelow`–`eq:QBabove`, `main.tex:1751–1801`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_20398

open Filter Topology

private def bosonUStart (ξ : ℝ) : ℝ :=
  if ξ < 1 / 4 then 1 - 4 * ξ + Real.sqrt (1 - 4 * ξ) else 0

private def bosonEpsOfU (ξ u : ℝ) : ℝ :=
  u ^ 2 * ((4 * ξ + u) ^ 2 - (4 * ξ + 2 * u)) / ((4 * ξ + 2 * u) * (4 * ξ + u) ^ 2)

private lemma bosonUStart_nonneg (ξ : ℝ) : 0 ≤ bosonUStart ξ := by
  rw [bosonUStart]
  split_ifs with hξ
  · have h1 : 0 < 1 - 4 * ξ := by linarith
    positivity
  · exact le_refl 0

private lemma bosonUStart_quad {ξ u : ℝ} (hξ : 0 < ξ) (hu : bosonUStart ξ ≤ u) :
    0 ≤ (4 * ξ + u) ^ 2 - (4 * ξ + 2 * u) := by
  set a : ℝ := 4 * ξ
  have ha : 0 < a := by dsimp [a]; linarith
  have hstart : bosonUStart ξ = if a < 1 then 1 - a + Real.sqrt (1 - a) else 0 := by
    rw [bosonUStart]
    congr 1; apply propext; constructor <;> intro h <;> dsimp [a] at * <;> linarith
  by_cases ha1 : a < 1
  · have hu' : 1 - a + Real.sqrt (1 - a) ≤ u := by
      simpa [hstart, ha1] using hu
    set r : ℝ := Real.sqrt (1 - a)
    have hr_sq : r ^ 2 = 1 - a := Real.sq_sqrt (by linarith)
    have hfactor : (a + (1 - a + r)) ^ 2 - (a + 2 * (1 - a + r)) = 0 := by
      nlinarith [hr_sq]
    have hmono : (a + (1 - a + r)) ^ 2 - (a + 2 * (1 - a + r)) ≤
        (a + u) ^ 2 - (a + 2 * u) := by
      have hdiff :
          (a + u) ^ 2 - (a + 2 * u) - ((a + (1 - a + r)) ^ 2 - (a + 2 * (1 - a + r))) =
            (u - (1 - a + r)) * (2 * a + u + (1 - a + r) - 2) := by ring
      have h2 : 0 ≤ 2 * a + u + (1 - a + r) - 2 := by nlinarith [Real.sqrt_nonneg (1 - a)]
      nlinarith [mul_nonneg (sub_nonneg.mpr hu') h2]
    linarith
  · have ha_ge : 1 ≤ a := not_lt.mp ha1
    have hu0 : 0 ≤ u := by
      rw [hstart, ite_eq_right_iff.mpr (fun h ↦ absurd h ha1)] at hu
      exact hu
    have hval : (a + u) ^ 2 - (a + 2 * u) = a * (a - 1) + 2 * (a - 1) * u + u ^ 2 := by ring
    nlinarith [mul_nonneg ha.le (sub_nonneg.mpr ha_ge), mul_nonneg (sub_nonneg.mpr ha_ge) hu0,
      sq_nonneg u]

private lemma bosonUStart_quad_pos {ξ u : ℝ} (hξ : 0 < ξ) (hu : bosonUStart ξ < u) :
    0 < (4 * ξ + u) ^ 2 - (4 * ξ + 2 * u) := by
  set a : ℝ := 4 * ξ
  have ha : 0 < a := by dsimp [a]; linarith
  have hge := bosonUStart_quad hξ (le_of_lt hu)
  by_cases ha1 : a < 1
  · have hlt : ξ < 1 / 4 := by dsimp [a] at ha1; linarith
    have hu' : 1 - a + Real.sqrt (1 - a) < u := by
      rw [bosonUStart, ite_eq_left_iff.mpr fun h ↦ absurd hlt h] at hu
      exact hu
    set r : ℝ := Real.sqrt (1 - a)
    have hr_sq : r ^ 2 = 1 - a := Real.sq_sqrt (by linarith)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr (by linarith)
    have hfactor : (a + (1 - a + r)) ^ 2 - (a + 2 * (1 - a + r)) = 0 := by nlinarith [hr_sq]
    have hdiff :
        (a + u) ^ 2 - (a + 2 * u) - ((a + (1 - a + r)) ^ 2 - (a + 2 * (1 - a + r))) =
          (u - (1 - a + r)) * (2 * a + u + (1 - a + r) - 2) := by ring
    have h2 : 0 < 2 * a + u + (1 - a + r) - 2 := by nlinarith
    nlinarith [mul_pos (sub_pos.mpr hu') h2]
  · have ha_ge : 1 ≤ a := not_lt.mp ha1
    have hu0 : 0 < u := lt_of_le_of_lt (bosonUStart_nonneg ξ) hu
    have hval : (a + u) ^ 2 - (a + 2 * u) = a * (a - 1) + 2 * (a - 1) * u + u ^ 2 := by ring
    nlinarith [mul_nonneg ha.le (sub_nonneg.mpr ha_ge),
      mul_nonneg (sub_nonneg.mpr ha_ge) (le_of_lt hu0), sq_pos_of_pos hu0]

private lemma bosonEpsOfU_eq_mul {ξ u : ℝ} (hξ : 0 < ξ) (hu : 0 ≤ u) :
    bosonEpsOfU ξ u =
      (u ^ 2 / (4 * ξ + 2 * u)) * (1 - (4 * ξ + 2 * u) / (4 * ξ + u) ^ 2) := by
  have h1 : 4 * ξ + 2 * u ≠ 0 := by linarith
  have h2 : 4 * ξ + u ≠ 0 := by linarith
  rw [bosonEpsOfU]
  field_simp [h1, h2]

private lemma bosonEpsOfU_strictMonoOn {ξ : ℝ} (hξ : 0 < ξ) :
    StrictMonoOn (bosonEpsOfU ξ) (Set.Ici (bosonUStart ξ)) := by
  intro u hu v hv huv
  have hu0 : 0 ≤ u := le_trans (bosonUStart_nonneg ξ) hu
  have hv0 : 0 ≤ v := le_trans (bosonUStart_nonneg ξ) hv
  have ha : 0 < 4 * ξ := by linarith
  have hfu_nn : 0 ≤ u ^ 2 / (4 * ξ + 2 * u) := div_nonneg (sq_nonneg u) (by linarith)
  have hfv_pos : 0 < v ^ 2 / (4 * ξ + 2 * v) :=
    div_pos (sq_pos_of_pos (by linarith)) (by linarith)
  have hgu_nn : 0 ≤ 1 - (4 * ξ + 2 * u) / (4 * ξ + u) ^ 2 := by
    have hq := bosonUStart_quad hξ hu
    have hd : 0 < (4 * ξ + u) ^ 2 := sq_pos_of_pos (by linarith)
    rw [sub_nonneg, div_le_one hd]
    linarith
  have hgv_pos : 0 < 1 - (4 * ξ + 2 * v) / (4 * ξ + v) ^ 2 := by
    have hq := bosonUStart_quad_pos hξ (lt_of_le_of_lt hu huv)
    have hd : 0 < (4 * ξ + v) ^ 2 := sq_pos_of_pos (by linarith)
    rw [sub_pos, div_lt_one hd]
    linarith
  have hf_lt : u ^ 2 / (4 * ξ + 2 * u) < v ^ 2 / (4 * ξ + 2 * v) := by
    rw [← sub_pos]
    have hdiff : v ^ 2 / (4 * ξ + 2 * v) - u ^ 2 / (4 * ξ + 2 * u) =
        (v - u) * (4 * ξ * (u + v) + 2 * u * v) / ((4 * ξ + 2 * u) * (4 * ξ + 2 * v)) := by
      field_simp [show 4 * ξ + 2 * u ≠ 0 by linarith, show 4 * ξ + 2 * v ≠ 0 by linarith]
      ring
    rw [hdiff]
    exact div_pos (mul_pos (sub_pos.mpr huv) (by nlinarith))
      (mul_pos (by linarith) (by linarith))
  have hg_lt : 1 - (4 * ξ + 2 * u) / (4 * ξ + u) ^ 2 <
      1 - (4 * ξ + 2 * v) / (4 * ξ + v) ^ 2 := by
    rw [← sub_pos]
    have hdiff : (1 - (4 * ξ + 2 * v) / (4 * ξ + v) ^ 2) -
          (1 - (4 * ξ + 2 * u) / (4 * ξ + u) ^ 2) =
        (v - u) * (4 * ξ * (u + v) + 2 * u * v) / ((4 * ξ + u) ^ 2 * (4 * ξ + v) ^ 2) := by
      field_simp [show 4 * ξ + u ≠ 0 by linarith, show 4 * ξ + v ≠ 0 by linarith]
      ring
    rw [hdiff]
    exact div_pos (mul_pos (sub_pos.mpr huv) (by nlinarith))
      (mul_pos (sq_pos_of_pos (by linarith)) (sq_pos_of_pos (by linarith)))
  rw [bosonEpsOfU_eq_mul hξ hu0, bosonEpsOfU_eq_mul hξ hv0]
  calc (u ^ 2 / (4 * ξ + 2 * u)) * (1 - (4 * ξ + 2 * u) / (4 * ξ + u) ^ 2)
      ≤ (v ^ 2 / (4 * ξ + 2 * v)) * (1 - (4 * ξ + 2 * u) / (4 * ξ + u) ^ 2) :=
        mul_le_mul_of_nonneg_right (le_of_lt hf_lt) hgu_nn
    _ < (v ^ 2 / (4 * ξ + 2 * v)) * (1 - (4 * ξ + 2 * v) / (4 * ξ + v) ^ 2) :=
        mul_lt_mul_of_pos_left hg_lt hfv_pos

private lemma existsUnique_bosonU {ξ eps : ℝ} (hξ : 0 < ξ) (heps : 0 < eps) :
    ∃! u : ℝ, bosonUStart ξ < u ∧ bosonEpsOfU ξ u = eps := by
  let u0 : ℝ := bosonUStart ξ
  let uhi : ℝ := max (4 * ξ) (max 4 (12 * eps))
  have hu0_nn : 0 ≤ u0 := bosonUStart_nonneg ξ
  have hu0_lt2 : u0 < 2 := by
    dsimp [u0, bosonUStart]
    split_ifs with hlt
    · have hrt : Real.sqrt (1 - 4 * ξ) < 1 := (Real.sqrt_lt' zero_lt_one).mpr (by linarith)
      linarith
    · norm_num
  have hu0_lt_hi : u0 < uhi := by
    have h4 : (4 : ℝ) ≤ uhi := le_trans (le_max_left _ _) (le_max_right _ _)
    linarith
  have hval_u0 : bosonEpsOfU ξ u0 = 0 := by
    dsimp [u0, bosonUStart, bosonEpsOfU]
    split_ifs with hlt
    · set r : ℝ := Real.sqrt (1 - 4 * ξ)
      have hr_sq : r ^ 2 = 1 - 4 * ξ := Real.sq_sqrt (by linarith)
      have hnum : (4 * ξ + (1 - 4 * ξ + r)) ^ 2 - (4 * ξ + 2 * (1 - 4 * ξ + r)) = 0 := by
        nlinarith [hr_sq]
      rw [hnum, mul_zero, zero_div]
    · simp
  have hval_uhi : eps ≤ bosonEpsOfU ξ uhi := by
    have ha_le : 4 * ξ ≤ uhi := le_max_left _ _
    have h4_le : 4 ≤ uhi := le_trans (le_max_left _ _) (le_max_right _ _)
    have h12_le : 12 * eps ≤ uhi := le_trans (le_max_right _ _) (le_max_right _ _)
    have huhi_pos : 0 < uhi := by linarith
    have hf : uhi / 3 ≤ uhi ^ 2 / (4 * ξ + 2 * uhi) := by
      rw [div_le_div_iff₀ (by positivity) (by linarith)]
      nlinarith
    have hg : (1 / 4 : ℝ) ≤ 1 - (4 * ξ + 2 * uhi) / (4 * ξ + uhi) ^ 2 := by
      rw [le_sub_comm, div_le_iff₀ (sq_pos_of_pos (by linarith))]
      nlinarith [sq_nonneg uhi]
    rw [bosonEpsOfU_eq_mul hξ (le_of_lt huhi_pos)]
    have hmul := mul_le_mul hf hg (by norm_num) (by linarith)
    linarith
  have hcont : ContinuousOn (bosonEpsOfU ξ) (Set.Icc u0 uhi) := by
    refine ContinuousOn.div ?_ ?_ ?_
    · exact (continuous_pow 2).continuousOn.mul
        (((continuous_const.add continuous_id).pow 2).sub
          (continuous_const.add (continuous_const.mul continuous_id))).continuousOn
    · exact ((continuous_const.add (continuous_const.mul continuous_id)).mul
        ((continuous_const.add continuous_id).pow 2)).continuousOn
    · intro u hu
      have hu_nn : 0 ≤ u := le_trans hu0_nn hu.1
      have h1 : 4 * ξ + 2 * u ≠ 0 := by linarith
      have h2 : 4 * ξ + u ≠ 0 := by linarith
      exact mul_ne_zero h1 (pow_ne_zero 2 h2)
  have hivt := intermediate_value_Icc (le_of_lt hu0_lt_hi) hcont
  obtain ⟨u, hu_mem, hu_eq⟩ := hivt (Set.mem_Icc.mpr ⟨by linarith [hval_u0], hval_uhi⟩)
  have hu_gt : u0 < u := by
    rcases eq_or_lt_of_le hu_mem.1 with rfl | hlt
    · linarith
    · exact hlt
  refine ⟨u, ⟨hu_gt, hu_eq⟩, fun v ⟨hv_gt, hv_eq⟩ ↦ ?_⟩
  exact (bosonEpsOfU_strictMonoOn hξ).injOn (Set.mem_Ici.mpr (le_of_lt hv_gt))
    (Set.mem_Ici.mpr (le_of_lt hu_gt)) (hv_eq.trans hu_eq.symm)

private def bosonU (ξ eps : ℝ) : ℝ :=
  if h : 0 < ξ ∧ 0 < eps then Classical.choose (existsUnique_bosonU h.1 h.2) else 0

private lemma bosonU_spec {ξ eps : ℝ} (hξ : 0 < ξ) (heps : 0 < eps) :
    bosonUStart ξ < bosonU ξ eps ∧ bosonEpsOfU ξ (bosonU ξ eps) = eps := by
  rw [bosonU]
  split_ifs with h'
  · exact (Classical.choose_spec (existsUnique_bosonU h'.1 h'.2)).1
  · exact absurd ⟨hξ, heps⟩ h'

private lemma bosonU_pos {ξ eps : ℝ} (hξ : 0 < ξ) (heps : 0 < eps) : 0 < bosonU ξ eps :=
  lt_of_le_of_lt (bosonUStart_nonneg ξ) (bosonU_spec hξ heps).1

private lemma bosonU_lt_of_lt {ξ eps δ : ℝ} (hξ : 0 < ξ) (heps : 0 < eps)
    (hδ : 0 < δ) (hle : eps ≤ bosonEpsOfU ξ (bosonUStart ξ + δ)) :
    bosonU ξ eps ≤ bosonUStart ξ + δ := by
  by_contra hgt
  push Not at hgt
  have hmono := bosonEpsOfU_strictMonoOn hξ
    (Set.mem_Ici.mpr (by linarith [hδ]))
    (Set.mem_Ici.mpr (le_of_lt (bosonU_spec hξ heps).1)) hgt
  rw [(bosonU_spec hξ heps).2] at hmono
  linarith

private lemma tendsto_bosonU {ξ : ℝ} (hξ : 0 < ξ) :
    Tendsto (bosonU ξ) (𝓝[>] 0) (𝓝 (bosonUStart ξ)) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro δ hδ
  have hbound : 0 < bosonEpsOfU ξ (bosonUStart ξ + (δ / 2)) := by
    have hq := bosonUStart_quad_pos hξ (by linarith : bosonUStart ξ < bosonUStart ξ + δ / 2)
    have hnn : 0 ≤ bosonUStart ξ := bosonUStart_nonneg ξ
    have hpos : 0 < bosonUStart ξ + δ / 2 := by linarith
    dsimp [bosonEpsOfU]
    exact div_pos (mul_pos (sq_pos_of_pos hpos) hq)
      (mul_pos (by linarith) (sq_pos_of_pos (by linarith)))
  refine ⟨bosonEpsOfU ξ (bosonUStart ξ + δ / 2), hbound, fun {eps} heps_pos heps_dist ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos heps_pos] at heps_dist
  have hu_ge := (bosonU_spec hξ heps_pos).1
  have hu_le := bosonU_lt_of_lt hξ heps_pos (half_pos hδ) (le_of_lt heps_dist)
  rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hu_ge)]
  linarith

/-- Regularized bosonic saddle component `Q^B_1(ξ, ε) = ε / u` (`main.tex:1754–1776`). -/
def bosonQB1Reg (ξ eps : ℝ) : ℂ := ((eps / bosonU ξ eps : ℝ) : ℂ)

private lemma bosonQB1Reg_def (ξ eps : ℝ) :
    bosonQB1Reg ξ eps = ((eps / bosonU ξ eps : ℝ) : ℂ) := by rfl

/-- Regularized bosonic saddle component `Q^B_2(ξ, ε) = i / (4 ξ + u)` (`main.tex:1754–1776`). -/
def bosonQB2Reg (ξ eps : ℝ) : ℂ := Complex.I / ((4 * ξ + bosonU ξ eps : ℝ) : ℂ)

private lemma bosonQB2Reg_def (ξ eps : ℝ) :
    bosonQB2Reg ξ eps = Complex.I / ((4 * ξ + bosonU ξ eps : ℝ) : ℂ) := by rfl

/-- Regularized bosonic saddle component `Q^B_3(ξ, ε) = u⁻¹` (`main.tex:1754–1776`). -/
def bosonQB3Reg (ξ eps : ℝ) : ℂ := (((bosonU ξ eps)⁻¹ : ℝ) : ℂ)

private lemma bosonQB3Reg_def (ξ eps : ℝ) :
    bosonQB3Reg ξ eps = (((bosonU ξ eps)⁻¹ : ℝ) : ℂ) := by rfl

private lemma bosonSaddleReg_det_eq {ξ eps : ℝ} (hξ : 0 < ξ) (heps : 0 < eps) :
    bosonQB1Reg ξ eps * bosonQB3Reg ξ eps - bosonQB2Reg ξ eps ^ 2 =
      (((1 / (4 * ξ + 2 * bosonU ξ eps) : ℝ) : ℂ)) := by
  set u := bosonU ξ eps
  have hu : 0 < u := bosonU_pos hξ heps
  have heq : eps = bosonEpsOfU ξ u := (bosonU_spec hξ heps).2.symm
  have h1 : 4 * ξ + 2 * u ≠ 0 := by linarith
  have h2 : 4 * ξ + u ≠ 0 := by linarith
  have hreal : (eps / u) * u⁻¹ + (4 * ξ + u)⁻¹ ^ 2 = 1 / (4 * ξ + 2 * u) := by
    rw [heq, bosonEpsOfU]
    field_simp [ne_of_gt hu, h1, h2]
    ring
  rw [bosonQB1Reg_def, bosonQB2Reg_def, bosonQB3Reg_def]
  have h2sq :
      (Complex.I / ((4 * ξ + u : ℝ) : ℂ)) ^ 2 = -((((4 * ξ + u)⁻¹ ^ 2 : ℝ) : ℂ)) := by
    rw [div_pow, Complex.I_sq]
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr h2]
  rw [h2sq, sub_neg_eq_add]
  have hrealC := congrArg Complex.ofReal hreal
  dsimp [u] at hrealC ⊢
  push_cast at hrealC ⊢
  exact hrealC

/-- Exact bosonic stationary equations (`main.tex:1754–1756`) and slit-plane membership of
`Q^B_1 Q^B_3 - (Q^B_2)^2` for all `ξ > 0, ε > 0`. -/
theorem bosonSaddleReg_stationary {ξ eps : ℝ} (hξ : 0 < ξ) (heps : 0 < eps) :
    let QB1 := bosonQB1Reg ξ eps
    let QB2 := bosonQB2Reg ξ eps
    let QB3 := bosonQB3Reg ξ eps
    let w := QB1 * QB3 - QB2 ^ 2
    w ∈ Complex.slitPlane ∧
      (-2 * (ξ : ℂ) * QB3 - 1 + (1 / 2 : ℂ) * QB3 / w = 0) ∧
      (-4 * (ξ : ℂ) * QB2 + 2 * Complex.I - QB2 / w = 0) ∧
      (-2 * (ξ : ℂ) * QB1 - (eps : ℂ) + (1 / 2 : ℂ) * QB1 / w = 0) := by
  intro QB1 QB2 QB3 w
  have hu : 0 < bosonU ξ eps := bosonU_pos hξ heps
  have hw_eq : w = (((1 / (4 * ξ + 2 * bosonU ξ eps) : ℝ) : ℂ)) :=
    bosonSaddleReg_det_eq hξ heps
  have hslit : w ∈ Complex.slitPlane := by
    rw [hw_eq, Complex.mem_slitPlane_iff]
    left
    rw [Complex.ofReal_re]
    positivity
  have h1 : (4 : ℂ) * (ξ : ℂ) + 2 * (bosonU ξ eps : ℂ) ≠ 0 :=
    by exact_mod_cast (by linarith : 4 * ξ + 2 * bosonU ξ eps ≠ 0)
  have h2 : (4 : ℂ) * (ξ : ℂ) + (bosonU ξ eps : ℂ) ≠ 0 :=
    by exact_mod_cast (by linarith : 4 * ξ + bosonU ξ eps ≠ 0)
  have huC : (bosonU ξ eps : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hu)
  refine ⟨hslit, ?_, ?_, ?_⟩
  · change -2 * (ξ : ℂ) * bosonQB3Reg ξ eps - 1 +
        (1 / 2 : ℂ) * bosonQB3Reg ξ eps / (QB1 * QB3 - QB2 ^ 2) = 0
    rw [show QB1 * QB3 - QB2 ^ 2 = w from rfl, hw_eq, bosonQB3Reg_def]
    push_cast
    field_simp [huC, h1]
    ring
  · change -4 * (ξ : ℂ) * bosonQB2Reg ξ eps + 2 * Complex.I -
        bosonQB2Reg ξ eps / (QB1 * QB3 - QB2 ^ 2) = 0
    rw [show QB1 * QB3 - QB2 ^ 2 = w from rfl, hw_eq, bosonQB2Reg_def]
    push_cast
    field_simp [h2, h1]
    ring
  · change -2 * (ξ : ℂ) * bosonQB1Reg ξ eps - (eps : ℂ) +
        (1 / 2 : ℂ) * bosonQB1Reg ξ eps / (QB1 * QB3 - QB2 ^ 2) = 0
    rw [show QB1 * QB3 - QB2 ^ 2 = w from rfl, hw_eq, bosonQB1Reg_def]
    push_cast
    field_simp [huC, h1]
    ring

/-- Subcritical bosonic saddle limit (`0 < ξ < 1 / 4`, `eq:QBbelow`, `main.tex:1761–1764`). -/
theorem tendsto_bosonSaddleReg_subcritical {ξ : ℝ} (hξ0 : 0 < ξ) (hξ : ξ < 1 / 4) :
    Tendsto (fun eps : ℝ ↦ bosonQB1Reg ξ eps) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun eps : ℝ ↦ bosonQB2Reg ξ eps) (𝓝[>] 0)
        (𝓝 (Complex.I * (((1 - Real.sqrt (1 - 4 * ξ)) / (4 * ξ) : ℝ) : ℂ))) ∧
      Tendsto (fun eps : ℝ ↦ bosonQB3Reg ξ eps) (𝓝[>] 0)
        (𝓝 (((1 / (1 - 4 * ξ + Real.sqrt (1 - 4 * ξ)) : ℝ) : ℂ))) := by
  have hu_lim := tendsto_bosonU hξ0
  have hu0_val : bosonUStart ξ = 1 - 4 * ξ + Real.sqrt (1 - 4 * ξ) :=
    ite_eq_left_iff.mpr fun h ↦ absurd hξ h
  have hu0_pos : 0 < bosonUStart ξ := by
    rw [hu0_val]
    have h1 : 0 < 1 - 4 * ξ := by linarith
    positivity
  have h1 : Tendsto (fun eps : ℝ ↦ bosonQB1Reg ξ eps) (𝓝[>] 0) (𝓝 0) := by
    have heps : Tendsto (fun eps : ℝ ↦ eps) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have hdiv := heps.div hu_lim (ne_of_gt hu0_pos)
    rw [zero_div] at hdiv
    refine (Complex.continuous_ofReal.continuousAt.tendsto.comp hdiv).congr fun _ ↦ ?_
    simp only [Function.comp_apply, Pi.div_apply, bosonQB1Reg_def]
  have h2 : Tendsto (fun eps : ℝ ↦ bosonQB2Reg ξ eps) (𝓝[>] 0)
      (𝓝 (Complex.I * (((1 - Real.sqrt (1 - 4 * ξ)) / (4 * ξ) : ℝ) : ℂ))) := by
    have hden_lim : Tendsto (fun eps : ℝ ↦ ((4 * ξ + bosonU ξ eps : ℝ) : ℂ)) (𝓝[>] 0)
        (𝓝 ((1 + Real.sqrt (1 - 4 * ξ) : ℝ) : ℂ)) := by
      have hr : 4 * ξ + bosonUStart ξ = 1 + Real.sqrt (1 - 4 * ξ) := by rw [hu0_val]; ring
      rw [← hr]
      exact Complex.continuous_ofReal.continuousAt.tendsto.comp (tendsto_const_nhds.add hu_lim)
    have hden_ne : ((1 + Real.sqrt (1 - 4 * ξ) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (by positivity)
    have hq := (tendsto_const_nhds (x := Complex.I)).div hden_lim hden_ne
    have heq_target : Complex.I / ((1 + Real.sqrt (1 - 4 * ξ) : ℝ) : ℂ) =
        Complex.I * (((1 - Real.sqrt (1 - 4 * ξ)) / (4 * ξ) : ℝ) : ℂ) := by
      have hsq : Real.sqrt (1 - 4 * ξ) ^ 2 = 1 - 4 * ξ := Real.sq_sqrt (by linarith)
      have hreal : 1 / (1 + Real.sqrt (1 - 4 * ξ)) = (1 - Real.sqrt (1 - 4 * ξ)) / (4 * ξ) := by
        field_simp [ne_of_gt hξ0, show 1 + Real.sqrt (1 - 4 * ξ) ≠ 0 by positivity]
        nlinarith [hsq]
      rw [← hreal]
      push_cast
      ring
    rw [heq_target] at hq
    exact hq.congr fun _ ↦ (bosonQB2Reg_def _ _).symm
  have h3 : Tendsto (fun eps : ℝ ↦ bosonQB3Reg ξ eps) (𝓝[>] 0)
      (𝓝 (((1 / (1 - 4 * ξ + Real.sqrt (1 - 4 * ξ)) : ℝ) : ℂ))) := by
    have hinv := hu_lim.inv₀ (ne_of_gt hu0_pos)
    rw [hu0_val, ← one_div] at hinv
    exact (Complex.continuous_ofReal.continuousAt.tendsto.comp hinv).congr
      fun _ ↦ (bosonQB3Reg_def _ _).symm
  exact ⟨h1, h2, h3⟩

/-- Supercritical bosonic saddle scaling (`1 / 4 < ξ`, `eq:QBabove`, `main.tex:1772–1774`). -/
theorem tendsto_bosonSaddleReg_supercritical {ξ : ℝ} (hξ : 1 / 4 < ξ) :
    Tendsto (fun eps : ℝ ↦ bosonQB1Reg ξ eps / (Real.sqrt eps : ℂ)) (𝓝[>] 0)
        (𝓝 (((Real.sqrt (4 * ξ - 1) / (4 * ξ) : ℝ) : ℂ))) ∧
      Tendsto (fun eps : ℝ ↦ bosonQB2Reg ξ eps) (𝓝[>] 0)
        (𝓝 (Complex.I / (4 * (ξ : ℂ)))) ∧
      Tendsto (fun eps : ℝ ↦ bosonQB3Reg ξ eps * (Real.sqrt eps : ℂ)) (𝓝[>] 0)
        (𝓝 (((Real.sqrt (4 * ξ - 1) / (4 * ξ) : ℝ) : ℂ))) := by
  have hξ0 : 0 < ξ := by linarith
  have hu_lim := tendsto_bosonU hξ0
  have hu0_val : bosonUStart ξ = 0 :=
    ite_eq_right_iff.mpr fun h ↦ absurd (hξ.trans h) (lt_irrefl _)
  rw [hu0_val] at hu_lim
  have hratio_sq : Tendsto
      (fun u : ℝ ↦ ((4 * ξ + u) ^ 2 - (4 * ξ + 2 * u)) / ((4 * ξ + 2 * u) * (4 * ξ + u) ^ 2))
      (𝓝[>] 0) (𝓝 ((4 * ξ - 1) / (16 * ξ ^ 2))) := by
    have hc : ContinuousAt
        (fun u : ℝ ↦ ((4 * ξ + u) ^ 2 - (4 * ξ + 2 * u)) / ((4 * ξ + 2 * u) * (4 * ξ + u) ^ 2))
        0 := by
      refine ContinuousAt.div ?_ ?_ ?_
      · exact (((continuousAt_const.add continuousAt_id).pow 2).sub
          (continuousAt_const.add (continuousAt_const.mul continuousAt_id)))
      · exact ((continuousAt_const.add (continuousAt_const.mul continuousAt_id)).mul
          ((continuousAt_const.add continuousAt_id).pow 2))
      · have : 4 * ξ ≠ 0 := by linarith
        simp [this]
    have hval : ((4 * ξ + (0 : ℝ)) ^ 2 - (4 * ξ + 2 * 0)) /
          ((4 * ξ + 2 * 0) * (4 * ξ + 0) ^ 2) = (4 * ξ - 1) / (16 * ξ ^ 2) := by
      have : ξ ≠ 0 := ne_of_gt hξ0
      field_simp
      ring
    rw [← hval]
    exact hc.tendsto.mono_left nhdsWithin_le_nhds
  have hu_within : Tendsto (bosonU ξ) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hu_lim ?_
    filter_upwards [self_mem_nhdsWithin] with eps heps
    exact bosonU_pos hξ0 heps
  have heps_div_u2 : Tendsto (fun eps : ℝ ↦ eps / bosonU ξ eps ^ 2) (𝓝[>] 0)
      (𝓝 ((4 * ξ - 1) / (16 * ξ ^ 2))) := by
    refine (hratio_sq.comp hu_within).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with eps heps
    have hu_pos := bosonU_pos hξ0 heps
    have heq := (bosonU_spec hξ0 heps).2.symm
    dsimp [Function.comp_def]
    conv_rhs => lhs; rw [heq, bosonEpsOfU]
    field_simp [ne_of_gt hu_pos]
  have hsqrt_ratio : Tendsto (fun eps : ℝ ↦ Real.sqrt eps / bosonU ξ eps) (𝓝[>] 0)
      (𝓝 (Real.sqrt (4 * ξ - 1) / (4 * ξ))) := by
    have h1 : Tendsto (fun eps : ℝ ↦ Real.sqrt (eps / bosonU ξ eps ^ 2)) (𝓝[>] 0)
        (𝓝 (Real.sqrt ((4 * ξ - 1) / (16 * ξ ^ 2)))) :=
      Real.continuous_sqrt.continuousAt.tendsto.comp heps_div_u2
    have hval : Real.sqrt ((4 * ξ - 1) / (16 * ξ ^ 2)) = Real.sqrt (4 * ξ - 1) / (4 * ξ) := by
      rw [Real.sqrt_div (by linarith), show 16 * ξ ^ 2 = (4 * ξ) ^ 2 by ring,
        Real.sqrt_sq (by linarith)]
    rw [hval] at h1
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with eps heps
    have hu_pos := bosonU_pos hξ0 heps
    rw [Real.sqrt_div (le_of_lt heps), Real.sqrt_sq (le_of_lt hu_pos)]
  have hsqrtC : Tendsto (fun eps : ℝ ↦ ((Real.sqrt eps / bosonU ξ eps : ℝ) : ℂ)) (𝓝[>] 0)
      (𝓝 (((Real.sqrt (4 * ξ - 1) / (4 * ξ) : ℝ) : ℂ))) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp hsqrt_ratio
  have h1 : Tendsto (fun eps : ℝ ↦ bosonQB1Reg ξ eps / (Real.sqrt eps : ℂ)) (𝓝[>] 0)
      (𝓝 (((Real.sqrt (4 * ξ - 1) / (4 * ξ) : ℝ) : ℂ))) := by
    refine hsqrtC.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with eps heps
    have hrt0 : Real.sqrt eps ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr heps)
    have hu0 : bosonU ξ eps ≠ 0 := ne_of_gt (bosonU_pos hξ0 heps)
    rw [bosonQB1Reg_def]
    have hreal : (eps / bosonU ξ eps) / Real.sqrt eps = Real.sqrt eps / bosonU ξ eps := by
      have hsq : Real.sqrt eps * Real.sqrt eps = eps := Real.mul_self_sqrt (le_of_lt heps)
      field_simp [hrt0, hu0]
      nlinarith [hsq]
    rw [← Complex.ofReal_div]
    exact congrArg Complex.ofReal hreal.symm
  have h2 : Tendsto (fun eps : ℝ ↦ bosonQB2Reg ξ eps) (𝓝[>] 0)
      (𝓝 (Complex.I / (4 * (ξ : ℂ)))) := by
    have hden : Tendsto (fun eps : ℝ ↦ ((4 * ξ + bosonU ξ eps : ℝ) : ℂ)) (𝓝[>] 0)
        (𝓝 (4 * (ξ : ℂ))) := by
      have : (4 * (ξ : ℂ)) = ((4 * ξ + 0 : ℝ) : ℂ) := by push_cast; ring
      rw [this]
      exact Complex.continuous_ofReal.continuousAt.tendsto.comp (tendsto_const_nhds.add hu_lim)
    exact ((tendsto_const_nhds (x := Complex.I)).div hden (by
      exact mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr (ne_of_gt hξ0)))).congr fun _ ↦
      (bosonQB2Reg_def _ _).symm
  have h3 : Tendsto (fun eps : ℝ ↦ bosonQB3Reg ξ eps * (Real.sqrt eps : ℂ)) (𝓝[>] 0)
      (𝓝 (((Real.sqrt (4 * ξ - 1) / (4 * ξ) : ℝ) : ℂ))) := by
    refine hsqrtC.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with eps heps
    rw [bosonQB3Reg_def]
    push_cast
    ring
  exact ⟨h1, h2, h3⟩

private lemma bosonPart_closed_eq {ξ eps : ℝ} (hξ : 0 < ξ) (heps : 0 < eps) :
    let u := bosonU ξ eps;
    let QB1 := bosonQB1Reg ξ eps;
    let QB2 := bosonQB2Reg ξ eps;
    let QB3 := bosonQB3Reg ξ eps;
    -2 * (ξ : ℂ) * (QB1 * QB3 + QB2 ^ 2) - QB1 + 2 * Complex.I * QB2 - (eps : ℂ) * QB3 +
        (1 / 2 : ℂ) * Complex.log (QB1 * QB3 - QB2 ^ 2) =
      (((-4 * ξ / (2 * (4 * ξ + 2 * u)) - 2 / (4 * ξ + u) + 4 * ξ / (4 * ξ + u) ^ 2 -
          2 * eps / u - (1 / 2) * Real.log (4 * ξ + 2 * u) : ℝ) : ℂ)) := by
  intro u QB1 QB2 QB3
  have hu : 0 < u := bosonU_pos hξ heps
  have heq : eps = bosonEpsOfU ξ u := (bosonU_spec hξ heps).2.symm
  have h1 : 4 * ξ + 2 * u ≠ 0 := by linarith
  have h2 : 4 * ξ + u ≠ 0 := by linarith
  have hw := bosonSaddleReg_det_eq hξ heps
  change QB1 * QB3 - QB2 ^ 2 = ((1 / (4 * ξ + 2 * u) : ℝ) : ℂ) at hw
  have hlog : Complex.log (QB1 * QB3 - QB2 ^ 2) = (-(Real.log (4 * ξ + 2 * u) : ℝ) : ℂ) := by
    rw [hw, ← Complex.ofReal_log (by positivity), one_div, Real.log_inv]
    push_cast; rfl
  have hpoly : (-2 * ξ * ((eps / u) * u⁻¹ - (4 * ξ + u)⁻¹ ^ 2) - (eps / u) - 2 / (4 * ξ + u) -
        eps * u⁻¹) =
      (-4 * ξ / (2 * (4 * ξ + 2 * u)) - 2 / (4 * ξ + u) + 4 * ξ / (4 * ξ + u) ^ 2 -
        2 * eps / u) := by
    have heps_rw : (eps / u) * u⁻¹ = 1 / (4 * ξ + 2 * u) - 1 / (4 * ξ + u) ^ 2 := by
      rw [heq, bosonEpsOfU]
      field_simp [ne_of_gt hu, h1, h2]
    calc -2 * ξ * ((eps / u) * u⁻¹ - (4 * ξ + u)⁻¹ ^ 2) - (eps / u) - 2 / (4 * ξ + u) -
          eps * u⁻¹
        = -2 * ξ * (1 / (4 * ξ + 2 * u) - 2 / (4 * ξ + u) ^ 2) - 2 / (4 * ξ + u) -
            2 * eps / u := by
          rw [heps_rw]
          field_simp [h1, h2, ne_of_gt hu]
          ring
      _ = _ := by field_simp [h1, h2, ne_of_gt hu]; ring
  rw [hlog]
  dsimp [QB1, QB2, QB3]
  rw [bosonQB1Reg_def, bosonQB2Reg_def, bosonQB3Reg_def]
  have h2I : 2 * Complex.I * (Complex.I / ((4 * ξ + u : ℝ) : ℂ)) =
      ((-2 / (4 * ξ + u) : ℝ) : ℂ) := by
    rw [mul_div_assoc', mul_assoc, ← pow_two, Complex.I_sq]
    push_cast
    ring
  have h2sq : (Complex.I / ((4 * ξ + u : ℝ) : ℂ)) ^ 2 = (-(((4 * ξ + u)⁻¹ ^ 2 : ℝ) : ℂ)) := by
    rw [div_pow, Complex.I_sq]
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr h2]
  rw [h2I, h2sq]
  have hpolyC := congrArg Complex.ofReal hpoly
  dsimp [u] at hpolyC ⊢
  push_cast at hpolyC ⊢
  linear_combination hpolyC

/-- Limit as `ε → 0⁺` of the bosonic contribution to `genuineEffAction` along the regularized
bosonic saddle `(bosonQB1Reg, bosonQB2Reg, bosonQB3Reg)` for all `ξ > 0`. -/
theorem tendsto_bosonPart {ξ : ℝ} (hξ : 0 < ξ) :
    Tendsto
      (fun eps : ℝ ↦
        -2 * (ξ : ℂ) * (bosonQB1Reg ξ eps * bosonQB3Reg ξ eps + bosonQB2Reg ξ eps ^ 2) -
          bosonQB1Reg ξ eps + 2 * Complex.I * bosonQB2Reg ξ eps - (eps : ℂ) * bosonQB3Reg ξ eps +
          (1 / 2 : ℂ) * Complex.log (bosonQB1Reg ξ eps * bosonQB3Reg ξ eps -
            bosonQB2Reg ξ eps ^ 2))
      (𝓝[>] 0)
      (𝓝 (if ξ ≤ 1 / 4 then
            (((-1 / 2 - 1 / (1 + Real.sqrt (1 - 4 * ξ)) -
                Real.log (1 + Real.sqrt (1 - 4 * ξ)) : ℝ) : ℂ))
          else
            (((-1 / 2 - 1 / (4 * ξ) - (1 / 2) * Real.log (4 * ξ) : ℝ) : ℂ)))) := by
  have hu_lim := tendsto_bosonU hξ
  have hdiv_lim : Tendsto (fun eps : ℝ ↦ eps / bosonU ξ eps) (𝓝[>] 0) (𝓝 0) := by
    by_cases hlt : ξ < 1 / 4
    · have hu0 : 0 < bosonUStart ξ := by
        rw [bosonUStart, ite_eq_left_iff.mpr (fun h ↦ absurd hlt h)]
        have : 0 < 1 - 4 * ξ := by linarith
        positivity
      have hdiv := (tendsto_id.mono_left nhdsWithin_le_nhds).div hu_lim (ne_of_gt hu0)
      rw [zero_div] at hdiv
      exact hdiv.congr fun _ ↦ Pi.div_apply _ _ _
    · have hu_within : Tendsto (bosonU ξ) (𝓝[>] 0) (𝓝[>] 0) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
        · rw [bosonUStart, ite_eq_right_iff.mpr fun h ↦ absurd h hlt] at hu_lim
          exact hu_lim
        · filter_upwards [self_mem_nhdsWithin] with eps heps
          exact bosonU_pos hξ heps
      have hratio : Tendsto
          (fun u : ℝ ↦ u * ((4 * ξ + u) ^ 2 - (4 * ξ + 2 * u)) /
            ((4 * ξ + 2 * u) * (4 * ξ + u) ^ 2)) (𝓝[>] 0) (𝓝 0) := by
        have hc : ContinuousAt
            (fun u : ℝ ↦ u * ((4 * ξ + u) ^ 2 - (4 * ξ + 2 * u)) /
              ((4 * ξ + 2 * u) * (4 * ξ + u) ^ 2)) 0 := by
          refine ContinuousAt.div ?_ ?_ ?_
          · exact continuousAt_id.mul (((continuousAt_const.add continuousAt_id).pow 2).sub
              (continuousAt_const.add (continuousAt_const.mul continuousAt_id)))
          · exact ((continuousAt_const.add (continuousAt_const.mul continuousAt_id)).mul
              ((continuousAt_const.add continuousAt_id).pow 2))
          · simp [ne_of_gt hξ]
        simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
      refine (hratio.comp hu_within).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with eps heps
      have hu_pos := bosonU_pos hξ heps
      have heq := (bosonU_spec hξ heps).2.symm
      dsimp [Function.comp_def]
      conv_rhs => lhs; rw [heq, bosonEpsOfU]
      field_simp [ne_of_gt hu_pos]
  let g : ℝ → ℝ := fun u ↦
    -4 * ξ / (2 * (4 * ξ + 2 * u)) - 2 / (4 * ξ + u) + 4 * ξ / (4 * ξ + u) ^ 2 -
      (1 / 2) * Real.log (4 * ξ + 2 * u)
  have hg_cont : ContinuousAt g (bosonUStart ξ) := by
    have hnn := bosonUStart_nonneg ξ
    have h1 : 2 * (4 * ξ + 2 * bosonUStart ξ) ≠ 0 := by linarith
    have h2 : 4 * ξ + bosonUStart ξ ≠ 0 := by linarith
    have h3 : (4 * ξ + bosonUStart ξ) ^ 2 ≠ 0 := pow_ne_zero 2 h2
    have h4 : 4 * ξ + 2 * bosonUStart ξ ≠ 0 := by linarith
    have hlin : ContinuousAt (fun u : ℝ ↦ 4 * ξ + 2 * u) (bosonUStart ξ) :=
      continuousAt_const.add (continuousAt_const.mul continuousAt_id)
    have hlog_c : ContinuousAt (fun u : ℝ ↦ Real.log (4 * ξ + 2 * u)) (bosonUStart ξ) :=
      ContinuousAt.log hlin h4
    exact (((ContinuousAt.div continuousAt_const (continuousAt_const.mul hlin) h1).sub
      (continuousAt_const.div (continuousAt_const.add continuousAt_id) h2)).add
      (continuousAt_const.div ((continuousAt_const.add continuousAt_id).pow 2) h3)).sub
      (continuousAt_const.mul hlog_c)
  have hmain : Tendsto (fun eps : ℝ ↦ ((g (bosonU ξ eps) - 2 * (eps / bosonU ξ eps) : ℝ) : ℂ))
      (𝓝[>] 0) (𝓝 ((g (bosonUStart ξ) : ℝ) : ℂ)) := by
    refine Complex.continuous_ofReal.continuousAt.tendsto.comp ?_
    simpa using (hg_cont.tendsto.comp hu_lim).sub (tendsto_const_nhds.mul hdiv_lim)
  have hval : g (bosonUStart ξ) =
      if ξ ≤ 1 / 4 then
        -1 / 2 - 1 / (1 + Real.sqrt (1 - 4 * ξ)) - Real.log (1 + Real.sqrt (1 - 4 * ξ))
      else
        -1 / 2 - 1 / (4 * ξ) - (1 / 2) * Real.log (4 * ξ) := by
    by_cases hle : ξ ≤ 1 / 4
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hle h]
      rcases eq_or_lt_of_le hle with rfl | hlt
      · have hstart : bosonUStart (1 / 4) = 0 :=
          ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl _)
        dsimp [g]
        rw [hstart]
        norm_num
      · have hstart : bosonUStart ξ = 1 - 4 * ξ + Real.sqrt (1 - 4 * ξ) :=
          ite_eq_left_iff.mpr fun h ↦ absurd hlt h
        set r : ℝ := Real.sqrt (1 - 4 * ξ)
        have hr_sq : r ^ 2 = 1 - 4 * ξ := Real.sq_sqrt (by linarith)
        have h1r : 1 + r ≠ 0 := by positivity
        have ha2u : 4 * ξ + 2 * (1 - 4 * ξ + r) = (1 + r) ^ 2 := by nlinarith [hr_sq]
        have hau : 4 * ξ + (1 - 4 * ξ + r) = 1 + r := by ring
        dsimp [g]
        rw [hstart, ha2u, hau, Real.log_pow]
        push_cast
        have h4x : 4 * ξ = 1 - r ^ 2 := by linarith [hr_sq]
        have hneg4x : -4 * ξ = -(1 - r ^ 2) := by linarith [hr_sq]
        rw [hneg4x, h4x]
        field_simp [h1r]
        ring
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hle]
      have hstart : bosonUStart ξ = 0 :=
        ite_eq_right_iff.mpr fun h ↦ absurd (le_of_lt h) hle
      dsimp [g]
      rw [hstart]
      field_simp [ne_of_gt hξ]
      ring
  have hlim_eq : ((g (bosonUStart ξ) : ℝ) : ℂ) =
      if ξ ≤ 1 / 4 then
        (((-1 / 2 - 1 / (1 + Real.sqrt (1 - 4 * ξ)) -
            Real.log (1 + Real.sqrt (1 - 4 * ξ)) : ℝ) : ℂ))
      else
        (((-1 / 2 - 1 / (4 * ξ) - (1 / 2) * Real.log (4 * ξ) : ℝ) : ℂ)) := by
    rw [hval]
    split_ifs <;> rfl
  rw [hlim_eq] at hmain
  refine hmain.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with eps heps
  rw [bosonPart_closed_eq hξ heps]
  dsimp [g]
  congr 1
  ring

end Papers.arxiv_2510_20398
