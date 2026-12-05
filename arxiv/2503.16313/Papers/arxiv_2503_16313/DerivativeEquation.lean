module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R.S. Khasyanov, "Area functional and
   majorant series estimates in the class of bounded functions in the disk", arXiv:2503.16313,
   https://arxiv.org/abs/2503.16313, DOI: https://doi.org/10.1016/j.jmaa.2024.129049. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Section 4B Real-Analysis Bounds and Derivative Root Equation (`arXiv:2503.16313`)

Formalizes the real-analysis, algebraic, and root-finding lemmas for the derivative Bohr radius
estimates in R. S. Khasyanov, *Area functional and majorant series estimates in the class of
bounded functions in the disk* (`arXiv:2503.16313v1`), under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2503_16313

open Filter Set Topology

/-! ### 1. Closed-Form Derivative Bohr Bounds -/

section ClosedFormBounds

/-- Classical lower bound `1 - √((1 + a) / (2 + a))` for the derivative Bohr radius. -/
noncomputable def derivBohrLowerBound (a : ℝ) : ℝ := 1 - Real.sqrt ((1 + a) / (2 + a))
theorem derivBohrLowerBound_def :
    derivBohrLowerBound = fun a : ℝ ↦ 1 - Real.sqrt ((1 + a) / (2 + a)) := by
  funext a; rw [derivBohrLowerBound]
@[simp, grind =]
theorem derivBohrLowerBound_apply (a : ℝ) :
    derivBohrLowerBound a = 1 - Real.sqrt ((1 + a) / (2 + a)) := by rw [derivBohrLowerBound]

theorem derivBohrLowerBound_nonneg {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) :
    0 ≤ derivBohrLowerBound a := by
  have hlt : (1 + a) / (2 + a) < 1 := (div_lt_one (by linarith [ha.1])).mpr (by linarith)
  linarith [derivBohrLowerBound_apply a, (Real.sqrt_lt' one_pos).mpr (by simpa using hlt)]
theorem derivBohrLowerBound_lt_one {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) :
    derivBohrLowerBound a < 1 := by
  linarith [derivBohrLowerBound_apply a,
    Real.sqrt_pos.mpr (div_pos (by linarith [ha.1]) (by linarith [ha.1]) : 0 < (1 + a) / (2 + a))]
theorem derivBohrLowerBound_one : derivBohrLowerBound 1 = 1 - Real.sqrt (2 / 3) := by
  rw [derivBohrLowerBound_apply]; norm_num

theorem strictAntiOn_derivBohrLowerBound : StrictAntiOn derivBohrLowerBound (Icc (0 : ℝ) 1) := by
  intro a ha b hb hab
  have hdiv : (1 + a) / (2 + a) < (1 + b) / (2 + b) := by
    rw [div_lt_div_iff₀ (by linarith [ha.1]) (by linarith [hb.1])]; nlinarith
  linarith [derivBohrLowerBound_apply a, derivBohrLowerBound_apply b,
    Real.sqrt_lt_sqrt (div_nonneg (by linarith [ha.1]) (by linarith [ha.1])) hdiv]

theorem derivBohrLowerBound_gt_one_sub_sqrt_two_thirds {a : ℝ} (ha : a ∈ Ico (0 : ℝ) 1) :
    1 - Real.sqrt (2 / 3) < derivBohrLowerBound a := by
  rw [← derivBohrLowerBound_one]
  exact strictAntiOn_derivBohrLowerBound ⟨ha.1, ha.2.le⟩ ⟨by norm_num, le_rfl⟩ ha.2

theorem add_one_sub_sq_mul_le_one_of_le_derivBohrLowerBound {a r : ℝ}
    (ha : a ∈ Ico (0 : ℝ) 1) (hr : r ≤ derivBohrLowerBound a) :
    a + (1 / (1 - r) ^ 2 - 1) * (1 - a ^ 2) ≤ 1 := by
  have hlt := lt_of_le_of_lt hr (derivBohrLowerBound_lt_one ⟨ha.1, ha.2.le⟩)
  have h1a : 0 < 1 + a := by linarith [ha.1]
  have hsq : (1 + a) / (2 + a) ≤ (1 - r) ^ 2 := by
    rw [← Real.sq_sqrt (div_nonneg h1a.le (by linarith [ha.1]))]
    gcongr; linarith [derivBohrLowerBound_apply a]
  have hinv := one_div_le_one_div_of_le (div_pos h1a (by linarith [ha.1])) hsq
  have hid : (1 / ((1 + a) / (2 + a)) - 1) * (1 - a ^ 2) = 1 - a := by field_simp [h1a.ne']; ring
  linarith [mul_le_mul_of_nonneg_right (sub_le_sub_right hinv 1)
    (by nlinarith [ha.1, ha.2] : 0 ≤ 1 - a ^ 2), sub_pos.mpr hlt]

/-- Extremal upper bound `(1 - √((1 + a) / (1 + 2a))) / a` for the derivative Bohr radius. -/
noncomputable def derivBohrUpperBound (a : ℝ) : ℝ :=
  (1 - Real.sqrt ((1 + a) / (1 + 2 * a))) / a
theorem derivBohrUpperBound_def :
    derivBohrUpperBound = fun a : ℝ ↦ (1 - Real.sqrt ((1 + a) / (1 + 2 * a))) / a := by
  funext a; rw [derivBohrUpperBound]
@[simp, grind =]
theorem derivBohrUpperBound_apply (a : ℝ) :
    derivBohrUpperBound a = (1 - Real.sqrt ((1 + a) / (1 + 2 * a))) / a := by
  rw [derivBohrUpperBound]
theorem derivBohrUpperBound_pos {a : ℝ} (ha : 0 < a) : 0 < derivBohrUpperBound a := by
  rw [derivBohrUpperBound_apply]
  exact div_pos (sub_pos.mpr ((Real.sqrt_lt' one_pos).mpr
    (by simpa using (div_lt_one (by linarith)).mpr (by linarith : 1 + a < 1 + 2 * a)))) ha
theorem derivBohrUpperBound_one : derivBohrUpperBound 1 = 1 - Real.sqrt (2 / 3) := by
  rw [derivBohrUpperBound_apply]; norm_num

/-- Sharp `m`-th derivative Bohr radius formula
`(1 - ((1 + a) / (1 + 2a)) ^ (1 / (m + 1))) / a`. -/
noncomputable def derivBohrRadiusFormula (m : ℕ) (a : ℝ) : ℝ :=
  (1 - ((1 + a) / (1 + 2 * a)) ^ ((1 : ℝ) / ((m : ℝ) + 1))) / a
theorem derivBohrRadiusFormula_def (m : ℕ) :
    derivBohrRadiusFormula m =
      fun a : ℝ ↦ (1 - ((1 + a) / (1 + 2 * a)) ^ ((1 : ℝ) / ((m : ℝ) + 1))) / a := by
  funext a; rw [derivBohrRadiusFormula]
@[simp, grind =]
theorem derivBohrRadiusFormula_apply (m : ℕ) (a : ℝ) :
    derivBohrRadiusFormula m a =
      (1 - ((1 + a) / (1 + 2 * a)) ^ ((1 : ℝ) / ((m : ℝ) + 1))) / a := by
  rw [derivBohrRadiusFormula]
theorem derivBohrRadiusFormula_one (a : ℝ) :
    derivBohrRadiusFormula 1 a = derivBohrUpperBound a := by
  rw [derivBohrRadiusFormula_apply, derivBohrUpperBound_apply, Real.sqrt_eq_rpow]; norm_num
theorem derivBohrRadiusFormula_pos (m : ℕ) {a : ℝ} (ha : 0 < a) :
    0 < derivBohrRadiusFormula m a := by
  have hlt1 : (1 + a) / (1 + 2 * a) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  rw [derivBohrRadiusFormula_apply]
  exact div_pos (sub_pos.mpr (Real.rpow_lt_one (div_nonneg (by linarith) (by linarith)) hlt1
    (by positivity : (0 : ℝ) < 1 / ((m : ℝ) + 1)))) ha
theorem mul_derivBohrRadiusFormula_lt_one (m : ℕ) {a : ℝ} (ha0 : 0 < a) :
    a * derivBohrRadiusFormula m a < 1 := by
  rw [derivBohrRadiusFormula_apply, mul_div_cancel₀ _ ha0.ne']
  linarith [Real.rpow_pos_of_pos (div_pos (by linarith) (by linarith) :
    0 < (1 + a) / (1 + 2 * a)) ((1 : ℝ) / ((m : ℝ) + 1))]

private theorem rpow_inv_add_one_pow {q : ℝ} (hq : 0 ≤ q) (m : ℕ) :
    (q ^ ((1 : ℝ) / ((m : ℝ) + 1))) ^ (m + 1) = q := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hq, show (1 : ℝ) / ((m : ℝ) + 1) *
    ((m + 1 : ℕ) : ℝ) = 1 from by push_cast; field_simp [(by positivity : (m : ℝ) + 1 ≠ 0)],
    Real.rpow_one]

private theorem majorant_expr_le_one_iff {a X : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hX : 0 < X) :
    a + (1 / a - a) * (1 / X - 1) ≤ 1 ↔ (1 + a) / (1 + 2 * a) ≤ X := by
  have hid : 1 - (a + (1 / a - a) * (1 / X - 1)) =
      (1 - a) * ((1 + 2 * a) * X - (1 + a)) / (a * X) := by field_simp [ha0.ne', hX.ne']; ring
  rw [← sub_nonneg, hid, le_div_iff₀ (mul_pos ha0 hX), zero_mul,
    mul_nonneg_iff_of_pos_left (sub_pos.mpr ha1), sub_nonneg,
    div_le_iff₀' (by linarith : 0 < 1 + 2 * a)]

theorem derivBohrRadiusFormula_div_le_iff {m : ℕ} (hm : 1 ≤ m) {a : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) :
    derivBohrRadiusFormula m a / a ≤ 2 / ((m : ℝ) + 2) ↔
      (1 - 2 * a ^ 2 / ((m : ℝ) + 2)) ^ (m + 1) ≤ (1 + a) / (1 + 2 * a) := by
  have hlt : 2 * a ^ 2 / ((m : ℝ) + 2) < 1 := by
    rw [div_lt_one (by positivity)]; nlinarith [show (1 : ℝ) ≤ m from Nat.one_le_cast.mpr hm]
  have hq : 0 ≤ (1 + a) / (1 + 2 * a) := div_nonneg (by linarith) (by linarith)
  rw [derivBohrRadiusFormula_apply, div_div, ← sq, div_le_iff₀ (sq_pos_of_pos ha0),
    show 2 / ((m : ℝ) + 2) * a ^ 2 = 2 * a ^ 2 / ((m : ℝ) + 2) by ring, sub_le_comm]
  conv_rhs => rw [← rpow_inv_add_one_pow hq m]
  exact (pow_le_pow_iff_left₀ (by linarith) (Real.rpow_nonneg hq _) (Nat.succ_ne_zero m)).symm

theorem derivBohrMajorantExpr_le_one_iff {m : ℕ} {a r : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (har : a * r < 1) :
    a + (1 / a - a) * (1 / (1 - a * r) ^ (m + 1) - 1) ≤ 1 ↔
      r ≤ derivBohrRadiusFormula m a := by
  have h1ar : 0 < 1 - a * r := sub_pos.mpr har
  have hq : 0 ≤ (1 + a) / (1 + 2 * a) := div_nonneg (by linarith) (by linarith)
  rw [majorant_expr_le_one_iff ha0 ha1 (pow_pos h1ar (m + 1))]
  conv_lhs => rw [← rpow_inv_add_one_pow hq m]
  rw [pow_le_pow_iff_left₀ (Real.rpow_nonneg hq _) h1ar.le (Nat.succ_ne_zero m),
    derivBohrRadiusFormula_apply, le_div_iff₀' ha0]
  constructor <;> intro h <;> linarith

theorem one_lt_derivBohrMajorantExpr_iff {m : ℕ} {a r : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (har : a * r < 1) :
    1 < a + (1 / a - a) * (1 / (1 - a * r) ^ (m + 1) - 1) ↔
      derivBohrRadiusFormula m a < r := by
  rw [← not_le, ← not_le]; exact not_congr (derivBohrMajorantExpr_le_one_iff ha0 ha1 har)

end ClosedFormBounds

/-! ### 2. Threshold Constants `a₀` and `a₁` -/

section ThresholdConstants

private theorem exists_mem_Ioo_zero_of_sign_change {f : ℝ → ℝ} {l r : ℝ} (hlr : l ≤ r)
    (hc : ContinuousOn f (Icc l r)) (hl : 0 < f l) (hr : f r < 0) :
    ∃ a ∈ Ioo l r, f a = 0 := by
  obtain ⟨a, ha_mem, ha_eq⟩ := intermediate_value_Icc' hlr hc ⟨hr.le, hl.le⟩
  exact ⟨a, ⟨lt_of_le_of_ne ha_mem.1 (fun h ↦ by rw [← h] at ha_eq; linarith),
    lt_of_le_of_ne ha_mem.2 (fun h ↦ by rw [h] at ha_eq; linarith)⟩, ha_eq⟩

private def thresholdPolyOne (a : ℝ) : ℝ := 8 * a ^ 4 + 4 * a ^ 3 - 24 * a ^ 2 - 12 * a + 9

private theorem thresholdPolyOne_strictAntiOn :
    StrictAntiOn thresholdPolyOne (Icc (0 : ℝ) 1) := by
  intro a ha b hb hab
  have hfac : thresholdPolyOne b - thresholdPolyOne a = (b - a) *
      (8 * (b ^ 2 + a ^ 2) * (b + a) + 4 * (b ^ 2 + b * a + a ^ 2) - 24 * (b + a) - 12) := by
    rw [thresholdPolyOne, thresholdPolyOne]; ring
  have h2 : b ^ 2 + a ^ 2 ≤ 2 := by nlinarith [ha.1, ha.2, hb.1, hb.2]
  have hneg : 8 * (b ^ 2 + a ^ 2) * (b + a) +
      4 * (b ^ 2 + b * a + a ^ 2) - 24 * (b + a) - 12 < 0 := by
    nlinarith [ha.1, ha.2, hb.1, hb.2, h2]
  linarith [mul_neg_of_pos_of_neg (sub_pos.mpr hab) hneg]

private theorem sq_sub_eq_thresholdPolyOne {a : ℝ} (ha : 0 ≤ a) :
    (1 - 2 / 3 * a ^ 2) ^ 2 - (1 + a) / (1 + 2 * a) =
      a * thresholdPolyOne a / (9 * (1 + 2 * a)) := by
  rw [thresholdPolyOne]; field_simp [(by linarith : 1 + 2 * a ≠ 0)]; ring

private theorem exists_thresholdPolyOne_zero :
    ∃ a ∈ Ioo (429 / 1000 : ℝ) (430 / 1000), thresholdPolyOne a = 0 :=
  exists_mem_Ioo_zero_of_sign_change (by norm_num)
    (show ContinuousOn (fun a : ℝ ↦ 8 * a ^ 4 + 4 * a ^ 3 - 24 * a ^ 2 - 12 * a + 9) _
      from by fun_prop)
    (by rw [thresholdPolyOne]; norm_num) (by rw [thresholdPolyOne]; norm_num)

/-- Threshold constant `a₀ ≈ 0.429782`, the unique root in `(0, 1)` of
`(1 - 2 / 3 * a ^ 2) ^ 2 = (1 + a) / (1 + 2 * a)`. -/
noncomputable def derivBohrThresholdOne : ℝ := Classical.choose exists_thresholdPolyOne_zero
private theorem thresholdPolyOne_derivBohrThresholdOne :
    thresholdPolyOne derivBohrThresholdOne = 0 :=
  (Classical.choose_spec exists_thresholdPolyOne_zero).2

theorem derivBohrThresholdOne_bounds :
    (429 / 1000 : ℝ) < derivBohrThresholdOne ∧ derivBohrThresholdOne < 430 / 1000 :=
  (Classical.choose_spec exists_thresholdPolyOne_zero).1
theorem derivBohrThresholdOne_mem_Ioo : derivBohrThresholdOne ∈ Ioo (0 : ℝ) 1 :=
  ⟨by linarith [derivBohrThresholdOne_bounds.1], by linarith [derivBohrThresholdOne_bounds.2]⟩
theorem derivBohrThresholdOne_eq :
    (1 - 2 / 3 * derivBohrThresholdOne ^ 2) ^ 2 =
      (1 + derivBohrThresholdOne) / (1 + 2 * derivBohrThresholdOne) := by
  have h := sq_sub_eq_thresholdPolyOne derivBohrThresholdOne_mem_Ioo.1.le
  rw [thresholdPolyOne_derivBohrThresholdOne, mul_zero, zero_div] at h; linarith

theorem sq_sub_le_iff_le_derivBohrThresholdOne {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) :
    (1 - 2 / 3 * a ^ 2) ^ 2 ≤ (1 + a) / (1 + 2 * a) ↔ derivBohrThresholdOne ≤ a := by
  rw [← sub_nonpos, sq_sub_eq_thresholdPolyOne ha.1.le,
    div_le_iff₀ (by linarith [ha.1] : 0 < 9 * (1 + 2 * a)), zero_mul]
  conv_lhs => rw [← mul_zero a]
  rw [mul_le_mul_iff_right₀ ha.1, ← thresholdPolyOne_derivBohrThresholdOne]
  exact thresholdPolyOne_strictAntiOn.le_iff_ge ⟨ha.1.le, ha.2.le⟩
    ⟨derivBohrThresholdOne_mem_Ioo.1.le, derivBohrThresholdOne_mem_Ioo.2.le⟩

theorem le_sq_sub_iff_le_derivBohrThresholdOne {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) :
    (1 + a) / (1 + 2 * a) ≤ (1 - 2 / 3 * a ^ 2) ^ 2 ↔ a ≤ derivBohrThresholdOne := by
  rw [← sub_nonneg, sq_sub_eq_thresholdPolyOne ha.1.le,
    le_div_iff₀ (by linarith [ha.1] : 0 < 9 * (1 + 2 * a)), zero_mul,
    mul_nonneg_iff_of_pos_left ha.1, ← thresholdPolyOne_derivBohrThresholdOne]
  exact thresholdPolyOne_strictAntiOn.le_iff_ge
    ⟨derivBohrThresholdOne_mem_Ioo.1.le, derivBohrThresholdOne_mem_Ioo.2.le⟩ ⟨ha.1.le, ha.2.le⟩

theorem derivBohrThresholdOne_unique {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1)
    (heq : (1 - 2 / 3 * a ^ 2) ^ 2 = (1 + a) / (1 + 2 * a)) : a = derivBohrThresholdOne :=
  le_antisymm ((le_sq_sub_iff_le_derivBohrThresholdOne ha).mp heq.symm.le)
    ((sq_sub_le_iff_le_derivBohrThresholdOne ha).mp heq.le)

private def conjThresholdPoly (a : ℝ) : ℝ := 2 * a ^ 4 + a ^ 3 - 4 * a ^ 2 - 2 * a + 1

private theorem conjThresholdPoly_strictAntiOn :
    StrictAntiOn conjThresholdPoly (Icc (0 : ℝ) (1 / 2)) := by
  intro a ha b hb hab
  have hfac : conjThresholdPoly b - conjThresholdPoly a = (b - a) *
      (2 * (b ^ 2 + a ^ 2) * (b + a) + (b ^ 2 + b * a + a ^ 2) - 4 * (b + a) - 2) := by
    rw [conjThresholdPoly, conjThresholdPoly]; ring
  have hhalf : b ^ 2 + a ^ 2 ≤ 1 / 2 := by nlinarith [ha.1, ha.2, hb.1, hb.2]
  have hneg : 2 * (b ^ 2 + a ^ 2) * (b + a) +
      (b ^ 2 + b * a + a ^ 2) - 4 * (b + a) - 2 < 0 := by
    nlinarith [ha.1, ha.2, hb.1, hb.2, hhalf]
  linarith [mul_neg_of_pos_of_neg (sub_pos.mpr hab) hneg]

private theorem sq_sub_eq_conjThresholdPoly {a : ℝ} (ha : 0 ≤ a) :
    (1 - a ^ 2) ^ 2 - (1 + a) / (1 + 2 * a) = a * conjThresholdPoly a / (1 + 2 * a) := by
  rw [conjThresholdPoly]; field_simp [(by linarith : 1 + 2 * a ≠ 0)]; ring

private theorem exists_conjThresholdPoly_zero :
    ∃ a ∈ Ioo (321 / 1000 : ℝ) (322 / 1000), conjThresholdPoly a = 0 :=
  exists_mem_Ioo_zero_of_sign_change (by norm_num)
    (show ContinuousOn (fun a : ℝ ↦ 2 * a ^ 4 + a ^ 3 - 4 * a ^ 2 - 2 * a + 1) _ from by fun_prop)
    (by rw [conjThresholdPoly]; norm_num) (by rw [conjThresholdPoly]; norm_num)

/-- Conjecture threshold constant `a₁ ≈ 0.321037`, the unique root in `(0, 1)` of
`1 - √((1 + a) / (1 + 2a)) = a ^ 2`. -/
noncomputable def derivBohrConjThreshold : ℝ := Classical.choose exists_conjThresholdPoly_zero
private theorem conjThresholdPoly_derivBohrConjThreshold :
    conjThresholdPoly derivBohrConjThreshold = 0 :=
  (Classical.choose_spec exists_conjThresholdPoly_zero).2
theorem derivBohrConjThreshold_bounds :
    (321 / 1000 : ℝ) < derivBohrConjThreshold ∧ derivBohrConjThreshold < 322 / 1000 :=
  (Classical.choose_spec exists_conjThresholdPoly_zero).1
theorem derivBohrConjThreshold_mem_Ioo : derivBohrConjThreshold ∈ Ioo (0 : ℝ) 1 :=
  ⟨by linarith [derivBohrConjThreshold_bounds.1], by linarith [derivBohrConjThreshold_bounds.2]⟩
theorem derivBohrConjThreshold_eq :
    1 - Real.sqrt ((1 + derivBohrConjThreshold) / (1 + 2 * derivBohrConjThreshold)) =
      derivBohrConjThreshold ^ 2 := by
  have hb := derivBohrConjThreshold_bounds
  have h1a2 : 0 ≤ 1 - derivBohrConjThreshold ^ 2 := by nlinarith [hb.1, hb.2]
  have hsub := sq_sub_eq_conjThresholdPoly derivBohrConjThreshold_mem_Ioo.1.le
  rw [conjThresholdPoly_derivBohrConjThreshold, mul_zero, zero_div] at hsub
  rw [show (1 + derivBohrConjThreshold) / (1 + 2 * derivBohrConjThreshold) =
    (1 - derivBohrConjThreshold ^ 2) ^ 2 from by linarith, Real.sqrt_sq h1a2]; ring

theorem one_sub_sqrt_lt_sq_iff_derivBohrConjThreshold_lt {a : ℝ} (ha : a ∈ Ioc (0 : ℝ) 1) :
    1 - Real.sqrt ((1 + a) / (1 + 2 * a)) < a ^ 2 ↔ derivBohrConjThreshold < a := by
  have hb := derivBohrConjThreshold_bounds; have h1a2 : 0 ≤ 1 - a ^ 2 := by nlinarith [ha.1, ha.2]
  have hq : 0 ≤ (1 + a) / (1 + 2 * a) := div_nonneg (by linarith [ha.1]) (by linarith [ha.1])
  have hlt_iff : 1 - Real.sqrt ((1 + a) / (1 + 2 * a)) < a ^ 2 ↔
      (1 - a ^ 2) ^ 2 < (1 + a) / (1 + 2 * a) := by
    refine ⟨fun h ↦ ?_, fun h ↦ by linarith [Real.lt_sqrt_of_sq_lt h]⟩
    calc (1 - a ^ 2) ^ 2 < (Real.sqrt ((1 + a) / (1 + 2 * a))) ^ 2 := by gcongr; linarith
      _ = (1 + a) / (1 + 2 * a) := Real.sq_sqrt hq
  rw [hlt_iff]; by_cases ha_half : a ≤ 1 / 2
  · rw [← sub_lt_zero, sq_sub_eq_conjThresholdPoly ha.1.le,
      div_lt_iff₀ (by linarith [ha.1] : 0 < 1 + 2 * a), zero_mul]
    conv_lhs => rw [← mul_zero a]
    rw [mul_lt_mul_iff_right₀ ha.1, ← conjThresholdPoly_derivBohrConjThreshold]
    exact conjThresholdPoly_strictAntiOn.lt_iff_gt ⟨ha.1.le, ha_half⟩
      ⟨by linarith [hb.1], by linarith [hb.2]⟩
  · have : (1 - a ^ 2) ^ 2 ≤ 9 / 16 := by
      nlinarith [h1a2, show 1 - a ^ 2 ≤ 3 / 4 by nlinarith [not_le.mp ha_half]]
    have : (2 / 3 : ℝ) ≤ (1 + a) / (1 + 2 * a) := by
      rw [le_div_iff₀ (by linarith [ha.1])]; linarith [ha.2]
    exact iff_of_true (by linarith) (by linarith [hb.2, not_le.mp ha_half])

theorem derivBohrConjThreshold_unique {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1)
    (heq : 1 - Real.sqrt ((1 + a) / (1 + 2 * a)) = a ^ 2) : a = derivBohrConjThreshold := by
  have hb := derivBohrConjThreshold_bounds
  have hle : a ≤ derivBohrConjThreshold := not_lt.mp
    ((one_sub_sqrt_lt_sq_iff_derivBohrConjThreshold_lt ⟨ha.1, ha.2.le⟩).not.mp (by linarith))
  have hq : (1 - a ^ 2) ^ 2 = (1 + a) / (1 + 2 * a) := by
    rw [← heq, sub_sub_cancel,
      Real.sq_sqrt (div_nonneg (by linarith [ha.1]) (by linarith [ha.1]))]
  have hsub := sq_sub_eq_conjThresholdPoly ha.1.le
  rw [hq, sub_self, eq_comm, div_eq_zero_iff, mul_eq_zero] at hsub
  have h0 : conjThresholdPoly a = 0 :=
    (hsub.resolve_right (by linarith [ha.1])).resolve_left ha.1.ne'
  exact conjThresholdPoly_strictAntiOn.injOn ⟨ha.1.le, by linarith [hb.2]⟩
    ⟨by linarith [hb.1], by linarith [hb.2]⟩
    (h0.trans conjThresholdPoly_derivBohrConjThreshold.symm)

end ThresholdConstants

/-! ### 3. Piecewise Equation `derivUravAux` (`g(t)`) and Unique Root `s(a)` -/

section PiecewiseEquation

/-- Piecewise continuous increasing function
`g(t) = a + √((⌊t⌋₊ + 1) / 2 * (t / (t + 1)) ^ (⌊t⌋₊ - 1)) * (1 / a - a) *`
`(1 / (1 - a ^ 2 * (t / (t + 1))) ^ 2 - 1)`. -/
noncomputable def derivUravAux (a t : ℝ) : ℝ :=
  a + Real.sqrt (((Nat.floor t + 1 : ℕ) : ℝ) / 2 * (t / (t + 1)) ^ (Nat.floor t - 1)) *
    (1 / a - a) * (1 / (1 - a ^ 2 * (t / (t + 1))) ^ 2 - 1)
theorem derivUravAux_def (a : ℝ) :
    derivUravAux a = fun t : ℝ ↦
      a + Real.sqrt (((Nat.floor t + 1 : ℕ) : ℝ) / 2 * (t / (t + 1)) ^ (Nat.floor t - 1)) *
        (1 / a - a) * (1 / (1 - a ^ 2 * (t / (t + 1))) ^ 2 - 1) := by
  funext t; rw [derivUravAux]
@[simp, grind =]
theorem derivUravAux_apply (a t : ℝ) :
    derivUravAux a t =
      a + Real.sqrt (((Nat.floor t + 1 : ℕ) : ℝ) / 2 * (t / (t + 1)) ^ (Nat.floor t - 1)) *
        (1 / a - a) * (1 / (1 - a ^ 2 * (t / (t + 1))) ^ 2 - 1) := by rw [derivUravAux]

theorem derivUravAux_eq_one_iff {a t : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    derivUravAux a t = 1 ↔
      Real.sqrt (((Nat.floor t + 1 : ℕ) : ℝ) / 2 * (t / (t + 1)) ^ (Nat.floor t - 1)) *
        (1 / (1 - a ^ 2 * (t / (t + 1))) ^ 2 - 1) = a / (1 + a) := by
  set S := Real.sqrt (((Nat.floor t + 1 : ℕ) : ℝ) / 2 * (t / (t + 1)) ^ (Nat.floor t - 1))
  set B := 1 / (1 - a ^ 2 * (t / (t + 1))) ^ 2 - 1
  have h1a : 1 - a ≠ 0 := sub_ne_zero.mpr ha1.ne'; have h1ap : 1 + a ≠ 0 := by linarith
  rw [derivUravAux_apply, ← sub_eq_zero, show a + S * (1 / a - a) * B - 1 =
      (1 - a) * ((1 + a) / a * (S * B) - 1) from by field_simp [ha0.ne']; ring,
    mul_eq_zero, or_iff_right h1a, sub_eq_zero]
  exact ⟨fun h ↦ by field_simp [ha0.ne', h1ap] at h ⊢; linarith,
    fun h ↦ by rw [h]; field_simp [ha0.ne', h1ap]⟩

private noncomputable def derivUravBranch (a : ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  a + Real.sqrt (((k + 1 : ℕ) : ℝ) / 2 * (t / (t + 1)) ^ (k - 1)) *
    (1 / a - a) * (1 / (1 - a ^ 2 * (t / (t + 1))) ^ 2 - 1)

private theorem derivUravAux_eqOn_branch (a : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    EqOn (derivUravAux a) (derivUravBranch a k) (Icc (k : ℝ) (k + 1 : ℝ)) := by
  intro t ht; rcases eq_or_lt_of_le ht.2 with rfl | hlt
  · have hrad : ((k + 1 + 1 : ℕ) : ℝ) / 2 *
        (((k : ℝ) + 1) / ((k : ℝ) + 1 + 1)) ^ ((k + 1) - 1) =
        ((k + 1 : ℕ) : ℝ) / 2 * (((k : ℝ) + 1) / ((k : ℝ) + 1 + 1)) ^ (k - 1) := by
      rw [show (k + 1) - 1 = (k - 1) + 1 from by omega, pow_succ']; push_cast
      field_simp [(by positivity : (k : ℝ) + 1 + 1 ≠ 0)]
    rw [derivUravAux_apply, derivUravBranch,
      show Nat.floor ((k : ℝ) + 1) = k + 1 by rw [← Nat.cast_add_one, Nat.floor_natCast], hrad]
  · rw [derivUravAux_apply, derivUravBranch,
      (Nat.floor_eq_iff (le_trans (Nat.cast_nonneg k) ht.1)).mpr ⟨ht.1, hlt⟩]

private theorem continuousOn_derivUravBranch {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (k : ℕ) :
    ContinuousOn (derivUravBranch a k) (Ici (1 : ℝ)) := by
  have hfrac : ContinuousOn (fun t : ℝ ↦ t / (t + 1)) (Ici (1 : ℝ)) :=
    continuousOn_id.div (continuousOn_id.add continuousOn_const)
      (fun t ht ↦ by linarith [show (1 : ℝ) ≤ t from ht])
  change ContinuousOn (fun t : ℝ ↦
    a + Real.sqrt (((k + 1 : ℕ) : ℝ) / 2 * (t / (t + 1)) ^ (k - 1)) *
      (1 / a - a) * (1 / (1 - a ^ 2 * (t / (t + 1))) ^ 2 - 1)) (Ici (1 : ℝ))
  refine continuousOn_const.add (((ContinuousOn.sqrt (continuousOn_const.mul
    (hfrac.pow _))).mul continuousOn_const).mul ((continuousOn_const.div
      ((continuousOn_const.sub (continuousOn_const.mul hfrac)).pow 2) fun t ht ↦ ?_).sub
        continuousOn_const))
  have ht1 : (1 : ℝ) ≤ t := ht
  have hlt1 : t / (t + 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hprod : a ^ 2 * (t / (t + 1)) < 1 :=
    by nlinarith [div_nonneg (by linarith : 0 ≤ t) (by linarith : 0 ≤ t + 1)]
  exact pow_ne_zero 2 (sub_ne_zero.mpr hprod.ne')

private theorem strictMonoOn_derivUravBranch {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (k : ℕ) :
    StrictMonoOn (derivUravBranch a k) (Ici (1 : ℝ)) := by
  intro t₁ ht₁ t₂ ht₂ hlt
  have ht1 : (1 : ℝ) ≤ t₁ := ht₁; have ht2 : (1 : ℝ) ≤ t₂ := ht₂
  set u₁ := t₁ / (t₁ + 1); set u₂ := t₂ / (t₂ + 1)
  have hu1 : 0 < u₁ := div_pos (by linarith) (by linarith)
  have hu_lt : u₁ < u₂ := (div_lt_div_iff₀ (by linarith) (by linarith)).mpr (by nlinarith)
  have hu2_lt : u₂ < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hS1 : 0 < Real.sqrt (((k + 1 : ℕ) : ℝ) / 2 * u₁ ^ (k - 1)) :=
    Real.sqrt_pos.mpr (mul_pos (by positivity) (pow_pos hu1 _))
  have hS_le := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hu1.le hu_lt.le (k - 1)) (by positivity : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) / 2))
  have hC : 0 < 1 / a - a := by rw [sub_pos, lt_div_iff₀ ha0]; nlinarith
  have hd2 : 0 < 1 - a ^ 2 * u₂ := by nlinarith [sq_pos_of_pos ha0]
  have hB_lt : 1 / (1 - a ^ 2 * u₁) ^ 2 - 1 < 1 / (1 - a ^ 2 * u₂) ^ 2 - 1 := by
    linarith [one_div_lt_one_div_of_lt (sq_pos_of_pos hd2) (pow_lt_pow_left₀
      (by nlinarith [sq_pos_of_pos ha0] : 1 - a ^ 2 * u₂ < 1 - a ^ 2 * u₁) hd2.le (by norm_num))]
  have hB2 : 0 ≤ 1 / (1 - a ^ 2 * u₂) ^ 2 - 1 := by
    rw [sub_nonneg, le_div_iff₀ (sq_pos_of_pos hd2)]
    nlinarith [show 1 - a ^ 2 * u₂ < 1 by nlinarith [sq_pos_of_pos ha0, hu1]]
  rw [derivUravBranch, derivUravBranch]
  linarith [mul_lt_mul_of_pos_left hB_lt (mul_pos hS1 hC),
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hS_le hC.le) hB2]

private theorem continuousOn_derivUravAux_Icc {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) {k : ℕ}
    (hk : 1 ≤ k) : ContinuousOn (derivUravAux a) (Icc (k : ℝ) (k + 1 : ℝ)) :=
  ((continuousOn_derivUravBranch ha0 ha1 k).mono (fun _ ht ↦ (Nat.one_le_cast.mpr hk).trans ht.1 :
    Icc (k : ℝ) (k + 1) ⊆ Ici 1)).congr (derivUravAux_eqOn_branch a hk)

theorem continuousOn_derivUravAux {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    ContinuousOn (derivUravAux a) (Ici (1 : ℝ)) := by
  intro t ht; set k : ℕ := Nat.floor t
  have hk_ge : 1 ≤ k := Nat.le_floor (by norm_num; exact ht)
  have ht_ge : (k : ℝ) ≤ t := Nat.floor_le (by linarith [show (1 : ℝ) ≤ t from ht])
  have ht_lt : t < (k : ℝ) + 1 := Nat.lt_floor_add_one t
  by_cases hk1 : k = 1
  · have hcc := continuousOn_derivUravAux_Icc ha0 ha1 hk_ge
    rw [hk1] at hcc ht_ge ht_lt; norm_num at hcc ht_ge ht_lt
    exact (hcc t ⟨ht_ge, ht_lt.le⟩).mono_of_mem_nhdsWithin
      (mem_nhdsWithin.mpr ⟨Iio 2, isOpen_Iio, ht_lt, fun s ⟨hs2, hs1⟩ ↦ ⟨hs1, hs2.le⟩⟩)
  · have hc1 := continuousOn_derivUravAux_Icc ha0 ha1 (by omega : 1 ≤ k - 1)
    rw [show ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) by exact_mod_cast (by omega : k - 1 + 1 = k)] at hc1
    have hsub : Ioo ((k - 1 : ℕ) : ℝ) ((k : ℝ) + 1) ⊆
        Icc ((k - 1 : ℕ) : ℝ) (k : ℝ) ∪ Icc (k : ℝ) ((k : ℝ) + 1) := fun s hs ↦
      if hsl : s ≤ (k : ℝ) then Or.inl ⟨hs.1.le, hsl⟩ else Or.inr ⟨le_of_not_ge hsl, hs.2.le⟩
    exact (((hc1.union_of_isClosed (continuousOn_derivUravAux_Icc ha0 ha1 hk_ge)
      isClosed_Icc isClosed_Icc).mono hsub).continuousAt (isOpen_Ioo.mem_nhds
        ⟨lt_of_lt_of_le (by exact_mod_cast (by omega : k - 1 < k)) ht_ge,
          ht_lt⟩)).continuousWithinAt

theorem strictMonoOn_derivUravAux {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    StrictMonoOn (derivUravAux a) (Ici (1 : ℝ)) := by
  have hstep {k : ℕ} (hk : 1 ≤ k) : StrictMonoOn (derivUravAux a) (Icc (k : ℝ) (k + 1 : ℝ)) := by
    intro x hx y hy hxy
    rw [derivUravAux_eqOn_branch a hk hx, derivUravAux_eqOn_branch a hk hy]
    exact strictMonoOn_derivUravBranch ha0 ha1 k ((Nat.one_le_cast.mpr hk).trans hx.1)
      ((Nat.one_le_cast.mpr hk).trans hy.1) hxy
  have hprefix (n : ℕ) (hn : 1 ≤ n) : StrictMonoOn (derivUravAux a) (Icc (1 : ℝ) (n : ℝ)) := by
    induction n, hn using Nat.le_induction with
    | base => intro x hx y hy hxy; push_cast at hx hy; linarith [hx.1, hx.2, hy.1, hy.2]
    | succ m hm ih =>
      intro x hx y hy hxy; push_cast at hy
      by_cases hy_le : y ≤ (m : ℝ)
      · exact ih ⟨hx.1, hxy.le.trans hy_le⟩ ⟨hy.1, hy_le⟩ hxy
      · by_cases hx_ge : (m : ℝ) ≤ x
        · exact hstep hm ⟨hx_ge, hx.2.trans (by push_cast; linarith)⟩
            ⟨le_of_not_ge hy_le, hy.2⟩ hxy
        · exact (ih ⟨hx.1, le_of_not_ge hx_ge⟩ ⟨Nat.one_le_cast.mpr hm, le_rfl⟩
            (lt_of_not_ge hx_ge)).trans (hstep hm ⟨le_rfl, by linarith⟩
              ⟨le_of_not_ge hy_le, hy.2⟩ (lt_of_not_ge hy_le))
  intro x hx y hy hxy; set n := max 1 (Nat.ceil y)
  have hyn : y ≤ (n : ℝ) := (Nat.le_ceil y).trans (by exact_mod_cast le_max_right 1 (Nat.ceil y))
  exact hprefix n (le_max_left 1 _) ⟨hx, hxy.le.trans hyn⟩ ⟨hy, hyn⟩ hxy

theorem tendsto_derivUravAux_atTop {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    Tendsto (derivUravAux a) atTop atTop := by
  have ha_inv : 0 < 1 / a - a := by rw [sub_pos, lt_div_iff₀ ha0]; nlinarith
  have hd0 : 0 < 1 - a ^ 2 * (2 / 3) := by nlinarith
  have hB0 : 0 < 1 / (1 - a ^ 2 * (2 / 3)) ^ 2 - 1 := by
    rw [sub_pos, lt_div_iff₀ (sq_pos_of_pos hd0)]; nlinarith [sq_pos_of_pos ha0]
  set C := (1 / a - a) * (1 / (1 - a ^ 2 * (2 / 3)) ^ 2 - 1)
  have hc_pos : 0 < C := mul_pos ha_inv hB0
  rw [tendsto_atTop]; intro M
  obtain ⟨B, hB⟩ := eventually_atTop.mp ((tendsto_atTop.mp (by
    simpa [Nat.cast_add, Nat.cast_one] using
      ((tendsto_natCast_atTop_atTop.comp tendsto_nat_floor_atTop).atTop_add
        tendsto_const_nhds).atTop_div_const (by positivity : (0 : ℝ) < 2 * Real.exp 1) :
      Tendsto (fun t : ℝ ↦ ((Nat.floor t + 1 : ℕ) : ℝ) / (2 * Real.exp 1)) atTop atTop))
    ((max 0 ((M - a) / C)) ^ 2))
  refine eventually_atTop.mpr ⟨max 2 B, fun t ht ↦ ?_⟩
  set k := Nat.floor t; set u := t / (t + 1)
  have ht2 : 2 ≤ t := (le_max_left 2 B).trans ht
  have hk2 : 2 ≤ k := Nat.le_floor (by norm_num; exact ht2)
  have hk_pos : (0 : ℝ) < k := by positivity
  have hkt : (k : ℝ) ≤ t := Nat.floor_le (by linarith)
  have hexp : (Real.exp 1)⁻¹ ≤ ((k : ℝ) / ((k : ℝ) + 1)) ^ k := by
    rw [show (k : ℝ) / ((k : ℝ) + 1) = (1 + 1 / (k : ℝ))⁻¹ by field_simp [hk_pos.ne'], inv_pow]
    exact inv_anti₀ (pow_pos (by positivity) k)
      ((pow_le_pow_left₀ (by positivity) ((add_comm (1 : ℝ) _).le.trans
        (Real.add_one_le_exp (1 / (k : ℝ)))) k).trans_eq
          (by rw [← Real.exp_nat_mul, mul_one_div_cancel hk_pos.ne']))
  have hpow_ge : (Real.exp 1)⁻¹ ≤ u ^ (k - 1) := hexp.trans <|
    (pow_le_pow_of_le_one (by positivity) ((div_lt_one (by positivity)).mpr (by linarith)).le
      (Nat.sub_le k 1)).trans (pow_le_pow_left₀ (by positivity)
        ((div_le_div_iff₀ (by positivity) (by linarith)).mpr (by nlinarith)) (k - 1))
  have hS_ge : Real.sqrt (((k + 1 : ℕ) : ℝ) / (2 * Real.exp 1)) ≤
      Real.sqrt (((k + 1 : ℕ) : ℝ) / 2 * u ^ (k - 1)) := Real.sqrt_le_sqrt <| by
    rw [div_mul_eq_div_div, div_eq_mul_inv]; gcongr
  have hB_ge : 1 / (1 - a ^ 2 * (2 / 3)) ^ 2 - 1 ≤ 1 / (1 - a ^ 2 * u) ^ 2 - 1 := by
    have hu1 : u < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    have hd : 0 < 1 - a ^ 2 * u := by nlinarith [sq_pos_of_pos ha0]
    have h23 : (2 / 3 : ℝ) ≤ u :=
      (div_le_div_iff₀ (by norm_num) (by linarith)).mpr (by linarith)
    linarith [one_div_le_one_div_of_le (sq_pos_of_pos hd) (pow_le_pow_left₀ hd.le
      (by nlinarith [sq_nonneg a, h23] : 1 - a ^ 2 * u ≤ 1 - a ^ 2 * (2 / 3)) 2)]
  have hM : M - a ≤ Real.sqrt (((k + 1 : ℕ) : ℝ) / (2 * Real.exp 1)) * C :=
    (div_mul_cancel₀ (M - a) hc_pos.ne').symm.le.trans <| mul_le_mul_of_nonneg_right
      ((le_max_right 0 ((M - a) / C)).trans
        (Real.le_sqrt_of_sq_le (hB t ((le_max_right 2 B).trans ht)))) hc_pos.le
  rw [derivUravAux_apply]
  linarith [mul_le_mul hS_ge (mul_le_mul_of_nonneg_left hB_ge ha_inv.le) hc_pos.le
    (Real.sqrt_nonneg _)]

theorem derivUravAux_two_le_one_iff {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    derivUravAux a 2 ≤ 1 ↔ a ≤ derivBohrThresholdOne := by
  have hval : derivUravAux a 2 = a + (1 / a - a) * (1 / (1 - 2 / 3 * a ^ 2) ^ 2 - 1) := by
    rw [derivUravAux_apply, show Nat.floor (2 : ℝ) = 2 by norm_num,
      show Real.sqrt (((2 + 1 : ℕ) : ℝ) / 2 * ((2 : ℝ) / (2 + 1)) ^ (2 - 1)) = 1 by norm_num,
      one_mul]; ring_nf
  rw [hval, majorant_expr_le_one_iff ha0 ha1 (sq_pos_of_pos (by nlinarith))]
  exact le_sq_sub_iff_le_derivBohrThresholdOne ⟨ha0, ha1⟩

theorem derivUravAux_eq_one_unique_on_Ici {a s₁ s₂ : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hs₁ : s₁ ∈ Ici (1 : ℝ)) (hs₂ : s₂ ∈ Ici (1 : ℝ))
    (h1 : derivUravAux a s₁ = 1) (h2 : derivUravAux a s₂ = 1) : s₁ = s₂ :=
  (strictMonoOn_derivUravAux ha0 ha1).injOn hs₁ hs₂ (h1.trans h2.symm)

theorem existsUnique_derivUravAux_eq_one {a : ℝ} (ha0 : 0 < a)
    (ha1 : a ≤ derivBohrThresholdOne) : ∃! s ∈ Ici (2 : ℝ), derivUravAux a s = 1 := by
  have ha_lt1 : a < 1 := lt_of_le_of_lt ha1 derivBohrThresholdOne_mem_Ioo.2
  obtain ⟨B, hB⟩ :=
    eventually_atTop.mp ((tendsto_atTop.mp (tendsto_derivUravAux_atTop ha0 ha_lt1)) 1)
  obtain ⟨s, hs_mem, hs_eq⟩ := intermediate_value_Icc (le_max_left 2 B)
    ((continuousOn_derivUravAux ha0 ha_lt1).mono fun x hx ↦ mem_Ici.mpr (by linarith [hx.1]))
    ⟨(derivUravAux_two_le_one_iff ha0 ha_lt1).mpr ha1, hB (max 2 B) (le_max_right 2 B)⟩
  exact ⟨s, ⟨mem_Ici.mpr hs_mem.1, hs_eq⟩, fun s' ⟨hs'2, hs'eq⟩ ↦
    derivUravAux_eq_one_unique_on_Ici ha0 ha_lt1 (mem_Ici.mpr (by linarith [mem_Ici.mp hs'2]))
      (mem_Ici.mpr (by linarith [hs_mem.1])) hs'eq hs_eq⟩

/-- Unique root `s(a) ≥ 2` of `derivUravAux a s = 1` for `0 < a ≤ a₀`. -/
noncomputable def derivUravRoot (a : ℝ) : ℝ :=
  if h : 0 < a ∧ a ≤ derivBohrThresholdOne then
    Classical.choose (existsUnique_derivUravAux_eq_one h.1 h.2).exists
  else 0
theorem derivUravRoot_def :
    derivUravRoot = fun a : ℝ ↦
      if h : 0 < a ∧ a ≤ derivBohrThresholdOne then
        Classical.choose (existsUnique_derivUravAux_eq_one h.1 h.2).exists
      else 0 := by funext a; rw [derivUravRoot]

theorem derivUravRoot_spec {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ derivBohrThresholdOne) :
    2 ≤ derivUravRoot a ∧ derivUravAux a (derivUravRoot a) = 1 := by
  rw [derivUravRoot]; split_ifs with h
  · exact Classical.choose_spec (existsUnique_derivUravAux_eq_one h.1 h.2).exists
  · exact absurd ⟨ha0, ha1⟩ h
theorem derivUravRoot_eq_of_eq_one {a s : ℝ} (ha0 : 0 < a) (ha1 : a ≤ derivBohrThresholdOne)
    (hs : 1 ≤ s) (hseq : derivUravAux a s = 1) : s = derivUravRoot a := by
  have hspec := derivUravRoot_spec ha0 ha1
  exact derivUravAux_eq_one_unique_on_Ici ha0 (lt_of_le_of_lt ha1 derivBohrThresholdOne_mem_Ioo.2)
    (mem_Ici.mpr hs) (mem_Ici.mpr (by linarith [hspec.1])) hseq hspec.2

theorem derivUravRoot_two_fifths_gt :
    (5 / 2 : ℝ) < derivUravRoot (2 / 5) ∧
      derivBohrLowerBound (2 / 5) <
        (2 / 5) * derivUravRoot (2 / 5) / (1 + derivUravRoot (2 / 5)) := by
  have ha0 : (0 : ℝ) < 2 / 5 := by norm_num
  have hspec := derivUravRoot_spec ha0 (by linarith [derivBohrThresholdOne_bounds.1])
  have hg_lt : derivUravAux (2 / 5) (5 / 2) < 1 := by
    rw [derivUravAux_apply,
      show Nat.floor (5 / 2 : ℝ) = 2 from (Nat.floor_eq_iff (by norm_num)).mpr (by norm_num),
      show ((2 + 1 : ℕ) : ℝ) / 2 * ((5 / 2 : ℝ) / (5 / 2 + 1)) ^ (2 - 1) = 15 / 14 by norm_num,
      mul_assoc, show (1 / (2 / 5 : ℝ) - 2 / 5) *
        (1 / (1 - (2 / 5) ^ 2 * ((5 / 2) / (5 / 2 + 1))) ^ 2 - 1) = 2772 / 4805 by norm_num]
    linarith [(Real.sqrt_lt' (by norm_num)).mpr (by norm_num : (15 / 14 : ℝ) < (961 / 924) ^ 2)]
  have hs_gt : (5 / 2 : ℝ) < derivUravRoot (2 / 5) :=
    ((strictMonoOn_derivUravAux ha0 (by norm_num)).lt_iff_lt
      (by norm_num : (5 / 2 : ℝ) ∈ Ici 1) (mem_Ici.mpr (by linarith [hspec.1]))).mp
        (by linarith [hspec.2])
  have hlow_lt : derivBohrLowerBound (2 / 5) < 2 / 7 := by
    rw [derivBohrLowerBound_apply]
    linarith [Real.lt_sqrt_of_sq_lt (by norm_num : (5 / 7 : ℝ) ^ 2 < (1 + 2 / 5) / (2 + 2 / 5))]
  exact ⟨hs_gt, hlow_lt.trans ((lt_div_iff₀ (by linarith)).mpr (by linarith))⟩

theorem derivUravRoot_two_fifths_lt_three : derivUravRoot (2 / 5) < 3 := by
  have ha0 : (0 : ℝ) < 2 / 5 := by norm_num
  have hspec := derivUravRoot_spec ha0 (by linarith [derivBohrThresholdOne_bounds.1])
  have hg_gt : 1 < derivUravAux (2 / 5) 3 := by
    rw [derivUravAux_apply,
      show Nat.floor (3 : ℝ) = 3 from (Nat.floor_eq_iff (by norm_num)).mpr (by norm_num),
      show ((3 + 1 : ℕ) : ℝ) / 2 * ((3 : ℝ) / (3 + 1)) ^ (3 - 1) = 9 / 8 by norm_num,
      mul_assoc, show (1 / (2 / 5 : ℝ) - 2 / 5) *
        (1 / (1 - (2 / 5) ^ 2 * ((3 : ℝ) / (3 + 1))) ^ 2 - 1) = 2961 / 4840 by norm_num]
    have hsqrt : 1 < Real.sqrt (9 / 8) := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
    nlinarith
  exact ((strictMonoOn_derivUravAux ha0 (by norm_num)).lt_iff_lt
    (mem_Ici.mpr (by linarith [hspec.1])) (by norm_num : (3 : ℝ) ∈ Ici 1)).mp
      (by linarith [hspec.2])

end PiecewiseEquation

end Papers.arxiv_2503_16313
