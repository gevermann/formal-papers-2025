/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Parameshwar R. Pasnoori, Patrick Azaria,
   "Interplay between Symmetry Breaking and Interactions in a Symmetry Protected Topological
   Phase", arXiv:2506.19771 (v1), https://arxiv.org/abs/2506.19771. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_19771.ThermodynamicDensities
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Zero-Frequency Root Counts, Normal-Ordered Charges, `MaxC` Validity, and Literal Disproofs

This module computes the zero-frequency root counts and normal-ordered charges of the Trivial
and Mid-Gap (`A₁`–`A₄`) eigenstates (`PRB.tex:650–746, 817–871, 893–899, 987–1150`), proves the
universal `MaxC` validity classification (`subPhase_maxC_classification`, `PRB.tex:686, 942, 1049,
1105`), and commits standard-Lean-axioms disproofs/repairs for literal sign and missing-factor
typos in Eqs. (\ref{denba2+1}), (\ref{gsdenbsa2l}), and (\ref{MaxC}).
-/

public section

noncomputable section

open Complex MeasureTheory Real

namespace Papers.arxiv_2506_19771

private lemma regionI_neg {u φ : ℝ} (h : InRegionI u φ) : InRegionI u (-φ) := by
  have hI := (inRegionI_iff u φ).mp h; exact (inRegionI_iff u (-φ)).mpr ⟨by linarith, by linarith⟩

private lemma sinh_pi_add_sinh_sub_ne_zero {u ω : ℝ} (hupi : u < Real.pi) (hω : ω ≠ 0) :
    Real.sinh (Real.pi * ω) + Real.sinh ((Real.pi - 2 * u) * ω) ≠ 0 := by
  have hpos := Fourier.hyperbolicFredholmDenom_pos hupi ω
  rw [Fourier.hyperbolicFredholmDenom_of_ne u hω] at hpos; intro h0; simp [h0] at hpos

/-! ### 3. Zero-Frequency Charges, `MaxC` Validity, and Disproofs/Repairs -/

/-- Exact finite-cutoff bulk root count. -/
@[expose] def bulkTotalCharge (m₀ u Λ L : ℝ) : ℝ :=
  L * (|m₀| * Real.sinh Λ / (2 * (Real.pi - u)))

/-- Unfolding lemma for `bulkTotalCharge`. -/
theorem bulkTotalCharge_def (m₀ u Λ L : ℝ) :
    bulkTotalCharge m₀ u Λ L = L * (|m₀| * Real.sinh Λ / (2 * (Real.pi - u))) := rfl

/-- Asymptotic maximum allowed root count `MaxC`. -/
@[expose] def maxAllowedCharge (m₀ u Λ L : ℝ) : ℝ :=
  solitonCharge u * |m₀| * L * Real.exp Λ / (2 * Real.pi)

/-- Unfolding lemma for `maxAllowedCharge`. -/
theorem maxAllowedCharge_def (m₀ u Λ L : ℝ) :
    maxAllowedCharge m₀ u Λ L = solitonCharge u * |m₀| * L * Real.exp Λ / (2 * Real.pi) := rfl

/-- Exact equality between `bulkTotalCharge` and the integrated bulk density. -/
theorem bulkTotalCharge_eq_integral {m₀ u Λ : ℝ} (hu0 : 0 < u) (hupi : u < Real.pi)
    (hΛ : 0 ≤ Λ) (L : ℝ) :
    bulkTotalCharge m₀ u Λ L = L * ∫ x : ℝ, rhoBulk m₀ u Λ x := by
  rw [bulkTotalCharge_def, rhoBulk_integral hu0 hupi hΛ]

/-- Expression of `bulkTotalCharge` in terms of `solitonCharge u`. -/
theorem bulkTotalCharge_eq_solitonCharge {u : ℝ} (hupi : u < Real.pi) (m₀ Λ L : ℝ) :
    bulkTotalCharge m₀ u Λ L =
      solitonCharge u * |m₀| * L * (Real.exp Λ - Real.exp (-Λ)) / (2 * Real.pi) := by
  rw [bulkTotalCharge_def, solitonCharge_def, Real.sinh_eq]
  field_simp [sub_ne_zero.mpr hupi.ne', Real.pi_ne_zero]

/-- Exact difference between `bulkTotalCharge` and `maxAllowedCharge`. -/
theorem bulkTotalCharge_sub_maxAllowedCharge {u : ℝ} (hupi : u < Real.pi) (m₀ Λ L : ℝ) :
    bulkTotalCharge m₀ u Λ L - maxAllowedCharge m₀ u Λ L =
      -(solitonCharge u * |m₀| * L * Real.exp (-Λ) / (2 * Real.pi)) := by
  rw [bulkTotalCharge_eq_solitonCharge hupi, maxAllowedCharge_def]; ring

/-- Exponential error bound between `bulkTotalCharge` and `maxAllowedCharge`. -/
theorem abs_bulkTotalCharge_sub_maxAllowedCharge_le {u : ℝ} (hupi : u < Real.pi)
    {L : ℝ} (hL : 0 ≤ L) (m₀ Λ : ℝ) :
    |bulkTotalCharge m₀ u Λ L - maxAllowedCharge m₀ u Λ L| ≤
      solitonCharge u * |m₀| * L * Real.exp (-Λ) / (2 * Real.pi) := by
  have hq := solitonCharge_pos hupi
  rw [bulkTotalCharge_sub_maxAllowedCharge hupi, abs_neg]
  exact le_of_eq (abs_of_nonneg (by positivity))

/-- Exact boundary root count contribution. -/
theorem boundary_charge_eq {u L : ℝ} (hu0 : 0 < u) (hu2 : u < Real.pi / 2) (hL : L ≠ 0) :
    L * (-(1 / (2 * L)) + ∫ x : ℝ, rhoBoundarySmooth u L x) = -u / (2 * (Real.pi - u)) := by
  rw [rhoBoundarySmooth_integral hu0 hu2 L]
  field_simp [hL, show Real.pi - u ≠ 0 by linarith]; ring

/-- Exact Trivial boundary-field root count contribution. -/
theorem trivialField_charge_eq {u L φ : ℝ} (hu0 : 0 < u) (hu2 : u < Real.pi / 2)
    (hφ : InRegionI u φ) (hL : L ≠ 0) :
    L * ∫ x : ℝ, rhoTrivialField u L φ x = (u - φ) / (4 * (Real.pi - u)) := by
  rw [rhoTrivialField_integral hu0 hu2 hφ L]; field_simp [hL, show Real.pi - u ≠ 0 by linarith]

/-- Exact mid-gap `|-1⟩` boundary-field root count contribution. -/
theorem topNegField_charge_eq {u L φ : ℝ} (hu0 : 0 < u) (hu2 : u < Real.pi / 2)
    (hφ : InRegionI u φ) (hL : L ≠ 0) :
    L * ∫ x : ℝ, rhoTopNegField u L φ x = -(Real.pi - (φ + u)) / (4 * (Real.pi - u)) := by
  rw [rhoTopNegField_integral hu0 hu2 hφ L]; field_simp [hL, show Real.pi - u ≠ 0 by linarith]

/-- Exact mid-gap `|+1⟩` boundary-field root count contribution. -/
theorem topPosField_charge_eq {u L φ : ℝ} (hu0 : 0 < u) (hu2 : u < Real.pi / 2)
    (hφ : InRegionI u φ) (hL : L ≠ 0) :
    L * ∫ x : ℝ, rhoTopPosField u L φ x = -(Real.pi - (u - φ)) / (4 * (Real.pi - u)) := by
  rw [rhoTopPosField_integral hu0 hu2 hφ L]; field_simp [hL, show Real.pi - u ≠ 0 by linarith]

/-- Soliton-hole charge shift equals `solitonCharge u`. -/
theorem deltaRhoHole_charge_eq {u L θ : ℝ} (hu0 : 0 < u) (hupi : u < Real.pi) (hL : L ≠ 0) :
    -L * (-(1 / L) + ∫ x : ℝ, deltaRhoHoleSmooth u L θ x) = solitonCharge u := by
  rw [deltaRhoHoleSmooth_integral hu0 hupi L θ, solitonCharge_def]
  field_simp [hL, sub_ne_zero.mpr hupi.ne']; ring

/-- Short boundary-string root shift equals `solitonCharge u`. -/
theorem deltaRhoBS_charge_eq {u L ψ : ℝ} (hu0 : 0 < u) (hu2 : u < Real.pi / 2)
    (hψ : InRegionI u ψ) (hL : L ≠ 0) :
    1 + L * ∫ x : ℝ, deltaRhoBoundStateSmooth u L ψ x = solitonCharge u := by
  rw [deltaRhoBoundStateSmooth_integral hu0 hu2 hψ L, solitonCharge_def]
  field_simp [hL, show Real.pi - u ≠ 0 by linarith]; ring

/-- Finite-part root count of the Trivial charge-conjugated `|0⟩` state. -/
@[expose] def trivialCCFiniteCharge (u φL φR : ℝ) : ℝ :=
  -solitonCharge u * ((φL + φR) / (2 * Real.pi))

/-- Unfolding lemma for `trivialCCFiniteCharge`. -/
theorem trivialCCFiniteCharge_def (u φL φR : ℝ) :
    trivialCCFiniteCharge u φL φR = -solitonCharge u * ((φL + φR) / (2 * Real.pi)) := rfl

/-- Finite-part root count of the Trivial original `|0⟩` state. -/
@[expose] def trivialOrigFiniteCharge (u φL φR : ℝ) : ℝ :=
  solitonCharge u * ((φL + φR) / (2 * Real.pi))

/-- Unfolding lemma for `trivialOrigFiniteCharge`. -/
theorem trivialOrigFiniteCharge_def (u φL φR : ℝ) :
    trivialOrigFiniteCharge u φL φR = solitonCharge u * ((φL + φR) / (2 * Real.pi)) := rfl

/-- Finite-part root count of the mid-gap `|-1⟩` state. -/
@[expose] def ketNegOneFiniteCharge (u φL φR : ℝ) : ℝ :=
  -solitonCharge u + solitonCharge u * ((φL + φR) / (2 * Real.pi))

/-- Unfolding lemma for `ketNegOneFiniteCharge`. -/
theorem ketNegOneFiniteCharge_def (u φL φR : ℝ) :
    ketNegOneFiniteCharge u φL φR =
      -solitonCharge u + solitonCharge u * ((φL + φR) / (2 * Real.pi)) := rfl

/-- Finite-part root count of the mid-gap `|+1⟩` state. -/
@[expose] def ketPosOneFiniteCharge (u φL φR : ℝ) : ℝ :=
  -solitonCharge u - solitonCharge u * ((φL + φR) / (2 * Real.pi))

/-- Unfolding lemma for `ketPosOneFiniteCharge`. -/
theorem ketPosOneFiniteCharge_def (u φL φR : ℝ) :
    ketPosOneFiniteCharge u φL φR =
      -solitonCharge u - solitonCharge u * ((φL + φR) / (2 * Real.pi)) := rfl

/-- Raw normal-ordered charge for charge-conjugated fermion states. -/
@[expose] def rawNormalOrderedChargeCC (u rootCount bulkCount : ℝ) : ℝ :=
  -(1 / solitonCharge u) * (rootCount - bulkCount)

/-- Unfolding lemma for `rawNormalOrderedChargeCC`. -/
theorem rawNormalOrderedChargeCC_def (u rootCount bulkCount : ℝ) :
    rawNormalOrderedChargeCC u rootCount bulkCount =
      -(1 / solitonCharge u) * (rootCount - bulkCount) := rfl

/-- Raw normal-ordered charge for original fermion states. -/
@[expose] def rawNormalOrderedChargeOrig (u rootCount bulkCount : ℝ) : ℝ :=
  (1 / solitonCharge u) * (rootCount - bulkCount)

/-- Unfolding lemma for `rawNormalOrderedChargeOrig`. -/
theorem rawNormalOrderedChargeOrig_def (u rootCount bulkCount : ℝ) :
    rawNormalOrderedChargeOrig u rootCount bulkCount =
      (1 / solitonCharge u) * (rootCount - bulkCount) := rfl

/-- Integrated Trivial charge-conjugated `|0⟩` finite part equals `trivialCCFiniteCharge`. -/
theorem rho_ket0_cc_charge_eq {u L φL φR : ℝ} (hu0 : 0 < u) (hu2 : u < Real.pi / 2)
    (hL_I : InRegionI u φL) (hR_I : InRegionI u φR) (hL : L ≠ 0) :
    L * (-(1 / (2 * L)) + (∫ x : ℝ, rhoBoundarySmooth u L x) +
        (∫ x : ℝ, rhoTrivialField u L φL x) + (∫ x : ℝ, rhoTrivialField u L φR x)) =
      trivialCCFiniteCharge u φL φR := by
  rw [mul_add, mul_add, boundary_charge_eq hu0 hu2 hL, trivialField_charge_eq hu0 hu2 hL_I hL,
    trivialField_charge_eq hu0 hu2 hR_I hL, trivialCCFiniteCharge_def, solitonCharge_def]
  field_simp [Real.pi_ne_zero, show Real.pi - u ≠ 0 by linarith]; ring

/-- Integrated Trivial original `|0⟩` finite part equals `trivialOrigFiniteCharge`. -/
theorem rho_ket0_orig_charge_eq {u L φL φR : ℝ} (hu0 : 0 < u) (hu2 : u < Real.pi / 2)
    (hL_I : InRegionI u φL) (hR_I : InRegionI u φR) (hL : L ≠ 0) :
    L * (-(1 / (2 * L)) + (∫ x : ℝ, rhoBoundarySmooth u L x) +
        (∫ x : ℝ, rhoTrivialField u L (-φL) x) + (∫ x : ℝ, rhoTrivialField u L (-φR) x)) =
      trivialOrigFiniteCharge u φL φR := by
  rw [rho_ket0_cc_charge_eq hu0 hu2 (regionI_neg hL_I) (regionI_neg hR_I) hL,
    trivialCCFiniteCharge_def, trivialOrigFiniteCharge_def]; ring

/-- Integrated mid-gap `|-1⟩` finite part equals `ketNegOneFiniteCharge`. -/
theorem rho_ketNegOne_charge_eq {u L φL φR : ℝ} (hu0 : 0 < u) (hu2 : u < Real.pi / 2)
    (hL_I : InRegionI u φL) (hR_I : InRegionI u φR) (hL : L ≠ 0) :
    L * (-(1 / (2 * L)) + (∫ x : ℝ, rhoBoundarySmooth u L x) +
        (∫ x : ℝ, rhoTopNegField u L φL x) + (∫ x : ℝ, rhoTopNegField u L φR x)) =
      ketNegOneFiniteCharge u φL φR := by
  rw [mul_add, mul_add, boundary_charge_eq hu0 hu2 hL, topNegField_charge_eq hu0 hu2 hL_I hL,
    topNegField_charge_eq hu0 hu2 hR_I hL, ketNegOneFiniteCharge_def, solitonCharge_def]
  field_simp [Real.pi_ne_zero, show Real.pi - u ≠ 0 by linarith]; ring

/-- Integrated mid-gap `|+1⟩` finite part equals `ketPosOneFiniteCharge`. -/
theorem rho_ketPosOne_charge_eq {u L φL φR : ℝ} (hu0 : 0 < u) (hu2 : u < Real.pi / 2)
    (hL_I : InRegionI u φL) (hR_I : InRegionI u φR) (hL : L ≠ 0) :
    L * (-(1 / (2 * L)) + (∫ x : ℝ, rhoBoundarySmooth u L x) +
        (∫ x : ℝ, rhoTopPosField u L φL x) + (∫ x : ℝ, rhoTopPosField u L φR x)) =
      ketPosOneFiniteCharge u φL φR := by
  simp only [rhoTopPosField_def]
  rw [rho_ketNegOne_charge_eq hu0 hu2 (regionI_neg hL_I) (regionI_neg hR_I) hL,
    ketNegOneFiniteCharge_def, ketPosOneFiniteCharge_def]; ring

/-- Normal-ordered charge values before and after absorbing the boundary-field offset. -/
theorem normalOrderedCharges_eq {u : ℝ} (hu : u < Real.pi) (bulk φL φR : ℝ) :
    rawNormalOrderedChargeCC u (bulk + trivialCCFiniteCharge u φL φR) bulk =
        (φL + φR) / (2 * Real.pi) ∧
      rawNormalOrderedChargeOrig u (bulk + trivialOrigFiniteCharge u φL φR) bulk =
        (φL + φR) / (2 * Real.pi) ∧
      rawNormalOrderedChargeOrig u (bulk + ketNegOneFiniteCharge u φL φR) bulk -
          (φL + φR) / (2 * Real.pi) = -1 ∧
      rawNormalOrderedChargeCC u (bulk + ketPosOneFiniteCharge u φL φR) bulk -
          (φL + φR) / (2 * Real.pi) = 1 ∧
      rawNormalOrderedChargeCC u (bulk + ketPosOneFiniteCharge u φL φR + solitonCharge u) bulk -
          (φL + φR) / (2 * Real.pi) = 0 ∧
      rawNormalOrderedChargeOrig u (bulk + ketNegOneFiniteCharge u φL φR + solitonCharge u) bulk -
          (φL + φR) / (2 * Real.pi) = 0 := by
  simp only [rawNormalOrderedChargeCC_def, rawNormalOrderedChargeOrig_def,
    trivialCCFiniteCharge_def, trivialOrigFiniteCharge_def, ketNegOneFiniteCharge_def,
    ketPosOneFiniteCharge_def]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> field_simp [(solitonCharge_pos hu).ne'] <;> ring

private lemma neg_q_mul_sum_lt_zero_iff {u s : ℝ} (hu : u < Real.pi) :
    -solitonCharge u * (s / (2 * Real.pi)) < 0 ↔ 0 < s := by
  rw [neg_mul, neg_lt_zero, mul_pos_iff_of_pos_left (solitonCharge_pos hu),
    div_pos_iff_of_pos_right Real.two_pi_pos]

/-- Universal `MaxC` validity criterion for Trivial charge-conjugated `|0⟩`. -/
theorem trivialCC_below_maxC_iff {u : ℝ} (hu : u < Real.pi) (m₀ Λ L φL φR : ℝ) :
    maxAllowedCharge m₀ u Λ L + trivialCCFiniteCharge u φL φR < maxAllowedCharge m₀ u Λ L ↔
      0 < φL + φR := by
  rw [trivialCCFiniteCharge_def, add_lt_iff_neg_left]; exact neg_q_mul_sum_lt_zero_iff hu

/-- Finite-cutoff `MaxC` validity criterion for Trivial charge-conjugated `|0⟩`. -/
theorem trivialCC_below_bulk_iff {u : ℝ} (hu : u < Real.pi) (m₀ Λ L φL φR : ℝ) :
    bulkTotalCharge m₀ u Λ L + trivialCCFiniteCharge u φL φR < bulkTotalCharge m₀ u Λ L ↔
      0 < φL + φR := by
  rw [trivialCCFiniteCharge_def, add_lt_iff_neg_left]; exact neg_q_mul_sum_lt_zero_iff hu

/-- Universal `MaxC` validity criterion for Trivial original `|0⟩`. -/
theorem trivialOrig_below_maxC_iff {u : ℝ} (hu : u < Real.pi) (m₀ Λ L φL φR : ℝ) :
    maxAllowedCharge m₀ u Λ L + trivialOrigFiniteCharge u φL φR < maxAllowedCharge m₀ u Λ L ↔
      φL + φR < 0 := by
  rw [trivialOrigFiniteCharge_def, add_lt_iff_neg_left,
    show solitonCharge u * ((φL + φR) / (2 * Real.pi)) =
      -solitonCharge u * ((-(φL + φR)) / (2 * Real.pi)) by ring, neg_q_mul_sum_lt_zero_iff hu]
  exact neg_pos

/-- Both `|-1⟩` and `|+1⟩` satisfy the `MaxC` bound throughout the mid-gap square. -/
theorem ketNegOne_and_ketPosOne_below_maxC {u : ℝ} (hu0 : 0 < u) (hu2 : u < Real.pi / 2)
    {φL φR : ℝ} (hL : InRegionI u φL) (hR : InRegionI u φR) (m₀ Λ L : ℝ) :
    maxAllowedCharge m₀ u Λ L + ketNegOneFiniteCharge u φL φR < maxAllowedCharge m₀ u Λ L ∧
      maxAllowedCharge m₀ u Λ L + ketPosOneFiniteCharge u φL φR < maxAllowedCharge m₀ u Λ L := by
  have hq := solitonCharge_pos (by linarith : u < Real.pi)
  have hLI := (inRegionI_iff u φL).mp hL; have hRI := (inRegionI_iff u φR).mp hR
  have hbd1 : (φL + φR) / (2 * Real.pi) < 1 := (div_lt_one Real.two_pi_pos).mpr (by linarith)
  have hbd2 : -1 < (φL + φR) / (2 * Real.pi) := (lt_div_iff₀ Real.two_pi_pos).mpr (by linarith)
  rw [ketNegOneFiniteCharge_def, ketPosOneFiniteCharge_def]; exact ⟨by nlinarith, by nlinarith⟩

/-- Universal `MaxC` validity criterion for adding a short boundary string to `|+1⟩`. -/
theorem addBS_ketPosOne_below_maxC_iff {u : ℝ} (hu : u < Real.pi) (m₀ Λ L φL φR : ℝ) :
    maxAllowedCharge m₀ u Λ L + (ketPosOneFiniteCharge u φL φR + solitonCharge u) <
        maxAllowedCharge m₀ u Λ L ↔ 0 < φL + φR := by
  rw [show ketPosOneFiniteCharge u φL φR + solitonCharge u = trivialCCFiniteCharge u φL φR by
    rw [ketPosOneFiniteCharge_def, trivialCCFiniteCharge_def]; ring]
  exact trivialCC_below_maxC_iff hu m₀ Λ L φL φR

/-- Universal `MaxC` validity criterion for adding a short boundary string to `|-1⟩`. -/
theorem addBS_ketNegOne_below_maxC_iff {u : ℝ} (hu : u < Real.pi) (m₀ Λ L φL φR : ℝ) :
    maxAllowedCharge m₀ u Λ L + (ketNegOneFiniteCharge u φL φR + solitonCharge u) <
        maxAllowedCharge m₀ u Λ L ↔ φL + φR < 0 := by
  rw [show ketNegOneFiniteCharge u φL φR + solitonCharge u = trivialOrigFiniteCharge u φL φR by
    rw [ketNegOneFiniteCharge_def, trivialOrigFiniteCharge_def]; ring]
  exact trivialOrig_below_maxC_iff hu m₀ Λ L φL φR

/-- Exhaustive `MaxC` classification across all mid-gap sub-phases `A₁`, `A₂`, `A₃`, and `A₄`. -/
theorem subPhase_maxC_classification {u : ℝ} (hu0 : 0 < u) (hu2 : u < Real.pi / 2)
    (m₀ Λ L φL φR : ℝ) :
    (InSubPhase u φL φR .A1 →
      maxAllowedCharge m₀ u Λ L + (ketPosOneFiniteCharge u φL φR + solitonCharge u) <
        maxAllowedCharge m₀ u Λ L ∧
      maxAllowedCharge m₀ u Λ L <
        maxAllowedCharge m₀ u Λ L + (ketNegOneFiniteCharge u φL φR + solitonCharge u)) ∧
    (InSubPhase u φL φR .A2 → |φL| < φR →
      maxAllowedCharge m₀ u Λ L + (ketPosOneFiniteCharge u φL φR + solitonCharge u) <
        maxAllowedCharge m₀ u Λ L ∧
      maxAllowedCharge m₀ u Λ L <
        maxAllowedCharge m₀ u Λ L + (ketNegOneFiniteCharge u φL φR + solitonCharge u)) ∧
    (InSubPhase u φL φR .A2 → φR < |φL| →
      maxAllowedCharge m₀ u Λ L + (ketNegOneFiniteCharge u φL φR + solitonCharge u) <
        maxAllowedCharge m₀ u Λ L ∧
      maxAllowedCharge m₀ u Λ L <
        maxAllowedCharge m₀ u Λ L + (ketPosOneFiniteCharge u φL φR + solitonCharge u)) ∧
    (InSubPhase u φL φR .A3 →
      maxAllowedCharge m₀ u Λ L + (ketNegOneFiniteCharge u φL φR + solitonCharge u) <
        maxAllowedCharge m₀ u Λ L ∧
      maxAllowedCharge m₀ u Λ L <
        maxAllowedCharge m₀ u Λ L + (ketPosOneFiniteCharge u φL φR + solitonCharge u)) ∧
    (InSubPhase u φL φR .A4 → |φR| < φL →
      maxAllowedCharge m₀ u Λ L + (ketPosOneFiniteCharge u φL φR + solitonCharge u) <
        maxAllowedCharge m₀ u Λ L ∧
      maxAllowedCharge m₀ u Λ L <
        maxAllowedCharge m₀ u Λ L + (ketNegOneFiniteCharge u φL φR + solitonCharge u)) ∧
    (InSubPhase u φL φR .A4 → φL < |φR| →
      maxAllowedCharge m₀ u Λ L + (ketNegOneFiniteCharge u φL φR + solitonCharge u) <
        maxAllowedCharge m₀ u Λ L ∧
      maxAllowedCharge m₀ u Λ L <
        maxAllowedCharge m₀ u Λ L + (ketPosOneFiniteCharge u φL φR + solitonCharge u)) := by
  have hupi : u < Real.pi := by linarith
  have hq := solitonCharge_pos hupi
  have hpos (a b : ℝ) (hab : 0 < a + b) :
      maxAllowedCharge m₀ u Λ L + (ketPosOneFiniteCharge u a b + solitonCharge u) <
        maxAllowedCharge m₀ u Λ L ∧
      maxAllowedCharge m₀ u Λ L <
        maxAllowedCharge m₀ u Λ L + (ketNegOneFiniteCharge u a b + solitonCharge u) :=
    ⟨(addBS_ketPosOne_below_maxC_iff hupi m₀ Λ L a b).mpr hab, by
      rw [ketNegOneFiniteCharge_def]; linarith [mul_pos hq (div_pos hab Real.two_pi_pos)]⟩
  have hneg (a b : ℝ) (hab : a + b < 0) :
      maxAllowedCharge m₀ u Λ L + (ketNegOneFiniteCharge u a b + solitonCharge u) <
        maxAllowedCharge m₀ u Λ L ∧
      maxAllowedCharge m₀ u Λ L <
        maxAllowedCharge m₀ u Λ L + (ketPosOneFiniteCharge u a b + solitonCharge u) :=
    ⟨(addBS_ketNegOne_below_maxC_iff hupi m₀ Λ L a b).mpr hab, by
      rw [ketPosOneFiniteCharge_def]
      linarith [mul_neg_of_pos_of_neg hq (div_neg_of_neg_of_pos hab Real.two_pi_pos)]⟩
  refine ⟨fun h ↦ hpos φL φR (by linarith [h.1, h.2.2.1]), ?_, ?_, ?_, ?_, ?_⟩
  · intro h hlt; rw [abs_of_neg h.2.1] at hlt; exact hpos φL φR (by linarith)
  · intro h hlt; rw [abs_of_neg h.2.1] at hlt; exact hneg φL φR (by linarith)
  · intro h; exact hneg φL φR (by linarith [h.2.1, h.2.2.2])
  · intro h hlt; rw [abs_of_neg h.2.2.2] at hlt; exact hpos φL φR (by linarith)
  · intro h hlt; rw [abs_of_neg h.2.2.2] at hlt; exact hneg φL φR (by linarith)

/-- At vanishing boundary fields, `|+1⟩` and `|-1⟩` carry equal charge and boundary-string
addition saturates `MaxC`. -/
theorem ket_charges_at_zero (m₀ u Λ L : ℝ) :
    ketPosOneFiniteCharge u 0 0 = ketNegOneFiniteCharge u 0 0 ∧
      ketPosOneFiniteCharge u 0 0 = -solitonCharge u ∧
      maxAllowedCharge m₀ u Λ L + (ketPosOneFiniteCharge u 0 0 + solitonCharge u) =
        maxAllowedCharge m₀ u Λ L ∧
      maxAllowedCharge m₀ u Λ L + (ketNegOneFiniteCharge u 0 0 + solitonCharge u) =
        maxAllowedCharge m₀ u Λ L := by
  simp [ketPosOneFiniteCharge_def, ketNegOneFiniteCharge_def]

/-- Disproof of the literal `φ'_L - u` sign in the `A₂` `|+1⟩` boundary-field Fourier transform
against the repaired formula at `φ = -φ'_L`. -/
theorem denba2_posOne_literal_ne {u L φ'_L ω : ℝ} (hu0 : 0 < u) (hu2 : u < Real.pi / 2)
    (hφ : 0 < φ'_L ∧ φ'_L < u) (hL : L ≠ 0) (hω : ω ≠ 0) :
    ((-(1 / (2 * L)) * Real.sinh ((Real.pi - (φ'_L - u)) * ω) /
        (Real.sinh (Real.pi * ω) + Real.sinh ((Real.pi - 2 * u) * ω)) : ℝ) : ℂ) ≠
      ∫ x : ℝ, Complex.exp (Complex.I * (x : ℂ) * (ω : ℂ)) *
        (rhoTopPosField u L (-φ'_L) x : ℂ) := by
  have hI : InRegionI u (-φ'_L) := (inRegionI_iff u (-φ'_L)).mpr ⟨by linarith, by linarith⟩
  rw [rhoTopPosField_fourier_of_ne hu0 hu2 hI hω, sub_neg_eq_add]
  intro heq
  have hsum := sinh_pi_add_sinh_sub_ne_zero (by linarith : u < Real.pi) hω
  have hm := congrArg (· * (Real.sinh (Real.pi * ω) + Real.sinh ((Real.pi - 2 * u) * ω)))
    (Complex.ofReal_injective heq)
  rw [div_mul_cancel₀ _ hsum, div_mul_cancel₀ _ hsum] at hm
  exact absurd (show 2 * u * ω = 0 by
    linarith [Real.sinh_inj.mp (mul_left_cancel₀
      (neg_ne_zero.mpr (one_div_ne_zero (mul_ne_zero two_ne_zero hL))) hm)])
    (mul_ne_zero (by linarith) hω)

/-- Disproof of the literal `A₂` left boundary-string Fredholm source against the repaired
Fourier transform. -/
theorem gsdenbsa2l_literal_ne {u L φL ω : ℝ} (hu0 : 0 < u) (hu2 : u < Real.pi / 2)
    (hφL : -u < φL ∧ φL < 0) (hL : L ≠ 0) (hω : ω ≠ 0) :
    ∫ x : ℝ, Complex.exp (Complex.I * (x : ℂ) * (ω : ℂ)) *
        (deltaRhoBoundStateNeg u L φL x : ℂ) ≠
      ((-(1 / L) * (Real.sinh ((Real.pi - 2 * u) * ω) * Real.cosh ((u + (-φL)) * ω)) /
        (Real.sinh (Real.pi * ω) + Real.sinh ((Real.pi - 2 * u) * ω)) : ℝ) : ℂ) ∧
    ∫ x : ℝ, Complex.exp (Complex.I * (x : ℂ) * (ω : ℂ)) *
        (deltaRhoBoundStateSmooth u L φL x : ℂ) =
      ((-(1 / L) * (Real.sinh ((Real.pi - 2 * u) * ω) * Real.cosh ((u + (-φL)) * ω)) /
        (Real.sinh (Real.pi * ω) + Real.sinh ((Real.pi - 2 * u) * ω)) : ℝ) : ℂ) := by
  have hI : InRegionI u φL := (inRegionI_iff u φL).mpr ⟨hφL.1, by linarith⟩
  refine ⟨?_, by simpa [sub_eq_add_neg] using deltaRhoBoundState_fourier_of_ne hu0 hu2 hI hω⟩
  rw [deltaRhoBoundStateNeg_fourier_of_ne hu0 hu2 hI hω]
  intro heq
  have hsum := sinh_pi_add_sinh_sub_ne_zero (by linarith : u < Real.pi) hω
  have hm := congrArg (· * (Real.sinh (Real.pi * ω) + Real.sinh ((Real.pi - 2 * u) * ω)))
    (Complex.ofReal_injective heq)
  rw [div_mul_cancel₀ _ hsum, div_mul_cancel₀ _ hsum] at hm
  have h1 : -(1 / L) * Real.sinh ((Real.pi - 2 * u) * ω) ≠ 0 := mul_ne_zero
    (neg_ne_zero.mpr (one_div_ne_zero hL)) (Real.sinh_ne_zero.mpr (mul_ne_zero (by linarith) hω))
  have hcosh : Real.cosh ((u + φL) * ω) = Real.cosh ((u - φL) * ω) := by
    simpa [sub_eq_add_neg] using mul_left_cancel₀ h1 (by linear_combination hm)
  have hlt : Real.cosh ((u + φL) * ω) < Real.cosh ((u - φL) * ω) := Real.cosh_lt_cosh.mpr <| by
    rw [abs_mul, abs_mul, abs_of_pos (by linarith : 0 < u + φL),
      abs_of_pos (by linarith : 0 < u - φL)]
    exact mul_lt_mul_of_pos_right (by linarith) (abs_pos.mpr hω)
  linarith

/-- Disproof of the literal `MaxC` expression omitting `solitonCharge u` and `L`. -/
theorem maxC_missing_factors {m₀ u Λ L : ℝ} (hu0 : 0 < u) (hu2 : u < Real.pi / 2)
    (hm₀ : m₀ ≠ 0) (hL : L ≠ 0) :
    |m₀| * L * Real.exp Λ / (2 * Real.pi) ≠ maxAllowedCharge m₀ u Λ L ∧
      (0 < Λ → L ≠ 1 → (∫ x : ℝ, rhoBulk m₀ u Λ x) ≠ bulkTotalCharge m₀ u Λ L) := by
  refine ⟨fun heq ↦ ?_, fun hΛ hL1 heq ↦ ?_⟩
  · rw [maxAllowedCharge_def] at heq
    have hne : |m₀| * L * Real.exp Λ / (2 * Real.pi) ≠ 0 := by positivity
    have h1 : 1 * (|m₀| * L * Real.exp Λ / (2 * Real.pi)) =
        solitonCharge u * (|m₀| * L * Real.exp Λ / (2 * Real.pi)) := by
      (conv_lhs => rw [one_mul, heq]); ring
    linarith [mul_right_cancel₀ hne h1, (solitonCharge_mem_Ioo hu0 hu2).2]
  · rw [bulkTotalCharge_def, rhoBulk_integral hu0 (by linarith) hΛ.le] at heq
    have hne : |m₀| * Real.sinh Λ / (2 * (Real.pi - u)) ≠ 0 := div_ne_zero
      (mul_ne_zero (abs_ne_zero.mpr hm₀) (Real.sinh_pos_iff.mpr hΛ).ne') (by linarith)
    exact hL1 (mul_right_cancel₀ hne (by rw [one_mul]; exact heq)).symm

end Papers.arxiv_2506_19771

end
