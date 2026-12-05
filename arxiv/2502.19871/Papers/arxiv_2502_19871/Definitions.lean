module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Carmeli, T. Heinosaari, A. Toigo,
   "Postponing the choice: advantage of deferred measurements in quantum information
   processing", arXiv:2502.19871 (v1), https://arxiv.org/abs/2502.19871v1, DOI:
   https://doi.org/10.1088/1367-2630/adf87c. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.QuantumChannel.Defs
public import PaperLib.InformationTheory.QuantumChannel.Compatibility
public import PaperLib.InformationTheory.QuantumChannel.ChannelPreserver
public import PaperLib.InformationTheory.QuantumChannel.WeylCovariant
public import PaperLib.LinearAlgebra.Matrix.Kronecker

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Definitions, Parameter Calculus, and Compatibility Regions for Deferred Quantum Measurements

Core definitions, algebraic parameter identities, biased depolarizing channels, bipartite flip and
symmetry-projection calculus, compatibility region definitions and chain inclusions, and sharp-meter
unitary equivalence for `Papers/arxiv-2502.19871` (Carmeli, Heinosaari, Toigo, *Postponing the
choice: advantage of deferred measurements in quantum information processing*,
`arXiv:2502.19871v1`).

## Main declarations

- Visibility thresholds and optimal curve parameters: `m₁` (`m₁_def`), `m₂` (`m₂_def`),
  `tThresh`, `paramA`, `paramB`, `symmNoiseParam`, `sMin`, `sMax`, together with their
  radicand/definitional APIs (`radicand_factor`, `radicand_nonneg`, `sqrt_radicand_eq`), ellipse
  identities, sign characterizations, admissibility bounds, and boundary-curve equivalences.
- Biased depolarizing channel and bipartite projections: `biasedDepolarizingChannel`,
  `isQuantumChannel_biasedDepolarizingChannel`,
  `adjointMap_biasedDepolarizingChannel_of_areMutuallyUnbiasedPOVMs`,
  `biasedDepolarizingChannel_eq_iff`, `flipMatrix`, `symmProj`, `antisymmProj`, and their
  algebraic and partial-trace identities.
- Compatibility regions and sharp-meter normalization: `compatibilityRegionMeters`,
  `compatibilityRegionChannels`, `compatibilityRegionMeterChannel`, `extCompatibilityRegionMeters`,
  `extCompatibilityRegionChannels`, `extCompatibilityRegionMeterChannel`, intersection and chain
  inclusion theorems, and `exists_unitary_conj_eq_stdProj`.

## Source correspondence

Corresponds to `CHT_postponing_choice.tex`:
- Sections 2 and 3.1: `compatibilityRegionMeters`, `compatibilityRegionChannels`,
  `compatibilityRegionMeterChannel`, `paramA`, `paramB`, `symmNoiseParam`, `flipMatrix`,
  `symmProj`, and the parameter and boundary equivalences for nonnegative noise.
- Section 3.2: `biasedDepolarizingChannel` and its channel and mutually unbiased trace-adjoint
  properties.
- Section 4 (and 4.1–4.2): `m₁`, `m₂`, `tThresh`, `sMin`, `sMax`, `antisymmProj`,
  `extCompatibilityRegionMeters`, `extCompatibilityRegionChannels`,
  `extCompatibilityRegionMeterChannel`, chain inclusions, and negative-noise curve identities.
- Section 5: `exists_unitary_conj_eq_stdProj` and the square-root identities for `sMin` and
  `sMax`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators ComplexOrder InnerProductSpace Kronecker Matrix MatrixOrder

namespace Papers.arxiv_2502_19871

/-! ### 1. Visibility Thresholds and Optimal Curve Parameters -/

section ThresholdsAndParams

/-- Minimal admissible visibility `-(1 / (d - 1))` for a sharp meter in dimension `d`. -/
def m₁ (d : ℕ) : ℝ := -(1 / ((d : ℝ) - 1))

/-- Definitional expansion of `m₁`. -/
theorem m₁_def (d : ℕ) : m₁ d = -(1 / ((d : ℝ) - 1)) := by rfl

/-- Minimal admissible visibility `-(1 / (d ^ 2 - 1))` for depolarizing channels in dim `d`. -/
def m₂ (d : ℕ) : ℝ := -(1 / ((d : ℝ) ^ 2 - 1))

/-- Definitional expansion of `m₂`. -/
theorem m₂_def (d : ℕ) : m₂ d = -(1 / ((d : ℝ) ^ 2 - 1)) := by rfl

/-- For `2 ≤ d`, `m₁ d` is strictly negative. -/
theorem m₁_lt_zero {d : ℕ} (hd : 2 ≤ d) : m₁ d < 0 := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hden : 0 < (d : ℝ) - 1 := by linarith
  rw [m₁_def]; exact neg_lt_zero.mpr (by positivity)

/-- For `2 ≤ d`, `m₂ d` is strictly negative. -/
theorem m₂_lt_zero {d : ℕ} (hd : 2 ≤ d) : m₂ d < 0 := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hden : 0 < (d : ℝ) ^ 2 - 1 := by nlinarith
  rw [m₂_def]; exact neg_lt_zero.mpr (by positivity)

/-- For `2 ≤ d`, `m₁ d < m₂ d`. -/
theorem m₁_lt_m₂ {d : ℕ} (hd : 2 ≤ d) : m₁ d < m₂ d := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  rw [m₁_def, m₂_def, neg_lt_neg_iff]
  exact one_div_lt_one_div_of_lt (by linarith) (by nlinarith)

/-- For `2 ≤ d`, `m₁ d ≤ m₂ d`. -/
theorem m₁_le_m₂ {d : ℕ} (hd : 2 ≤ d) : m₁ d ≤ m₂ d := (m₁_lt_m₂ hd).le

/-- Clamped noise threshold `t_d` in the lower extended meter–channel compatibility boundary. -/
def tThresh (d : ℕ) (t : ℝ) : ℝ :=
  if 3 ≤ d ∧ t ≤ ((d : ℝ) - 2) / (2 * ((d : ℝ) - 1)) then ((d : ℝ) - 2) / (2 * ((d : ℝ) - 1))
  else t

/-- Definitional expansion of `tThresh`. -/
theorem tThresh_def (d : ℕ) (t : ℝ) : tThresh d t = if 3 ≤ d ∧
    t ≤ ((d : ℝ) - 2) / (2 * ((d : ℝ) - 1)) then ((d : ℝ) - 2) / (2 * ((d : ℝ) - 1)) else t :=
  by rfl

/-- In dimension `d = 2`, `tThresh 2 t = t` for every real `t`. -/
theorem tThresh_of_two (t : ℝ) : tThresh 2 t = t := by
  rw [tThresh_def, ite_eq_right_iff]; rintro ⟨h3, _⟩; omega

/-- For `3 ≤ d` and `t ≤ (d - 2) / (2 * (d - 1))`, `tThresh d t` clamps to
`(d - 2) / (2 * (d - 1))`. -/
theorem tThresh_of_le {d : ℕ} (hd : 3 ≤ d) {t : ℝ}
    (ht : t ≤ ((d : ℝ) - 2) / (2 * ((d : ℝ) - 1))) :
    tThresh d t = ((d : ℝ) - 2) / (2 * ((d : ℝ) - 1)) := by
  rw [tThresh_def, ite_eq_left_iff]; exact fun h ↦ (h ⟨hd, ht⟩).elim

/-- Above the threshold `(d - 2) / (2 * (d - 1))`, `tThresh d t = t`. -/
theorem tThresh_of_ge {d : ℕ} {t : ℝ} (ht : ((d : ℝ) - 2) / (2 * ((d : ℝ) - 1)) ≤ t) :
    tThresh d t = t := by
  rw [tThresh_def]; split_ifs with h
  · exact le_antisymm ht h.2
  · rfl

/-- Always `t ≤ tThresh d t`. -/
theorem le_tThresh (d : ℕ) (t : ℝ) : t ≤ tThresh d t := by
  rw [tThresh_def]; split_ifs with h
  · exact h.2
  · exact le_rfl

/-- For `2 ≤ d` and `t ≤ 1`, `tThresh d t ≤ 1`. -/
theorem tThresh_le_one {d : ℕ} (hd : 2 ≤ d) {t : ℝ} (ht : t ≤ 1) : tThresh d t ≤ 1 := by
  rw [tThresh_def]; split_ifs
  · have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
    rw [div_le_one (by linarith)]; linarith
  · exact ht

/-- For `3 ≤ d`, `((d : ℝ) - 2) / (2 * ((d : ℝ) - 1)) ≤ tThresh d t`. -/
theorem le_tThresh_of_three_le {d : ℕ} (hd : 3 ≤ d) (t : ℝ) :
    ((d : ℝ) - 2) / (2 * ((d : ℝ) - 1)) ≤ tThresh d t := by
  rw [tThresh_def]; split_ifs with h
  · exact le_rfl
  · push Not at h; exact (h hd).le

/-- Optimal joint-device parameter `a_k(r) = (√(r * (d ^ k - 1) + 1) - √(1 - r)) / √(d ^ k)`. -/
def paramA (k d : ℕ) (r : ℝ) : ℝ :=
  (Real.sqrt (r * ((d : ℝ) ^ k - 1) + 1) - Real.sqrt (1 - r)) / Real.sqrt ((d : ℝ) ^ k)

/-- Definitional expansion of `paramA`. -/
theorem paramA_def (k d : ℕ) (r : ℝ) : paramA k d r =
    (Real.sqrt (r * ((d : ℝ) ^ k - 1) + 1) - Real.sqrt (1 - r)) / Real.sqrt ((d : ℝ) ^ k) := by rfl

/-- Optimal joint-device parameter `b(r) = √(1 - r)`. -/
def paramB (r : ℝ) : ℝ := Real.sqrt (1 - r)

/-- Definitional expansion of `paramB`. -/
theorem paramB_def (r : ℝ) : paramB r = Real.sqrt (1 - r) := by rfl

/-- Symmetric noise parameter `(√(d ^ k) + 2) / (2 * (√(d ^ k) + 1))`. -/
def symmNoiseParam (k d : ℕ) : ℝ :=
  (Real.sqrt ((d : ℝ) ^ k) + 2) / (2 * (Real.sqrt ((d : ℝ) ^ k) + 1))

/-- Definitional expansion of `symmNoiseParam`. -/
theorem symmNoiseParam_def (k d : ℕ) : symmNoiseParam k d =
    (Real.sqrt ((d : ℝ) ^ k) + 2) / (2 * (Real.sqrt ((d : ℝ) ^ k) + 1)) := by rfl

/-- Lower admissible bound `s_min(t)` for meter visibility at channel visibility `t` in dim `d`. -/
def sMin (d : ℕ) (t : ℝ) : ℝ := -(2 / (d : ℝ) ^ 2) * (1 - tThresh d t +
  Real.sqrt ((1 - (d : ℝ) ^ 2) * (tThresh d t) ^ 2 + ((d : ℝ) ^ 2 - 2) * tThresh d t + 1))

/-- Definitional expansion of `sMin`. -/
theorem sMin_def (d : ℕ) (t : ℝ) : sMin d t = -(2 / (d : ℝ) ^ 2) * (1 - tThresh d t +
    Real.sqrt ((1 - (d : ℝ) ^ 2) * (tThresh d t) ^ 2 + ((d : ℝ) ^ 2 - 2) * tThresh d t + 1)) :=
  by rfl

/-- Upper admissible bound `s_max(t)` for meter visibility at channel visibility `t` in dim `d`. -/
def sMax (d : ℕ) (t : ℝ) : ℝ := (1 / (d : ℝ) ^ 2) * (((d : ℝ) ^ 2 - 2) * (1 - t) +
  2 * Real.sqrt ((1 - (d : ℝ) ^ 2) * t ^ 2 + ((d : ℝ) ^ 2 - 2) * t + 1))

/-- Definitional expansion of `sMax`. -/
theorem sMax_def (d : ℕ) (t : ℝ) : sMax d t = (1 / (d : ℝ) ^ 2) * (((d : ℝ) ^ 2 - 2) * (1 - t) +
    2 * Real.sqrt ((1 - (d : ℝ) ^ 2) * t ^ 2 + ((d : ℝ) ^ 2 - 2) * t + 1)) := by rfl

private lemma pow_ge_two_of_le {k d : ℕ} (hk : 1 ≤ k) (hd : 2 ≤ d) :
    (2 : ℝ) ≤ (d : ℝ) ^ k := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  calc (2 : ℝ) ≤ d := hd2
    _ = (d : ℝ) ^ 1 := (pow_one _).symm
    _ ≤ (d : ℝ) ^ k := pow_le_pow_right₀ (by linarith) hk

private lemma pow_sub_one_pos {k d : ℕ} (hk : 1 ≤ k) (hd : 2 ≤ d) :
    0 < (d : ℝ) ^ k - 1 := by linarith [pow_ge_two_of_le hk hd]

/-- Nonnegativity of both radicands in `paramA` and `paramB` on `[-(1 / (d ^ k - 1)), 1]`. -/
theorem radicands_nonneg {k d : ℕ} (hk : 1 ≤ k) (hd : 2 ≤ d) {r : ℝ}
    (hm : -(1 / ((d : ℝ) ^ k - 1)) ≤ r) (hr : r ≤ 1) :
    0 ≤ r * ((d : ℝ) ^ k - 1) + 1 ∧ 0 ≤ 1 - r := by
  have hD : 0 < (d : ℝ) ^ k - 1 := pow_sub_one_pos hk hd
  refine ⟨?_, sub_nonneg.mpr hr⟩
  have hmul : -1 ≤ r * ((d : ℝ) ^ k - 1) := by
    calc -1 = -(1 / ((d : ℝ) ^ k - 1)) * ((d : ℝ) ^ k - 1) := by field_simp [hD.ne']
      _ ≤ r * ((d : ℝ) ^ k - 1) := mul_le_mul_of_nonneg_right hm hD.le
  linarith

/-- Factorization `(1 - d ^ k) * t ^ 2 + (d ^ k - 2) * t + 1 = (1 - t) * (t * (d ^ k - 1) + 1)`.
-/
theorem radicand_factor (k d : ℕ) (t : ℝ) :
    (1 - (d : ℝ) ^ k) * t ^ 2 + ((d : ℝ) ^ k - 2) * t + 1 =
      (1 - t) * (t * ((d : ℝ) ^ k - 1) + 1) := by ring

/-- Nonnegativity of `(1 - d ^ k) * t ^ 2 + (d ^ k - 2) * t + 1` on `[-(1 / (d ^ k - 1)), 1]`.
-/
theorem radicand_nonneg {k d : ℕ} (hk : 1 ≤ k) (hd : 2 ≤ d) {t : ℝ}
    (hm : -(1 / ((d : ℝ) ^ k - 1)) ≤ t) (ht : t ≤ 1) :
    0 ≤ (1 - (d : ℝ) ^ k) * t ^ 2 + ((d : ℝ) ^ k - 2) * t + 1 := by
  rw [radicand_factor]; obtain ⟨h1, h2⟩ := radicands_nonneg hk hd hm ht; exact mul_nonneg h2 h1

/-- Product splitting of `Real.sqrt ((1 - d ^ k) * t ^ 2 + (d ^ k - 2) * t + 1)` for `t ≤ 1`. -/
theorem sqrt_radicand_eq (k d : ℕ) {t : ℝ} (ht : t ≤ 1) :
    Real.sqrt ((1 - (d : ℝ) ^ k) * t ^ 2 + ((d : ℝ) ^ k - 2) * t + 1) =
      Real.sqrt (1 - t) * Real.sqrt (t * ((d : ℝ) ^ k - 1) + 1) := by
  rw [radicand_factor, Real.sqrt_mul (sub_nonneg.mpr ht)]

/-- Fundamental ellipse identity `a_k(r) ^ 2 + b(r) ^ 2 + (2 / √(d ^ k)) * a_k(r) * b(r) = 1`
for `r ∈ [-(1 / (d ^ k - 1)), 1]`. -/
theorem paramA_sq_add_paramB_sq_add {k d : ℕ} (hk : 1 ≤ k) (hd : 2 ≤ d) {r : ℝ}
    (hm : -(1 / ((d : ℝ) ^ k - 1)) ≤ r) (hr : r ≤ 1) :
    paramA k d r ^ 2 + paramB r ^ 2 +
        (2 / Real.sqrt ((d : ℝ) ^ k)) * paramA k d r * paramB r = 1 := by
  obtain ⟨hu, hv⟩ := radicands_nonneg hk hd hm hr
  have hD : 0 < (d : ℝ) ^ k := by linarith [pow_ge_two_of_le hk hd]
  have hsD : Real.sqrt ((d : ℝ) ^ k) ≠ 0 := (Real.sqrt_pos.mpr hD).ne'
  rw [paramA_def, paramB_def]
  set u := Real.sqrt (r * ((d : ℝ) ^ k - 1) + 1); set v := Real.sqrt (1 - r)
  set s := Real.sqrt ((d : ℝ) ^ k)
  have hu2 : u ^ 2 = r * ((d : ℝ) ^ k - 1) + 1 := Real.sq_sqrt hu
  have hv2 : v ^ 2 = 1 - r := Real.sq_sqrt hv
  have hs2 : s ^ 2 = (d : ℝ) ^ k := Real.sq_sqrt hD.le
  field_simp [hsD]; ring_nf; rw [hs2, hu2, hv2]; ring

/-- `paramB r` is always nonnegative. -/
theorem paramB_nonneg (r : ℝ) : 0 ≤ paramB r := Real.sqrt_nonneg _

/-- For `r ≤ 1`, `paramB r ^ 2 = 1 - r`. -/
theorem paramB_sq {r : ℝ} (hr : r ≤ 1) : paramB r ^ 2 = 1 - r := Real.sq_sqrt (sub_nonneg.mpr hr)

/-- For `r ≤ 1`, `1 - paramB r ^ 2 = r`. -/
theorem one_sub_paramB_sq {r : ℝ} (hr : r ≤ 1) : 1 - paramB r ^ 2 = r := by rw [paramB_sq hr]; ring

/-- `1 ≤ paramB r ↔ r ≤ 0`. -/
theorem one_le_paramB_iff (r : ℝ) : 1 ≤ paramB r ↔ r ≤ 0 := by
  rw [paramB_def, Real.le_sqrt' one_pos]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- On `[-(1 / (d ^ k - 1)), 1]`, `0 ≤ paramA k d r ↔ 0 ≤ r`. -/
theorem paramA_nonneg_iff {k d : ℕ} (hk : 1 ≤ k) (hd : 2 ≤ d) {r : ℝ}
    (hm : -(1 / ((d : ℝ) ^ k - 1)) ≤ r) (hr : r ≤ 1) : 0 ≤ paramA k d r ↔ 0 ≤ r := by
  obtain ⟨hu, _⟩ := radicands_nonneg hk hd hm hr
  have hD2 : (2 : ℝ) ≤ (d : ℝ) ^ k := pow_ge_two_of_le hk hd
  have hsD : 0 < Real.sqrt ((d : ℝ) ^ k) := Real.sqrt_pos.mpr (by linarith)
  rw [paramA_def]
  have hdiv : 0 ≤ (Real.sqrt (r * ((d : ℝ) ^ k - 1) + 1) - Real.sqrt (1 - r)) /
        Real.sqrt ((d : ℝ) ^ k) ↔
      0 ≤ Real.sqrt (r * ((d : ℝ) ^ k - 1) + 1) - Real.sqrt (1 - r) :=
    ⟨fun h ↦ by simpa [div_mul_cancel₀ _ hsD.ne'] using mul_nonneg h hsD.le,
     fun h ↦ div_nonneg h hsD.le⟩
  rw [hdiv, sub_nonneg, Real.sqrt_le_sqrt_iff hu]
  exact ⟨fun h ↦ by nlinarith, fun hr0 ↦ by nlinarith⟩

/-- On `[-(1 / (d ^ k - 1)), 1]`, `paramA k d r < 0 ↔ r < 0`. -/
theorem paramA_lt_zero_iff {k d : ℕ} (hk : 1 ≤ k) (hd : 2 ≤ d) {r : ℝ}
    (hm : -(1 / ((d : ℝ) ^ k - 1)) ≤ r) (hr : r ≤ 1) : paramA k d r < 0 ↔ r < 0 := by
  rw [← not_le, ← not_le, paramA_nonneg_iff hk hd hm hr]

/-- Closed-form expression for `paramA k d r + (1 / √(d ^ k)) * paramB r`. -/
theorem paramA_add_inv_sqrt_mul_paramB_eq (k d : ℕ) (r : ℝ) :
    paramA k d r + (1 / Real.sqrt ((d : ℝ) ^ k)) * paramB r =
      Real.sqrt (r * ((d : ℝ) ^ k - 1) + 1) / Real.sqrt ((d : ℝ) ^ k) := by
  rw [paramA_def, paramB_def]; ring

/-- `0 ≤ paramA k d r + (1 / √(d ^ k)) * paramB r` for all `k`, `d`, `r`. -/
theorem paramA_add_inv_sqrt_mul_paramB_nonneg (k d : ℕ) (r : ℝ) :
    0 ≤ paramA k d r + (1 / Real.sqrt ((d : ℝ) ^ k)) * paramB r := by
  rw [paramA_add_inv_sqrt_mul_paramB_eq]; exact div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

/-- On `[-(1 / (d ^ k - 1)), 1]`, `-1 ≤ paramA k d r` and `paramA k d r ≤ 1`. -/
theorem neg_one_le_paramA_and_le_one {k d : ℕ} (hk : 1 ≤ k) (hd : 2 ≤ d) {r : ℝ}
    (hm : -(1 / ((d : ℝ) ^ k - 1)) ≤ r) (hr : r ≤ 1) : -1 ≤ paramA k d r ∧ paramA k d r ≤ 1 := by
  obtain ⟨_, _⟩ := radicands_nonneg hk hd hm hr
  have hD2 : (2 : ℝ) ≤ (d : ℝ) ^ k := pow_ge_two_of_le hk hd
  have hsD : 0 < Real.sqrt ((d : ℝ) ^ k) := Real.sqrt_pos.mpr (by linarith)
  have hu_le : Real.sqrt (r * ((d : ℝ) ^ k - 1) + 1) ≤ Real.sqrt ((d : ℝ) ^ k) :=
    Real.sqrt_le_sqrt (by nlinarith)
  have hv_le : Real.sqrt (1 - r) ≤ Real.sqrt ((d : ℝ) ^ k) := by
    apply Real.sqrt_le_sqrt
    have hdiv : 1 / ((d : ℝ) ^ k - 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by linarith)
    linarith
  have hu0 : 0 ≤ Real.sqrt (r * ((d : ℝ) ^ k - 1) + 1) := Real.sqrt_nonneg _
  have hv0 : 0 ≤ Real.sqrt (1 - r) := Real.sqrt_nonneg _
  rw [paramA_def]
  exact ⟨(le_div_iff₀ hsD).mpr (by linarith), (div_le_iff₀ hsD).mpr (by linarith)⟩

/-- On `[-(1 / (d ^ k - 1)), 1]`, `paramA k d r ^ 2 ≤ 1`. -/
theorem paramA_sq_le_one {k d : ℕ} (hk : 1 ≤ k) (hd : 2 ≤ d) {r : ℝ}
    (hm : -(1 / ((d : ℝ) ^ k - 1)) ≤ r) (hr : r ≤ 1) : paramA k d r ^ 2 ≤ 1 := by
  obtain ⟨hl, hu⟩ := neg_one_le_paramA_and_le_one hk hd hm hr; nlinarith

/-- General identity for `1 - paramA k d t ^ 2` on `[-(1 / (d ^ k - 1)), 1]`. -/
theorem one_sub_paramA_sq_eq {k d : ℕ} (hk : 1 ≤ k) (hd : 2 ≤ d) {t : ℝ}
    (hm : -(1 / ((d : ℝ) ^ k - 1)) ≤ t) (ht : t ≤ 1) :
    1 - paramA k d t ^ 2 = (1 / (d : ℝ) ^ k) * (((d : ℝ) ^ k - 2) * (1 - t) +
      2 * Real.sqrt ((1 - (d : ℝ) ^ k) * t ^ 2 + ((d : ℝ) ^ k - 2) * t + 1)) := by
  obtain ⟨hu, hv⟩ := radicands_nonneg hk hd hm ht
  have hD : 0 < (d : ℝ) ^ k := by linarith [pow_ge_two_of_le hk hd]
  have hsD : Real.sqrt ((d : ℝ) ^ k) ≠ 0 := (Real.sqrt_pos.mpr hD).ne'
  rw [paramA_def, sqrt_radicand_eq k d ht]
  set u := Real.sqrt (t * ((d : ℝ) ^ k - 1) + 1); set v := Real.sqrt (1 - t)
  set s := Real.sqrt ((d : ℝ) ^ k); set D : ℝ := (d : ℝ) ^ k
  have hu2 : u ^ 2 = t * (D - 1) + 1 := Real.sq_sqrt hu
  have hv2 : v ^ 2 = 1 - t := Real.sq_sqrt hv
  have hs2 : s ^ 2 = D := Real.sq_sqrt hD.le
  change 1 - ((u - v) / s) ^ 2 = 1 / D * ((D - 2) * (1 - t) + 2 * (v * u))
  field_simp [hsD, hD.ne']; ring_nf; rw [hs2, hu2, hv2]; ring

/-- For `2 ≤ d` and `m₂ d ≤ t ≤ 1`, `1 - paramA 2 d t ^ 2 = sMax d t`. -/
theorem one_sub_paramA_sq_eq_sMax {d : ℕ} (hd : 2 ≤ d) {t : ℝ} (hm : m₂ d ≤ t) (ht : t ≤ 1) :
    1 - paramA 2 d t ^ 2 = sMax d t := by
  rw [one_sub_paramA_sq_eq (by decide : 1 ≤ 2) hd (by simpa [m₂_def] using hm) ht, sMax_def]

/-- When `tThresh d t = t` (and `2 ≤ d`, `m₂ d ≤ t ≤ 1`),
`-(2 / d) * paramB t * (paramA 2 d t + (2 / d) * paramB t) = sMin d t`. -/
theorem neg_two_div_mul_paramB_mul_eq_sMin {d : ℕ} (hd : 2 ≤ d) {t : ℝ} (hm : m₂ d ≤ t)
    (ht : t ≤ 1) (hth : tThresh d t = t) :
    -(2 / (d : ℝ)) * paramB t * (paramA 2 d t + (2 / (d : ℝ)) * paramB t) = sMin d t := by
  have hm' : -(1 / ((d : ℝ) ^ 2 - 1)) ≤ t := by simpa [m₂_def] using hm
  obtain ⟨_, hv⟩ := radicands_nonneg (by decide : 1 ≤ 2) hd hm' ht
  have hd_pos : (0 : ℝ) < d := by positivity
  rw [sMin_def, hth, sqrt_radicand_eq 2 d ht, paramA_def, paramB_def,
    show ((d : ℝ) ^ (2 : ℕ)) = (d : ℝ) ^ 2 by ring, Real.sqrt_sq hd_pos.le]
  set u := Real.sqrt (t * ((d : ℝ) ^ 2 - 1) + 1); set v := Real.sqrt (1 - t)
  have hv2 : v ^ 2 = 1 - t := Real.sq_sqrt hv
  field_simp [hd_pos.ne']; rw [← hv2]; ring

/-- Expression for `sMax d t` in terms of `paramA 2 d t` and `paramB t`. -/
theorem sMax_eq_div_add_sq {d : ℕ} (hd : 2 ≤ d) {t : ℝ} (hm : m₂ d ≤ t) (ht : t ≤ 1) :
    sMax d t = (1 / ((d : ℝ) - 1)) *
      ((paramA 2 d t + paramB t) ^ 2 + ((d : ℝ) - 1) * paramB t ^ 2 - 1) := by
  have hm' : -(1 / ((d : ℝ) ^ 2 - 1)) ≤ t := by simpa [m₂_def] using hm
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd_pos : (0 : ℝ) < d := by linarith
  have hd1 : (d : ℝ) - 1 ≠ 0 := by linarith
  have hell := paramA_sq_add_paramB_sq_add (by decide : 1 ≤ 2) hd hm' ht
  rw [show ((d : ℝ) ^ (2 : ℕ)) = (d : ℝ) ^ 2 by ring, Real.sqrt_sq hd_pos.le] at hell
  rw [← one_sub_paramA_sq_eq_sMax hd hm ht]
  have halg : (paramA 2 d t + paramB t) ^ 2 + ((d : ℝ) - 1) * paramB t ^ 2 -
      (paramA 2 d t ^ 2 + paramB t ^ 2 + 2 / (d : ℝ) * paramA 2 d t * paramB t) =
      ((d : ℝ) - 1) * (1 - paramA 2 d t ^ 2) + ((d : ℝ) - 1) * ((paramA 2 d t ^ 2 +
        paramB t ^ 2 + 2 / (d : ℝ) * paramA 2 d t * paramB t) - 1) := by
    field_simp [hd_pos.ne']; ring
  rw [hell] at halg
  have hgoal : (paramA 2 d t + paramB t) ^ 2 + ((d : ℝ) - 1) * paramB t ^ 2 - 1 =
      ((d : ℝ) - 1) * (1 - paramA 2 d t ^ 2) := by linarith
  rw [hgoal]; field_simp [hd1]

/-- Expression for `sMin d t` in terms of `paramA 2 d t` and `paramB t` when `tThresh d t = t`.
-/
theorem sMin_eq_div_sub_sq {d : ℕ} (hd : 2 ≤ d) {t : ℝ} (hm : m₂ d ≤ t) (ht : t ≤ 1)
    (hth : tThresh d t = t) : sMin d t = (1 / ((d : ℝ) - 1)) *
      ((paramA 2 d t + (1 / (d : ℝ)) * paramB t - ((d : ℝ) - 1) / (d : ℝ) * paramB t) ^ 2 - 1) := by
  have hm' : -(1 / ((d : ℝ) ^ 2 - 1)) ≤ t := by simpa [m₂_def] using hm
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd_pos : (0 : ℝ) < d := by linarith
  have hd1 : (d : ℝ) - 1 ≠ 0 := by linarith
  have hell := paramA_sq_add_paramB_sq_add (by decide : 1 ≤ 2) hd hm' ht
  rw [show ((d : ℝ) ^ (2 : ℕ)) = (d : ℝ) ^ 2 by ring, Real.sqrt_sq hd_pos.le] at hell
  rw [← neg_two_div_mul_paramB_mul_eq_sMin hd hm ht hth]
  have halg : (paramA 2 d t + 1 / (d : ℝ) * paramB t - ((d : ℝ) - 1) / (d : ℝ) * paramB t) ^ 2 -
      (paramA 2 d t ^ 2 + paramB t ^ 2 + 2 / (d : ℝ) * paramA 2 d t * paramB t) =
      ((d : ℝ) - 1) * (-(2 / (d : ℝ)) * paramB t * (paramA 2 d t + 2 / (d : ℝ) * paramB t)) := by
    field_simp [hd_pos.ne']; ring
  rw [hell] at halg; rw [halg]; field_simp [hd1]

/-- In dimension `2`, `sMin 2 t = -sMax 2 t` for all `t : ℝ`. -/
theorem sMin_of_two (t : ℝ) : sMin 2 t = -sMax 2 t := by
  rw [sMin_def, sMax_def, tThresh_of_two]; norm_num; ring

/-- For `3 ≤ d` and `t ≤ (d - 2) / (2 * (d - 1))`, `sMin d t = m₁ d`. -/
theorem sMin_of_le {d : ℕ} (hd : 3 ≤ d) {t : ℝ} (ht : t ≤ ((d : ℝ) - 2) / (2 * ((d : ℝ) - 1))) :
    sMin d t = m₁ d := by
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (d : ℝ) ≠ 0 := by linarith
  have hd1 : (d : ℝ) - 1 ≠ 0 := by linarith
  rw [sMin_def, tThresh_of_le hd ht, m₁_def]
  set u := ((d : ℝ) - 2) / (2 * ((d : ℝ) - 1))
  have hrad : (1 - (d : ℝ) ^ 2) * u ^ 2 + ((d : ℝ) ^ 2 - 2) * u + 1 = ((d : ℝ) / 2) ^ 2 := by
    dsimp only [u]; field_simp [hd1]; ring
  rw [hrad, Real.sqrt_sq (by linarith)]; dsimp only [u]; field_simp [hd0, hd1]; ring

/-- For `2 ≤ d` and `t ≤ 1`, `sMin d t ≤ 0`. -/
theorem sMin_nonpos {d : ℕ} (hd : 2 ≤ d) {t : ℝ} (ht : t ≤ 1) : sMin d t ≤ 0 := by
  rw [sMin_def]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity))
    (add_nonneg (sub_nonneg.mpr (tThresh_le_one hd ht)) (Real.sqrt_nonneg _))

/-- For `2 ≤ d` and `m₂ d ≤ t ≤ 1`, `0 ≤ sMax d t`. -/
theorem sMax_nonneg {d : ℕ} (hd : 2 ≤ d) {t : ℝ} (hm : m₂ d ≤ t) (ht : t ≤ 1) : 0 ≤ sMax d t := by
  rw [← one_sub_paramA_sq_eq_sMax hd hm ht]
  exact sub_nonneg.mpr (paramA_sq_le_one (by decide : 1 ≤ 2) hd (by simpa [m₂_def] using hm) ht)

/-- For `2 ≤ d` and `m₂ d ≤ t ≤ 1`, `sMin d t ≤ sMax d t`. -/
theorem sMin_le_sMax {d : ℕ} (hd : 2 ≤ d) {t : ℝ} (hm : m₂ d ≤ t) (ht : t ≤ 1) :
    sMin d t ≤ sMax d t := (sMin_nonpos hd ht).trans (sMax_nonneg hd hm ht)

/-- For `2 ≤ d` and `m₂ d ≤ t ≤ 1`, `sMin d t ∈ [m₁ d, 1]`. -/
theorem sMin_mem_admissible {d : ℕ} (hd : 2 ≤ d) {t : ℝ} (hm : m₂ d ≤ t) (ht : t ≤ 1) :
    m₁ d ≤ sMin d t ∧ sMin d t ≤ 1 := by
  refine ⟨?_, (sMin_nonpos hd ht).trans zero_le_one⟩
  rcases Nat.eq_or_lt_of_le hd with rfl | hd3
  · rw [sMin_of_two, m₁_def]
    have hmax1 : sMax 2 t ≤ 1 := by
      rw [← one_sub_paramA_sq_eq_sMax (by decide) hm ht]; linarith [sq_nonneg (paramA 2 2 t)]
    norm_num at *; linarith
  · by_cases hle : t ≤ ((d : ℝ) - 2) / (2 * ((d : ℝ) - 1))
    · rw [sMin_of_le hd3 hle]
    · push Not at hle
      have hth := tThresh_of_ge hle.le
      have hd3' : (3 : ℝ) ≤ d := by exact_mod_cast hd3
      have hd0 : (d : ℝ) ≠ 0 := by linarith
      have hd1 : (d : ℝ) - 1 ≠ 0 := by linarith
      have hbound : Real.sqrt ((1 - (d : ℝ) ^ 2) * t ^ 2 + ((d : ℝ) ^ 2 - 2) * t + 1) ≤
          (d : ℝ) ^ 2 / (2 * ((d : ℝ) - 1)) - (1 - t) := by
        refine Real.sqrt_le_iff.mpr ⟨?_, ?_⟩
        · have hsub : (d : ℝ) ^ 2 / (2 * ((d : ℝ) - 1)) -
              (1 - ((d : ℝ) - 2) / (2 * ((d : ℝ) - 1))) =
              ((d : ℝ) ^ 2 - (d : ℝ)) / (2 * ((d : ℝ) - 1)) := by field_simp [hd1]; ring
          have hpos : 0 ≤ ((d : ℝ) ^ 2 - (d : ℝ)) / (2 * ((d : ℝ) - 1)) :=
            div_nonneg (by nlinarith) (by linarith)
          linarith
        · have hdiff : ((d : ℝ) ^ 2 / (2 * ((d : ℝ) - 1)) - (1 - t)) ^ 2 -
              ((1 - (d : ℝ) ^ 2) * t ^ 2 + ((d : ℝ) ^ 2 - 2) * t + 1) =
              (d : ℝ) ^ 2 * (t - ((d : ℝ) - 2) / (2 * ((d : ℝ) - 1))) ^ 2 := by
            field_simp [hd1]; ring
          nlinarith [sq_nonneg (t - ((d : ℝ) - 2) / (2 * ((d : ℝ) - 1)))]
      rw [sMin_def, hth, m₁_def]
      have hmul : -(2 / (d : ℝ) ^ 2) * ((d : ℝ) ^ 2 / (2 * ((d : ℝ) - 1))) = -(1 / ((d : ℝ) - 1)) :=
        by field_simp [hd0, hd1]
      rw [← hmul]; exact mul_le_mul_of_nonpos_left (by linarith) (neg_nonpos.mpr (by positivity))

/-- For `2 ≤ d` and `m₂ d ≤ t ≤ 1`, `sMax d t ∈ [m₁ d, 1]`. -/
theorem sMax_mem_admissible {d : ℕ} (hd : 2 ≤ d) {t : ℝ} (hm : m₂ d ≤ t) (ht : t ≤ 1) :
    m₁ d ≤ sMax d t ∧ sMax d t ≤ 1 := by
  refine ⟨(m₁_lt_zero hd).le.trans (sMax_nonneg hd hm ht), ?_⟩
  rw [← one_sub_paramA_sq_eq_sMax hd hm ht]; linarith [sq_nonneg (paramA 2 d t)]

end ThresholdsAndParams

/-! ### 2. Optimal Curve Equivalences and Boundary Ellipses -/

section CurveEquivalences

/-- For `s ∈ [0, 1]` and `t ≤ 1`, `paramA k d s = paramB t` holds iff
`s + t - 1 = (2 / √(d ^ k)) * √((1 - s) * (1 - t))`. -/
theorem paramA_eq_paramB_iff {k d : ℕ} (hk : 1 ≤ k) (hd : 2 ≤ d) {s t : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (ht1 : t ≤ 1) :
    paramA k d s = paramB t ↔
      s + t - 1 = (2 / Real.sqrt ((d : ℝ) ^ k)) * Real.sqrt ((1 - s) * (1 - t)) := by
  have hD : 0 < (d : ℝ) ^ k := by linarith [pow_ge_two_of_le hk hd]
  have hsD_pos : 0 < Real.sqrt ((d : ℝ) ^ k) := Real.sqrt_pos.mpr hD
  have hsD : Real.sqrt ((d : ℝ) ^ k) ≠ 0 := hsD_pos.ne'
  have hdiv0 : 0 ≤ 1 / ((d : ℝ) ^ k - 1) := div_nonneg zero_le_one (pow_sub_one_pos hk hd).le
  have hus : 0 ≤ s * ((d : ℝ) ^ k - 1) + 1 := (radicands_nonneg hk hd (by linarith) hs1).1
  have hvs : 0 ≤ 1 - s := sub_nonneg.mpr hs1
  have hvt : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  set u := Real.sqrt (s * ((d : ℝ) ^ k - 1) + 1); set v := Real.sqrt (1 - s)
  set w := Real.sqrt (1 - t); set Dsqrt := Real.sqrt ((d : ℝ) ^ k)
  have hu2 : u ^ 2 = s * ((d : ℝ) ^ k - 1) + 1 := Real.sq_sqrt hus
  have hv2 : v ^ 2 = 1 - s := Real.sq_sqrt hvs
  have hw2 : w ^ 2 = 1 - t := Real.sq_sqrt hvt
  have hD2 : Dsqrt ^ 2 = (d : ℝ) ^ k := Real.sq_sqrt hD.le
  rw [paramA_def, paramB_def, Real.sqrt_mul hvs]
  change (u - v) / Dsqrt = w ↔ s + t - 1 = 2 / Dsqrt * (v * w)
  have h1 : (u - v) / Dsqrt = w ↔ u = v + Dsqrt * w := by
    rw [div_eq_iff hsD, mul_comm w Dsqrt, sub_eq_iff_eq_add']
  have h2 : u = v + Dsqrt * w ↔ u ^ 2 = (v + Dsqrt * w) ^ 2 := by
    refine ⟨fun h ↦ by rw [h], fun h ↦ ?_⟩
    have hu0 : 0 ≤ u := Real.sqrt_nonneg _
    have hrhs : 0 ≤ v + Dsqrt * w :=
      add_nonneg (Real.sqrt_nonneg _) (mul_nonneg hsD_pos.le (Real.sqrt_nonneg _))
    nlinarith
  have h2d : (d : ℝ) ^ k * (2 / Dsqrt * (v * w)) = 2 * Dsqrt * (v * w) := by
    rw [← hD2]; field_simp [hsD]
  have hvw_sq : (v + Dsqrt * w) ^ 2 = (1 - s) + (d : ℝ) ^ k * (1 - t) + 2 * Dsqrt * (v * w) := by
    rw [add_sq, mul_pow, hv2, hw2, hD2]; ring
  have hdiff :
      (u ^ 2 - (v + Dsqrt * w) ^ 2) - ((d : ℝ) ^ k * (s + t - 1) - 2 * Dsqrt * (v * w)) = 0 := by
    rw [hu2, hvw_sq]; ring
  rw [h1, h2]
  constructor
  · intro h
    have h0 : (d : ℝ) ^ k * (s + t - 1 - 2 / Dsqrt * (v * w)) = 0 := by
      rw [mul_sub, h2d]; linarith [sub_eq_zero.mpr h]
    exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hD.ne')
  · intro h
    have h0 : (d : ℝ) ^ k * (s + t - 1) - 2 * Dsqrt * (v * w) = 0 := by
      rw [← h2d, ← mul_sub, sub_eq_zero.mpr h, mul_zero]
    exact sub_eq_zero.mp (by linarith)

/-- Symmetry of `paramA k d s = paramB t` on `[0, 1]`. -/
theorem paramA_eq_paramB_iff_symm {k d : ℕ} (hk : 1 ≤ k) (hd : 2 ≤ d) {s t : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    paramA k d s = paramB t ↔ paramA k d t = paramB s := by
  rw [paramA_eq_paramB_iff hk hd hs0 hs1 ht1, paramA_eq_paramB_iff hk hd ht0 ht1 hs1,
    add_comm s t, mul_comm (1 - s) (1 - t)]

/-- `symmNoiseParam k d` lies in `[0, 1]` for all `k` and `d`. -/
theorem symmNoiseParam_mem_Icc (k d : ℕ) :
    0 ≤ symmNoiseParam k d ∧ symmNoiseParam k d ≤ 1 := by
  have hsD : 0 ≤ Real.sqrt ((d : ℝ) ^ k) := Real.sqrt_nonneg _
  rw [symmNoiseParam_def]
  exact ⟨by positivity, (div_le_one (by positivity)).mpr (by linarith)⟩

/-- Symmetric fixed-point characterization: on `[-(1 / (d ^ k - 1)), 1]`,
`paramA k d s = paramB s ↔ s = symmNoiseParam k d`. -/
theorem paramA_eq_paramB_symm_iff {k d : ℕ} (hk : 1 ≤ k) (hd : 2 ≤ d) {s : ℝ}
    (hm : -(1 / ((d : ℝ) ^ k - 1)) ≤ s) (hs1 : s ≤ 1) :
    paramA k d s = paramB s ↔ s = symmNoiseParam k d := by
  by_cases hs0 : 0 ≤ s
  · rw [paramA_eq_paramB_iff hk hd hs0 hs1 hs1]
    have hD : 0 < (d : ℝ) ^ k := by linarith [pow_ge_two_of_le hk hd]
    have hsD_pos : 0 < Real.sqrt ((d : ℝ) ^ k) := Real.sqrt_pos.mpr hD
    have hsD : Real.sqrt ((d : ℝ) ^ k) ≠ 0 := hsD_pos.ne'
    rw [← sq (1 - s), Real.sqrt_sq (sub_nonneg.mpr hs1), symmNoiseParam_def]
    constructor
    · intro h
      have hmul := congrArg (· * Real.sqrt ((d : ℝ) ^ k)) h
      field_simp [hsD] at hmul
      exact eq_div_of_mul_eq (by positivity) (by linarith)
    · intro h; rw [h]; field_simp [hsD]; ring
  · push Not at hs0
    have hlt : paramA k d s < 0 := (paramA_lt_zero_iff hk hd hm hs1).mpr hs0
    exact ⟨fun h ↦ absurd (h ▸ hlt) (not_lt_of_ge (paramB_nonneg s)),
      fun h ↦ absurd (h ▸ hs0) (not_lt_of_ge (symmNoiseParam_mem_Icc k d).1)⟩

/-- Extended boundary curve equivalence: for `s, t ∈ [-(1 / (d ^ k - 1)), 1]`,
`|paramA k d (min s t)| = paramB (max s t)` holds iff equality holds in the extended
compatibility inequality. -/
theorem abs_paramA_min_eq_paramB_max_iff {k d : ℕ} (hk : 1 ≤ k) (hd : 2 ≤ d) {s t : ℝ}
    (hms : -(1 / ((d : ℝ) ^ k - 1)) ≤ s) (hs1 : s ≤ 1)
    (hmt : -(1 / ((d : ℝ) ^ k - 1)) ≤ t) (ht1 : t ≤ 1) :
    |paramA k d (min s t)| = paramB (max s t) ↔
      s + t - 1 = (2 / (d : ℝ) ^ k) * (min s t - 1 +
        Real.sqrt ((min s t) ^ 2 * (1 - (d : ℝ) ^ k) + min s t * ((d : ℝ) ^ k - 2) + 1)) := by
  have hsub := one_sub_paramA_sq_eq hk hd (le_min hms hmt) (min_le_of_left_le hs1)
  have hsum : min s t + max s t = s + t := min_add_max s t
  have hD : (d : ℝ) ^ k ≠ 0 := by linarith [pow_ge_two_of_le hk hd]
  have hsq : |paramA k d (min s t)| = paramB (max s t) ↔
      paramA k d (min s t) ^ 2 = paramB (max s t) ^ 2 := by
    rw [← sq_abs (paramA k d (min s t)), sq_eq_sq₀ (abs_nonneg _) (paramB_nonneg _)]
  rw [hsq, paramB_sq (max_le hs1 ht1),
    show (min s t) ^ 2 * (1 - (d : ℝ) ^ k) + min s t * ((d : ℝ) ^ k - 2) + 1 =
      (1 - (d : ℝ) ^ k) * (min s t) ^ 2 + ((d : ℝ) ^ k - 2) * min s t + 1 by ring]
  set R := Real.sqrt ((1 - (d : ℝ) ^ k) * (min s t) ^ 2 + ((d : ℝ) ^ k - 2) * min s t + 1)
  have hzero : (max s t - (1 - paramA k d (min s t) ^ 2)) -
      (s + t - 1 - 2 / (d : ℝ) ^ k * (min s t - 1 + R)) = 0 := by
    rw [hsub, ← hsum]; field_simp [hD]; ring
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Negative-branch boundary implication: if `-paramA k d (min s t) = paramB (max s t)`, then
`paramA k d (max s t) + (2 / √(d ^ k)) * paramB (max s t) = paramB (min s t)`. -/
theorem neg_paramA_min_eq_paramB_max_imp {k d : ℕ} (hk : 1 ≤ k) (hd : 2 ≤ d) {s t : ℝ}
    (hms : -(1 / ((d : ℝ) ^ k - 1)) ≤ s) (hs1 : s ≤ 1)
    (hmt : -(1 / ((d : ℝ) ^ k - 1)) ≤ t) (ht1 : t ≤ 1)
    (heq : -paramA k d (min s t) = paramB (max s t)) :
    paramA k d (max s t) + (2 / Real.sqrt ((d : ℝ) ^ k)) * paramB (max s t) =
      paramB (min s t) := by
  set x := min s t; set y := max s t
  have hmx : -(1 / ((d : ℝ) ^ k - 1)) ≤ x := le_min hms hmt
  have hx1 : x ≤ 1 := min_le_of_left_le hs1
  have hy1 : y ≤ 1 := max_le hs1 ht1
  have hD : 0 < (d : ℝ) ^ k := by linarith [pow_ge_two_of_le hk hd]
  have hsD_pos : 0 < Real.sqrt ((d : ℝ) ^ k) := Real.sqrt_pos.mpr hD
  have hsD : Real.sqrt ((d : ℝ) ^ k) ≠ 0 := hsD_pos.ne'
  have hs2 : Real.sqrt ((d : ℝ) ^ k) ^ 2 = (d : ℝ) ^ k := Real.sq_sqrt hD.le
  obtain ⟨_, _⟩ := radicands_nonneg hk hd hmx hx1
  have hy_eq : y = 1 - paramA k d x ^ 2 := by
    have hsq : paramA k d x ^ 2 = paramB y ^ 2 := by rw [← heq]; ring
    rw [paramB_sq hy1] at hsq; linarith
  have h2ab : (2 / Real.sqrt ((d : ℝ) ^ k)) * (d : ℝ) ^ k = 2 * Real.sqrt ((d : ℝ) ^ k) := by
    nth_rw 2 [← hs2]; field_simp [hsD]
  have hmul : (paramA k d x ^ 2 + paramB x ^ 2) * (d : ℝ) ^ k +
      2 * Real.sqrt ((d : ℝ) ^ k) * paramA k d x * paramB x = (d : ℝ) ^ k := by
    have h1 := congrArg (· * (d : ℝ) ^ k) (paramA_sq_add_paramB_sq_add hk hd hmx hx1)
    calc (paramA k d x ^ 2 + paramB x ^ 2) * (d : ℝ) ^ k +
          2 * Real.sqrt ((d : ℝ) ^ k) * paramA k d x * paramB x
        = (paramA k d x ^ 2 + paramB x ^ 2) * (d : ℝ) ^ k +
            ((2 / Real.sqrt ((d : ℝ) ^ k)) * (d : ℝ) ^ k) * (paramA k d x * paramB x) := by
          rw [h2ab]; ring
      _ = (paramA k d x ^ 2 + paramB x ^ 2 +
            (2 / Real.sqrt ((d : ℝ) ^ k)) * paramA k d x * paramB x) * (d : ℝ) ^ k := by ring
      _ = (d : ℝ) ^ k := by rw [h1, one_mul]
  have hy_rad :
      y * ((d : ℝ) ^ k - 1) + 1 = (paramA k d x + Real.sqrt ((d : ℝ) ^ k) * paramB x) ^ 2 := by
    rw [hy_eq, add_sq, mul_pow, hs2]; linarith
  have hnonneg : 0 ≤ paramA k d x + Real.sqrt ((d : ℝ) ^ k) * paramB x := by
    rw [paramA_def, paramB_def]
    have hrew : (Real.sqrt (x * ((d : ℝ) ^ k - 1) + 1) - Real.sqrt (1 - x)) /
          Real.sqrt ((d : ℝ) ^ k) + Real.sqrt ((d : ℝ) ^ k) * Real.sqrt (1 - x) =
        (Real.sqrt (x * ((d : ℝ) ^ k - 1) + 1) +
          ((d : ℝ) ^ k - 1) * Real.sqrt (1 - x)) / Real.sqrt ((d : ℝ) ^ k) := by
      field_simp [hsD]; rw [hs2]; ring
    rw [hrew]
    exact div_nonneg (add_nonneg (Real.sqrt_nonneg _)
      (mul_nonneg (pow_sub_one_pos hk hd).le (Real.sqrt_nonneg _))) hsD_pos.le
  have huy : Real.sqrt (y * ((d : ℝ) ^ k - 1) + 1) =
      paramA k d x + Real.sqrt ((d : ℝ) ^ k) * paramB x := by rw [hy_rad, Real.sqrt_sq hnonneg]
  have hadd : paramA k d y + (2 / Real.sqrt ((d : ℝ) ^ k)) * paramB y =
      (Real.sqrt (y * ((d : ℝ) ^ k - 1) + 1) + paramB y) / Real.sqrt ((d : ℝ) ^ k) := by
    rw [paramA_def, paramB_def]; ring
  rw [hadd, huy, ← heq]; field_simp [hsD]; ring

private lemma comp_ineq_iff_snd_le_one_sub_paramA_sq {k d : ℕ} (hk : 1 ≤ k) (hd : 2 ≤ d)
    {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb1 : b ≤ 1) :
    a + b - 1 ≤ (2 / Real.sqrt ((d : ℝ) ^ k)) * Real.sqrt ((1 - a) * (1 - b)) ↔
      b ≤ 1 - paramA k d a ^ 2 := by
  have hD : 0 < (d : ℝ) ^ k := by linarith [pow_ge_two_of_le hk hd]
  have hsD_pos : 0 < Real.sqrt ((d : ℝ) ^ k) := Real.sqrt_pos.mpr hD
  have hsD : Real.sqrt ((d : ℝ) ^ k) ≠ 0 := hsD_pos.ne'
  have hma : -(1 / ((d : ℝ) ^ k - 1)) ≤ a :=
    le_trans (neg_nonpos.mpr (div_nonneg zero_le_one (pow_sub_one_pos hk hd).le)) ha0
  have ha_nonneg : 0 ≤ paramA k d a := (paramA_nonneg_iff hk hd hma ha1).mpr ha0
  have hua : 0 ≤ a * ((d : ℝ) ^ k - 1) + 1 := (radicands_nonneg hk hd hma ha1).1
  have hva : 0 ≤ 1 - a := sub_nonneg.mpr ha1
  have hvb : 0 ≤ 1 - b := sub_nonneg.mpr hb1
  set u := Real.sqrt (a * ((d : ℝ) ^ k - 1) + 1); set v := Real.sqrt (1 - a)
  set w := Real.sqrt (1 - b); set Dsqrt := Real.sqrt ((d : ℝ) ^ k)
  have hu2 : u ^ 2 = a * ((d : ℝ) ^ k - 1) + 1 := Real.sq_sqrt hua
  have hv2 : v ^ 2 = 1 - a := Real.sq_sqrt hva
  have hw2 : w ^ 2 = 1 - b := Real.sq_sqrt hvb
  have hD2 : Dsqrt ^ 2 = (d : ℝ) ^ k := Real.sq_sqrt hD.le
  have hble : b ≤ 1 - paramA k d a ^ 2 ↔ paramA k d a ≤ paramB b := by
    have hsq : paramA k d a ^ 2 ≤ 1 - b ↔ paramA k d a ≤ paramB b := by
      rw [← paramB_sq hb1, sq_le_sq₀ ha_nonneg (paramB_nonneg b)]
    rw [← hsq]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [hble, paramA_def, paramB_def, Real.sqrt_mul hva]
  change a + b - 1 ≤ 2 / Dsqrt * (v * w) ↔ (u - v) / Dsqrt ≤ w
  have h1 : (u - v) / Dsqrt ≤ w ↔ u ≤ v + Dsqrt * w := by
    rw [div_le_iff₀ hsD_pos, mul_comm w Dsqrt, sub_le_iff_le_add']
  have h2 : u ≤ v + Dsqrt * w ↔ u ^ 2 ≤ (v + Dsqrt * w) ^ 2 := by
    have hrhs : 0 ≤ v + Dsqrt * w :=
      add_nonneg (Real.sqrt_nonneg _) (mul_nonneg hsD_pos.le (Real.sqrt_nonneg _))
    exact ⟨fun h ↦ pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2, fun h ↦ le_of_sq_le_sq h hrhs⟩
  have h2d : (d : ℝ) ^ k * (2 / Dsqrt * (v * w)) = 2 * Dsqrt * (v * w) := by
    rw [← hD2]; field_simp [hsD]
  have hvw_sq : (v + Dsqrt * w) ^ 2 = (1 - a) + (d : ℝ) ^ k * (1 - b) + 2 * Dsqrt * (v * w) := by
    rw [add_sq, mul_pow, hv2, hw2, hD2]; ring
  have hdiff : ((v + Dsqrt * w) ^ 2 - u ^ 2) -
      (2 * Dsqrt * (v * w) - (d : ℝ) ^ k * (a + b - 1)) = 0 := by rw [hu2, hvw_sq]; ring
  rw [h1, h2]
  constructor
  · intro h
    have h0 : 0 ≤ (d : ℝ) ^ k * (2 / Dsqrt * (v * w) - (a + b - 1)) :=
      mul_nonneg hD.le (sub_nonneg.mpr h)
    rw [mul_sub, h2d] at h0; linarith
  · intro h
    have h0 : 0 ≤ (d : ℝ) ^ k * (2 / Dsqrt * (v * w) - (a + b - 1)) := by
      rw [mul_sub, h2d]; linarith
    linarith [nonneg_of_mul_nonneg_right h0 hD]

/-- Equivalence of `s + t - 1 ≤ (2 / √(d ^ k)) * √((1 - s) * (1 - t))` with
`t ≤ 1 - paramA k d s ^ 2 ∧ s ≤ 1 - paramA k d t ^ 2` for `s, t ∈ [0, 1]`. -/
theorem comp_ineq_iff_le_one_sub_paramA_sq {k d : ℕ} (hk : 1 ≤ k) (hd : 2 ≤ d) {s t : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    s + t - 1 ≤ (2 / Real.sqrt ((d : ℝ) ^ k)) * Real.sqrt ((1 - s) * (1 - t)) ↔
      t ≤ 1 - paramA k d s ^ 2 ∧ s ≤ 1 - paramA k d t ^ 2 := by
  constructor
  · intro h
    refine ⟨(comp_ineq_iff_snd_le_one_sub_paramA_sq hk hd hs0 hs1 ht1).mp h, ?_⟩
    rw [add_comm s t, mul_comm (1 - s) (1 - t)] at h
    exact (comp_ineq_iff_snd_le_one_sub_paramA_sq hk hd ht0 ht1 hs1).mp h
  · rintro ⟨h, _⟩
    exact (comp_ineq_iff_snd_le_one_sub_paramA_sq hk hd hs0 hs1 ht1).mpr h

/-- Qubit specialization (`d = 2, k = 1`): for `s, t ∈ [0, 1]`,
`s + t - 1 ≤ (2 / √2) * √((1 - s) * (1 - t)) ↔ s ^ 2 + t ^ 2 ≤ 1`. -/
theorem comp_ineq_qubit_iff_sq_add_sq_le_one {s t : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    s + t - 1 ≤ (2 / Real.sqrt 2) * Real.sqrt ((1 - s) * (1 - t)) ↔ s ^ 2 + t ^ 2 ≤ 1 := by
  by_cases hst : s + t - 1 ≤ 0
  · refine ⟨fun _ ↦ by nlinarith, fun _ ↦ ?_⟩
    have hnonneg : 0 ≤ (2 / Real.sqrt 2) * Real.sqrt ((1 - s) * (1 - t)) := by positivity
    linarith
  · push Not at hst
    have hrhs : 0 ≤ (2 / Real.sqrt 2) * Real.sqrt ((1 - s) * (1 - t)) := by positivity
    have hsq : s + t - 1 ≤ (2 / Real.sqrt 2) * Real.sqrt ((1 - s) * (1 - t)) ↔
        (s + t - 1) ^ 2 ≤ ((2 / Real.sqrt 2) * Real.sqrt ((1 - s) * (1 - t))) ^ 2 :=
      ⟨fun h ↦ pow_le_pow_left₀ hst.le h 2, fun h ↦ le_of_sq_le_sq h hrhs⟩
    have hprod : 0 ≤ (1 - s) * (1 - t) := mul_nonneg (sub_nonneg.mpr hs1) (sub_nonneg.mpr ht1)
    have hr2 : ((2 / Real.sqrt 2) * Real.sqrt ((1 - s) * (1 - t))) ^ 2 =
        2 * ((1 - s) * (1 - t)) := by
      rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt hprod]; ring
    rw [hsq, hr2]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Extended compatibility inequality equivalence on `[-(1 / (d ^ k - 1)), 1]`:
`s + t - 1 ≤ (2 / d ^ k) * (min s t - 1 + √((min s t) ^ 2 * (1 - d ^ k) +
min s t * (d ^ k - 2) + 1)) ↔ min s t ≤ max s t ∧ max s t ≤ 1 - paramA k d (min s t) ^ 2`. -/
theorem neg_comp_ineq_iff_le_one_sub_paramA_sq {k d : ℕ} (hk : 1 ≤ k) (hd : 2 ≤ d) {s t : ℝ}
    (hms : -(1 / ((d : ℝ) ^ k - 1)) ≤ s) (hs1 : s ≤ 1)
    (hmt : -(1 / ((d : ℝ) ^ k - 1)) ≤ t) :
    s + t - 1 ≤ (2 / (d : ℝ) ^ k) * (min s t - 1 +
        Real.sqrt ((min s t) ^ 2 * (1 - (d : ℝ) ^ k) + min s t * ((d : ℝ) ^ k - 2) + 1)) ↔
      min s t ≤ max s t ∧ max s t ≤ 1 - paramA k d (min s t) ^ 2 := by
  have hsub := one_sub_paramA_sq_eq hk hd (le_min hms hmt) (min_le_of_left_le hs1)
  have hsum : min s t + max s t = s + t := min_add_max s t
  have hD : (d : ℝ) ^ k ≠ 0 := by linarith [pow_ge_two_of_le hk hd]
  rw [show (min s t) ^ 2 * (1 - (d : ℝ) ^ k) + min s t * ((d : ℝ) ^ k - 2) + 1 =
      (1 - (d : ℝ) ^ k) * (min s t) ^ 2 + ((d : ℝ) ^ k - 2) * min s t + 1 by ring]
  set R := Real.sqrt ((1 - (d : ℝ) ^ k) * (min s t) ^ 2 + ((d : ℝ) ^ k - 2) * min s t + 1)
  have hid : (1 - paramA k d (min s t) ^ 2 - max s t) -
      (2 / (d : ℝ) ^ k * (min s t - 1 + R) - (s + t - 1)) = 0 := by
    rw [hsub, ← hsum]; field_simp [hD]; ring
  exact ⟨fun h ↦ ⟨min_le_max, by linarith⟩, fun ⟨_, h⟩ ↦ by linarith⟩

/-- Consistency on `[0, 1] × [0, 1]`: the nonnegative compatibility inequality is equivalent to
the extended compatibility inequality. -/
theorem comp_ineq_iff_neg_comp_ineq {k d : ℕ} (hk : 1 ≤ k) (hd : 2 ≤ d) {s t : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    s + t - 1 ≤ (2 / Real.sqrt ((d : ℝ) ^ k)) * Real.sqrt ((1 - s) * (1 - t)) ↔
      s + t - 1 ≤ (2 / (d : ℝ) ^ k) * (min s t - 1 + Real.sqrt
        ((min s t) ^ 2 * (1 - (d : ℝ) ^ k) + min s t * ((d : ℝ) ^ k - 2) + 1)) := by
  have hm0 : -(1 / ((d : ℝ) ^ k - 1)) ≤ 0 :=
    neg_nonpos.mpr (div_nonneg zero_le_one (pow_sub_one_pos hk hd).le)
  rw [neg_comp_ineq_iff_le_one_sub_paramA_sq hk hd (hm0.trans hs0) hs1 (hm0.trans ht0)]
  rcases le_total s t with hst | hts
  · simp only [min_eq_left hst, max_eq_right hst, hst, true_and]
    exact comp_ineq_iff_snd_le_one_sub_paramA_sq hk hd hs0 hs1 ht1
  · simp only [min_eq_right hts, max_eq_left hts, hts, true_and]
    rw [add_comm s t, mul_comm (1 - s) (1 - t)]
    exact comp_ineq_iff_snd_le_one_sub_paramA_sq hk hd ht0 ht1 hs1

/-- Every point `(s, t) ∈ [-(1 / (d ^ k - 1)), 1] ^ 2` saturating the extended compatibility
inequality lies on the ellipse `d ^ k * (s ^ 2 + t ^ 2) + 2 * (d ^ k - 2) * (1 - s) * (1 - t) =
d ^ k`. -/
theorem comp_eq_imp_ellipse {k d : ℕ} (hk : 1 ≤ k) (hd : 2 ≤ d) {s t : ℝ}
    (hms : -(1 / ((d : ℝ) ^ k - 1)) ≤ s) (hs1 : s ≤ 1)
    (hmt : -(1 / ((d : ℝ) ^ k - 1)) ≤ t) (ht1 : t ≤ 1)
    (heq : s + t - 1 = (2 / (d : ℝ) ^ k) * (min s t - 1 + Real.sqrt
        ((min s t) ^ 2 * (1 - (d : ℝ) ^ k) + min s t * ((d : ℝ) ^ k - 2) + 1))) :
    (d : ℝ) ^ k * (s ^ 2 + t ^ 2) + 2 * ((d : ℝ) ^ k - 2) * (1 - s) * (1 - t) = (d : ℝ) ^ k := by
  have hm_min : -(1 / ((d : ℝ) ^ k - 1)) ≤ min s t := le_min hms hmt
  have hmin1 : min s t ≤ 1 := min_le_of_left_le hs1
  have habs := (abs_paramA_min_eq_paramB_max_iff hk hd hms hs1 hmt ht1).mpr heq
  set x := min s t; set y := max s t
  have hxy : x + y = s + t := min_add_max s t
  have hxy2 : x ^ 2 + y ^ 2 = s ^ 2 + t ^ 2 := by
    rcases le_total s t with h | h <;> simp [x, y, h, add_comm]
  have hxy_prod : (1 - x) * (1 - y) = (1 - s) * (1 - t) := by
    rcases le_total s t with h | h <;> simp [x, y, h, mul_comm]
  have hD : 0 < (d : ℝ) ^ k := by linarith [pow_ge_two_of_le hk hd]
  have hy_eq : 1 - y = paramA k d x ^ 2 := by
    have hsq : |paramA k d x| ^ 2 = paramB y ^ 2 := by rw [habs]
    rw [sq_abs, paramB_sq (max_le hs1 ht1)] at hsq; exact hsq.symm
  obtain ⟨hux, hvx⟩ := radicands_nonneg hk hd hm_min hmin1
  have hx_sub : x - paramA k d x ^ 2 =
      (2 / Real.sqrt ((d : ℝ) ^ k)) * paramA k d x * paramB x := by
    have hs2 : Real.sqrt ((d : ℝ) ^ k) ^ 2 = (d : ℝ) ^ k := Real.sq_sqrt hD.le
    have hsD : Real.sqrt ((d : ℝ) ^ k) ≠ 0 := (Real.sqrt_pos.mpr hD).ne'
    rw [paramA_def, paramB_def]
    set u := Real.sqrt (x * ((d : ℝ) ^ k - 1) + 1); set v := Real.sqrt (1 - x)
    set Dsqrt := Real.sqrt ((d : ℝ) ^ k); set D : ℝ := (d : ℝ) ^ k
    have hu2 : u ^ 2 = x * (D - 1) + 1 := Real.sq_sqrt hux
    have hv2 : v ^ 2 = 1 - x := Real.sq_sqrt hvx
    change x - ((u - v) / Dsqrt) ^ 2 = 2 / Dsqrt * ((u - v) / Dsqrt) * v
    field_simp [hsD]; ring_nf; rw [hs2, hu2, hv2]; ring
  have hsq_rel : (x + y - 1) ^ 2 = (4 / (d : ℝ) ^ k) * ((1 - x) * (1 - y)) := by
    have hxym : x + y - 1 = x - paramA k d x ^ 2 := by linarith
    rw [hxym, hx_sub, hy_eq, ← paramB_sq hmin1, mul_pow, mul_pow, div_pow, Real.sq_sqrt hD.le]
    ring
  rw [← hxy2, mul_assoc (2 * ((d : ℝ) ^ k - 2)), ← hxy_prod]
  have hdiff : ((d : ℝ) ^ k * (x ^ 2 + y ^ 2) + 2 * ((d : ℝ) ^ k - 2) * ((1 - x) * (1 - y)) -
      (d : ℝ) ^ k) = (d : ℝ) ^ k * ((x + y - 1) ^ 2 - 4 / (d : ℝ) ^ k * ((1 - x) * (1 - y))) := by
    field_simp [hD.ne']; ring
  rw [← sub_eq_zero, hdiff, hsq_rel, sub_self, mul_zero]

/-- Every point `(s, t)` on the lower meter–channel boundary curve `s = sMin d t` (when
`tThresh d t = t` and `m₂ d ≤ t ≤ 1`) lies on the ellipse
`d ^ 2 * s ^ 2 + 4 * t ^ 2 + 4 * (1 + s) * (1 - t) = 4`. -/
theorem lower_qi_eq_imp_ellipse {d : ℕ} (hd : 2 ≤ d) {s t : ℝ} (hm : m₂ d ≤ t) (ht : t ≤ 1)
    (hth : tThresh d t = t) (hs : s = sMin d t) :
    (d : ℝ) ^ 2 * s ^ 2 + 4 * t ^ 2 + 4 * (1 + s) * (1 - t) = 4 := by
  have hm' : -(1 / ((d : ℝ) ^ 2 - 1)) ≤ t := by simpa [m₂_def] using hm
  have hrad_nonneg : 0 ≤ (1 - (d : ℝ) ^ 2) * t ^ 2 + ((d : ℝ) ^ 2 - 2) * t + 1 := by
    simpa using radicand_nonneg (by decide : 1 ≤ 2) hd hm' ht
  have hd_pos : (0 : ℝ) < d := by positivity
  have hd2_ne : (d : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 hd_pos.ne'
  rw [hs, sMin_def, hth]
  set R := Real.sqrt ((1 - (d : ℝ) ^ 2) * t ^ 2 + ((d : ℝ) ^ 2 - 2) * t + 1)
  have hR2 : R ^ 2 = (1 - (d : ℝ) ^ 2) * t ^ 2 + ((d : ℝ) ^ 2 - 2) * t + 1 :=
    Real.sq_sqrt hrad_nonneg
  have hsq : ((d : ℝ) ^ 2 * (-(2 / (d : ℝ) ^ 2) * (1 - t + R)) + 2 * (1 - t)) ^ 2 = 4 * R ^ 2 := by
    field_simp [hd2_ne]; ring
  rw [hR2] at hsq
  have hdiff : (d : ℝ) ^ 2 * ((d : ℝ) ^ 2 * (-(2 / (d : ℝ) ^ 2) * (1 - t + R)) ^ 2 + 4 * t ^ 2 +
      4 * (1 + -(2 / (d : ℝ) ^ 2) * (1 - t + R)) * (1 - t) - 4) =
      ((d : ℝ) ^ 2 * (-(2 / (d : ℝ) ^ 2) * (1 - t + R)) + 2 * (1 - t)) ^ 2 -
        4 * ((1 - (d : ℝ) ^ 2) * t ^ 2 + ((d : ℝ) ^ 2 - 2) * t + 1) := by
    field_simp [hd2_ne]; ring
  have h0 : (d : ℝ) ^ 2 * ((d : ℝ) ^ 2 * (-(2 / (d : ℝ) ^ 2) * (1 - t + R)) ^ 2 + 4 * t ^ 2 +
      4 * (1 + -(2 / (d : ℝ) ^ 2) * (1 - t + R)) * (1 - t) - 4) = 0 := by rw [hdiff, hsq, sub_self]
  exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hd2_ne)

end CurveEquivalences

/-! ### 3. Biased Depolarizing Channels and Bipartite Flip / Symmetry Projections -/

section ChannelsAndProjections

/-- The biased depolarizing map `I'_t(ρ) = t * ρ + (1 - t) * ∑ x, Tr(ρ * Q x) • Q x` mixing the
identity channel with the measure-and-prepare channel of `Q`. -/
def biasedDepolarizingChannel {X n : Type*} [Fintype X] [Fintype n] (Q : X → Matrix n n ℂ)
    (t : ℝ) : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ :=
  (t : ℂ) • LinearMap.id + (1 - (t : ℂ)) • Matrix.measureAndPrepareMap Q Q

/-- Definitional expansion of `biasedDepolarizingChannel`. -/
theorem biasedDepolarizingChannel_def {X n : Type*} [Fintype X] [Fintype n]
    (Q : X → Matrix n n ℂ) (t : ℝ) :
    biasedDepolarizingChannel Q t =
      (t : ℂ) • LinearMap.id + (1 - (t : ℂ)) • Matrix.measureAndPrepareMap Q Q := by rfl

/-- Pointwise evaluation of `biasedDepolarizingChannel Q t` on `ρ`. -/
@[simp, grind =]
theorem biasedDepolarizingChannel_apply {X n : Type*} [Fintype X] [Fintype n]
    (Q : X → Matrix n n ℂ) (t : ℝ) (ρ : Matrix n n ℂ) :
    biasedDepolarizingChannel Q t ρ =
      (t : ℂ) • ρ + (1 - (t : ℂ)) • Matrix.measureAndPrepareMap Q Q ρ := by rfl

/-- `Matrix.measureAndPrepareMap Q Q` is self-adjoint with respect to `Matrix.adjointMap`. -/
@[simp]
theorem adjointMap_measureAndPrepareMap_self {X n : Type*} [Fintype X] [Fintype n]
    [DecidableEq n] (Q : X → Matrix n n ℂ) :
    Matrix.adjointMap (Matrix.measureAndPrepareMap Q Q) = Matrix.measureAndPrepareMap Q Q := by
  symm; refine Matrix.adjointMap_unique fun A B ↦ ?_
  simp only [Matrix.measureAndPrepareMap_apply, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul]
  exact Finset.sum_congr rfl fun x _ ↦ by rw [Matrix.trace_mul_comm B (Q x), mul_comm]

/-- `biasedDepolarizingChannel Q t` is self-adjoint with respect to `Matrix.adjointMap`. -/
@[simp]
theorem adjointMap_biasedDepolarizingChannel {X n : Type*} [Fintype X] [Fintype n]
    [DecidableEq n] (Q : X → Matrix n n ℂ) (t : ℝ) :
    Matrix.adjointMap (biasedDepolarizingChannel Q t) = biasedDepolarizingChannel Q t := by
  rw [biasedDepolarizingChannel_def, Matrix.adjointMap_add, Matrix.adjointMap_smul,
    Matrix.adjointMap_smul, Matrix.adjointMap_id, adjointMap_measureAndPrepareMap_self]

/-- For `t ∈ [0, 1]` and a sharp meter `Q`, `biasedDepolarizingChannel Q t` is a quantum channel.
-/
theorem isQuantumChannel_biasedDepolarizingChannel {X n : Type*} [Fintype X] [Fintype n]
    [DecidableEq n] {Q : X → Matrix n n ℂ} (hQ : Matrix.IsSharpPOVM Q) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Matrix.IsQuantumChannel (biasedDepolarizingChannel Q t) := by
  have hmp : Matrix.IsQuantumChannel (Matrix.measureAndPrepareMap Q Q) :=
    Matrix.isQuantumChannel_measureAndPrepareMap hQ.isPOVM fun x ↦
      Matrix.isDensityMatrix_iff.mpr ⟨hQ.isPOVM.posSemidef x, hQ.trace_eq_one x⟩
  have hconv : biasedDepolarizingChannel Q t =
      t • (LinearMap.id : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) +
        (1 - t) • Matrix.measureAndPrepareMap Q Q := by
    ext ρ i j
    simp only [biasedDepolarizingChannel_apply, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.id_apply, Matrix.add_apply, Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
    push_cast; rfl
  rw [hconv]
  exact Matrix.IsQuantumChannel.id.convex hmp ht0 (sub_nonneg.mpr ht1) (add_sub_cancel t 1)

/-- If `Q` and `P` are mutually unbiased with `Q` a POVM and `P` a sharp POVM, the Hilbert–Schmidt
adjoint of `biasedDepolarizingChannel Q t` agrees with `depolarizingMap n t` on every `P y`. -/
theorem adjointMap_biasedDepolarizingChannel_of_areMutuallyUnbiasedPOVMs {X Y n : Type*}
    [Fintype X] [Fintype Y] [Fintype n] [DecidableEq n]
    {Q : X → Matrix n n ℂ} {P : Y → Matrix n n ℂ}
    (hQ : Matrix.IsPOVM Q) (hP : Matrix.IsSharpPOVM P)
    (hMUB : Matrix.AreMutuallyUnbiasedPOVMs Q P) (t : ℝ) (y : Y) :
    Matrix.adjointMap (biasedDepolarizingChannel Q t) (P y) =
      Matrix.depolarizingMap n t (P y) := by
  rw [adjointMap_biasedDepolarizingChannel, biasedDepolarizingChannel_apply,
    Matrix.measureAndPrepareMap_apply, Matrix.depolarizingMap_apply, hP.trace_eq_one y, one_smul]
  have hterm : ∀ x : X, (P y * Q x).trace • Q x = ((Fintype.card n : ℂ)⁻¹) • Q x := fun x ↦ by
    rw [Matrix.trace_mul_comm, (Matrix.areMutuallyUnbiasedPOVMs_iff Q P).mp hMUB x y]
  simp_rw [hterm, ← Finset.smul_sum, hQ.sum_eq_one, smul_smul]
  congr 2
  rw [← Complex.ofReal_one, ← Complex.ofReal_natCast, ← Complex.ofReal_sub, ← Complex.ofReal_inv,
    ← Complex.ofReal_mul, div_eq_mul_inv]

/-- For `2 ≤ Fintype.card n` and a sharp meter `Q`, the parameter `t` of
`biasedDepolarizingChannel Q t` is uniquely determined. -/
theorem biasedDepolarizingChannel_eq_iff {X n : Type*} [Fintype X] [Fintype n] [DecidableEq n]
    (hcard : 2 ≤ Fintype.card n) {Q : X → Matrix n n ℂ} (hQ : Matrix.IsSharpPOVM Q)
    (t t' : ℝ) :
    biasedDepolarizingChannel Q t = biasedDepolarizingChannel Q t' ↔ t = t' := by
  classical
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  obtain ⟨b, hb⟩ := (Matrix.isSharpPOVM_iff_exists_orthonormalBasis Q).mp hQ
  have hcardX : 2 ≤ Fintype.card X := by rw [hQ.card_eq]; exact hcard
  have hntX : Nontrivial X := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨x₀⟩ := hntX.to_nonempty; obtain ⟨x₁, hx₁⟩ := exists_ne x₀
  let A : Matrix n n ℂ := Matrix.vecMulVec (b x₀) (star ⇑(b x₁))
  have hA_trace : ∀ x : X, (A * Q x).trace = 0 := by
    intro x; rw [hb x]
    have hmul : A * Matrix.ketBraProj (b x) =
        ⟪b x₁, b x⟫_ℂ • Matrix.vecMulVec (b x₀) (star ⇑(b x)) := by
      ext i j
      simp only [A, Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.ketBraProj_apply,
        Matrix.smul_apply, Pi.star_apply, smul_eq_mul, PiLp.inner_apply, RCLike.inner_apply,
        Finset.sum_mul, starRingEnd_apply]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hmul, Matrix.trace_smul, Matrix.trace_vecMulVec, smul_eq_mul]
    have hdot : (⇑(b x₀) ⬝ᵥ star ⇑(b x) : ℂ) = ⟪b x, b x₀⟫_ℂ := by
      simp only [dotProduct, PiLp.inner_apply, RCLike.inner_apply, Pi.star_apply, starRingEnd_apply]
    rw [hdot]; have hbo := orthonormal_iff_ite.mp b.orthonormal
    by_cases hx0 : x = x₀
    · subst hx0; rw [hbo x₁ x, ite_eq_right_iff.mpr fun hm ↦ absurd hm hx₁, zero_mul]
    · rw [hbo x x₀, ite_eq_right_iff.mpr fun hm ↦ absurd hm hx0, mul_zero]
  have hmp0 : Matrix.measureAndPrepareMap Q Q A = 0 := by
    rw [Matrix.measureAndPrepareMap_apply]
    exact Finset.sum_eq_zero fun x _ ↦ by rw [hA_trace x, zero_smul]
  have heval := congrArg (fun Φ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ ↦ Φ A) h
  simp only [biasedDepolarizingChannel_apply, hmp0, smul_zero, add_zero] at heval
  have hdot0 : star ⇑(b x₀) ⬝ᵥ (A *ᵥ ⇑(b x₁)) = 1 := by
    have hAvec : A *ᵥ ⇑(b x₁) = ⇑(b x₀) := by
      ext i
      simp only [A, Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.star_apply]
      have h1 : (∑ j : n, star (b x₁ j) * b x₁ j) = ⟪b x₁, b x₁⟫_ℂ := by
        simp only [PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply]
        exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
      simp only [mul_assoc, ← Finset.mul_sum, h1, inner_self_eq_norm_sq_to_K,
        b.orthonormal.norm_eq_one x₁]
      simp
    rw [hAvec]
    have h0 : (star ⇑(b x₀) ⬝ᵥ ⇑(b x₀) : ℂ) = ⟪b x₀, b x₀⟫_ℂ := by
      simp only [dotProduct, PiLp.inner_apply, RCLike.inner_apply, Pi.star_apply, starRingEnd_apply]
      exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    simp [h0, inner_self_eq_norm_sq_to_K, b.orthonormal.norm_eq_one x₀]
  have hpair := congrArg (fun M : Matrix n n ℂ ↦ star ⇑(b x₀) ⬝ᵥ (M *ᵥ ⇑(b x₁))) heval
  simp only [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, hdot0, mul_one] at hpair
  exact Complex.ofReal_injective hpair

/-- Bipartite swap (flip) operator `F = kroneckerComm ℂ n n` on `Matrix (n × n) (n × n) ℂ`. -/
def flipMatrix (n : Type*) [DecidableEq n] : Matrix (n × n) (n × n) ℂ := Matrix.kroneckerComm ℂ n n

/-- Definitional expansion of `flipMatrix`. -/
theorem flipMatrix_def (n : Type*) [DecidableEq n] :
    flipMatrix n = Matrix.kroneckerComm ℂ n n := by rfl

/-- Entrywise evaluation of `flipMatrix n`. -/
@[simp, grind =]
theorem flipMatrix_apply {n : Type*} [DecidableEq n] (ij kl : n × n) :
    flipMatrix n ij kl = if ij.swap = kl then 1 else 0 := by
  rw [flipMatrix_def, Matrix.kroneckerComm_apply]

/-- `flipMatrix n` is Hermitian. -/
theorem flipMatrix_isHermitian (n : Type*) [DecidableEq n] : (flipMatrix n).IsHermitian := by
  rw [Matrix.IsHermitian, flipMatrix_def, Matrix.conjTranspose_kroneckerComm]

/-- Conjugate transpose of `flipMatrix n` is `flipMatrix n`. -/
@[simp] theorem flipMatrix_conjTranspose (n : Type*) [DecidableEq n] :
    (flipMatrix n)ᴴ = flipMatrix n := (flipMatrix_isHermitian n).eq

/-- `flipMatrix n` squares to the identity matrix. -/
@[simp] theorem flipMatrix_mul_flipMatrix (n : Type*) [Fintype n] [DecidableEq n] :
    flipMatrix n * flipMatrix n = 1 := by rw [flipMatrix_def, Matrix.kroneckerComm_mul_self_swap]

/-- Conjugating `A ⊗ₖ B` by `flipMatrix n` yields `B ⊗ₖ A`. -/
theorem flipMatrix_kronecker_mul_flipMatrix {n : Type*} [Fintype n] [DecidableEq n]
    (A B : Matrix n n ℂ) : flipMatrix n * (A ⊗ₖ B) * flipMatrix n = B ⊗ₖ A := by
  rw [flipMatrix_def, Matrix.kroneckerComm_mul_kronecker_mul]

/-- Commutation relation `flipMatrix n * (A ⊗ₖ B) = (B ⊗ₖ A) * flipMatrix n`. -/
theorem flipMatrix_mul_kronecker {n : Type*} [Fintype n] [DecidableEq n]
    (A B : Matrix n n ℂ) : flipMatrix n * (A ⊗ₖ B) = (B ⊗ₖ A) * flipMatrix n := by
  calc flipMatrix n * (A ⊗ₖ B)
      = (flipMatrix n * (A ⊗ₖ B) * flipMatrix n) * flipMatrix n := by
        simp only [Matrix.mul_assoc, flipMatrix_mul_flipMatrix, Matrix.mul_one]
    _ = (B ⊗ₖ A) * flipMatrix n := by rw [flipMatrix_kronecker_mul_flipMatrix]

/-- `partialTraceRight ((A ⊗ₖ B) * flipMatrix n) = A * B`. -/
theorem partialTraceRight_kronecker_mul_flipMatrix {n : Type*} [Fintype n] [DecidableEq n]
    (A B : Matrix n n ℂ) : Matrix.partialTraceRight ((A ⊗ₖ B) * flipMatrix n) = A * B := by
  ext i j; rw [Matrix.partialTraceRight_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single k]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro q _ hqj; simp [hqj]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · exact fun p _ hpk ↦ Finset.sum_eq_zero fun q _ ↦ by
      have hne : (q, p) ≠ (j, k) := fun h ↦ hpk (congrArg Prod.snd h)
      simp [hne]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- `partialTraceRight (flipMatrix n * (A ⊗ₖ B)) = B * A`. -/
theorem partialTraceRight_flipMatrix_mul_kronecker {n : Type*} [Fintype n] [DecidableEq n]
    (A B : Matrix n n ℂ) : Matrix.partialTraceRight (flipMatrix n * (A ⊗ₖ B)) = B * A := by
  rw [flipMatrix_mul_kronecker, partialTraceRight_kronecker_mul_flipMatrix]

/-- `partialTraceLeft ((A ⊗ₖ B) * flipMatrix n) = B * A`. -/
theorem partialTraceLeft_kronecker_mul_flipMatrix {n : Type*} [Fintype n] [DecidableEq n]
    (A B : Matrix n n ℂ) : Matrix.partialTraceLeft ((A ⊗ₖ B) * flipMatrix n) = B * A := by
  ext i j; rw [Matrix.partialTraceLeft_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single j]
  · rw [Finset.sum_eq_single k]
    · simp [mul_comm]
    · intro q _ hqk; simp [hqk]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · exact fun p _ hpj ↦ Finset.sum_eq_zero fun q _ ↦ by
      have hne : (q, p) ≠ (k, j) := fun h ↦ hpj (congrArg Prod.snd h)
      simp [hne]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- `partialTraceLeft (flipMatrix n * (A ⊗ₖ B)) = A * B`. -/
theorem partialTraceLeft_flipMatrix_mul_kronecker {n : Type*} [Fintype n] [DecidableEq n]
    (A B : Matrix n n ℂ) : Matrix.partialTraceLeft (flipMatrix n * (A ⊗ₖ B)) = A * B := by
  rw [flipMatrix_mul_kronecker, partialTraceLeft_kronecker_mul_flipMatrix]

/-- `partialTraceRight ((A ⊗ₖ 1) * flipMatrix n) = A`. -/
@[simp] theorem partialTraceRight_kronecker_one_mul_flipMatrix {n : Type*} [Fintype n]
    [DecidableEq n] (A : Matrix n n ℂ) :
    Matrix.partialTraceRight ((A ⊗ₖ (1 : Matrix n n ℂ)) * flipMatrix n) = A := by
  rw [partialTraceRight_kronecker_mul_flipMatrix, Matrix.mul_one]

/-- `partialTraceRight (flipMatrix n * (A ⊗ₖ 1)) = A`. -/
@[simp] theorem partialTraceRight_flipMatrix_mul_kronecker_one {n : Type*} [Fintype n]
    [DecidableEq n] (A : Matrix n n ℂ) :
    Matrix.partialTraceRight (flipMatrix n * (A ⊗ₖ (1 : Matrix n n ℂ))) = A := by
  rw [partialTraceRight_flipMatrix_mul_kronecker, Matrix.one_mul]

/-- `partialTraceLeft ((A ⊗ₖ 1) * flipMatrix n) = A`. -/
@[simp] theorem partialTraceLeft_kronecker_one_mul_flipMatrix {n : Type*} [Fintype n]
    [DecidableEq n] (A : Matrix n n ℂ) :
    Matrix.partialTraceLeft ((A ⊗ₖ (1 : Matrix n n ℂ)) * flipMatrix n) = A := by
  rw [partialTraceLeft_kronecker_mul_flipMatrix, Matrix.one_mul]

/-- `partialTraceLeft (flipMatrix n * (A ⊗ₖ 1)) = A`. -/
@[simp] theorem partialTraceLeft_flipMatrix_mul_kronecker_one {n : Type*} [Fintype n]
    [DecidableEq n] (A : Matrix n n ℂ) :
    Matrix.partialTraceLeft (flipMatrix n * (A ⊗ₖ (1 : Matrix n n ℂ))) = A := by
  rw [partialTraceLeft_flipMatrix_mul_kronecker, Matrix.mul_one]

/-- `partialTraceRight ((C ⊗ₖ 1) * (A ⊗ₖ B) * flipMatrix n) = C * A * B`. -/
theorem partialTraceRight_kronecker_one_mul_kronecker_mul_flipMatrix {n : Type*} [Fintype n]
    [DecidableEq n] (C A B : Matrix n n ℂ) :
    Matrix.partialTraceRight ((C ⊗ₖ (1 : Matrix n n ℂ)) * (A ⊗ₖ B) * flipMatrix n) =
      C * A * B := by
  rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, partialTraceRight_kronecker_mul_flipMatrix]

/-- `partialTraceLeft ((C ⊗ₖ 1) * (A ⊗ₖ B) * flipMatrix n) = B * C * A`. -/
theorem partialTraceLeft_kronecker_one_mul_kronecker_mul_flipMatrix {n : Type*} [Fintype n]
    [DecidableEq n] (C A B : Matrix n n ℂ) :
    Matrix.partialTraceLeft ((C ⊗ₖ (1 : Matrix n n ℂ)) * (A ⊗ₖ B) * flipMatrix n) =
      B * C * A := by
  rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, partialTraceLeft_kronecker_mul_flipMatrix,
    Matrix.mul_assoc]

/-- `partialTraceLeft (flipMatrix n) = 1`. -/
@[simp]
theorem partialTraceLeft_flipMatrix (n : Type*) [Fintype n] [DecidableEq n] :
    Matrix.partialTraceLeft (flipMatrix n) = 1 := by
  simpa [Matrix.one_kronecker_one] using
    partialTraceLeft_kronecker_one_mul_flipMatrix (1 : Matrix n n ℂ)

/-- `partialTraceRight (flipMatrix n) = 1`. -/
@[simp]
theorem partialTraceRight_flipMatrix (n : Type*) [Fintype n] [DecidableEq n] :
    Matrix.partialTraceRight (flipMatrix n) = 1 := by
  simpa [Matrix.one_kronecker_one] using
    partialTraceRight_kronecker_one_mul_flipMatrix (1 : Matrix n n ℂ)

/-- Orthogonal projection `S_{+1} = (1 / 2) • (1 + F)` onto the symmetric subspace of
`ℂ^n ⊗ ℂ^n`. -/
def symmProj (n : Type*) [DecidableEq n] : Matrix (n × n) (n × n) ℂ :=
  ((1 / 2 : ℝ) : ℂ) • (1 + flipMatrix n)

/-- Definitional expansion of `symmProj`. -/
theorem symmProj_def (n : Type*) [DecidableEq n] :
    symmProj n = ((1 / 2 : ℝ) : ℂ) • (1 + flipMatrix n) := by rfl

/-- Entrywise evaluation of `symmProj n`. -/
@[simp, grind =]
theorem symmProj_apply {n : Type*} [DecidableEq n] (ij kl : n × n) :
    symmProj n ij kl =
      ((1 / 2 : ℝ) : ℂ) * ((if ij = kl then 1 else 0) + (if ij.swap = kl then 1 else 0)) := by
  rw [symmProj_def, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, flipMatrix_apply,
    smul_eq_mul]

/-- Orthogonal projection `S_{-1} = (1 / 2) • (1 - F)` onto the antisymmetric subspace of
`ℂ^n ⊗ ℂ^n`. -/
def antisymmProj (n : Type*) [DecidableEq n] : Matrix (n × n) (n × n) ℂ :=
  ((1 / 2 : ℝ) : ℂ) • (1 - flipMatrix n)

/-- Definitional expansion of `antisymmProj`. -/
theorem antisymmProj_def (n : Type*) [DecidableEq n] :
    antisymmProj n = ((1 / 2 : ℝ) : ℂ) • (1 - flipMatrix n) := by rfl

/-- Entrywise evaluation of `antisymmProj n`. -/
@[simp, grind =]
theorem antisymmProj_apply {n : Type*} [DecidableEq n] (ij kl : n × n) :
    antisymmProj n ij kl =
      ((1 / 2 : ℝ) : ℂ) * ((if ij = kl then 1 else 0) - (if ij.swap = kl then 1 else 0)) := by
  rw [antisymmProj_def, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, flipMatrix_apply,
    smul_eq_mul]

/-- `symmProj n` is Hermitian. -/
theorem symmProj_isHermitian (n : Type*) [DecidableEq n] : (symmProj n).IsHermitian := by
  rw [Matrix.IsHermitian, symmProj_def, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
    Matrix.conjTranspose_one, flipMatrix_conjTranspose]; simp

/-- `antisymmProj n` is Hermitian. -/
theorem antisymmProj_isHermitian (n : Type*) [DecidableEq n] : (antisymmProj n).IsHermitian := by
  rw [Matrix.IsHermitian, antisymmProj_def, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
    Matrix.conjTranspose_one, flipMatrix_conjTranspose]; simp

/-- Conjugate transpose of `symmProj n` is `symmProj n`. -/
@[simp]
theorem symmProj_conjTranspose (n : Type*) [DecidableEq n] : (symmProj n)ᴴ = symmProj n :=
  (symmProj_isHermitian n).eq

/-- Conjugate transpose of `antisymmProj n` is `antisymmProj n`. -/
@[simp]
theorem antisymmProj_conjTranspose (n : Type*) [DecidableEq n] :
    (antisymmProj n)ᴴ = antisymmProj n := (antisymmProj_isHermitian n).eq

/-- `symmProj n` is idempotent. -/
@[simp]
theorem symmProj_mul_symmProj (n : Type*) [Fintype n] [DecidableEq n] :
    symmProj n * symmProj n = symmProj n := by
  rw [symmProj_def, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
    flipMatrix_mul_flipMatrix]
  have h2 : (1 + flipMatrix n) + (flipMatrix n + 1) = (2 : ℂ) • (1 + flipMatrix n) := by
    rw [two_smul]; abel
  rw [h2, smul_smul]; congr 1; norm_num

/-- `antisymmProj n` is idempotent. -/
@[simp]
theorem antisymmProj_mul_antisymmProj (n : Type*) [Fintype n] [DecidableEq n] :
    antisymmProj n * antisymmProj n = antisymmProj n := by
  rw [antisymmProj_def, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
    flipMatrix_mul_flipMatrix]
  have h2 : (1 - flipMatrix n) - (flipMatrix n - 1) = (2 : ℂ) • (1 - flipMatrix n) := by
    rw [two_smul]; abel
  rw [h2, smul_smul]; congr 1; norm_num

/-- `symmProj n` and `antisymmProj n` are orthogonal: `symmProj n * antisymmProj n = 0`. -/
@[simp]
theorem symmProj_mul_antisymmProj (n : Type*) [Fintype n] [DecidableEq n] :
    symmProj n * antisymmProj n = 0 := by
  rw [symmProj_def, antisymmProj_def, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
    flipMatrix_mul_flipMatrix]
  have h0 : (1 + flipMatrix n) - (flipMatrix n + 1) = (0 : Matrix (n × n) (n × n) ℂ) := by abel
  rw [h0, smul_zero]

/-- `antisymmProj n` and `symmProj n` are orthogonal: `antisymmProj n * symmProj n = 0`. -/
@[simp]
theorem antisymmProj_mul_symmProj (n : Type*) [Fintype n] [DecidableEq n] :
    antisymmProj n * symmProj n = 0 := by
  rw [symmProj_def, antisymmProj_def, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
    flipMatrix_mul_flipMatrix]
  have h0 : (1 - flipMatrix n) + (flipMatrix n - 1) = (0 : Matrix (n × n) (n × n) ℂ) := by abel
  rw [h0, smul_zero]

/-- Resolution of the identity: `symmProj n + antisymmProj n = 1`. -/
@[simp]
theorem symmProj_add_antisymmProj (n : Type*) [DecidableEq n] :
    symmProj n + antisymmProj n = 1 := by
  rw [symmProj_def, antisymmProj_def, ← smul_add]
  have h2 : (1 + flipMatrix n) + (1 - flipMatrix n) = (2 : ℂ) • (1 : Matrix (n × n) (n × n) ℂ) := by
    rw [two_smul]; abel
  rw [h2, smul_smul]; norm_num

/-- `symmProj n` is positive semidefinite. -/
theorem symmProj_posSemidef (n : Type*) [Finite n] [DecidableEq n] : (symmProj n).PosSemidef := by
  have := Fintype.ofFinite n
  have hidem : (symmProj n)ᴴ * symmProj n = symmProj n := by
    rw [symmProj_conjTranspose, symmProj_mul_symmProj]
  rw [← hidem]; exact Matrix.posSemidef_conjTranspose_mul_self _

/-- `antisymmProj n` is positive semidefinite. -/
theorem antisymmProj_posSemidef (n : Type*) [Finite n] [DecidableEq n] :
    (antisymmProj n).PosSemidef := by
  have := Fintype.ofFinite n
  have hidem : (antisymmProj n)ᴴ * antisymmProj n = antisymmProj n := by
    rw [antisymmProj_conjTranspose, antisymmProj_mul_antisymmProj]
  rw [← hidem]; exact Matrix.posSemidef_conjTranspose_mul_self _

/-- `partialTraceLeft (symmProj n) = (((Fintype.card n : ℂ) + 1) / 2) • 1`. -/
theorem partialTraceLeft_symmProj (n : Type*) [Fintype n] [DecidableEq n] :
    Matrix.partialTraceLeft (symmProj n) =
      (((Fintype.card n : ℂ) + 1) / 2) • (1 : Matrix n n ℂ) := by
  rw [symmProj_def, Matrix.partialTraceLeft_smul, Matrix.partialTraceLeft_add,
    Matrix.partialTraceLeft_one, partialTraceLeft_flipMatrix]; ext i j; simp; ring

/-- `partialTraceRight (symmProj n) = (((Fintype.card n : ℂ) + 1) / 2) • 1`. -/
theorem partialTraceRight_symmProj (n : Type*) [Fintype n] [DecidableEq n] :
    Matrix.partialTraceRight (symmProj n) =
      (((Fintype.card n : ℂ) + 1) / 2) • (1 : Matrix n n ℂ) := by
  rw [symmProj_def, Matrix.partialTraceRight_smul, Matrix.partialTraceRight_add,
    Matrix.partialTraceRight_one, partialTraceRight_flipMatrix]; ext i j; simp; ring

/-- `partialTraceLeft (antisymmProj n) = (((Fintype.card n : ℂ) - 1) / 2) • 1`. -/
theorem partialTraceLeft_antisymmProj (n : Type*) [Fintype n] [DecidableEq n] :
    Matrix.partialTraceLeft (antisymmProj n) =
      (((Fintype.card n : ℂ) - 1) / 2) • (1 : Matrix n n ℂ) := by
  rw [antisymmProj_def, sub_eq_add_neg, ← neg_one_smul ℂ (flipMatrix n),
    Matrix.partialTraceLeft_smul, Matrix.partialTraceLeft_add, Matrix.partialTraceLeft_smul,
    Matrix.partialTraceLeft_one, partialTraceLeft_flipMatrix]; ext i j; simp; ring

/-- `partialTraceRight (antisymmProj n) = (((Fintype.card n : ℂ) - 1) / 2) • 1`. -/
theorem partialTraceRight_antisymmProj (n : Type*) [Fintype n] [DecidableEq n] :
    Matrix.partialTraceRight (antisymmProj n) =
      (((Fintype.card n : ℂ) - 1) / 2) • (1 : Matrix n n ℂ) := by
  rw [antisymmProj_def, sub_eq_add_neg, ← neg_one_smul ℂ (flipMatrix n),
    Matrix.partialTraceRight_smul, Matrix.partialTraceRight_add, Matrix.partialTraceRight_smul,
    Matrix.partialTraceRight_one, partialTraceRight_flipMatrix]; ext i j; simp; ring

end ChannelsAndProjections

/-! ### 4. Compatibility Regions, Chain Inclusions, and Sharp-Meter Equivalence -/

section CompatibilityRegions

/-- Compatibility region `CR(Q, P)` of `(s, t) ∈ [0, 1]²` where `Q_s` and `P_t` are compatible.
-/
def compatibilityRegionMeters {X Y n : Type*} [Fintype X] [Fintype Y] [DecidableEq n]
    (Q : X → Matrix n n ℂ) (P : Y → Matrix n n ℂ) : Set (ℝ × ℝ) :=
  {st | 0 ≤ st.1 ∧ st.1 ≤ 1 ∧ 0 ≤ st.2 ∧ st.2 ≤ 1 ∧
    Matrix.AreCompatibleMeters (Matrix.uniformNoisyMeter Q st.1) (Matrix.uniformNoisyMeter P st.2)}

/-- Definitional expansion of `compatibilityRegionMeters`. -/
theorem compatibilityRegionMeters_def {X Y n : Type*} [Fintype X] [Fintype Y]
    [DecidableEq n] (Q : X → Matrix n n ℂ) (P : Y → Matrix n n ℂ) : compatibilityRegionMeters Q P =
    {st | 0 ≤ st.1 ∧ st.1 ≤ 1 ∧ 0 ≤ st.2 ∧ st.2 ≤ 1 ∧ Matrix.AreCompatibleMeters
      (Matrix.uniformNoisyMeter Q st.1) (Matrix.uniformNoisyMeter P st.2)} := by rfl

/-- Membership characterization for `compatibilityRegionMeters`. -/
theorem mem_compatibilityRegionMeters {X Y n : Type*} [Fintype X] [Fintype Y]
    [DecidableEq n] (Q : X → Matrix n n ℂ) (P : Y → Matrix n n ℂ) (s t : ℝ) :
    (s, t) ∈ compatibilityRegionMeters Q P ↔ 0 ≤ s ∧ s ≤ 1 ∧ 0 ≤ t ∧ t ≤ 1 ∧
      Matrix.AreCompatibleMeters (Matrix.uniformNoisyMeter Q s) (Matrix.uniformNoisyMeter P t) :=
  by rfl

/-- Compatibility region `CR(I, I)` of `(s, t) ∈ [0, 1]²` where `I_s` and `I_t` are compatible.
-/
def compatibilityRegionChannels (n : Type*) [Fintype n] [DecidableEq n] : Set (ℝ × ℝ) :=
  {st | 0 ≤ st.1 ∧ st.1 ≤ 1 ∧ 0 ≤ st.2 ∧ st.2 ≤ 1 ∧
    Matrix.AreCompatibleChannels (Matrix.depolarizingMap n st.1) (Matrix.depolarizingMap n st.2)}

/-- Definitional expansion of `compatibilityRegionChannels`. -/
theorem compatibilityRegionChannels_def (n : Type*) [Fintype n] [DecidableEq n] :
    compatibilityRegionChannels n = {st | 0 ≤ st.1 ∧ st.1 ≤ 1 ∧ 0 ≤ st.2 ∧ st.2 ≤ 1 ∧
      Matrix.AreCompatibleChannels
        (Matrix.depolarizingMap n st.1) (Matrix.depolarizingMap n st.2)} := by rfl

/-- Membership characterization for `compatibilityRegionChannels`. -/
theorem mem_compatibilityRegionChannels (n : Type*) [Fintype n] [DecidableEq n] (s t : ℝ) :
    (s, t) ∈ compatibilityRegionChannels n ↔ 0 ≤ s ∧ s ≤ 1 ∧ 0 ≤ t ∧ t ≤ 1 ∧
      Matrix.AreCompatibleChannels (Matrix.depolarizingMap n s) (Matrix.depolarizingMap n t) :=
  by rfl

/-- Compatibility region `CR(Q, I)` of `(s, t) ∈ [0, 1]²` where `Q_s` and `I_t` are compatible.
-/
def compatibilityRegionMeterChannel {X n : Type*} [Fintype X] [Fintype n] [DecidableEq n]
    (Q : X → Matrix n n ℂ) : Set (ℝ × ℝ) :=
  {st | 0 ≤ st.1 ∧ st.1 ≤ 1 ∧ 0 ≤ st.2 ∧ st.2 ≤ 1 ∧ Matrix.IsCompatibleMeterChannel
    (Matrix.uniformNoisyMeter Q st.1) (Matrix.depolarizingMap n st.2)}

/-- Definitional expansion of `compatibilityRegionMeterChannel`. -/
theorem compatibilityRegionMeterChannel_def {X n : Type*} [Fintype X] [Fintype n] [DecidableEq n]
    (Q : X → Matrix n n ℂ) : compatibilityRegionMeterChannel Q = {st | 0 ≤ st.1 ∧ st.1 ≤ 1 ∧
    0 ≤ st.2 ∧ st.2 ≤ 1 ∧ Matrix.IsCompatibleMeterChannel (Matrix.uniformNoisyMeter Q st.1)
      (Matrix.depolarizingMap n st.2)} := by rfl

/-- Membership characterization for `compatibilityRegionMeterChannel`. -/
theorem mem_compatibilityRegionMeterChannel {X n : Type*} [Fintype X] [Fintype n] [DecidableEq n]
    (Q : X → Matrix n n ℂ) (s t : ℝ) : (s, t) ∈ compatibilityRegionMeterChannel Q ↔ 0 ≤ s ∧
    s ≤ 1 ∧ 0 ≤ t ∧ t ≤ 1 ∧ Matrix.IsCompatibleMeterChannel (Matrix.uniformNoisyMeter Q s)
      (Matrix.depolarizingMap n t) := by rfl

/-- Extended compatibility region `ECR(Q, P)` over `[m₁ d, 1] × [m₁ d, 1]`. -/
def extCompatibilityRegionMeters {X Y n : Type*} [Fintype X] [Fintype Y] [Fintype n]
    [DecidableEq n] (Q : X → Matrix n n ℂ) (P : Y → Matrix n n ℂ) : Set (ℝ × ℝ) :=
  {st | m₁ (Fintype.card n) ≤ st.1 ∧ st.1 ≤ 1 ∧ m₁ (Fintype.card n) ≤ st.2 ∧ st.2 ≤ 1 ∧
    Matrix.AreCompatibleMeters (Matrix.uniformNoisyMeter Q st.1) (Matrix.uniformNoisyMeter P st.2)}

/-- Definitional expansion of `extCompatibilityRegionMeters`. -/
theorem extCompatibilityRegionMeters_def {X Y n : Type*} [Fintype X] [Fintype Y] [Fintype n]
    [DecidableEq n] (Q : X → Matrix n n ℂ) (P : Y → Matrix n n ℂ) :
    extCompatibilityRegionMeters Q P = {st | m₁ (Fintype.card n) ≤ st.1 ∧ st.1 ≤ 1 ∧
      m₁ (Fintype.card n) ≤ st.2 ∧ st.2 ≤ 1 ∧ Matrix.AreCompatibleMeters
        (Matrix.uniformNoisyMeter Q st.1) (Matrix.uniformNoisyMeter P st.2)} := by rfl

/-- Membership characterization for `extCompatibilityRegionMeters`. -/
theorem mem_extCompatibilityRegionMeters {X Y n : Type*} [Fintype X] [Fintype Y] [Fintype n]
    [DecidableEq n] (Q : X → Matrix n n ℂ) (P : Y → Matrix n n ℂ) (s t : ℝ) :
    (s, t) ∈ extCompatibilityRegionMeters Q P ↔ m₁ (Fintype.card n) ≤ s ∧ s ≤ 1 ∧
      m₁ (Fintype.card n) ≤ t ∧ t ≤ 1 ∧ Matrix.AreCompatibleMeters
        (Matrix.uniformNoisyMeter Q s) (Matrix.uniformNoisyMeter P t) := by rfl

/-- Extended compatibility region `ECR(I, I)` over `[m₂ d, 1] × [m₂ d, 1]`. -/
def extCompatibilityRegionChannels (n : Type*) [Fintype n] [DecidableEq n] : Set (ℝ × ℝ) :=
  {st | m₂ (Fintype.card n) ≤ st.1 ∧ st.1 ≤ 1 ∧ m₂ (Fintype.card n) ≤ st.2 ∧ st.2 ≤ 1 ∧
    Matrix.AreCompatibleChannels (Matrix.depolarizingMap n st.1) (Matrix.depolarizingMap n st.2)}

/-- Definitional expansion of `extCompatibilityRegionChannels`. -/
theorem extCompatibilityRegionChannels_def (n : Type*) [Fintype n] [DecidableEq n] :
    extCompatibilityRegionChannels n = {st | m₂ (Fintype.card n) ≤ st.1 ∧ st.1 ≤ 1 ∧
      m₂ (Fintype.card n) ≤ st.2 ∧ st.2 ≤ 1 ∧ Matrix.AreCompatibleChannels
        (Matrix.depolarizingMap n st.1) (Matrix.depolarizingMap n st.2)} := by rfl

/-- Membership characterization for `extCompatibilityRegionChannels`. -/
theorem mem_extCompatibilityRegionChannels (n : Type*) [Fintype n] [DecidableEq n] (s t : ℝ) :
    (s, t) ∈ extCompatibilityRegionChannels n ↔ m₂ (Fintype.card n) ≤ s ∧ s ≤ 1 ∧
      m₂ (Fintype.card n) ≤ t ∧ t ≤ 1 ∧ Matrix.AreCompatibleChannels
        (Matrix.depolarizingMap n s) (Matrix.depolarizingMap n t) := by rfl

/-- Extended compatibility region `ECR(Q, I)` over `[m₁ d, 1] × [m₂ d, 1]`. -/
def extCompatibilityRegionMeterChannel {X n : Type*} [Fintype X] [Fintype n] [DecidableEq n]
    (Q : X → Matrix n n ℂ) : Set (ℝ × ℝ) :=
  {st | m₁ (Fintype.card n) ≤ st.1 ∧ st.1 ≤ 1 ∧ m₂ (Fintype.card n) ≤ st.2 ∧ st.2 ≤ 1 ∧
    Matrix.IsCompatibleMeterChannel (Matrix.uniformNoisyMeter Q st.1)
      (Matrix.depolarizingMap n st.2)}

/-- Definitional expansion of `extCompatibilityRegionMeterChannel`. -/
theorem extCompatibilityRegionMeterChannel_def {X n : Type*} [Fintype X] [Fintype n]
    [DecidableEq n] (Q : X → Matrix n n ℂ) : extCompatibilityRegionMeterChannel Q =
    {st | m₁ (Fintype.card n) ≤ st.1 ∧ st.1 ≤ 1 ∧ m₂ (Fintype.card n) ≤ st.2 ∧ st.2 ≤ 1 ∧
      Matrix.IsCompatibleMeterChannel (Matrix.uniformNoisyMeter Q st.1)
        (Matrix.depolarizingMap n st.2)} := by rfl

/-- Membership characterization for `extCompatibilityRegionMeterChannel`. -/
theorem mem_extCompatibilityRegionMeterChannel {X n : Type*} [Fintype X] [Fintype n]
    [DecidableEq n] (Q : X → Matrix n n ℂ) (s t : ℝ) :
    (s, t) ∈ extCompatibilityRegionMeterChannel Q ↔ m₁ (Fintype.card n) ≤ s ∧ s ≤ 1 ∧
      m₂ (Fintype.card n) ≤ t ∧ t ≤ 1 ∧ Matrix.IsCompatibleMeterChannel
        (Matrix.uniformNoisyMeter Q s) (Matrix.depolarizingMap n t) := by rfl

private lemma region_inter_Icc_eq {a b : ℝ} (ha : a ≤ 0) (hb : b ≤ 0) (R : ℝ × ℝ → Prop) :
    {st : ℝ × ℝ | 0 ≤ st.1 ∧ st.1 ≤ 1 ∧ 0 ≤ st.2 ∧ st.2 ≤ 1 ∧ R st} =
      {st : ℝ × ℝ | a ≤ st.1 ∧ st.1 ≤ 1 ∧ b ≤ st.2 ∧ st.2 ≤ 1 ∧ R st} ∩
        (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := by
  ext ⟨s, t⟩; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_prod, Set.mem_Icc]
  exact ⟨fun ⟨hs0, hs1, ht0, ht1, h⟩ ↦ ⟨⟨ha.trans hs0, hs1, hb.trans ht0, ht1, h⟩,
    ⟨⟨hs0, hs1⟩, ⟨ht0, ht1⟩⟩⟩, fun ⟨⟨_, _, _, _, h⟩, ⟨⟨hs0, hs1⟩, ⟨ht0, ht1⟩⟩⟩ ↦
    ⟨hs0, hs1, ht0, ht1, h⟩⟩

/-- `CR(Q, P) = ECR(Q, P) ∩ ([0, 1] ×ˢ [0, 1])` when `2 ≤ Fintype.card n`. -/
theorem compatibilityRegionMeters_eq_inter {X Y n : Type*} [Fintype X] [Fintype Y] [Fintype n]
    [DecidableEq n] (hcard : 2 ≤ Fintype.card n)
    (Q : X → Matrix n n ℂ) (P : Y → Matrix n n ℂ) :
    compatibilityRegionMeters Q P =
      extCompatibilityRegionMeters Q P ∩ (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := by
  have hm₁ := (m₁_lt_zero hcard).le
  rw [compatibilityRegionMeters_def, extCompatibilityRegionMeters_def]
  exact region_inter_Icc_eq hm₁ hm₁ _

/-- `CR(I, I) = ECR(I, I) ∩ ([0, 1] ×ˢ [0, 1])` when `2 ≤ Fintype.card n`. -/
theorem compatibilityRegionChannels_eq_inter (n : Type*) [Fintype n] [DecidableEq n]
    (hcard : 2 ≤ Fintype.card n) : compatibilityRegionChannels n =
    extCompatibilityRegionChannels n ∩ (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := by
  have hm₂ := (m₂_lt_zero hcard).le
  rw [compatibilityRegionChannels_def, extCompatibilityRegionChannels_def]
  exact region_inter_Icc_eq hm₂ hm₂ _

/-- `CR(Q, I) = ECR(Q, I) ∩ ([0, 1] ×ˢ [0, 1])` when `2 ≤ Fintype.card n`. -/
theorem compatibilityRegionMeterChannel_eq_inter {X n : Type*} [Fintype X] [Fintype n]
    [DecidableEq n] (hcard : 2 ≤ Fintype.card n) (Q : X → Matrix n n ℂ) :
    compatibilityRegionMeterChannel Q =
      extCompatibilityRegionMeterChannel Q ∩ (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := by
  rw [compatibilityRegionMeterChannel_def, extCompatibilityRegionMeterChannel_def]
  exact region_inter_Icc_eq (m₁_lt_zero hcard).le (m₂_lt_zero hcard).le _

private lemma adjointMap_depolarizingMap_comp_sharp {X n : Type*} [Fintype X] [Fintype n]
    [DecidableEq n] {Q : X → Matrix n n ℂ} (hQ : Matrix.IsSharpPOVM Q) (r : ℝ) :
    (fun x ↦ Matrix.adjointMap (Matrix.depolarizingMap n r) (Q x)) =
      Matrix.uniformNoisyMeter Q r := by
  ext x i j
  rw [Matrix.adjointMap_depolarizingMap, Matrix.uniformNoisyMeter_eq_depolarizingMap_of_sharp hQ]

/-- Extended chain inclusion `ECR(I, I) ⊆ ECR(Q, I)` for sharp `Q` when `2 ≤ Fintype.card n`. -/
theorem extCompatibilityRegionChannels_subset_meterChannel {X n : Type*} [Fintype X] [Fintype n]
    [DecidableEq n] (hcard : 2 ≤ Fintype.card n) {Q : X → Matrix n n ℂ}
    (hQ : Matrix.IsSharpPOVM Q) :
    extCompatibilityRegionChannels n ⊆ extCompatibilityRegionMeterChannel Q := by
  rintro ⟨s, t⟩ ⟨hs0, hs1, ht0, ht1, hcomp⟩
  refine ⟨(m₁_le_m₂ hcard).trans hs0, hs1, ht0, ht1, ?_⟩
  have hmc := hcomp.isCompatibleMeterChannel hQ.isPOVM
  rwa [adjointMap_depolarizingMap_comp_sharp hQ] at hmc

/-- Extended chain inclusion `ECR(Q, I) ⊆ ECR(Q, P)` for sharp `Q`, `P` when
`2 ≤ Fintype.card n`. -/
theorem extCompatibilityRegionMeterChannel_subset_meters {X Y n : Type*} [Fintype X] [Fintype Y]
    [Fintype n] [DecidableEq n] (hcard : 2 ≤ Fintype.card n) {Q : X → Matrix n n ℂ}
    {P : Y → Matrix n n ℂ} (hP : Matrix.IsSharpPOVM P) :
    extCompatibilityRegionMeterChannel Q ⊆ extCompatibilityRegionMeters Q P := by
  rintro ⟨s, t⟩ ⟨hs0, hs1, ht0, ht1, hcomp⟩
  refine ⟨hs0, hs1, (m₁_le_m₂ hcard).trans ht0, ht1, ?_⟩
  have hm := hcomp.areCompatibleMeters hP.isPOVM
  rwa [adjointMap_depolarizingMap_comp_sharp hP] at hm

/-- Chain inclusion `CR(I, I) ⊆ CR(Q, I)` for any sharp meter `Q`. -/
theorem compatibilityRegionChannels_subset_meterChannel {X n : Type*} [Fintype X] [Fintype n]
    [DecidableEq n] {Q : X → Matrix n n ℂ} (hQ : Matrix.IsSharpPOVM Q) :
    compatibilityRegionChannels n ⊆ compatibilityRegionMeterChannel Q := by
  rintro ⟨s, t⟩ ⟨hs0, hs1, ht0, ht1, hcomp⟩
  refine ⟨hs0, hs1, ht0, ht1, ?_⟩
  have hmc := hcomp.isCompatibleMeterChannel hQ.isPOVM
  rwa [adjointMap_depolarizingMap_comp_sharp hQ] at hmc

/-- Chain inclusion `CR(Q, I) ⊆ CR(Q, P)` for any sharp meter `P`. -/
theorem compatibilityRegionMeterChannel_subset_meters {X Y n : Type*} [Fintype X] [Fintype Y]
    [Fintype n] [DecidableEq n] {Q : X → Matrix n n ℂ} {P : Y → Matrix n n ℂ}
    (hP : Matrix.IsSharpPOVM P) :
    compatibilityRegionMeterChannel Q ⊆ compatibilityRegionMeters Q P := by
  rintro ⟨s, t⟩ ⟨hs0, hs1, ht0, ht1, hcomp⟩
  refine ⟨hs0, hs1, ht0, ht1, ?_⟩
  have hm := hcomp.areCompatibleMeters hP.isPOVM
  rwa [adjointMap_depolarizingMap_comp_sharp hP] at hm

/-- Unitary equivalence of any sharp meter `Q : X → Matrix n n ℂ` to the standard computational
basis projectors `Matrix.stdProj (Fintype.card n)` on `ZMod (Fintype.card n)`. -/
theorem exists_unitary_conj_eq_stdProj {X n : Type*} [Fintype X] [Fintype n] [DecidableEq n]
    [NeZero (Fintype.card n)] {Q : X → Matrix n n ℂ} (hQ : Matrix.IsSharpPOVM Q) :
    ∃ (e : X ≃ ZMod (Fintype.card n)) (U : Matrix n (ZMod (Fintype.card n)) ℂ),
      Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ ∀ x, Q x = U * Matrix.stdProj (Fintype.card n) (e x) * Uᴴ := by
  classical
  obtain ⟨b, hb⟩ := (Matrix.isSharpPOVM_iff_exists_orthonormalBasis Q).mp hQ
  have hcardX : Fintype.card X = Fintype.card (ZMod (Fintype.card n)) := by
    rw [hQ.card_eq, ZMod.card]
  let e : X ≃ ZMod (Fintype.card n) := Fintype.equivOfCardEq hcardX
  let U : Matrix n (ZMod (Fintype.card n)) ℂ := Matrix.of fun i z ↦ b (e.symm z) i
  have hUU1 : Uᴴ * U = 1 := by
    ext z₁ z₂; rw [Matrix.mul_apply, Matrix.one_apply]
    have hdot : (∑ i : n, Uᴴ z₁ i * U i z₂) = ⟪b (e.symm z₁), b (e.symm z₂)⟫_ℂ := by
      simp only [U, Matrix.conjTranspose_apply, Matrix.of_apply, PiLp.inner_apply,
        RCLike.inner_apply, starRingEnd_apply]
      exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    rw [hdot, orthonormal_iff_ite.mp b.orthonormal]; simp
  have hUU2 : U * Uᴴ = 1 := by
    have hsum : U * Uᴴ = ∑ x : X, Matrix.ketBraProj (b x) := by
      ext i j; rw [Matrix.mul_apply, Matrix.sum_apply,
        ← Equiv.sum_comp e.symm (fun x ↦ Matrix.ketBraProj (b x) i j)]
      simp only [U, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.ketBraProj_apply]
    rw [hsum, Matrix.sum_ketBraProj_orthonormalBasis]
  refine ⟨e, U, hUU1, hUU2, fun x ↦ ?_⟩
  rw [hb x, Matrix.stdProj_eq_single]; ext i j
  rw [Matrix.ketBraProj_apply, Matrix.mul_assoc, Matrix.mul_apply, Finset.sum_eq_single (e x)]
  · rw [Matrix.mul_apply, Finset.sum_eq_single (e x)]
    · simp [U]
    · intro k _ hk; simp [Ne.symm hk]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · intro k _ hk
    have h0 : (Matrix.single (e x) (e x) (1 : ℂ) * Uᴴ) k j = 0 := by
      rw [Matrix.mul_apply]; exact Finset.sum_eq_zero fun r _ ↦ by simp [Ne.symm hk]
    rw [h0, mul_zero]
  · intro h; exact (h (Finset.mem_univ _)).elim

end CompatibilityRegions

end Papers.arxiv_2502_19871
