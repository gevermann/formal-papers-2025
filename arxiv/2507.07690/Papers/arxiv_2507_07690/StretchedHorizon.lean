module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harpreet Singh, Malay K. Nandy, "Trapped
   string states in AdS$_5$ black hole geometry: A path toward Hawking radiation",
   arXiv:2507.07690 (v1), https://arxiv.org/abs/2507.07690. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Order.Interval.Set.Defs
public import Papers.arxiv_2507_07690.QuantumDynamics

import Mathlib.Topology.Order.IntermediateValue

/-!
# Existence of the Stretched Horizon: Cases I, II, and III

Formalization of Section 6 (*Existence of Stretched Horizon*, lines 437--667 of
`Singh-Nandy-10july2025.tex`, `arXiv:2507.07690v1`) in the Schwarzschild limit $\lambda = 0$
under standard Lean axioms:

- Common harmonic-oscillator positivity criteria (`shoEnergy_pos_iff`,
  `shoEnergy_physical_pos_of_alpha1_nonpos`) and the algebraic threshold
  `thresholdRatio = (91 + 11 √97) / 192` (`radicalThreshold_iff`);
- Case I ($\alpha_1 = 0$, Section 6.1): exteriority of both roots (Eqs. (42) and (43)), positivity
  on the upper branch iff $s > \text{thresholdRatio}$, negativity on the lower branch, and
  existence of stretched-horizon oscillator modes;
- Case II ($\alpha_1 < 0$, Section 6.2): necessity of $q > \text{thresholdRatio}$, refutation of
  unconditional sufficiency at $q = 2, p = 10$, sharp repaired equivalence `caseII_alpha3_pos_iff`,
  and existence of stretched-horizon modes;
- Case III ($\alpha_1 > 0, \alpha_2^2 > 4\alpha_1\alpha_3$, Section 6.3): sufficiency of
  $\sigma > \text{thresholdRatio}$, refutation of necessity at $\rho = 0.8, \sigma = 1.01$,
  reduction of Eq. (62) to Eq. (63) (`caseIIIF`), full sign analysis for $\rho \in (0, 2/3]$
  (Fig. 2) and $\rho \in (2/3, 1)$ including $\rho = 0.7, 0.8, 0.9$
  (Fig. 1), and existence of stretched-horizon modes.
-/

public section

noncomputable section

open Set

namespace Papers.arxiv_2507_07690

/-! ### 1. Harmonic Oscillator Positivity and the Radical Threshold -/

private theorem lt_sq_of_sqrt_lt {μ r₀ : ℝ} (hr₀ : Real.sqrt μ < r₀) : μ < r₀ ^ 2 := by
  have hr₀_pos : 0 < r₀ := lt_of_le_of_lt (Real.sqrt_nonneg μ) hr₀
  rcases le_or_gt μ 0 with hμ | hμ
  · exact lt_of_le_of_lt hμ (sq_pos_of_pos hr₀_pos)
  · exact (Real.sqrt_lt' hr₀_pos).mp hr₀

private theorem sqrt_mul_sq_nonneg {a b : ℝ} (hb : 0 ≤ b) :
    Real.sqrt (a * b ^ 2) = b * Real.sqrt a := by
  rw [mul_comm, Real.sqrt_mul (sq_nonneg b), Real.sqrt_sq hb]

/-- Exact characterization of `shoEnergy > 0` for `α' > 0` and `α₃ > 0`:
`shoEnergy α' α₁ α₂ α₃ > 0 ↔ 4 * α₁ * α₃ < α₂ ^ 2`. -/
theorem shoEnergy_pos_iff {α' α₁ α₂ α₃ : ℝ} (hα' : 0 < α') (hα₃ : 0 < α₃) :
    0 < shoEnergy α' α₁ α₂ α₃ ↔ 4 * α₁ * α₃ < α₂ ^ 2 := by
  have hs : 0 < 2 * Real.sqrt (Real.pi * α') := by positivity
  rw [shoEnergy_apply, div_pos_iff_of_pos_right hs, sub_pos, lt_div_iff₀ (by positivity)]
  constructor <;> intro h <;> linarith

/-- When `α' > 0`, `α₃ > 0`, and `α₁ ≤ 0`, `shoEnergy` is always nonnegative. -/
theorem shoEnergy_nonneg_of_alpha1_nonpos {α' α₁ α₂ α₃ : ℝ} (hα' : 0 < α') (hα₃ : 0 < α₃)
    (hα₁ : α₁ ≤ 0) : 0 ≤ shoEnergy α' α₁ α₂ α₃ := by
  rw [shoEnergy_apply]
  have hs : 0 < 2 * Real.sqrt (Real.pi * α') := by positivity
  have h1 : 0 ≤ α₂ ^ 2 / (4 * α₃) := div_nonneg (sq_nonneg α₂) (by positivity)
  exact div_nonneg (by linarith) hs.le

/-- When `α' > 0`, `α₃ > 0`, and `α₁ < 0`, `shoEnergy` is strictly positive. -/
theorem shoEnergy_pos_of_alpha1_neg {α' α₁ α₂ α₃ : ℝ} (hα' : 0 < α') (hα₃ : 0 < α₃)
    (hα₁ : α₁ < 0) : 0 < shoEnergy α' α₁ α₂ α₃ := by
  rw [shoEnergy_pos_iff hα' hα₃]
  have h1 : 4 * α₁ * α₃ < 0 := by nlinarith
  linarith [sq_nonneg α₂]

/-- When `α' > 0`, `α₃ > 0`, and `α₁ ≤ 0`, `shoEnergy` is strictly positive provided either
`α₁ < 0` or `α₂ ≠ 0` (the sharp condition for `α₁ = 0`). -/
theorem shoEnergy_pos_of_alpha1_nonpos {α' α₁ α₂ α₃ : ℝ} (hα' : 0 < α') (hα₃ : 0 < α₃)
    (hα₁ : α₁ ≤ 0) (h12 : α₁ < 0 ∨ α₂ ≠ 0) : 0 < shoEnergy α' α₁ α₂ α₃ := by
  rw [shoEnergy_pos_iff hα' hα₃]
  rcases h12 with hneg | h2
  · have h1 : 4 * α₁ * α₃ < 0 := by nlinarith
    linarith [sq_nonneg α₂]
  · have h1 : 4 * α₁ * α₃ ≤ 0 := by nlinarith
    exact lt_of_le_of_lt h1 (sq_pos_of_ne_zero h2)

/-- Equivalent statement of `shoEnergy_pos_iff` when `α₁ > 0`. -/
theorem shoEnergy_pos_iff_of_alpha1_pos {α' α₁ α₂ α₃ : ℝ} (hα' : 0 < α') (hα₃ : 0 < α₃)
    (_hα₁ : 0 < α₁) : 0 < shoEnergy α' α₁ α₂ α₃ ↔ 4 * α₁ * α₃ < α₂ ^ 2 :=
  shoEnergy_pos_iff hα' hα₃

/-- For the physical potential coefficients (Eqs. (35)--(37)) in the exterior `r₀ > √μ`
with `μ > 0`, `λ ≥ 0`, `ε ≠ 0`, vanishing `α₁ = 0` and positive curvature `α₃ > 0` imply
`α₂ ≠ 0`. -/
theorem alpha2_ne_zero_of_alpha1_eq_zero_of_alpha3_pos {μ lam r₀ κ ε : ℝ} (hμ : 0 < μ)
    (hlam : 0 ≤ lam) (hr₀ : Real.sqrt μ < r₀) (hε : ε ≠ 0)
    (h1 : alpha1 μ lam r₀ κ ε = 0) (h3 : 0 < alpha3 μ lam r₀ κ ε) :
    alpha2 μ lam r₀ κ ε ≠ 0 := by
  intro h2
  have hf_pos : 0 < ads5MetricFn μ lam r₀ := ads5MetricFn_pos_of_gt_sqrt hlam hr₀
  rw [ads5MetricFn_apply] at hf_pos
  rw [alpha1_apply] at h1
  rw [alpha2_apply] at h2
  let f₀ : ℝ := 1 - μ / r₀ ^ 2 + lam * r₀ ^ 2
  have hf : f₀ ≠ 0 := hf_pos.ne'
  have hr₀_pos : 0 < r₀ := lt_of_le_of_lt (Real.sqrt_nonneg μ) hr₀
  have hr₀_ne : r₀ ≠ 0 := hr₀_pos.ne'
  change κ / (r₀ ^ 2 * f₀) - ε ^ 2 / f₀ ^ 2 = 0 at h1
  have hκf : κ * f₀ = ε ^ 2 * r₀ ^ 2 := by field_simp [hr₀_ne, hf] at h1; linarith
  change 4 * ε ^ 2 * (μ + lam * r₀ ^ 4) / (r₀ ^ 3 * f₀ ^ 3) -
      2 * κ * (1 + 2 * lam * r₀ ^ 2) / (r₀ ^ 3 * f₀ ^ 2) = 0 at h2
  have h2num : 2 * ε ^ 2 * (2 * μ - r₀ ^ 2) = 0 := by
    field_simp [hr₀_ne, hf] at h2
    linear_combination h2 + 2 * (1 + 2 * lam * r₀ ^ 2) * hκf
  have hr2_eq : r₀ ^ 2 = 2 * μ := by
    have hε2 : 2 * ε ^ 2 ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero 2 hε)
    linarith [(mul_eq_zero.mp h2num).resolve_left hε2]
  have h4 : r₀ ^ 4 = 4 * μ ^ 2 := by rw [show r₀ ^ 4 = (r₀ ^ 2) ^ 2 by ring, hr2_eq]; ring
  have h6 : r₀ ^ 6 = 8 * μ ^ 3 := by rw [show r₀ ^ 6 = (r₀ ^ 2) ^ 3 by ring, hr2_eq]; ring
  have h8 : r₀ ^ 8 = 16 * μ ^ 4 := by rw [show r₀ ^ 8 = (r₀ ^ 2) ^ 4 by ring, hr2_eq]; ring
  have hκ_eq : κ = ε ^ 2 * r₀ ^ 2 / f₀ := (eq_div_iff hf).mpr hκf
  have h3_eq : alpha3 μ lam r₀ κ ε =
      -4 * ε ^ 2 * μ ^ 2 * (1 + 4 * μ * lam) / (r₀ ^ 6 * f₀ ^ 4) := by
    rw [alpha3_apply]
    change κ * (6 * μ * lam * r₀ ^ 2 + μ + 10 * lam ^ 2 * r₀ ^ 6 + 9 * lam * r₀ ^ 4 +
        3 * r₀ ^ 2) / (r₀ ^ 6 * f₀ ^ 3) - 2 * ε ^ 2 * (3 * μ ^ 2 + 16 * μ * lam * r₀ ^ 4 +
        3 * μ * r₀ ^ 2 + 5 * lam ^ 2 * r₀ ^ 8 - lam * r₀ ^ 6) / (r₀ ^ 6 * f₀ ^ 4) =
      -4 * ε ^ 2 * μ ^ 2 * (1 + 4 * μ * lam) / (r₀ ^ 6 * f₀ ^ 4)
    rw [hκ_eq]
    field_simp [hr₀_ne, hf]
    rw [h8, h6, h4, hr2_eq]; ring
  have hden_pos : 0 < r₀ ^ 6 * f₀ ^ 4 := mul_pos (pow_pos hr₀_pos 6) (pow_pos hf_pos 4)
  have hpos_neg : 0 < 4 * ε ^ 2 * μ ^ 2 * (1 + 4 * μ * lam) := by
    have hε2 : 0 < ε ^ 2 := sq_pos_of_ne_zero hε
    have h14 : 0 < 1 + 4 * μ * lam := by positivity
    positivity
  have hnum_neg : -4 * ε ^ 2 * μ ^ 2 * (1 + 4 * μ * lam) < 0 := by linarith
  have : alpha3 μ lam r₀ κ ε < 0 := by rw [h3_eq]; exact div_neg_of_neg_of_pos hnum_neg hden_pos
  linarith

/-- For the physical potential coefficients (Eqs. (35)--(37)) with `μ > 0`, `λ ≥ 0`,
`r₀ > √μ`, `ε ≠ 0`, `α' > 0`, and `α₃ > 0`, `α₁ ≤ 0` unconditionally guarantees `shoEnergy > 0`
(line 441). -/
theorem shoEnergy_physical_pos_of_alpha1_nonpos {α' μ lam r₀ κ ε : ℝ} (hα' : 0 < α')
    (hμ : 0 < μ) (hlam : 0 ≤ lam) (hr₀ : Real.sqrt μ < r₀) (hε : ε ≠ 0)
    (h1 : alpha1 μ lam r₀ κ ε ≤ 0) (h3 : 0 < alpha3 μ lam r₀ κ ε) :
    0 < shoEnergy α' (alpha1 μ lam r₀ κ ε) (alpha2 μ lam r₀ κ ε) (alpha3 μ lam r₀ κ ε) := by
  refine shoEnergy_pos_of_alpha1_nonpos hα' h3 h1 ?_
  rcases lt_or_eq_of_le h1 with hneg | heq
  · exact Or.inl hneg
  · exact Or.inr (alpha2_ne_zero_of_alpha1_eq_zero_of_alpha3_pos hμ hlam hr₀ hε heq h3)

/-- Critical ratio `(91 + 11 √97) / 192 ≈ 1.03822` appearing in Cases I--III. -/
def thresholdRatio : ℝ := (91 + 11 * Real.sqrt 97) / 192

theorem thresholdRatio_def : thresholdRatio = (91 + 11 * Real.sqrt 97) / 192 := by rfl

@[simp] theorem thresholdRatio_apply : thresholdRatio = (91 + 11 * Real.sqrt 97) / 192 := by rfl

/-- `1 < thresholdRatio`. -/
theorem one_lt_thresholdRatio : 1 < thresholdRatio := by
  have hs : 101 / 11 < Real.sqrt 97 := Real.lt_sqrt_of_sq_lt (by norm_num)
  rw [thresholdRatio_apply]; linarith

/-- Numerical enclosure `1.0382 < thresholdRatio < 1.0383` (matching `≈ 1.03822`). -/
theorem thresholdRatio_bounds : 1.0382 < thresholdRatio ∧ thresholdRatio < 1.0383 := by
  have hlo : 108.3344 / 11 < Real.sqrt 97 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hhi : Real.sqrt 97 < 108.3536 / 11 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  rw [thresholdRatio_apply]; exact ⟨by linarith, by linarith⟩

/-- Exact equivalence for the radical inequality Eq. (45) / Eq. (52) / Eq. (59):
for `s > 1`,
`24 s² + 24 s √(s(s-1)) - 22 s - 10 √(s(s-1)) - 6 > 0 ↔ s > thresholdRatio`. -/
theorem radicalThreshold_iff {s : ℝ} (hs : 1 < s) :
    0 < 24 * s ^ 2 + 24 * s * Real.sqrt (s * (s - 1)) - 22 * s -
        10 * Real.sqrt (s * (s - 1)) - 6 ↔ thresholdRatio < s := by
  let R : ℝ := Real.sqrt (s * (s - 1))
  have hss : 0 < s * (s - 1) := mul_pos (by linarith) (by linarith)
  have hR_pos : 0 < R := Real.sqrt_pos.mpr hss
  have hR2 : R ^ 2 = s * (s - 1) := Real.sq_sqrt hss.le
  have hA_pos : 0 < (24 * s - 10) * R := mul_pos (by linarith) hR_pos
  let B : ℝ := 24 * s ^ 2 - 22 * s - 6
  have hsplit : 24 * s ^ 2 + 24 * s * R - 22 * s - 10 * R - 6 = (24 * s - 10) * R + B := by
    dsimp [B]; ring
  have hsq_diff : ((24 * s - 10) * R) ^ 2 - B ^ 2 = 4 * (96 * s ^ 2 - 91 * s - 9) := by
    calc ((24 * s - 10) * R) ^ 2 - B ^ 2 = (24 * s - 10) ^ 2 * R ^ 2 - B ^ 2 := by ring
      _ = (24 * s - 10) ^ 2 * (s * (s - 1)) - (24 * s ^ 2 - 22 * s - 6) ^ 2 := by rw [hR2]
      _ = 4 * (96 * s ^ 2 - 91 * s - 9) := by ring
  have hfac : 96 * s ^ 2 - 91 * s - 9 =
      96 * (s - (91 - 11 * Real.sqrt 97) / 192) * (s - thresholdRatio) := by
    rw [thresholdRatio_apply]
    have h97 : Real.sqrt 97 ^ 2 = 97 := Real.sq_sqrt (by norm_num)
    linear_combination 11 ^ 2 / 384 * h97
  have hsqrt97_gt : 9 < Real.sqrt 97 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hs_sub : 0 < s - (91 - 11 * Real.sqrt 97) / 192 := by linarith
  have hquad_iff : 0 < 96 * s ^ 2 - 91 * s - 9 ↔ thresholdRatio < s := by
    rw [hfac, mul_pos_iff_of_pos_left (mul_pos (by norm_num) hs_sub), sub_pos]
  rw [hsplit]
  rcases le_or_gt 0 B with hB | hB
  · refine ⟨fun _ ↦ ?_, fun _ ↦ by linarith⟩
    by_contra hle; push Not at hle
    have h104 : s < 1.04 := lt_of_le_of_lt hle (lt_trans thresholdRatio_bounds.2 (by norm_num))
    have hinc : B - (24 * (1.04 : ℝ) ^ 2 - 22 * 1.04 - 6) =
        (s - 1.04) * (24 * (s + 1.04) - 22) := by dsimp [B]; ring
    have hmul : (s - 1.04) * (24 * (s + 1.04) - 22) < 0 :=
      mul_neg_of_neg_of_pos (by linarith) (by linarith)
    linarith
  · have hid : ((24 * s - 10) * R) ^ 2 - B ^ 2 =
        ((24 * s - 10) * R - B) * ((24 * s - 10) * R + B) := by ring
    have hpos_iff : 0 < (24 * s - 10) * R + B ↔ 0 < ((24 * s - 10) * R) ^ 2 - B ^ 2 := by
      rw [hid, mul_pos_iff_of_pos_left (by linarith)]
    rw [hpos_iff, hsq_diff, mul_pos_iff_of_pos_left (by norm_num), hquad_iff]

/-! ### 2. Case I: `α₁ = 0` (`λ = 0` Schwarzschild limit, lines 458--490) -/

/-- For `μ > 0` and `r₀ > √μ`, `α₁ = 0` (at `λ = 0`) is equivalent to
`ε² r₀⁴ - κ r₀² + κ μ = 0`. -/
theorem alpha1_zero_iff {μ r₀ κ ε : ℝ} (_hμ : 0 < μ) (hr₀ : Real.sqrt μ < r₀) :
    alpha1 μ 0 r₀ κ ε = 0 ↔ ε ^ 2 * r₀ ^ 4 - κ * r₀ ^ 2 + κ * μ = 0 := by
  have hr₀_pos : 0 < r₀ := lt_of_le_of_lt (Real.sqrt_nonneg μ) hr₀
  have hD : 0 < r₀ ^ 2 - μ := sub_pos.mpr (lt_sq_of_sqrt_lt hr₀)
  have heq : alpha1 μ 0 r₀ κ ε = -(ε ^ 2 * r₀ ^ 4 - κ * r₀ ^ 2 + κ * μ) / (r₀ ^ 2 - μ) ^ 2 := by
    rw [alpha1_apply]; field_simp [hr₀_pos.ne', hD.ne']; ring
  rw [heq, div_eq_zero_iff, neg_eq_zero, or_iff_left (pow_ne_zero 2 hD.ne')]

/-- In Case I (`α₁ = 0`), exteriority `r₀ > √μ` forces `κ ≥ 4 ε² μ`. -/
theorem caseI_kappa_ge_of_alpha1_zero {μ r₀ κ ε : ℝ} (hμ : 0 < μ) (hr₀ : Real.sqrt μ < r₀)
    (h1 : alpha1 μ 0 r₀ κ ε = 0) : 4 * ε ^ 2 * μ ≤ κ := by
  have hq : ε ^ 2 * r₀ ^ 4 - κ * r₀ ^ 2 + κ * μ = 0 := (alpha1_zero_iff hμ hr₀).mp h1
  have hD : 0 < r₀ ^ 2 - μ := sub_pos.mpr (lt_sq_of_sqrt_lt hr₀)
  have hid : (κ - 4 * ε ^ 2 * μ) * (r₀ ^ 2 - μ) =
      ε ^ 2 * (r₀ ^ 2 - 2 * μ) ^ 2 - (ε ^ 2 * r₀ ^ 4 - κ * r₀ ^ 2 + κ * μ) := by ring
  have hnonneg : 0 ≤ (κ - 4 * ε ^ 2 * μ) * (r₀ ^ 2 - μ) := by
    rw [hid, hq, sub_zero]; positivity
  linarith [nonneg_of_mul_nonneg_left hnonneg hD]

/-- When `α₁ = 0` and `α₃ > 0` (at `λ = 0`) with `μ > 0`, `ε ≠ 0`, and `r₀ > √μ`, the angular
separation constant satisfies the strict inequality `4 ε² μ < κ` (line 465). -/
theorem caseI_kappa_gt_of_alpha1_zero_of_alpha3_pos {μ r₀ κ ε : ℝ} (hμ : 0 < μ) (hε : ε ≠ 0)
    (hr₀ : Real.sqrt μ < r₀) (h1 : alpha1 μ 0 r₀ κ ε = 0)
    (h3 : 0 < alpha3 μ 0 r₀ κ ε) : 4 * ε ^ 2 * μ < κ := by
  have hge := caseI_kappa_ge_of_alpha1_zero hμ hr₀ h1
  refine lt_of_le_of_ne hge (fun heq ↦ ?_)
  have hq : ε ^ 2 * r₀ ^ 4 - κ * r₀ ^ 2 + κ * μ = 0 := (alpha1_zero_iff hμ hr₀).mp h1
  have hsq : ε ^ 2 * (r₀ ^ 2 - 2 * μ) ^ 2 = 0 := by
    rw [← heq] at hq; linear_combination hq
  have hr2 : r₀ ^ 2 = 2 * μ := by
    have h0 := (mul_eq_zero.mp hsq).resolve_left (pow_ne_zero 2 hε)
    linarith [sq_eq_zero_iff.mp h0]
  have h2_0 : alpha2 μ 0 r₀ κ ε = 0 := by
    have hr₀_pos : 0 < r₀ := lt_of_le_of_lt (Real.sqrt_nonneg μ) hr₀
    have hD : 0 < r₀ ^ 2 - μ := sub_pos.mpr (lt_sq_of_sqrt_lt hr₀)
    rw [alpha2_apply]
    field_simp [hr₀_pos.ne', hD.ne']
    rw [← heq, hr2]
    ring
  exact alpha2_ne_zero_of_alpha1_eq_zero_of_alpha3_pos hμ le_rfl hr₀ hε h1 h3 h2_0

private theorem trappingRadius_gt_of_ratio {μ r₀ c κ ε : ℝ} (_hμ : 0 < μ) (hc : 0 < c)
    (hε : ε ≠ 0) (hr₀ : Real.sqrt μ < r₀) (h2μ : c * (2 * μ) < r₀ ^ 2)
    (hcκ : ε ^ 2 * r₀ ^ 4 = c * κ * (r₀ ^ 2 - μ)) (h3 : 0 < alpha3 μ 0 r₀ κ ε) :
    r₀ < trappingRadius r₀ (alpha2 μ 0 r₀ κ ε) (alpha3 μ 0 r₀ κ ε) := by
  have hr₀_pos : 0 < r₀ := lt_of_le_of_lt (Real.sqrt_nonneg μ) hr₀
  have hD : 0 < r₀ ^ 2 - μ := sub_pos.mpr (lt_sq_of_sqrt_lt hr₀)
  have hκ_eq : κ = ε ^ 2 * r₀ ^ 4 / (c * (r₀ ^ 2 - μ)) := by
    field_simp [hc.ne', hD.ne']; linear_combination hcκ.symm
  have hα₂_eq : alpha2 μ 0 r₀ κ ε =
      2 * ε ^ 2 * r₀ ^ 3 * (c * (2 * μ) - r₀ ^ 2) / (c * (r₀ ^ 2 - μ) ^ 3) := by
    rw [alpha2_apply, hκ_eq]; field_simp [hr₀_pos.ne', hD.ne', hc.ne']; ring
  have hα₂_neg : alpha2 μ 0 r₀ κ ε < 0 := by
    rw [hα₂_eq]
    refine div_neg_of_neg_of_pos ?_ (mul_pos hc (pow_pos hD 3))
    exact mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr h2μ)
  rw [trappingRadius_apply]
  have hdiv : alpha2 μ 0 r₀ κ ε / (2 * alpha3 μ 0 r₀ κ ε) < 0 :=
    div_neg_of_neg_of_pos hα₂_neg (by positivity)
  linarith

/-- Upper root `r₀² = 2 s μ + 2 √(s μ² (s - 1))` of Eq. (43) / Eq. (50) / Eq. (57). -/
def caseUpperRootSq (μ s : ℝ) : ℝ := 2 * s * μ + 2 * Real.sqrt (s * μ ^ 2 * (s - 1))

theorem caseUpperRootSq_def (μ s : ℝ) :
    caseUpperRootSq μ s = 2 * s * μ + 2 * Real.sqrt (s * μ ^ 2 * (s - 1)) := by rfl

@[simp] theorem caseUpperRootSq_apply (μ s : ℝ) :
    caseUpperRootSq μ s = 2 * s * μ + 2 * Real.sqrt (s * μ ^ 2 * (s - 1)) := by rfl

/-- Lower root `r₀² = 2 s μ - 2 √(s μ² (s - 1))` of Eq. (43). -/
def caseLowerRootSq (μ s : ℝ) : ℝ := 2 * s * μ - 2 * Real.sqrt (s * μ ^ 2 * (s - 1))

theorem caseLowerRootSq_def (μ s : ℝ) :
    caseLowerRootSq μ s = 2 * s * μ - 2 * Real.sqrt (s * μ ^ 2 * (s - 1)) := by rfl

@[simp] theorem caseLowerRootSq_apply (μ s : ℝ) :
    caseLowerRootSq μ s = 2 * s * μ - 2 * Real.sqrt (s * μ ^ 2 * (s - 1)) := by rfl

/-- The lower root Eq. (43) strictly exceeds the Schwarzschild horizon `μ`:
`μ < caseLowerRootSq μ s` for all `μ > 0` and `s > 1`. -/
theorem mu_lt_caseLowerRootSq {μ s : ℝ} (hμ : 0 < μ) (hs : 1 < s) :
    μ < caseLowerRootSq μ s := by
  rw [caseLowerRootSq_apply]
  have hpos : 0 < (2 * s - 1) * μ / 2 := div_pos (mul_pos (by linarith) hμ) two_pos
  have hlt : Real.sqrt (s * μ ^ 2 * (s - 1)) < (2 * s - 1) * μ / 2 := by
    refine (Real.sqrt_lt' hpos).mpr ?_
    have hdiff : ((2 * s - 1) * μ / 2) ^ 2 - s * μ ^ 2 * (s - 1) = μ ^ 2 / 4 := by ring
    linarith [sq_pos_of_pos hμ]
  linarith

/-- The upper root Eq. (43) strictly exceeds the Schwarzschild horizon `μ`:
`μ < caseUpperRootSq μ s` for all `μ > 0` and `s > 1`. -/
theorem mu_lt_caseUpperRootSq {μ s : ℝ} (hμ : 0 < μ) (hs : 1 < s) :
    μ < caseUpperRootSq μ s := by
  have h1 := mu_lt_caseLowerRootSq hμ hs
  rw [caseLowerRootSq_apply] at h1
  rw [caseUpperRootSq_apply]
  linarith [Real.sqrt_nonneg (s * μ ^ 2 * (s - 1))]

private theorem two_mu_lt_caseUpperRootSq {μ s : ℝ} (hμ : 0 < μ) (hs : 1 < s) :
    2 * μ < caseUpperRootSq μ s := by
  rw [caseUpperRootSq_apply]
  have h1 : 2 * μ < 2 * s * μ := by nlinarith
  linarith [Real.sqrt_nonneg (s * μ ^ 2 * (s - 1))]

/-- Agreement of `caseUpperRootSq μ s` with Eq. (42) when `κ = 4 s ε² μ` and `ε ≠ 0`. -/
theorem caseUpperRootSq_eq_root1 {μ s κ ε : ℝ} (_hμ : 0 < μ) (_hs : 1 < s) (hε : ε ≠ 0)
    (hκ : κ = 4 * s * ε ^ 2 * μ) :
    caseUpperRootSq μ s = (κ + Real.sqrt (κ * (κ - 4 * ε ^ 2 * μ))) / (2 * ε ^ 2) := by
  rw [caseUpperRootSq_apply, hκ]
  have hfac : 4 * s * ε ^ 2 * μ * (4 * s * ε ^ 2 * μ - 4 * ε ^ 2 * μ) =
      (s * μ ^ 2 * (s - 1)) * (4 * ε ^ 2) ^ 2 := by ring
  rw [hfac, sqrt_mul_sq_nonneg (by positivity)]
  field_simp [pow_ne_zero 2 hε]; ring

/-- Agreement of `caseLowerRootSq μ s` with Eq. (42) when `κ = 4 s ε² μ` and `ε ≠ 0`. -/
theorem caseLowerRootSq_eq_root1 {μ s κ ε : ℝ} (_hμ : 0 < μ) (_hs : 1 < s) (hε : ε ≠ 0)
    (hκ : κ = 4 * s * ε ^ 2 * μ) :
    caseLowerRootSq μ s = (κ - Real.sqrt (κ * (κ - 4 * ε ^ 2 * μ))) / (2 * ε ^ 2) := by
  rw [caseLowerRootSq_apply, hκ]
  have hfac : 4 * s * ε ^ 2 * μ * (4 * s * ε ^ 2 * μ - 4 * ε ^ 2 * μ) =
      (s * μ ^ 2 * (s - 1)) * (4 * ε ^ 2) ^ 2 := by ring
  rw [hfac, sqrt_mul_sq_nonneg (by positivity)]
  field_simp [pow_ne_zero 2 hε]; ring

/-- `caseUpperRootSq μ s` satisfies the Case I quadratic
`ε² r₀⁴ - (4 s ε² μ) r₀² + 4 s ε² μ² = 0`. -/
theorem caseUpperRootSq_quad {μ s r₀ ε : ℝ} (_hμ : 0 < μ) (hs : 1 < s)
    (hr₀ : r₀ ^ 2 = caseUpperRootSq μ s) :
    ε ^ 2 * r₀ ^ 4 - 4 * s * ε ^ 2 * μ * r₀ ^ 2 + 4 * s * ε ^ 2 * μ * μ = 0 := by
  have hr : r₀ ^ 2 - 2 * s * μ = 2 * Real.sqrt (s * μ ^ 2 * (s - 1)) := by
    rw [hr₀, caseUpperRootSq_apply]; ring
  have hnonneg : 0 ≤ s * μ ^ 2 * (s - 1) :=
    mul_nonneg (mul_nonneg (by linarith) (sq_nonneg μ)) (by linarith)
  have hsq : (r₀ ^ 2 - 2 * s * μ) ^ 2 = 4 * (s * μ ^ 2 * (s - 1)) := by
    rw [hr, mul_pow, Real.sq_sqrt hnonneg]; norm_num
  linear_combination ε ^ 2 * hsq

/-- `caseLowerRootSq μ s` satisfies the Case I quadratic
`ε² r₀⁴ - (4 s ε² μ) r₀² + 4 s ε² μ² = 0`. -/
theorem caseLowerRootSq_quad {μ s r₀ ε : ℝ} (_hμ : 0 < μ) (hs : 1 < s)
    (hr₀ : r₀ ^ 2 = caseLowerRootSq μ s) :
    ε ^ 2 * r₀ ^ 4 - 4 * s * ε ^ 2 * μ * r₀ ^ 2 + 4 * s * ε ^ 2 * μ * μ = 0 := by
  have hr : r₀ ^ 2 - 2 * s * μ = -2 * Real.sqrt (s * μ ^ 2 * (s - 1)) := by
    rw [hr₀, caseLowerRootSq_apply]; ring
  have hnonneg : 0 ≤ s * μ ^ 2 * (s - 1) :=
    mul_nonneg (mul_nonneg (by linarith) (sq_nonneg μ)) (by linarith)
  have hsq : (r₀ ^ 2 - 2 * s * μ) ^ 2 = 4 * (s * μ ^ 2 * (s - 1)) := by
    rw [hr, mul_pow, Real.sq_sqrt hnonneg]; norm_num
  linear_combination ε ^ 2 * hsq

private theorem case_alpha3_eq_ratio {μ r₀ c κ ε : ℝ} (hc : c ≠ 0) (hr₀ : Real.sqrt μ < r₀)
    (hcκ : ε ^ 2 * r₀ ^ 4 = c * κ * (r₀ ^ 2 - μ)) :
    alpha3 μ 0 r₀ κ ε =
      ε ^ 2 * r₀ ^ 2 / (c * (r₀ ^ 2 - μ) ^ 4) *
        (3 * r₀ ^ 4 - (6 * c - 1) * μ * r₀ ^ 2 - 6 * c * μ ^ 2) := by
  have hr₀_pos : 0 < r₀ := lt_of_le_of_lt (Real.sqrt_nonneg μ) hr₀
  have hD : 0 < r₀ ^ 2 - μ := sub_pos.mpr (lt_sq_of_sqrt_lt hr₀)
  have hκ_eq : κ = ε ^ 2 * r₀ ^ 4 / (c * (r₀ ^ 2 - μ)) := by
    field_simp [hc, hD.ne']; linear_combination hcκ.symm
  rw [alpha3_apply, hκ_eq]
  field_simp [hr₀_pos.ne', hD.ne', hc]
  ring

/-- In Case I (`α₁ = 0` at `λ = 0`), `α₃` factors as
`ε² r₀² / (r₀² - μ)⁴ * (3 r₀⁴ - 5 μ r₀² - 6 μ²)`. -/
theorem caseI_alpha3_eq {μ r₀ κ ε : ℝ} (hμ : 0 < μ) (hr₀ : Real.sqrt μ < r₀)
    (h1 : alpha1 μ 0 r₀ κ ε = 0) :
    alpha3 μ 0 r₀ κ ε =
      ε ^ 2 * r₀ ^ 2 / (r₀ ^ 2 - μ) ^ 4 * (3 * r₀ ^ 4 - 5 * μ * r₀ ^ 2 - 6 * μ ^ 2) := by
  have hq : ε ^ 2 * r₀ ^ 4 = 1 * κ * (r₀ ^ 2 - μ) := by
    linarith [(alpha1_zero_iff hμ hr₀).mp h1]
  rw [case_alpha3_eq_ratio one_ne_zero hr₀ hq]
  ring

/-- In Case I (`α₁ = 0`, `μ > 0`, `ε ≠ 0`, `r₀ > √μ`), `α₃ > 0 ↔ 3 r₀⁴ - 5 μ r₀² - 6 μ² > 0`. -/
theorem caseI_alpha3_pos_iff {μ r₀ κ ε : ℝ} (hμ : 0 < μ) (hε : ε ≠ 0) (hr₀ : Real.sqrt μ < r₀)
    (h1 : alpha1 μ 0 r₀ κ ε = 0) :
    0 < alpha3 μ 0 r₀ κ ε ↔ 0 < 3 * r₀ ^ 4 - 5 * μ * r₀ ^ 2 - 6 * μ ^ 2 := by
  have hr₀_pos : 0 < r₀ := lt_of_le_of_lt (Real.sqrt_nonneg μ) hr₀
  have hD : 0 < r₀ ^ 2 - μ := sub_pos.mpr (lt_sq_of_sqrt_lt hr₀)
  have hpref : 0 < ε ^ 2 * r₀ ^ 2 / (r₀ ^ 2 - μ) ^ 4 :=
    div_pos (mul_pos (sq_pos_of_ne_zero hε) (sq_pos_of_pos hr₀_pos)) (pow_pos hD 4)
  rw [caseI_alpha3_eq hμ hr₀ h1, mul_pos_iff_of_pos_left hpref]

/-- Substitution of `r₀² = caseUpperRootSq μ s` into `3 r₀⁴ - 5 μ r₀² - 6 μ²`. -/
theorem caseI_upper_root_poly_eq {μ s r₀ : ℝ} (hμ : 0 < μ) (hs : 1 < s)
    (hr₀ : r₀ ^ 2 = caseUpperRootSq μ s) :
    3 * r₀ ^ 4 - 5 * μ * r₀ ^ 2 - 6 * μ ^ 2 =
      μ ^ 2 * (24 * s ^ 2 + 24 * s * Real.sqrt (s * (s - 1)) - 22 * s -
        10 * Real.sqrt (s * (s - 1)) - 6) := by
  have hsq : Real.sqrt (s * μ ^ 2 * (s - 1)) = μ * Real.sqrt (s * (s - 1)) := by
    rw [show s * μ ^ 2 * (s - 1) = s * (s - 1) * μ ^ 2 by ring, sqrt_mul_sq_nonneg hμ.le]
  have hr2 : r₀ ^ 2 = μ * (2 * s + 2 * Real.sqrt (s * (s - 1))) := by
    rw [hr₀, caseUpperRootSq_apply, hsq]; ring
  have hR2 : Real.sqrt (s * (s - 1)) ^ 2 = s * (s - 1) :=
    Real.sq_sqrt (mul_nonneg (by linarith) (by linarith))
  have hr4 : r₀ ^ 4 = μ ^ 2 * (8 * s ^ 2 - 4 * s + 8 * s * Real.sqrt (s * (s - 1))) := by
    rw [show r₀ ^ 4 = (r₀ ^ 2) ^ 2 by ring, hr2]
    linear_combination 4 * μ ^ 2 * hR2
  rw [hr4, hr2]; ring

/-- Along the Case I upper branch Eq. (43) (`κ = 4 s ε² μ`, `s > 1`), `α₃ > 0` holds if and
only if `s > thresholdRatio`. -/
theorem caseI_upper_root_iff {μ s r₀ κ ε : ℝ} (hμ : 0 < μ) (hs : 1 < s) (hε : ε ≠ 0)
    (hr₀_pos : 0 < r₀) (hr₀ : r₀ ^ 2 = caseUpperRootSq μ s) (hκ : κ = 4 * s * ε ^ 2 * μ) :
    0 < alpha3 μ 0 r₀ κ ε ↔ thresholdRatio < s := by
  have hr₀_sqrt : Real.sqrt μ < r₀ :=
    (Real.sqrt_lt' hr₀_pos).mpr (hr₀ ▸ mu_lt_caseUpperRootSq hμ hs)
  have hq : ε ^ 2 * r₀ ^ 4 - κ * r₀ ^ 2 + κ * μ = 0 := by
    rw [hκ]; exact caseUpperRootSq_quad hμ hs hr₀
  have h1 : alpha1 μ 0 r₀ κ ε = 0 := (alpha1_zero_iff hμ hr₀_sqrt).mpr hq
  rw [caseI_alpha3_pos_iff hμ hε hr₀_sqrt h1, caseI_upper_root_poly_eq hμ hs hr₀,
    mul_pos_iff_of_pos_left (sq_pos_of_pos hμ), radicalThreshold_iff hs]

/-- On the Case I lower branch Eq. (43) (`r₀² = caseLowerRootSq μ s`, `s > 1`),
`3 r₀⁴ - 5 μ r₀² - 6 μ² < 0` and `α₃ < 0` for all `s > 1` (line 489). -/
theorem caseI_lower_root_neg {μ s r₀ κ ε : ℝ} (hμ : 0 < μ) (hs : 1 < s) (hε : ε ≠ 0)
    (hr₀_pos : 0 < r₀) (hr₀ : r₀ ^ 2 = caseLowerRootSq μ s) (hκ : κ = 4 * s * ε ^ 2 * μ) :
    3 * r₀ ^ 4 - 5 * μ * r₀ ^ 2 - 6 * μ ^ 2 < 0 ∧ alpha3 μ 0 r₀ κ ε < 0 := by
  have hgt_μ : μ < r₀ ^ 2 := hr₀ ▸ mu_lt_caseLowerRootSq hμ hs
  have hr₀_sqrt : Real.sqrt μ < r₀ := (Real.sqrt_lt' hr₀_pos).mpr hgt_μ
  have hsq : Real.sqrt (s * μ ^ 2 * (s - 1)) = μ * Real.sqrt (s * (s - 1)) := by
    rw [show s * μ ^ 2 * (s - 1) = s * (s - 1) * μ ^ 2 by ring, sqrt_mul_sq_nonneg hμ.le]
  have hs1_lt : s - 1 < Real.sqrt (s * (s - 1)) := by
    refine Real.lt_sqrt_of_sq_lt ?_
    have hdiff : s * (s - 1) - (s - 1) ^ 2 = s - 1 := by ring
    linarith
  have hr2_lt : r₀ ^ 2 < 2 * μ := by rw [hr₀, caseLowerRootSq_apply, hsq]; nlinarith
  have hpoly_neg : 3 * r₀ ^ 4 - 5 * μ * r₀ ^ 2 - 6 * μ ^ 2 < 0 := by
    have hfac : 3 * r₀ ^ 4 - 5 * μ * r₀ ^ 2 - 6 * μ ^ 2 =
        (3 * r₀ ^ 2 + μ) * (r₀ ^ 2 - 2 * μ) - 4 * μ ^ 2 := by ring
    have h3 : (3 * r₀ ^ 2 + μ) * (r₀ ^ 2 - 2 * μ) < 0 :=
      mul_neg_of_pos_of_neg (by nlinarith [sq_pos_of_pos hr₀_pos]) (by linarith)
    linarith [sq_pos_of_pos hμ]
  have h1 : alpha1 μ 0 r₀ κ ε = 0 :=
    (alpha1_zero_iff hμ hr₀_sqrt).mpr (by rw [hκ]; exact caseLowerRootSq_quad hμ hs hr₀)
  have hD : 0 < r₀ ^ 2 - μ := sub_pos.mpr hgt_μ
  have hpref : 0 < ε ^ 2 * r₀ ^ 2 / (r₀ ^ 2 - μ) ^ 4 :=
    div_pos (mul_pos (sq_pos_of_ne_zero hε) (sq_pos_of_pos hr₀_pos)) (pow_pos hD 4)
  refine ⟨hpoly_neg, ?_⟩
  rw [caseI_alpha3_eq hμ hr₀_sqrt h1]
  exact mul_neg_of_pos_of_neg hpref hpoly_neg

/-- **Case I existence of stretched horizon**: for any `μ, ε, α', ħ > 0` and
`s > thresholdRatio`, the upper root yields `r₀ > √μ`, `α₁ = 0`, `α₃ > 0`, `E > 0`, and
normalized Hermite oscillator eigenmodes solving Eq. (34). -/
theorem caseI_stretched_horizon_exists {μ ε α' ħ s : ℝ} (hμ : 0 < μ) (hε : 0 < ε)
    (hα' : 0 < α') (hħ : 0 < ħ) (hs : thresholdRatio < s) :
    let κ := 4 * s * ε ^ 2 * μ
    let r₀ := Real.sqrt (caseUpperRootSq μ s)
    ∃ ω E : ℝ,
      0 < ω ∧ ω ^ 2 = alpha3 μ 0 r₀ κ ε ∧
      E = shoEnergy α' (alpha1 μ 0 r₀ κ ε) (alpha2 μ 0 r₀ κ ε) (alpha3 μ 0 r₀ κ ε) ∧
      Real.sqrt μ < r₀ ∧ 0 < ads5MetricFn μ 0 r₀ ∧
      r₀ < trappingRadius r₀ (alpha2 μ 0 r₀ κ ε) (alpha3 μ 0 r₀ κ ε) ∧
      alpha1 μ 0 r₀ κ ε = 0 ∧ 0 < alpha3 μ 0 r₀ κ ε ∧ 0 < E ∧
      ∀ (n : ℕ), E = oscEigenEnergy n ħ ω →
        (∀ x, wfApproxODE α' ħ (alpha1 μ 0 r₀ κ ε) (alpha2 μ 0 r₀ κ ε) (alpha3 μ 0 r₀ κ ε)
          (fun y ↦ radialEigenfn (hermiteScale (shoMass α') ω ħ) n
            (y + alpha2 μ 0 r₀ κ ε / (2 * ω ^ 2))) x = 0) ∧
        (∀ ξ, shoODE (shoMass α') ħ ω E
          (radialEigenfn (hermiteScale (shoMass α') ω ħ) n) ξ = 0) ∧
        ∫ ξ : ℝ, radialEigenfn (hermiteScale (shoMass α') ω ħ) n ξ ^ 2 = 1 := by
  intro κ r₀
  have hs1 : 1 < s := lt_trans one_lt_thresholdRatio hs
  have hr2_gt : μ < caseUpperRootSq μ s := mu_lt_caseUpperRootSq hμ hs1
  have hr2_eq : r₀ ^ 2 = caseUpperRootSq μ s := Real.sq_sqrt (by linarith)
  have hr₀_pos : 0 < r₀ := Real.sqrt_pos.mpr (by linarith)
  have hr₀_sqrt : Real.sqrt μ < r₀ := (Real.sqrt_lt' hr₀_pos).mpr (hr2_eq.symm ▸ hr2_gt)
  have hf_pos : 0 < ads5MetricFn μ 0 r₀ := ads5MetricFn_pos_of_gt_sqrt le_rfl hr₀_sqrt
  have hquad : ε ^ 2 * r₀ ^ 4 = 1 * κ * (r₀ ^ 2 - μ) := by
    have hq0 := caseUpperRootSq_quad (ε := ε) hμ hs1 hr2_eq
    dsimp [κ]; linarith
  have h1 : alpha1 μ 0 r₀ κ ε = 0 :=
    (alpha1_zero_iff hμ hr₀_sqrt).mpr (caseUpperRootSq_quad hμ hs1 hr2_eq)
  have h3 : 0 < alpha3 μ 0 r₀ κ ε :=
    (caseI_upper_root_iff hμ hs1 hε.ne' hr₀_pos hr2_eq rfl).mpr hs
  have h2μ : 1 * (2 * μ) < r₀ ^ 2 := by
    rw [one_mul, hr2_eq]; exact two_mu_lt_caseUpperRootSq hμ hs1
  have htrap : r₀ < trappingRadius r₀ (alpha2 μ 0 r₀ κ ε) (alpha3 μ 0 r₀ κ ε) :=
    trappingRadius_gt_of_ratio hμ one_pos hε.ne' hr₀_sqrt h2μ hquad h3
  let ω : ℝ := Real.sqrt (alpha3 μ 0 r₀ κ ε)
  let E : ℝ := shoEnergy α' (alpha1 μ 0 r₀ κ ε) (alpha2 μ 0 r₀ κ ε) (alpha3 μ 0 r₀ κ ε)
  have hω_pos : 0 < ω := Real.sqrt_pos.mpr h3
  have hω2 : ω ^ 2 = alpha3 μ 0 r₀ κ ε := Real.sq_sqrt h3.le
  have hE_pos : 0 < E :=
    shoEnergy_physical_pos_of_alpha1_nonpos hα' hμ le_rfl hr₀_sqrt hε.ne' h1.le h3
  refine ⟨ω, E, hω_pos, hω2, rfl, hr₀_sqrt, hf_pos, htrap, h1, h3, hE_pos,
    fun n hn ↦ ⟨?_, ?_, ?_⟩⟩
  · intro x; rw [← hω2]
    exact radialEigenfn_solves_wfApproxODE hα' hω_pos hħ n (hω2.symm ▸ hn) x
  · intro ξ; rw [hn]
    exact radialEigenfn_solves_sho (by rw [shoMass_apply]; positivity) hω_pos hħ n ξ
  · exact radialEigenfn_norm_sq (by rw [hermiteScale_apply, shoMass_apply]; positivity) n

/-! ### 3. Case II: `α₁ < 0` and Sufficiency Bound Repair (Section 6.2, lines 509--563) -/

/-- For `μ > 0` and `r₀ > √μ`, `α₁ < 0` (at `λ = 0`) is equivalent to
`κ (r₀² - μ) < ε² r₀⁴`. -/
theorem alpha1_neg_iff {μ r₀ κ ε : ℝ} (_hμ : 0 < μ) (hr₀ : Real.sqrt μ < r₀) :
    alpha1 μ 0 r₀ κ ε < 0 ↔ κ * (r₀ ^ 2 - μ) < ε ^ 2 * r₀ ^ 4 := by
  have hr₀_pos : 0 < r₀ := lt_of_le_of_lt (Real.sqrt_nonneg μ) hr₀
  have hD : 0 < r₀ ^ 2 - μ := sub_pos.mpr (lt_sq_of_sqrt_lt hr₀)
  have heq : alpha1 μ 0 r₀ κ ε = (κ * (r₀ ^ 2 - μ) - ε ^ 2 * r₀ ^ 4) / (r₀ ^ 2 - μ) ^ 2 := by
    rw [alpha1_apply]; field_simp [hr₀_pos.ne', hD.ne']; ring
  rw [heq, div_lt_iff₀ (sq_pos_of_pos hD), zero_mul, sub_lt_zero]

/-- Agreement of `caseUpperRootSq μ q` with Eq. (50) / Eq. (48) when
`p κ = 4 q ε² μ`. -/
theorem caseUpperRootSq_eq_root2 {μ p q κ ε : ℝ} (hμ : 0 < μ) (hq : 1 < q) (hε : ε ≠ 0)
    (hpκ : p * κ = 4 * q * ε ^ 2 * μ) :
    caseUpperRootSq μ q =
      (p * κ + Real.sqrt (p * κ * (p * κ - 4 * ε ^ 2 * μ))) / (2 * ε ^ 2) :=
  caseUpperRootSq_eq_root1 hμ hq hε hpκ

/-- In Case II (`ε² r₀⁴ = p κ (r₀² - μ)` with `p > 1`), `α₃` equals
`ε² r₀² / (p (r₀² - μ)⁴) * (3 r₀⁴ - (6 p - 1) μ r₀² - 6 p μ²)`. -/
theorem caseII_alpha3_eq {μ r₀ p κ ε : ℝ} (hp : 1 < p) (hr₀ : Real.sqrt μ < r₀)
    (hpκ : ε ^ 2 * r₀ ^ 4 = p * κ * (r₀ ^ 2 - μ)) :
    alpha3 μ 0 r₀ κ ε =
      ε ^ 2 * r₀ ^ 2 / (p * (r₀ ^ 2 - μ) ^ 4) *
        (3 * r₀ ^ 4 - (6 * p - 1) * μ * r₀ ^ 2 - 6 * p * μ ^ 2) :=
  case_alpha3_eq_ratio (by linarith) hr₀ hpκ

/-- Necessity in Case II (lines 546--560): for `p > 1`, `κ > 0`, `μ > 0`, `ε ≠ 0`, `r₀ > √μ`
with `ε² r₀⁴ = p κ (r₀² - μ)`, `α₃ > 0` implies `3 r₀⁴ - 5 μ r₀² - 6 μ² > 0`. -/
theorem caseII_necessary {μ r₀ p κ ε : ℝ} (hp : 1 < p) (_hκ : 0 < κ) (hμ : 0 < μ)
    (hε : ε ≠ 0) (hr₀ : Real.sqrt μ < r₀) (hpκ : ε ^ 2 * r₀ ^ 4 = p * κ * (r₀ ^ 2 - μ))
    (h3 : 0 < alpha3 μ 0 r₀ κ ε) :
    0 < 3 * r₀ ^ 4 - 5 * μ * r₀ ^ 2 - 6 * μ ^ 2 := by
  have hr₀_pos : 0 < r₀ := lt_of_le_of_lt (Real.sqrt_nonneg μ) hr₀
  have hD : 0 < r₀ ^ 2 - μ := sub_pos.mpr (lt_sq_of_sqrt_lt hr₀)
  have hpref : 0 < ε ^ 2 * r₀ ^ 2 / (p * (r₀ ^ 2 - μ) ^ 4) :=
    div_pos (mul_pos (sq_pos_of_ne_zero hε) (sq_pos_of_pos hr₀_pos))
      (mul_pos (by linarith) (pow_pos hD 4))
  rw [caseII_alpha3_eq hp hr₀ hpκ, mul_pos_iff_of_pos_left hpref] at h3
  have hgap : (3 * r₀ ^ 4 - 5 * μ * r₀ ^ 2 - 6 * μ ^ 2) -
      (3 * r₀ ^ 4 - (6 * p - 1) * μ * r₀ ^ 2 - 6 * p * μ ^ 2) =
      6 * (p - 1) * μ * (r₀ ^ 2 + μ) := by ring
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hgap_pos : 0 < 6 * (p - 1) * μ * (r₀ ^ 2 + μ) := by positivity
  linarith

/-- On the Case II upper root Eq. (50) (`r₀² = caseUpperRootSq μ q`, `p κ = 4 q ε² μ`,
`p > 1`, `q > 1`), `α₃ > 0` necessitates `q > thresholdRatio`. -/
theorem caseII_upper_root_necessary {μ r₀ p q κ ε : ℝ} (hp : 1 < p) (hq : 1 < q)
    (hκ : 0 < κ) (hμ : 0 < μ) (hε : ε ≠ 0) (hr₀_pos : 0 < r₀)
    (hr₀ : r₀ ^ 2 = caseUpperRootSq μ q) (hpκ : p * κ = 4 * q * ε ^ 2 * μ)
    (h3 : 0 < alpha3 μ 0 r₀ κ ε) : thresholdRatio < q := by
  have hr₀_sqrt : Real.sqrt μ < r₀ :=
    (Real.sqrt_lt' hr₀_pos).mpr (hr₀ ▸ mu_lt_caseUpperRootSq hμ hq)
  have heq : ε ^ 2 * r₀ ^ 4 = p * κ * (r₀ ^ 2 - μ) := by
    have hq0 := caseUpperRootSq_quad (ε := ε) hμ hq hr₀; rw [hpκ]; linarith
  have hpoly := caseII_necessary hp hκ hμ hε hr₀_sqrt heq h3
  rwa [caseI_upper_root_poly_eq hμ hq hr₀, mul_pos_iff_of_pos_left (sq_pos_of_pos hμ),
    radicalThreshold_iff hq] at hpoly

/-- **Source discrepancy in Section 6.2 (`Singh-Nandy-10july2025.tex`, lines 546--563)**: refutes
the paper's claim that `q > thresholdRatio` is *sufficient* for `α₃ > 0` across all `p > 1` in
Case II.
At `μ = 1, ε = 1, q = 2 > thresholdRatio, p = 10 > 1, κ = 4/5`, all Case II hypotheses hold
(`α₁ < 0` and `3 r₀⁴ - 5 μ r₀² - 6 μ² > 0`), yet `α₃ < 0`. -/
theorem caseII_sufficiency_counterexample :
    let μ : ℝ := 1
    let ε : ℝ := 1
    let q : ℝ := 2
    let p : ℝ := 10
    let κ : ℝ := 4 * q * ε ^ 2 * μ / p
    let r₀ : ℝ := Real.sqrt (caseUpperRootSq μ q)
    Real.sqrt μ < r₀ ∧ 0 < ads5MetricFn μ 0 r₀ ∧ 0 < κ ∧ 1 < p ∧ 1 < q ∧
      thresholdRatio < q ∧ p * κ = 4 * q * ε ^ 2 * μ ∧
      ε ^ 2 * r₀ ^ 4 = p * κ * (r₀ ^ 2 - μ) ∧
      alpha1 μ 0 r₀ κ ε < 0 ∧ 0 < 3 * r₀ ^ 4 - 5 * μ * r₀ ^ 2 - 6 * μ ^ 2 ∧
      alpha3 μ 0 r₀ κ ε < 0 := by
  intro μ ε q p κ r₀
  have hμ : 0 < μ := by dsimp [μ]; norm_num
  have hq : 1 < q := by dsimp [q]; norm_num
  have hq_gt : thresholdRatio < q := lt_trans thresholdRatio_bounds.2 (by dsimp [q]; norm_num)
  have hr2_gt : μ < caseUpperRootSq μ q := mu_lt_caseUpperRootSq hμ hq
  have hr2_eq : r₀ ^ 2 = caseUpperRootSq μ q := Real.sq_sqrt (by linarith)
  have hr₀_pos : 0 < r₀ := Real.sqrt_pos.mpr (by linarith)
  have hr₀_sqrt : Real.sqrt μ < r₀ := (Real.sqrt_lt' hr₀_pos).mpr (hr2_eq.symm ▸ hr2_gt)
  have hf_pos : 0 < ads5MetricFn μ 0 r₀ := ads5MetricFn_pos_of_gt_sqrt le_rfl hr₀_sqrt
  have hpκ_val : p * κ = 4 * q * ε ^ 2 * μ := by dsimp [p, κ]; ring
  have hquad : ε ^ 2 * r₀ ^ 4 = p * κ * (r₀ ^ 2 - μ) := by
    have hq0 := caseUpperRootSq_quad (ε := ε) hμ hq hr2_eq; rw [hpκ_val]; linarith
  have hD : 0 < r₀ ^ 2 - μ := sub_pos.mpr (lt_sq_of_sqrt_lt hr₀_sqrt)
  have hκ_pos : 0 < κ := by dsimp [κ, q, ε, μ, p]; norm_num
  have ha1_neg : alpha1 μ 0 r₀ κ ε < 0 := by
    rw [alpha1_neg_iff hμ hr₀_sqrt, hquad, mul_assoc]
    exact lt_mul_of_one_lt_left (mul_pos hκ_pos hD) (by dsimp [p]; norm_num)
  have hpoly_pos : 0 < 3 * r₀ ^ 4 - 5 * μ * r₀ ^ 2 - 6 * μ ^ 2 := by
    rw [caseI_upper_root_poly_eq hμ hq hr2_eq, mul_pos_iff_of_pos_left (sq_pos_of_pos hμ),
      radicalThreshold_iff hq]
    exact hq_gt
  have hr2_val : r₀ ^ 2 = 4 + 2 * Real.sqrt 2 := by
    rw [hr2_eq, caseUpperRootSq_apply]; dsimp [μ, q]; norm_num
  have hnum_neg : 3 * r₀ ^ 4 - (6 * p - 1) * μ * r₀ ^ 2 - 6 * p * μ ^ 2 < 0 := by
    have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hsq_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hr4_val : r₀ ^ 4 = 24 + 16 * Real.sqrt 2 := by
      rw [show r₀ ^ 4 = (r₀ ^ 2) ^ 2 by ring, hr2_val]; linear_combination 4 * hs2
    rw [hr4_val, hr2_val]; dsimp [p, μ]; linarith
  have hpref : 0 < ε ^ 2 * r₀ ^ 2 / (p * (r₀ ^ 2 - μ) ^ 4) :=
    div_pos (mul_pos (by dsimp [ε]; norm_num) (sq_pos_of_pos hr₀_pos))
      (mul_pos (by dsimp [p]; norm_num) (pow_pos hD 4))
  have ha3_neg : alpha3 μ 0 r₀ κ ε < 0 := by
    rw [caseII_alpha3_eq (by dsimp [p]; norm_num) hr₀_sqrt hquad]
    exact mul_neg_of_pos_of_neg hpref hnum_neg
  exact ⟨hr₀_sqrt, hf_pos, hκ_pos, by dsimp [p]; norm_num, hq, hq_gt, hpκ_val, hquad,
    ha1_neg, hpoly_pos, ha3_neg⟩

/-- The upper bound `r₀² (3 r₀² + μ) / (6 μ (r₀² + μ))` on `p` strictly exceeds `1` on the
upper root Eq. (50) if and only if `q > thresholdRatio`. -/
theorem one_lt_caseII_pUpper_iff {μ q r₀ : ℝ} (hμ : 0 < μ) (hq : 1 < q)
    (hr₀ : r₀ ^ 2 = caseUpperRootSq μ q) :
    1 < r₀ ^ 2 * (3 * r₀ ^ 2 + μ) / (6 * μ * (r₀ ^ 2 + μ)) ↔ thresholdRatio < q := by
  have hr2_gt : μ < r₀ ^ 2 := hr₀ ▸ mu_lt_caseUpperRootSq hμ hq
  have hden : 0 < 6 * μ * (r₀ ^ 2 + μ) := by nlinarith
  have hdiff : r₀ ^ 2 * (3 * r₀ ^ 2 + μ) / (6 * μ * (r₀ ^ 2 + μ)) - 1 =
      (3 * r₀ ^ 4 - 5 * μ * r₀ ^ 2 - 6 * μ ^ 2) / (6 * μ * (r₀ ^ 2 + μ)) := by
    field_simp [hden.ne']; ring
  rw [← sub_pos, hdiff, div_pos_iff_of_pos_right hden, caseI_upper_root_poly_eq hμ hq hr₀,
    mul_pos_iff_of_pos_left (sq_pos_of_pos hμ), radicalThreshold_iff hq]

/-- **Sharp repair of Case II**: under `r₀² = caseUpperRootSq μ q` (`q > 1`, `p > 1`, `μ > 0`,
`ε ≠ 0`, `κ = 4 q ε² μ / p`),
`α₃ > 0 ↔ q > thresholdRatio ∧ p < r₀² (3 r₀² + μ) / (6 μ (r₀² + μ))`. -/
theorem caseII_alpha3_pos_iff {μ q p r₀ κ ε : ℝ} (hμ : 0 < μ) (hq : 1 < q) (hp : 1 < p)
    (hε : ε ≠ 0) (hr₀_pos : 0 < r₀) (hr₀ : r₀ ^ 2 = caseUpperRootSq μ q)
    (hκ : κ = 4 * q * ε ^ 2 * μ / p) :
    0 < alpha3 μ 0 r₀ κ ε ↔
      thresholdRatio < q ∧ p < r₀ ^ 2 * (3 * r₀ ^ 2 + μ) / (6 * μ * (r₀ ^ 2 + μ)) := by
  have hpκ_eq : p * κ = 4 * q * ε ^ 2 * μ := by rw [hκ]; field_simp [(by linarith : p ≠ 0)]
  have hgt_μ : μ < r₀ ^ 2 := hr₀ ▸ mu_lt_caseUpperRootSq hμ hq
  have hr₀_sqrt : Real.sqrt μ < r₀ := (Real.sqrt_lt' hr₀_pos).mpr hgt_μ
  have hD : 0 < r₀ ^ 2 - μ := sub_pos.mpr hgt_μ
  have hquad : ε ^ 2 * r₀ ^ 4 = p * κ * (r₀ ^ 2 - μ) := by
    have hq0 := caseUpperRootSq_quad (ε := ε) hμ hq hr₀; rw [hpκ_eq]; linarith
  have hden : 0 < 6 * μ * (r₀ ^ 2 + μ) := by nlinarith
  have hfac : 3 * r₀ ^ 4 - (6 * p - 1) * μ * r₀ ^ 2 - 6 * p * μ ^ 2 =
      6 * μ * (r₀ ^ 2 + μ) * (r₀ ^ 2 * (3 * r₀ ^ 2 + μ) / (6 * μ * (r₀ ^ 2 + μ)) - p) := by
    field_simp [hden.ne']; ring
  have hpref : 0 < ε ^ 2 * r₀ ^ 2 / (p * (r₀ ^ 2 - μ) ^ 4) :=
    div_pos (mul_pos (sq_pos_of_ne_zero hε) (sq_pos_of_pos hr₀_pos))
      (mul_pos (by linarith) (pow_pos hD 4))
  have ha3_pos_iff : 0 < alpha3 μ 0 r₀ κ ε ↔
      p < r₀ ^ 2 * (3 * r₀ ^ 2 + μ) / (6 * μ * (r₀ ^ 2 + μ)) := by
    rw [caseII_alpha3_eq hp hr₀_sqrt hquad, mul_pos_iff_of_pos_left hpref, hfac,
      mul_pos_iff_of_pos_left hden, sub_pos]
  constructor
  · intro ha3
    have hplt := ha3_pos_iff.mp ha3
    exact ⟨(one_lt_caseII_pUpper_iff hμ hq hr₀).mp (lt_trans hp hplt), hplt⟩
  · rintro ⟨_, hplt⟩
    exact ha3_pos_iff.mpr hplt

/-- **Case II existence of stretched horizon**: for any `μ, ε, α', ħ > 0` and
`q > thresholdRatio`, there exists `p > 1` yielding `r₀ > √μ`, `κ > 0`, `α₁ < 0`, `α₃ > 0`,
`E > 0`, and Hermite oscillator modes solving Eq. (34). -/
theorem caseII_stretched_horizon_exists {μ ε α' ħ q : ℝ} (hμ : 0 < μ) (hε : 0 < ε)
    (hα' : 0 < α') (hħ : 0 < ħ) (hq : thresholdRatio < q) :
    let r₀ := Real.sqrt (caseUpperRootSq μ q)
    ∃ p κ ω E : ℝ,
      1 < p ∧ 0 < κ ∧ p * κ = 4 * q * ε ^ 2 * μ ∧
      r₀ < trappingRadius r₀ (alpha2 μ 0 r₀ κ ε) (alpha3 μ 0 r₀ κ ε) ∧
      0 < ω ∧ ω ^ 2 = alpha3 μ 0 r₀ κ ε ∧
      E = shoEnergy α' (alpha1 μ 0 r₀ κ ε) (alpha2 μ 0 r₀ κ ε) (alpha3 μ 0 r₀ κ ε) ∧
      Real.sqrt μ < r₀ ∧ 0 < ads5MetricFn μ 0 r₀ ∧
      alpha1 μ 0 r₀ κ ε < 0 ∧ 0 < alpha3 μ 0 r₀ κ ε ∧ 0 < E ∧
      ∀ (n : ℕ), E = oscEigenEnergy n ħ ω →
        (∀ x, wfApproxODE α' ħ (alpha1 μ 0 r₀ κ ε) (alpha2 μ 0 r₀ κ ε) (alpha3 μ 0 r₀ κ ε)
          (fun y ↦ radialEigenfn (hermiteScale (shoMass α') ω ħ) n
            (y + alpha2 μ 0 r₀ κ ε / (2 * ω ^ 2))) x = 0) ∧
        (∀ ξ, shoODE (shoMass α') ħ ω E
          (radialEigenfn (hermiteScale (shoMass α') ω ħ) n) ξ = 0) ∧
        ∫ ξ : ℝ, radialEigenfn (hermiteScale (shoMass α') ω ħ) n ξ ^ 2 = 1 := by
  intro r₀
  have hq1 : 1 < q := lt_trans one_lt_thresholdRatio hq
  have hq_pos : 0 < q := by linarith
  have hr2_gt : μ < caseUpperRootSq μ q := mu_lt_caseUpperRootSq hμ hq1
  have hr2_eq : r₀ ^ 2 = caseUpperRootSq μ q := Real.sq_sqrt (by linarith)
  have hr₀_pos : 0 < r₀ := Real.sqrt_pos.mpr (by linarith)
  have hr₀_sqrt : Real.sqrt μ < r₀ := (Real.sqrt_lt' hr₀_pos).mpr (hr2_eq.symm ▸ hr2_gt)
  have hf_pos : 0 < ads5MetricFn μ 0 r₀ := ads5MetricFn_pos_of_gt_sqrt le_rfl hr₀_sqrt
  let U : ℝ := r₀ ^ 2 * (3 * r₀ ^ 2 + μ) / (6 * μ * (r₀ ^ 2 + μ))
  have hU : 1 < U := (one_lt_caseII_pUpper_iff hμ hq1 hr2_eq).mpr hq
  let p : ℝ := (1 + U) / 2
  have hp1 : 1 < p := by dsimp [p]; linarith
  have hpU : p < U := by dsimp [p]; linarith
  let κ : ℝ := 4 * q * ε ^ 2 * μ / p
  have hκ_pos : 0 < κ := by dsimp [κ]; positivity
  have hpκ_eq : p * κ = 4 * q * ε ^ 2 * μ := by dsimp [κ]; field_simp [(by linarith : p ≠ 0)]
  have hD : 0 < r₀ ^ 2 - μ := sub_pos.mpr (lt_sq_of_sqrt_lt hr₀_sqrt)
  have hquad : ε ^ 2 * r₀ ^ 4 = p * κ * (r₀ ^ 2 - μ) := by
    have hq0 := caseUpperRootSq_quad (ε := ε) hμ hq1 hr2_eq; rw [hpκ_eq]; linarith
  have h1 : alpha1 μ 0 r₀ κ ε < 0 := by
    rw [alpha1_neg_iff hμ hr₀_sqrt, hquad, mul_assoc]
    exact lt_mul_of_one_lt_left (mul_pos hκ_pos hD) hp1
  have h3 : 0 < alpha3 μ 0 r₀ κ ε :=
    (caseII_alpha3_pos_iff hμ hq1 hp1 hε.ne' hr₀_pos hr2_eq rfl).mpr ⟨hq, hpU⟩
  have hU_lt : U < r₀ ^ 2 / (2 * μ) := by
    dsimp [U]
    have hden : 0 < 6 * μ * (r₀ ^ 2 + μ) := by positivity
    rw [div_lt_div_iff₀ hden (by positivity)]
    have hdiff : r₀ ^ 2 * (6 * μ * (r₀ ^ 2 + μ)) - r₀ ^ 2 * (3 * r₀ ^ 2 + μ) * (2 * μ) =
        4 * μ ^ 2 * r₀ ^ 2 := by ring
    have hpos : 0 < 4 * μ ^ 2 * r₀ ^ 2 := by positivity
    linarith
  have hp_2μ : p * (2 * μ) < r₀ ^ 2 := (lt_div_iff₀ (by positivity)).mp (lt_trans hpU hU_lt)
  have htrap : r₀ < trappingRadius r₀ (alpha2 μ 0 r₀ κ ε) (alpha3 μ 0 r₀ κ ε) :=
    trappingRadius_gt_of_ratio hμ (by linarith) hε.ne' hr₀_sqrt hp_2μ hquad h3
  let ω : ℝ := Real.sqrt (alpha3 μ 0 r₀ κ ε)
  let E : ℝ := shoEnergy α' (alpha1 μ 0 r₀ κ ε) (alpha2 μ 0 r₀ κ ε) (alpha3 μ 0 r₀ κ ε)
  have hω_pos : 0 < ω := Real.sqrt_pos.mpr h3
  have hω2 : ω ^ 2 = alpha3 μ 0 r₀ κ ε := Real.sq_sqrt h3.le
  have hE_pos : 0 < E := shoEnergy_pos_of_alpha1_neg hα' h3 h1
  refine ⟨p, κ, ω, E, hp1, hκ_pos, hpκ_eq, htrap, hω_pos, hω2, rfl, hr₀_sqrt, hf_pos, h1, h3,
    hE_pos, fun n hn ↦ ⟨?_, ?_, ?_⟩⟩
  · intro x; rw [← hω2]
    exact radialEigenfn_solves_wfApproxODE hα' hω_pos hħ n (hω2.symm ▸ hn) x
  · intro ξ; rw [hn]
    exact radialEigenfn_solves_sho (by rw [shoMass_apply]; positivity) hω_pos hħ n ξ
  · exact radialEigenfn_norm_sq (by rw [hermiteScale_apply, shoMass_apply]; positivity) n

/-! ### 4. Case III: `α₁ > 0`, `α₂² > 4 α₁ α₃`, and Necessity/Sufficiency Repair (Section 6.3,
lines 577--667) -/

/-- For `μ > 0` and `r₀ > √μ`, `0 < α₁` (at `λ = 0`) is equivalent to
`ε² r₀⁴ < κ (r₀² - μ)`. -/
theorem alpha1_pos_iff {μ r₀ κ ε : ℝ} (_hμ : 0 < μ) (hr₀ : Real.sqrt μ < r₀) :
    0 < alpha1 μ 0 r₀ κ ε ↔ ε ^ 2 * r₀ ^ 4 < κ * (r₀ ^ 2 - μ) := by
  have hr₀_pos : 0 < r₀ := lt_of_le_of_lt (Real.sqrt_nonneg μ) hr₀
  have hD : 0 < r₀ ^ 2 - μ := sub_pos.mpr (lt_sq_of_sqrt_lt hr₀)
  have heq : alpha1 μ 0 r₀ κ ε = (κ * (r₀ ^ 2 - μ) - ε ^ 2 * r₀ ^ 4) / (r₀ ^ 2 - μ) ^ 2 := by
    rw [alpha1_apply]; field_simp [hr₀_pos.ne', hD.ne']; ring
  rw [heq, div_pos_iff_of_pos_right (sq_pos_of_pos hD), sub_pos]

/-- Agreement of `caseUpperRootSq μ σ` with Eq. (57) / Eq. (55) when
`ρ κ = 4 σ ε² μ`. -/
theorem caseUpperRootSq_eq_root3 {μ ρ σ κ ε : ℝ} (hμ : 0 < μ) (hσ : 1 < σ) (hε : ε ≠ 0)
    (hρκ : ρ * κ = 4 * σ * ε ^ 2 * μ) :
    caseUpperRootSq μ σ =
      (ρ * κ + Real.sqrt (ρ * κ * (ρ * κ - 4 * ε ^ 2 * μ))) / (2 * ε ^ 2) :=
  caseUpperRootSq_eq_root1 hμ hσ hε hρκ

/-- In Case III (`ε² r₀⁴ = ρ κ (r₀² - μ)` with `ρ ≠ 0`), `α₃` equals
`ε² r₀² / (ρ (r₀² - μ)⁴) * (3 r₀⁴ - (6 ρ - 1) μ r₀² - 6 ρ μ²)`. -/
theorem caseIII_alpha3_eq {μ r₀ ρ κ ε : ℝ} (hρ : ρ ≠ 0) (hr₀ : Real.sqrt μ < r₀)
    (hρκ : ε ^ 2 * r₀ ^ 4 = ρ * κ * (r₀ ^ 2 - μ)) :
    alpha3 μ 0 r₀ κ ε =
      ε ^ 2 * r₀ ^ 2 / (ρ * (r₀ ^ 2 - μ) ^ 4) *
        (3 * r₀ ^ 4 - (6 * ρ - 1) * μ * r₀ ^ 2 - 6 * ρ * μ ^ 2) :=
  case_alpha3_eq_ratio hρ hr₀ hρκ

/-- Exact Case III positivity condition for `α₃`: under `ε² r₀⁴ = ρ κ (r₀² - μ)` (`0 < ρ`,
`ε ≠ 0`, `r₀ > √μ`), `0 < α₃ ↔ 0 < 3 r₀⁴ - (6 ρ - 1) μ r₀² - 6 ρ μ²`. -/
theorem caseIII_alpha3_pos_iff {μ r₀ ρ κ ε : ℝ} (hρ : 0 < ρ) (hε : ε ≠ 0)
    (hr₀ : Real.sqrt μ < r₀) (hρκ : ε ^ 2 * r₀ ^ 4 = ρ * κ * (r₀ ^ 2 - μ)) :
    0 < alpha3 μ 0 r₀ κ ε ↔ 0 < 3 * r₀ ^ 4 - (6 * ρ - 1) * μ * r₀ ^ 2 - 6 * ρ * μ ^ 2 := by
  have hr₀_pos : 0 < r₀ := lt_of_le_of_lt (Real.sqrt_nonneg μ) hr₀
  have hD : 0 < r₀ ^ 2 - μ := sub_pos.mpr (lt_sq_of_sqrt_lt hr₀)
  have hpref : 0 < ε ^ 2 * r₀ ^ 2 / (ρ * (r₀ ^ 2 - μ) ^ 4) :=
    div_pos (mul_pos (sq_pos_of_ne_zero hε) (sq_pos_of_pos hr₀_pos))
      (mul_pos hρ (pow_pos hD 4))
  rw [caseIII_alpha3_eq hρ.ne' hr₀ hρκ, mul_pos_iff_of_pos_left hpref]

/-- Sufficiency in Case III (lines 603--632): for `0 < ρ < 1` and `σ > thresholdRatio` on the
upper root Eq. (57), `3 r₀⁴ - 5 μ r₀² - 6 μ² > 0` holds and implies `0 < α₃`. -/
theorem caseIII_sufficient {μ r₀ ρ σ κ ε : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hμ : 0 < μ)
    (hε : ε ≠ 0) (hσ : thresholdRatio < σ) (hr₀_pos : 0 < r₀)
    (hr₀ : r₀ ^ 2 = caseUpperRootSq μ σ) (hκ : κ = 4 * σ * ε ^ 2 * μ / ρ) :
    0 < 3 * r₀ ^ 4 - 5 * μ * r₀ ^ 2 - 6 * μ ^ 2 ∧ 0 < alpha3 μ 0 r₀ κ ε := by
  have hσ1 : 1 < σ := lt_trans one_lt_thresholdRatio hσ
  have hr₀_sqrt : Real.sqrt μ < r₀ :=
    (Real.sqrt_lt' hr₀_pos).mpr (hr₀ ▸ mu_lt_caseUpperRootSq hμ hσ1)
  have hρκ_eq : ρ * κ = 4 * σ * ε ^ 2 * μ := by rw [hκ]; field_simp [hρ0.ne']
  have hquad : ε ^ 2 * r₀ ^ 4 = ρ * κ * (r₀ ^ 2 - μ) := by
    have hq0 := caseUpperRootSq_quad (ε := ε) hμ hσ1 hr₀; rw [hρκ_eq]; linarith
  have hpoly : 0 < 3 * r₀ ^ 4 - 5 * μ * r₀ ^ 2 - 6 * μ ^ 2 := by
    rw [caseI_upper_root_poly_eq hμ hσ1 hr₀, mul_pos_iff_of_pos_left (sq_pos_of_pos hμ),
      radicalThreshold_iff hσ1]
    exact hσ
  have hgap : (3 * r₀ ^ 4 - (6 * ρ - 1) * μ * r₀ ^ 2 - 6 * ρ * μ ^ 2) -
      (3 * r₀ ^ 4 - 5 * μ * r₀ ^ 2 - 6 * μ ^ 2) = 6 * (1 - ρ) * μ * (r₀ ^ 2 + μ) := by ring
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  have hgap_pos : 0 < 6 * (1 - ρ) * μ * (r₀ ^ 2 + μ) := by positivity
  exact ⟨hpoly, (caseIII_alpha3_pos_iff hρ0 hε hr₀_sqrt hquad).mpr (by linarith)⟩

/-- Critical discriminant function `\mathcal{F}(ρ, σ)` from Eq. (63):
`ρ (15 σ + ρ - 8 ρ σ - 3) + (8 ρ - 1) (ρ - 1) √(σ (σ - 1)) - 5 σ`. -/
def caseIIIF (ρ σ : ℝ) : ℝ :=
  ρ * (15 * σ + ρ - 8 * ρ * σ - 3) +
    (8 * ρ - 1) * (ρ - 1) * Real.sqrt (σ * (σ - 1)) - 5 * σ

theorem caseIIIF_def (ρ σ : ℝ) :
    caseIIIF ρ σ = ρ * (15 * σ + ρ - 8 * ρ * σ - 3) +
      (8 * ρ - 1) * (ρ - 1) * Real.sqrt (σ * (σ - 1)) - 5 * σ := by rfl

@[simp] theorem caseIIIF_apply (ρ σ : ℝ) :
    caseIIIF ρ σ = ρ * (15 * σ + ρ - 8 * ρ * σ - 3) +
      (8 * ρ - 1) * (ρ - 1) * Real.sqrt (σ * (σ - 1)) - 5 * σ := by rfl

/-- Exact discriminant identity Eq. (62): for `μ > 0`, `ρ ≠ 0`, `r₀ > √μ`, and
`κ = 4 σ ε² μ / ρ`,
`α₂² - 4 α₁ α₃ = (8 ε⁴ μ / (ρ² (r₀² - μ)⁶)) * (...)`. -/
theorem caseIII_discriminant_eq_a3g {μ r₀ ρ σ κ ε : ℝ} (_hμ : 0 < μ) (hρ : ρ ≠ 0)
    (hr₀ : Real.sqrt μ < r₀) (hκ : κ = 4 * σ * ε ^ 2 * μ / ρ) :
    alpha2 μ 0 r₀ κ ε ^ 2 - 4 * alpha1 μ 0 r₀ κ ε * alpha3 μ 0 r₀ κ ε =
      8 * ε ^ 4 * μ / (ρ ^ 2 * (r₀ ^ 2 - μ) ^ 6) *
        (6 * μ ^ 2 * r₀ ^ 4 * σ * (ρ + 4 * σ) + 3 * ρ * r₀ ^ 8 * (2 * σ - ρ) -
          8 * μ ^ 4 * σ ^ 2 - 12 * μ ^ 3 * ρ * r₀ ^ 2 * σ -
          μ * r₀ ^ 6 * (ρ ^ 2 + 16 * σ ^ 2)) := by
  have hr₀_pos : 0 < r₀ := lt_of_le_of_lt (Real.sqrt_nonneg μ) hr₀
  have hD : 0 < r₀ ^ 2 - μ := sub_pos.mpr (lt_sq_of_sqrt_lt hr₀)
  rw [alpha1_apply, alpha2_apply, alpha3_apply, hκ]
  field_simp [hr₀_pos.ne', hD.ne', hρ]; ring

private def caseIIIFQuad (ρ y : ℝ) : ℝ :=
  (6 * ρ - 4) * y ^ 2 + (-6 * ρ ^ 2 + 15 * ρ - 9) * y + (-7 * ρ ^ 2 + 12 * ρ - 5)

private def yOfSigma (σ : ℝ) : ℝ := σ + Real.sqrt (σ * (σ - 1)) - 1

private def sigmaOfY (y : ℝ) : ℝ := (y + 1) ^ 2 / (2 * y + 1)

private theorem sigma_mul_two_u_sub_one {σ : ℝ} (hσ : 1 ≤ σ) :
    let u : ℝ := σ + Real.sqrt (σ * (σ - 1))
    σ * (2 * u - 1) = u ^ 2 := by
  intro u
  have hss : 0 ≤ σ * (σ - 1) := mul_nonneg (by linarith) (by linarith)
  have hsq : (u - σ) ^ 2 = σ * (σ - 1) := by
    have hu : u - σ = Real.sqrt (σ * (σ - 1)) := by dsimp [u]; ring
    rw [hu, Real.sq_sqrt hss]
  linear_combination -hsq

private theorem mul_caseIIIF_eq_quad {ρ σ : ℝ} (hσ : 1 ≤ σ) :
    let u : ℝ := σ + Real.sqrt (σ * (σ - 1))
    (2 * u - 1) * caseIIIF ρ σ = caseIIIFQuad ρ (u - 1) := by
  intro u
  have hu1 : 1 ≤ u := by dsimp [u]; linarith [Real.sqrt_nonneg (σ * (σ - 1))]
  have h2u : 0 < 2 * u - 1 := by linarith
  have hσ_eq : σ = u ^ 2 / (2 * u - 1) := (eq_div_iff h2u.ne').mpr (sigma_mul_two_u_sub_one hσ)
  have hrt_eq : Real.sqrt (σ * (σ - 1)) = u - σ := by dsimp [u]; ring
  rw [caseIIIF_apply, hrt_eq, hσ_eq]
  dsimp [caseIIIFQuad]
  field_simp [h2u.ne']; ring

private theorem yOfSigma_strictMono : StrictMonoOn yOfSigma (Ici 1) := by
  intro a ha b hb hab
  dsimp [yOfSigma]
  have hlt : a * (a - 1) < b * (b - 1) := by nlinarith [mem_Ici.mp ha, mem_Ici.mp hb]
  have ha0 : 0 ≤ a * (a - 1) :=
    mul_nonneg (by linarith [mem_Ici.mp ha]) (by linarith [mem_Ici.mp ha])
  linarith [Real.sqrt_lt_sqrt ha0 hlt]

private theorem yOfSigma_sigmaOfY {y : ℝ} (hy : 0 ≤ y) : yOfSigma (sigmaOfY y) = y := by
  dsimp [yOfSigma, sigmaOfY]
  have h2y : 0 < 2 * y + 1 := by linarith
  have hprod : (y + 1) ^ 2 / (2 * y + 1) * ((y + 1) ^ 2 / (2 * y + 1) - 1) =
      (y * (y + 1) / (2 * y + 1)) ^ 2 := by
    field_simp [h2y.ne']; ring
  rw [hprod, Real.sqrt_sq (div_nonneg (mul_nonneg hy (by linarith)) h2y.le)]
  field_simp [h2y.ne']; ring

private theorem one_lt_sigmaOfY {y : ℝ} (hy : 0 < y) : 1 < sigmaOfY y := by
  dsimp [sigmaOfY]; rw [one_lt_div (by linarith)]; nlinarith

/-- Exact reduction of the polynomial in Eq. (62) to `caseIIIF`: for `μ > 0`, `σ > 1`, and
`r₀² = caseUpperRootSq μ σ`, setting `u := σ + √(σ(σ-1))`, the Eq. (62) polynomial equals
`8 μ⁴ u³ (2 u - 1) caseIIIF ρ σ` and `(2 u - 1) caseIIIF ρ σ` is quadratic in `u - 1`. -/
theorem caseIII_a3g_eq_caseIIIF {μ r₀ ρ σ : ℝ} (hμ : 0 < μ) (hσ : 1 < σ)
    (hr₀ : r₀ ^ 2 = caseUpperRootSq μ σ) :
    let u : ℝ := σ + Real.sqrt (σ * (σ - 1))
    1 < u ∧
      (6 * μ ^ 2 * r₀ ^ 4 * σ * (ρ + 4 * σ) + 3 * ρ * r₀ ^ 8 * (2 * σ - ρ) -
          8 * μ ^ 4 * σ ^ 2 - 12 * μ ^ 3 * ρ * r₀ ^ 2 * σ -
          μ * r₀ ^ 6 * (ρ ^ 2 + 16 * σ ^ 2) =
        μ ^ 4 * 8 * u ^ 3 * (2 * u - 1) * caseIIIF ρ σ) ∧
      (2 * u - 1) * caseIIIF ρ σ =
        (6 * ρ - 4) * (u - 1) ^ 2 + (-6 * ρ ^ 2 + 15 * ρ - 9) * (u - 1) +
          (-7 * ρ ^ 2 + 12 * ρ - 5) := by
  intro u
  have hss : 0 < σ * (σ - 1) := mul_pos (by linarith) (by linarith)
  have hu1 : 1 < u := by dsimp [u]; linarith [Real.sqrt_pos.mpr hss]
  have h2u : 0 < 2 * u - 1 := by linarith
  have hsq : Real.sqrt (σ * μ ^ 2 * (σ - 1)) = μ * Real.sqrt (σ * (σ - 1)) := by
    rw [show σ * μ ^ 2 * (σ - 1) = σ * (σ - 1) * μ ^ 2 by ring, sqrt_mul_sq_nonneg hμ.le]
  have hr2 : r₀ ^ 2 = 2 * μ * u := by
    rw [hr₀, caseUpperRootSq_apply, hsq]; dsimp [u]; ring
  have hquad : (2 * u - 1) * caseIIIF ρ σ =
      (6 * ρ - 4) * (u - 1) ^ 2 + (-6 * ρ ^ 2 + 15 * ρ - 9) * (u - 1) +
        (-7 * ρ ^ 2 + 12 * ρ - 5) := by
    have hq := mul_caseIIIF_eq_quad (ρ := ρ) hσ.le
    dsimp only [caseIIIFQuad] at hq
    exact hq
  refine ⟨hu1, ?_, hquad⟩
  have hr4 : r₀ ^ 4 = 4 * μ ^ 2 * u ^ 2 := by rw [show r₀ ^ 4 = (r₀ ^ 2) ^ 2 by ring, hr2]; ring
  have hr6 : r₀ ^ 6 = 8 * μ ^ 3 * u ^ 3 := by rw [show r₀ ^ 6 = (r₀ ^ 2) ^ 3 by ring, hr2]; ring
  have hr8 : r₀ ^ 8 = 16 * μ ^ 4 * u ^ 4 := by rw [show r₀ ^ 8 = (r₀ ^ 2) ^ 4 by ring, hr2]; ring
  have hσ1 : σ * (2 * u - 1) = u ^ 2 := sigma_mul_two_u_sub_one hσ.le
  apply mul_right_cancel₀ (pow_ne_zero 2 h2u.ne')
  calc
    (6 * μ ^ 2 * r₀ ^ 4 * σ * (ρ + 4 * σ) + 3 * ρ * r₀ ^ 8 * (2 * σ - ρ) -
        8 * μ ^ 4 * σ ^ 2 - 12 * μ ^ 3 * ρ * r₀ ^ 2 * σ -
        μ * r₀ ^ 6 * (ρ ^ 2 + 16 * σ ^ 2)) * (2 * u - 1) ^ 2
      = 6 * μ ^ 2 * (4 * μ ^ 2 * u ^ 2) *
          (ρ * (σ * (2 * u - 1)) * (2 * u - 1) + 4 * (σ * (2 * u - 1)) ^ 2) +
        3 * ρ * (16 * μ ^ 4 * u ^ 4) *
          (2 * (σ * (2 * u - 1)) * (2 * u - 1) - ρ * (2 * u - 1) ^ 2) -
        8 * μ ^ 4 * (σ * (2 * u - 1)) ^ 2 -
        12 * μ ^ 3 * ρ * (2 * μ * u) * (σ * (2 * u - 1)) * (2 * u - 1) -
        μ * (8 * μ ^ 3 * u ^ 3) *
          (ρ ^ 2 * (2 * u - 1) ^ 2 + 16 * (σ * (2 * u - 1)) ^ 2) := by
          rw [hr8, hr6, hr4, hr2]; ring
    _ = μ ^ 4 * 8 * u ^ 3 * (2 * u - 1) ^ 2 *
          ((6 * ρ - 4) * (u - 1) ^ 2 + (-6 * ρ ^ 2 + 15 * ρ - 9) * (u - 1) +
            (-7 * ρ ^ 2 + 12 * ρ - 5)) := by
          rw [hσ1]; ring
    _ = μ ^ 4 * 8 * u ^ 3 * (2 * u - 1) * caseIIIF ρ σ * (2 * u - 1) ^ 2 := by
          rw [← hquad]; ring

/-- Along the Case III upper branch Eq. (57), the discriminant condition
`α₂² > 4 α₁ α₃` holds if and only if `caseIIIF ρ σ > 0`. -/
theorem caseIII_discriminant_pos_iff {μ r₀ ρ σ κ ε : ℝ} (hμ : 0 < μ) (hρ : ρ ≠ 0)
    (hε : ε ≠ 0) (hσ : 1 < σ) (hr₀_pos : 0 < r₀) (hr₀ : r₀ ^ 2 = caseUpperRootSq μ σ)
    (hκ : κ = 4 * σ * ε ^ 2 * μ / ρ) :
    4 * alpha1 μ 0 r₀ κ ε * alpha3 μ 0 r₀ κ ε < alpha2 μ 0 r₀ κ ε ^ 2 ↔ 0 < caseIIIF ρ σ := by
  have hgt_μ : μ < r₀ ^ 2 := hr₀ ▸ mu_lt_caseUpperRootSq hμ hσ
  have hr₀_sqrt : Real.sqrt μ < r₀ := (Real.sqrt_lt' hr₀_pos).mpr hgt_μ
  have hD : 0 < r₀ ^ 2 - μ := sub_pos.mpr hgt_μ
  obtain ⟨hu1, ha3g, _⟩ := caseIII_a3g_eq_caseIIIF (ρ := ρ) hμ hσ hr₀
  rw [← sub_pos, caseIII_discriminant_eq_a3g hμ hρ hr₀_sqrt hκ, ha3g]
  have hε4 : 0 < ε ^ 4 := by positivity
  have hpref1 : 0 < 8 * ε ^ 4 * μ / (ρ ^ 2 * (r₀ ^ 2 - μ) ^ 6) :=
    div_pos (mul_pos (mul_pos (by norm_num) hε4) hμ)
      (mul_pos (sq_pos_of_ne_zero hρ) (pow_pos hD 6))
  have hpref2 : 0 < μ ^ 4 * 8 * (σ + Real.sqrt (σ * (σ - 1))) ^ 3 *
      (2 * (σ + Real.sqrt (σ * (σ - 1))) - 1) := by
    have hu_pos : 0 < σ + Real.sqrt (σ * (σ - 1)) := by linarith
    have h2u_pos : 0 < 2 * (σ + Real.sqrt (σ * (σ - 1))) - 1 := by linarith
    exact mul_pos (mul_pos (mul_pos (pow_pos hμ 4) (by norm_num)) (pow_pos hu_pos 3)) h2u_pos
  rw [mul_pos_iff_of_pos_left hpref1, mul_pos_iff_of_pos_left hpref2]

/-- **Source discrepancy in Section 6.3 (`Singh-Nandy-10july2025.tex`, lines 603--632)**: refutes
the claim that `3 r₀⁴ - 5 μ r₀² - 6 μ² > 0` (equivalently `σ > thresholdRatio`) is *necessary* for
`α₃ > 0` in Case III. At `μ = 1, ε = 1, ρ = 4/5, σ = 101/100 < thresholdRatio`, all Case III
inequalities hold (`0 < α₁`, `0 < α₃`, and `4 α₁ α₃ < α₂²`, hence `0 < E`), yet
`3 r₀⁴ - 5 μ r₀² - 6 μ² < 0`. -/
theorem caseIII_necessity_counterexample :
    let μ : ℝ := 1
    let ε : ℝ := 1
    let ρ : ℝ := 4 / 5
    let σ : ℝ := 101 / 100
    let κ : ℝ := 4 * σ * ε ^ 2 * μ / ρ
    let r₀ : ℝ := Real.sqrt (caseUpperRootSq μ σ)
    0 < ρ ∧ ρ < 1 ∧ 1 < σ ∧ σ < thresholdRatio ∧ Real.sqrt μ < r₀ ∧
      0 < ads5MetricFn μ 0 r₀ ∧ 0 < κ ∧ ε ^ 2 * r₀ ^ 4 = ρ * κ * (r₀ ^ 2 - μ) ∧
      3 * r₀ ^ 4 - 5 * μ * r₀ ^ 2 - 6 * μ ^ 2 < 0 ∧
      0 < alpha1 μ 0 r₀ κ ε ∧ 0 < alpha3 μ 0 r₀ κ ε ∧
      4 * alpha1 μ 0 r₀ κ ε * alpha3 μ 0 r₀ κ ε < alpha2 μ 0 r₀ κ ε ^ 2 := by
  intro μ ε ρ σ κ r₀
  have hμ : 0 < μ := by dsimp [μ]; norm_num
  have hρ0 : 0 < ρ := by dsimp [ρ]; norm_num
  have hρ1 : ρ < 1 := by dsimp [ρ]; norm_num
  have hσ1 : 1 < σ := by dsimp [σ]; norm_num
  have hσ_lt : σ < thresholdRatio := lt_trans (by dsimp [σ]; norm_num) thresholdRatio_bounds.1
  have hr2_gt : μ < caseUpperRootSq μ σ := mu_lt_caseUpperRootSq hμ hσ1
  have hr2_eq : r₀ ^ 2 = caseUpperRootSq μ σ := Real.sq_sqrt (by linarith)
  have hr₀_pos : 0 < r₀ := Real.sqrt_pos.mpr (by linarith)
  have hr₀_sqrt : Real.sqrt μ < r₀ := (Real.sqrt_lt' hr₀_pos).mpr (hr2_eq.symm ▸ hr2_gt)
  have hf_pos : 0 < ads5MetricFn μ 0 r₀ := ads5MetricFn_pos_of_gt_sqrt le_rfl hr₀_sqrt
  have hκ_pos : 0 < κ := by dsimp [κ, σ, ε, μ, ρ]; norm_num
  have hρκ_eq : ρ * κ = 4 * σ * ε ^ 2 * μ := by dsimp [κ, ρ]; ring
  have hquad : ε ^ 2 * r₀ ^ 4 = ρ * κ * (r₀ ^ 2 - μ) := by
    have hq0 := caseUpperRootSq_quad (ε := ε) hμ hσ1 hr2_eq; rw [hρκ_eq]; linarith
  have hD : 0 < r₀ ^ 2 - μ := sub_pos.mpr (lt_sq_of_sqrt_lt hr₀_sqrt)
  have ha1_pos : 0 < alpha1 μ 0 r₀ κ ε := by
    rw [alpha1_pos_iff hμ hr₀_sqrt, hquad, mul_assoc]
    exact mul_lt_of_lt_one_left (mul_pos hκ_pos hD) hρ1
  have hs_lo : (1 : ℝ) / 10 < Real.sqrt (101 / 10000) := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hs_hi : Real.sqrt (101 / 10000) < 101 / 1000 :=
    (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have h101 : (101 : ℝ) / 100 * 1 ^ 2 * (101 / 100 - 1) = 101 / 10000 := by norm_num
  have hr2_lo : 2.2 < r₀ ^ 2 := by
    rw [hr2_eq, caseUpperRootSq_apply]; dsimp [μ, σ]; rw [h101]; linarith
  have hr2_hi : r₀ ^ 2 < 2.222 := by
    rw [hr2_eq, caseUpperRootSq_apply]; dsimp [μ, σ]; rw [h101]; linarith
  have hpoly_neg : 3 * r₀ ^ 4 - 5 * μ * r₀ ^ 2 - 6 * μ ^ 2 < 0 := by
    dsimp [μ]; nlinarith
  have ha3_poly_pos : 0 < 3 * r₀ ^ 4 - (6 * ρ - 1) * μ * r₀ ^ 2 - 6 * ρ * μ ^ 2 := by
    dsimp [ρ, μ]; nlinarith
  have ha3_pos : 0 < alpha3 μ 0 r₀ κ ε :=
    (caseIII_alpha3_pos_iff hρ0 (by dsimp [ε]; norm_num) hr₀_sqrt hquad).mpr ha3_poly_pos
  have hF_pos : 0 < caseIIIF ρ σ := by
    rw [caseIIIF_apply]; dsimp [ρ, σ]
    have hsqrt : Real.sqrt (101 / 100 * (101 / 100 - 1)) < 101 / 1000 := by
      have heq : (101 / 100 : ℝ) * (101 / 100 - 1) = 101 / 10000 := by norm_num
      rw [heq]; exact hs_hi
    linarith
  have hdisc_pos : 4 * alpha1 μ 0 r₀ κ ε * alpha3 μ 0 r₀ κ ε < alpha2 μ 0 r₀ κ ε ^ 2 :=
    (caseIII_discriminant_pos_iff hμ hρ0.ne' (by dsimp [ε]; norm_num) hσ1 hr₀_pos hr2_eq
      rfl).mpr hF_pos
  exact ⟨hρ0, hρ1, hσ1, hσ_lt, hr₀_sqrt, hf_pos, hκ_pos, hquad, hpoly_neg,
    ha1_pos, ha3_pos, hdisc_pos⟩

/-- For ALL `ρ ∈ Set.Ioc 0 (2 / 3)` and ALL `σ > 1`, `caseIIIF ρ σ < 0`
(covering `ρ = 0.4, 0.5, 0.6` in Fig. 2). -/
theorem caseIIIF_neg_of_le_two_thirds {ρ σ : ℝ} (hρ : ρ ∈ Set.Ioc 0 (2 / 3)) (hσ : 1 < σ) :
    caseIIIF ρ σ < 0 := by
  have hρ0 : 0 < ρ := hρ.1
  have hρ23 : ρ ≤ 2 / 3 := hρ.2
  have hρ1 : ρ < 1 := lt_of_le_of_lt hρ23 (by norm_num)
  let u : ℝ := σ + Real.sqrt (σ * (σ - 1))
  have hu1 : 1 < u := by
    dsimp [u]
    linarith [Real.sqrt_pos.mpr (mul_pos (by linarith : 0 < σ) (by linarith : 0 < σ - 1))]
  have h2u : 0 < 2 * u - 1 := by linarith
  have hy : 0 < u - 1 := by linarith
  have hquad := mul_caseIIIF_eq_quad (ρ := ρ) hσ.le
  change (2 * u - 1) * caseIIIF ρ σ = caseIIIFQuad ρ (u - 1) at hquad
  have hA : 6 * ρ - 4 ≤ 0 := by linarith
  have hB : -6 * ρ ^ 2 + 15 * ρ - 9 < 0 := by
    have hfac : -6 * ρ ^ 2 + 15 * ρ - 9 = -3 * (3 - 2 * ρ) * (1 - ρ) := by ring
    rw [hfac]
    have h1 : 0 < 3 - 2 * ρ := by linarith
    have h2 : 0 < 1 - ρ := by linarith
    nlinarith
  have hC : -7 * ρ ^ 2 + 12 * ρ - 5 < 0 := by
    have hfac : -7 * ρ ^ 2 + 12 * ρ - 5 = (7 * ρ - 5) * (1 - ρ) := by ring
    rw [hfac]; exact mul_neg_of_neg_of_pos (by linarith) (by linarith)
  have hQ_neg : caseIIIFQuad ρ (u - 1) < 0 := by
    dsimp [caseIIIFQuad]
    have h1 : (6 * ρ - 4) * (u - 1) ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hA (sq_nonneg _)
    have h2 : (-6 * ρ ^ 2 + 15 * ρ - 9) * (u - 1) < 0 := mul_neg_of_neg_of_pos hB hy
    linarith
  rw [← hquad] at hQ_neg
  exact (mul_neg_iff.mp hQ_neg).resolve_right (fun ⟨h, _⟩ ↦ by linarith) |>.2

/-- Explicit confirmation of Fig. 2 (`ρ ∈ {0.4, 0.5, 0.6}`): `caseIIIF ρ σ < 0`
for all `σ > thresholdRatio` (indeed for all `σ > 1`). -/
theorem caseIIIF_neg_fig_negroot {ρ σ : ℝ} (hρ : ρ = 4 / 10 ∨ ρ = 5 / 10 ∨ ρ = 6 / 10)
    (hσ : thresholdRatio < σ) : caseIIIF ρ σ < 0 := by
  have hmem : ρ ∈ Set.Ioc 0 (2 / 3) := by
    rcases hρ with rfl | rfl | rfl <;> exact ⟨by norm_num, by norm_num⟩
  exact caseIIIF_neg_of_le_two_thirds hmem (lt_trans one_lt_thresholdRatio hσ)

/-- Necessity of `2 / 3 < ρ` (Eq. (64)) in Case III: if `0 < ρ < 1`, `1 < σ`, and
`0 < caseIIIF ρ σ`, then `2 / 3 < ρ`. -/
theorem caseIII_rho_range {ρ σ : ℝ} (hρ0 : 0 < ρ) (_hρ1 : ρ < 1) (hσ : 1 < σ)
    (hF : 0 < caseIIIF ρ σ) : 2 / 3 < ρ := by
  by_contra hle; push Not at hle
  linarith [caseIIIF_neg_of_le_two_thirds ⟨hρ0, hle⟩ hσ]

/-- For `ρ = 0.9 = 9 / 10`, `caseIIIF (9 / 10) σ > 0` for ALL `σ > 1`
(matching Fig. 1). -/
theorem caseIIIF_pos_of_nine_tenths {σ : ℝ} (hσ : 1 < σ) :
    0 < caseIIIF (9 / 10) σ := by
  let u : ℝ := σ + Real.sqrt (σ * (σ - 1))
  have hu1 : 1 < u := by
    dsimp [u]
    linarith [Real.sqrt_pos.mpr (mul_pos (by linarith : 0 < σ) (by linarith : 0 < σ - 1))]
  have h2u : 0 < 2 * u - 1 := by linarith
  have hquad := mul_caseIIIF_eq_quad (ρ := 9 / 10) hσ.le
  change (2 * u - 1) * caseIIIF (9 / 10) σ = caseIIIFQuad (9 / 10) (u - 1) at hquad
  have hQ_pos : 0 < caseIIIFQuad (9 / 10) (u - 1) := by
    rw [show caseIIIFQuad (9 / 10) (u - 1) = 7 / 5 * (u - 1 - 9 / 70) ^ 2 + 187 / 1750 by
      dsimp [caseIIIFQuad]; ring]
    positivity
  rw [← hquad, mul_pos_iff_of_pos_left h2u] at hQ_pos
  exact hQ_pos

/-- For every `ρ ∈ Set.Ioo (2 / 3) 1`, there exists `σ_* ≥ 1` (equal to the highest root of
`caseIIIF ρ` in `(1, ∞)` when roots exist, and `1` otherwise) such that
`caseIIIF ρ σ > 0` for all `σ > σ_*`. -/
theorem caseIIIF_exists_highest_root_and_pos {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (2 / 3) 1) :
    ∃ σ_star : ℝ, 1 ≤ σ_star ∧
      (∀ σ : ℝ, σ_star < σ → 0 < caseIIIF ρ σ) ∧
      ((∃ σ : ℝ, 1 < σ ∧ caseIIIF ρ σ = 0) →
        1 < σ_star ∧ caseIIIF ρ σ_star = 0 ∧
        ∀ σ : ℝ, 1 < σ → caseIIIF ρ σ = 0 → σ ≤ σ_star) ∧
      ((¬ ∃ σ : ℝ, 1 < σ ∧ caseIIIF ρ σ = 0) → σ_star = 1) := by
  let A : ℝ := 6 * ρ - 4
  let B : ℝ := -6 * ρ ^ 2 + 15 * ρ - 9
  let C : ℝ := -7 * ρ ^ 2 + 12 * ρ - 5
  have hA : 0 < A := by dsimp [A]; linarith [hρ.1]
  have hB : B < 0 := by
    dsimp [B]
    have hfac : -6 * ρ ^ 2 + 15 * ρ - 9 = -3 * (3 - 2 * ρ) * (1 - ρ) := by ring
    rw [hfac]
    have h1 : 0 < 3 - 2 * ρ := by linarith [hρ.2]
    have h2 : 0 < 1 - ρ := by linarith [hρ.2]
    nlinarith
  let Δ : ℝ := B ^ 2 - 4 * A * C
  have hcs (y : ℝ) : 4 * A * caseIIIFQuad ρ y = (2 * A * y + B) ^ 2 - Δ := by
    dsimp [caseIIIFQuad, A, B, C, Δ]; ring
  rcases lt_or_ge Δ 0 with hΔ | hΔ
  · have hpos_all : ∀ σ : ℝ, 1 < σ → 0 < caseIIIF ρ σ := fun σ hσ ↦ by
      have hquad := mul_caseIIIF_eq_quad (ρ := ρ) hσ.le
      let u := σ + Real.sqrt (σ * (σ - 1))
      have hu1 : 1 < u := by
        dsimp [u]
        linarith [Real.sqrt_pos.mpr (mul_pos (by linarith : 0 < σ) (by linarith : 0 < σ - 1))]
      have h2u : 0 < 2 * u - 1 := by linarith
      have h4A : 0 < 4 * A * caseIIIFQuad ρ (u - 1) := by
        rw [hcs]; linarith [sq_nonneg (2 * A * (u - 1) + B)]
      have hQ : 0 < caseIIIFQuad ρ (u - 1) :=
        (mul_pos_iff_of_pos_left (by linarith : 0 < 4 * A)).mp h4A
      change (2 * u - 1) * caseIIIF ρ σ = caseIIIFQuad ρ (u - 1) at hquad
      rw [← hquad, mul_pos_iff_of_pos_left h2u] at hQ
      exact hQ
    refine ⟨1, le_rfl, hpos_all, ?_, fun _ ↦ rfl⟩
    rintro ⟨σ, hσ, h0⟩
    exact absurd h0 (hpos_all σ hσ).ne'
  · let y_star : ℝ := (-B + Real.sqrt Δ) / (2 * A)
    have hy_star_pos : 0 < y_star :=
      div_pos (by linarith [Real.sqrt_nonneg Δ]) (by linarith)
    let σ_star : ℝ := sigmaOfY y_star
    have hσ_star_gt : 1 < σ_star := one_lt_sigmaOfY hy_star_pos
    have hlin : 2 * A * y_star + B = Real.sqrt Δ := by dsimp [y_star]; field_simp [hA.ne']; ring
    have hQ_root : caseIIIFQuad ρ y_star = 0 := by
      have h4 := hcs y_star
      rw [hlin, Real.sq_sqrt hΔ, sub_self, mul_eq_zero] at h4
      exact h4.resolve_left (by linarith)
    have hF_root : caseIIIF ρ σ_star = 0 := by
      have hquad := mul_caseIIIF_eq_quad (ρ := ρ) hσ_star_gt.le
      have hy_eq : σ_star + Real.sqrt (σ_star * (σ_star - 1)) - 1 = y_star :=
        yOfSigma_sigmaOfY hy_star_pos.le
      let u := σ_star + Real.sqrt (σ_star * (σ_star - 1))
      have h2u : 0 < 2 * u - 1 := by
        have : 1 < u := by linarith
        linarith
      change (2 * u - 1) * caseIIIF ρ σ_star = caseIIIFQuad ρ (u - 1) at hquad
      change u - 1 = y_star at hy_eq
      rw [hy_eq, hQ_root, mul_eq_zero] at hquad
      exact hquad.resolve_left h2u.ne'
    have hpos_above : ∀ σ : ℝ, σ_star < σ → 0 < caseIIIF ρ σ := fun σ hσ ↦ by
      have hσ1 : 1 < σ := lt_trans hσ_star_gt hσ
      have hy_gt : y_star < yOfSigma σ := by
        have hinc := yOfSigma_strictMono (mem_Ici.mpr hσ_star_gt.le) (mem_Ici.mpr hσ1.le) hσ
        rwa [yOfSigma_sigmaOfY hy_star_pos.le] at hinc
      have hlin_gt : Real.sqrt Δ < 2 * A * yOfSigma σ + B := by nlinarith
      have h4A : 0 < 4 * A * caseIIIFQuad ρ (yOfSigma σ) := by
        rw [hcs]
        have hsq : Δ < (2 * A * yOfSigma σ + B) ^ 2 := by
          rw [← Real.sq_sqrt hΔ]
          exact sq_lt_sq' (by linarith [Real.sqrt_nonneg Δ]) hlin_gt
        linarith
      have hQ : 0 < caseIIIFQuad ρ (yOfSigma σ) :=
        (mul_pos_iff_of_pos_left (by linarith : 0 < 4 * A)).mp h4A
      have hquad := mul_caseIIIF_eq_quad (ρ := ρ) hσ1.le
      let u := σ + Real.sqrt (σ * (σ - 1))
      have h2u : 0 < 2 * u - 1 := by
        have : 1 ≤ u := by dsimp [u]; linarith [Real.sqrt_nonneg (σ * (σ - 1))]
        linarith
      change (2 * u - 1) * caseIIIF ρ σ = caseIIIFQuad ρ (yOfSigma σ) at hquad
      rw [← hquad, mul_pos_iff_of_pos_left h2u] at hQ
      exact hQ
    refine ⟨σ_star, hσ_star_gt.le, hpos_above, fun _ ↦ ⟨hσ_star_gt, hF_root, fun σ _ h0 ↦ ?_⟩,
      fun hno ↦ absurd ⟨σ_star, hσ_star_gt, hF_root⟩ hno⟩
    by_contra hgt; push Not at hgt
    exact absurd h0 (hpos_above σ hgt).ne'

private theorem continuousOn_caseIIIF (ρ : ℝ) : ContinuousOn (caseIIIF ρ) (Ici 1) := by
  have h1 : Continuous (fun σ : ℝ ↦ ρ * (15 * σ + ρ - 8 * ρ * σ - 3)) := by fun_prop
  have h2 : Continuous (fun σ : ℝ ↦ (8 * ρ - 1) * (ρ - 1) * Real.sqrt (σ * (σ - 1))) := by
    fun_prop
  have h3 : Continuous (fun σ : ℝ ↦ 5 * σ) := by fun_prop
  exact ((h1.add h2).sub h3).continuousOn

private theorem caseIIIF_root_in_Ioo {ρ lo hi : ℝ} (hρ : ρ ∈ Set.Ioo (2 / 3) 1) (hlo1 : 1 < lo)
    (hlohi : lo < hi) (hF_lo : caseIIIF ρ lo < 0) (hF_hi : 0 < caseIIIF ρ hi)
    (hvert : 0 ≤ 2 * (6 * ρ - 4) * yOfSigma hi + (-6 * ρ ^ 2 + 15 * ρ - 9)) :
    ∃ σ_star ∈ Set.Ioo lo hi,
      caseIIIF ρ σ_star = 0 ∧ ∀ σ : ℝ, σ_star < σ → 0 < caseIIIF ρ σ := by
  obtain ⟨σ_star, _, hpos_above, hroot_iff, _⟩ := caseIIIF_exists_highest_root_and_pos hρ
  have hivt : ∃ c ∈ Ioo lo hi, caseIIIF ρ c = 0 := by
    have hcont : ContinuousOn (caseIIIF ρ) (Icc lo hi) :=
      (continuousOn_caseIIIF ρ).mono (fun x hx ↦ mem_Ici.mpr (by linarith [(mem_Icc.mp hx).1]))
    exact intermediate_value_Ioo hlohi.le hcont ⟨hF_lo, hF_hi⟩
  obtain ⟨c, hc, hc0⟩ := hivt
  obtain ⟨_, hroot_eq, _⟩ := hroot_iff ⟨c, lt_trans hlo1 hc.1, hc0⟩
  have h_gt_lo : lo < σ_star := by
    by_contra hle; push Not at hle
    rcases lt_or_eq_of_le hle with hlt | heq
    · linarith [hpos_above lo hlt]
    · rw [← heq] at hF_lo; linarith
  have h_all_hi : ∀ σ : ℝ, hi ≤ σ → 0 < caseIIIF ρ σ := fun σ hσ ↦ by
    have hσ0 : 1 ≤ hi := by linarith
    have hσ1 : 1 ≤ σ := le_trans hσ0 hσ
    have hy_ge : yOfSigma hi ≤ yOfSigma σ :=
      yOfSigma_strictMono.monotoneOn (mem_Ici.mpr hσ0) (mem_Ici.mpr hσ1) hσ
    have hquad0 := mul_caseIIIF_eq_quad (ρ := ρ) hσ0
    let u₀ := hi + Real.sqrt (hi * (hi - 1))
    have h2u₀ : 0 < 2 * u₀ - 1 := by
      have : 1 ≤ u₀ := by dsimp [u₀]; linarith [Real.sqrt_nonneg (hi * (hi - 1))]
      linarith
    have hQ0 : 0 < caseIIIFQuad ρ (yOfSigma hi) := by
      change (2 * u₀ - 1) * caseIIIF ρ hi = caseIIIFQuad ρ (yOfSigma hi) at hquad0
      rw [← hquad0]; exact mul_pos h2u₀ hF_hi
    have hdiff : caseIIIFQuad ρ (yOfSigma σ) - caseIIIFQuad ρ (yOfSigma hi) =
        (yOfSigma σ - yOfSigma hi) * ((6 * ρ - 4) * (yOfSigma σ - yOfSigma hi) +
          (2 * (6 * ρ - 4) * yOfSigma hi + (-6 * ρ ^ 2 + 15 * ρ - 9))) := by
      dsimp [caseIIIFQuad]; ring
    have hQ : 0 < caseIIIFQuad ρ (yOfSigma σ) := by
      have hA : 0 < 6 * ρ - 4 := by linarith [hρ.1]
      have hnonneg : 0 ≤ (yOfSigma σ - yOfSigma hi) *
          ((6 * ρ - 4) * (yOfSigma σ - yOfSigma hi) +
            (2 * (6 * ρ - 4) * yOfSigma hi + (-6 * ρ ^ 2 + 15 * ρ - 9))) :=
        mul_nonneg (sub_nonneg.mpr hy_ge)
          (add_nonneg (mul_nonneg hA.le (sub_nonneg.mpr hy_ge)) hvert)
      linarith
    have hquad := mul_caseIIIF_eq_quad (ρ := ρ) hσ1
    let u := σ + Real.sqrt (σ * (σ - 1))
    have h2u : 0 < 2 * u - 1 := by
      have : 1 ≤ u := by dsimp [u]; linarith [Real.sqrt_nonneg (σ * (σ - 1))]
      linarith
    change (2 * u - 1) * caseIIIF ρ σ = caseIIIFQuad ρ (yOfSigma σ) at hquad
    rw [← hquad, mul_pos_iff_of_pos_left h2u] at hQ
    exact hQ
  have h_lt_hi : σ_star < hi := by
    by_contra hle; push Not at hle; linarith [h_all_hi σ_star hle]
  exact ⟨σ_star, ⟨h_gt_lo, h_lt_hi⟩, hroot_eq, hpos_above⟩

/-- Numerical verification for `ρ = 0.7` in Fig. 1:
`caseIIIF (7/10) 4.37657 < 0 < caseIIIF (7/10) 4.37659`, and the highest root
`σ_* ∈ (4.37657, 4.37659)` (matching `σ_* = 4.37658`) satisfies
`∀ σ > σ_*, caseIIIF (7/10) σ > 0`. -/
theorem caseIIIF_seven_tenths_root :
    caseIIIF (7 / 10) (437657 / 100000) < 0 ∧
      0 < caseIIIF (7 / 10) (437659 / 100000) ∧
      ∃ σ_star ∈ Set.Ioo (437657 / 100000 : ℝ) (437659 / 100000),
        caseIIIF (7 / 10) σ_star = 0 ∧
        ∀ σ : ℝ, σ_star < σ → 0 < caseIIIF (7 / 10) σ := by
  have hlo : caseIIIF (7 / 10) (437657 / 100000) < 0 := by
    rw [caseIIIF_apply]
    have hsqrt : (79 / 50 * (437657 / 100000 : ℝ) - 161 / 100) / (69 / 50) <
        Real.sqrt (437657 / 100000 * (437657 / 100000 - 1)) := Real.lt_sqrt_of_sq_lt (by norm_num)
    linarith
  have hhi : 0 < caseIIIF (7 / 10) (437659 / 100000) := by
    rw [caseIIIF_apply]
    have hsqrt : Real.sqrt (437659 / 100000 * (437659 / 100000 - 1)) <
        (79 / 50 * (437659 / 100000 : ℝ) - 161 / 100) / (69 / 50) :=
      (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    linarith
  have hvert : 0 ≤ 2 * (6 * (7 / 10 : ℝ) - 4) * yOfSigma (437659 / 100000) +
      (-6 * (7 / 10) ^ 2 + 15 * (7 / 10) - 9) := by
    have hy : 3.6 ≤ yOfSigma (437659 / 100000) := by
      dsimp [yOfSigma]
      have hs := Real.lt_sqrt_of_sq_lt (by norm_num : (1 : ℝ) ^ 2 < 437659 / 100000 *
        (437659 / 100000 - 1))
      linarith
    nlinarith
  exact ⟨hlo, hhi, caseIIIF_root_in_Ioo ⟨by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    hlo hhi hvert⟩

/-- Numerical verification for `ρ = 0.8` in Fig. 1:
`caseIIIF (8/10) 1.28032 < 0 < caseIIIF (8/10) 1.28034`, and the highest root
`σ_* ∈ (1.28032, 1.28034)` (matching `σ_* = 1.28033`) satisfies
`∀ σ > σ_*, caseIIIF (8/10) σ > 0`. -/
theorem caseIIIF_eight_tenths_root :
    caseIIIF (8 / 10) (128032 / 100000) < 0 ∧
      0 < caseIIIF (8 / 10) (128034 / 100000) ∧
      ∃ σ_star ∈ Set.Ioo (128032 / 100000 : ℝ) (128034 / 100000),
        caseIIIF (8 / 10) σ_star = 0 ∧
        ∀ σ : ℝ, σ_star < σ → 0 < caseIIIF (8 / 10) σ := by
  have hlo : caseIIIF (8 / 10) (128032 / 100000) < 0 := by
    rw [caseIIIF_apply]
    have hsqrt : (47 / 25 * (128032 / 100000 : ℝ) - 44 / 25) / (27 / 25) <
        Real.sqrt (128032 / 100000 * (128032 / 100000 - 1)) := Real.lt_sqrt_of_sq_lt (by norm_num)
    linarith
  have hhi : 0 < caseIIIF (8 / 10) (128034 / 100000) := by
    rw [caseIIIF_apply]
    have hsqrt : Real.sqrt (128034 / 100000 * (128034 / 100000 - 1)) <
        (47 / 25 * (128034 / 100000 : ℝ) - 44 / 25) / (27 / 25) :=
      (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    linarith
  have hvert : 0 ≤ 2 * (6 * (8 / 10 : ℝ) - 4) * yOfSigma (128034 / 100000) +
      (-6 * (8 / 10) ^ 2 + 15 * (8 / 10) - 9) := by
    have hy : 0.6 ≤ yOfSigma (128034 / 100000) := by
      dsimp [yOfSigma]
      have hs := Real.lt_sqrt_of_sq_lt (by norm_num : (0.5 : ℝ) ^ 2 < 128034 / 100000 *
        (128034 / 100000 - 1))
      linarith
    nlinarith
  exact ⟨hlo, hhi, caseIIIF_root_in_Ioo ⟨by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    hlo hhi hvert⟩

/-- **Case III existence of stretched horizon**: for any `μ, ε, α', ħ > 0` and any
`ρ ∈ Set.Ioo (2 / 3) 1`, there exists `σ > thresholdRatio` yielding `r₀ > √μ`, `κ > 0`,
`α₁ > 0`, `α₃ > 0`, `α₂² > 4 α₁ α₃`, `E > 0`, and Hermite oscillator modes solving Eq. (34). -/
theorem caseIII_stretched_horizon_exists {μ ε α' ħ ρ : ℝ} (hμ : 0 < μ) (hε : 0 < ε)
    (hα' : 0 < α') (hħ : 0 < ħ) (hρ : ρ ∈ Set.Ioo (2 / 3) 1) :
    ∃ σ κ r₀ ω E : ℝ,
      thresholdRatio < σ ∧ 0 < κ ∧ r₀ = Real.sqrt (caseUpperRootSq μ σ) ∧
      Real.sqrt μ < r₀ ∧ 0 < ads5MetricFn μ 0 r₀ ∧
      r₀ < trappingRadius r₀ (alpha2 μ 0 r₀ κ ε) (alpha3 μ 0 r₀ κ ε) ∧
      0 < ω ∧ ω ^ 2 = alpha3 μ 0 r₀ κ ε ∧
      E = shoEnergy α' (alpha1 μ 0 r₀ κ ε) (alpha2 μ 0 r₀ κ ε) (alpha3 μ 0 r₀ κ ε) ∧
      0 < alpha1 μ 0 r₀ κ ε ∧ 0 < alpha3 μ 0 r₀ κ ε ∧
      4 * alpha1 μ 0 r₀ κ ε * alpha3 μ 0 r₀ κ ε < alpha2 μ 0 r₀ κ ε ^ 2 ∧ 0 < E ∧
      ∀ (n : ℕ), E = oscEigenEnergy n ħ ω →
        (∀ x, wfApproxODE α' ħ (alpha1 μ 0 r₀ κ ε) (alpha2 μ 0 r₀ κ ε) (alpha3 μ 0 r₀ κ ε)
          (fun y ↦ radialEigenfn (hermiteScale (shoMass α') ω ħ) n
            (y + alpha2 μ 0 r₀ κ ε / (2 * ω ^ 2))) x = 0) ∧
        (∀ ξ, shoODE (shoMass α') ħ ω E
          (radialEigenfn (hermiteScale (shoMass α') ω ħ) n) ξ = 0) ∧
        ∫ ξ : ℝ, radialEigenfn (hermiteScale (shoMass α') ω ħ) n ξ ^ 2 = 1 := by
  obtain ⟨σ_star, _hσ_ge, hpos_above, _⟩ := caseIIIF_exists_highest_root_and_pos hρ
  let σ : ℝ := max σ_star thresholdRatio + 1
  have hσ_tr : thresholdRatio < σ := lt_of_le_of_lt (le_max_right _ _) (by linarith)
  have hσ_st : σ_star < σ := lt_of_le_of_lt (le_max_left _ _) (by linarith)
  have hσ1 : 1 < σ := lt_trans one_lt_thresholdRatio hσ_tr
  have hσ_pos : 0 < σ := by linarith
  have hρ0 : 0 < ρ := lt_trans (by norm_num) hρ.1
  have hρ1 : ρ < 1 := hρ.2
  let κ : ℝ := 4 * σ * ε ^ 2 * μ / ρ
  let r₀ : ℝ := Real.sqrt (caseUpperRootSq μ σ)
  have hκ_pos : 0 < κ := by dsimp [κ]; positivity
  have hr2_gt : μ < caseUpperRootSq μ σ := mu_lt_caseUpperRootSq hμ hσ1
  have hr2_eq : r₀ ^ 2 = caseUpperRootSq μ σ := Real.sq_sqrt (by linarith)
  have hr₀_pos : 0 < r₀ := Real.sqrt_pos.mpr (by linarith)
  have hr₀_sqrt : Real.sqrt μ < r₀ := (Real.sqrt_lt' hr₀_pos).mpr (hr2_eq.symm ▸ hr2_gt)
  have hf_pos : 0 < ads5MetricFn μ 0 r₀ := ads5MetricFn_pos_of_gt_sqrt le_rfl hr₀_sqrt
  have hρκ_eq : ρ * κ = 4 * σ * ε ^ 2 * μ := by dsimp [κ]; field_simp [hρ0.ne']
  have hD : 0 < r₀ ^ 2 - μ := sub_pos.mpr (lt_sq_of_sqrt_lt hr₀_sqrt)
  have hquad : ε ^ 2 * r₀ ^ 4 = ρ * κ * (r₀ ^ 2 - μ) := by
    have hq0 := caseUpperRootSq_quad (ε := ε) hμ hσ1 hr2_eq; rw [hρκ_eq]; linarith
  have h1 : 0 < alpha1 μ 0 r₀ κ ε := by
    rw [alpha1_pos_iff hμ hr₀_sqrt, hquad, mul_assoc]
    exact mul_lt_of_lt_one_left (mul_pos hκ_pos hD) hρ1
  have h3 : 0 < alpha3 μ 0 r₀ κ ε :=
    (caseIII_sufficient hρ0 hρ1 hμ hε.ne' hσ_tr hr₀_pos hr2_eq rfl).2
  have hr2_2μ : ρ * (2 * μ) < r₀ ^ 2 := by
    have h2 : 2 * μ < r₀ ^ 2 := hr2_eq ▸ two_mu_lt_caseUpperRootSq hμ hσ1
    have hmul : ρ * (2 * μ) < 1 * (2 * μ) := mul_lt_mul_of_pos_right hρ1 (by linarith)
    linarith
  have htrap : r₀ < trappingRadius r₀ (alpha2 μ 0 r₀ κ ε) (alpha3 μ 0 r₀ κ ε) :=
    trappingRadius_gt_of_ratio hμ hρ0 hε.ne' hr₀_sqrt hr2_2μ hquad h3
  have hdisc : 4 * alpha1 μ 0 r₀ κ ε * alpha3 μ 0 r₀ κ ε < alpha2 μ 0 r₀ κ ε ^ 2 :=
    (caseIII_discriminant_pos_iff hμ hρ0.ne' hε.ne' hσ1 hr₀_pos hr2_eq rfl).mpr
      (hpos_above σ hσ_st)
  let ω : ℝ := Real.sqrt (alpha3 μ 0 r₀ κ ε)
  let E : ℝ := shoEnergy α' (alpha1 μ 0 r₀ κ ε) (alpha2 μ 0 r₀ κ ε) (alpha3 μ 0 r₀ κ ε)
  have hω_pos : 0 < ω := Real.sqrt_pos.mpr h3
  have hω2 : ω ^ 2 = alpha3 μ 0 r₀ κ ε := Real.sq_sqrt h3.le
  have hE_pos : 0 < E := (shoEnergy_pos_iff hα' h3).mpr hdisc
  refine ⟨σ, κ, r₀, ω, E, hσ_tr, hκ_pos, rfl, hr₀_sqrt, hf_pos, htrap, hω_pos, hω2, rfl,
    h1, h3, hdisc, hE_pos, fun n hn ↦ ⟨?_, ?_, ?_⟩⟩
  · intro x; rw [← hω2]
    exact radialEigenfn_solves_wfApproxODE hα' hω_pos hħ n (hω2.symm ▸ hn) x
  · intro ξ; rw [hn]
    exact radialEigenfn_solves_sho (by rw [shoMass_apply]; positivity) hω_pos hħ n ξ
  · exact radialEigenfn_norm_sq (by rw [hermiteScale_apply, shoMass_apply]; positivity) n

end Papers.arxiv_2507_07690

end
