module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Valentio Iverson, Gautam Kamath, Argyris
   Mouzakis, "Optimal Differentially Private Sampling of Unbounded Gaussians", arXiv:2503.01766
   (v1), https://arxiv.org/abs/2503.01766v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_01766.DivergenceAndPrivacy
public import Papers.arxiv_2503_01766.EstimatorDefs

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Propose-Test-Release Mechanism (Lemma 3.4, Counterexample & Repair)

This module formalizes the Propose-Test-Release mechanism of Lemma 3.4
from *Optimal Differentially Private Sampling of Unbounded Gaussians* (`arXiv:2503.01766v1`) under
standard Lean axioms, together with an explicit impossibility counterexample for the sensitivity-2
threshold stated in `arXiv:2503.01766v1` and sharp sensitivity-1 and sensitivity-2 guarantees.

## Main declarations

- `Papers.arxiv_2503_01766.ptrHalfWidth_pos`, `Papers.arxiv_2503_01766.ptrPassProb_mem_Icc`,
  `Papers.arxiv_2503_01766.ptrPassProb_zero`,
  `Papers.arxiv_2503_01766.ptrPassProb_of_ge_two_mul_halfWidth`,
  `Papers.arxiv_2503_01766.ptrPassProb_antitone`,
  `Papers.arxiv_2503_01766.ptrPassProb_symm`,
  `Papers.arxiv_2503_01766.isProbabilityMeasure_bhsPTR`,
  `Papers.arxiv_2503_01766.isProbabilityMeasure_bhsPTRGate`,
  `Papers.arxiv_2503_01766.ptrPassProb_dp_step`,
  `Papers.arxiv_2503_01766.isApproxIndistinguishable_bhsPTR`,
  `Papers.arxiv_2503_01766.isDifferentiallyPrivate_bhsPTR`,
  `Papers.arxiv_2503_01766.isDifferentiallyPrivate_bhsPTRGate`,
  `Papers.arxiv_2503_01766.two_mul_ptrHalfWidth_le`,
  `Papers.arxiv_2503_01766.bhs_ptr_sensitivity_two_counterexample`,
  `Papers.arxiv_2503_01766.bhs_ptr_sensitivity_one`,
  `Papers.arxiv_2503_01766.bhs_ptr_sensitivity_two`,
  `Papers.arxiv_2503_01766.bhsPTRGate_zero_eq_dirac_some`,
  `Papers.arxiv_2503_01766.bhsPTRGate_eq_dirac_none_of_ge_ptrDiscretizationK`.

## Source correspondence

- `bhs23_failure.tex`: Lemma 3.4.

## Formalization Notes

- Lemma 3.4 (`\label{lem:bhs_ptr}`, `bhs23_failure.tex`, lines
  137–147, `arXiv:2503.01766v1`): for sensitivity $\Delta = 2$, no $(\varepsilon, \delta)$-DP
  mechanism can satisfy $\mathcal{M}_{\mathrm{PTR}}(0) = \mathtt{Pass}$ and
  $\mathcal{M}_{\mathrm{PTR}}(z) = \mathtt{Fail}$ for all
  $z \ge \frac{2\log(1/\delta)}{\varepsilon} + 4$ (disproved at $\varepsilon = 1,
  \delta = 1/100$ in `bhs_ptr_sensitivity_two_counterexample`). The threshold
  $\frac{2\log(1/\delta)}{\varepsilon} + 4$ holds for sensitivity $\Delta = 1$
  (`bhs_ptr_sensitivity_one`), and the sharp threshold for sensitivity $\Delta = 2$ is
  $\frac{4\log(1/\delta)}{\varepsilon} + 4$ (`bhs_ptr_sensitivity_two`).
-/

@[expose] public section
noncomputable section

open InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal

namespace Papers.arxiv_2503_01766

section PTRMechanism

/-- The truncated-Laplace half-width `ptrHalfWidth Δ ε δ` is strictly positive for
$\Delta, \varepsilon, \delta > 0$. -/
theorem ptrHalfWidth_pos {Δ ε δ : ℝ} (hΔ : 0 < Δ) (hε : 0 < ε) (hδ : 0 < δ) :
    0 < ptrHalfWidth Δ ε δ := by
  rw [ptrHalfWidth_def]
  simp only [hΔ, hε, hδ, and_self, ↓reduceIte]
  have hexp : 0 < Real.exp ε - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hε)
  exact mul_pos (div_pos hΔ hε) (Real.log_pos (by linarith [div_pos hexp (mul_pos two_pos hδ)]))

/-- Useful identity: `exp (ε * B / Δ) = 1 + (exp ε - 1) / (2 * δ)`. -/
private lemma exp_mul_ptrHalfWidth_div {Δ ε δ : ℝ} (hΔ : 0 < Δ) (hε : 0 < ε) (hδ : 0 < δ) :
    Real.exp (ε * ptrHalfWidth Δ ε δ / Δ) = 1 + (Real.exp ε - 1) / (2 * δ) := by
  rw [ptrHalfWidth_def]
  simp only [hΔ, hε, hδ, and_self, ↓reduceIte]
  have harg : ε * (Δ / ε * Real.log (1 + (Real.exp ε - 1) / (2 * δ))) / Δ =
      Real.log (1 + (Real.exp ε - 1) / (2 * δ)) := by field_simp [hΔ.ne', hε.ne']
  rw [harg]
  have hexp : 0 < Real.exp ε - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hε)
  exact Real.exp_log (by linarith [div_pos hexp (mul_pos two_pos hδ)])

private lemma ptrPassProb_of_le_zero {Δ ε δ z : ℝ} (hz : z ≤ 0) :
    ptrPassProb Δ ε δ z = 1 := by
  rw [ptrPassProb_def]
  by_cases h : 0 < Δ ∧ 0 < ε ∧ 0 < δ
  · simp [h, hz]
  · simp [h, hz]

private lemma ptrPassProb_of_pos_le_B {Δ ε δ z : ℝ}
    (hΔ : 0 < Δ) (hε : 0 < ε) (hδ : 0 < δ) (hz0 : 0 ≤ z) (hzB : z ≤ ptrHalfWidth Δ ε δ) :
    ptrPassProb Δ ε δ z =
      1 - (δ / (Real.exp ε - 1)) * (Real.exp (ε * z / Δ) - 1) := by
  rw [ptrPassProb_def]
  have hpos : 0 < Δ ∧ 0 < ε ∧ 0 < δ := ⟨hΔ, hε, hδ⟩
  by_cases hz : z ≤ 0
  · have hz_eq : z = 0 := le_antisymm hz hz0
    subst hz_eq; simp [hpos]
  · simp [hpos, hz, hzB]

private lemma ptrPassProb_of_B_le_two_B {Δ ε δ z : ℝ}
    (hΔ : 0 < Δ) (hε : 0 < ε) (hδ : 0 < δ)
    (hBz : ptrHalfWidth Δ ε δ ≤ z) (hz2B : z ≤ 2 * ptrHalfWidth Δ ε δ) :
    ptrPassProb Δ ε δ z =
      (δ / (Real.exp ε - 1)) * (Real.exp (ε * (2 * ptrHalfWidth Δ ε δ - z) / Δ) - 1) := by
  have hB := ptrHalfWidth_pos hΔ hε hδ
  have hpos : 0 < Δ ∧ 0 < ε ∧ 0 < δ := ⟨hΔ, hε, hδ⟩
  rw [ptrPassProb_def]
  by_cases hzB : z ≤ ptrHalfWidth Δ ε δ
  · have hz_eq : z = ptrHalfWidth Δ ε δ := le_antisymm hzB hBz
    subst hz_eq
    have hexp : 0 < Real.exp ε - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hε)
    have hval : δ / (Real.exp ε - 1) * (Real.exp (ε * ptrHalfWidth Δ ε δ / Δ) - 1) = 1 / 2 := by
      rw [exp_mul_ptrHalfWidth_div hΔ hε hδ]
      field_simp [hexp.ne', hδ.ne']; ring
    have hnot0 : ¬ ptrHalfWidth Δ ε δ ≤ 0 := by linarith
    have h2sub : 2 * ptrHalfWidth Δ ε δ - ptrHalfWidth Δ ε δ = ptrHalfWidth Δ ε δ := by ring
    simp only [hpos, and_self, ↓reduceIte, hnot0, le_rfl, h2sub]
    linarith [hval]
  · have hnot0 : ¬ z ≤ 0 := by linarith
    simp [hpos, hnot0, hzB, hz2B]

/-- At score $z = 0$, the PTR pass probability is $1$. -/
@[simp, grind =]
theorem ptrPassProb_zero (Δ ε δ : ℝ) : ptrPassProb Δ ε δ 0 = 1 :=
  ptrPassProb_of_le_zero le_rfl

/-- For any score $z \ge 2 B$, the PTR pass probability is $0$. -/
theorem ptrPassProb_of_ge_two_mul_halfWidth {Δ ε δ z : ℝ}
    (hΔ : 0 < Δ) (hε : 0 < ε) (hδ : 0 < δ) (hz : 2 * ptrHalfWidth Δ ε δ ≤ z) :
    ptrPassProb Δ ε δ z = 0 := by
  have hB := ptrHalfWidth_pos hΔ hε hδ
  have hpos : 0 < Δ ∧ 0 < ε ∧ 0 < δ := ⟨hΔ, hε, hδ⟩
  rw [ptrPassProb_def]
  have hnot0 : ¬ z ≤ 0 := by linarith
  have hnotB : ¬ z ≤ ptrHalfWidth Δ ε δ := by linarith
  by_cases hle : z ≤ 2 * ptrHalfWidth Δ ε δ
  · have heq : 2 * ptrHalfWidth Δ ε δ - z = 0 := by linarith
    simp [hpos, hnot0, hnotB, hle, heq]
  · simp [hpos, hnot0, hnotB, hle]

/-- `ptrPassProb` always takes values in $[0, 1]$. -/
theorem ptrPassProb_mem_Icc (Δ ε δ z : ℝ) :
    0 ≤ ptrPassProb Δ ε δ z ∧ ptrPassProb Δ ε δ z ≤ 1 := by
  by_cases hpos : 0 < Δ ∧ 0 < ε ∧ 0 < δ
  · rcases hpos with ⟨hΔ, hε, hδ⟩
    set B := ptrHalfWidth Δ ε δ
    have hexp : 0 < Real.exp ε - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hε)
    have ha : 0 < δ / (Real.exp ε - 1) := div_pos hδ hexp
    by_cases hz0 : z ≤ 0
    · rw [ptrPassProb_of_le_zero hz0]; exact ⟨zero_le_one, le_rfl⟩
    · by_cases hzB : z ≤ B
      · rw [ptrPassProb_of_pos_le_B hΔ hε hδ (le_of_not_ge hz0) hzB]
        have hu_ge1 : 1 ≤ Real.exp (ε * z / Δ) :=
          Real.one_le_exp (div_nonneg (mul_nonneg hε.le (le_of_not_ge hz0)) hΔ.le)
        have hu_leM : Real.exp (ε * z / Δ) ≤ 1 + (Real.exp ε - 1) / (2 * δ) := by
          rw [← exp_mul_ptrHalfWidth_div hΔ hε hδ]
          exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hzB hε.le) hΔ.le)
        have hprod : δ / (Real.exp ε - 1) * (Real.exp (ε * z / Δ) - 1) ≤ 1 / 2 := by
          calc δ / (Real.exp ε - 1) * (Real.exp (ε * z / Δ) - 1)
            _ ≤ δ / (Real.exp ε - 1) * ((Real.exp ε - 1) / (2 * δ)) :=
              mul_le_mul_of_nonneg_left (by linarith) ha.le
            _ = 1 / 2 := by field_simp [hexp.ne', hδ.ne']
        exact ⟨by linarith, by nlinarith⟩
      · by_cases hz2B : z ≤ 2 * B
        · rw [ptrPassProb_of_B_le_two_B hΔ hε hδ (le_of_not_ge hzB) hz2B]
          have hu_ge1 : 1 ≤ Real.exp (ε * (2 * B - z) / Δ) :=
            Real.one_le_exp (div_nonneg (mul_nonneg hε.le (sub_nonneg.mpr hz2B)) hΔ.le)
          have hu_leM : Real.exp (ε * (2 * B - z) / Δ) ≤ 1 + (Real.exp ε - 1) / (2 * δ) := by
            rw [← exp_mul_ptrHalfWidth_div hΔ hε hδ]
            exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left (by linarith) hε.le) hΔ.le)
          have hprod : δ / (Real.exp ε - 1) * (Real.exp (ε * (2 * B - z) / Δ) - 1) ≤ 1 / 2 := by
            calc δ / (Real.exp ε - 1) * (Real.exp (ε * (2 * B - z) / Δ) - 1)
              _ ≤ δ / (Real.exp ε - 1) * ((Real.exp ε - 1) / (2 * δ)) :=
                mul_le_mul_of_nonneg_left (by linarith) ha.le
              _ = 1 / 2 := by field_simp [hexp.ne', hδ.ne']
          exact ⟨mul_nonneg ha.le (sub_nonneg.mpr hu_ge1), by linarith⟩
        · rw [ptrPassProb_of_ge_two_mul_halfWidth hΔ hε hδ (le_of_not_ge hz2B)]
          exact ⟨le_rfl, zero_le_one⟩
  · rw [ptrPassProb_def]
    by_cases hz : z ≤ 0 <;> simp [hpos, hz]

/-- `ptrPassProb` is antitone in the score $z$. -/
theorem ptrPassProb_antitone {Δ ε δ z₁ z₂ : ℝ} (hz : z₁ ≤ z₂) :
    ptrPassProb Δ ε δ z₂ ≤ ptrPassProb Δ ε δ z₁ := by
  have hmem₁ := ptrPassProb_mem_Icc Δ ε δ z₁
  have hmem₂ := ptrPassProb_mem_Icc Δ ε δ z₂
  by_cases hpos : 0 < Δ ∧ 0 < ε ∧ 0 < δ
  · rcases hpos with ⟨hΔ, hε, hδ⟩
    set B := ptrHalfWidth Δ ε δ
    have hexp : 0 < Real.exp ε - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hε)
    have ha : 0 < δ / (Real.exp ε - 1) := div_pos hδ hexp
    have hhalf_lo : ∀ x : ℝ, 0 ≤ x → x ≤ B → 1 / 2 ≤ ptrPassProb Δ ε δ x := fun x hx0 hxB ↦ by
      rw [ptrPassProb_of_pos_le_B hΔ hε hδ hx0 hxB]
      have hu_leM : Real.exp (ε * x / Δ) ≤ 1 + (Real.exp ε - 1) / (2 * δ) := by
        rw [← exp_mul_ptrHalfWidth_div hΔ hε hδ]
        exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hxB hε.le) hΔ.le)
      have hprod : δ / (Real.exp ε - 1) * (Real.exp (ε * x / Δ) - 1) ≤ 1 / 2 := by
        calc δ / (Real.exp ε - 1) * (Real.exp (ε * x / Δ) - 1)
          _ ≤ δ / (Real.exp ε - 1) * ((Real.exp ε - 1) / (2 * δ)) :=
            mul_le_mul_of_nonneg_left (by linarith) ha.le
          _ = 1 / 2 := by field_simp [hexp.ne', hδ.ne']
      linarith
    have hhalf_hi : ∀ x : ℝ, B ≤ x → x ≤ 2 * B → ptrPassProb Δ ε δ x ≤ 1 / 2 := fun x hBx hx2B ↦ by
      rw [ptrPassProb_of_B_le_two_B hΔ hε hδ hBx hx2B]
      have hu_leM : Real.exp (ε * (2 * B - x) / Δ) ≤ 1 + (Real.exp ε - 1) / (2 * δ) := by
        rw [← exp_mul_ptrHalfWidth_div hΔ hε hδ]
        exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by linarith) hε.le) hΔ.le)
      calc δ / (Real.exp ε - 1) * (Real.exp (ε * (2 * B - x) / Δ) - 1)
        _ ≤ δ / (Real.exp ε - 1) * ((Real.exp ε - 1) / (2 * δ)) :=
          mul_le_mul_of_nonneg_left (by linarith) ha.le
        _ = 1 / 2 := by field_simp [hexp.ne', hδ.ne']
    by_cases h10 : z₁ ≤ 0
    · rw [ptrPassProb_of_le_zero h10]; exact hmem₂.2
    · by_cases h22B : 2 * B ≤ z₂
      · rw [ptrPassProb_of_ge_two_mul_halfWidth hΔ hε hδ h22B]; exact hmem₁.1
      · by_cases h2B : z₂ ≤ B
        · rw [ptrPassProb_of_pos_le_B hΔ hε hδ (le_of_not_ge h10) (hz.trans h2B),
            ptrPassProb_of_pos_le_B hΔ hε hδ (by linarith) h2B]
          have hexp_le : Real.exp (ε * z₁ / Δ) ≤ Real.exp (ε * z₂ / Δ) :=
            Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hz hε.le) hΔ.le)
          nlinarith
        · by_cases h1B : z₁ ≤ B
          · exact (hhalf_hi z₂ (le_of_not_ge h2B) (le_of_not_ge h22B)).trans
              (hhalf_lo z₁ (le_of_not_ge h10) h1B)
          · rw [ptrPassProb_of_B_le_two_B hΔ hε hδ (le_of_not_ge h1B) (by linarith),
              ptrPassProb_of_B_le_two_B hΔ hε hδ (le_of_not_ge h2B) (le_of_not_ge h22B)]
            have hexp_le : Real.exp (ε * (2 * B - z₂) / Δ) ≤ Real.exp (ε * (2 * B - z₁) / Δ) :=
              Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_left (by linarith) hε.le) hΔ.le)
            exact mul_le_mul_of_nonneg_left (by linarith) ha.le
  · rw [ptrPassProb_def, ptrPassProb_def]
    by_cases h20 : z₂ ≤ 0
    · simp [hpos, h20, hz.trans h20]
    · by_cases h10 : z₁ ≤ 0 <;> simp [hpos, h20, h10]

/-- Center symmetry of `ptrPassProb` about $B$:
$1 - p(z) = p(2 B - z)$ for all $z \in \mathbb{R}$. -/
theorem ptrPassProb_symm {Δ ε δ : ℝ} (hΔ : 0 < Δ) (hε : 0 < ε) (hδ : 0 < δ) (z : ℝ) :
    1 - ptrPassProb Δ ε δ z = ptrPassProb Δ ε δ (2 * ptrHalfWidth Δ ε δ - z) := by
  set B := ptrHalfWidth Δ ε δ
  by_cases hz0 : z ≤ 0
  · rw [ptrPassProb_of_le_zero hz0, sub_self,
      ptrPassProb_of_ge_two_mul_halfWidth hΔ hε hδ (by linarith)]
  · by_cases hzB : z ≤ B
    · rw [ptrPassProb_of_pos_le_B hΔ hε hδ (le_of_not_ge hz0) hzB,
        ptrPassProb_of_B_le_two_B hΔ hε hδ (by linarith) (by linarith),
        show 2 * B - (2 * B - z) = z by ring]
      ring
    · by_cases hz2B : z ≤ 2 * B
      · rw [ptrPassProb_of_B_le_two_B hΔ hε hδ (le_of_not_ge hzB) hz2B,
          ptrPassProb_of_pos_le_B hΔ hε hδ (by linarith) (by linarith)]
      · rw [ptrPassProb_of_ge_two_mul_halfWidth hΔ hε hδ (le_of_not_ge hz2B), sub_zero,
          ptrPassProb_of_le_zero (by linarith)]

/-- `bhsPTR Δ ε δ z` is a probability measure on `PTRStatus`. -/
theorem isProbabilityMeasure_bhsPTR (Δ ε δ z : ℝ) :
    IsProbabilityMeasure (bhsPTR Δ ε δ z) := by
  refine ⟨?_⟩
  have hmem := ptrPassProb_mem_Icc Δ ε δ z
  rw [bhsPTR_def, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, FunLike.coe_smul,
    Pi.smul_apply, Pi.smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
    Measure.dirac_apply' _ MeasurableSet.univ]
  simp only [Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one,
    ← ENNReal.ofReal_add hmem.1 (sub_nonneg.mpr hmem.2), add_sub_cancel, ENNReal.ofReal_one]

/-- `bhsPTRGate Δ ε δ z` is a probability measure on `Option Unit`. -/
theorem isProbabilityMeasure_bhsPTRGate (Δ ε δ z : ℝ) :
    IsProbabilityMeasure (bhsPTRGate Δ ε δ z) := by
  have : IsProbabilityMeasure (bhsPTR Δ ε δ z) := isProbabilityMeasure_bhsPTR Δ ε δ z
  rw [bhsPTRGate_def]
  infer_instance

/-- Core one-step DP inequality for `ptrPassProb`: $p(z) \le e^\varepsilon p(z + \Delta) + \delta$
for all $z \in \mathbb{R}$ and all $\Delta, \varepsilon, \delta > 0$. -/
private lemma ptrPassProb_le_exp_mul_add {Δ ε δ : ℝ}
    (hΔ : 0 < Δ) (hε : 0 < ε) (hδ : 0 < δ) (z : ℝ) :
    ptrPassProb Δ ε δ z ≤ Real.exp ε * ptrPassProb Δ ε δ (z + Δ) + δ := by
  set B := ptrHalfWidth Δ ε δ
  set E := Real.exp ε
  set a := δ / (E - 1)
  set M := 1 + (E - 1) / (2 * δ)
  have hE_gt1 : 1 < E := Real.one_lt_exp_iff.mpr hε
  have hE1_pos : 0 < E - 1 := sub_pos.mpr hE_gt1
  have ha_pos : 0 < a := div_pos hδ hE1_pos
  have haE : a * (E - 1) = δ := div_mul_cancel₀ δ hE1_pos.ne'
  have hM_eq : 2 * a * M = 2 * a + 1 := by
    dsimp [a, M]; field_simp [hE1_pos.ne', hδ.ne']
  have hM_exp : Real.exp (ε * B / Δ) = M := exp_mul_ptrHalfWidth_div hΔ hε hδ
  have hM2_exp : Real.exp (ε * (2 * B) / Δ) = M ^ 2 := by
    rw [show ε * (2 * B) / Δ = ε * B / Δ + ε * B / Δ by ring, Real.exp_add, hM_exp, sq]
  have hf1_le_f2 : ∀ u : ℝ, 0 < u → 1 - a * (u - 1) ≤ a * (M ^ 2 / u - 1) := fun u hu ↦ by
    have hdiff : a * (M ^ 2 / u - 1) - (1 - a * (u - 1)) = a / u * (u - M) ^ 2 := by
      have hsub : a * (M ^ 2 / u - 1) - (1 - a * (u - 1)) - a / u * (u - M) ^ 2 =
          (2 * a * M - 2 * a - 1) := by
        field_simp [hu.ne']; ring
      linarith [hsub, hM_eq]
    have hnn : 0 ≤ a / u * (u - M) ^ 2 := by positivity
    linarith
  have hstep_f2 : ∀ u : ℝ, 0 < u →
      a * (M ^ 2 / u - 1) = E * (a * (M ^ 2 / (E * u) - 1)) + δ := fun u hu ↦ by
    have hE0 : E ≠ 0 := (Real.exp_pos ε).ne'
    have hcalc : E * (a * (M ^ 2 / (E * u) - 1)) + δ = a * (M ^ 2 / u - 1) := by
      rw [← haE]; field_simp [hE0, hu.ne']; ring
    exact hcalc.symm
  have hp_le_f2 : ∀ x : ℝ, 0 ≤ x → x ≤ 2 * B →
      ptrPassProb Δ ε δ x ≤ a * (M ^ 2 / Real.exp (ε * x / Δ) - 1) := fun x hx hx2B ↦ by
    have hu_pos : 0 < Real.exp (ε * x / Δ) := Real.exp_pos _
    by_cases hxB : x ≤ B
    · rw [ptrPassProb_of_pos_le_B hΔ hε hδ hx hxB]
      exact hf1_le_f2 _ hu_pos
    · rw [ptrPassProb_of_B_le_two_B hΔ hε hδ (le_of_not_ge hxB) hx2B]
      have hexp_sub : Real.exp (ε * (2 * B - x) / Δ) = M ^ 2 / Real.exp (ε * x / Δ) := by
        rw [show ε * (2 * B - x) / Δ = ε * (2 * B) / Δ - ε * x / Δ by ring,
          Real.exp_sub, hM2_exp]
      rw [hexp_sub]
  suffices hnonneg : ∀ y : ℝ, 0 ≤ y →
      ptrPassProb Δ ε δ y ≤ E * ptrPassProb Δ ε δ (y + Δ) + δ by
    by_cases hz0 : 0 ≤ z
    · exact hnonneg z hz0
    · have hpz : ptrPassProb Δ ε δ z = 1 := ptrPassProb_of_le_zero (le_of_not_ge hz0)
      have hmono := ptrPassProb_antitone (Δ := Δ) (ε := ε) (δ := δ) (by linarith : z + Δ ≤ 0 + Δ)
      calc ptrPassProb Δ ε δ z = ptrPassProb Δ ε δ 0 := by rw [hpz, ptrPassProb_zero]
        _ ≤ E * ptrPassProb Δ ε δ (0 + Δ) + δ := hnonneg 0 le_rfl
        _ ≤ E * ptrPassProb Δ ε δ (z + Δ) + δ := by nlinarith [Real.exp_pos ε]
  intro y hy
  by_cases hy2B : 2 * B < y
  · rw [ptrPassProb_of_ge_two_mul_halfWidth hΔ hε hδ hy2B.le]
    have hnn := (ptrPassProb_mem_Icc Δ ε δ (y + Δ)).1
    have hE_nn : 0 ≤ E := (Real.exp_pos ε).le
    nlinarith
  · push Not at hy2B
    set u := Real.exp (ε * y / Δ)
    have hu_pos : 0 < u := Real.exp_pos _
    have hEu : Real.exp (ε * (y + Δ) / Δ) = E * u := by
      rw [show ε * (y + Δ) / Δ = ε + ε * y / Δ by field_simp [hΔ.ne']; ring, Real.exp_add]
    by_cases hyΔ_B : y + Δ ≤ B
    · have hpy : ptrPassProb Δ ε δ y = 1 - a * (u - 1) :=
        ptrPassProb_of_pos_le_B hΔ hε hδ hy (by linarith)
      have hpyΔ : ptrPassProb Δ ε δ (y + Δ) = 1 - a * (E * u - 1) := by
        rw [ptrPassProb_of_pos_le_B hΔ hε hδ (by linarith) hyΔ_B, hEu]
      rw [hpy, hpyΔ]
      have hEu_le_M : E * u ≤ M := by
        rw [← hEu, ← hM_exp]
        exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hyΔ_B hε.le) hΔ.le)
      have hdiff : E * (1 - a * (E * u - 1)) + δ - (1 - a * (u - 1)) =
          a * (E - 1) * (2 * M - (E + 1) * u) := by
        have hsub : (E * (1 - a * (E * u - 1)) + δ - (1 - a * (u - 1))) -
            a * (E - 1) * (2 * M - (E + 1) * u) = -(E - 1) * (2 * a * M - 2 * a - 1) := by
          rw [← haE]; ring
        have hzero : 2 * a * M - 2 * a - 1 = 0 := by linarith [hM_eq]
        rw [hzero, mul_zero] at hsub
        linarith
      have h2M : (E + 1) * u ≤ 2 * M := by nlinarith
      have hnn : 0 ≤ a * (E - 1) * (2 * M - (E + 1) * u) := by nlinarith
      linarith
    · by_cases hyΔ_2B : y + Δ ≤ 2 * B
      · have hpyΔ : ptrPassProb Δ ε δ (y + Δ) = a * (M ^ 2 / (E * u) - 1) := by
          rw [ptrPassProb_of_B_le_two_B hΔ hε hδ (le_of_not_ge hyΔ_B) hyΔ_2B]
          have hexp_sub : Real.exp (ε * (2 * B - (y + Δ)) / Δ) = M ^ 2 / (E * u) := by
            rw [show ε * (2 * B - (y + Δ)) / Δ = ε * (2 * B) / Δ - ε * (y + Δ) / Δ by ring,
              Real.exp_sub, hM2_exp, hEu]
          rw [hexp_sub]
        rw [hpyΔ, ← hstep_f2 u hu_pos]
        exact hp_le_f2 y hy hy2B
      · rw [ptrPassProb_of_ge_two_mul_halfWidth hΔ hε hδ (le_of_not_ge hyΔ_2B), mul_zero, zero_add]
        have hM2_lt : M ^ 2 < E * u := by
          rw [← hM2_exp, ← hEu]
          exact Real.exp_lt_exp.mpr (div_lt_div_of_pos_right
            (mul_lt_mul_of_pos_left (lt_of_not_ge hyΔ_2B) hε) hΔ)
        have hf2_le : a * (M ^ 2 / u - 1) ≤ δ := by
          rw [← haE]
          refine mul_le_mul_of_nonneg_left ?_ ha_pos.le
          have : M ^ 2 / u ≤ E := (div_le_iff₀ hu_pos).mpr hM2_lt.le
          linarith
        exact (hp_le_f2 y hy hy2B).trans hf2_le

/-- Both `Pass` and `Fail` probabilities of `bhsPTR Δ ε δ` satisfy the $(\varepsilon, \delta)$-DP
step inequality whenever $|z - z'| \le \Delta$. -/
theorem ptrPassProb_dp_step {Δ ε δ z z' : ℝ}
    (hΔ : 0 < Δ) (hε : 0 < ε) (hδ : 0 < δ) (hdiff : |z - z'| ≤ Δ) :
    ptrPassProb Δ ε δ z ≤ Real.exp ε * ptrPassProb Δ ε δ z' + δ ∧
      (1 - ptrPassProb Δ ε δ z) ≤ Real.exp ε * (1 - ptrPassProb Δ ε δ z') + δ := by
  have h1 : z' ≤ z + Δ := by linarith [(abs_le.mp hdiff).1]
  have h2 : z ≤ z' + Δ := by linarith [(abs_le.mp hdiff).2]
  constructor
  · have hmono : ptrPassProb Δ ε δ (z + Δ) ≤ ptrPassProb Δ ε δ z' :=
      ptrPassProb_antitone h1
    have hstep := ptrPassProb_le_exp_mul_add hΔ hε hδ z
    have hmul := mul_le_mul_of_nonneg_left hmono (Real.exp_pos ε).le
    linarith
  · rw [ptrPassProb_symm hΔ hε hδ z, ptrPassProb_symm hΔ hε hδ z']
    have hsym_le : 2 * ptrHalfWidth Δ ε δ - z' ≤ (2 * ptrHalfWidth Δ ε δ - z) + Δ := by linarith
    have hmono : ptrPassProb Δ ε δ ((2 * ptrHalfWidth Δ ε δ - z) + Δ) ≤
        ptrPassProb Δ ε δ (2 * ptrHalfWidth Δ ε δ - z') :=
      ptrPassProb_antitone hsym_le
    have hstep := ptrPassProb_le_exp_mul_add hΔ hε hδ (2 * ptrHalfWidth Δ ε δ - z)
    have hmul := mul_le_mul_of_nonneg_left hmono (Real.exp_pos ε).le
    linarith

/-- $(\varepsilon, \delta)$-indistinguishability of `bhsPTR Δ ε δ` on scores within $\Delta$. -/
theorem isApproxIndistinguishable_bhsPTR {Δ ε δ z z' : ℝ}
    (hΔ : 0 < Δ) (hε : 0 < ε) (hδ : 0 < δ) (hdiff : |z - z'| ≤ Δ) :
    IsApproxIndistinguishable ε δ (bhsPTR Δ ε δ z) (bhsPTR Δ ε δ z') := by
  have : IsProbabilityMeasure (bhsPTR Δ ε δ z) := isProbabilityMeasure_bhsPTR Δ ε δ z
  have : IsProbabilityMeasure (bhsPTR Δ ε δ z') := isProbabilityMeasure_bhsPTR Δ ε δ z'
  rw [isApproxIndistinguishable_iff_forall]
  have hstep : ∀ a b : ℝ, |a - b| ≤ Δ → ∀ S : Set PTRStatus,
      (bhsPTR Δ ε δ a).real S ≤ Real.exp ε * (bhsPTR Δ ε δ b).real S + δ := by
    intro a b hab S
    classical
    have hreal : ∀ x : ℝ, (bhsPTR Δ ε δ x).real S =
        (if PTRStatus.pass ∈ S then ptrPassProb Δ ε δ x else 0) +
          (if PTRStatus.fail ∈ S then 1 - ptrPassProb Δ ε δ x else 0) := fun x ↦ by
      have hmx := ptrPassProb_mem_Icc Δ ε δ x
      have hS : MeasurableSet S := MeasurableSet.of_discrete
      rw [Measure.real, bhsPTR_def, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul,
        FunLike.coe_smul, Pi.smul_apply, Pi.smul_apply, Measure.dirac_apply' _ hS,
        Measure.dirac_apply' _ hS, smul_eq_mul, smul_eq_mul,
        ENNReal.toReal_add
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
            (by by_cases h : PTRStatus.pass ∈ S <;> simp [h]))
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
            (by by_cases h : PTRStatus.fail ∈ S <;> simp [h]))]
      simp only [Set.indicator_apply, Pi.one_apply]
      congr 1 <;> split_ifs <;> simp [ENNReal.toReal_ofReal hmx.1,
        ENNReal.toReal_ofReal (sub_nonneg.mpr hmx.2)]
    rw [hreal a, hreal b]
    have hdp := ptrPassProb_dp_step hΔ hε hδ hab
    by_cases hp : PTRStatus.pass ∈ S <;> by_cases hf : PTRStatus.fail ∈ S
    · simp only [hp, hf, ↓reduceIte, add_sub_cancel]
      have hE : 1 ≤ Real.exp ε := Real.one_le_exp hε.le
      linarith
    · simp only [hp, hf, ↓reduceIte, add_zero]; exact hdp.1
    · simp only [hp, hf, ↓reduceIte, zero_add]; exact hdp.2
    · simp only [hp, hf, ↓reduceIte, add_zero, mul_zero, zero_add]; exact hδ.le
  intro S _
  exact ⟨hstep z z' hdiff S, hstep z' z (by rwa [abs_sub_comm]) S⟩

/-- Composition of `bhsPTR Δ ε δ` with any $\Delta$-sensitive query $g$ is
$(\varepsilon, \delta)$-DP. -/
theorem isDifferentiallyPrivate_bhsPTR {n : ℕ} {α : Type*}
    {Δ ε δ : ℝ} (hΔ : 0 < Δ) (hε : 0 < ε) (hδ : 0 < δ)
    {g : (Fin n → α) → ℝ} (hg : ∀ D D', AdjacentDatasets D D' → |g D - g D'| ≤ Δ) :
    IsDifferentiallyPrivate (fun D ↦ bhsPTR Δ ε δ (g D)) ε δ := by
  rw [isDifferentiallyPrivate_iff]
  exact fun D D' hAdj ↦ isApproxIndistinguishable_bhsPTR hΔ hε hδ (hg D D' hAdj)

/-- Composition of `bhsPTRGate Δ ε δ` with any $\Delta$-sensitive query $g$ is
$(\varepsilon, \delta)$-DP. -/
theorem isDifferentiallyPrivate_bhsPTRGate {n : ℕ} {α : Type*}
    {Δ ε δ : ℝ} (hΔ : 0 < Δ) (hε : 0 < ε) (hδ : 0 < δ)
    {g : (Fin n → α) → ℝ} (hg : ∀ D D', AdjacentDatasets D D' → |g D - g D'| ≤ Δ) :
    IsDifferentiallyPrivate (fun D ↦ bhsPTRGate Δ ε δ (g D)) ε δ := by
  have : ∀ D, IsProbabilityMeasure (bhsPTR Δ ε δ (g D)) :=
    fun D ↦ isProbabilityMeasure_bhsPTR Δ ε δ (g D)
  have : ∀ D, IsProbabilityMeasure (bhsPTRGate Δ ε δ (g D)) :=
    fun D ↦ isProbabilityMeasure_bhsPTRGate Δ ε δ (g D)
  rw [isDifferentiallyPrivate_iff_hockeyStickDiv_le]
  intro D D' hAdj
  have hbase := (isApproxIndistinguishable_iff_hockeyStickDiv_le _ _ _ _).mp
    (isApproxIndistinguishable_bhsPTR hΔ hε hδ (hg D D' hAdj))
  rw [bhsPTRGate_def, bhsPTRGate_def]
  exact (hockeyStickDiv_map_le (Real.exp ε) (bhsPTR Δ ε δ (g D)) (bhsPTR Δ ε δ (g D'))
    (measurable_of_finite _)).trans hbase.1

/-- Closed-form upper bound on the PTR rejection threshold $2 B$:
for $0 < \Delta$, $0 < \varepsilon \le 1$, and $0 < \delta \le \varepsilon / 10$,
$2 B \le \frac{2 \Delta \log(1/\delta)}{\varepsilon} + 2 \Delta$. -/
theorem two_mul_ptrHalfWidth_le {Δ ε δ : ℝ}
    (hΔ : 0 < Δ) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) (hδ : δ ≤ ε / 10) :
    2 * ptrHalfWidth Δ ε δ ≤ 2 * Δ * Real.log (1 / δ) / ε + 2 * Δ := by
  rw [ptrHalfWidth_def]
  simp only [hΔ, hε0, hδ0, and_self, ↓reduceIte]
  have hexp_ge1 : 1 ≤ Real.exp ε := Real.one_le_exp hε0.le
  have harg_pos : 0 < 1 + (Real.exp ε - 1) / (2 * δ) := by positivity
  have harg_le : 1 + (Real.exp ε - 1) / (2 * δ) ≤ Real.exp ε / δ := by
    rw [le_div_iff₀ hδ0]
    have h1 : (1 + (Real.exp ε - 1) / (2 * δ)) * δ = δ + (Real.exp ε - 1) / 2 := by
      field_simp [hδ0.ne']
    rw [h1]; linarith
  have hlog : Real.log (1 + (Real.exp ε - 1) / (2 * δ)) ≤ ε + Real.log (1 / δ) := by
    calc Real.log (1 + (Real.exp ε - 1) / (2 * δ))
      _ ≤ Real.log (Real.exp ε / δ) := Real.log_le_log harg_pos harg_le
      _ = Real.log (Real.exp ε * (1 / δ)) := by rw [one_div, div_eq_mul_inv]
      _ = ε + Real.log (1 / δ) := by
        rw [Real.log_mul (Real.exp_pos ε).ne' (by positivity), Real.log_exp]
  calc 2 * (Δ / ε * Real.log (1 + (Real.exp ε - 1) / (2 * δ)))
    _ ≤ 2 * (Δ / ε * (ε + Real.log (1 / δ))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog (by positivity)) zero_le_two
    _ = 2 * Δ * Real.log (1 / δ) / ε + 2 * Δ := by field_simp [hε0.ne']; ring

/-- **Counterexample to Lemma 3.4 as stated for sensitivity 2**:
at $\varepsilon = 1, \delta = 1/100$ (which satisfies $0 < \varepsilon \le 1$ and
$0 < \delta \le \varepsilon / 10$), no probability-measure mechanism
$\mathcal{M} : \mathbb{R} \to \Delta(\{\mathtt{Pass}, \mathtt{Fail}\})$ can simultaneously
satisfy $(\varepsilon, \delta)$-DP for sensitivity-$2$ queries, $\mathcal{M}(0) = \mathtt{Pass}$,
and $\mathcal{M}(z) = \mathtt{Fail}$ for all $z \ge \frac{2\log(1/\delta)}{\varepsilon} + 4$. -/
theorem bhs_ptr_sensitivity_two_counterexample :
    let ε : ℝ := 1
    let δ : ℝ := 1 / 100
    0 < ε ∧ ε ≤ 1 ∧ 0 < δ ∧ δ ≤ ε / 10 ∧
      ¬ ∃ (M : ℝ → Measure PTRStatus),
        (∀ z, IsProbabilityMeasure (M z)) ∧
        (∀ z z', |z - z'| ≤ 2 → IsApproxIndistinguishable ε δ (M z) (M z')) ∧
        M 0 = Measure.dirac PTRStatus.pass ∧
        (∀ z, 2 * Real.log (1 / δ) / ε + 4 ≤ z → M z = Measure.dirac PTRStatus.fail) := by
  intro ε δ
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rintro ⟨M, hprob, hdp, hzero, hfail⟩
  have : ∀ z, IsProbabilityMeasure (M z) := hprob
  let p : ℕ → ℝ := fun k ↦ (M (2 * (k : ℝ))).real {PTRStatus.pass}
  have hp0 : p 0 = 1 := by
    dsimp [p]; rw [Nat.cast_zero, mul_zero, hzero, Measure.real,
      Measure.dirac_apply' _ MeasurableSet.of_discrete]; simp
  have hstep1 : ∀ k : ℕ, p k ≤ Real.exp 1 * p (k + 1) + 1 / 100 := fun k ↦ by
    have hadj : |(2 * (k : ℝ)) - (2 * ((k + 1 : ℕ) : ℝ))| ≤ 2 := by
      push_cast; rw [show 2 * (k : ℝ) - 2 * ((k : ℝ) + 1) = -2 by ring]; norm_num
    exact ((hdp _ _ hadj).approxIndistinguishableReal MeasurableSet.of_discrete).1
  have hstep2 : ∀ k : ℕ, 1 - p (k + 1) ≤ Real.exp 1 * (1 - p k) + 1 / 100 := fun k ↦ by
    have hadj : |(2 * ((k + 1 : ℕ) : ℝ)) - (2 * (k : ℝ))| ≤ 2 := by
      push_cast; rw [show 2 * ((k : ℝ) + 1) - 2 * (k : ℝ) = 2 by ring]; norm_num
    have hfail_eq : ∀ j : ℕ, (M (2 * (j : ℝ))).real {PTRStatus.fail} = 1 - p j := fun j ↦ by
      have hcompl : ({PTRStatus.fail} : Set PTRStatus) = ({PTRStatus.pass} : Set PTRStatus)ᶜ := by
        ext s; cases s <;> simp
      rw [hcompl, measureReal_compl MeasurableSet.of_discrete, probReal_univ]
    have hraw := ((hdp _ _ hadj).approxIndistinguishableReal (E := {PTRStatus.fail})
      MeasurableSet.of_discrete).1
    rwa [hfail_eq (k + 1), hfail_eq k] at hraw
  have he_lt : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
  have he_gt : (2.71 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hp_le1 : ∀ k, p k ≤ 1 := fun _ ↦
    (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  have hp_nn : ∀ k, 0 ≤ p k := fun _ ↦ measureReal_nonneg
  have hp1 : (0.99 : ℝ) ≤ p 1 := by
    have h := hstep2 0; rw [hp0] at h; norm_num at h; linarith
  have hp2 : (0.95 : ℝ) ≤ p 2 := by nlinarith [hstep2 1, hp1, he_lt, hp_le1 1]
  have hp3 : (0.80 : ℝ) ≤ p 3 := by nlinarith [hstep2 2, hp2, he_lt, hp_le1 2]
  have hp4 : (0.29 : ℝ) ≤ p 4 := by nlinarith [hstep1 3, hp3, he_lt, hp_nn 4]
  have hp5 : (0.10 : ℝ) ≤ p 5 := by nlinarith [hstep1 4, hp4, he_lt, hp_nn 5]
  have hp6 : (0.03 : ℝ) ≤ p 6 := by nlinarith [hstep1 5, hp5, he_lt, hp_nn 6]
  have hp7_pos : (0 : ℝ) < p 7 := by nlinarith [hstep1 6, hp6, he_lt, hp_nn 7]
  have hlog100 : Real.log 100 < 5 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have hpow : (2.71 : ℝ) ^ 5 < Real.exp 5 := by
      rw [show (5 : ℝ) = (5 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
      exact pow_lt_pow_left₀ he_gt (by norm_num) (by norm_num)
    have hnum : (100 : ℝ) < (2.71 : ℝ) ^ 5 := by norm_num
    linarith
  have hthresh : 2 * Real.log (1 / δ) / ε + 4 ≤ (14 : ℝ) := by
    dsimp [ε, δ]; norm_num; linarith
  have hp7_zero : p 7 = 0 := by
    change (M (2 * ((7 : ℕ) : ℝ))).real {PTRStatus.pass} = 0
    have h14 : (2 * ((7 : ℕ) : ℝ)) = 14 := by norm_num
    rw [h14, hfail 14 hthresh, Measure.real,
      Measure.dirac_apply' _ MeasurableSet.of_discrete]
    simp
  linarith

/-- **Lemma 3.4 (sensitivity-1 form)**: for $0 < \varepsilon \le 1$ and
$0 < \delta \le \varepsilon / 10$, `bhsPTR 1 ε δ` satisfies $(\varepsilon, \delta)$-DP for
sensitivity-1 queries, outputs `Pass` with probability $1$ at $z = 0$, and outputs `Fail` with
probability $1$ for all $z \ge \frac{2\log(1/\delta)}{\varepsilon} + 4$. -/
theorem bhs_ptr_sensitivity_one {ε δ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) (hδ : δ ≤ ε / 10) :
    (∀ {n : ℕ} {α : Type*} (g : (Fin n → α) → ℝ),
      (∀ D D', AdjacentDatasets D D' → |g D - g D'| ≤ 1) →
      IsDifferentiallyPrivate (fun D ↦ bhsPTR 1 ε δ (g D)) ε δ) ∧
      bhsPTR 1 ε δ 0 = Measure.dirac PTRStatus.pass ∧
      (∀ z : ℝ, 2 * Real.log (1 / δ) / ε + 4 ≤ z →
        bhsPTR 1 ε δ z = Measure.dirac PTRStatus.fail) := by
  refine ⟨fun g hg ↦ isDifferentiallyPrivate_bhsPTR zero_lt_one hε0 hδ0 hg, ?_, ?_⟩
  · rw [bhsPTR_def, ptrPassProb_zero]; simp
  · intro z hz
    have h2B := two_mul_ptrHalfWidth_le zero_lt_one hε0 hε1 hδ0 hδ
    have hp0 : ptrPassProb 1 ε δ z = 0 :=
      ptrPassProb_of_ge_two_mul_halfWidth zero_lt_one hε0 hδ0 (by linarith)
    rw [bhsPTR_def, hp0]; simp

/-- **Lemma 3.4 (repaired sensitivity-2 form)**: for $0 < \varepsilon \le 1$ and
$0 < \delta \le \varepsilon / 10$, `bhsPTR 2 ε δ` satisfies $(\varepsilon, \delta)$-DP for
sensitivity-2 queries, outputs `Pass` with probability $1$ at $z = 0$, and outputs `Fail` with
probability $1$ for all $z \ge \frac{4\log(1/\delta)}{\varepsilon} + 4$. -/
theorem bhs_ptr_sensitivity_two {ε δ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) (hδ : δ ≤ ε / 10) :
    (∀ {n : ℕ} {α : Type*} (g : (Fin n → α) → ℝ),
      (∀ D D', AdjacentDatasets D D' → |g D - g D'| ≤ 2) →
      IsDifferentiallyPrivate (fun D ↦ bhsPTR 2 ε δ (g D)) ε δ) ∧
      bhsPTR 2 ε δ 0 = Measure.dirac PTRStatus.pass ∧
      (∀ z : ℝ, 4 * Real.log (1 / δ) / ε + 4 ≤ z →
        bhsPTR 2 ε δ z = Measure.dirac PTRStatus.fail) := by
  refine ⟨fun g hg ↦ isDifferentiallyPrivate_bhsPTR two_pos hε0 hδ0 hg, ?_, ?_⟩
  · rw [bhsPTR_def, ptrPassProb_zero]; simp
  · intro z hz
    have h2B := two_mul_ptrHalfWidth_le two_pos hε0 hε1 hδ0 hδ
    have hp0 : ptrPassProb 2 ε δ z = 0 :=
      ptrPassProb_of_ge_two_mul_halfWidth two_pos hε0 hδ0 (by linarith)
    rw [bhsPTR_def, hp0]; simp

/-- At score $0$, `bhsPTRGate Δ ε δ 0 = Measure.dirac (some ())`. -/
@[simp, grind =]
theorem bhsPTRGate_zero_eq_dirac_some (Δ ε δ : ℝ) :
    bhsPTRGate Δ ε δ 0 = Measure.dirac (some ()) := by
  rw [bhsPTRGate_def, bhsPTR_def, ptrPassProb_zero]
  simp only [ENNReal.ofReal_one, one_smul, sub_self, ENNReal.ofReal_zero, zero_smul, add_zero]
  exact Measure.map_dirac' (measurable_of_finite _) PTRStatus.pass

/-- At any score $z \ge \mathrm{ptrDiscretizationK}(\varepsilon, \delta)$, the PTR gate
`bhsPTRGate 2 (ε / 3) (δ / 6)` halts deterministically (`Measure.dirac none`). -/
theorem bhsPTRGate_eq_dirac_none_of_ge_ptrDiscretizationK {ε δ z : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) (hδ : δ ≤ ε / 10)
    (hz : (ptrDiscretizationK ε δ : ℝ) ≤ z) :
    bhsPTRGate 2 (ε / 3) (δ / 6) z = Measure.dirac none := by
  have hε'0 : 0 < ε / 3 := div_pos hε0 (by norm_num)
  have hε'1 : ε / 3 ≤ 1 := by linarith
  have hδ'0 : 0 < δ / 6 := by linarith
  have hδ' : δ / 6 ≤ (ε / 3) / 10 := by linarith
  have hceil : 12 * Real.log (6 / δ) / ε ≤ (Nat.ceil (12 * Real.log (6 / δ) / ε) : ℝ) :=
    Nat.le_ceil _
  have hthresh : 4 * Real.log (1 / (δ / 6)) / (ε / 3) + 4 ≤ z := by
    have h1 : 4 * Real.log (1 / (δ / 6)) / (ε / 3) + 4 = 12 * Real.log (6 / δ) / ε + 4 := by
      rw [one_div_div]; ring
    have h2 : (ptrDiscretizationK ε δ : ℝ) =
        (Nat.ceil (12 * Real.log (6 / δ) / ε) : ℝ) + 4 := by
      rw [ptrDiscretizationK_def]; push_cast; rfl
    linarith
  have hfail : bhsPTR 2 (ε / 3) (δ / 6) z = Measure.dirac PTRStatus.fail := by
    have h2B := two_mul_ptrHalfWidth_le two_pos hε'0 hε'1 hδ'0 hδ'
    have hp0 : ptrPassProb 2 (ε / 3) (δ / 6) z = 0 :=
      ptrPassProb_of_ge_two_mul_halfWidth two_pos hε'0 hδ'0 (by linarith)
    rw [bhsPTR_def, hp0]; simp
  rw [bhsPTRGate_def, hfail]
  exact Measure.map_dirac' (measurable_of_finite _) PTRStatus.fail

end PTRMechanism

end Papers.arxiv_2503_01766
end
