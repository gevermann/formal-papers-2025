module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Qing Zhu, Xian Yu, and Yu-Li Huang, "Distributionally Robust Optimization for Chemotherapy
Scheduling under Asymmetric and Multi-Modal Uncertainty", arXiv:2510.10953 (2025),
https://arxiv.org/abs/2510.10953. Original paper copyright (c) 2025 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2510.10953/README.md. -/

public import Papers.arxiv_2510_10953.ClosedFormPieces

/-!
# Closed-Form Inner Cost Cases 1a–2b on `[0, b_4]` (`arXiv:2510.10953`)

Discrete 3-point and 2-point primal ambiguity-set certificates, split dual certificates, and
closed-form optimality of `innerModeCost` on the first four pieces (`innerPiece1`–`innerPiece4`,
covering $t \in [0, b_4]$) for Zhu, Yu, and Huang (`arXiv:2510.10953`).

## Main declarations

- **Primal & primal–dual helpers**: `threePointDirac`, `integrable_threePointDirac`,
  `integral_threePointDirac`, `integral_twoPointModeMeasure_newsvendorCost`,
  `threePointDirac_mem_modeAmbiguitySet_Ici`, `innerModeCost_eq_of_primal_dual`.
- **Dual certificates & piece optimality (Cases 1a–2b)**:
  `exists_splitPiDual_innerPiece1`–`4`, `innerModeCost_Ici_eq_innerPiece1`–`4`.

## Source correspondence

Corresponds to `main.tex`:
- Section 3 (`\label{thm:thm1}`, lines 524–554).
- Appendix A.3 (`\label{proof: thm1}`, Cases 1a–2b, Tables `\label{case1}`–`\label{case2}`,
  lines 2921–4029).

-/

public section

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace Papers.arxiv_2510_10953

/-! ### 1. Discrete Primal–Dual Certificates -/

section DiscreteCertificates

/-- Three-point discrete measure `p₁ δ_{ξ₁} + p₂ δ_{ξ₂} + p₃ δ_{ξ₃}`. -/
noncomputable def threePointDirac (p₁ p₂ p₃ ξ₁ ξ₂ ξ₃ : ℝ) : Measure ℝ :=
  ENNReal.ofReal p₁ • Measure.dirac ξ₁ +
    ENNReal.ofReal p₂ • Measure.dirac ξ₂ +
    ENNReal.ofReal p₃ • Measure.dirac ξ₃

/-- Definitional equation for `threePointDirac`. -/
lemma threePointDirac_def (p₁ p₂ p₃ ξ₁ ξ₂ ξ₃ : ℝ) :
    threePointDirac p₁ p₂ p₃ ξ₁ ξ₂ ξ₃ =
      ENNReal.ofReal p₁ • Measure.dirac ξ₁ +
        ENNReal.ofReal p₂ • Measure.dirac ξ₂ +
        ENNReal.ofReal p₃ • Measure.dirac ξ₃ := by
  unfold threePointDirac; rfl

/-- Evaluation lemma for `threePointDirac`. -/
@[simp, grind =] lemma threePointDirac_apply (p₁ p₂ p₃ ξ₁ ξ₂ ξ₃ : ℝ) :
    threePointDirac p₁ p₂ p₃ ξ₁ ξ₂ ξ₃ =
      ENNReal.ofReal p₁ • Measure.dirac ξ₁ +
        ENNReal.ofReal p₂ • Measure.dirac ξ₂ +
        ENNReal.ofReal p₃ • Measure.dirac ξ₃ :=
  threePointDirac_def p₁ p₂ p₃ ξ₁ ξ₂ ξ₃

/-- Integrability of any function against `threePointDirac`. -/
theorem integrable_threePointDirac {p₁ p₂ p₃ ξ₁ ξ₂ ξ₃ : ℝ} (f : ℝ → ℝ) :
    Integrable f (threePointDirac p₁ p₂ p₃ ξ₁ ξ₂ ξ₃) := by
  rw [threePointDirac_def]
  exact (((integrable_dirac (a := ξ₁) (f := f) (by simp)).smul_measure
    ENNReal.ofReal_ne_top).add_measure
    ((integrable_dirac (a := ξ₂) (f := f) (by simp)).smul_measure
      ENNReal.ofReal_ne_top)).add_measure
    ((integrable_dirac (a := ξ₃) (f := f) (by simp)).smul_measure ENNReal.ofReal_ne_top)

/-- Bochner integral against `threePointDirac` with nonnegative weights. -/
theorem integral_threePointDirac {p₁ p₂ p₃ ξ₁ ξ₂ ξ₃ : ℝ}
    (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂) (hp₃ : 0 ≤ p₃) (f : ℝ → ℝ) :
    ∫ ξ, f ξ ∂(threePointDirac p₁ p₂ p₃ ξ₁ ξ₂ ξ₃) = p₁ * f ξ₁ + p₂ * f ξ₂ + p₃ * f ξ₃ := by
  have hi1 := (integrable_dirac (a := ξ₁) (f := f) (by simp)).smul_measure
    (c := ENNReal.ofReal p₁) ENNReal.ofReal_ne_top
  have hi2 := (integrable_dirac (a := ξ₂) (f := f) (by simp)).smul_measure
    (c := ENNReal.ofReal p₂) ENNReal.ofReal_ne_top
  have hi3 := (integrable_dirac (a := ξ₃) (f := f) (by simp)).smul_measure
    (c := ENNReal.ofReal p₃) ENNReal.ofReal_ne_top
  rw [threePointDirac_def, integral_add_measure (hi1.add_measure hi2) hi3,
    integral_add_measure hi1 hi2, integral_smul_measure, integral_smul_measure,
    integral_smul_measure, integral_dirac, integral_dirac, integral_dirac,
    ENNReal.toReal_ofReal hp₁, ENNReal.toReal_ofReal hp₂, ENNReal.toReal_ofReal hp₃,
    smul_eq_mul, smul_eq_mul, smul_eq_mul]

/-- Expectation of `newsvendorCost b q t` under the extremal two-point measure. -/
theorem integral_twoPointModeMeasure_newsvendorCost {m σ s b q t : ℝ}
    (hs1 : -1 < s) (hs2 : s < 1) :
    ∫ ξ, newsvendorCost b q t ξ ∂(twoPointModeMeasure m σ s) =
      ((1 + s) / 2) * newsvendorCost b q t (m - σ * Real.sqrt (1 - s) / Real.sqrt (1 + s)) +
        ((1 - s) / 2) * newsvendorCost b q t (m + σ * Real.sqrt (1 + s) / Real.sqrt (1 - s)) := by
  rw [twoPointModeMeasure_def, integral_add_measure
      ((integrable_dirac (f := newsvendorCost b q t) (by simp)).smul_measure
        ENNReal.ofReal_ne_top)
      ((integrable_dirac (f := newsvendorCost b q t) (by simp)).smul_measure
        ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
    ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal (by linarith),
    smul_eq_mul, smul_eq_mul]

/-- Membership of `threePointDirac` in `modeAmbiguitySet (Set.Ici 0) m σ s` from algebraic
moment equalities. -/
theorem threePointDirac_mem_modeAmbiguitySet_Ici {m σ s p₁ p₂ p₃ ξ₁ ξ₂ ξ₃ : ℝ}
    (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂) (hp₃ : 0 ≤ p₃) (hsum : p₁ + p₂ + p₃ = 1)
    (hξ₁ : 0 ≤ ξ₁) (hξ₂ : 0 ≤ ξ₂) (hξ₃ : 0 ≤ ξ₃)
    (hm : p₁ * ξ₁ + p₂ * ξ₂ + p₃ * ξ₃ = m)
    (hvar : p₁ * (ξ₁ - m) ^ 2 + p₂ * (ξ₂ - m) ^ 2 + p₃ * (ξ₃ - m) ^ 2 = σ ^ 2)
    (hsemi : (p₁ * (max (ξ₁ - m) 0) ^ 2 + p₂ * (max (ξ₂ - m) 0) ^ 2 +
      p₃ * (max (ξ₃ - m) 0) ^ 2) -
      (p₁ * (max (m - ξ₁) 0) ^ 2 + p₂ * (max (m - ξ₂) 0) ^ 2 +
      p₃ * (max (m - ξ₃) 0) ^ 2) = s * σ ^ 2) :
    threePointDirac p₁ p₂ p₃ ξ₁ ξ₂ ξ₃ ∈ modeAmbiguitySet (Set.Ici 0) m σ s := by
  rw [mem_modeAmbiguitySet_iff]
  refine ⟨⟨?_⟩, ?_, integrable_threePointDirac id,
    integrable_threePointDirac (fun ξ ↦ (ξ - m) ^ 2), ?_, ?_, ?_⟩
  · simp only [threePointDirac_def, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
      Pi.smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
      smul_eq_mul, mul_one, ← ENNReal.ofReal_add hp₁ hp₂,
      ← ENNReal.ofReal_add (add_nonneg hp₁ hp₂) hp₃]
    rw [hsum, ENNReal.ofReal_one]
  · simp only [threePointDirac_def, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
      Pi.smul_apply, Measure.dirac_apply' _ measurableSet_Ici.compl,
      Set.indicator_of_notMem (Set.notMem_compl_iff.mpr (show ξ₁ ∈ Set.Ici 0 from hξ₁)),
      Set.indicator_of_notMem (Set.notMem_compl_iff.mpr (show ξ₂ ∈ Set.Ici 0 from hξ₂)),
      Set.indicator_of_notMem (Set.notMem_compl_iff.mpr (show ξ₃ ∈ Set.Ici 0 from hξ₃)),
      smul_zero, add_zero]
  · rw [integral_threePointDirac hp₁ hp₂ hp₃ (fun ξ ↦ ξ)]; exact hm
  · rw [integral_threePointDirac hp₁ hp₂ hp₃ (fun ξ ↦ (ξ - m) ^ 2)]; exact hvar
  · rw [integral_threePointDirac hp₁ hp₂ hp₃ (fun ξ ↦ (max (ξ - m) 0) ^ 2),
      integral_threePointDirac hp₁ hp₂ hp₃ (fun ξ ↦ (max (m - ξ) 0) ^ 2)]
    exact hsemi

/-- Primal–dual optimality certificate for `innerModeCost (Set.Ici 0)`. -/
theorem innerModeCost_eq_of_primal_dual {m σ s b q t val β α y₁ y₂ : ℝ}
    (hb : 0 ≤ b) (hq : 0 ≤ q) {μ : Measure ℝ} (hμ : μ ∈ modeAmbiguitySet (Set.Ici 0) m σ s)
    (hint : ∫ ξ, newsvendorCost b q t ξ ∂μ = val)
    (hdual : IsSplitPiDualFeasible (Set.Ici 0) m b q t β α y₁ y₂)
    (hobj : splitPiDualObj σ s β y₁ y₂ = val) :
    innerModeCost (Set.Ici 0) m σ s b q t = val := by
  refine le_antisymm ?_ ?_
  · exact (innerModeCost_le_splitPiDualObj ⟨μ, hμ⟩ hdual).trans_eq hobj
  · rw [← hint, innerModeCost_def]
    exact le_csSup (bddAbove_innerModeCost m σ s hb hq t) (Set.mem_image_of_mem _ hμ)

end DiscreteCertificates

/-! ### 2. Cases 1a–2b Primal and Split Dual Optimality -/

section Cases1To4

private lemma lowerThreePoint_primal_aux {m σ s b q t a w1 w2 : ℝ}
    (hm : 0 < m) (ha : 0 < a) (ha_le : a ≤ m) (hw1 : 0 < w1) (hw2 : 0 < w2)
    (hw_sum : w1 + w2 = σ ^ 2) (hw_diff : w1 - w2 = s * σ ^ 2)
    (hmom : w2 * (w1 + w2) ≤ a ^ 2 * w1) (ht_lo : m - a ≤ t) (ht_hi : t ≤ m) :
    ∃ μ ∈ modeAmbiguitySet (Set.Ici 0) m σ s,
      ∫ ξ, newsvendorCost b q t ξ ∂μ =
        q * (m - t) + (b + q) * (t - (m - a)) * w2 / a ^ 2 := by
  have hp₁ : 0 ≤ w2 / a ^ 2 := by positivity
  have hp₃ : 0 ≤ w2 ^ 2 / (a ^ 2 * w1) := by positivity
  have hp₂ : 0 ≤ 1 - w2 / a ^ 2 - w2 ^ 2 / (a ^ 2 * w1) := by
    rw [show 1 - w2 / a ^ 2 - w2 ^ 2 / (a ^ 2 * w1) =
      (a ^ 2 * w1 - w2 * (w1 + w2)) / (a ^ 2 * w1) by field_simp [ha.ne', hw1.ne']; ring]
    exact div_nonneg (sub_nonneg.mpr hmom) (by positivity)
  refine ⟨threePointDirac (w2 / a ^ 2) (1 - w2 / a ^ 2 - w2 ^ 2 / (a ^ 2 * w1))
      (w2 ^ 2 / (a ^ 2 * w1)) (m - a) m (m + a * w1 / w2),
    threePointDirac_mem_modeAmbiguitySet_Ici hp₁ hp₂ hp₃ (by ring) (sub_nonneg.mpr ha_le)
      hm.le (by positivity) ?_ ?_ ?_, ?_⟩
  · field_simp [ha.ne', hw1.ne', hw2.ne']; ring
  · have hvar : w2 / a ^ 2 * (m - a - m) ^ 2 +
        (1 - w2 / a ^ 2 - w2 ^ 2 / (a ^ 2 * w1)) * (m - m) ^ 2 +
        w2 ^ 2 / (a ^ 2 * w1) * (m + a * w1 / w2 - m) ^ 2 = w1 + w2 := by
      field_simp [ha.ne', hw1.ne', hw2.ne']; ring
    exact hvar.trans hw_sum
  · have hpos3 : 0 ≤ a * w1 / w2 := by positivity
    rw [max_eq_right (sub_nonpos.mpr le_rfl), max_eq_right (by linarith),
      max_eq_left (by linarith), max_eq_left (by linarith), max_eq_right (by linarith)]
    have hsemi : w2 / a ^ 2 * 0 ^ 2 + (1 - w2 / a ^ 2 - w2 ^ 2 / (a ^ 2 * w1)) * 0 ^ 2 +
        w2 ^ 2 / (a ^ 2 * w1) * (m + a * w1 / w2 - m) ^ 2 -
        (w2 / a ^ 2 * (m - (m - a)) ^ 2 + (1 - w2 / a ^ 2 - w2 ^ 2 / (a ^ 2 * w1)) * 0 ^ 2 +
          w2 ^ 2 / (a ^ 2 * w1) * 0 ^ 2) = w1 - w2 := by
      field_simp [ha.ne', hw1.ne', hw2.ne']; ring
    exact hsemi.trans hw_diff
  · have hξ₃_ge : t ≤ m + a * w1 / w2 := by linarith [show 0 ≤ a * w1 / w2 by positivity]
    rw [integral_threePointDirac hp₁ hp₂ hp₃, newsvendorCost_of_ge ht_lo,
      newsvendorCost_of_le ht_hi, newsvendorCost_of_le hξ₃_ge]
    field_simp [ha.ne', hw1.ne', hw2.ne']; ring

private lemma upperThreePoint_primal_aux {m σ s b q t u w1 w2 : ℝ}
    (hm : 0 < m) (hu : 0 < u) (hw1 : 0 < w1) (hw2 : 0 < w2)
    (hw_sum : w1 + w2 = σ ^ 2) (hw_diff : w1 - w2 = s * σ ^ 2)
    (h2u_le : 2 * u * w2 ≤ m * w1) (hmom : w1 * (w1 + w2) ≤ 4 * u ^ 2 * w2)
    (ht_lo : m ≤ t) (ht_hi : t ≤ m + 2 * u) :
    ∃ μ ∈ modeAmbiguitySet (Set.Ici 0) m σ s,
      ∫ ξ, newsvendorCost b q t ξ ∂μ =
        b * (t - m) + (b + q) * (m + 2 * u - t) * w1 / (4 * u ^ 2) := by
  have hp₁ : 0 ≤ w1 ^ 2 / (4 * u ^ 2 * w2) := by positivity
  have hp₃ : 0 ≤ w1 / (4 * u ^ 2) := by positivity
  have hp₂ : 0 ≤ 1 - w1 / (4 * u ^ 2) - w1 ^ 2 / (4 * u ^ 2 * w2) := by
    rw [show 1 - w1 / (4 * u ^ 2) - w1 ^ 2 / (4 * u ^ 2 * w2) =
      (4 * u ^ 2 * w2 - w1 * (w1 + w2)) / (4 * u ^ 2 * w2) by field_simp [hu.ne', hw2.ne']; ring]
    exact div_nonneg (sub_nonneg.mpr hmom) (by positivity)
  refine ⟨threePointDirac (w1 ^ 2 / (4 * u ^ 2 * w2))
      (1 - w1 / (4 * u ^ 2) - w1 ^ 2 / (4 * u ^ 2 * w2)) (w1 / (4 * u ^ 2))
      (m - 2 * u * w2 / w1) m (m + 2 * u),
    threePointDirac_mem_modeAmbiguitySet_Ici hp₁ hp₂ hp₃ (by ring)
      (sub_nonneg.mpr ((div_le_iff₀ hw1).mpr h2u_le)) hm.le (by positivity) ?_ ?_ ?_, ?_⟩
  · field_simp [hu.ne', hw1.ne', hw2.ne']; ring
  · have hvar : w1 ^ 2 / (4 * u ^ 2 * w2) * (m - 2 * u * w2 / w1 - m) ^ 2 +
        (1 - w1 / (4 * u ^ 2) - w1 ^ 2 / (4 * u ^ 2 * w2)) * (m - m) ^ 2 +
        w1 / (4 * u ^ 2) * (m + 2 * u - m) ^ 2 = w1 + w2 := by
      field_simp [hu.ne', hw1.ne', hw2.ne']; ring
    exact hvar.trans hw_sum
  · have hpos1 : 0 ≤ 2 * u * w2 / w1 := by positivity
    rw [max_eq_right (sub_nonpos.mpr le_rfl), max_eq_right (by linarith),
      max_eq_left (by linarith), max_eq_left (by linarith), max_eq_right (by linarith)]
    have hsemi : w1 ^ 2 / (4 * u ^ 2 * w2) * 0 ^ 2 +
        (1 - w1 / (4 * u ^ 2) - w1 ^ 2 / (4 * u ^ 2 * w2)) * 0 ^ 2 +
        w1 / (4 * u ^ 2) * (m + 2 * u - m) ^ 2 -
        (w1 ^ 2 / (4 * u ^ 2 * w2) * (m - (m - 2 * u * w2 / w1)) ^ 2 +
          (1 - w1 / (4 * u ^ 2) - w1 ^ 2 / (4 * u ^ 2 * w2)) * 0 ^ 2 +
          w1 / (4 * u ^ 2) * 0 ^ 2) = w1 - w2 := by
      field_simp [hu.ne', hw1.ne', hw2.ne']; ring
    exact hsemi.trans hw_diff
  · have hξ₁_le : m - 2 * u * w2 / w1 ≤ t := by linarith [show 0 ≤ 2 * u * w2 / w1 by positivity]
    rw [integral_threePointDirac hp₁ hp₂ hp₃, newsvendorCost_of_ge hξ₁_le,
      newsvendorCost_of_ge ht_lo, newsvendorCost_of_le ht_hi]
    field_simp [hu.ne', hw1.ne', hw2.ne']; ring

/-- Split dual certificate achieving `innerPiece1 m σ s b q t` in Case 1a ($0 \le t \le b_1$). -/
theorem exists_splitPiDual_innerPiece1 {m σ s b q t : ℝ} (h : IsAsymmetricMomentFeasible m σ s)
    (hb : 0 ≤ b) (hq : 0 ≤ q) (ht0 : 0 ≤ t) (ht1 : t ≤ innerBreakpoint1 m) :
    ∃ β_d α y₁ y₂ : ℝ, IsSplitPiDualFeasible (Set.Ici 0) m b q t β_d α y₁ y₂ ∧
      splitPiDualObj σ s β_d y₁ y₂ = innerPiece1 m σ s b q t := by
  have hm := h.1
  have ht_le_m : t ≤ m := ht1.trans (by rw [innerBreakpoint1_def]; linarith)
  refine ⟨q * (m - t), q, 0, (b + q) * t / m ^ 2, ?_, ?_⟩
  · rw [isSplitPiDualFeasible_iff]
    refine ⟨fun ξ _ hmξ ↦ ?_, fun ξ hξ0 _ ↦ ?_⟩
    · rw [newsvendorCost_of_le (ht_le_m.trans hmξ)]
      have hlin : q * (ξ - t) = q * (m - t) + q * (ξ - m) := by ring
      linarith
    · rcases le_total t ξ with htξ | hξt
      · rw [newsvendorCost_of_le htξ]
        have hlin : q * (ξ - t) = q * (m - t) + q * (ξ - m) := by ring
        have hnn : 0 ≤ (b + q) * t / m ^ 2 * (ξ - m) ^ 2 := by positivity
        linarith
      · rw [newsvendorCost_of_ge hξt]
        have hdiff : q * (m - t) + q * (ξ - m) + (b + q) * t / m ^ 2 * (ξ - m) ^ 2 - b * (t - ξ) =
            (b + q) / m ^ 2 * (ξ * (m * (m - 2 * t) + t * ξ)) := by field_simp [hm.ne']; ring
        have hm2t : 0 ≤ m - 2 * t := by rw [innerBreakpoint1_def] at ht1; linarith
        have hξ_nn : 0 ≤ ξ := hξ0
        have hpos_prod : 0 ≤ (b + q) / m ^ 2 * (ξ * (m * (m - 2 * t) + t * ξ)) := by positivity
        linarith
  · rw [splitPiDualObj_def, innerPiece1_def, w2Val_def]; ring

/-- Closed-form evaluation $\Pi_l(t) = f_{l1}(t)$ in Case 1a ($0 \le t \le b_1$). -/
theorem innerModeCost_Ici_eq_innerPiece1 {m σ s b q t : ℝ}
    (h : IsAsymmetricMomentFeasible m σ s) (hb : 0 ≤ b) (hq : 0 ≤ q)
    (ht0 : 0 ≤ t) (ht1 : t ≤ innerBreakpoint1 m) :
    innerModeCost (Set.Ici 0) m σ s b q t = innerPiece1 m σ s b q t := by
  have hm := h.1
  have ht_le_m : t ≤ m := ht1.trans (by rw [innerBreakpoint1_def]; linarith)
  obtain ⟨μ, hμ, hint⟩ := lowerThreePoint_primal_aux (b := b) (q := q) (t := t)
    hm hm le_rfl (w1Val_pos h) (w2Val_pos h) (w1_add_w2 σ s) (w1_sub_w2 σ s)
    (w2_mul_sum_le_m_sq_w1 h) (by linarith) ht_le_m
  have hint' : ∫ ξ, newsvendorCost b q t ξ ∂μ = innerPiece1 m σ s b q t := by
    rw [hint, innerPiece1_def, w2Val_def]; field_simp [hm.ne']; ring
  obtain ⟨β_d, α, y₁, y₂, hdual, hobj⟩ := exists_splitPiDual_innerPiece1 h hb hq ht0 ht1
  exact innerModeCost_eq_of_primal_dual hb hq hμ hint' hdual hobj

private lemma case2_dual_aux {m σ s b q t r : ℝ}
    (hb : 0 ≤ b) (hq : 0 ≤ q) (hr : 0 < r) (hr_eq : r = m - t) :
    ∃ β_d α y₁ y₂ : ℝ, IsSplitPiDualFeasible (Set.Ici 0) m b q t β_d α y₁ y₂ ∧
      splitPiDualObj σ s β_d y₁ y₂ = innerPiece2 m σ s b q t := by
  refine ⟨q * r, q, 0, (b + q) / (4 * r), ?_, ?_⟩
  · rw [isSplitPiDualFeasible_iff]
    refine ⟨fun ξ _ hmξ ↦ ?_, fun ξ _ _ ↦ ?_⟩
    · have hm_le : m ≤ ξ := hmξ
      rw [newsvendorCost_of_le (by linarith)]
      have hlin : q * (ξ - t) = q * r + q * (ξ - m) := by rw [hr_eq]; ring
      linarith
    · rcases le_total t ξ with htξ | hξt
      · rw [newsvendorCost_of_le htξ]
        have hlin : q * (ξ - t) = q * r + q * (ξ - m) := by rw [hr_eq]; ring
        have hnn : 0 ≤ (b + q) / (4 * r) * (ξ - m) ^ 2 := by positivity
        linarith
      · rw [newsvendorCost_of_ge hξt]
        have hdiff : q * r + q * (ξ - m) + (b + q) / (4 * r) * (ξ - m) ^ 2 - b * (t - ξ) =
            (b + q) / (4 * r) * (m + ξ - 2 * t) ^ 2 := by subst hr_eq; field_simp [hr.ne']; ring
        have hnn : 0 ≤ (b + q) / (4 * r) * (m + ξ - 2 * t) ^ 2 :=
          mul_nonneg (div_nonneg (by positivity) (by positivity)) (sq_nonneg _)
        linarith
  · have hmt : m - t ≠ 0 := hr_eq ▸ hr.ne'
    rw [splitPiDualObj_def, innerPiece2_def, w2Val_def, hr_eq]
    field_simp [hmt]; ring

/-- Split dual certificate achieving `innerPiece2 m σ s b q t` in Case 1b ($t \le b_2$). -/
theorem exists_splitPiDual_innerPiece2 {m σ s b q t : ℝ} (h : IsAsymmetricMomentFeasible m σ s)
    (hb : 0 ≤ b) (hq : 0 ≤ q) (ht2 : t ≤ innerBreakpoint2 m σ s) :
    ∃ β_d α y₁ y₂ : ℝ, IsSplitPiDualFeasible (Set.Ici 0) m b q t β_d α y₁ y₂ ∧
      splitPiDualObj σ s β_d y₁ y₂ = innerPiece2 m σ s b q t := by
  have htm : t < m := lt_of_le_of_lt ht2 (innerBreakpoint2_lt_mean h)
  exact case2_dual_aux hb hq (sub_pos.mpr htm) rfl

/-- Closed-form evaluation $\Pi_l(t) = f_{l2}(t)$ in Case 1b ($b_1 \le t \le b_2$). -/
theorem innerModeCost_Ici_eq_innerPiece2 {m σ s b q t : ℝ}
    (h : IsAsymmetricMomentFeasible m σ s) (hb : 0 ≤ b) (hq : 0 ≤ q)
    (ht1 : innerBreakpoint1 m ≤ t) (ht2 : t ≤ innerBreakpoint2 m σ s) :
    innerModeCost (Set.Ici 0) m σ s b q t = innerPiece2 m σ s b q t := by
  have hw1 := w1Val_pos h
  have hw2 := w2Val_pos h
  have hs1 := neg_one_lt_of_isAsymmetricMomentFeasible h
  have htm : t < m := lt_of_le_of_lt ht2 (innerBreakpoint2_lt_mean h)
  have ha : 0 < 2 * (m - t) := by linarith
  have ha_le : 2 * (m - t) ≤ m := by rw [innerBreakpoint1_def] at ht1; linarith
  have hmom : w2Val σ s * (w1Val σ s + w2Val σ s) ≤ (2 * (m - t)) ^ 2 * w1Val σ s := by
    have h2 : Real.sqrt (w2Val σ s * (w1Val σ s + w2Val σ s) / w1Val σ s) ≤ 2 * (m - t) := by
      have hrew := innerBreakpoint2_eq_w m h.2.1 hs1 h.2.2.2
      rw [hrew] at ht2; linarith
    have hnn := Real.sqrt_nonneg (w2Val σ s * (w1Val σ s + w2Val σ s) / w1Val σ s)
    have hsq := sq_le_sq' (by linarith) h2
    rw [Real.sq_sqrt (by positivity)] at hsq
    exact (div_le_iff₀ hw1).mp hsq
  obtain ⟨μ, hμ, hint⟩ := lowerThreePoint_primal_aux (b := b) (q := q) (t := t)
    h.1 ha ha_le hw1 hw2 (w1_add_w2 σ s) (w1_sub_w2 σ s) hmom (by linarith) htm.le
  have hint' : ∫ ξ, newsvendorCost b q t ξ ∂μ = innerPiece2 m σ s b q t := by
    rw [hint, innerPiece2_def, w2Val_def]; field_simp [sub_ne_zero.mpr htm.ne]; ring
  obtain ⟨β_d, α, y₁, y₂, hdual, hobj⟩ := exists_splitPiDual_innerPiece2 h hb hq ht2
  exact innerModeCost_eq_of_primal_dual hb hq hμ hint' hdual hobj

private lemma case3_dual_aux {m σ s b q t r₁ r₂ : ℝ}
    (hb : 0 ≤ b) (hq : 0 ≤ q) (hσ : 0 < σ) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hr₁_sq : r₁ ^ 2 = 1 - s) (hr₂_sq : r₂ ^ 2 = 1 + s)
    (ht1 : m - σ * r₁ / r₂ / 2 ≤ t) (ht2 : t ≤ m + σ * r₂ / r₁ / 2) :
    ∃ β_d α y₁ y₂ : ℝ, IsSplitPiDualFeasible (Set.Ici 0) m b q t β_d α y₁ y₂ ∧
      splitPiDualObj σ s β_d y₁ y₂ = innerPiece3 m σ s b q t := by
  have hd₁ : 0 < σ * r₂ / r₁ := by positivity
  have hd₂ : 0 < σ * r₁ / r₂ := by positivity
  have hw_sum : w1Val σ s + w2Val σ s = σ ^ 2 := w1_add_w2 σ s
  have hw_sum_pos : 0 < w1Val σ s + w2Val σ s := by rw [hw_sum]; positivity
  have hw_ne : w1Val σ s + w2Val σ s ≠ 0 := hw_sum_pos.ne'
  have hw1_div : w1Val σ s / (σ * r₂ / r₁) = w2Val σ s / (σ * r₁ / r₂) := by
    rw [w1Val_def, w2Val_def]
    have h1 : (1 + s) * σ ^ 2 / 2 / (σ * r₂ / r₁) = σ * (r₁ * r₂) / 2 := by
      rw [← hr₂_sq]; field_simp [hσ.ne', hr₁.ne', hr₂.ne']
    have h2 : (1 - s) * σ ^ 2 / 2 / (σ * r₁ / r₂) = σ * (r₁ * r₂) / 2 := by
      rw [← hr₁_sq]; field_simp [hσ.ne', hr₁.ne', hr₂.ne']
    exact h1.trans h2.symm
  have hw1d₂ : w1Val σ s * (σ * r₁ / r₂) = w2Val σ s * (σ * r₂ / r₁) := by
    have := (div_eq_div_iff hd₁.ne' hd₂.ne').mp hw1_div; linarith
  let β_d := (m - t) * (q * w2Val σ s - b * w1Val σ s) / (w1Val σ s + w2Val σ s) +
    (b + q) / 2 * (w1Val σ s * (σ * r₁ / r₂) / (w1Val σ s + w2Val σ s))
  let α := q + 2 * (q * (m - t) - β_d) / (σ * r₂ / r₁)
  let y₁ := (q - α) / (2 * (σ * r₂ / r₁))
  let y₂ := (α + b) / (2 * (σ * r₁ / r₂))
  have hq_sub_α : q - α =
      2 * (b + q) * w2Val σ s / ((w1Val σ s + w2Val σ s) * (σ * r₁ / r₂)) *
        (t - (m - σ * r₁ / r₂ / 2)) := by
    have hsub_β : q * (m - t) - β_d =
        (b + q) * w1Val σ s / (w1Val σ s + w2Val σ s) * (m - t - σ * r₁ / r₂ / 2) := by
      dsimp only [β_d]; field_simp [hw_ne]; ring
    have hstep1 : q - α = -2 * ((q * (m - t) - β_d) / (σ * r₂ / r₁)) := by
      dsimp only [α]; field_simp [hd₁.ne']; ring
    rw [hstep1, hsub_β, show (b + q) * w1Val σ s / (w1Val σ s + w2Val σ s) *
        (m - t - σ * r₁ / r₂ / 2) / (σ * r₂ / r₁) =
        (b + q) * (w1Val σ s / (σ * r₂ / r₁)) / (w1Val σ s + w2Val σ s) *
          (m - t - σ * r₁ / r₂ / 2) by ring, hw1_div]
    field_simp [hd₂.ne', hw_ne]; ring
  have hα_add_b : α + b =
      2 * (b + q) * w2Val σ s / ((w1Val σ s + w2Val σ s) * (σ * r₁ / r₂)) *
        (m + σ * r₂ / r₁ / 2 - t) := by
    calc α + b = (b + q) - (q - α) := by ring
      _ = (b + q) * (w1Val σ s * (σ * r₁ / r₂) + w2Val σ s * (σ * r₁ / r₂)) /
            ((w1Val σ s + w2Val σ s) * (σ * r₁ / r₂)) -
          2 * (b + q) * w2Val σ s / ((w1Val σ s + w2Val σ s) * (σ * r₁ / r₂)) *
            (t - (m - σ * r₁ / r₂ / 2)) := by
          rw [hq_sub_α]; field_simp [hd₂.ne', hw_ne]
      _ = (b + q) * (w2Val σ s * (σ * r₂ / r₁) + w2Val σ s * (σ * r₁ / r₂)) /
            ((w1Val σ s + w2Val σ s) * (σ * r₁ / r₂)) -
          2 * (b + q) * w2Val σ s / ((w1Val σ s + w2Val σ s) * (σ * r₁ / r₂)) *
            (t - (m - σ * r₁ / r₂ / 2)) := by rw [hw1d₂]
      _ = 2 * (b + q) * w2Val σ s / ((w1Val σ s + w2Val σ s) * (σ * r₁ / r₂)) *
            (m + σ * r₂ / r₁ / 2 - t) := by
          field_simp [hd₂.ne', hw_ne]; ring
  have hw2_nn : 0 ≤ w2Val σ s := by rw [w2Val_def, ← hr₁_sq]; positivity
  have hy₁ : 0 ≤ y₁ := by
    dsimp only [y₁]; rw [hq_sub_α]
    exact div_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr ht1)) (by positivity)
  have hy₂ : 0 ≤ y₂ := by
    dsimp only [y₂]; rw [hα_add_b]
    exact div_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr ht2)) (by positivity)
  have hq_α : q - α = 2 * y₁ * (σ * r₂ / r₁) := by dsimp only [y₁]; field_simp [hd₁.ne']
  have hα_b : α + b = 2 * y₂ * (σ * r₁ / r₂) := by dsimp only [y₂]; field_simp [hd₂.ne']
  have htan1 : β_d - q * (m - t) = y₁ * (σ * r₂ / r₁) ^ 2 := by
    calc β_d - q * (m - t) = (q - α) / 2 * (σ * r₂ / r₁) := by
          dsimp only [α]; field_simp [hd₁.ne']; ring
      _ = y₁ * (σ * r₂ / r₁) ^ 2 := by dsimp only [y₁]; field_simp [hd₁.ne']
  have htan2 : β_d - b * (t - m) = y₂ * (σ * r₁ / r₂) ^ 2 := by
    calc β_d - b * (t - m)
        = (b + q) * w2Val σ s / (w1Val σ s + w2Val σ s) * (m + σ * r₂ / r₁ / 2 - t) := by
          dsimp only [β_d]; rw [hw1d₂]; field_simp [hw_ne]; ring
      _ = (α + b) / 2 * (σ * r₁ / r₂) := by rw [hα_add_b]; field_simp [hd₂.ne', hw_ne]
      _ = y₂ * (σ * r₁ / r₂) ^ 2 := by dsimp only [y₂]; field_simp [hd₂.ne']
  refine ⟨β_d, α, y₁, y₂, ?_, ?_⟩
  · rw [isSplitPiDualFeasible_iff]
    refine ⟨fun ξ _ hmξ ↦ ?_, fun ξ _ hmξ ↦ ?_⟩
    · rw [newsvendorCost_eq_max (add_nonneg hb hq)]
      refine max_le ?_ ?_
      · have hid : β_d + α * (ξ - m) + y₁ * (ξ - m) ^ 2 - q * (ξ - t) =
            y₁ * (ξ - (m + σ * r₂ / r₁)) ^ 2 := by
          calc β_d + α * (ξ - m) + y₁ * (ξ - m) ^ 2 - q * (ξ - t)
              = (β_d - q * (m - t)) - (q - α) * (ξ - m) + y₁ * (ξ - m) ^ 2 := by ring
            _ = y₁ * (σ * r₂ / r₁) ^ 2 - (2 * y₁ * (σ * r₂ / r₁)) * (ξ - m) +
                  y₁ * (ξ - m) ^ 2 := by rw [htan1, hq_α]
            _ = y₁ * (ξ - (m + σ * r₂ / r₁)) ^ 2 := by ring
        have hnn : 0 ≤ y₁ * (ξ - (m + σ * r₂ / r₁)) ^ 2 := mul_nonneg hy₁ (sq_nonneg _)
        linarith
      · have hid : β_d + α * (ξ - m) + y₁ * (ξ - m) ^ 2 - b * (t - ξ) =
            y₂ * (σ * r₁ / r₂) ^ 2 + 2 * y₂ * (σ * r₁ / r₂) * (ξ - m) + y₁ * (ξ - m) ^ 2 := by
          calc β_d + α * (ξ - m) + y₁ * (ξ - m) ^ 2 - b * (t - ξ)
              = (β_d - b * (t - m)) + (α + b) * (ξ - m) + y₁ * (ξ - m) ^ 2 := by ring
            _ = y₂ * (σ * r₁ / r₂) ^ 2 + (2 * y₂ * (σ * r₁ / r₂)) * (ξ - m) +
                  y₁ * (ξ - m) ^ 2 := by rw [htan2, hα_b]
        have hnn : 0 ≤ y₂ * (σ * r₁ / r₂) ^ 2 + 2 * y₂ * (σ * r₁ / r₂) * (ξ - m) +
            y₁ * (ξ - m) ^ 2 := by
          have := sub_nonneg.mpr hmξ; positivity
        linarith
    · rw [newsvendorCost_eq_max (add_nonneg hb hq)]
      refine max_le ?_ ?_
      · have hid : β_d + α * (ξ - m) + y₂ * (ξ - m) ^ 2 - q * (ξ - t) =
            y₁ * (σ * r₂ / r₁) ^ 2 + 2 * y₁ * (σ * r₂ / r₁) * (m - ξ) + y₂ * (m - ξ) ^ 2 := by
          calc β_d + α * (ξ - m) + y₂ * (ξ - m) ^ 2 - q * (ξ - t)
              = (β_d - q * (m - t)) + (q - α) * (m - ξ) + y₂ * (m - ξ) ^ 2 := by ring
            _ = y₁ * (σ * r₂ / r₁) ^ 2 + (2 * y₁ * (σ * r₂ / r₁)) * (m - ξ) +
                  y₂ * (m - ξ) ^ 2 := by rw [htan1, hq_α]
        have hnn : 0 ≤ y₁ * (σ * r₂ / r₁) ^ 2 + 2 * y₁ * (σ * r₂ / r₁) * (m - ξ) +
            y₂ * (m - ξ) ^ 2 := by
          have := sub_pos.mpr hmξ; positivity
        linarith
      · have hid : β_d + α * (ξ - m) + y₂ * (ξ - m) ^ 2 - b * (t - ξ) =
            y₂ * (ξ - (m - σ * r₁ / r₂)) ^ 2 := by
          calc β_d + α * (ξ - m) + y₂ * (ξ - m) ^ 2 - b * (t - ξ)
              = (β_d - b * (t - m)) + (α + b) * (ξ - m) + y₂ * (ξ - m) ^ 2 := by ring
            _ = y₂ * (σ * r₁ / r₂) ^ 2 + (2 * y₂ * (σ * r₁ / r₂)) * (ξ - m) +
                  y₂ * (ξ - m) ^ 2 := by rw [htan2, hα_b]
            _ = y₂ * (ξ - (m - σ * r₁ / r₂)) ^ 2 := by ring
        have hnn : 0 ≤ y₂ * (ξ - (m - σ * r₁ / r₂)) ^ 2 := mul_nonneg hy₂ (sq_nonneg _)
        linarith
  · rw [splitPiDualObj_def, innerPiece3_def]
    have hsqrt12 : Real.sqrt (1 - s ^ 2) = r₁ * r₂ := by
      rw [show 1 - s ^ 2 = (1 - s) * (1 + s) by ring, Real.sqrt_mul (hr₁_sq ▸ sq_nonneg r₁),
        ← hr₁_sq, ← hr₂_sq, Real.sqrt_sq hr₁.le, Real.sqrt_sq hr₂.le]
    have hy1_w : w1Val σ s * y₁ = (w1Val σ s / (σ * r₂ / r₁)) * ((q - α) / 2) := by
      dsimp only [y₁]; ring
    have hy2_w : w2Val σ s * y₂ = (w2Val σ s / (σ * r₁ / r₂)) * ((α + b) / 2) := by
      dsimp only [y₂]; ring
    have hsum_y : (w2Val σ s / (σ * r₁ / r₂)) * ((q - α) / 2) +
        (w2Val σ s / (σ * r₁ / r₂)) * ((α + b) / 2) =
        (b + q) / 2 * (w2Val σ s / (σ * r₁ / r₂)) := by ring
    rw [hsqrt12, hy1_w, hy2_w, hw1_div, add_assoc β_d, hsum_y]
    dsimp only [β_d]
    rw [hw1d₂]
    have hwd2 : w2Val σ s * (σ * r₂ / r₁) / (w1Val σ s + w2Val σ s) = σ * (r₁ * r₂) / 2 := by
      rw [hw_sum, w2Val_def, ← hr₁_sq]; field_simp [hσ.ne', hr₁.ne']
    have hwd2' : w2Val σ s / (σ * r₁ / r₂) = σ * (r₁ * r₂) / 2 := by
      rw [w2Val_def, ← hr₁_sq]; field_simp [hσ.ne', hr₁.ne', hr₂.ne']
    rw [hwd2, hwd2', hw_sum, w1Val_def, w2Val_def]; field_simp [hσ.ne']; ring

/-- Split dual certificate achieving `innerPiece3 m σ s b q t` in Cases 1c–2a ($b_2 \le t \le b_3$).
-/
theorem exists_splitPiDual_innerPiece3 {m σ s b q t : ℝ} (h : IsAsymmetricMomentFeasible m σ s)
    (hb : 0 ≤ b) (hq : 0 ≤ q)
    (ht1 : innerBreakpoint2 m σ s ≤ t) (ht2 : t ≤ innerBreakpoint3 m σ s) :
    ∃ β_d α y₁ y₂ : ℝ, IsSplitPiDualFeasible (Set.Ici 0) m b q t β_d α y₁ y₂ ∧
      splitPiDualObj σ s β_d y₁ y₂ = innerPiece3 m σ s b q t := by
  have hs1 := neg_one_lt_of_isAsymmetricMomentFeasible h
  obtain ⟨_, hσ, _, hs2⟩ := h
  have h1p : 0 < 1 + s := by linarith
  have h1m : 0 < 1 - s := by linarith
  have hb2 : m - σ * Real.sqrt (1 - s) / Real.sqrt (1 + s) / 2 ≤ t := by
    have heq : innerBreakpoint2 m σ s = m - σ * Real.sqrt (1 - s) / Real.sqrt (1 + s) / 2 := by
      rw [innerBreakpoint2_def, Real.sqrt_div h1m.le]; ring
    rwa [heq] at ht1
  have hb3 : t ≤ m + σ * Real.sqrt (1 + s) / Real.sqrt (1 - s) / 2 := by
    have heq : innerBreakpoint3 m σ s = m + σ * Real.sqrt (1 + s) / Real.sqrt (1 - s) / 2 := by
      rw [innerBreakpoint3_def, Real.sqrt_div h1p.le]; ring
    rwa [heq] at ht2
  exact case3_dual_aux hb hq hσ (Real.sqrt_pos_of_pos h1m) (Real.sqrt_pos_of_pos h1p)
    (Real.sq_sqrt h1m.le) (Real.sq_sqrt h1p.le) hb2 hb3

/-- Closed-form evaluation $\Pi_l(t) = f_{l3}(t)$ in Cases 1c and 2a ($b_2 \le t \le b_3$). -/
theorem innerModeCost_Ici_eq_innerPiece3 {m σ s b q t : ℝ}
    (h : IsAsymmetricMomentFeasible m σ s) (hb : 0 ≤ b) (hq : 0 ≤ q)
    (ht1 : innerBreakpoint2 m σ s ≤ t) (ht2 : t ≤ innerBreakpoint3 m σ s) :
    innerModeCost (Set.Ici 0) m σ s b q t = innerPiece3 m σ s b q t := by
  have hfeas := h
  have hμ := twoPointModeMeasure_mem_modeAmbiguitySet_Ici h
  have hs1 := neg_one_lt_of_isAsymmetricMomentFeasible h
  obtain ⟨_, hσ, _, hs2⟩ := h
  have h1p : 0 < 1 + s := by linarith
  have h1m : 0 < 1 - s := by linarith
  let r₁ := Real.sqrt (1 - s); let r₂ := Real.sqrt (1 + s)
  have hr₁ : 0 < r₁ := Real.sqrt_pos_of_pos h1m
  have hr₂ : 0 < r₂ := Real.sqrt_pos_of_pos h1p
  have hr₁_sq : r₁ ^ 2 = 1 - s := Real.sq_sqrt h1m.le
  have hr₂_sq : r₂ ^ 2 = 1 + s := Real.sq_sqrt h1p.le
  have hξ₁_le_t : m - σ * r₁ / r₂ ≤ t := by
    have hb2 : innerBreakpoint2 m σ s = m - σ * r₁ / r₂ / 2 := by
      rw [innerBreakpoint2_def, Real.sqrt_div h1m.le]; dsimp only [r₁, r₂]; ring
    have hnn : 0 ≤ σ * r₁ / r₂ := by positivity
    rw [hb2] at ht1; linarith
  have ht_le_ξ₂ : t ≤ m + σ * r₂ / r₁ := by
    have hb3 : innerBreakpoint3 m σ s = m + σ * r₂ / r₁ / 2 := by
      rw [innerBreakpoint3_def, Real.sqrt_div h1p.le]; dsimp only [r₁, r₂]; ring
    have hnn : 0 ≤ σ * r₂ / r₁ := by positivity
    rw [hb3] at ht2; linarith
  have hint : ∫ ξ, newsvendorCost b q t ξ ∂(twoPointModeMeasure m σ s) =
      innerPiece3 m σ s b q t := by
    have hsqrt12 : Real.sqrt (1 - s ^ 2) = r₁ * r₂ := by
      rw [show 1 - s ^ 2 = (1 - s) * (1 + s) by ring, Real.sqrt_mul h1m.le]
    have h1 : (1 + s) * (r₁ / r₂) = r₁ * r₂ := by rw [← hr₂_sq]; field_simp [hr₂.ne']
    have h2 : (1 - s) * (r₂ / r₁) = r₁ * r₂ := by rw [← hr₁_sq]; field_simp [hr₁.ne']
    rw [integral_twoPointModeMeasure_newsvendorCost hs1 hs2]
    change ((1 + s) / 2) * newsvendorCost b q t (m - σ * r₁ / r₂) +
      ((1 - s) / 2) * newsvendorCost b q t (m + σ * r₂ / r₁) = innerPiece3 m σ s b q t
    rw [newsvendorCost_of_ge hξ₁_le_t, newsvendorCost_of_le ht_le_ξ₂, innerPiece3_def, hsqrt12]
    calc ((1 + s) / 2) * (b * (t - (m - σ * r₁ / r₂))) +
          ((1 - s) / 2) * (q * (m + σ * r₂ / r₁ - t))
        = b * σ / 2 * ((1 + s) * (r₁ / r₂)) + q * σ / 2 * ((1 - s) * (r₂ / r₁)) +
            ((1 + s) / 2 * b * (t - m) + (1 - s) / 2 * q * (m - t)) := by ring
      _ = b * σ / 2 * (r₁ * r₂) + q * σ / 2 * (r₁ * r₂) +
            ((1 + s) / 2 * b * (t - m) + (1 - s) / 2 * q * (m - t)) := by rw [h1, h2]
      _ = (b + q) * σ / 2 * (r₁ * r₂) + (m - t) * (q - b - (q + b) * s) / 2 := by ring
  obtain ⟨β_d, α, y₁, y₂, hdual, hobj⟩ := exists_splitPiDual_innerPiece3 hfeas hb hq ht1 ht2
  exact innerModeCost_eq_of_primal_dual hb hq hμ hint hdual hobj

private lemma case4_dual_aux {m σ s b q t u : ℝ}
    (hb : 0 ≤ b) (hq : 0 ≤ q) (hu : 0 < u) (hu_eq : u = t - m) :
    ∃ β_d α y₁ y₂ : ℝ, IsSplitPiDualFeasible (Set.Ici 0) m b q t β_d α y₁ y₂ ∧
      splitPiDualObj σ s β_d y₁ y₂ = innerPiece4 m σ s b q t := by
  refine ⟨b * u, -b, (b + q) / (4 * u), 0, ?_, ?_⟩
  · rw [isSplitPiDualFeasible_iff]
    refine ⟨fun ξ _ _ ↦ ?_, fun ξ _ hmξ ↦ ?_⟩
    · rcases le_total ξ t with hξt | htξ
      · rw [newsvendorCost_of_ge hξt]
        have hlin : b * (t - ξ) = b * u + -b * (ξ - m) := by rw [hu_eq]; ring
        have hnn : 0 ≤ (b + q) / (4 * u) * (ξ - m) ^ 2 := by positivity
        linarith
      · rw [newsvendorCost_of_le htξ]
        have hdiff : b * u + -b * (ξ - m) + (b + q) / (4 * u) * (ξ - m) ^ 2 - q * (ξ - t) =
            (b + q) / (4 * u) * (ξ + m - 2 * t) ^ 2 := by subst hu_eq; field_simp [hu.ne']; ring
        have hnn : 0 ≤ (b + q) / (4 * u) * (ξ + m - 2 * t) ^ 2 := by positivity
        linarith
    · have hξ_le : ξ ≤ m := hmξ.le
      rw [newsvendorCost_of_ge (by linarith)]
      have hlin : b * (t - ξ) = b * u + -b * (ξ - m) := by rw [hu_eq]; ring
      linarith
  · have htm : t - m ≠ 0 := hu_eq ▸ hu.ne'
    rw [splitPiDualObj_def, innerPiece4_def, w1Val_def, hu_eq]; field_simp [htm]; ring

/-- Split dual certificate achieving `innerPiece4 m σ s b q t` in Case 2b ($b_3 \le t$). -/
theorem exists_splitPiDual_innerPiece4 {m σ s b q t : ℝ} (h : IsAsymmetricMomentFeasible m σ s)
    (hb : 0 ≤ b) (hq : 0 ≤ q) (ht1 : innerBreakpoint3 m σ s ≤ t) :
    ∃ β_d α y₁ y₂ : ℝ, IsSplitPiDualFeasible (Set.Ici 0) m b q t β_d α y₁ y₂ ∧
      splitPiDualObj σ s β_d y₁ y₂ = innerPiece4 m σ s b q t := by
  have hmt : m < t := lt_of_lt_of_le (mean_lt_innerBreakpoint3 h) ht1
  exact case4_dual_aux hb hq (sub_pos.mpr hmt) rfl

/-- Closed-form evaluation $\Pi_l(t) = f_{l4}(t)$ in Case 2b ($b_3 \le t \le b_4$). -/
theorem innerModeCost_Ici_eq_innerPiece4 {m σ s b q t : ℝ}
    (h : IsAsymmetricMomentFeasible m σ s) (hb : 0 ≤ b) (hq : 0 ≤ q)
    (ht1 : innerBreakpoint3 m σ s ≤ t) (ht2 : t ≤ innerBreakpoint4 m s) :
    innerModeCost (Set.Ici 0) m σ s b q t = innerPiece4 m σ s b q t := by
  have hw1 := w1Val_pos h
  have hw2 := w2Val_pos h
  have hs1 := neg_one_lt_of_isAsymmetricMomentFeasible h
  have hmt : m < t := lt_of_lt_of_le (mean_lt_innerBreakpoint3 h) ht1
  have hu : 0 < t - m := sub_pos.mpr hmt
  have h2u_le : 2 * (t - m) * w2Val σ s ≤ m * w1Val σ s := by
    rw [innerBreakpoint4_eq_w m h.2.1.ne'] at ht2
    have hle : t - m ≤ m * w1Val σ s / (2 * w2Val σ s) := by linarith
    have hle' := (le_div_iff₀ (by positivity : 0 < 2 * w2Val σ s)).mp hle
    linarith
  have h4u2_ge : w1Val σ s * (w1Val σ s + w2Val σ s) ≤ 4 * (t - m) ^ 2 * w2Val σ s := by
    have h2 : Real.sqrt (w1Val σ s * (w1Val σ s + w2Val σ s) / w2Val σ s) ≤ 2 * (t - m) := by
      rw [innerBreakpoint3_eq_w m h.2.1 hs1 h.2.2.2] at ht1; linarith
    have hnn := Real.sqrt_nonneg (w1Val σ s * (w1Val σ s + w2Val σ s) / w2Val σ s)
    have hsq := sq_le_sq' (by linarith) h2
    rw [Real.sq_sqrt (by positivity), mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num] at hsq
    exact (div_le_iff₀ hw2).mp hsq
  obtain ⟨μ, hμ, hint⟩ := upperThreePoint_primal_aux (b := b) (q := q) (t := t)
    h.1 hu hw1 hw2 (w1_add_w2 σ s) (w1_sub_w2 σ s) h2u_le h4u2_ge hmt.le (by linarith)
  have hint' : ∫ ξ, newsvendorCost b q t ξ ∂μ = innerPiece4 m σ s b q t := by
    rw [hint, innerPiece4_def, w1Val_def]; field_simp [hu.ne']; ring
  obtain ⟨β_d, α, y₁, y₂, hdual, hobj⟩ := exists_splitPiDual_innerPiece4 h hb hq ht1
  exact innerModeCost_eq_of_primal_dual hb hq hμ hint' hdual hobj

end Cases1To4

end Papers.arxiv_2510_10953
