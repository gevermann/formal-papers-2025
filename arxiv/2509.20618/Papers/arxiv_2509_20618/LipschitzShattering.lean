module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zeyu Jia, Yury Polyanskiy, Alexander
   Rakhlin, "A Gapped Scale-Sensitive Dimension and Lower Bounds for Offset Rademacher
   Complexity", arXiv:2509.20618 (v1), https://arxiv.org/abs/2509.20618. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_20618.RegretLowerBounds

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bounded 1-Lipschitz Function Class on `[0, 1]`: Shattering and Finite Dimension Bounds

Construction of the bounded 1-Lipschitz function class `unitIntervalLipClass` on `[0, 1]` and its
matching `Θ(1 / α)` gapped-dimension lower and upper bounds for `arXiv:2509.20618v1`:

- `unitIntervalLipClass`: `{f : Set.Icc (0 : ℝ) 1 → ℝ | LipschitzWith 1 f ∧ ∀ x, f x ∈ [-1, 1]}`.
- `unitIntervalLipClass_shatters_floor_inv`: tent-function construction witnessing
  `HasNonseqRealGappedDimGe` and `HasSeqRealGappedDimGe` of order `⌊1 / α⌋ ≥ 1 / (2α)`.
- `unitIntervalLipClass_nonseqRealGappedDim_le` and `unitIntervalLipClass_seqRealGappedDim_le`:
  explicit `ℕ` upper bounds on both gapped dimensions via interval discretization and box-shrinking
  induction, proving finiteness (`≠ ⊤`).

## Main declarations

- `Papers.arxiv_2509_20618.unitIntervalLipClass`
- `Papers.arxiv_2509_20618.unitIntervalLipClass_shatters_floor_inv`
- `Papers.arxiv_2509_20618.unitIntervalLipClass_nonseqRealGappedDim_le`
- `Papers.arxiv_2509_20618.unitIntervalLipClass_seqRealGappedDim_le`

## Source correspondence

Constructs the canonical bounded 1-Lipschitz function class on `[0, 1]` verifying non-vacuity of
Sections 2.4 and 3.4 of `natarajan.tex` (`arXiv:2509.20618v1`).

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2509_20618

open Finset ProbabilityTheory Real Set

/-! ### 1. Bounded 1-Lipschitz Function Class and Tent Basis -/

section LipShattering

/-- Canonical bounded 1-Lipschitz function class on `[0, 1]`:
`unitIntervalLipClass = {f : [0, 1] → ℝ | LipschitzWith 1 f ∧ ∀ x, f x ∈ [-1, 1]}`. -/
def unitIntervalLipClass : Set (Set.Icc (0 : ℝ) 1 → ℝ) :=
  {f | LipschitzWith 1 f ∧ ∀ x, f x ∈ Set.Icc (-1 : ℝ) 1}

/-- Definitional unfolding of `unitIntervalLipClass`. -/
lemma unitIntervalLipClass_def :
    unitIntervalLipClass = {f : Set.Icc (0 : ℝ) 1 → ℝ |
      LipschitzWith 1 f ∧ ∀ x, f x ∈ Set.Icc (-1 : ℝ) 1} := by rfl

/-- Membership characterization for `unitIntervalLipClass`. -/
@[simp, grind =]
theorem mem_unitIntervalLipClass_iff {f : Set.Icc (0 : ℝ) 1 → ℝ} :
    f ∈ unitIntervalLipClass ↔ LipschitzWith 1 f ∧ ∀ x, f x ∈ Set.Icc (-1 : ℝ) 1 := by rfl

private def unitLipBasis (k : ℕ) (j : Fin k) (t : Set.Icc (0 : ℝ) 1) : ℝ :=
  max 0 (1 / (2 * (k : ℝ)) - |(t.val : ℝ) - ((j.val : ℝ) + 1 / 2) / (k : ℝ)|)

private def unitLipCombo (k : ℕ) (ε : Fin k → Bool) (t : Set.Icc (0 : ℝ) 1) : ℝ :=
  ∑ j : Fin k, (if ε j then (1 : ℝ) else -1) * unitLipBasis k j t

private lemma unitLipBasis_nonneg {k : ℕ} (j : Fin k) (t : Set.Icc (0 : ℝ) 1) :
    0 ≤ unitLipBasis k j t := le_max_left _ _

private lemma unitLipBasis_eq_zero_of_ne {k : ℕ} (hk : 1 ≤ k) {j i : Fin k} (hne : j ≠ i) :
    unitLipBasis k j ⟨((i.val : ℝ) + 1 / 2) / (k : ℝ), by
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
      have hi_lt : (i.val : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast i.isLt
      exact ⟨by positivity, (div_le_one hk_pos).mpr (by linarith)⟩⟩ = 0 := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have h1 : (1 : ℝ) ≤ |(i.val : ℝ) - (j.val : ℝ)| := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
    · have hij : (j.val : ℝ) + 1 ≤ (i.val : ℝ) := by exact_mod_cast h
      rw [abs_of_nonneg (by linarith)]; linarith
    · have hij : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by exact_mod_cast h
      rw [abs_of_neg (by linarith)]; linarith
  have hdiff : |(((i.val : ℝ) + 1 / 2) / (k : ℝ)) - (((j.val : ℝ) + 1 / 2) / (k : ℝ))| =
      |(i.val : ℝ) - (j.val : ℝ)| / (k : ℝ) := by
    rw [show (((i.val : ℝ) + 1 / 2) / (k : ℝ)) - (((j.val : ℝ) + 1 / 2) / (k : ℝ)) =
      ((i.val : ℝ) - (j.val : ℝ)) / (k : ℝ) by ring, abs_div, abs_of_pos hk_pos]
  have hsub : 1 / (2 * (k : ℝ)) -
      |(((i.val : ℝ) + 1 / 2) / (k : ℝ)) - (((j.val : ℝ) + 1 / 2) / (k : ℝ))| ≤ 0 := by
    rw [hdiff]
    have hle : 1 / (k : ℝ) ≤ |(i.val : ℝ) - (j.val : ℝ)| / (k : ℝ) :=
      div_le_div_of_nonneg_right h1 hk_pos.le
    have h2 : 1 / (2 * (k : ℝ)) ≤ 1 / (k : ℝ) :=
      div_le_div_of_nonneg_left zero_le_one hk_pos (by linarith)
    linarith
  exact max_eq_left hsub

private lemma unitLipBasis_self {k : ℕ} (hk : 1 ≤ k) (i : Fin k) :
    unitLipBasis k i ⟨((i.val : ℝ) + 1 / 2) / (k : ℝ), by
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
      have hi_lt : (i.val : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast i.isLt
      exact ⟨by positivity, (div_le_one hk_pos).mpr (by linarith)⟩⟩ = 1 / (2 * (k : ℝ)) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  simp only [unitLipBasis, sub_self, abs_zero, sub_zero]
  exact max_eq_right (by positivity)

private lemma unitLipBasis_pos_imp_dist {k : ℕ} (_hk : 1 ≤ k) {j : Fin k}
    {t : Set.Icc (0 : ℝ) 1} (hpos : 0 < unitLipBasis k j t) :
    |t.val - ((j.val : ℝ) + 1 / 2) / (k : ℝ)| < 1 / (2 * (k : ℝ)) := by
  dsimp [unitLipBasis] at hpos
  rcases lt_max_iff.mp hpos with h | h
  · exact False.elim ((lt_irrefl 0) h)
  · linarith

private lemma unitLipBasis_disjoint_support {k : ℕ} (hk : 1 ≤ k) {j₁ j₂ : Fin k} (hne : j₁ ≠ j₂)
    (t : Set.Icc (0 : ℝ) 1) :
    unitLipBasis k j₁ t = 0 ∨ unitLipBasis k j₂ t = 0 := by
  by_contra! hboth
  have hp1 := unitLipBasis_pos_imp_dist hk (lt_of_le_of_ne (unitLipBasis_nonneg j₁ t) hboth.1.symm)
  have hp2 := unitLipBasis_pos_imp_dist hk (lt_of_le_of_ne (unitLipBasis_nonneg j₂ t) hboth.2.symm)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have h1 : (1 : ℝ) ≤ |(j₁.val : ℝ) - (j₂.val : ℝ)| := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
    · have : (j₁.val : ℝ) + 1 ≤ (j₂.val : ℝ) := by exact_mod_cast h
      rw [abs_of_neg (by linarith)]; linarith
    · have : (j₂.val : ℝ) + 1 ≤ (j₁.val : ℝ) := by exact_mod_cast h
      rw [abs_of_nonneg (by linarith)]; linarith
  have hdist : 1 / (k : ℝ) ≤ |((j₁.val : ℝ) + 1 / 2) / (k : ℝ) -
      ((j₂.val : ℝ) + 1 / 2) / (k : ℝ)| := by
    rw [show ((j₁.val : ℝ) + 1 / 2) / (k : ℝ) - ((j₂.val : ℝ) + 1 / 2) / (k : ℝ) =
      ((j₁.val : ℝ) - (j₂.val : ℝ)) / (k : ℝ) by ring, abs_div, abs_of_pos hk_pos]
    exact div_le_div_of_nonneg_right h1 hk_pos.le
  have htri : |((j₁.val : ℝ) + 1 / 2) / (k : ℝ) - ((j₂.val : ℝ) + 1 / 2) / (k : ℝ)| ≤
      |t.val - ((j₁.val : ℝ) + 1 / 2) / (k : ℝ)| +
        |t.val - ((j₂.val : ℝ) + 1 / 2) / (k : ℝ)| := by
    rw [abs_sub_comm t.val (((j₁.val : ℝ) + 1 / 2) / (k : ℝ))]
    exact abs_sub_le _ t.val _
  linarith [show 1 / (2 * (k : ℝ)) + 1 / (2 * (k : ℝ)) = 1 / (k : ℝ) by ring]

private lemma unitLipCombo_mem {k : ℕ} (hk : 1 ≤ k) (ε : Fin k → Bool) :
    unitLipCombo k ε ∈ unitIntervalLipClass := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hLip : LipschitzWith 1 (unitLipCombo k ε) := by
    refine LipschitzWith.of_dist_le_mul fun t₁ t₂ ↦ ?_
    rw [NNReal.coe_one, one_mul, Real.dist_eq, Subtype.dist_eq, Real.dist_eq]
    have hexact : ∀ t : Set.Icc (0 : ℝ) 1,
        (∃ j : Fin k, unitLipBasis k j t ≠ 0 ∧
          unitLipCombo k ε t = (if ε j then (1 : ℝ) else -1) * unitLipBasis k j t) ∨
        unitLipCombo k ε t = 0 := fun t ↦ by
      by_cases hex : ∃ j : Fin k, unitLipBasis k j t ≠ 0
      · obtain ⟨j, hj⟩ := hex
        left; refine ⟨j, hj, ?_⟩
        dsimp [unitLipCombo]
        refine Finset.sum_eq_single j (fun i _ hij ↦ ?_)
          (fun h ↦ False.elim (h (Finset.mem_univ _)))
        rcases unitLipBasis_disjoint_support hk hij t with hz | hz
        · simp [hz]
        · exact False.elim (hj hz)
      · push Not at hex
        right; dsimp [unitLipCombo]
        exact Finset.sum_eq_zero fun j _ ↦ by simp [hex j]
    have hbasis_lip : ∀ j : Fin k,
        |unitLipBasis k j t₁ - unitLipBasis k j t₂| ≤ |t₁.val - t₂.val| := fun j ↦ by
      dsimp [unitLipBasis]
      set a := 1 / (2 * (k : ℝ)) - |t₁.val - ((j.val : ℝ) + 1 / 2) / (k : ℝ)|
      set b := 1 / (2 * (k : ℝ)) - |t₂.val - ((j.val : ℝ) + 1 / 2) / (k : ℝ)|
      have hab : |max 0 a - max 0 b| ≤ |a - b| := by
        rcases le_total a 0 with ha | ha <;> rcases le_total b 0 with hb | hb
        · rw [max_eq_left ha, max_eq_left hb, sub_self, abs_zero]; exact abs_nonneg _
        · rw [max_eq_left ha, max_eq_right hb, zero_sub, abs_neg, abs_of_nonneg hb]
          exact le_trans (by linarith) (neg_le_abs _)
        · rw [max_eq_right ha, max_eq_left hb, sub_zero, abs_of_nonneg ha]
          exact le_trans (by linarith) (le_abs_self _)
        · rw [max_eq_right ha, max_eq_right hb]
      have hab'' : |a - b| ≤ |t₁.val - t₂.val| := by
        dsimp [a, b]
        have heq : (1 / (2 * (k : ℝ)) - |t₁.val - ((j.val : ℝ) + 1 / 2) / (k : ℝ)|) -
            (1 / (2 * (k : ℝ)) - |t₂.val - ((j.val : ℝ) + 1 / 2) / (k : ℝ)|) =
          |t₂.val - ((j.val : ℝ) + 1 / 2) / (k : ℝ)| -
            |t₁.val - ((j.val : ℝ) + 1 / 2) / (k : ℝ)| := by ring
        rw [heq]
        have htri := abs_abs_sub_abs_le (t₂.val - ((j.val : ℝ) + 1 / 2) / (k : ℝ))
          (t₁.val - ((j.val : ℝ) + 1 / 2) / (k : ℝ))
        simpa [sub_sub_sub_cancel_right, abs_sub_comm] using htri
      exact hab.trans hab''
    rcases hexact t₁ with ⟨j₁, hj₁, hEq₁⟩ | hz₁ <;> rcases hexact t₂ with ⟨j₂, hj₂, hEq₂⟩ | hz₂
    · by_cases hjeq : j₁ = j₂
      · subst hjeq
        rw [hEq₁, hEq₂, ← mul_sub, abs_mul]
        have hsgn : |(if ε j₁ then (1 : ℝ) else -1)| = 1 := by cases ε j₁ <;> norm_num
        rw [hsgn, one_mul]
        exact hbasis_lip j₁
      · have hz12 : unitLipBasis k j₁ t₂ = 0 := by
          rcases unitLipBasis_disjoint_support hk hjeq t₂ with h | h
          · exact h
          · exact False.elim (hj₂ h)
        have hz21 : unitLipBasis k j₂ t₁ = 0 := by
          rcases unitLipBasis_disjoint_support hk (Ne.symm hjeq) t₁ with h | h
          · exact h
          · exact False.elim (hj₁ h)
        have hsum_d : unitLipBasis k j₁ t₁ + unitLipBasis k j₂ t₂ ≤ |t₁.val - t₂.val| := by
          have hp1 := unitLipBasis_pos_imp_dist hk
            (lt_of_le_of_ne (unitLipBasis_nonneg j₁ t₁) hj₁.symm)
          have hp2 := unitLipBasis_pos_imp_dist hk
            (lt_of_le_of_ne (unitLipBasis_nonneg j₂ t₂) hj₂.symm)
          have htri1 : |t₁.val - ((j₁.val : ℝ) + 1 / 2) / (k : ℝ)| =
              1 / (2 * (k : ℝ)) - unitLipBasis k j₁ t₁ := by
            dsimp [unitLipBasis]
            rw [max_eq_right (by linarith)]; ring
          have htri2 : |t₂.val - ((j₂.val : ℝ) + 1 / 2) / (k : ℝ)| =
              1 / (2 * (k : ℝ)) - unitLipBasis k j₂ t₂ := by
            dsimp [unitLipBasis]
            rw [max_eq_right (by linarith)]; ring
          have hgapc : 1 / (k : ℝ) ≤ |((j₁.val : ℝ) + 1 / 2) / (k : ℝ) -
              ((j₂.val : ℝ) + 1 / 2) / (k : ℝ)| := by
            have h1 : (1 : ℝ) ≤ |(j₁.val : ℝ) - (j₂.val : ℝ)| := by
              rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hjeq) with h | h
              · have : (j₁.val : ℝ) + 1 ≤ (j₂.val : ℝ) := by exact_mod_cast h
                rw [abs_of_neg (by linarith)]; linarith
              · have : (j₂.val : ℝ) + 1 ≤ (j₁.val : ℝ) := by exact_mod_cast h
                rw [abs_of_nonneg (by linarith)]; linarith
            rw [show ((j₁.val : ℝ) + 1 / 2) / (k : ℝ) - ((j₂.val : ℝ) + 1 / 2) / (k : ℝ) =
              ((j₁.val : ℝ) - (j₂.val : ℝ)) / (k : ℝ) by ring, abs_div, abs_of_pos hk_pos]
            exact div_le_div_of_nonneg_right h1 hk_pos.le
          have htri := abs_sub_le (((j₁.val : ℝ) + 1 / 2) / (k : ℝ)) t₁.val
            (((j₂.val : ℝ) + 1 / 2) / (k : ℝ))
          have htri' := abs_sub_le t₁.val t₂.val (((j₂.val : ℝ) + 1 / 2) / (k : ℝ))
          rw [abs_sub_comm (((j₁.val : ℝ) + 1 / 2) / (k : ℝ)) t₁.val] at htri
          linarith [show 1 / (2 * (k : ℝ)) + 1 / (2 * (k : ℝ)) = 1 / (k : ℝ) by ring]
        rw [hEq₁, hEq₂]
        have hs1 : |(if ε j₁ then (1 : ℝ) else -1)| = 1 := by cases ε j₁ <;> norm_num
        have hs2 : |(if ε j₂ then (1 : ℝ) else -1)| = 1 := by cases ε j₂ <;> norm_num
        calc |(if ε j₁ then (1 : ℝ) else -1) * unitLipBasis k j₁ t₁ -
              (if ε j₂ then (1 : ℝ) else -1) * unitLipBasis k j₂ t₂|
            ≤ |(if ε j₁ then (1 : ℝ) else -1) * unitLipBasis k j₁ t₁| +
                |(if ε j₂ then (1 : ℝ) else -1) * unitLipBasis k j₂ t₂| := abs_sub _ _
          _ = unitLipBasis k j₁ t₁ + unitLipBasis k j₂ t₂ := by
                rw [abs_mul, hs1, one_mul, abs_of_nonneg (unitLipBasis_nonneg j₁ t₁),
                  abs_mul, hs2, one_mul, abs_of_nonneg (unitLipBasis_nonneg j₂ t₂)]
          _ ≤ |t₁.val - t₂.val| := hsum_d
    · rw [hEq₁, hz₂, sub_zero, abs_mul]
      have hs1 : |(if ε j₁ then (1 : ℝ) else -1)| = 1 := by cases ε j₁ <;> norm_num
      rw [hs1, one_mul, abs_of_nonneg (unitLipBasis_nonneg j₁ t₁)]
      have h1 := hbasis_lip j₁
      have hz2' : unitLipBasis k j₁ t₂ = 0 := by
        by_contra hne
        dsimp [unitLipCombo] at hz₂
        have hsum0 : (if ε j₁ then (1 : ℝ) else -1) * unitLipBasis k j₁ t₂ = 0 := by
          have hrest : ∀ i ∈ Finset.univ, i ≠ j₁ →
              (if ε i then (1 : ℝ) else -1) * unitLipBasis k i t₂ = 0 := fun i _ hij ↦ by
            rcases unitLipBasis_disjoint_support hk hij t₂ with h | h
            · simp [h]
            · exact False.elim (hne h)
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₁),
            Finset.sum_eq_zero fun i hi ↦ hrest i (Finset.mem_of_mem_erase hi)
              (Finset.ne_of_mem_erase hi), add_zero] at hz₂
          exact hz₂
        rcases mul_eq_zero.mp hsum0 with hs | hval
        · cases hε : ε j₁ <;> simp [hε] at hs
        · exact hne hval
      rw [hz2', sub_zero, abs_of_nonneg (unitLipBasis_nonneg j₁ t₁)] at h1
      exact h1
    · rw [hz₁, hEq₂, zero_sub, abs_neg, abs_mul]
      have hs2 : |(if ε j₂ then (1 : ℝ) else -1)| = 1 := by cases ε j₂ <;> norm_num
      rw [hs2, one_mul, abs_of_nonneg (unitLipBasis_nonneg j₂ t₂)]
      have h1 := hbasis_lip j₂
      have hz1' : unitLipBasis k j₂ t₁ = 0 := by
        by_contra hne
        dsimp [unitLipCombo] at hz₁
        have hsum0 : (if ε j₂ then (1 : ℝ) else -1) * unitLipBasis k j₂ t₁ = 0 := by
          have hrest : ∀ i ∈ Finset.univ, i ≠ j₂ →
              (if ε i then (1 : ℝ) else -1) * unitLipBasis k i t₁ = 0 := fun i _ hij ↦ by
            rcases unitLipBasis_disjoint_support hk hij t₁ with h | h
            · simp [h]
            · exact False.elim (hne h)
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₂),
            Finset.sum_eq_zero fun i hi ↦ hrest i (Finset.mem_of_mem_erase hi)
              (Finset.ne_of_mem_erase hi), add_zero] at hz₁
          exact hz₁
        rcases mul_eq_zero.mp hsum0 with hs | hval
        · cases hε : ε j₂ <;> simp [hε] at hs
        · exact hne hval
      rw [hz1', zero_sub, abs_neg, abs_of_nonneg (unitLipBasis_nonneg j₂ t₂)] at h1
      exact h1
    · rw [hz₁, hz₂, sub_zero, abs_zero]; exact abs_nonneg _
  have hBdd : ∀ t : Set.Icc (0 : ℝ) 1, unitLipCombo k ε t ∈ Set.Icc (-1 : ℝ) 1 := fun t ↦ by
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hbasis_le : ∀ j : Fin k, unitLipBasis k j t ≤ 1 / 2 := fun j ↦ by
      dsimp [unitLipBasis]
      refine max_le (by norm_num) ?_
      have h1 : 1 / (2 * (k : ℝ)) ≤ 1 / 2 := by
        exact div_le_div_of_nonneg_left zero_le_one zero_lt_two (by linarith)
      linarith [abs_nonneg (t.val - ((j.val : ℝ) + 1 / 2) / (k : ℝ))]
    have habs : |unitLipCombo k ε t| ≤ 1 / 2 := by
      by_cases hex : ∃ j : Fin k, unitLipBasis k j t ≠ 0
      · obtain ⟨j, hj⟩ := hex
        have hEq : unitLipCombo k ε t = (if ε j then (1 : ℝ) else -1) * unitLipBasis k j t := by
          dsimp [unitLipCombo]
          refine Finset.sum_eq_single j (fun i _ hij ↦ ?_)
            (fun h ↦ False.elim (h (Finset.mem_univ _)))
          rcases unitLipBasis_disjoint_support hk hij t with hz | hz
          · simp [hz]
          · exact False.elim (hj hz)
        rw [hEq, abs_mul]
        have hs : |(if ε j then (1 : ℝ) else -1)| = 1 := by cases ε j <;> norm_num
        rw [hs, one_mul, abs_of_nonneg (unitLipBasis_nonneg j t)]
        exact hbasis_le j
      · push Not at hex
        have hz : unitLipCombo k ε t = 0 := by
          dsimp [unitLipCombo]; exact Finset.sum_eq_zero fun j _ ↦ by simp [hex j]
        rw [hz, abs_zero]; norm_num
    have hb := abs_le.mp habs
    exact ⟨by linarith [hb.1], by linarith [hb.2]⟩
  exact ⟨hLip, hBdd⟩

private lemma unitLipCombo_eval {k : ℕ} (hk : 1 ≤ k) (ε : Fin k → Bool) (i : Fin k) :
    unitLipCombo k ε ⟨((i.val : ℝ) + 1 / 2) / (k : ℝ), by
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
      have hi_lt : (i.val : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast i.isLt
      exact ⟨by positivity, (div_le_one hk_pos).mpr (by linarith)⟩⟩ =
      (if ε i then (1 : ℝ) else -1) * (1 / (2 * (k : ℝ))) := by
  dsimp [unitLipCombo]
  rw [Finset.sum_eq_single i (fun j _ hji ↦ by rw [unitLipBasis_eq_zero_of_ne hk hji, mul_zero])
    (fun h ↦ False.elim (h (Finset.mem_univ _)))]
  rw [unitLipBasis_self hk i]

private lemma unitInterval_disc {δ : ℝ} (hδ : 0 < δ) :
    ∃ M : ℕ, 0 < M ∧ ∃ disc : Set.Icc (0 : ℝ) 1 → Fin M,
      ∀ t₁ t₂ : Set.Icc (0 : ℝ) 1, disc t₁ = disc t₂ → |t₁.val - t₂.val| ≤ δ := by
  let M : ℕ := Nat.floor (1 / δ) + 1
  have hM_pos : 0 < M := Nat.succ_pos _
  let disc : Set.Icc (0 : ℝ) 1 → Fin M := fun t ↦
    ⟨min (Nat.floor (t.val / δ)) (M - 1),
      lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt hM_pos zero_lt_one)⟩
  refine ⟨M, hM_pos, disc, fun t₁ t₂ hEq ↦ ?_⟩
  have hk : ∀ t : Set.Icc (0 : ℝ) 1,
      ((disc t).val : ℝ) * δ ≤ t.val ∧ t.val < (((disc t).val : ℝ) + 1) * δ := fun t ↦ by
    have hfl : (Nat.floor (t.val / δ) : ℝ) ≤ t.val / δ := Nat.floor_le (div_nonneg t.2.1 hδ.le)
    have hlt : t.val / δ < (Nat.floor (t.val / δ) : ℝ) + 1 := Nat.lt_floor_add_one _
    have hle_M1 : Nat.floor (t.val / δ) ≤ M - 1 := by
      have := Nat.floor_mono (div_le_div_of_nonneg_right t.2.2 hδ.le)
      dsimp [M]; omega
    rw [show (disc t).val = Nat.floor (t.val / δ) from min_eq_left hle_M1]
    exact ⟨(le_div_iff₀ hδ).mp hfl, (div_lt_iff₀ hδ).mp hlt⟩
  have h1 := hk t₁; have h2 := hk t₂; rw [hEq] at h1
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Bounded 1-Lipschitz functions on `[0, 1]` shatter `k = ⌊1 / α⌋ ≥ 1 / (2α)` points both
non-sequentially and sequentially at scale `(α, β)` for any `α ∈ (0, 1]` and `β ≥ 0`. -/
lemma unitIntervalLipClass_shatters_floor_inv {α β : ℝ} (hα : 0 < α) (hα1 : α ≤ 1)
    (hβ : 0 ≤ β) :
    let k : ℕ := Nat.floor (1 / α)
    1 ≤ k ∧ (1 : ℝ) / (2 * α) ≤ (k : ℝ) ∧
      HasNonseqRealGappedDimGe (fun a b ↦ |a - b|) unitIntervalLipClass α β k ∧
      HasSeqRealGappedDimGe (fun a b ↦ |a - b|) unitIntervalLipClass α β k := by
  intro k
  have hk_ge1 : 1 ≤ k := Nat.le_floor (by simpa using (one_le_div hα).mpr hα1)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk_ge1
  have hk_lo : (1 : ℝ) / (2 * α) ≤ (k : ℝ) := by
    have h1 : 1 / α < (k : ℝ) + 1 := Nat.lt_floor_add_one (1 / α)
    have h2 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge1
    have h3 : 1 / α ≤ 2 * (k : ℝ) := by linarith
    rw [div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ hα] at h3
    linarith
  have hk_le_inv : (k : ℝ) ≤ 1 / α := Nat.floor_le (by positivity)
  have hα_le_inv_k : α ≤ 1 / (k : ℝ) := by
    rw [le_div_iff₀ hk_pos]
    have h1 := (le_div_iff₀ hα).mp hk_le_inv
    linarith
  let pts : Fin k → Set.Icc (0 : ℝ) 1 := fun i ↦
    ⟨((i.val : ℝ) + 1 / 2) / (k : ℝ), by
      have hi_lt : (i.val : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast i.isLt
      exact ⟨by positivity, (div_le_one hk_pos).mpr (by linarith)⟩⟩
  have hpts_inj : Function.Injective pts := fun i j hEq ↦ by
    have hv := congrArg Subtype.val hEq
    dsimp [pts] at hv
    have hmul := congrArg (· * (k : ℝ)) hv
    simp only [div_mul_cancel₀ _ hk_pos.ne'] at hmul
    exact Fin.ext (by exact_mod_cast (by linarith : (i.val : ℝ) = j.val))
  let w : ℝ := 1 / (2 * (k : ℝ))
  have hw_nonneg : 0 ≤ w := by positivity
  have hw_le1 : w ≤ 1 := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk_ge1
    dsimp [w]; rw [div_le_one (by positivity)]; linarith
  have hnon : HasNonseqRealGappedDimGe (fun a b ↦ |a - b|) unitIntervalLipClass α β k := by
    refine hasNonseqRealGappedDimGe_iff.mpr ⟨pts, nonseqRealGappedShatters_iff.mpr
      ⟨hpts_inj, fun _ ↦ (-w, w),
        fun _ ↦ ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩,
        fun _ ↦ ?_, fun ε ↦ ?_⟩⟩
    · have h2w : |w - (-w)| = 1 / (k : ℝ) := by
        rw [show w - (-w) = 2 * w by ring, abs_of_nonneg (by positivity)]
        dsimp [w]; field_simp [hk_pos.ne']
      rw [h2w]; exact hα_le_inv_k
    · refine ⟨unitLipCombo k ε, unitLipCombo_mem hk_ge1 ε, fun t ↦ ?_⟩
      rw [unitLipCombo_eval hk_ge1 ε t]
      cases ε t <;> simp [w, hβ]
  have hseq : HasSeqRealGappedDimGe (fun a b ↦ |a - b|) unitIntervalLipClass α β k := by
    refine hasSeqRealGappedDimGe_iff.mpr ⟨tupleMistakeTree pts, seqRealGappedShatters_iff.mpr
      ⟨tupleMistakeTree fun _ ↦ (-w, w), fun _ _ ↦ ?_, fun _ _ ↦ ?_, fun b ↦ ?_⟩⟩
    · simp only [queryAt_tupleMistakeTree]
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    · simp only [queryAt_tupleMistakeTree]
      have h2w : |w - (-w)| = 1 / (k : ℝ) := by
        rw [show w - (-w) = 2 * w by ring, abs_of_nonneg (by positivity)]
        dsimp [w]; field_simp [hk_pos.ne']
      rw [h2w]; exact hα_le_inv_k
    · refine ⟨unitLipCombo k b, unitLipCombo_mem hk_ge1 b, fun t ↦ ?_⟩
      simp only [queryAt_tupleMistakeTree]
      rw [unitLipCombo_eval hk_ge1 b t]
      cases b t <;> simp [w, hβ]
  exact ⟨hk_ge1, hk_lo, hnon, hseq⟩

/-- Explicit `ℕ` upper bound on `nonseqRealGappedDim` for `unitIntervalLipClass` whenever
`2 * β < α`. -/
lemma unitIntervalLipClass_nonseqRealGappedDim_le {α β : ℝ} (h2β : 2 * β < α) :
    ∃ D : ℕ, nonseqRealGappedDim (fun a b ↦ |a - b|) unitIntervalLipClass α β ≤ D := by
  let δ : ℝ := (α - 2 * β) / 4
  obtain ⟨M, _, disc, hdisc_close⟩ := unitInterval_disc (by dsimp [δ]; linarith : 0 < δ)
  refine ⟨M, nonseqRealGappedDim_le_nat_iff.mpr ?_⟩
  rw [hasNonseqRealGappedDimGe_iff]
  rintro ⟨x, hx⟩
  obtain ⟨_, s, _, hsα, hreal⟩ := nonseqRealGappedShatters_iff.mp hx
  have hinj : Function.Injective (disc ∘ x) := fun t₁ t₂ hEq ↦ by
    by_contra hne
    have hdist : |((x t₁).val : ℝ) - ((x t₂).val : ℝ)| ≤ δ := hdisc_close (x t₁) (x t₂) hEq
    have hpair : ∀ b₁ b₂ : Bool,
        |(if b₁ then (s t₁).2 else (s t₁).1) - (if b₂ then (s t₂).2 else (s t₂).1)| ≤
          2 * β + δ := fun b₁ b₂ ↦ by
      let ε : Fin (M + 1) → Bool := fun t ↦ if t = t₁ then b₁ else if t = t₂ then b₂ else false
      obtain ⟨f, hf, hfc⟩ := hreal ε
      have hf₁ : |f (x t₁) - (if b₁ then (s t₁).2 else (s t₁).1)| ≤ β := by
        simpa [ε] using hfc t₁
      have hf₂ : |f (x t₂) - (if b₂ then (s t₂).2 else (s t₂).1)| ≤ β := by
        have hne21 : t₂ ≠ t₁ := Ne.symm hne
        simpa [ε, hne21] using hfc t₂
      have hlip : |f (x t₁) - f (x t₂)| ≤ δ := by
        have h1 := hf.1.dist_le_mul (x t₁) (x t₂)
        rw [NNReal.coe_one, one_mul, Real.dist_eq, Subtype.dist_eq, Real.dist_eq] at h1
        exact h1.trans hdist
      have tri1 := abs_sub_le (if b₁ then (s t₁).2 else (s t₁).1) (f (x t₁))
        (if b₂ then (s t₂).2 else (s t₂).1)
      have tri2 := abs_sub_le (f (x t₁)) (f (x t₂)) (if b₂ then (s t₂).2 else (s t₂).1)
      rw [abs_sub_comm (if b₁ then (s t₁).2 else (s t₁).1) (f (x t₁))] at tri1
      linarith
    have h_hi1_lo2 :
        max (s t₁).1 (s t₁).2 - min (s t₂).1 (s t₂).2 ≤ 2 * β + δ := by
      have hp := hpair (decide ((s t₁).1 ≤ (s t₁).2)) (decide ((s t₂).2 < (s t₂).1))
      have h1 : (if decide ((s t₁).1 ≤ (s t₁).2) then (s t₁).2 else (s t₁).1) =
          max (s t₁).1 (s t₁).2 := by
        by_cases h : (s t₁).1 ≤ (s t₁).2
        · simp [h]
        · simp [h, max_eq_left (le_of_not_ge h)]
      have h2 : (if decide ((s t₂).2 < (s t₂).1) then (s t₂).2 else (s t₂).1) =
          min (s t₂).1 (s t₂).2 := by
        by_cases h : (s t₂).2 < (s t₂).1
        · simp [h, min_eq_right h.le]
        · simp [h, min_eq_left (le_of_not_gt h)]
      rw [h1, h2] at hp
      exact (le_abs_self _).trans hp
    have h_hi2_lo1 :
        max (s t₂).1 (s t₂).2 - min (s t₁).1 (s t₁).2 ≤ 2 * β + δ := by
      have hp := hpair (decide ((s t₁).2 < (s t₁).1)) (decide ((s t₂).1 ≤ (s t₂).2))
      have h1 : (if decide ((s t₁).2 < (s t₁).1) then (s t₁).2 else (s t₁).1) =
          min (s t₁).1 (s t₁).2 := by
        by_cases h : (s t₁).2 < (s t₁).1
        · simp [h, min_eq_right h.le]
        · simp [h, min_eq_left (le_of_not_gt h)]
      have h2 : (if decide ((s t₂).1 ≤ (s t₂).2) then (s t₂).2 else (s t₂).1) =
          max (s t₂).1 (s t₂).2 := by
        by_cases h : (s t₂).1 ≤ (s t₂).2
        · simp [h]
        · simp [h, max_eq_left (le_of_not_ge h)]
      rw [h1, h2, abs_sub_comm] at hp
      exact (le_abs_self _).trans hp
    have hg1 : α ≤ max (s t₁).1 (s t₁).2 - min (s t₁).1 (s t₁).2 := by
      have hs1 := hsα t₁
      rcases le_total (s t₁).1 (s t₁).2 with h | h
      · rw [max_eq_right h, min_eq_left h]
        rwa [abs_of_nonneg (sub_nonneg.mpr h)] at hs1
      · rw [max_eq_left h, min_eq_right h]
        rwa [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)] at hs1
    have hg2 : α ≤ max (s t₂).1 (s t₂).2 - min (s t₂).1 (s t₂).2 := by
      have hs2 := hsα t₂
      rcases le_total (s t₂).1 (s t₂).2 with h | h
      · rw [max_eq_right h, min_eq_left h]
        rwa [abs_of_nonneg (sub_nonneg.mpr h)] at hs2
      · rw [max_eq_left h, min_eq_right h]
        rwa [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)] at hs2
    have hδ_eq : δ = (α - 2 * β) / 4 := rfl
    linarith
  have hcard := Fintype.card_le_of_injective (disc ∘ x) hinj
  simp only [Fintype.card_fin] at hcard
  omega

/-- Explicit `ℕ` upper bound on `seqRealGappedDim` for `unitIntervalLipClass` whenever
`2 * β < α`. -/
lemma unitIntervalLipClass_seqRealGappedDim_le {α β : ℝ} (h2β : 2 * β < α) :
    ∃ D : ℕ, seqRealGappedDim (fun a b ↦ |a - b|) unitIntervalLipClass α β ≤ D := by
  let δ : ℝ := (α - 2 * β) / 4
  have hδ : 0 < δ := by dsimp [δ]; linarith
  obtain ⟨M, _, disc, hdisc_close⟩ := unitInterval_disc hδ
  let K : ℕ := Nat.ceil (2 / δ) + 1
  have hK_pos : 0 < K := Nat.succ_pos _
  have hwidth : ∀ {d : ℕ} (T : MistakeTree (Set.Icc (0 : ℝ) 1) d)
      (S : Set (Set.Icc (0 : ℝ) 1 → ℝ)) (lo hi : Fin M → ℝ),
      S ⊆ unitIntervalLipClass →
      (∀ f ∈ S, ∀ j : Fin M, (∃ t : Set.Icc (0 : ℝ) 1, disc t = j) →
        ∃ t : Set.Icc (0 : ℝ) 1, disc t = j ∧ lo j ≤ f t ∧ f t ≤ hi j) →
      (∀ j : Fin M, lo j ≤ hi j) →
      ∀ c : Fin M → ℕ, (∀ j, hi j - lo j ≤ (c j : ℝ) * δ) →
      SeqRealGappedShatters (fun a b ↦ |a - b|) S α β T → d ≤ ∑ j : Fin M, c j := by
    intro d T
    induction T with
    | leaf =>
      intro _ _ _ _ _ _ _ _ _
      exact Nat.zero_le _
    | node x₀ tL tR ihL ihR =>
      intro S lo hi hSsub hbox hlohi c hc hshat
      obtain ⟨s₀, _, hs₀α, hL, hR⟩ := seqRealGappedShatters_node.mp hshat
      let j₀ : Fin M := disc x₀
      let sLo : ℝ := min s₀.1 s₀.2
      let sHi : ℝ := max s₀.1 s₀.2
      have hs_gap : α ≤ sHi - sLo := by
        dsimp [sHi, sLo]; rcases le_total s₀.1 s₀.2 with h | h
        · rw [max_eq_right h, min_eq_left h]
          simpa [abs_of_nonneg (sub_nonneg.mpr h)] using hs₀α
        · rw [max_eq_left h, min_eq_right h]
          simpa [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)] using hs₀α
      let SLo : Set (Set.Icc (0 : ℝ) 1 → ℝ) := {f ∈ S | |f x₀ - sLo| ≤ β}
      let SHi : Set (Set.Icc (0 : ℝ) 1 → ℝ) := {f ∈ S | |f x₀ - sHi| ≤ β}
      have hSLo_sub : SLo ⊆ S := fun _ hf ↦ hf.1
      have hSHi_sub : SHi ⊆ S := fun _ hf ↦ hf.1
      have hSLo_shat : SeqRealGappedShatters (fun a b ↦ |a - b|) SLo α β
          (if s₀.1 ≤ s₀.2 then tL else tR) := by
        by_cases h : s₀.1 ≤ s₀.2
        · simpa [SLo, sLo, min_eq_left h, h] using hL
        · have hle : s₀.2 ≤ s₀.1 := le_of_not_ge h
          simpa [SLo, sLo, min_eq_right hle, h] using hR
      have hSHi_shat : SeqRealGappedShatters (fun a b ↦ |a - b|) SHi α β
          (if s₀.1 ≤ s₀.2 then tR else tL) := by
        by_cases h : s₀.1 ≤ s₀.2
        · simpa [SHi, sHi, max_eq_right h, h] using hR
        · have hle : s₀.2 ≤ s₀.1 := le_of_not_ge h
          simpa [SHi, sHi, max_eq_left hle, h] using hL
      have hSLo_ne : SLo.Nonempty := hSLo_shat.nonempty
      have hSHi_ne : SHi.Nonempty := hSHi_shat.nonempty
      have hLo_bound : ∀ f ∈ SLo, f x₀ ≤ sLo + β := fun f hf ↦ by
        linarith [(abs_le.mp hf.2).2]
      have hHi_bound : ∀ f ∈ SHi, sHi - β ≤ f x₀ := fun f hf ↦ by
        linarith [(abs_le.mp hf.2).1]
      have hj₀_inh : ∃ t : Set.Icc (0 : ℝ) 1, disc t = j₀ := ⟨x₀, rfl⟩
      have hbox_on_Lo : ∀ f ∈ SLo, ∀ j : Fin M, (∃ t, disc t = j) →
          ∃ t, disc t = j ∧ lo j ≤ f t ∧
            f t ≤ (if j = j₀ then min (hi j) (sLo + β + δ) else hi j) := by
        intro f hf j hj_inh
        by_cases hj : j = j₀
        · subst hj
          obtain ⟨t₀, ht₀_disc, ht₀_lo, ht₀_hi⟩ := hbox f (hSLo_sub hf) j₀ hj_inh
          have hlip := (hSsub (hSLo_sub hf)).1.dist_le_mul t₀ x₀
          rw [NNReal.coe_one, one_mul, Real.dist_eq, Subtype.dist_eq, Real.dist_eq] at hlip
          have hdist : |t₀.val - x₀.val| ≤ δ := hdisc_close t₀ x₀ ht₀_disc
          have hft : f t₀ ≤ sLo + β + δ := by
            have := (abs_le.mp (hlip.trans hdist)).2
            linarith [hLo_bound f hf]
          exact ⟨t₀, ht₀_disc, ht₀_lo, by simp only [↓reduceIte]; exact le_min ht₀_hi hft⟩
        · obtain ⟨t₀, ht₀_disc, ht₀_lo, ht₀_hi⟩ := hbox f (hSLo_sub hf) j hj_inh
          exact ⟨t₀, ht₀_disc, ht₀_lo, by simp [hj, ht₀_hi]⟩
      have hbox_on_Hi : ∀ f ∈ SHi, ∀ j : Fin M, (∃ t, disc t = j) →
          ∃ t, disc t = j ∧
            (if j = j₀ then max (lo j) (sHi - β - δ) else lo j) ≤ f t ∧ f t ≤ hi j := by
        intro f hf j hj_inh
        by_cases hj : j = j₀
        · subst hj
          obtain ⟨t₀, ht₀_disc, ht₀_lo, ht₀_hi⟩ := hbox f (hSHi_sub hf) j₀ hj_inh
          have hlip := (hSsub (hSHi_sub hf)).1.dist_le_mul x₀ t₀
          rw [NNReal.coe_one, one_mul, Real.dist_eq, Subtype.dist_eq, Real.dist_eq] at hlip
          have hdist : |x₀.val - t₀.val| ≤ δ := hdisc_close x₀ t₀ ht₀_disc.symm
          have hft : sHi - β - δ ≤ f t₀ := by
            have := (abs_le.mp (hlip.trans hdist)).2
            linarith [hHi_bound f hf]
          exact ⟨t₀, ht₀_disc, by simp only [↓reduceIte]; exact max_le ht₀_lo hft, ht₀_hi⟩
        · obtain ⟨t₀, ht₀_disc, ht₀_lo, ht₀_hi⟩ := hbox f (hSHi_sub hf) j hj_inh
          exact ⟨t₀, ht₀_disc, by simp [hj, ht₀_lo], ht₀_hi⟩
      have hlo_le_hi0 : lo j₀ ≤ sLo + β + δ := by
        obtain ⟨f, hf⟩ := hSLo_ne
        obtain ⟨t₀, ht₀_disc, ht₀_lo, _⟩ := hbox f (hSLo_sub hf) j₀ hj₀_inh
        have hlip := (hSsub (hSLo_sub hf)).1.dist_le_mul t₀ x₀
        rw [NNReal.coe_one, one_mul, Real.dist_eq, Subtype.dist_eq, Real.dist_eq] at hlip
        have hdist : |t₀.val - x₀.val| ≤ δ := hdisc_close t₀ x₀ ht₀_disc
        have := (abs_le.mp (hlip.trans hdist)).2
        linarith [hLo_bound f hf]
      have hhi_ge_lo0 : sHi - β - δ ≤ hi j₀ := by
        obtain ⟨f, hf⟩ := hSHi_ne
        obtain ⟨t₀, ht₀_disc, _, ht₀_hi⟩ := hbox f (hSHi_sub hf) j₀ hj₀_inh
        have hlip := (hSsub (hSHi_sub hf)).1.dist_le_mul x₀ t₀
        rw [NNReal.coe_one, one_mul, Real.dist_eq, Subtype.dist_eq, Real.dist_eq] at hlip
        have hdist : |x₀.val - t₀.val| ≤ δ := hdisc_close x₀ t₀ ht₀_disc.symm
        have := (abs_le.mp (hlip.trans hdist)).2
        linarith [hHi_bound f hf]
      have hδ_eq : δ = (α - 2 * β) / 4 := rfl
      have hc0_pos : 1 ≤ c j₀ := by
        by_contra! hc0
        have hc0_eq : c j₀ = 0 := by omega
        have hdiff0 := hc j₀
        rw [hc0_eq, Nat.cast_zero, zero_mul] at hdiff0
        linarith [hlo_le_hi0, hhi_ge_lo0, hs_gap, h2β, hδ_eq]
      have hbranch_shrink :
          (min (hi j₀) (sLo + β + δ) - lo j₀ ≤ ((c j₀ - 1 : ℕ) : ℝ) * δ) ∨
          (hi j₀ - max (lo j₀) (sHi - β - δ) ≤ ((c j₀ - 1 : ℕ) : ℝ) * δ) := by
        by_cases h1 : sLo + β + δ ≤ hi j₀ - δ
        · left
          rw [Nat.cast_sub hc0_pos, Nat.cast_one]
          have hle := min_le_right (hi j₀) (sLo + β + δ)
          linarith [hc j₀]
        · right
          rw [Nat.cast_sub hc0_pos, Nat.cast_one]
          have hle := le_max_right (lo j₀) (sHi - β - δ)
          have h3 : hi j₀ - (sHi - β - δ) ≤ hi j₀ - lo j₀ - δ := by
            linarith [hlo_le_hi0, hs_gap, h2β, hδ_eq]
          linarith [hc j₀]
      let c' : Fin M → ℕ := fun j ↦ if j = j₀ then c j₀ - 1 else c j
      have hsum_c' : ∑ j : Fin M, c' j + 1 = ∑ j : Fin M, c j := by
        rw [← Finset.add_sum_erase Finset.univ c' (Finset.mem_univ j₀),
          ← Finset.add_sum_erase Finset.univ c (Finset.mem_univ j₀)]
        have hrest : ∑ j ∈ Finset.univ.erase j₀, c' j =
            ∑ j ∈ Finset.univ.erase j₀, c j :=
          Finset.sum_congr rfl fun j hj ↦ by simp [c', Finset.ne_of_mem_erase hj]
        rw [hrest]
        have hc'0 : c' j₀ = c j₀ - 1 := by simp [c']
        rw [hc'0]; omega
      rcases hbranch_shrink with hsh_Lo | hsh_Hi
      · let hi' : Fin M → ℝ := fun j ↦ if j = j₀ then min (hi j) (sLo + β + δ) else hi j
        have hlohi' : ∀ j, lo j ≤ hi' j := fun j ↦ by
          dsimp [hi']; split_ifs with hj
          · subst hj; exact le_min (hlohi j₀) hlo_le_hi0
          · exact hlohi j
        have hc'_bound : ∀ j, hi' j - lo j ≤ (c' j : ℝ) * δ := fun j ↦ by
          dsimp [hi', c']; split_ifs with hj
          · subst hj; exact hsh_Lo
          · exact hc j
        have ih_rec :=
          if hord : s₀.1 ≤ s₀.2 then
            ihL SLo lo hi' (hSLo_sub.trans hSsub) hbox_on_Lo hlohi' c' hc'_bound
              (by simpa [hord] using hSLo_shat)
          else
            ihR SLo lo hi' (hSLo_sub.trans hSsub) hbox_on_Lo hlohi' c' hc'_bound
              (by simpa [hord] using hSLo_shat)
        omega
      · let lo' : Fin M → ℝ := fun j ↦ if j = j₀ then max (lo j) (sHi - β - δ) else lo j
        have hlohi' : ∀ j, lo' j ≤ hi j := fun j ↦ by
          dsimp [lo']; split_ifs with hj
          · subst hj; exact max_le (hlohi j₀) hhi_ge_lo0
          · exact hlohi j
        have hc'_bound : ∀ j, hi j - lo' j ≤ (c' j : ℝ) * δ := fun j ↦ by
          dsimp [lo', c']; split_ifs with hj
          · subst hj; exact hsh_Hi
          · exact hc j
        have ih_rec :=
          if hord : s₀.1 ≤ s₀.2 then
            ihR SHi lo' hi (hSHi_sub.trans hSsub) hbox_on_Hi hlohi' c' hc'_bound
              (by simpa [hord] using hSHi_shat)
          else
            ihL SHi lo' hi (hSHi_sub.trans hSsub) hbox_on_Hi hlohi' c' hc'_bound
              (by simpa [hord] using hSHi_shat)
        omega
  let D : ℕ := M * K
  refine ⟨D, seqRealGappedDim_le_nat_iff.mpr ?_⟩
  rw [hasSeqRealGappedDimGe_iff]
  rintro ⟨x, hx⟩
  have hK_bound : (1 : ℝ) - (-1) ≤ (K : ℝ) * δ := by
    have h1 : 2 / δ ≤ (K : ℝ) := (Nat.le_ceil (2 / δ)).trans (by exact_mod_cast Nat.le_succ _)
    have h2 := (div_le_iff₀ hδ).mp h1
    linarith
  have hle := hwidth x unitIntervalLipClass (fun _ ↦ -1) (fun _ ↦ 1) Set.Subset.rfl
    (fun f hf j ⟨t, ht⟩ ↦ ⟨t, ht, (hf.2 t).1, (hf.2 t).2⟩) (fun _ ↦ by norm_num)
    (fun _ ↦ K) (fun _ ↦ hK_bound) hx
  have hsum : ∑ _j : Fin M, K = D := by simp [D]
  omega

end LipShattering

end Papers.arxiv_2509_20618
