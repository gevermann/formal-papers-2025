module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Byeonguk Kang, Hwi Kim, Hee-Kap Ahn,
   "Guarding Terrains with Guards on a Line", arXiv:2505.02373,
   https://arxiv.org/abs/2505.02373. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2505_02373.ATCTwoIntervals

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.IntermediateValue

/-!
# Quadratic Threshold Solver and Linear Peak Scanners for Two-Guard ATC

This file provides the algebraic and algorithmic building blocks used in **Theorem 1**
(`thm:ATC_two`, `main.tex:697-715`) and **Lemma 15** (`lem:ATC_even.first_interval`,
`main.tex:870-882`):

## Main definitions

- `Papers.arxiv_2505_02373.quadEval`, `quadRoots`, `midRight`, `quadThreshold`: exact $O(1)$
  threshold solver for a monotone-sign quadratic $A h^2 + B h + C \ge 0$ on `(lo, hi)`.
- `Papers.arxiv_2505_02373.Terrain.shadowDenomLine`, `shadowNumerLine`, `edgeCoverThreshold`:
  exact affine numerator/denominator formulas for shadow-ray edge intersections and $O(1)$ per-edge
  coverage threshold.
- `Papers.arxiv_2505_02373.Terrain.scanLeftPeaksAuxM`, `scanRightPeaksAuxM`: $O(n)$ prefix/suffix
  visibility peak scanners (Daescu et al. 2019 Lemma 8).
- `Papers.arxiv_2505_02373.Terrain.scanTwoEdgeThresholdsM`, `listMaxWithTopM`: linear-time edge
  threshold aggregator.

## Main results

- `Papers.arxiv_2505_02373.quadThreshold_spec`: exactness of `quadThreshold`.
- `Papers.arxiv_2505_02373.Terrain.left_shadow_iff_denom_numer`,
  `right_shadow_iff_denom_numer`: exact algebraic equivalence for shadow-ray visibility.
- `Papers.arxiv_2505_02373.Terrain.scanLeftPeaksAuxM_spec`, `scanRightPeaksAuxM_spec`: exactness
  and $O(n)$ tick bounds for linear peak scanning.
-/

public section

namespace Papers.arxiv_2505_02373

open Cslib.Algorithms.Lean Cslib.Algorithms.Lean.TimeM

/-! ### Exact $O(1)$ threshold solver for a monotone-sign quadratic on `(lo, hi)` -/

/-- Evaluate quadratic polynomial $A h^2 + B h + C$. -/
def quadEval (A B C h : ℝ) : ℝ := A * h ^ 2 + B * h + C

/-- Definitional formula for `quadEval`. -/
theorem quadEval_eq (A B C h : ℝ) : quadEval A B C h = A * h ^ 2 + B * h + C := by rfl

/-- Explicit list of real roots (at most 2) of $A h^2 + B h + C = 0$ when `(A, B) ≠ (0, 0)`. -/
noncomputable def quadRoots (A B C : ℝ) : List ℝ :=
  if A = 0 then
    if B = 0 then [] else [-C / B]
  else
    let disc := B ^ 2 - 4 * A * C
    if disc < 0 then []
    else
      let r1 := (-B - Real.sqrt disc) / (2 * A)
      let r2 := (-B + Real.sqrt disc) / (2 * A)
      if r1 ≤ r2 then [r1, r2] else [r2, r1]

private lemma quadRoots_complete {A B C h : ℝ} (h0 : quadEval A B C h = 0)
    (hne : A ≠ 0 ∨ B ≠ 0) : h ∈ quadRoots A B C := by
  unfold quadRoots
  by_cases hA : A = 0
  · simp only [hA, ↓reduceIte]
    have hB : B ≠ 0 := hne.resolve_left (not_not.mpr hA)
    simp only [hB, ↓reduceIte, List.mem_singleton]
    unfold quadEval at h0
    rw [hA] at h0
    have hBh : B * h = -C := by linarith
    exact eq_div_of_mul_eq hB (by linarith)
  · simp only [hA, ↓reduceIte]
    have hsq : (2 * A * h + B) ^ 2 = B ^ 2 - 4 * A * C := by
      unfold quadEval at h0; linear_combination 4 * A * h0
    have hdisc : 0 ≤ B ^ 2 - 4 * A * C := hsq ▸ sq_nonneg _
    simp only [not_lt.mpr hdisc, ↓reduceIte]
    set s := Real.sqrt (B ^ 2 - 4 * A * C)
    have hs2 : s ^ 2 = B ^ 2 - 4 * A * C := Real.sq_sqrt hdisc
    have hfac : (2 * A * h + B - s) * (2 * A * h + B + s) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with hm | hp
    · have hh : h = (-B + s) / (2 * A) := by
        have h2A : 2 * A ≠ 0 := mul_ne_zero two_ne_zero hA
        exact eq_div_of_mul_eq h2A (by linarith)
      split_ifs <;> simp [hh]
    · have hh : h = (-B - s) / (2 * A) := by
        have h2A : 2 * A ≠ 0 := mul_ne_zero two_ne_zero hA
        exact eq_div_of_mul_eq h2A (by linarith)
      split_ifs <;> simp [hh]

private lemma quadRoots_sound {A B C r : ℝ} (hr : r ∈ quadRoots A B C) :
    quadEval A B C r = 0 := by
  unfold quadRoots at hr
  by_cases hA : A = 0
  · simp only [hA, ↓reduceIte] at hr
    by_cases hB : B = 0
    · simp [hB] at hr
    · simp only [hB, ↓reduceIte, List.mem_singleton] at hr
      rw [hr, quadEval, hA]
      field_simp [hB]
      ring
  · simp only [hA, ↓reduceIte] at hr
    by_cases hdisc : B ^ 2 - 4 * A * C < 0
    · simp [hdisc] at hr
    · simp only [hdisc, ↓reduceIte] at hr
      have hge : 0 ≤ B ^ 2 - 4 * A * C := not_lt.mp hdisc
      have hs2 : (Real.sqrt (B ^ 2 - 4 * A * C)) ^ 2 = B ^ 2 - 4 * A * C := Real.sq_sqrt hge
      have h2A : 2 * A ≠ 0 := mul_ne_zero two_ne_zero hA
      have hr_cases : r = (-B - Real.sqrt (B ^ 2 - 4 * A * C)) / (2 * A) ∨
          r = (-B + Real.sqrt (B ^ 2 - 4 * A * C)) / (2 * A) := by
        split_ifs at hr <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        · exact hr
        · exact hr.symm
      rcases hr_cases with rfl | rfl
      · set s := Real.sqrt (B ^ 2 - 4 * A * C)
        unfold quadEval; field_simp [h2A]; linear_combination hs2
      · set s := Real.sqrt (B ^ 2 - 4 * A * C)
        unfold quadEval; field_simp [h2A]; linear_combination hs2

/-- Pick a test point strictly between `a` and `hi` (`a < midRight a hi < hi`). -/
noncomputable def midRight (a : ℝ) (hi : WithTop ℝ) : ℝ :=
  match hi with
  | ⊤ => a + 1
  | (b : ℝ) => (a + b) / 2

/-- `midRight a hi` lies strictly between `a` and `hi` whenever `a < hi`. -/
theorem midRight_spec {a : ℝ} {hi : WithTop ℝ} (hlt : (a : WithTop ℝ) < hi) :
    a < midRight a hi ∧ (midRight a hi : WithTop ℝ) < hi := by
  cases hi with
  | top =>
    simp only [midRight, WithTop.coe_lt_top, and_true]; linarith
  | coe b =>
    have hab : a < b := WithTop.coe_lt_coe.mp hlt
    simp only [midRight, WithTop.coe_lt_coe]
    constructor <;> linarith

/-- Exact $O(1)$ threshold `h_e ∈ [lo, hi]` for a quadratic `quadEval A B C` whose nonnegativity
set is upward-closed on `(lo, hi)`. -/
noncomputable def quadThreshold (A B C lo : ℝ) (hi : WithTop ℝ) : WithTop ℝ :=
  let rs := (quadRoots A B C).filter (fun r => decide (lo < r ∧ (r : WithTop ℝ) < hi))
  match rs with
  | [] =>
    if 0 ≤ quadEval A B C (midRight lo hi) then (lo : WithTop ℝ) else hi
  | [r] =>
    if 0 ≤ quadEval A B C ((lo + r) / 2) then (lo : WithTop ℝ)
    else if 0 ≤ quadEval A B C (midRight r hi) then (r : WithTop ℝ)
    else hi
  | r1 :: r2 :: _ =>
    if 0 ≤ quadEval A B C ((lo + r1) / 2) then (lo : WithTop ℝ)
    else if r1 < r2 ∧ 0 ≤ quadEval A B C ((r1 + r2) / 2) then (r1 : WithTop ℝ)
    else if 0 ≤ quadEval A B C (midRight r2 hi) then (r2 : WithTop ℝ)
    else hi

/-- Exact characterization of `quadThreshold`: when `quadEval A B C` is upward-closed in sign
(`0 ≤ Q(h₁) → h₁ ≤ h₂ → 0 ≤ Q(h₂)`) on `(lo, hi)` (`lo < hi`), we have
`lo ≤ quadThreshold A B C lo hi ≤ hi` and for all `h ∈ (lo, hi)`,
`0 ≤ quadEval A B C h ↔ quadThreshold A B C lo hi ≤ (h : WithTop ℝ)`. -/
theorem quadThreshold_spec {A B C lo : ℝ} {hi : WithTop ℝ} (hlohi : (lo : WithTop ℝ) < hi)
    (hmono : ∀ h₁ h₂ : ℝ, lo < h₁ → h₁ ≤ h₂ → (h₂ : WithTop ℝ) < hi →
      0 ≤ quadEval A B C h₁ → 0 ≤ quadEval A B C h₂) :
    (lo : WithTop ℝ) ≤ quadThreshold A B C lo hi ∧
    quadThreshold A B C lo hi ≤ hi ∧
    ∀ h : ℝ, lo < h → (h : WithTop ℝ) < hi →
      (0 ≤ quadEval A B C h ↔ quadThreshold A B C lo hi ≤ (h : WithTop ℝ)) := by
  have hcont : Continuous (quadEval A B C) := by
    change Continuous (fun h : ℝ => A * h ^ 2 + B * h + C)
    exact ((continuous_const.mul (continuous_pow 2)).add
      (continuous_const.mul continuous_id)).add continuous_const
  have no_sign_change : ∀ (a : ℝ) (b : WithTop ℝ),
      (∀ r ∈ quadRoots A B C, r ≤ a ∨ b ≤ (r : WithTop ℝ)) →
      ∀ x y : ℝ, a < x → (x : WithTop ℝ) < b → a < y → (y : WithTop ℝ) < b →
        0 ≤ quadEval A B C x → 0 ≤ quadEval A B C y := by
    intro a b hno x y hax hxb hay hyb hqx
    by_contra hlt
    have hqy : quadEval A B C y < 0 := not_le.mp hlt
    have hne : A ≠ 0 ∨ B ≠ 0 := by
      by_contra hab
      push Not at hab
      unfold quadEval at hqx hqy
      rw [hab.1, hab.2] at hqx hqy
      linarith
    rcases le_or_gt x y with hxy | hyx
    · obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc' hxy hcont.continuousOn
        (show (0 : ℝ) ∈ Set.Icc (quadEval A B C y) (quadEval A B C x) from ⟨hqy.le, hqx⟩)
      rcases hno c (quadRoots_complete hc0 hne) with hle | hge
      · linarith [hc.1]
      · exact ((WithTop.coe_le_coe.mpr hc.2).trans_lt hyb).not_ge hge
    · obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc hyx.le hcont.continuousOn
        (show (0 : ℝ) ∈ Set.Icc (quadEval A B C y) (quadEval A B C x) from ⟨hqy.le, hqx⟩)
      rcases hno c (quadRoots_complete hc0 hne) with hle | hge
      · linarith [hc.1]
      · exact ((WithTop.coe_le_coe.mpr hc.2).trans_lt hxb).not_ge hge
  unfold quadThreshold
  dsimp only
  set rs := (quadRoots A B C).filter (fun r => decide (lo < r ∧ (r : WithTop ℝ) < hi))
  have hrs_sorted : rs.Pairwise (· ≤ ·) := by
    apply List.Pairwise.filter
    unfold quadRoots
    by_cases hA : A = 0
    · simp only [hA, ↓reduceIte]
      by_cases hB : B = 0
      · simp [hB]
      · simp [hB]
    · simp only [hA, ↓reduceIte]
      by_cases hdisc : B ^ 2 - 4 * A * C < 0
      · simp [hdisc]
      · simp only [hdisc, ↓reduceIte]
        by_cases hle : (-B - Real.sqrt (B ^ 2 - 4 * A * C)) / (2 * A) ≤
            (-B + Real.sqrt (B ^ 2 - 4 * A * C)) / (2 * A)
        · simp [hle]
        · simp [hle, le_of_not_ge hle]
  have hrs_len : rs.length ≤ 2 := by
    refine (List.length_filter_le _ _).trans ?_
    unfold quadRoots
    by_cases hA : A = 0
    · simp only [hA, ↓reduceIte]; split_ifs <;> simp
    · simp only [hA, ↓reduceIte]
      by_cases hdisc : B ^ 2 - 4 * A * C < 0
      · simp [hdisc]
      · simp only [hdisc, ↓reduceIte]; split_ifs <;> simp
  have hrs_mem : ∀ r, r ∈ rs ↔ r ∈ quadRoots A B C ∧ lo < r ∧ (r : WithTop ℝ) < hi := by
    intro r; simp [rs]
  cases hrs : rs with
  | nil =>
    have hno : ∀ r ∈ quadRoots A B C, r ≤ lo ∨ hi ≤ (r : WithTop ℝ) := by
      intro r hr
      by_contra hboth
      push Not at hboth
      have : r ∈ rs := (hrs_mem r).mpr ⟨hr, hboth.1, hboth.2⟩
      rw [hrs] at this; cases this
    have ⟨hm1, hm2⟩ := midRight_spec hlohi
    split_ifs with hq
    · refine ⟨le_rfl, hlohi.le, fun h h1 h2 => ?_⟩
      simp only [WithTop.coe_le_coe, h1.le, iff_true]
      exact no_sign_change lo hi hno (midRight lo hi) h hm1 hm2 h1 h2 hq
    · refine ⟨hlohi.le, le_rfl, fun h h1 h2 => ?_⟩
      have hnot : ¬ hi ≤ (h : WithTop ℝ) := h2.not_ge
      simp only [hnot, iff_false]
      intro hqh
      exact hq (no_sign_change lo hi hno h (midRight lo hi) h1 h2 hm1 hm2 hqh)
  | cons r1 tail =>
    have hr1_mem : r1 ∈ quadRoots A B C ∧ lo < r1 ∧ (r1 : WithTop ℝ) < hi :=
      (hrs_mem r1).mp (hrs ▸ List.mem_cons_self)
    cases htail : tail with
    | nil =>
      have hnoL : ∀ r ∈ quadRoots A B C, r ≤ lo ∨ (r1 : WithTop ℝ) ≤ (r : WithTop ℝ) := by
        intro r hr
        by_contra hboth; push Not at hboth
        have : r ∈ rs := (hrs_mem r).mpr ⟨hr, hboth.1, hboth.2.trans hr1_mem.2.2⟩
        rw [hrs, htail] at this
        rcases List.mem_singleton.mp this with rfl
        exact (lt_irrefl _ hboth.2)
      have hnoR : ∀ r ∈ quadRoots A B C, r ≤ r1 ∨ hi ≤ (r : WithTop ℝ) := by
        intro r hr
        by_contra hboth; push Not at hboth
        have : r ∈ rs := (hrs_mem r).mpr ⟨hr, hr1_mem.2.1.trans hboth.1, hboth.2⟩
        rw [hrs, htail] at this
        rcases List.mem_singleton.mp this with rfl
        exact (lt_irrefl _ hboth.1)
      have hmidL1 : lo < (lo + r1) / 2 := by linarith [hr1_mem.2.1]
      have hmidL2 : (((lo + r1) / 2 : ℝ) : WithTop ℝ) < (r1 : WithTop ℝ) :=
        WithTop.coe_lt_coe.mpr (by linarith [hr1_mem.2.1])
      have ⟨hmidR1, hmidR2⟩ := midRight_spec hr1_mem.2.2
      dsimp only
      split_ifs with hqL hqR
      · refine ⟨le_rfl, hlohi.le, fun h h1 h2 => ?_⟩
        simp only [WithTop.coe_le_coe, h1.le, iff_true]
        rcases lt_or_ge h r1 with hlt | hge
        · exact no_sign_change lo r1 hnoL _ h hmidL1 hmidL2 h1 (WithTop.coe_lt_coe.mpr hlt) hqL
        · exact hmono ((lo + r1) / 2) h hmidL1 (by linarith) h2 hqL
      · refine ⟨WithTop.coe_le_coe.mpr hr1_mem.2.1.le, hr1_mem.2.2.le, fun h h1 h2 => ?_⟩
        rw [WithTop.coe_le_coe]
        constructor
        · intro hqh
          by_contra hlt
          have hhr1 : h < r1 := not_le.mp hlt
          exact hqL (no_sign_change lo r1 hnoL h _ h1 (WithTop.coe_lt_coe.mpr hhr1)
            hmidL1 hmidL2 hqh)
        · intro hge
          rcases hge.eq_or_lt with rfl | hgt
          · rw [quadRoots_sound hr1_mem.1]
          · exact no_sign_change r1 hi hnoR _ h hmidR1 hmidR2 hgt h2 hqR
      · refine ⟨hlohi.le, le_rfl, fun h h1 h2 => ?_⟩
        simp only [h2.not_ge, iff_false]
        intro hqh
        rcases lt_or_ge h r1 with hlt | hge
        · exact hqL (no_sign_change lo r1 hnoL h _ h1 (WithTop.coe_lt_coe.mpr hlt)
            hmidL1 hmidL2 hqh)
        · rcases hge.eq_or_lt with rfl | hgt
          · exact hqR (hmono r1 (midRight r1 hi) h1 hmidR1.le hmidR2 hqh)
          · exact hqR (no_sign_change r1 hi hnoR h (midRight r1 hi) hgt h2 hmidR1 hmidR2 hqh)
    | cons r2 tail2 =>
      have htail2_nil : tail2 = [] := by
        rw [hrs, htail] at hrs_len
        simp only [List.length_cons] at hrs_len
        exact List.eq_nil_of_length_eq_zero (by omega)
      have hr2_mem : r2 ∈ quadRoots A B C ∧ lo < r2 ∧ (r2 : WithTop ℝ) < hi :=
        (hrs_mem r2).mp (hrs ▸ htail ▸ List.mem_cons_of_mem r1 List.mem_cons_self)
      have hr12 : r1 ≤ r2 := by
        rw [hrs, htail] at hrs_sorted
        exact (List.pairwise_cons.mp hrs_sorted).1 r2 List.mem_cons_self
      have hnoL : ∀ r ∈ quadRoots A B C, r ≤ lo ∨ (r1 : WithTop ℝ) ≤ (r : WithTop ℝ) := by
        intro r hr; by_contra hboth; push Not at hboth
        have : r ∈ rs := (hrs_mem r).mpr ⟨hr, hboth.1, hboth.2.trans hr1_mem.2.2⟩
        rw [hrs, htail, htail2_nil] at this
        simp only [List.mem_cons, List.not_mem_nil, or_false] at this
        rcases this with rfl | rfl
        · exact lt_irrefl _ hboth.2
        · exact (WithTop.coe_lt_coe.mp hboth.2).not_ge hr12
      have hnoM : ∀ r ∈ quadRoots A B C, r ≤ r1 ∨ (r2 : WithTop ℝ) ≤ (r : WithTop ℝ) := by
        intro r hr; by_contra hboth; push Not at hboth
        have : r ∈ rs := (hrs_mem r).mpr ⟨hr, hr1_mem.2.1.trans hboth.1, hboth.2.trans hr2_mem.2.2⟩
        rw [hrs, htail, htail2_nil] at this
        simp only [List.mem_cons, List.not_mem_nil, or_false] at this
        rcases this with rfl | rfl
        · exact lt_irrefl _ hboth.1
        · exact lt_irrefl _ hboth.2
      have hnoR : ∀ r ∈ quadRoots A B C, r ≤ r2 ∨ hi ≤ (r : WithTop ℝ) := by
        intro r hr; by_contra hboth; push Not at hboth
        have : r ∈ rs := (hrs_mem r).mpr ⟨hr, hr2_mem.2.1.trans hboth.1, hboth.2⟩
        rw [hrs, htail, htail2_nil] at this
        simp only [List.mem_cons, List.not_mem_nil, or_false] at this
        rcases this with rfl | rfl
        · exact hboth.1.not_ge hr12
        · exact lt_irrefl _ hboth.1
      have hmidL1 : lo < (lo + r1) / 2 := by linarith [hr1_mem.2.1]
      have hmidL2 : (((lo + r1) / 2 : ℝ) : WithTop ℝ) < (r1 : WithTop ℝ) :=
        WithTop.coe_lt_coe.mpr (by linarith [hr1_mem.2.1])
      have ⟨hmidR1, hmidR2⟩ := midRight_spec hr2_mem.2.2
      dsimp only
      split_ifs with hqL hqM hqR
      · refine ⟨le_rfl, hlohi.le, fun h h1 h2 => ?_⟩
        simp only [WithTop.coe_le_coe, h1.le, iff_true]
        rcases lt_or_ge h r1 with hlt | hge
        · exact no_sign_change lo r1 hnoL _ h hmidL1 hmidL2 h1 (WithTop.coe_lt_coe.mpr hlt) hqL
        · exact hmono ((lo + r1) / 2) h hmidL1 (by linarith) h2 hqL
      · refine ⟨WithTop.coe_le_coe.mpr hr1_mem.2.1.le, hr1_mem.2.2.le, fun h h1 h2 => ?_⟩
        rw [WithTop.coe_le_coe]
        constructor
        · intro hqh; by_contra hlt
          exact hqL (no_sign_change lo r1 hnoL h _ h1 (WithTop.coe_lt_coe.mpr (not_le.mp hlt))
            hmidL1 hmidL2 hqh)
        · intro hge
          rcases hge.eq_or_lt with rfl | hgt
          · rw [quadRoots_sound hr1_mem.1]
          · rcases lt_or_ge h r2 with hlt2 | hge2
            · exact no_sign_change r1 r2 hnoM ((r1 + r2) / 2) h (by linarith [hqM.1])
                (WithTop.coe_lt_coe.mpr (by linarith [hqM.1])) hgt
                (WithTop.coe_lt_coe.mpr hlt2) hqM.2
            · exact hmono ((r1 + r2) / 2) h (by linarith [hr1_mem.2.1, hqM.1]) (by linarith [hqM.1])
                h2 hqM.2
      · refine ⟨WithTop.coe_le_coe.mpr hr2_mem.2.1.le, hr2_mem.2.2.le, fun h h1 h2 => ?_⟩
        rw [WithTop.coe_le_coe]
        constructor
        · intro hqh; by_contra hlt
          have hhr2 : h < r2 := not_le.mp hlt
          rcases lt_or_ge h r1 with hlt1 | hge1
          · exact hqL (no_sign_change lo r1 hnoL h _ h1 (WithTop.coe_lt_coe.mpr hlt1)
              hmidL1 hmidL2 hqh)
          · have hr1_lt_r2 : r1 < r2 := hge1.trans_lt hhr2
            have hnotM : ¬ 0 ≤ quadEval A B C ((r1 + r2) / 2) := fun h => hqM ⟨hr1_lt_r2, h⟩
            rcases hge1.eq_or_lt with rfl | hgt1
            · exact hnotM (hmono r1 ((r1 + r2) / 2) hr1_mem.2.1 (by linarith)
                ((WithTop.coe_lt_coe.mpr (by linarith)).trans hr2_mem.2.2) hqh)
            · exact hnotM (no_sign_change r1 r2 hnoM h ((r1 + r2) / 2) hgt1
                (WithTop.coe_lt_coe.mpr hhr2) (by linarith)
                (WithTop.coe_lt_coe.mpr (by linarith)) hqh)
        · intro hge
          rcases hge.eq_or_lt with rfl | hgt
          · rw [quadRoots_sound hr2_mem.1]
          · exact no_sign_change r2 hi hnoR _ h hmidR1 hmidR2 hgt h2 hqR
      · refine ⟨hlohi.le, le_rfl, fun h h1 h2 => ?_⟩
        simp only [h2.not_ge, iff_false]
        intro hqh
        rcases lt_or_ge h r2 with hlt2 | hge2
        · rcases lt_or_ge h r1 with hlt1 | hge1
          · exact hqL (no_sign_change lo r1 hnoL h _ h1 (WithTop.coe_lt_coe.mpr hlt1)
              hmidL1 hmidL2 hqh)
          · have hr1_lt_r2 : r1 < r2 := hge1.trans_lt hlt2
            have hnotM : ¬ 0 ≤ quadEval A B C ((r1 + r2) / 2) := fun h => hqM ⟨hr1_lt_r2, h⟩
            rcases hge1.eq_or_lt with rfl | hgt1
            · exact hnotM (hmono r1 ((r1 + r2) / 2) hr1_mem.2.1 (by linarith)
                ((WithTop.coe_lt_coe.mpr (by linarith)).trans hr2_mem.2.2) hqh)
            · exact hnotM (no_sign_change r1 r2 hnoM h ((r1 + r2) / 2) hgt1
                (WithTop.coe_lt_coe.mpr hlt2) (by linarith)
                (WithTop.coe_lt_coe.mpr (by linarith)) hqh)
        · rcases hge2.eq_or_lt with rfl | hgt2
          · exact hqR (hmono r2 (midRight r2 hi) hr2_mem.2.1 hmidR1.le hmidR2 hqh)
          · exact hqR (no_sign_change r2 hi hnoR h (midRight r2 hi) hgt2 h2 hmidR1 hmidR2 hqh)

namespace Terrain

variable (T : Terrain)

/-! ### Exact per-edge quadratic threshold formula and linear peak scanners -/

/-- Exact affine denominator $D(h)$ for the intersection of ray $(u(h), v_p)$ with edge `e`. -/
noncomputable def shadowDenomLine (e : Fin T.numEdges) (uLine : AffineLine) (vp : ℝ × ℝ) :
    AffineLine :=
  let m := T.edgeSlope e
  ⟨1 - m * uLine.a, m * (vp.1 - uLine.b) - vp.2⟩

/-- Exact affine numerator $N(h)$ for the intersection of ray $(u(h), v_p)$ with edge `e`. -/
noncomputable def shadowNumerLine (e : Fin T.numEdges) (uLine : AffineLine) (vp : ℝ × ℝ) :
    AffineLine :=
  let m := T.edgeSlope e
  let b := (T.leftVert e).2 - m * (T.leftVert e).1
  ⟨vp.1 + (b - vp.2) * uLine.a, -vp.1 * b + (b - vp.2) * uLine.b⟩

/-- Algebraic identity relating `(D(h), N(h))` to shadow-ray visibility on `T.edgeSeg e` from
a left guard `(uLine.eval h, h)` with peak `vp`. -/
theorem left_shadow_iff_denom_numer {e : Fin T.numEdges} {uLine : AffineLine}
    {vp : ℝ × ℝ} {h : ℝ} (huv : uLine.eval h < vp.1) {p : ℝ × ℝ} (hp : p ∈ T.edgeSeg e) :
    h + segSlope (uLine.eval h, h) vp * (p.1 - uLine.eval h) ≤ p.2 ↔
      (T.shadowNumerLine e uLine vp).eval h ≤ (T.shadowDenomLine e uLine vp).eval h * p.1 := by
  have hp' := (T.mem_edgeSeg_iff e p).mp hp
  have hp2 : p.2 = T.edgeSlope e * p.1 + ((T.leftVert e).2 - T.edgeSlope e * (T.leftVert e).1) := by
    rw [hp'.2.2, T.edgeLine_eq]; ring
  have hdx : 0 < vp.1 - uLine.eval h := sub_pos.mpr huv
  have hident :
      (vp.1 - uLine.eval h) * (p.2 - (h + segSlope (uLine.eval h, h) vp * (p.1 - uLine.eval h))) =
      (T.shadowDenomLine e uLine vp).eval h * p.1 - (T.shadowNumerLine e uLine vp).eval h := by
    rw [hp2, segSlope_eq]
    unfold shadowDenomLine shadowNumerLine
    simp only [AffineLine.eval_eq] at hdx ⊢
    have hdx' : vp.1 - (uLine.a * h + uLine.b) ≠ 0 := hdx.ne'
    have hdx'' : vp.1 - uLine.a * h - uLine.b ≠ 0 := by linarith
    field_simp [hdx', hdx'']
    ring
  constructor
  · intro hle
    have h0 : 0 ≤ (vp.1 - uLine.eval h) *
        (p.2 - (h + segSlope (uLine.eval h, h) vp * (p.1 - uLine.eval h))) :=
      mul_nonneg hdx.le (sub_nonneg.mpr hle)
    linarith
  · intro hle
    have h0 : 0 ≤ (vp.1 - uLine.eval h) *
        (p.2 - (h + segSlope (uLine.eval h, h) vp * (p.1 - uLine.eval h))) := by linarith
    linarith [nonneg_of_mul_nonneg_right h0 hdx]

/-- Symmetric algebraic identity relating `(D(h), N(h))` to shadow-ray visibility on `T.edgeSeg e`
from a right guard `(uLine.eval h, h)` with peak `vp`. -/
theorem right_shadow_iff_denom_numer {e : Fin T.numEdges} {uLine : AffineLine}
    {vp : ℝ × ℝ} {h : ℝ} (hvu : vp.1 < uLine.eval h) {p : ℝ × ℝ} (hp : p ∈ T.edgeSeg e) :
    h + revSlope (uLine.eval h, h) vp * (uLine.eval h - p.1) ≤ p.2 ↔
      (T.shadowDenomLine e uLine vp).eval h * p.1 ≤ (T.shadowNumerLine e uLine vp).eval h := by
  have hp' := (T.mem_edgeSeg_iff e p).mp hp
  have hp2 : p.2 = T.edgeSlope e * p.1 + ((T.leftVert e).2 - T.edgeSlope e * (T.leftVert e).1) := by
    rw [hp'.2.2, T.edgeLine_eq]; ring
  have hdx : 0 < uLine.eval h - vp.1 := sub_pos.mpr hvu
  have hident :
      (uLine.eval h - vp.1) * (p.2 - (h + revSlope (uLine.eval h, h) vp * (uLine.eval h - p.1))) =
      (T.shadowNumerLine e uLine vp).eval h - (T.shadowDenomLine e uLine vp).eval h * p.1 := by
    rw [hp2, revSlope_eq]
    unfold shadowDenomLine shadowNumerLine
    simp only [AffineLine.eval_eq] at hdx ⊢
    have hdx' : uLine.a * h + uLine.b - vp.1 ≠ 0 := hdx.ne'
    field_simp [hdx']
    ring
  constructor
  · intro hle
    have h0 : 0 ≤ (uLine.eval h - vp.1) *
        (p.2 - (h + revSlope (uLine.eval h, h) vp * (uLine.eval h - p.1))) :=
      mul_nonneg hdx.le (sub_nonneg.mpr hle)
    linarith
  · intro hle
    have h0 : 0 ≤ (uLine.eval h - vp.1) *
        (p.2 - (h + revSlope (uLine.eval h, h) vp * (uLine.eval h - p.1))) := by linarith
    linarith [nonneg_of_mul_nonneg_right h0 hdx]

/-- $O(1)$ per-edge quadratic threshold computing the minimum altitude $h \in [y_1, y'_1]$ at which
edge `e` is covered by `{(lineF.eval h, h), (lineG.eval h, h)}` given peak vertices `vL`, `vR`. -/
noncomputable def edgeCoverThreshold (e : Fin T.numEdges) (lineF lineG : AffineLine)
    (vL vR : ℝ × ℝ) (lo : ℝ) (hi : WithTop ℝ) : WithTop ℝ :=
  let DL := T.shadowDenomLine e lineF vL
  let NL := T.shadowNumerLine e lineF vL
  let DR := T.shadowDenomLine e lineG vR
  let NR := T.shadowNumerLine e lineG vR
  let A := NR.a * DL.a - NL.a * DR.a
  let B := (NR.a * DL.b + NR.b * DL.a) - (NL.a * DR.b + NL.b * DR.a)
  let C := NR.b * DL.b - NL.b * DR.b
  quadThreshold A B C lo hi

/-- Definitional formula for `edgeCoverThreshold`. -/
theorem edgeCoverThreshold_eq (e : Fin T.numEdges) (lineF lineG : AffineLine)
    (vL vR : ℝ × ℝ) (lo : ℝ) (hi : WithTop ℝ) :
    let DL := T.shadowDenomLine e lineF vL
    let NL := T.shadowNumerLine e lineF vL
    let DR := T.shadowDenomLine e lineG vR
    let NR := T.shadowNumerLine e lineG vR
    let A := NR.a * DL.a - NL.a * DR.a
    let B := (NR.a * DL.b + NR.b * DL.a) - (NL.a * DR.b + NL.b * DR.a)
    let C := NR.b * DL.b - NL.b * DR.b
    T.edgeCoverThreshold e lineF lineG vL vR lo hi = quadThreshold A B C lo hi := by rfl

/-- Linear-time left-to-right peak scanner (**Daescu et al. 2019 Lemma 8**): at fixed left guard
`(fx, h)`, computes for every vertex index `j` the vertex `m ≤ j` with `fx < v_m.1` maximizing
`segSlope (fx, h) v_m` (recorded in an array of size `T.n`) in `T.n` ticks. -/
noncomputable def scanLeftPeaksAuxM (fx h : ℝ) (k : ℕ) (best : Option (ℝ × Fin T.n))
    (acc : Array (Option (Fin T.n))) : TimeM ℕ (Array (Option (Fin T.n))) :=
  if hk : k < T.n then do
    ✓
    let m : Fin T.n := ⟨k, hk⟩
    let best' : Option (ℝ × Fin T.n) :=
      if fx < (T.verts m).1 then
        let s := segSlope (fx, h) (T.verts m)
        Option.casesOn (motive := fun _ => Option (ℝ × Fin T.n)) best
          (some (s, m))
          (fun p => Prod.casesOn (motive := fun _ => Option (ℝ × Fin T.n)) p
            (fun sb mb => if sb < s then some (s, m) else some (sb, mb)))
      else best
    let res := best'.map Prod.snd
    scanLeftPeaksAuxM fx h (k + 1) best' (acc.push res)
  else
    pure acc
termination_by T.n - k

/-- `scanLeftPeaksAuxM` takes exactly `T.n - k` ticks. -/
theorem scanLeftPeaksAuxM_time (fx h : ℝ) (k : ℕ) (best : Option (ℝ × Fin T.n))
    (acc : Array (Option (Fin T.n))) :
    (T.scanLeftPeaksAuxM fx h k best acc).time = T.n - k := by
  induction hrem : T.n - k generalizing k best acc with
  | zero => rw [scanLeftPeaksAuxM]; simp [show ¬ k < T.n by omega]
  | succ r ih =>
    have hk : k < T.n := by omega
    rw [scanLeftPeaksAuxM]
    simp only [hk, ↓reduceDIte, time_bind, time_tick]
    rw [ih (k + 1) _ _ (by omega)]
    omega

/-- Exact correctness of `scanLeftPeaksAuxM`: entry `i` holds a maximizer of `segSlope (fx, h)`
over `{w ≤ i | fx < (T.verts w).1}`. -/
theorem scanLeftPeaksAuxM_spec (fx h : ℝ) (k : ℕ) (hk_le : k ≤ T.n)
    (best : Option (ℝ × Fin T.n)) (acc : Array (Option (Fin T.n))) (hacc_sz : acc.size = k)
    (hbest : match best with
      | none => ∀ w : Fin T.n, w.val < k → (T.verts w).1 ≤ fx
      | some (sb, mb) => mb.val < k ∧ fx < (T.verts mb).1 ∧ sb = segSlope (fx, h) (T.verts mb) ∧
          ∀ w : Fin T.n, w.val < k → fx < (T.verts w).1 → segSlope (fx, h) (T.verts w) ≤ sb)
    (hacc : ∀ i < k,
      match acc.getD i none with
      | none => ∀ w : Fin T.n, w.val ≤ i → (T.verts w).1 ≤ fx
      | some mb => mb.val ≤ i ∧ fx < (T.verts mb).1 ∧
          ∀ w : Fin T.n, w.val ≤ i → fx < (T.verts w).1 →
            segSlope (fx, h) (T.verts w) ≤ segSlope (fx, h) (T.verts mb)) :
    ⟪T.scanLeftPeaksAuxM fx h k best acc⟫.size = T.n ∧
    ∀ i < T.n,
      match ⟪T.scanLeftPeaksAuxM fx h k best acc⟫.getD i none with
      | none => ∀ w : Fin T.n, w.val ≤ i → (T.verts w).1 ≤ fx
      | some mb => mb.val ≤ i ∧ fx < (T.verts mb).1 ∧
          ∀ w : Fin T.n, w.val ≤ i → fx < (T.verts w).1 →
            segSlope (fx, h) (T.verts w) ≤ segSlope (fx, h) (T.verts mb) := by
  induction hrem : T.n - k generalizing k best acc with
  | zero =>
    have hkn : k = T.n := by omega
    subst hkn
    rw [scanLeftPeaksAuxM]
    simp only [lt_irrefl, ↓reduceDIte, ret_pure]
    exact ⟨hacc_sz, hacc⟩
  | succ r ih =>
    have hk : k < T.n := by omega
    rw [scanLeftPeaksAuxM]
    simp only [hk, ↓reduceDIte, ret_bind]
    let m : Fin T.n := ⟨k, hk⟩
    let best' : Option (ℝ × Fin T.n) :=
      if fx < (T.verts m).1 then
        let s := segSlope (fx, h) (T.verts m)
        Option.casesOn (motive := fun _ => Option (ℝ × Fin T.n)) best
          (some (s, m))
          (fun p => Prod.casesOn (motive := fun _ => Option (ℝ × Fin T.n)) p
            (fun sb mb => if sb < s then some (s, m) else some (sb, mb)))
      else best
    have hbest' : match best' with
        | none => ∀ w : Fin T.n, w.val < k + 1 → (T.verts w).1 ≤ fx
        | some (sb, mb) => mb.val < k + 1 ∧ fx < (T.verts mb).1 ∧
            sb = segSlope (fx, h) (T.verts mb) ∧
            ∀ w : Fin T.n, w.val < k + 1 → fx < (T.verts w).1 →
              segSlope (fx, h) (T.verts w) ≤ sb := by
      dsimp only [best']
      by_cases hfx_m : fx < (T.verts m).1
      · simp only [hfx_m, ↓reduceIte]
        cases best with
        | none =>
          refine ⟨Nat.lt_succ_self k, hfx_m, rfl, fun w hw hfx_w => ?_⟩
          rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hw) with hlt | heq
          · exact ((hbest w hlt).not_gt hfx_w).elim
          · have : w = m := Fin.ext heq; rw [this]
        | some p =>
          rcases p with ⟨sb, mb⟩
          obtain ⟨hmb_lt, hmb_fx, rfl, hmb_max⟩ := hbest
          dsimp only
          by_cases hlt_s : segSlope (fx, h) (T.verts mb) < segSlope (fx, h) (T.verts m)
          · simp only [hlt_s, ↓reduceIte]
            refine ⟨Nat.lt_succ_self k, hfx_m, trivial, fun w hw hfx_w => ?_⟩
            rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hw) with hlt | heq
            · exact (hmb_max w hlt hfx_w).trans hlt_s.le
            · have : w = m := Fin.ext heq; rw [this]
          · simp only [hlt_s, ↓reduceIte]
            refine ⟨by omega, hmb_fx, trivial, fun w hw hfx_w => ?_⟩
            rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hw) with hlt | heq
            · exact hmb_max w hlt hfx_w
            · have : w = m := Fin.ext heq; rw [this]; exact not_lt.mp hlt_s
      · simp only [hfx_m, ↓reduceIte]
        cases best with
        | none =>
          intro w hw
          rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hw) with hlt | heq
          · exact hbest w hlt
          · have : w = m := Fin.ext heq; rw [this]; exact not_lt.mp hfx_m
        | some p =>
          rcases p with ⟨sb, mb⟩
          obtain ⟨hmb_lt, hmb_fx, rfl, hmb_max⟩ := hbest
          refine ⟨by omega, hmb_fx, rfl, fun w hw hfx_w => ?_⟩
          rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hw) with hlt | heq
          · exact hmb_max w hlt hfx_w
          · have : w = m := Fin.ext heq; rw [this] at hfx_w; exact (hfx_m hfx_w).elim
    have hres := ih (k + 1) (by omega) best' (acc.push (best'.map Prod.snd))
      (by simp [hacc_sz]) hbest' (fun i hi => by
        rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hlt | heq
        · have hget : (acc.push (best'.map Prod.snd)).getD i none = acc.getD i none := by
            have h1 : i < acc.size := by omega
            have h2 : i < (acc.push (best'.map Prod.snd)).size := by simp; omega
            have hg1 : acc.getD i none = acc[i]'h1 := by
              simp only [Array.getD, h1, ↓reduceDIte]; rfl
            have hg2 : (acc.push (best'.map Prod.snd)).getD i none =
                (acc.push (best'.map Prod.snd))[i]'h2 := by
              simp only [Array.getD, h2, ↓reduceDIte]; rfl
            rw [hg1, hg2, Array.getElem_push_lt h1]
          rw [hget]
          exact hacc i hlt
        · subst heq
          have hget : (acc.push (best'.map Prod.snd)).getD i none = best'.map Prod.snd := by
            have h2 : acc.size < (acc.push (best'.map Prod.snd)).size := by simp
            have hg2 : (acc.push (best'.map Prod.snd)).getD acc.size none =
                (acc.push (best'.map Prod.snd))[acc.size]'h2 := by
              simp only [Array.getD, h2, ↓reduceDIte]; rfl
            rw [← hacc_sz, hg2, Array.getElem_push_eq]
          rw [hget]
          cases hbe' : best' with
          | none =>
            rw [hbe'] at hbest'
            exact fun w hw => hbest' w (Nat.lt_succ_iff.mpr hw)
          | some p =>
            rcases p with ⟨sb, mb⟩
            rw [hbe'] at hbest'
            obtain ⟨h1, h2, rfl, h3⟩ := hbest'
            exact ⟨Nat.lt_succ_iff.mp h1, h2, fun w hw => h3 w (Nat.lt_succ_iff.mpr hw)⟩)
      (by omega)
    exact hres

/-- Symmetric linear-time right-to-left peak scanner: at fixed right guard `(gx, h)`, computes
for every `j` the vertex `m ≥ j` with `v_m.1 < gx` maximizing `revSlope (gx, h) v_m` in `T.n`
ticks (stored in reverse order, index `T.n - 1 - j` holds the peak for `j`). -/
noncomputable def scanRightPeaksAuxM (gx h : ℝ) :
    (rem : ℕ) → rem ≤ T.n → Option (ℝ × Fin T.n) → Array (Option (Fin T.n)) →
    TimeM ℕ (Array (Option (Fin T.n)))
  | 0, _, _, acc => pure acc
  | r + 1, hr, best, acc => do
    ✓
    let m : Fin T.n := ⟨r, by omega⟩
    let best' : Option (ℝ × Fin T.n) :=
      if (T.verts m).1 < gx then
        let s := revSlope (gx, h) (T.verts m)
        Option.casesOn (motive := fun _ => Option (ℝ × Fin T.n)) best
          (some (s, m))
          (fun p => Prod.casesOn (motive := fun _ => Option (ℝ × Fin T.n)) p
            (fun sb mb => if sb < s then some (s, m) else some (sb, mb)))
      else best
    let res := best'.map Prod.snd
    scanRightPeaksAuxM gx h r (by omega) best' (acc.push res)

/-- `scanRightPeaksAuxM` takes exactly `rem` ticks. -/
theorem scanRightPeaksAuxM_time (gx h : ℝ) (rem : ℕ) (hrem : rem ≤ T.n)
    (best : Option (ℝ × Fin T.n)) (acc : Array (Option (Fin T.n))) :
    (T.scanRightPeaksAuxM gx h rem hrem best acc).time = rem := by
  induction rem generalizing best acc with
  | zero => simp [scanRightPeaksAuxM]
  | succ r ih =>
    simp only [scanRightPeaksAuxM, time_bind, time_tick]
    rw [ih (by omega)]; omega

/-- Exact correctness of `scanRightPeaksAuxM`: entry `i` holds a maximizer of `revSlope (gx, h)`
over `{w ≥ T.n - 1 - i | (T.verts w).1 < gx}`. -/
theorem scanRightPeaksAuxM_spec (gx h : ℝ) (rem : ℕ) (hrem : rem ≤ T.n)
    (best : Option (ℝ × Fin T.n)) (acc : Array (Option (Fin T.n)))
    (hacc_sz : acc.size = T.n - rem)
    (hbest : match best with
      | none => ∀ w : Fin T.n, rem ≤ w.val → gx ≤ (T.verts w).1
      | some (sb, mb) => rem ≤ mb.val ∧ (T.verts mb).1 < gx ∧ sb = revSlope (gx, h) (T.verts mb) ∧
          ∀ w : Fin T.n, rem ≤ w.val → (T.verts w).1 < gx → revSlope (gx, h) (T.verts w) ≤ sb)
    (hacc : ∀ i < T.n - rem,
      match acc.getD i none with
      | none => ∀ w : Fin T.n, T.n - 1 - i ≤ w.val → gx ≤ (T.verts w).1
      | some mb => T.n - 1 - i ≤ mb.val ∧ (T.verts mb).1 < gx ∧
          ∀ w : Fin T.n, T.n - 1 - i ≤ w.val → (T.verts w).1 < gx →
            revSlope (gx, h) (T.verts w) ≤ revSlope (gx, h) (T.verts mb)) :
    ⟪T.scanRightPeaksAuxM gx h rem hrem best acc⟫.size = T.n ∧
    ∀ i < T.n,
      match ⟪T.scanRightPeaksAuxM gx h rem hrem best acc⟫.getD i none with
      | none => ∀ w : Fin T.n, T.n - 1 - i ≤ w.val → gx ≤ (T.verts w).1
      | some mb => T.n - 1 - i ≤ mb.val ∧ (T.verts mb).1 < gx ∧
          ∀ w : Fin T.n, T.n - 1 - i ≤ w.val → (T.verts w).1 < gx →
            revSlope (gx, h) (T.verts w) ≤ revSlope (gx, h) (T.verts mb) := by
  induction rem generalizing best acc with
  | zero =>
    simp only [scanRightPeaksAuxM, ret_pure]
    simp only [Nat.sub_zero] at hacc_sz hacc
    exact ⟨hacc_sz, hacc⟩
  | succ r ih =>
    simp only [scanRightPeaksAuxM, ret_bind]
    let m : Fin T.n := ⟨r, by omega⟩
    let best' : Option (ℝ × Fin T.n) :=
      if (T.verts m).1 < gx then
        let s := revSlope (gx, h) (T.verts m)
        Option.casesOn (motive := fun _ => Option (ℝ × Fin T.n)) best
          (some (s, m))
          (fun p => Prod.casesOn (motive := fun _ => Option (ℝ × Fin T.n)) p
            (fun sb mb => if sb < s then some (s, m) else some (sb, mb)))
      else best
    have hbest' : match best' with
        | none => ∀ w : Fin T.n, r ≤ w.val → gx ≤ (T.verts w).1
        | some (sb, mb) => r ≤ mb.val ∧ (T.verts mb).1 < gx ∧
            sb = revSlope (gx, h) (T.verts mb) ∧
            ∀ w : Fin T.n, r ≤ w.val → (T.verts w).1 < gx →
              revSlope (gx, h) (T.verts w) ≤ sb := by
      dsimp only [best']
      by_cases hmgx : (T.verts m).1 < gx
      · simp only [hmgx, ↓reduceIte]
        cases best with
        | none =>
          refine ⟨le_rfl, hmgx, rfl, fun w hw hwg => ?_⟩
          rcases hw.eq_or_lt with heq | hlt
          · have : w = m := Fin.ext heq.symm; rw [this]
          · exact ((hbest w hlt).not_gt hwg).elim
        | some p =>
          rcases p with ⟨sb, mb⟩
          obtain ⟨hmb_ge, hmb_gx, rfl, hmb_max⟩ := hbest
          dsimp only
          by_cases hlt_s : revSlope (gx, h) (T.verts mb) < revSlope (gx, h) (T.verts m)
          · simp only [hlt_s, ↓reduceIte]
            refine ⟨le_rfl, hmgx, trivial, fun w hw hwg => ?_⟩
            rcases hw.eq_or_lt with heq | hlt
            · have : w = m := Fin.ext heq.symm; rw [this]
            · exact (hmb_max w hlt hwg).trans hlt_s.le
          · simp only [hlt_s, ↓reduceIte]
            refine ⟨by omega, hmb_gx, trivial, fun w hw hwg => ?_⟩
            rcases hw.eq_or_lt with heq | hlt
            · have : w = m := Fin.ext heq.symm; rw [this]; exact not_lt.mp hlt_s
            · exact hmb_max w hlt hwg
      · simp only [hmgx, ↓reduceIte]
        cases best with
        | none =>
          intro w hw
          rcases hw.eq_or_lt with heq | hlt
          · have : w = m := Fin.ext heq.symm; rw [this]; exact not_lt.mp hmgx
          · exact hbest w hlt
        | some p =>
          rcases p with ⟨sb, mb⟩
          obtain ⟨hmb_ge, hmb_gx, rfl, hmb_max⟩ := hbest
          refine ⟨by omega, hmb_gx, rfl, fun w hw hwg => ?_⟩
          rcases hw.eq_or_lt with heq | hlt
          · have : w = m := Fin.ext heq.symm; rw [this] at hwg; exact (hmgx hwg).elim
          · exact hmb_max w hlt hwg
    have hres := ih (by omega) best' (acc.push (best'.map Prod.snd))
      (by simp [hacc_sz]; omega) hbest'
      (fun i hi => by
        rcases lt_or_eq_of_le (show i ≤ T.n - (r + 1) by omega) with hlt | rfl
        · have hget : (acc.push (best'.map Prod.snd)).getD i none = acc.getD i none := by
            have h1 : i < acc.size := by omega
            have h2 : i < (acc.push (best'.map Prod.snd)).size := by simp; omega
            have hg1 : acc.getD i none = acc[i]'h1 := by
              simp only [Array.getD, h1, ↓reduceDIte]; rfl
            have hg2 : (acc.push (best'.map Prod.snd)).getD i none =
                (acc.push (best'.map Prod.snd))[i]'h2 := by
              simp only [Array.getD, h2, ↓reduceDIte]; rfl
            rw [hg1, hg2, Array.getElem_push_lt h1]
          rw [hget]
          exact hacc i hlt
        · have hget : (acc.push (best'.map Prod.snd)).getD (T.n - (r + 1)) none =
              best'.map Prod.snd := by
            have h2 : acc.size < (acc.push (best'.map Prod.snd)).size := by simp
            have hg2 : (acc.push (best'.map Prod.snd)).getD acc.size none =
                (acc.push (best'.map Prod.snd))[acc.size]'h2 := by
              simp only [Array.getD, h2, ↓reduceDIte]; rfl
            rw [← hacc_sz, hg2, Array.getElem_push_eq]
          rw [hget]
          have hidx : T.n - 1 - (T.n - (r + 1)) = r := by omega
          rw [hidx]
          cases hbe' : best' with
          | none => rw [hbe'] at hbest'; exact hbest'
          | some p =>
            rcases p with ⟨sb, mb⟩
            rw [hbe'] at hbest'
            obtain ⟨h1, h2, rfl, h3⟩ := hbest'
            exact ⟨h1, h2, h3⟩)
    exact hres

/-- Linear-time scan over all edges `e` computing the exact per-edge coverage threshold `h_e`
on `(I1.lo, I1.hi]` for a two-guard pair `(I1.lineF, I1.lineG)` in `T.numEdges` ticks. -/
noncomputable def scanTwoEdgeThresholdsM (I1 : FirstInterval) (hs : ℝ)
    (parL parR : Fin T.n → Fin T.n)
    (peaksL peaksR : Array (Option (Fin T.n)))
    (k : ℕ) (acc : List (WithTop ℝ)) : TimeM ℕ (List (WithTop ℝ)) :=
  if hk : k < T.numEdges then do
    ✓
    let e : Fin T.numEdges := ⟨k, hk⟩
    let fx := I1.lineF.eval hs
    let gx := I1.lineG.eval hs
    let visL := fun (idx : Fin T.n) =>
      if idx.val = 0 then true
      else
        let p := parL idx
        if (T.verts idx).2 < (T.verts p).2 then
          decide (rayHitX (T.verts idx) (T.verts p) hs ≤ fx)
        else true
    let visR := fun (idx : Fin T.n) =>
      if idx.val + 1 = T.n then true
      else
        let p := parR idx
        if (T.verts idx).2 < (T.verts p).2 then
          decide (gx ≤ rayHitX (T.verts idx) (T.verts p) hs)
        else true
    let eL := T.leftIdx e
    let eR := T.rightIdx e
    let th : WithTop ℝ :=
      if (visL eL && visL eR) || (visR eL && visR eR) then (I1.lo : WithTop ℝ)
      else if !visL eR || !visR eL then I1.hi
      else
        match peaksL.getD eL.val none, peaksR.getD (T.n - 1 - eR.val) none with
        | some vL, some vR =>
          T.edgeCoverThreshold e I1.lineF I1.lineG (T.verts vL) (T.verts vR) I1.lo I1.hi
        | _, _ => I1.hi
    scanTwoEdgeThresholdsM I1 hs parL parR peaksL peaksR (k + 1) (th :: acc)
  else
    pure acc
termination_by T.numEdges - k

/-- Linear-time maximum of a list of `WithTop ℝ` values, starting from `cur`. -/
noncomputable def listMaxWithTopM (cur : WithTop ℝ) : List (WithTop ℝ) → TimeM ℕ (WithTop ℝ)
  | [] => pure cur
  | x :: xs => do
    ✓
    listMaxWithTopM (max cur x) xs

/-- `listMaxWithTopM` takes `xs.length` ticks. -/
theorem listMaxWithTopM_time (cur : WithTop ℝ) (xs : List (WithTop ℝ)) :
    (listMaxWithTopM cur xs).time = xs.length := by
  induction xs generalizing cur with
  | nil => simp [listMaxWithTopM]
  | cons x xs ih => simp [listMaxWithTopM, ih]; omega

/-- `listMaxWithTopM` computes the exact maximum of `cur` and all elements of `xs`. -/
theorem listMaxWithTopM_spec (cur : WithTop ℝ) (xs : List (WithTop ℝ)) :
    cur ≤ ⟪listMaxWithTopM cur xs⟫ ∧
    (∀ x ∈ xs, x ≤ ⟪listMaxWithTopM cur xs⟫) ∧
    (⟪listMaxWithTopM cur xs⟫ = cur ∨ ⟪listMaxWithTopM cur xs⟫ ∈ xs) := by
  induction xs generalizing cur with
  | nil => simp [listMaxWithTopM]
  | cons x xs ih =>
    simp only [listMaxWithTopM, ret_bind]
    obtain ⟨h1, h2, h3⟩ := ih (max cur x)
    refine ⟨(le_max_left _ _).trans h1, fun y hy => ?_, ?_⟩
    · rcases List.mem_cons.mp hy with rfl | hy'
      · exact (le_max_right _ _).trans h1
      · exact h2 y hy'
    · rcases h3 with heq | hmem
      · rcases le_total cur x with hle | hge
        · right; rw [heq, max_eq_right hle]; exact List.mem_cons_self
        · left; rw [heq, max_eq_left hge]
      · right; exact List.mem_cons_of_mem x hmem

/-- `scanTwoEdgeThresholdsM` takes `T.numEdges - k` ticks and adds `T.numEdges - k` elements. -/
theorem scanTwoEdgeThresholdsM_time_len (I1 : FirstInterval) (hs : ℝ)
    (parL parR : Fin T.n → Fin T.n) (peaksL peaksR : Array (Option (Fin T.n)))
    (k : ℕ) (acc : List (WithTop ℝ)) :
    (T.scanTwoEdgeThresholdsM I1 hs parL parR peaksL peaksR k acc).time = T.numEdges - k ∧
    ⟪T.scanTwoEdgeThresholdsM I1 hs parL parR peaksL peaksR k acc⟫.length =
      acc.length + (T.numEdges - k) := by
  induction hrem : T.numEdges - k generalizing k acc with
  | zero =>
    rw [scanTwoEdgeThresholdsM]; simp [show ¬ k < T.numEdges by omega]
  | succ r ih =>
    have hk : k < T.numEdges := by omega
    rw [scanTwoEdgeThresholdsM]; simp only [hk, ↓reduceDIte, time_bind, time_tick, ret_bind]
    constructor
    · rw [(ih (k + 1) _ (by omega)).1]; omega
    · rw [(ih (k + 1) _ (by omega)).2, List.length_cons]; omega

/-- Membership characterization for `scanTwoEdgeThresholdsM`: every returned element is either in
`acc` or the exact per-edge threshold for some `e : Fin T.numEdges` with `k ≤ e.val`. -/
theorem scanTwoEdgeThresholdsM_mem (I1 : FirstInterval) (hs : ℝ)
    (parL parR : Fin T.n → Fin T.n) (peaksL peaksR : Array (Option (Fin T.n)))
    (k : ℕ) (acc : List (WithTop ℝ)) (x : WithTop ℝ) :
    let visL := fun (idx : Fin T.n) =>
      if idx.val = 0 then true
      else
        let p := parL idx
        if (T.verts idx).2 < (T.verts p).2 then
          decide (rayHitX (T.verts idx) (T.verts p) hs ≤ I1.lineF.eval hs)
        else true
    let visR := fun (idx : Fin T.n) =>
      if idx.val + 1 = T.n then true
      else
        let p := parR idx
        if (T.verts idx).2 < (T.verts p).2 then
          decide (I1.lineG.eval hs ≤ rayHitX (T.verts idx) (T.verts p) hs)
        else true
    let edgeTh : Fin T.numEdges → WithTop ℝ := fun e =>
      let eL := T.leftIdx e
      let eR := T.rightIdx e
      if (visL eL && visL eR) || (visR eL && visR eR) then (I1.lo : WithTop ℝ)
      else if !visL eR || !visR eL then I1.hi
      else
        match peaksL.getD eL.val none, peaksR.getD (T.n - 1 - eR.val) none with
        | some vL, some vR =>
          T.edgeCoverThreshold e I1.lineF I1.lineG (T.verts vL) (T.verts vR) I1.lo I1.hi
        | _, _ => I1.hi
    x ∈ ⟪T.scanTwoEdgeThresholdsM I1 hs parL parR peaksL peaksR k acc⟫ ↔
      x ∈ acc ∨ ∃ e : Fin T.numEdges, k ≤ e.val ∧ edgeTh e = x := by
  intro visL visR edgeTh
  induction hrem : T.numEdges - k generalizing k acc with
  | zero =>
    rw [scanTwoEdgeThresholdsM]
    simp only [show ¬ k < T.numEdges by omega, ↓reduceDIte, ret_pure]
    constructor
    · exact Or.inl
    · rintro (h | ⟨e, he, _⟩)
      · exact h
      · have := e.isLt; omega
  | succ r ih =>
    have hk : k < T.numEdges := by omega
    rw [scanTwoEdgeThresholdsM]
    simp only [hk, ↓reduceDIte, ret_bind]
    rw [ih (k + 1) _ (by omega)]
    simp only [List.mem_cons]
    constructor
    · rintro ((rfl | ha) | ⟨e, he, rfl⟩)
      · exact Or.inr ⟨⟨k, hk⟩, le_rfl, rfl⟩
      · exact Or.inl ha
      · exact Or.inr ⟨e, by omega, rfl⟩
    · rintro (ha | ⟨e, he, rfl⟩)
      · exact Or.inl (Or.inr ha)
      · rcases he.eq_or_lt with heq | hlt
        · have : e = ⟨k, hk⟩ := Fin.ext heq.symm
          rw [this]; exact Or.inl (Or.inl rfl)
        · exact Or.inr ⟨e, hlt, rfl⟩

end Terrain

end Papers.arxiv_2505_02373
